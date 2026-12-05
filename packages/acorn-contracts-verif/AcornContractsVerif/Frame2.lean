module

public import AcornContracts.Poly
public import AcornContractsVerif.Comparators
public import AcornContractsVerif.PolyKernel
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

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

inductive ExactReachableAct {iface : Interface} (world : Kernel.World iface)
    (start : world.State) (Allow : ℕ → world.State → Kernel.Act iface → Prop) :
    ℕ → world.State → Prop where
  | zero : ExactReachableAct world start Allow 0 start
  | succ {t : ℕ} {state : world.State}
      (earlier : ExactReachableAct world start Allow t state)
      (action : Kernel.Act iface)
      (allowed : Allow t state action) :
      ExactReachableAct world start Allow (t + 1) (world.step state action)

theorem ExactReachableAct.toReachableWithin {iface : Interface} {world : Kernel.World iface}
    {start : world.State} {Allow : ℕ → world.State → Kernel.Act iface → Prop}
    {t : ℕ} {state : world.State}
    (hReach : ExactReachableAct world start Allow t state) :
    ReachableWithin world start t state := by
  induction hReach with
  | zero => exact .here
  | succ _ action _ ih => exact .next ih action

def ValidTraceWithinAct {iface : Interface} (world : Kernel.World iface)
    (start : world.State) (Allow : ℕ → world.State → Kernel.Act iface → Prop)
    (horizon : ℕ) (includeTerminalAct : Bool)
    (tr : ℕ → world.State × Kernel.Act iface) : Prop :=
  (tr 0).1 = start ∧
  (∀ t, t < actSteps horizon includeTerminalAct → Allow t (tr t).1 (tr t).2) ∧
  (∀ t, t < horizon → (tr (t + 1)).1 = world.step (tr t).1 (tr t).2)

theorem ValidTraceWithinAct.toValidTraceWithin {iface : Interface} {world : Kernel.World iface}
    {start : world.State} {Allow : ℕ → world.State → Kernel.Act iface → Prop}
    {horizon : ℕ} {includeTerminalAct : Bool} {tr : ℕ → world.State × Kernel.Act iface}
    (hValid : ValidTraceWithinAct world start Allow horizon includeTerminalAct tr) :
    ValidTraceWithin world start horizon tr :=
  ⟨hValid.1, hValid.2.2⟩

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

inductive PolyExactReachableAct {piface : PolyInterface} (world : PolyWorld piface)
    (start : world.State) (Allow : ℕ → world.State → PolyAction piface → Prop) :
    ℕ → world.State → Prop where
  | zero : PolyExactReachableAct world start Allow 0 start
  | succ {t : ℕ} {state : world.State}
      (earlier : PolyExactReachableAct world start Allow t state)
      (action : PolyAction piface)
      (legal : PolyAction.Legal (world.percept state).available action)
      (allowed : Allow t state action) :
      PolyExactReachableAct world start Allow (t + 1) (world.step state action)

theorem PolyExactReachableAct.toPolyReachableWithin {piface : PolyInterface}
    {world : PolyWorld piface} {start : world.State}
    {Allow : ℕ → world.State → PolyAction piface → Prop}
    {t : ℕ} {state : world.State}
    (hReach : PolyExactReachableAct world start Allow t state) :
    PolyReachableWithin world start t state := by
  induction hReach with
  | zero => exact .here
  | succ _ action legal _ ih => exact .next ih action legal

def PolyValidTraceWithinAct {piface : PolyInterface} (world : PolyWorld piface)
    (start : world.State) (Allow : ℕ → world.State → PolyAction piface → Prop)
    (horizon : ℕ) (includeTerminalAct : Bool)
    (tr : ℕ → world.State × PolyAction piface) : Prop :=
  (tr 0).1 = start ∧
  (∀ t, t ≤ horizon → PolyAction.Legal (world.percept (tr t).1).available (tr t).2) ∧
  (∀ t, t < actSteps horizon includeTerminalAct → Allow t (tr t).1 (tr t).2) ∧
  (∀ t, t < horizon → (tr (t + 1)).1 = world.step (tr t).1 (tr t).2)

theorem PolyValidTraceWithinAct.toPolyValidTraceWithin {piface : PolyInterface}
    {world : PolyWorld piface} {start : world.State}
    {Allow : ℕ → world.State → PolyAction piface → Prop}
    {horizon : ℕ} {includeTerminalAct : Bool} {tr : ℕ → world.State × PolyAction piface}
    (hValid : PolyValidTraceWithinAct world start Allow horizon includeTerminalAct tr) :
    PolyValidTraceWithin world start horizon tr :=
  ⟨hValid.1, hValid.2.1, hValid.2.2.2⟩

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

def uniformFinDist (n : ℕ) (hn : 0 < n) : SeedDist (Fin n) where
  support := Finset.univ
  weight _ := (1 : ℚ) / (n : ℚ)
  nonneg _ _ := div_nonneg zero_le_one (Nat.cast_nonneg n)
  sum_one := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_one_div_cancel (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn))

theorem uniformFinDist_failProb_eq_singleton {n : ℕ} (hn : 0 < n)
    (bad : Fin n) (P : Fin n → Prop) (hIff : ∀ s, P s ↔ s = bad) :
    (uniformFinDist n hn).failProb P = (1 : ℚ) / (n : ℚ) := by
  unfold SeedDist.failProb uniformFinDist
  let := Classical.propDecidable
  have hFilt : Finset.univ.filter P = {bad} := by
    ext s
    simp [hIff]
  rw [hFilt, Finset.sum_singleton]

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

theorem parallelProductAgentK_reactive {iface : Interface} {k : ℕ}
    (agents : (j : Fin k) → Kernel.Agent iface)
    (ActChan : Fin k → Type)
    (actProj : (j : Fin k) → Kernel.Act iface → ActChan j)
    (combine : ((j : Fin k) → ActChan j) → Kernel.Act iface)
    (allReact : ∀ j : Fin k, IsReactive (agents j)) :
    IsReactive (parallelProductAgentK agents ActChan actProj combine) := by
  let rule : (j : Fin k) → Percept iface → Kernel.Act iface :=
    fun j => Classical.choose (allReact j)
  refine ⟨fun percept => combine (fun j => actProj j (rule j percept)), fun mem percept => ?_⟩
  change combine (fun j => actProj j ((agents j).act (mem j) percept).1) =
    combine (fun j => actProj j (rule j percept))
  congr 1
  funext j
  exact congrArg (actProj j) (Classical.choose_spec (allReact j) (mem j) percept)

def IsConstituentParallelProduct {iface : Interface}
    (constituents : UncomposedConstituents iface) (agent : Kernel.Agent iface) : Prop :=
  ∃ (k : ℕ) (member : Fin k → constituents.ConstituentId)
    (ActChan : Fin k → Type)
    (actProj : (j : Fin k) → Kernel.Act iface → ActChan j)
    (combine : ((j : Fin k) → ActChan j) → Kernel.Act iface),
    agent = parallelProductAgentK (fun j => constituents.agent (member j)) ActChan actProj combine

theorem IsConstituentParallelProduct.experienceFree {iface : Interface}
    {constituents : UncomposedConstituents iface} {agent : Kernel.Agent iface}
    (hProd : IsConstituentParallelProduct constituents agent)
    (allFree : ∀ c : constituents.ConstituentId, IsExperienceFree (constituents.agent c)) :
    IsExperienceFree agent := by
  rcases hProd with ⟨k, member, ActChan, actProj, combine, rfl⟩
  exact parallelProductAgentK_experienceFree (fun j => constituents.agent (member j))
    ActChan actProj combine fun j => allFree (member j)

theorem IsConstituentParallelProduct.reactive {iface : Interface}
    {constituents : UncomposedConstituents iface} {agent : Kernel.Agent iface}
    (hProd : IsConstituentParallelProduct constituents agent)
    (allReact : ∀ c : constituents.ConstituentId, IsReactive (constituents.agent c)) :
    IsReactive agent := by
  rcases hProd with ⟨k, member, ActChan, actProj, combine, rfl⟩
  exact parallelProductAgentK_reactive (fun j => constituents.agent (member j))
    ActChan actProj combine fun j => allReact (member j)

def uncoupledConstituentRouterK {iface : Interface} {k : ℕ}
    (agents : (j : Fin k) → Kernel.Agent iface)
    (ActChan : Fin k → Type)
    (actProj : (j : Fin k) → Kernel.Act iface → ActChan j)
    (stepGate : Fin k → ℕ → Percept iface → Bool)
    (combine : ℕ → Percept iface → ((j : Fin k) → ActChan j) → Kernel.Act iface) :
    Kernel.Agent iface where
  Memory := ℕ × ((j : Fin k) → (agents j).Memory)
  initial := (0, fun j => (agents j).initial)
  act mem percept :=
    (combine mem.1 percept (fun j => actProj j ((agents j).act (mem.2 j) percept).1),
      (mem.1 + 1,
        fun j =>
          if stepGate j mem.1 percept then ((agents j).act (mem.2 j) percept).2
          else mem.2 j))

theorem uncoupledConstituentRouterK_experienceFree {iface : Interface} {k : ℕ}
    (agents : (j : Fin k) → Kernel.Agent iface)
    (ActChan : Fin k → Type)
    (actProj : (j : Fin k) → Kernel.Act iface → ActChan j)
    (stepGate : Fin k → ℕ → Percept iface → Bool)
    (combine : ℕ → Percept iface → ((j : Fin k) → ActChan j) → Kernel.Act iface)
    (allMemInv : ∀ (j : Fin k) (m : (agents j).Memory) (p : Percept iface),
      ((agents j).act m p).2 = m) :
    IsExperienceFree (uncoupledConstituentRouterK agents ActChan actProj stepGate combine) := by
  refine ⟨fun mem => (mem.1 + 1, mem.2), fun mem percept => ?_⟩
  refine Prod.ext rfl (funext fun j => ?_)
  dsimp only [uncoupledConstituentRouterK]
  cases stepGate j mem.1 percept
  · rfl
  · exact allMemInv j (mem.2 j) percept

theorem uncoupledConstituentRouterK_clocked_experienceFree {iface : Interface} {k : ℕ}
    (agents : (j : Fin k) → Kernel.Agent iface)
    (ActChan : Fin k → Type)
    (actProj : (j : Fin k) → Kernel.Act iface → ActChan j)
    (stepGate : Fin k → ℕ → Bool)
    (combine : ℕ → Percept iface → ((j : Fin k) → ActChan j) → Kernel.Act iface)
    (allFree : ∀ j : Fin k, IsExperienceFree (agents j)) :
    IsExperienceFree
      (uncoupledConstituentRouterK agents ActChan actProj (fun j step _ => stepGate j step)
        combine) := by
  let adv : (j : Fin k) → (agents j).Memory → (agents j).Memory :=
    fun j => Classical.choose (allFree j)
  refine ⟨fun mem => (mem.1 + 1, fun j => if stepGate j mem.1 then adv j (mem.2 j) else mem.2 j),
    fun mem percept => ?_⟩
  refine Prod.ext rfl (funext fun j => ?_)
  dsimp only [uncoupledConstituentRouterK]
  rw [Classical.choose_spec (allFree j) (mem.2 j) percept]

def selectedOnlyConstituentRouterK {iface : Interface} {k : ℕ}
    (agents : (j : Fin k) → Kernel.Agent iface)
    (route : ℕ → Percept iface → Fin k) :
    Kernel.Agent iface :=
  uncoupledConstituentRouterK agents (fun _ => Kernel.Act iface) (fun _ a => a)
    (fun j step percept => decide (j = route step percept))
    (fun step percept acts => acts (route step percept))

theorem uncoupledConstituentRouterK_alwaysOn_loop {iface : Interface} {k : ℕ}
    (agents : (j : Fin k) → Kernel.Agent iface)
    (ActChan : Fin k → Type)
    (actProj : (j : Fin k) → Kernel.Act iface → ActChan j)
    (combine : ((j : Fin k) → ActChan j) → Kernel.Act iface)
    (world : Kernel.World iface) (start : world.State) : ∀ t : ℕ,
    Kernel.loop world
      (uncoupledConstituentRouterK agents ActChan actProj (fun _ _ _ => true)
        (fun _ _ acts => combine acts))
      start t =
      ((Kernel.loop world (parallelProductAgentK agents ActChan actProj combine) start t).1,
       (t, (Kernel.loop world (parallelProductAgentK agents ActChan actProj combine) start t).2))
  | 0 => rfl
  | t + 1 => by
    have ih :=
      uncoupledConstituentRouterK_alwaysOn_loop agents ActChan actProj combine world start t
    change Kernel.interact world
        (uncoupledConstituentRouterK agents ActChan actProj (fun _ _ _ => true)
          (fun _ _ acts => combine acts))
        (Kernel.loop world
          (uncoupledConstituentRouterK agents ActChan actProj (fun _ _ _ => true)
            (fun _ _ acts => combine acts))
          start t) = _
    rw [ih]
    rfl

theorem uncoupledConstituentRouterK_alwaysOn_trace_eq {iface : Interface} {k : ℕ}
    (agents : (j : Fin k) → Kernel.Agent iface)
    (ActChan : Fin k → Type)
    (actProj : (j : Fin k) → Kernel.Act iface → ActChan j)
    (combine : ((j : Fin k) → ActChan j) → Kernel.Act iface)
    (world : Kernel.World iface) (start : world.State) :
    traceOf world
      (uncoupledConstituentRouterK agents ActChan actProj (fun _ _ _ => true)
        (fun _ _ acts => combine acts))
      start =
      traceOf world (parallelProductAgentK agents ActChan actProj combine) start := by
  funext t
  have hLoop :=
    uncoupledConstituentRouterK_alwaysOn_loop agents ActChan actProj combine world start t
  dsimp only [traceOf, Kernel.stateAt]
  refine Prod.ext ?_ ?_
  · have hSt := congrArg Prod.fst hLoop
    exact hSt
  · change ((uncoupledConstituentRouterK agents ActChan actProj (fun _ _ _ => true)
        (fun _ _ acts => combine acts)).act
      (Kernel.loop world
        (uncoupledConstituentRouterK agents ActChan actProj (fun _ _ _ => true)
          (fun _ _ acts => combine acts))
        start t).2
      (world.percept (Kernel.loop world
        (uncoupledConstituentRouterK agents ActChan actProj (fun _ _ _ => true)
          (fun _ _ acts => combine acts))
        start t).1)).1 = _
    rw [hLoop]
    rfl

def IsConstituentUncoupledRouter {iface : Interface}
    (constituents : UncomposedConstituents iface) (agent : Kernel.Agent iface) : Prop :=
  ∃ (k : ℕ) (member : Fin k → constituents.ConstituentId)
    (ActChan : Fin k → Type)
    (actProj : (j : Fin k) → Kernel.Act iface → ActChan j)
    (stepGate : Fin k → ℕ → Percept iface → Bool)
    (combine : ℕ → Percept iface → ((j : Fin k) → ActChan j) → Kernel.Act iface),
    agent = uncoupledConstituentRouterK (fun j => constituents.agent (member j))
      ActChan actProj stepGate combine

theorem selectedOnlyConstituentRouterK_isUncoupledRouter {iface : Interface} {k : ℕ}
    (constituents : UncomposedConstituents iface)
    (member : Fin k → constituents.ConstituentId)
    (route : ℕ → Percept iface → Fin k) :
    IsConstituentUncoupledRouter constituents
      (selectedOnlyConstituentRouterK (fun j => constituents.agent (member j)) route) :=
  ⟨k, member, fun _ => Kernel.Act iface, fun _ a => a,
    fun j step percept => decide (j = route step percept),
    fun step percept acts => acts (route step percept), rfl⟩

theorem IsConstituentUncoupledRouter.experienceFree {iface : Interface}
    {constituents : UncomposedConstituents iface} {agent : Kernel.Agent iface}
    (hRouter : IsConstituentUncoupledRouter constituents agent)
    (allMemInv : ∀ (c : constituents.ConstituentId) (m : (constituents.agent c).Memory)
      (p : Percept iface), ((constituents.agent c).act m p).2 = m) :
    IsExperienceFree agent := by
  rcases hRouter with ⟨k, member, ActChan, actProj, stepGate, combine, rfl⟩
  exact uncoupledConstituentRouterK_experienceFree (fun j => constituents.agent (member j))
    ActChan actProj stepGate combine fun j m p => allMemInv (member j) m p

theorem IsConstituentParallelProduct.exists_traceEq_uncoupledRouter {iface : Interface}
    {constituents : UncomposedConstituents iface} {agent : Kernel.Agent iface}
    (hProd : IsConstituentParallelProduct constituents agent) :
    ∃ router : Kernel.Agent iface,
      IsConstituentUncoupledRouter constituents router ∧
      ∀ (world : Kernel.World iface) (start : world.State),
        traceOf world router start = traceOf world agent start := by
  rcases hProd with ⟨k, member, ActChan, actProj, combine, rfl⟩
  refine ⟨uncoupledConstituentRouterK (fun j => constituents.agent (member j))
      ActChan actProj (fun _ _ _ => true) (fun _ _ acts => combine acts),
    ⟨k, member, ActChan, actProj, fun _ _ _ => true, fun _ _ acts => combine acts, rfl⟩,
    fun world start =>
      uncoupledConstituentRouterK_alwaysOn_trace_eq (fun j => constituents.agent (member j))
        ActChan actProj combine world start⟩

theorem parallelProductAgentK_chanTrace_eq_within {iface : Interface} {k : ℕ}
    (agents : (j : Fin k) → Kernel.Agent iface)
    (ActChan : Fin k → Type)
    (actProj : (j : Fin k) → Kernel.Act iface → ActChan j)
    (combine : ((j : Fin k) → ActChan j) → Kernel.Act iface)
    (world : Kernel.World iface) (start : world.State)
    (splitHorizon : ℕ) (includeTerminalAct : Bool)
    (Allow : ℕ → world.State → Kernel.Act iface → Prop)
    (StateChan : Fin k → Type)
    (stateProj : (j : Fin k) → world.State → StateChan j)
    (stepChan : (j : Fin k) → StateChan j → ActChan j → StateChan j)
    (constituentAllow : ∀ (j : Fin k) (t : ℕ), t < splitHorizon →
      Allow t (Kernel.stateAt world (agents j) start t) (Kernel.actionAt world (agents j) start t))
    (jointRealizable : ∀ (t : ℕ), t < actSteps splitHorizon includeTerminalAct →
      ∀ (s : world.State), ExactReachableAct world start Allow t s →
      (∀ j, stateProj j s = stateProj j (Kernel.stateAt world (agents j) start t)) →
      ∃ a : Kernel.Act iface, Allow t s a ∧
        ∀ j, actProj j a = actProj j (Kernel.actionAt world (agents j) start t))
    (combineAllow : ∀ (t : ℕ), t < actSteps splitHorizon includeTerminalAct →
      ∀ (s : world.State), ExactReachableAct world start Allow t s →
      ∀ (acts : (j : Fin k) → ActChan j),
      (∃ a : Kernel.Act iface, Allow t s a ∧ ∀ j', actProj j' a = acts j') →
      Allow t s (combine acts))
    (actProj_combine : ∀ (t : ℕ), t < actSteps splitHorizon includeTerminalAct →
      ∀ (s : world.State), ExactReachableAct world start Allow t s →
      ∀ (acts : (j : Fin k) → ActChan j),
      (∃ a : Kernel.Act iface, Allow t s a ∧ ∀ j', actProj j' a = acts j') →
      ∀ (j : Fin k), actProj j (combine acts) = acts j)
    (nonInterfering : ∀ (j : Fin k) (t : ℕ), t < splitHorizon →
      ∀ (s : world.State), ExactReachableAct world start Allow t s →
      ∀ (a : Kernel.Act iface), Allow t s a →
      stateProj j (world.step s a) = stepChan j (stateProj j s) (actProj j a))
    (MemEquiv : (j : Fin k) → ℕ → (agents j).Memory → (agents j).Memory → Prop)
    (memEquiv_init : ∀ j, MemEquiv j 0 (agents j).initial (agents j).initial)
    (channelLocal : ∀ (j : Fin k) (t : ℕ), t < actSteps splitHorizon includeTerminalAct →
      ∀ m₁ m₂ s₁ s₂,
      ExactReachableAct world start Allow t s₁ → ExactReachableAct world start Allow t s₂ →
      MemEquiv j t m₁ m₂ → stateProj j s₁ = stateProj j s₂ →
      actProj j ((agents j).act m₁ (world.percept s₁)).1 =
        actProj j ((agents j).act m₂ (world.percept s₂)).1 ∧
      (t + 1 < actSteps splitHorizon includeTerminalAct →
        MemEquiv j (t + 1) ((agents j).act m₁ (world.percept s₁)).2
          ((agents j).act m₂ (world.percept s₂)).2)) :
    ValidTraceWithinAct world start Allow splitHorizon includeTerminalAct
      (traceOf world (parallelProductAgentK agents ActChan actProj combine) start) ∧
    ∀ j : Fin k,
      (fun t : Fin (splitHorizon + 1) =>
          stateProj j (traceOf world (parallelProductAgentK agents ActChan actProj combine)
            start t.val).1,
       fun t : Fin (actSteps splitHorizon includeTerminalAct) =>
          actProj j (traceOf world (parallelProductAgentK agents ActChan actProj combine)
            start t.val).2)
      =
      (fun t : Fin (splitHorizon + 1) =>
          stateProj j (traceOf world (agents j) start t.val).1,
       fun t : Fin (actSteps splitHorizon includeTerminalAct) =>
          actProj j (traceOf world (agents j) start t.val).2) := by
  let prod := parallelProductAgentK agents ActChan actProj combine
  have hReachJ : ∀ (j : Fin k) (t : ℕ), t ≤ splitHorizon →
      ExactReachableAct world start Allow t (Kernel.stateAt world (agents j) start t) := by
    intro j t
    induction t with
    | zero => intro _; exact .zero
    | succ t ih =>
      intro hLe
      have htLt : t < splitHorizon := Nat.lt_of_succ_le hLe
      exact .succ (ih (Nat.le_of_lt htLt)) (Kernel.actionAt world (agents j) start t)
        (constituentAllow j t htLt)
  have hInv : ∀ t, t ≤ splitHorizon →
      ExactReachableAct world start Allow t (Kernel.stateAt world prod start t) ∧
      (∀ j, stateProj j (Kernel.stateAt world prod start t) =
        stateProj j (Kernel.stateAt world (agents j) start t)) ∧
      (t < actSteps splitHorizon includeTerminalAct →
        ∀ j, MemEquiv j t (Kernel.memoryAt world prod start t j)
          (Kernel.memoryAt world (agents j) start t)) := by
    intro t
    induction t with
    | zero => intro _; exact ⟨.zero, fun _ => rfl, fun _ j => memEquiv_init j⟩
    | succ t ih =>
      intro hSucc
      have htLt : t < splitHorizon := Nat.lt_of_succ_le hSucc
      have htLe : t ≤ splitHorizon := Nat.le_of_lt htLt
      have htAct : t < actSteps splitHorizon includeTerminalAct :=
        Nat.lt_of_lt_of_le htLt (splitHorizon_le_actSteps splitHorizon includeTerminalAct)
      rcases ih htLe with ⟨hReachProd, hS, hMfn⟩
      have hM := hMfn htAct
      have hLoc : ∀ j,
          actProj j ((agents j).act (Kernel.memoryAt world prod start t j)
            (world.percept (Kernel.stateAt world prod start t))).1 =
          actProj j (Kernel.actionAt world (agents j) start t) ∧
          (t + 1 < actSteps splitHorizon includeTerminalAct →
            MemEquiv j (t + 1)
              ((agents j).act (Kernel.memoryAt world prod start t j)
                (world.percept (Kernel.stateAt world prod start t))).2
              (Kernel.memoryAt world (agents j) start (t + 1))) := fun j =>
        channelLocal j t htAct
          (Kernel.memoryAt world prod start t j)
          (Kernel.memoryAt world (agents j) start t)
          (Kernel.stateAt world prod start t)
          (Kernel.stateAt world (agents j) start t)
          hReachProd (hReachJ j t htLe) (hM j) (hS j)
      obtain ⟨aReal, hAllowReal, hProjReal⟩ :=
        jointRealizable t htAct (Kernel.stateAt world prod start t) hReachProd hS
      have hRealActs :
          ∃ a : Kernel.Act iface, Allow t (Kernel.stateAt world prod start t) a ∧
            ∀ j', actProj j' a =
              actProj j' ((agents j').act (Kernel.memoryAt world prod start t j')
                (world.percept (Kernel.stateAt world prod start t))).1 :=
        ⟨aReal, hAllowReal, fun j' => (hProjReal j').trans (hLoc j').1.symm⟩
      have hAllowProd : Allow t (Kernel.stateAt world prod start t)
          (Kernel.actionAt world prod start t) :=
        combineAllow t htAct (Kernel.stateAt world prod start t) hReachProd _ hRealActs
      have hAct : ∀ j, actProj j (Kernel.actionAt world prod start t) =
          actProj j (Kernel.actionAt world (agents j) start t) := fun j =>
        (actProj_combine t htAct (Kernel.stateAt world prod start t) hReachProd _ hRealActs j).trans
          (hLoc j).1
      refine ⟨.succ hReachProd (Kernel.actionAt world prod start t) hAllowProd, fun j => ?_,
        fun hNext j => (hLoc j).2 hNext⟩
      change stateProj j (world.step (Kernel.stateAt world prod start t)
          (Kernel.actionAt world prod start t)) =
        stateProj j (world.step (Kernel.stateAt world (agents j) start t)
          (Kernel.actionAt world (agents j) start t))
      rw [nonInterfering j t htLt _ hReachProd _ hAllowProd,
        nonInterfering j t htLt _ (hReachJ j t htLe) _ (constituentAllow j t htLt),
        hS j, hAct j]
  have hStepAct : ∀ t, t < actSteps splitHorizon includeTerminalAct →
      Allow t (Kernel.stateAt world prod start t) (Kernel.actionAt world prod start t) ∧
      ∀ j, actProj j (Kernel.actionAt world prod start t) =
        actProj j (Kernel.actionAt world (agents j) start t) := by
    intro t htAct
    have htLe : t ≤ splitHorizon :=
      Nat.le_of_lt_succ
        (Nat.lt_of_lt_of_le htAct (actSteps_le_succ splitHorizon includeTerminalAct))
    rcases hInv t htLe with ⟨hReachProd, hS, hMfn⟩
    have hM := hMfn htAct
    have hLoc : ∀ j,
        actProj j ((agents j).act (Kernel.memoryAt world prod start t j)
          (world.percept (Kernel.stateAt world prod start t))).1 =
        actProj j (Kernel.actionAt world (agents j) start t) := fun j =>
      (channelLocal j t htAct
        (Kernel.memoryAt world prod start t j)
        (Kernel.memoryAt world (agents j) start t)
        (Kernel.stateAt world prod start t)
        (Kernel.stateAt world (agents j) start t)
        hReachProd (hReachJ j t htLe) (hM j) (hS j)).1
    obtain ⟨aReal, hAllowReal, hProjReal⟩ :=
      jointRealizable t htAct (Kernel.stateAt world prod start t) hReachProd hS
    have hRealActs :
        ∃ a : Kernel.Act iface, Allow t (Kernel.stateAt world prod start t) a ∧
          ∀ j', actProj j' a =
            actProj j' ((agents j').act (Kernel.memoryAt world prod start t j')
              (world.percept (Kernel.stateAt world prod start t))).1 :=
      ⟨aReal, hAllowReal, fun j' => (hProjReal j').trans (hLoc j').symm⟩
    exact ⟨combineAllow t htAct (Kernel.stateAt world prod start t) hReachProd _ hRealActs,
      fun j =>
        (actProj_combine t htAct (Kernel.stateAt world prod start t) hReachProd _ hRealActs j).trans
          (hLoc j)⟩
  refine ⟨⟨rfl, fun t htAct => (hStepAct t htAct).1, fun _ _ => rfl⟩, fun j => ?_⟩
  exact Prod.ext
    (funext fun t => (hInv t.val (Nat.le_of_lt_succ t.isLt)).2.1 j)
    (funext fun t => (hStepAct t.val t.isLt).2 j)

structure ParallelChannelFactorization {iface : Interface} (task : Task iface)
    (constituents : UncomposedConstituents iface) : Type 1 where
  k : ℕ
  splitHorizon : ℕ
  includeTerminalAct : Bool
  member : Fin k → constituents.ConstituentId
  AdmissibleAct : (i : task.family.Index) → ℕ → (task.family.world i).State →
    Kernel.Act iface → Prop
  ActChan : Fin k → Type
  actProj : (j : Fin k) → Kernel.Act iface → ActChan j
  combine : ((j : Fin k) → ActChan j) → Kernel.Act iface
  StateChan : Fin k → task.family.Index → Type
  stateProj : (j : Fin k) → (i : task.family.Index) →
    (task.family.world i).State → StateChan j i
  stepChan : (j : Fin k) → (i : task.family.Index) →
    StateChan j i → ActChan j → StateChan j i
  constituentAdmissible : ∀ (j : Fin k) (i : task.family.Index) (t : ℕ), t < splitHorizon →
    AdmissibleAct i t
      (Kernel.stateAt (task.family.world i) (constituents.agent (member j)) (task.family.start i) t)
      (Kernel.actionAt (task.family.world i) (constituents.agent (member j))
        (task.family.start i) t)
  jointRealizable : ∀ (i : task.family.Index) (t : ℕ),
    t < actSteps splitHorizon includeTerminalAct →
    ∀ (s : (task.family.world i).State),
    ExactReachableAct (task.family.world i) (task.family.start i) (AdmissibleAct i) t s →
    (∀ j, stateProj j i s = stateProj j i
      (Kernel.stateAt (task.family.world i) (constituents.agent (member j))
        (task.family.start i) t)) →
    ∃ a : Kernel.Act iface, AdmissibleAct i t s a ∧
      ∀ j, actProj j a = actProj j
        (Kernel.actionAt (task.family.world i) (constituents.agent (member j))
          (task.family.start i) t)
  combineAdmissible : ∀ (i : task.family.Index) (t : ℕ),
    t < actSteps splitHorizon includeTerminalAct →
    ∀ (s : (task.family.world i).State),
    ExactReachableAct (task.family.world i) (task.family.start i) (AdmissibleAct i) t s →
    ∀ (acts : (j : Fin k) → ActChan j),
    (∃ a : Kernel.Act iface, AdmissibleAct i t s a ∧ ∀ j', actProj j' a = acts j') →
    AdmissibleAct i t s (combine acts)
  actProj_combine : ∀ (i : task.family.Index) (t : ℕ),
    t < actSteps splitHorizon includeTerminalAct →
    ∀ (s : (task.family.world i).State),
    ExactReachableAct (task.family.world i) (task.family.start i) (AdmissibleAct i) t s →
    ∀ (acts : (j : Fin k) → ActChan j),
    (∃ a : Kernel.Act iface, AdmissibleAct i t s a ∧ ∀ j', actProj j' a = acts j') →
    ∀ (j : Fin k), actProj j (combine acts) = acts j
  nonInterfering : ∀ (j : Fin k) (i : task.family.Index) (t : ℕ), t < splitHorizon →
    ∀ (s : (task.family.world i).State),
    ExactReachableAct (task.family.world i) (task.family.start i) (AdmissibleAct i) t s →
    ∀ (a : Kernel.Act iface), AdmissibleAct i t s a →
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
    ExactReachableAct (task.family.world i) (task.family.start i) (AdmissibleAct i) t s₁ →
    ExactReachableAct (task.family.world i) (task.family.start i) (AdmissibleAct i) t s₂ →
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
    ValidTraceWithinAct (task.family.world i) (task.family.start i) (AdmissibleAct i)
      splitHorizon includeTerminalAct tr →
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

theorem ParallelChannelFactorization.isConstituentParallelProduct {iface : Interface}
    {task : Task iface} {constituents : UncomposedConstituents iface}
    (split : ParallelChannelFactorization task constituents) :
    IsConstituentParallelProduct constituents split.parallelProduct :=
  ⟨split.k, split.member, split.ActChan, split.actProj, split.combine, rfl⟩

theorem ParallelChannelFactorization.parallelProduct_meets {iface : Interface} {task : Task iface}
    {constituents : UncomposedConstituents iface}
    (split : ParallelChannelFactorization task constituents) :
    MeetsSingle task split.parallelProduct := by
  intro i
  obtain ⟨hValid, hChans⟩ := parallelProductAgentK_chanTrace_eq_within
    (fun j => constituents.agent (split.member j)) split.ActChan split.actProj split.combine
    (task.family.world i) (task.family.start i) split.splitHorizon split.includeTerminalAct
    (split.AdmissibleAct i) (fun j => split.StateChan j i) (fun j => split.stateProj j i)
    (fun j => split.stepChan j i)
    (fun j => split.constituentAdmissible j i) (split.jointRealizable i)
    (split.combineAdmissible i) (split.actProj_combine i)
    (fun j => split.nonInterfering j i) (fun j => split.MemEquiv j i)
    (fun j => split.memEquiv_init j i) (fun j => split.channelLocal j i)
  refine split.goalOfChannels i _ hValid ?_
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
            (constituents.agent (split.member j)) (task.family.start i) t.val).2)) :=
    funext hChans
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

def freezeAt {iface : Interface} (cutoff : ℕ) (rival : Kernel.Agent iface) :
    Kernel.Agent iface where
  Memory := ℕ × rival.Memory
  initial := (0, rival.initial)
  act state percept :=
    let out := rival.act state.2 percept
    if state.1 < cutoff then
      (out.1, (state.1 + 1, out.2))
    else
      (out.1, (state.1 + 1, state.2))

def freezeWindowAt {iface : Interface} (cutoff w : ℕ) (rival : Kernel.Agent iface)
    (postPolicy : rival.Memory → ℕ → (Fin w → Option (Percept iface)) →
      Percept iface → Kernel.Act iface) :
    Kernel.Agent iface where
  Memory := ℕ × rival.Memory × (Fin w → Option (Percept iface))
  initial := (0, rival.initial, fun _ => none)
  act state percept :=
    if state.1 < cutoff then
      let out := rival.act state.2.1 percept
      (out.1, (state.1 + 1, out.2, state.2.2))
    else
      let action := postPolicy state.2.1 (state.1 - cutoff) state.2.2 percept
      let nextWin : Fin w → Option (Percept iface) := fun i =>
        match i.val with
        | 0 => some percept
        | k + 1 => if h : k < w then state.2.2 ⟨k, h⟩ else none
      (action, (state.1 + 1, state.2.1, nextWin))

theorem freezeWindowAt_loop_le {iface : Interface} (world : Kernel.World iface)
    (start : world.State) (cutoff w : ℕ) (rival : Kernel.Agent iface)
    (postPolicy : rival.Memory → ℕ → (Fin w → Option (Percept iface)) →
      Percept iface → Kernel.Act iface) :
    ∀ {t : ℕ}, t ≤ cutoff →
      Kernel.loop world (freezeWindowAt cutoff w rival postPolicy) start t =
        (Kernel.stateAt world rival start t,
         (t, Kernel.memoryAt world rival start t, fun _ => none))
  | 0, _ => rfl
  | t + 1, hLe => by
    have htLt : t < cutoff := Nat.lt_of_succ_le hLe
    have ih := freezeWindowAt_loop_le world start cutoff w rival postPolicy (Nat.le_of_lt htLt)
    change Kernel.interact world (freezeWindowAt cutoff w rival postPolicy)
      (Kernel.loop world (freezeWindowAt cutoff w rival postPolicy) start t) = _
    rw [ih]
    simp [Kernel.interact, freezeWindowAt, htLt, Kernel.stateAt, Kernel.memoryAt, Kernel.loop]

theorem freezeWindowAt_driven_from_cutoff {iface : Interface} (cutoff w : ℕ)
    (rival : Kernel.Agent iface)
    (postPolicy : rival.Memory → ℕ → (Fin w → Option (Percept iface)) →
      Percept iface → Kernel.Act iface)
    (frozen : rival.Memory) (percepts : ℕ → Percept iface) :
    ∀ later : ℕ,
      Kernel.driven ((freezeWindowAt cutoff w rival postPolicy).resume
        (cutoff, frozen, fun _ => none)) percepts later =
        (cutoff + later, frozen, recentPerceptWindow percepts w later)
  | 0 => by
    change (cutoff, frozen, fun _ => none) =
      (cutoff + 0, frozen, recentPerceptWindow percepts w 0)
    refine Prod.ext rfl (Prod.ext rfl (funext fun i => ?_))
    unfold recentPerceptWindow
    have hNot : ¬ i.val + 1 ≤ 0 := by omega
    simp [hNot]
  | later + 1 => by
    have ih := freezeWindowAt_driven_from_cutoff cutoff w rival postPolicy frozen percepts later
    have hNotLt : ¬ cutoff + later < cutoff := by omega
    change ((freezeWindowAt cutoff w rival postPolicy).act
      (Kernel.driven ((freezeWindowAt cutoff w rival postPolicy).resume
        (cutoff, frozen, fun _ => none)) percepts later) (percepts later)).2 = _
    rw [ih]
    simp only [freezeWindowAt, hNotLt, ↓reduceIte]
    refine Prod.ext (by omega) (Prod.ext rfl (funext fun i => ?_))
    rcases i with ⟨iv, hi⟩
    cases iv with
    | zero =>
      simp [recentPerceptWindow]
    | succ k =>
      have hk : k < w := Nat.lt_of_succ_lt hi
      simp only [hk, ↓reduceDIte, recentPerceptWindow]
      by_cases hle : k + 1 ≤ later
      · have hle' : k + 1 + 1 ≤ later + 1 := by omega
        have hSub : later + 1 - (k + 1 + 1) = later - (k + 1) := by omega
        simp [hle, hle', hSub]
      · have hle' : ¬ k + 1 + 1 ≤ later + 1 := by omega
        simp [hle, hle']

theorem freezeWindowAt_response_from_cutoff {iface : Interface} (cutoff w : ℕ)
    (rival : Kernel.Agent iface)
    (postPolicy : rival.Memory → ℕ → (Fin w → Option (Percept iface)) →
      Percept iface → Kernel.Act iface)
    (frozen : rival.Memory) (percepts : ℕ → Percept iface) (later : ℕ) :
    Kernel.response ((freezeWindowAt cutoff w rival postPolicy).resume
      (cutoff, frozen, fun _ => none)) percepts later =
      postPolicy frozen later (recentPerceptWindow percepts w later) (percepts later) := by
  have hNotLt : ¬ cutoff + later < cutoff := by omega
  change ((freezeWindowAt cutoff w rival postPolicy).act
    (Kernel.driven ((freezeWindowAt cutoff w rival postPolicy).resume
      (cutoff, frozen, fun _ => none)) percepts later) (percepts later)).1 = _
  rw [freezeWindowAt_driven_from_cutoff cutoff w rival postPolicy frozen percepts later]
  simp [freezeWindowAt, hNotLt]

theorem freezeWindowAt_freezesWithRecentWindowOnClass {iface : Interface}
    (family : WorldClass iface) (cutoff w : ℕ) (rival : Kernel.Agent iface)
    (postPolicy : rival.Memory → ℕ → (Fin w → Option (Percept iface)) →
      Percept iface → Kernel.Act iface) :
    FreezesWithRecentWindowOnClass family (freezeWindowAt cutoff w rival postPolicy) cutoff w := by
  intro index
  have hMem : Kernel.memoryAt (family.world index) (freezeWindowAt cutoff w rival postPolicy)
      (family.start index) cutoff =
      (cutoff, Kernel.memoryAt (family.world index) rival (family.start index) cutoff,
        fun _ => none) :=
    congrArg Prod.snd (freezeWindowAt_loop_le (family.world index) (family.start index)
      cutoff w rival postPolicy le_rfl)
  rw [FreezesWithRecentWindowAt, hMem]
  exact ⟨postPolicy (Kernel.memoryAt (family.world index) rival (family.start index) cutoff),
    fun percepts later => freezeWindowAt_response_from_cutoff cutoff w rival postPolicy _
      percepts later⟩

theorem freezeAt_trace_eq_freezeWindowAt {iface : Interface} (world : Kernel.World iface)
    (start : world.State) (cutoff : ℕ) (rival : Kernel.Agent iface) :
    traceOf world (freezeAt cutoff rival) start =
      traceOf world (freezeWindowAt cutoff 0 rival (fun mem _ _ curr => (rival.act mem curr).1))
        start := by
  let w0 := freezeWindowAt cutoff 0 rival (fun mem _ _ curr => (rival.act mem curr).1)
  have hStepEq : ∀ (m1 : ℕ × rival.Memory)
      (m2 : ℕ × rival.Memory × (Fin 0 → Option (Percept iface))) (p : Percept iface),
      m1.1 = m2.1 → m1.2 = m2.2.1 →
      ((freezeAt cutoff rival).act m1 p).1 = (w0.act m2 p).1 ∧
      ((freezeAt cutoff rival).act m1 p).2.1 = (w0.act m2 p).2.1 ∧
      ((freezeAt cutoff rival).act m1 p).2.2 = (w0.act m2 p).2.2.1 := by
    rintro ⟨n1, r1⟩ ⟨n2, r2, win2⟩ p rfl rfl
    by_cases hLt : n1 < cutoff <;> simp [freezeAt, w0, freezeWindowAt, hLt]
  have hLoop : ∀ t : ℕ,
      Kernel.stateAt world (freezeAt cutoff rival) start t = Kernel.stateAt world w0 start t ∧
      (Kernel.memoryAt world (freezeAt cutoff rival) start t).1 =
        (Kernel.memoryAt world w0 start t).1 ∧
      (Kernel.memoryAt world (freezeAt cutoff rival) start t).2 =
        (Kernel.memoryAt world w0 start t).2.1 := by
    intro t
    induction t with
    | zero => exact ⟨rfl, rfl, rfl⟩
    | succ t ih =>
      rcases ih with ⟨hS, hT, hM⟩
      have hEq := hStepEq
        (Kernel.memoryAt world (freezeAt cutoff rival) start t)
        (Kernel.memoryAt world w0 start t)
        (world.percept (Kernel.stateAt world w0 start t)) hT hM
      refine ⟨?_, ?_, ?_⟩
      · change world.step (Kernel.stateAt world (freezeAt cutoff rival) start t)
            ((freezeAt cutoff rival).act (Kernel.memoryAt world (freezeAt cutoff rival) start t)
              (world.percept (Kernel.stateAt world (freezeAt cutoff rival) start t))).1 =
          world.step (Kernel.stateAt world w0 start t)
            (w0.act (Kernel.memoryAt world w0 start t)
              (world.percept (Kernel.stateAt world w0 start t))).1
        rw [hS, hEq.1]
      · change ((freezeAt cutoff rival).act (Kernel.memoryAt world (freezeAt cutoff rival) start t)
            (world.percept (Kernel.stateAt world (freezeAt cutoff rival) start t))).2.1 =
          (w0.act (Kernel.memoryAt world w0 start t)
            (world.percept (Kernel.stateAt world w0 start t))).2.1
        rw [hS]
        exact hEq.2.1
      · change ((freezeAt cutoff rival).act (Kernel.memoryAt world (freezeAt cutoff rival) start t)
            (world.percept (Kernel.stateAt world (freezeAt cutoff rival) start t))).2.2 =
          (w0.act (Kernel.memoryAt world w0 start t)
            (world.percept (Kernel.stateAt world w0 start t))).2.2.1
        rw [hS]
        exact hEq.2.2
  funext t
  rcases hLoop t with ⟨hS, hT, hM⟩
  refine Prod.ext hS ?_
  change ((freezeAt cutoff rival).act (Kernel.memoryAt world (freezeAt cutoff rival) start t)
      (world.percept (Kernel.stateAt world (freezeAt cutoff rival) start t))).1 =
    (w0.act (Kernel.memoryAt world w0 start t)
      (world.percept (Kernel.stateAt world w0 start t))).1
  rw [hS]
  exact (hStepEq _ _ _ hT hM).1

theorem freezeAt_freezesOnClass {iface : Interface} (family : WorldClass iface) (cutoff : ℕ)
    (rival : Kernel.Agent iface) :
    FreezesOnClass family (freezeAt cutoff rival) cutoff := by
  intro index
  have hActFst : ∀ (m : ℕ × rival.Memory) (p : Percept iface),
      ((freezeAt cutoff rival).act m p).2.1 = m.1 + 1 := by
    rintro ⟨n, r⟩ p
    by_cases hLt : n < cutoff <;> simp [freezeAt, hLt]
  have hActGe : ∀ (m : ℕ × rival.Memory) (p : Percept iface), ¬ m.1 < cutoff →
      ((freezeAt cutoff rival).act m p).2 = (m.1 + 1, m.2) := by
    rintro ⟨n, r⟩ p hGe
    simp [freezeAt, hGe]
  have hLoop : ∀ t,
      (Kernel.memoryAt (family.world index) (freezeAt cutoff rival) (family.start index) t).1 = t :=
    by
      intro t
      induction t with
      | zero => rfl
      | succ t ih =>
        exact (hActFst
          (Kernel.memoryAt (family.world index) (freezeAt cutoff rival) (family.start index) t)
          _).trans (congrArg (· + 1) ih)
  refine ⟨fun p => (p.1 + 1, p.2), fun later percept => ?_⟩
  have hAdv : ∀ n,
      (Kernel.advanced (fun p : ℕ × rival.Memory => (p.1 + 1, p.2))
        (Kernel.memoryAt (family.world index) (freezeAt cutoff rival) (family.start index) cutoff)
        n).1 = cutoff + n := by
    intro n
    induction n with
    | zero => exact hLoop cutoff
    | succ n ih =>
      change (Kernel.advanced (fun p : ℕ × rival.Memory => (p.1 + 1, p.2)) _ n).1 + 1 =
        cutoff + (n + 1)
      omega
  have hNotLt : ¬ (Kernel.advanced (fun p : ℕ × rival.Memory => (p.1 + 1, p.2))
      (Kernel.memoryAt (family.world index) (freezeAt cutoff rival) (family.start index) cutoff)
      later).1 < cutoff := by
    rw [hAdv later]
    omega
  exact hActGe _ percept hNotLt

noncomputable def freezeWindowPostPolicy {iface : Interface} (agent : Kernel.Agent iface)
    (w : ℕ) :
    agent.Memory → ℕ → (Fin w → Option (Percept iface)) → Percept iface → Kernel.Act iface :=
  fun mem =>
    letI := Classical.propDecidable
    if h : FreezesWithRecentWindowFrom agent mem w then Classical.choose h
    else fun _ _ curr => (agent.act mem curr).1

theorem freezeWindowAt_trace_eq_of_freezes {iface : Interface} {family : WorldClass iface}
    {agent : Kernel.Agent iface} {cutoff w : ℕ}
    (hFroz : FreezesWithRecentWindowOnClass family agent cutoff w) (index : family.Index) :
    traceOf (family.world index)
      (freezeWindowAt cutoff w agent (freezeWindowPostPolicy agent w)) (family.start index) =
      traceOf (family.world index) agent (family.start index) := by
  let world := family.world index
  let start := family.start index
  let policy := freezeWindowPostPolicy agent w
  let wrapped := freezeWindowAt cutoff w agent policy
  have hPreState : ∀ t, t ≤ cutoff →
      Kernel.stateAt world wrapped start t = Kernel.stateAt world agent start t := fun t ht =>
    congrArg Prod.fst (freezeWindowAt_loop_le world start cutoff w agent policy ht)
  have hPreMem : ∀ t, t ≤ cutoff →
      Kernel.memoryAt world wrapped start t =
        (t, Kernel.memoryAt world agent start t, fun _ => none) := fun t ht =>
    congrArg Prod.snd (freezeWindowAt_loop_le world start cutoff w agent policy ht)
  have hPreAct : ∀ t, t < cutoff →
      Kernel.actionAt world wrapped start t = Kernel.actionAt world agent start t := by
    intro t ht
    unfold Kernel.actionAt Kernel.perceptAt
    rw [hPreState t (Nat.le_of_lt ht), hPreMem t (Nat.le_of_lt ht)]
    simp [wrapped, freezeWindowAt, ht]
  have hPostAction : ∀ later,
      (∀ k, k ≤ later →
        Kernel.stateAt world wrapped start (cutoff + k) =
          Kernel.stateAt world agent start (cutoff + k)) →
      Kernel.actionAt world wrapped start (cutoff + later) =
        Kernel.actionAt world agent start (cutoff + later) := by
    intro later hAgreeState
    rw [actionAt_add world wrapped start cutoff later,
      actionAt_add world agent start cutoff later,
      Kernel.actionAt_response, Kernel.actionAt_response, hPreMem cutoff le_rfl]
    rw [freezeWindowAt_response_from_cutoff]
    have hF : FreezesWithRecentWindowFrom agent (Kernel.memoryAt world agent start cutoff) w :=
      hFroz index
    have hPol : policy (Kernel.memoryAt world agent start cutoff) = Classical.choose hF := by
      unfold policy freezeWindowPostPolicy
      let := Classical.propDecidable
      exact dite_eq_left hF
    rw [hPol]
    have hPerceptEq : ∀ k, k ≤ later →
        Kernel.perceptAt world (wrapped.resume (Kernel.memoryAt world wrapped start cutoff))
          (Kernel.stateAt world wrapped start cutoff) k =
        Kernel.perceptAt world (agent.resume (Kernel.memoryAt world agent start cutoff))
          (Kernel.stateAt world agent start cutoff) k := by
      intro k hk
      rw [← perceptAt_add world wrapped start cutoff k,
        ← perceptAt_add world agent start cutoff k]
      exact congrArg world.percept (hAgreeState k hk)
    have hWinEq :
        recentPerceptWindow
          (fun k => Kernel.perceptAt world
            (wrapped.resume (cutoff, Kernel.memoryAt world agent start cutoff, fun _ => none))
            (Kernel.stateAt world wrapped start cutoff) k) w later =
        recentPerceptWindow
          (fun k => Kernel.perceptAt world
            (agent.resume (Kernel.memoryAt world agent start cutoff))
            (Kernel.stateAt world agent start cutoff) k) w later := by
      funext i
      unfold recentPerceptWindow
      split
      · rename_i hle
        rw [← hPreMem cutoff le_rfl]
        exact congrArg some (hPerceptEq (later - (i.val + 1)) (Nat.sub_le _ _))
      · rfl
    have hCurrEq :
        Kernel.perceptAt world
          (wrapped.resume (cutoff, Kernel.memoryAt world agent start cutoff, fun _ => none))
          (Kernel.stateAt world wrapped start cutoff) later =
        Kernel.perceptAt world
          (agent.resume (Kernel.memoryAt world agent start cutoff))
          (Kernel.stateAt world agent start cutoff) later := by
      rw [← hPreMem cutoff le_rfl]
      exact hPerceptEq later le_rfl
    rw [hWinEq, hCurrEq]
    exact (Classical.choose_spec hF _ later).symm
  have hPostState : ∀ later k, k ≤ later →
      Kernel.stateAt world wrapped start (cutoff + k) =
        Kernel.stateAt world agent start (cutoff + k) := by
    intro later
    induction later with
    | zero =>
      intro k hk
      have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
      rw [hk0, Nat.add_zero]
      exact hPreState cutoff le_rfl
    | succ later ih =>
      intro k hk
      rcases Nat.eq_or_lt_of_le hk with rfl | hLt
      · change world.step (Kernel.stateAt world wrapped start (cutoff + later))
            (Kernel.actionAt world wrapped start (cutoff + later)) =
          world.step (Kernel.stateAt world agent start (cutoff + later))
            (Kernel.actionAt world agent start (cutoff + later))
        rw [ih later le_rfl, hPostAction later ih]
      · exact ih k (Nat.le_of_lt_succ hLt)
  funext t
  by_cases hLt : t < cutoff
  · exact Prod.ext (hPreState t (Nat.le_of_lt hLt)) (hPreAct t hLt)
  · have hEqT : t = cutoff + (t - cutoff) := by omega
    rw [hEqT]
    exact Prod.ext (hPostState (t - cutoff) (t - cutoff) le_rfl)
      (hPostAction (t - cutoff) (hPostState (t - cutoff)))

def IsExternallyFrozenRival {iface : Interface} (Within : Kernel.Agent iface → Prop)
    (cutoff freezeWindow : ℕ) (agent : Kernel.Agent iface) : Prop :=
  ∃ (rival : Kernel.Agent iface) (_ : Within rival) (t : ℕ) (_ : t ≤ cutoff)
    (w : ℕ) (_ : w ≤ freezeWindow)
    (postPolicy : rival.Memory → ℕ → (Fin w → Option (Percept iface)) →
      Percept iface → Kernel.Act iface),
    agent = freezeWindowAt t w rival postPolicy

theorem IsExternallyFrozenRival.freezesWithRecentWindowOnClass {iface : Interface}
    {Within : Kernel.Agent iface → Prop} {cutoff freezeWindow : ℕ}
    {agent : Kernel.Agent iface} (family : WorldClass iface)
    (hExt : IsExternallyFrozenRival Within cutoff freezeWindow agent) :
    ∃ w, w ≤ freezeWindow ∧ FreezesWithRecentWindowOnClass family agent cutoff w := by
  rcases hExt with ⟨rival, _, t, ht, w, hw, postPolicy, rfl⟩
  exact ⟨w, hw,
    (freezeWindowAt_freezesWithRecentWindowOnClass family t w rival postPolicy).mono_time ht⟩

def AgentsDifferWithin {iface : Interface} (family : WorldClass iface) (horizon : ℕ)
    (a₁ a₂ : Kernel.Agent iface) : Prop :=
  ∃ (i : family.Index) (t : ℕ), t ≤ horizon ∧
    (Kernel.stateAt (family.world i) a₁ (family.start i) t ≠
       Kernel.stateAt (family.world i) a₂ (family.start i) t ∨
     Kernel.actionAt (family.world i) a₁ (family.start i) t ≠
       Kernel.actionAt (family.world i) a₂ (family.start i) t)

def HasDistinctConstituents {iface : Interface} (family : WorldClass iface)
    (horizon : ℕ) (constituents : UncomposedConstituents iface) : Prop :=
  ∃ c₁ c₂ : constituents.ConstituentId, c₁ ≠ c₂ ∧
    AgentsDifferWithin family horizon (constituents.agent c₁) (constituents.agent c₂)

theorem HasDistinctConstituents.nonempty {iface : Interface} {family : WorldClass iface}
    {horizon : ℕ} {constituents : UncomposedConstituents iface}
    (hDist : HasDistinctConstituents family horizon constituents) :
    Nonempty constituents.ConstituentId :=
  let ⟨c₁, _⟩ := hDist
  ⟨c₁⟩

noncomputable def substConstituent {iface : Interface}
    {constituents : UncomposedConstituents iface}
    (members : List constituents.ConstituentId)
    (target : constituents.ConstituentId) (alt : Kernel.Agent iface) :
    (c : constituents.ConstituentId) → c ∈ members → Kernel.Agent iface :=
  fun c _ =>
    letI := Classical.decEq constituents.ConstituentId
    if c = target then alt else constituents.agent c

theorem substConstituent_self {iface : Interface}
    {constituents : UncomposedConstituents iface}
    (members : List constituents.ConstituentId)
    (target : constituents.ConstituentId) (alt : Kernel.Agent iface) (hMem : target ∈ members) :
    substConstituent members target alt target hMem = alt := by
  unfold substConstituent
  let := Classical.decEq constituents.ConstituentId
  exact ite_eq_left rfl

theorem substConstituent_ne {iface : Interface}
    {constituents : UncomposedConstituents iface}
    (members : List constituents.ConstituentId)
    {c target : constituents.ConstituentId} (hNe : c ≠ target)
    (alt : Kernel.Agent iface) (hMem : c ∈ members) :
    substConstituent members target alt c hMem = constituents.agent c := by
  unfold substConstituent
  let := Classical.decEq constituents.ConstituentId
  exact ite_eq_right hNe

def AgentsResponseEquiv {iface : Interface} (a₁ a₂ : Kernel.Agent iface) : Prop :=
  ∀ (ps : ℕ → Percept iface) (t : ℕ), Kernel.response a₁ ps t = Kernel.response a₂ ps t

def NaiveWiringExtensional {iface : Interface} {Within : Kernel.Agent iface → Prop}
    {constituents : UncomposedConstituents iface}
    (naiveWiring : SoundNaiveWiring iface Within constituents)
    (p : naiveWiring.Params) : Prop :=
  ∀ (f g : (c : constituents.ConstituentId) → c ∈ naiveWiring.members p → Kernel.Agent iface),
    (∀ c (hc : c ∈ naiveWiring.members p), AgentsResponseEquiv (f c hc) (g c hc)) →
    AgentsResponseEquiv (naiveWiring.wire p f) (naiveWiring.wire p g)

def NaiveWiringDependsOn {iface : Interface} {Within : Kernel.Agent iface → Prop}
    {constituents : UncomposedConstituents iface}
    (family : WorldClass iface) (horizon : ℕ)
    (naiveWiring : SoundNaiveWiring iface Within constituents)
    (p : naiveWiring.Params) (c : constituents.ConstituentId) : Prop :=
  ∃ alt : Kernel.Agent iface, Within alt ∧
    AgentsDifferWithin family horizon
      (naiveWiring.wired p)
      (naiveWiring.wire p (substConstituent (naiveWiring.members p) c alt))

def NaiveWiringCoversDistinct {iface : Interface} {Within : Kernel.Agent iface → Prop}
    {constituents : UncomposedConstituents iface}
    (family : WorldClass iface) (horizon : ℕ)
    (naiveWiring : SoundNaiveWiring iface Within constituents) : Prop :=
  ∃ p, naiveWiring.Admissible p ∧
    NaiveWiringExtensional naiveWiring p ∧
    ∃ c₁ ∈ naiveWiring.members p, ∃ c₂ ∈ naiveWiring.members p,
      c₁ ≠ c₂ ∧
      AgentsDifferWithin family horizon (constituents.agent c₁) (constituents.agent c₂) ∧
      NaiveWiringDependsOn family horizon naiveWiring p c₁ ∧
      NaiveWiringDependsOn family horizon naiveWiring p c₂

theorem NaiveWiringCoversDistinct.hasDistinctConstituents {iface : Interface}
    {Within : Kernel.Agent iface → Prop} {constituents : UncomposedConstituents iface}
    {family : WorldClass iface} {horizon : ℕ}
    {naiveWiring : SoundNaiveWiring iface Within constituents}
    (hCov : NaiveWiringCoversDistinct family horizon naiveWiring) :
    HasDistinctConstituents family horizon constituents := by
  rcases hCov with ⟨_, _, _, c₁, _, c₂, _, hNe, hDiff, _, _⟩
  exact ⟨c₁, c₂, hNe, hDiff⟩

structure Result {Seed : Type} [Nonempty Seed] {iface : Interface}
    (scope : Frame2Scope) (task : Task iface) (Within : Kernel.Agent iface → Prop)
    (cutoff freezeWindow : ℕ) (requirePerceiving : Bool)
    (publicSolvers : PublicSolverClass iface Within)
    (constituents : UncomposedConstituents iface)
    (naiveWiring : SoundNaiveWiring iface Within constituents)
    (candidate : SeededAgent Seed iface) : Prop where
  cutoffPos : 0 < cutoff
  beforeHorizon : cutoff < task.horizon
  candidateMeets : DeterministicMeets task candidate
  candidateWithin : ∀ seed, Within (candidate.agent seed)
  beatsExperienceFree : ∀ rival, IsExperienceFree rival → DeterministicFails task rival
  beatsReactive : ∀ rival, IsReactive rival → DeterministicFails task rival
  beatsRewardOnly : requirePerceiving = true →
    ∀ rival, IsRewardOnly task.family rival → DeterministicFails task rival
  beatsStopsLearning : ∀ (rival : Kernel.Agent iface), Within rival →
    ∀ t, t ≤ cutoff → ∀ w, w ≤ freezeWindow →
    ∀ (postPolicy : rival.Memory → ℕ → (Fin w → Option (Percept iface)) →
        Percept iface → Kernel.Act iface),
      DeterministicFails task (freezeWindowAt t w rival postPolicy)
  beatsPublicSolver : ∀ p, publicSolvers.Admissible p →
    DeterministicFails task (publicSolvers.solver p)
  constituentsDistinct : scope = .compositional →
    HasDistinctConstituents task.family task.horizon constituents
  naiveWiringCovers : scope = .compositional →
    NaiveWiringCoversDistinct task.family task.horizon naiveWiring
  constituentsFail : scope = .compositional →
    ∀ c, DeterministicFails task (constituents.agent c)
  naiveWiringFails : scope = .compositional →
    ∀ p, naiveWiring.Admissible p → DeterministicFails task (naiveWiring.wired p)
  beatsUncoupledRouter : scope = .compositional →
    ∀ rival, IsConstituentUncoupledRouter constituents rival → DeterministicFails task rival
  nonDecomposable : scope = .compositional → NonDecomposableOver task constituents
  nonFactorized : scope = .compositional → NonFactorizedOver task constituents

theorem Result.beatsParallelProduct {Seed : Type} [Nonempty Seed] {iface : Interface}
    {scope : Frame2Scope} {task : Task iface} {Within : Kernel.Agent iface → Prop}
    {cutoff freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PublicSolverClass iface Within}
    {constituents : UncomposedConstituents iface}
    {naiveWiring : SoundNaiveWiring iface Within constituents}
    {candidate : SeededAgent Seed iface}
    (res : Result scope task Within cutoff freezeWindow requirePerceiving
      publicSolvers constituents naiveWiring candidate)
    (hScope : scope = .compositional) (rival : Kernel.Agent iface)
    (hProd : IsConstituentParallelProduct constituents rival) :
    DeterministicFails task rival := by
  obtain ⟨router, hRouter, hTr⟩ := hProd.exists_traceEq_uncoupledRouter
  obtain ⟨index, hFail⟩ := res.beatsUncoupledRouter hScope router hRouter
  refine ⟨index, ?_⟩
  rwa [← hTr (task.family.world index) (task.family.start index)]

theorem Result.beatsFreezeAt_le {Seed : Type} [Nonempty Seed] {iface : Interface}
    {scope : Frame2Scope} {task : Task iface} {Within : Kernel.Agent iface → Prop}
    {cutoff freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PublicSolverClass iface Within}
    {constituents : UncomposedConstituents iface}
    {naiveWiring : SoundNaiveWiring iface Within constituents}
    {candidate : SeededAgent Seed iface}
    (res : Result scope task Within cutoff freezeWindow requirePerceiving
      publicSolvers constituents naiveWiring candidate)
    {t : ℕ} (ht : t ≤ cutoff) (rival : Kernel.Agent iface) (hWithin : Within rival) :
    DeterministicFails task (freezeAt t rival) := by
  obtain ⟨index, hFail⟩ := res.beatsStopsLearning rival hWithin t ht 0 (Nat.zero_le freezeWindow)
    (fun mem _ _ curr => (rival.act mem curr).1)
  refine ⟨index, ?_⟩
  rwa [freezeAt_trace_eq_freezeWindowAt]

theorem Result.beatsFreezeAt {Seed : Type} [Nonempty Seed] {iface : Interface}
    {scope : Frame2Scope} {task : Task iface} {Within : Kernel.Agent iface → Prop}
    {cutoff freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PublicSolverClass iface Within}
    {constituents : UncomposedConstituents iface}
    {naiveWiring : SoundNaiveWiring iface Within constituents}
    {candidate : SeededAgent Seed iface}
    (res : Result scope task Within cutoff freezeWindow requirePerceiving
      publicSolvers constituents naiveWiring candidate)
    (rival : Kernel.Agent iface) (hWithin : Within rival) :
    DeterministicFails task (freezeAt cutoff rival) :=
  res.beatsFreezeAt_le le_rfl rival hWithin

theorem Result.beatsInternalFrozen {Seed : Type} [Nonempty Seed] {iface : Interface}
    {scope : Frame2Scope} {task : Task iface} {Within : Kernel.Agent iface → Prop}
    {cutoff freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PublicSolverClass iface Within}
    {constituents : UncomposedConstituents iface}
    {naiveWiring : SoundNaiveWiring iface Within constituents}
    {candidate : SeededAgent Seed iface}
    (res : Result scope task Within cutoff freezeWindow requirePerceiving
      publicSolvers constituents naiveWiring candidate)
    (rival : Kernel.Agent iface) (hWithin : Within rival) {w : ℕ} (hw : w ≤ freezeWindow)
    (frozen : FreezesWithRecentWindowOnClass task.family rival cutoff w) :
    DeterministicFails task rival := by
  obtain ⟨index, hFail⟩ := res.beatsStopsLearning rival hWithin cutoff le_rfl w hw
    (freezeWindowPostPolicy rival w)
  refine ⟨index, ?_⟩
  rwa [freezeWindowAt_trace_eq_of_freezes frozen index] at hFail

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
    res.beatsInternalFrozen (candidate.agent seed) (res.candidateWithin seed) hw frozen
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

theorem Result.refuses_uncoupledRouter {Seed : Type} [Nonempty Seed] {iface : Interface}
    {scope : Frame2Scope} {task : Task iface} {Within : Kernel.Agent iface → Prop}
    {cutoff freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PublicSolverClass iface Within}
    {constituents : UncomposedConstituents iface}
    {naiveWiring : SoundNaiveWiring iface Within constituents}
    {candidate : SeededAgent Seed iface}
    (res : Result scope task Within cutoff freezeWindow requirePerceiving
      publicSolvers constituents naiveWiring candidate)
    (hScope : scope = .compositional) (seed : Seed)
    (hRouter : IsConstituentUncoupledRouter constituents (candidate.agent seed)) : False := by
  obtain ⟨index, hFail⟩ := res.beatsUncoupledRouter hScope (candidate.agent seed) hRouter
  exact hFail (res.candidateMeets seed index)

theorem Result.refuses_parallelProduct {Seed : Type} [Nonempty Seed] {iface : Interface}
    {scope : Frame2Scope} {task : Task iface} {Within : Kernel.Agent iface → Prop}
    {cutoff freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PublicSolverClass iface Within}
    {constituents : UncomposedConstituents iface}
    {naiveWiring : SoundNaiveWiring iface Within constituents}
    {candidate : SeededAgent Seed iface}
    (res : Result scope task Within cutoff freezeWindow requirePerceiving
      publicSolvers constituents naiveWiring candidate)
    (hScope : scope = .compositional) (seed : Seed)
    (hProd : IsConstituentParallelProduct constituents (candidate.agent seed)) : False := by
  obtain ⟨index, hFail⟩ := res.beatsParallelProduct hScope (candidate.agent seed) hProd
  exact hFail (res.candidateMeets seed index)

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

def IsParallelProductMixture {Seed : Type} {iface : Interface}
    (constituents : UncomposedConstituents iface) (dist : SeedDist Seed)
    (rival : SeededAgent Seed iface) : Prop :=
  ∀ seed ∈ dist.support, IsConstituentParallelProduct constituents (rival.agent seed)

def IsUncoupledRouterMixture {Seed : Type} {iface : Interface}
    (constituents : UncomposedConstituents iface) (dist : SeedDist Seed)
    (rival : SeededAgent Seed iface) : Prop :=
  ∀ seed ∈ dist.support, IsConstituentUncoupledRouter constituents (rival.agent seed)

def IsActiveRival {iface : Interface} (scope : Frame2Scope) (family : WorldClass iface)
    (Within : Kernel.Agent iface → Prop) (cutoff freezeWindow : ℕ)
    (requirePerceiving : Bool) (publicSolvers : PublicSolverClass iface Within)
    (constituents : UncomposedConstituents iface)
    (naiveWiring : SoundNaiveWiring iface Within constituents)
    (agent : Kernel.Agent iface) : Prop :=
  IsExperienceFree agent ∨
  IsReactive agent ∨
  (requirePerceiving = true ∧ IsRewardOnly family agent) ∨
  IsExternallyFrozenRival Within cutoff freezeWindow agent ∨
  (∃ p, publicSolvers.Admissible p ∧ agent = publicSolvers.solver p) ∨
  (scope = .compositional ∧ ∃ c : constituents.ConstituentId, agent = constituents.agent c) ∨
  (scope = .compositional ∧ ∃ p, naiveWiring.Admissible p ∧ agent = naiveWiring.wired p) ∨
  (scope = .compositional ∧ IsConstituentUncoupledRouter constituents agent)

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
  AdmissibleAct : (i : family.Index) → ℕ → (family.world i).State → Kernel.Act iface → Prop
  ActChan : Fin k → Type
  actProj : (j : Fin k) → Kernel.Act iface → ActChan j
  combine : ((j : Fin k) → ActChan j) → Kernel.Act iface
  StateChan : Fin k → family.Index → Type
  stateProj : (j : Fin k) → (i : family.Index) → (family.world i).State → StateChan j i
  stepChan : (j : Fin k) → (i : family.Index) → StateChan j i → ActChan j → StateChan j i
  constituentAdmissible : ∀ (j : Fin k) (seed : Seed), seed ∈ spec.dist.support →
    ∀ (i : family.Index) (t : ℕ), t < splitHorizon →
    AdmissibleAct i t
      (Kernel.stateAt (family.world i) ((member j).agent seed) (family.start i) t)
      (Kernel.actionAt (family.world i) ((member j).agent seed) (family.start i) t)
  jointRealizable : ∀ (seed : Seed), seed ∈ spec.dist.support →
    ∀ (i : family.Index) (t : ℕ), t < actSteps splitHorizon includeTerminalAct →
    ∀ (s : (family.world i).State),
    ExactReachableAct (family.world i) (family.start i) (AdmissibleAct i) t s →
    (∀ j, stateProj j i s = stateProj j i
      (Kernel.stateAt (family.world i) ((member j).agent seed) (family.start i) t)) →
    ∃ a : Kernel.Act iface, AdmissibleAct i t s a ∧
      ∀ j, actProj j a = actProj j
        (Kernel.actionAt (family.world i) ((member j).agent seed) (family.start i) t)
  combineAdmissible : ∀ (i : family.Index) (t : ℕ),
    t < actSteps splitHorizon includeTerminalAct →
    ∀ (s : (family.world i).State),
    ExactReachableAct (family.world i) (family.start i) (AdmissibleAct i) t s →
    ∀ (acts : (j : Fin k) → ActChan j),
    (∃ a : Kernel.Act iface, AdmissibleAct i t s a ∧ ∀ j', actProj j' a = acts j') →
    AdmissibleAct i t s (combine acts)
  actProj_combine : ∀ (i : family.Index) (t : ℕ),
    t < actSteps splitHorizon includeTerminalAct →
    ∀ (s : (family.world i).State),
    ExactReachableAct (family.world i) (family.start i) (AdmissibleAct i) t s →
    ∀ (acts : (j : Fin k) → ActChan j),
    (∃ a : Kernel.Act iface, AdmissibleAct i t s a ∧ ∀ j', actProj j' a = acts j') →
    ∀ (j : Fin k), actProj j (combine acts) = acts j
  nonInterfering : ∀ (j : Fin k) (i : family.Index) (t : ℕ), t < splitHorizon →
    ∀ (s : (family.world i).State),
    ExactReachableAct (family.world i) (family.start i) (AdmissibleAct i) t s →
    ∀ (a : Kernel.Act iface), AdmissibleAct i t s a →
      stateProj j i ((family.world i).step s a) =
        stepChan j i (stateProj j i s) (actProj j a)
  MemEquiv : (j : Fin k) → (seed : Seed) → (i : family.Index) → (t : ℕ) →
    ((member j).agent seed).Memory → ((member j).agent seed).Memory → Prop
  memEquiv_init : ∀ (j : Fin k) (seed : Seed) (i : family.Index),
    MemEquiv j seed i 0 ((member j).agent seed).initial ((member j).agent seed).initial
  channelLocal : ∀ (j : Fin k) (seed : Seed), seed ∈ spec.dist.support →
    ∀ (i : family.Index) (t : ℕ), t < actSteps splitHorizon includeTerminalAct →
    ∀ (m₁ m₂ : ((member j).agent seed).Memory) (s₁ s₂ : (family.world i).State),
    ExactReachableAct (family.world i) (family.start i) (AdmissibleAct i) t s₁ →
    ExactReachableAct (family.world i) (family.start i) (AdmissibleAct i) t s₂ →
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
    ValidTraceWithinAct (family.world i) (family.start i) (AdmissibleAct i)
      splitHorizon includeTerminalAct tr →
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

theorem ExpectedRegretParallelChannelFactorization.isParallelProductMixture {Seed : Type}
    {iface : Interface} {family : WorldClass iface} {spec : ExpectedRegretSpec Seed iface family}
    {maxHorizon : ℕ} {constituents : UncomposedConstituents iface}
    (split : ExpectedRegretParallelChannelFactorization spec maxHorizon constituents) :
    IsParallelProductMixture constituents spec.dist split.parallelProduct := by
  intro seed hs
  let mem : Fin split.k → constituents.ConstituentId :=
    fun j => Classical.choose (split.memberMix j seed hs)
  have hFun : (fun j => (split.member j).agent seed) = fun j => constituents.agent (mem j) :=
    funext fun j => Classical.choose_spec (split.memberMix j seed hs)
  refine ⟨split.k, mem, split.ActChan, split.actProj, split.combine, ?_⟩
  change parallelProductAgentK (fun j => (split.member j).agent seed)
    split.ActChan split.actProj split.combine = _
  rw [hFun]

theorem ExpectedRegretParallelChannelFactorization.parallelProduct_meets {Seed : Type}
    {iface : Interface} {family : WorldClass iface} {spec : ExpectedRegretSpec Seed iface family}
    {maxHorizon : ℕ} {constituents : UncomposedConstituents iface}
    (split : ExpectedRegretParallelChannelFactorization spec maxHorizon constituents) :
    MeetsExpectedRegret (spec.upTo maxHorizon) split.parallelProduct := by
  rw [meetsExpectedRegret_upTo_iff]
  intro i h hMin hLe
  have hPoint : ∀ seed ∈ spec.dist.support,
      spec.regret i h
          (traceOf (family.world i) (split.parallelProduct.agent seed) (family.start i)) ≤
        split.jointRegret i h (fun j =>
          (fun t : Fin (split.splitHorizon + 1) =>
            split.stateProj j i (traceOf (family.world i) ((split.member j).agent seed)
              (family.start i) t.val).1,
           fun t : Fin (actSteps split.splitHorizon split.includeTerminalAct) =>
            split.actProj j (traceOf (family.world i) ((split.member j).agent seed)
              (family.start i) t.val).2)) := by
    intro seed hs
    obtain ⟨hValid, hChans⟩ := parallelProductAgentK_chanTrace_eq_within
      (fun j => (split.member j).agent seed) split.ActChan split.actProj split.combine
      (family.world i) (family.start i) split.splitHorizon split.includeTerminalAct
      (split.AdmissibleAct i) (fun j => split.StateChan j i) (fun j => split.stateProj j i)
      (fun j => split.stepChan j i)
      (fun j => split.constituentAdmissible j seed hs i) (split.jointRealizable seed hs i)
      (split.combineAdmissible i) (split.actProj_combine i)
      (fun j => split.nonInterfering j i) (fun j => split.MemEquiv j seed i)
      (fun j => split.memEquiv_init j seed i) (fun j => split.channelLocal j seed hs i)
    have hLeJoint := split.regretLeJoint i h hMin hLe
      (traceOf (family.world i) (split.parallelProduct.agent seed) (family.start i)) hValid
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
              (family.start i) t.val).2)) :=
      funext hChans
    rwa [hEq] at hLeJoint
  exact le_trans (spec.dist.expect_mono hPoint) (split.jointExpectBound i h hMin hLe)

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
  AdmissibleAct := split.AdmissibleAct
  ActChan := split.ActChan
  actProj := split.actProj
  combine := split.combine
  StateChan := split.StateChan
  stateProj := split.stateProj
  stepChan := split.stepChan
  constituentAdmissible := split.constituentAdmissible
  jointRealizable := split.jointRealizable
  combineAdmissible := split.combineAdmissible
  actProj_combine := split.actProj_combine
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
  cutoffPos : 0 < cutoff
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
  naiveWiringCovers : scope = .compositional →
    NaiveWiringCoversDistinct family horizon naiveWiring
  nonDecomposable : scope = .compositional →
    ExpectedRegretNonDecomposableOver (spec.upTo horizon) constituents
  nonFactorized : scope = .compositional →
    ExpectedRegretNonFactorizedOver spec horizon constituents

theorem StochasticExpectedRegretResult.beatsUnionRivalMixture_traceEq {Seed : Type}
    {iface : Interface} {scope : Frame2Scope} {family : WorldClass iface}
    {spec : ExpectedRegretSpec Seed iface family} {Within : Kernel.Agent iface → Prop}
    {cutoff horizon freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PublicSolverClass iface Within}
    {constituents : UncomposedConstituents iface}
    {naiveWiring : SoundNaiveWiring iface Within constituents}
    {candidate : SeededAgent Seed iface}
    (res : StochasticExpectedRegretResult scope family spec Within cutoff horizon freezeWindow
      requirePerceiving publicSolvers constituents naiveWiring candidate)
    (RivalSeed : Type) (rivalDist : SeedDist RivalSeed) (rival : SeededAgent RivalSeed iface)
    (hMix : ∀ seed ∈ rivalDist.support, ∃ r : Kernel.Agent iface,
      IsActiveRival scope family Within cutoff freezeWindow requirePerceiving
        publicSolvers constituents naiveWiring r ∧
      ∀ index, traceOf (family.world index) r (family.start index) =
        traceOf (family.world index) (rival.agent seed) (family.start index)) :
    ¬ MeetsExpectedRegret ((spec.withDist rivalDist).upTo horizon) rival := by
  let := Classical.propDecidable
  let wrapped : SeededAgent RivalSeed iface :=
    ⟨fun s =>
      if hs : s ∈ rivalDist.support then Classical.choose (hMix s hs) else rival.agent s⟩
  intro hMet
  refine res.beatsUnionRivalMixture RivalSeed rivalDist wrapped (fun s hs => ?_) ?_
  · simp only [wrapped, hs, ↓reduceDIte]
    exact (Classical.choose_spec (hMix s hs)).1
  · rw [meetsExpectedRegret_upTo_iff] at hMet ⊢
    intro index h hMin hLe
    have hEq : rivalDist.expect (fun s =>
        spec.regret index h
          (traceOf (family.world index) (wrapped.agent s) (family.start index))) =
      rivalDist.expect (fun s =>
        spec.regret index h
          (traceOf (family.world index) (rival.agent s) (family.start index))) := by
      refine rivalDist.expect_congr fun s hs => ?_
      simp only [wrapped, hs, ↓reduceDIte]
      rw [(Classical.choose_spec (hMix s hs)).2 index]
    dsimp only [ExpectedRegretSpec.withDist]
    rw [hEq]
    exact hMet index h hMin hLe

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

theorem StochasticExpectedRegretResult.beatsExternallyFrozen {Seed : Type} {iface : Interface}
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
    (frozen : ∀ seed ∈ rivalDist.support,
      IsExternallyFrozenRival Within cutoff freezeWindow (rival.agent seed)) :
    ¬ MeetsExpectedRegret ((spec.withDist rivalDist).upTo horizon) rival :=
  res.beatsUnionRivalMixture RivalSeed rivalDist rival fun s hs =>
    Or.inr (Or.inr (Or.inr (Or.inl (frozen s hs))))

theorem StochasticExpectedRegretResult.beatsFreezeAt_le {Seed : Type} {iface : Interface}
    {scope : Frame2Scope} {family : WorldClass iface}
    {spec : ExpectedRegretSpec Seed iface family} {Within : Kernel.Agent iface → Prop}
    {cutoff horizon freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PublicSolverClass iface Within}
    {constituents : UncomposedConstituents iface}
    {naiveWiring : SoundNaiveWiring iface Within constituents}
    {candidate : SeededAgent Seed iface}
    (res : StochasticExpectedRegretResult scope family spec Within cutoff horizon freezeWindow
      requirePerceiving publicSolvers constituents naiveWiring candidate)
    {t : ℕ} (ht : t ≤ cutoff) (RivalSeed : Type) (rivalDist : SeedDist RivalSeed)
    (rival : SeededAgent RivalSeed iface)
    (fits : ∀ seed ∈ rivalDist.support, Within (rival.agent seed)) :
    ¬ MeetsExpectedRegret ((spec.withDist rivalDist).upTo horizon)
      ⟨fun s => freezeAt t (rival.agent s)⟩ := by
  intro hMet
  let wrapped : SeededAgent RivalSeed iface :=
    ⟨fun s => freezeWindowAt t 0 (rival.agent s)
      (fun mem _ _ curr => ((rival.agent s).act mem curr).1)⟩
  refine res.beatsExternallyFrozen RivalSeed rivalDist wrapped
    (fun s hs => ⟨rival.agent s, fits s hs, t, ht, 0, Nat.zero_le freezeWindow,
      fun mem _ _ curr => ((rival.agent s).act mem curr).1, rfl⟩) ?_
  intro index h hMin
  have hEq : rivalDist.expect (fun s => ((spec.withDist rivalDist).upTo horizon).regret index h
      (traceOf (family.world index) (wrapped.agent s) (family.start index))) =
    rivalDist.expect (fun s => ((spec.withDist rivalDist).upTo horizon).regret index h
      (traceOf (family.world index) (freezeAt t (rival.agent s)) (family.start index))) :=
    rivalDist.expect_congr fun s _ =>
      congrArg _ (freezeAt_trace_eq_freezeWindowAt (family.world index) (family.start index)
        t (rival.agent s)).symm
  change rivalDist.expect _ ≤ _
  rw [hEq]
  exact hMet index h hMin

theorem StochasticExpectedRegretResult.beatsFreezeAt {Seed : Type} {iface : Interface}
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
    (fits : ∀ seed ∈ rivalDist.support, Within (rival.agent seed)) :
    ¬ MeetsExpectedRegret ((spec.withDist rivalDist).upTo horizon)
      ⟨fun s => freezeAt cutoff (rival.agent s)⟩ :=
  res.beatsFreezeAt_le le_rfl RivalSeed rivalDist rival fits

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
    ¬ MeetsExpectedRegret ((spec.withDist rivalDist).upTo horizon) rival := by
  intro hMet
  let wrapped : SeededAgent RivalSeed iface :=
    ⟨fun s => freezeWindowAt cutoff w (rival.agent s) (freezeWindowPostPolicy (rival.agent s) w)⟩
  refine res.beatsExternallyFrozen RivalSeed rivalDist wrapped
    (fun s hs => ⟨rival.agent s, fits s hs, cutoff, le_rfl, w, hw,
      freezeWindowPostPolicy (rival.agent s) w, rfl⟩) ?_
  intro index h hMin
  have hEq : rivalDist.expect (fun s => ((spec.withDist rivalDist).upTo horizon).regret index h
      (traceOf (family.world index) (wrapped.agent s) (family.start index))) =
    rivalDist.expect (fun s => ((spec.withDist rivalDist).upTo horizon).regret index h
      (traceOf (family.world index) (rival.agent s) (family.start index))) :=
    rivalDist.expect_congr fun s hs =>
      congrArg _ (freezeWindowAt_trace_eq_of_freezes (frozen s hs) index)
  change rivalDist.expect _ ≤ _
  rw [hEq]
  exact hMet index h hMin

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
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hScope, hNaive s hs⟩))))))

theorem StochasticExpectedRegretResult.beatsUncoupledRouter {Seed : Type} {iface : Interface}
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
    (hRouter : IsUncoupledRouterMixture constituents rivalDist rival) :
    ¬ MeetsExpectedRegret ((spec.withDist rivalDist).upTo horizon) rival :=
  res.beatsUnionRivalMixture RivalSeed rivalDist rival fun s hs =>
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hScope, hRouter s hs⟩))))))

theorem StochasticExpectedRegretResult.beatsParallelProduct {Seed : Type} {iface : Interface}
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
    (hProd : IsParallelProductMixture constituents rivalDist rival) :
    ¬ MeetsExpectedRegret ((spec.withDist rivalDist).upTo horizon) rival :=
  res.beatsUnionRivalMixture_traceEq RivalSeed rivalDist rival fun s hs => by
    obtain ⟨router, hRouter, hTr⟩ := (hProd s hs).exists_traceEq_uncoupledRouter
    exact ⟨router,
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hScope, hRouter⟩)))))),
      fun index => hTr (family.world index) (family.start index)⟩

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

theorem StochasticExpectedRegretResult.refuses_uncoupledRouter {Seed : Type} {iface : Interface}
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
    (hRouter : IsUncoupledRouterMixture constituents spec.dist candidate) : False :=
  res.beatsUncoupledRouter hScope Seed spec.dist candidate hRouter (res.candidateMeets.upTo horizon)

theorem StochasticExpectedRegretResult.refuses_parallelProduct {Seed : Type} {iface : Interface}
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
    (hProd : IsParallelProductMixture constituents spec.dist candidate) : False :=
  res.beatsParallelProduct hScope Seed spec.dist candidate hProd (res.candidateMeets.upTo horizon)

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
  AdmissibleAct : (i : family.Index) → ℕ → (family.world i).State → Kernel.Act iface → Prop
  ActChan : Fin k → Type
  actProj : (j : Fin k) → Kernel.Act iface → ActChan j
  combine : ((j : Fin k) → ActChan j) → Kernel.Act iface
  StateChan : Fin k → family.Index → Type
  stateProj : (j : Fin k) → (i : family.Index) → (family.world i).State → StateChan j i
  stepChan : (j : Fin k) → (i : family.Index) → StateChan j i → ActChan j → StateChan j i
  constituentAdmissible : ∀ (j : Fin k) (seed : Seed), seed ∈ spec.dist.support →
    ∀ (i : family.Index) (t : ℕ), t < splitHorizon →
    AdmissibleAct i t
      (Kernel.stateAt (family.world i) ((member j).agent seed) (family.start i) t)
      (Kernel.actionAt (family.world i) ((member j).agent seed) (family.start i) t)
  jointRealizable : ∀ (seed : Seed), seed ∈ spec.dist.support →
    ∀ (i : family.Index) (t : ℕ), t < actSteps splitHorizon includeTerminalAct →
    ∀ (s : (family.world i).State),
    ExactReachableAct (family.world i) (family.start i) (AdmissibleAct i) t s →
    (∀ j, stateProj j i s = stateProj j i
      (Kernel.stateAt (family.world i) ((member j).agent seed) (family.start i) t)) →
    ∃ a : Kernel.Act iface, AdmissibleAct i t s a ∧
      ∀ j, actProj j a = actProj j
        (Kernel.actionAt (family.world i) ((member j).agent seed) (family.start i) t)
  combineAdmissible : ∀ (i : family.Index) (t : ℕ),
    t < actSteps splitHorizon includeTerminalAct →
    ∀ (s : (family.world i).State),
    ExactReachableAct (family.world i) (family.start i) (AdmissibleAct i) t s →
    ∀ (acts : (j : Fin k) → ActChan j),
    (∃ a : Kernel.Act iface, AdmissibleAct i t s a ∧ ∀ j', actProj j' a = acts j') →
    AdmissibleAct i t s (combine acts)
  actProj_combine : ∀ (i : family.Index) (t : ℕ),
    t < actSteps splitHorizon includeTerminalAct →
    ∀ (s : (family.world i).State),
    ExactReachableAct (family.world i) (family.start i) (AdmissibleAct i) t s →
    ∀ (acts : (j : Fin k) → ActChan j),
    (∃ a : Kernel.Act iface, AdmissibleAct i t s a ∧ ∀ j', actProj j' a = acts j') →
    ∀ (j : Fin k), actProj j (combine acts) = acts j
  nonInterfering : ∀ (j : Fin k) (i : family.Index) (t : ℕ), t < splitHorizon →
    ∀ (s : (family.world i).State),
    ExactReachableAct (family.world i) (family.start i) (AdmissibleAct i) t s →
    ∀ (a : Kernel.Act iface), AdmissibleAct i t s a →
      stateProj j i ((family.world i).step s a) =
        stepChan j i (stateProj j i s) (actProj j a)
  MemEquiv : (j : Fin k) → (seed : Seed) → (i : family.Index) → (t : ℕ) →
    ((member j).agent seed).Memory → ((member j).agent seed).Memory → Prop
  memEquiv_init : ∀ (j : Fin k) (seed : Seed) (i : family.Index),
    MemEquiv j seed i 0 ((member j).agent seed).initial ((member j).agent seed).initial
  channelLocal : ∀ (j : Fin k) (seed : Seed), seed ∈ spec.dist.support →
    ∀ (i : family.Index) (t : ℕ), t < actSteps splitHorizon includeTerminalAct →
    ∀ (m₁ m₂ : ((member j).agent seed).Memory) (s₁ s₂ : (family.world i).State),
    ExactReachableAct (family.world i) (family.start i) (AdmissibleAct i) t s₁ →
    ExactReachableAct (family.world i) (family.start i) (AdmissibleAct i) t s₂ →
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
    ValidTraceWithinAct (family.world i) (family.start i) (AdmissibleAct i)
      splitHorizon includeTerminalAct tr →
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

theorem HighProbParallelChannelFactorization.isParallelProductMixture {Seed : Type}
    {iface : Interface} {family : WorldClass iface} {spec : HighProbSpec Seed iface family}
    {constituents : UncomposedConstituents iface}
    (split : HighProbParallelChannelFactorization spec constituents) :
    IsParallelProductMixture constituents spec.dist split.parallelProduct := by
  intro seed hs
  let mem : Fin split.k → constituents.ConstituentId :=
    fun j => Classical.choose (split.memberMix j seed hs)
  have hFun : (fun j => (split.member j).agent seed) = fun j => constituents.agent (mem j) :=
    funext fun j => Classical.choose_spec (split.memberMix j seed hs)
  refine ⟨split.k, mem, split.ActChan, split.actProj, split.combine, ?_⟩
  change parallelProductAgentK (fun j => (split.member j).agent seed)
    split.ActChan split.actProj split.combine = _
  rw [hFun]

theorem HighProbParallelChannelFactorization.parallelProduct_meets {Seed : Type}
    {iface : Interface} {family : WorldClass iface} {spec : HighProbSpec Seed iface family}
    {constituents : UncomposedConstituents iface}
    (split : HighProbParallelChannelFactorization spec constituents) :
    MeetsHighProb spec split.parallelProduct := by
  intro i
  refine le_trans (spec.dist.failProb_mono fun seed hs hNotGoal => ?_) (split.jointSmallFailure i)
  intro hJoint
  apply hNotGoal
  obtain ⟨hValid, hChans⟩ := parallelProductAgentK_chanTrace_eq_within
    (fun j => (split.member j).agent seed) split.ActChan split.actProj split.combine
    (family.world i) (family.start i) split.splitHorizon split.includeTerminalAct
    (split.AdmissibleAct i) (fun j => split.StateChan j i) (fun j => split.stateProj j i)
    (fun j => split.stepChan j i)
    (fun j => split.constituentAdmissible j seed hs i) (split.jointRealizable seed hs i)
    (split.combineAdmissible i) (split.actProj_combine i)
    (fun j => split.nonInterfering j i) (fun j => split.MemEquiv j seed i)
    (fun j => split.memEquiv_init j seed i) (fun j => split.channelLocal j seed hs i)
  refine split.goalOfChannels i _ hValid ?_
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
            (family.start i) t.val).2)) :=
    funext hChans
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
  cutoffPos : 0 < cutoff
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
  naiveWiringCovers : scope = .compositional →
    NaiveWiringCoversDistinct family spec.horizon naiveWiring
  nonDecomposable : scope = .compositional → HighProbNonDecomposableOver spec constituents
  nonFactorized : scope = .compositional → HighProbNonFactorizedOver spec constituents

theorem StochasticHighProbResult.beatsUnionRivalMixture_traceEq {Seed : Type} {iface : Interface}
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
    (hMix : ∀ seed ∈ rivalDist.support, ∃ r : Kernel.Agent iface,
      IsActiveRival scope family Within cutoff freezeWindow requirePerceiving
        publicSolvers constituents naiveWiring r ∧
      ∀ index, traceOf (family.world index) r (family.start index) =
        traceOf (family.world index) (rival.agent seed) (family.start index)) :
    ¬ MeetsHighProb (spec.withDist rivalDist) rival := by
  let := Classical.propDecidable
  let wrapped : SeededAgent RivalSeed iface :=
    ⟨fun s =>
      if hs : s ∈ rivalDist.support then Classical.choose (hMix s hs) else rival.agent s⟩
  intro hMet
  refine res.beatsUnionRivalMixture RivalSeed rivalDist wrapped (fun s hs => ?_) ?_
  · simp only [wrapped, hs, ↓reduceDIte]
    exact (Classical.choose_spec (hMix s hs)).1
  · intro index
    refine le_trans (rivalDist.failProb_mono fun s hs hNot => ?_) (hMet index)
    simp only [wrapped, hs, ↓reduceDIte] at hNot
    rwa [(Classical.choose_spec (hMix s hs)).2 index] at hNot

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

theorem StochasticHighProbResult.beatsExternallyFrozen {Seed : Type} {iface : Interface}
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
    (frozen : ∀ seed ∈ rivalDist.support,
      IsExternallyFrozenRival Within cutoff freezeWindow (rival.agent seed)) :
    ¬ MeetsHighProb (spec.withDist rivalDist) rival :=
  res.beatsUnionRivalMixture RivalSeed rivalDist rival fun s hs =>
    Or.inr (Or.inr (Or.inr (Or.inl (frozen s hs))))

theorem StochasticHighProbResult.beatsFreezeAt_le {Seed : Type} {iface : Interface}
    {scope : Frame2Scope} {family : WorldClass iface}
    {spec : HighProbSpec Seed iface family} {Within : Kernel.Agent iface → Prop}
    {cutoff freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PublicSolverClass iface Within}
    {constituents : UncomposedConstituents iface}
    {naiveWiring : SoundNaiveWiring iface Within constituents}
    {candidate : SeededAgent Seed iface}
    (res : StochasticHighProbResult scope family spec Within cutoff freezeWindow
      requirePerceiving publicSolvers constituents naiveWiring candidate)
    {t : ℕ} (ht : t ≤ cutoff) (RivalSeed : Type) (rivalDist : SeedDist RivalSeed)
    (rival : SeededAgent RivalSeed iface)
    (fits : ∀ seed ∈ rivalDist.support, Within (rival.agent seed)) :
    ¬ MeetsHighProb (spec.withDist rivalDist) ⟨fun s => freezeAt t (rival.agent s)⟩ := by
  intro hMet
  let wrapped : SeededAgent RivalSeed iface :=
    ⟨fun s => freezeWindowAt t 0 (rival.agent s)
      (fun mem _ _ curr => ((rival.agent s).act mem curr).1)⟩
  refine res.beatsExternallyFrozen RivalSeed rivalDist wrapped
    (fun s hs => ⟨rival.agent s, fits s hs, t, ht, 0, Nat.zero_le freezeWindow,
      fun mem _ _ curr => ((rival.agent s).act mem curr).1, rfl⟩) ?_
  intro index
  refine le_trans (rivalDist.failProb_mono fun s _ hNot => ?_) (hMet index)
  rwa [freezeAt_trace_eq_freezeWindowAt]

theorem StochasticHighProbResult.beatsFreezeAt {Seed : Type} {iface : Interface}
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
    (fits : ∀ seed ∈ rivalDist.support, Within (rival.agent seed)) :
    ¬ MeetsHighProb (spec.withDist rivalDist) ⟨fun s => freezeAt cutoff (rival.agent s)⟩ :=
  res.beatsFreezeAt_le le_rfl RivalSeed rivalDist rival fits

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
    ¬ MeetsHighProb (spec.withDist rivalDist) rival := by
  intro hMet
  let wrapped : SeededAgent RivalSeed iface :=
    ⟨fun s => freezeWindowAt cutoff w (rival.agent s) (freezeWindowPostPolicy (rival.agent s) w)⟩
  refine res.beatsExternallyFrozen RivalSeed rivalDist wrapped
    (fun s hs => ⟨rival.agent s, fits s hs, cutoff, le_rfl, w, hw,
      freezeWindowPostPolicy (rival.agent s) w, rfl⟩) ?_
  intro index
  refine le_trans (rivalDist.failProb_mono fun s hs hNot => ?_) (hMet index)
  rwa [freezeWindowAt_trace_eq_of_freezes (frozen s hs) index] at hNot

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
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hScope, hNaive s hs⟩))))))

theorem StochasticHighProbResult.beatsUncoupledRouter {Seed : Type} {iface : Interface}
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
    (hRouter : IsUncoupledRouterMixture constituents rivalDist rival) :
    ¬ MeetsHighProb (spec.withDist rivalDist) rival :=
  res.beatsUnionRivalMixture RivalSeed rivalDist rival fun s hs =>
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hScope, hRouter s hs⟩))))))

theorem StochasticHighProbResult.beatsParallelProduct {Seed : Type} {iface : Interface}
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
    (hProd : IsParallelProductMixture constituents rivalDist rival) :
    ¬ MeetsHighProb (spec.withDist rivalDist) rival :=
  res.beatsUnionRivalMixture_traceEq RivalSeed rivalDist rival fun s hs => by
    obtain ⟨router, hRouter, hTr⟩ := (hProd s hs).exists_traceEq_uncoupledRouter
    exact ⟨router,
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hScope, hRouter⟩)))))),
      fun index => hTr (family.world index) (family.start index)⟩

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

theorem StochasticHighProbResult.refuses_uncoupledRouter {Seed : Type} {iface : Interface}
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
    (hRouter : IsUncoupledRouterMixture constituents spec.dist candidate) : False :=
  res.beatsUncoupledRouter hScope Seed spec.dist candidate hRouter res.candidateMeets

theorem StochasticHighProbResult.refuses_parallelProduct {Seed : Type} {iface : Interface}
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
    (hProd : IsParallelProductMixture constituents spec.dist candidate) : False :=
  res.beatsParallelProduct hScope Seed spec.dist candidate hProd res.candidateMeets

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
    (scope : Frame2Scope) (family : WorldClass iface)
    (horizon : ℚ → ℕ)
    (Goal : (δ : ℚ) → (index : family.Index) →
      (ℕ → (family.world index).State × Kernel.Act iface) → Prop)
    (withinHorizon : ∀ (δ : ℚ) (index : family.Index)
      (tr₁ tr₂ : ℕ → (family.world index).State × Kernel.Act iface),
      (∀ t, t ≤ horizon δ → tr₁ t = tr₂ t) → Goal δ index tr₁ → Goal δ index tr₂)
    (sameWorld : ∀ (δ : ℚ) (first second : family.Index)
      (hw : family.world first = family.world second),
      hw ▸ family.start first = family.start second →
      ∀ trace : ℕ → (family.world first).State × Kernel.Act iface,
        Goal δ first trace → Goal δ second (hw ▸ trace))
    (maxFailBound : ℚ)
    (Seed : ℚ → Type)
    (dist : ∀ δ, 0 < δ → δ ≤ maxFailBound → SeedDist (Seed δ))
    (Within : ℚ → Kernel.Agent iface → Prop)
    (cutoff freezeWindow : ℚ → ℕ) (requirePerceiving : Bool)
    (publicSolvers : (δ : ℚ) → PublicSolverClass iface (Within δ))
    (constituents : UncomposedConstituents iface)
    (naiveWiring : (δ : ℚ) → SoundNaiveWiring iface (Within δ) constituents)
    (candidate : ∀ δ, SeededAgent (Seed δ) iface) : Prop where
  maxFailBoundPos : 0 < maxFailBound
  maxFailBoundLtOne : maxFailBound < 1
  cutoffPos : ∀ (δ : ℚ), 0 < δ → δ ≤ maxFailBound → 0 < cutoff δ
  atDelta : ∀ (δ : ℚ) (hPos : 0 < δ) (hLe : δ ≤ maxFailBound),
    StochasticHighProbResult scope family
      ⟨dist δ hPos hLe, horizon δ, δ, hPos, lt_of_le_of_lt hLe maxFailBoundLtOne, Goal δ,
        withinHorizon δ, sameWorld δ⟩
      (Within δ) (cutoff δ) (freezeWindow δ) requirePerceiving
      (publicSolvers δ) constituents (naiveWiring δ) (candidate δ)

private theorem finSum_le_mul_const {k : ℕ} {f : Fin k → ℚ} {c : ℚ}
    (hf : ∀ j, f j ≤ c) : finSum f ≤ (k : ℚ) * c := by
  induction k with
  | zero =>
    simp [finSum]
  | succ k ih =>
    change f 0 + finSum (fun j : Fin k => f j.succ) ≤ ((k + 1 : ℕ) : ℚ) * c
    rw [Nat.cast_succ, add_mul, one_mul, add_comm ((k : ℚ) * c) c]
    exact add_le_add (hf 0) (ih fun j => hf j.succ)

theorem fixedHorizon_pac_finite_collapses_to_det {iface : Interface}
    {family : WorldClass iface} {M : ℕ} (enum : Fin M → family.Index)
    (surj : Function.Surjective enum)
    {Goal : (index : family.Index) →
      (ℕ → (family.world index).State × Kernel.Act iface) → Prop}
    {maxFailBound : ℚ} (hMaxPos : 0 < maxFailBound)
    {Seed : ℚ → Type}
    {dist : ∀ δ, 0 < δ → δ ≤ maxFailBound → SeedDist (Seed δ)}
    {candidate : ∀ δ, SeededAgent (Seed δ) iface}
    (hPac : ∀ (δ : ℚ) (hPos : 0 < δ) (hLe : δ ≤ maxFailBound) (index : family.Index),
      (dist δ hPos hLe).failProb (fun s =>
        ¬ Goal index (traceOf (family.world index) ((candidate δ).agent s)
          (family.start index))) ≤ δ) :
    ∃ (δ : ℚ) (s : Seed δ), ∀ index : family.Index,
      Goal index (traceOf (family.world index) ((candidate δ).agent s)
        (family.start index)) := by
  have hM1Pos : (0 : ℚ) < (M : ℚ) + 1 := by
    have hNonneg : (0 : ℚ) ≤ (M : ℚ) := Nat.cast_nonneg M
    exact add_pos_of_nonneg_of_pos hNonneg zero_lt_one
  let invM1 : ℚ := (1 : ℚ) / ((M : ℚ) + 1)
  have hInvPos : 0 < invM1 := div_pos zero_lt_one hM1Pos
  let δ : ℚ := min maxFailBound invM1
  have hDeltaPos : 0 < δ := lt_min hMaxPos hInvPos
  have hDeltaLeMax : δ ≤ maxFailBound := min_le_left _ _
  have hDeltaLeInv : δ ≤ invM1 := min_le_right _ _
  let d := dist δ hDeltaPos hDeltaLeMax
  have hUnion :
      d.failProb (fun s => ∃ j : Fin M,
        ¬ Goal (enum j) (traceOf (family.world (enum j)) ((candidate δ).agent s)
          (family.start (enum j)))) ≤ (M : ℚ) * δ := by
    refine le_trans (d.failProb_finExists_le _) ?_
    exact finSum_le_mul_const fun j => hPac δ hDeltaPos hDeltaLeMax (enum j)
  have hMulLtOne : (M : ℚ) * δ < 1 := by
    have hLe : (M : ℚ) * δ ≤ (M : ℚ) * invM1 :=
      mul_le_mul_of_nonneg_left hDeltaLeInv (Nat.cast_nonneg M)
    have hStep : (M : ℚ) * invM1 < 1 := by
      have hLt : (M : ℚ) < (M : ℚ) + 1 := lt_add_one (M : ℚ)
      have hDiv : (M : ℚ) / ((M : ℚ) + 1) < ((M : ℚ) + 1) / ((M : ℚ) + 1) :=
        div_lt_div_of_pos_right hLt hM1Pos
      rw [div_self (ne_of_gt hM1Pos)] at hDiv
      dsimp only [invM1]
      rwa [mul_one_div]
    exact lt_of_le_of_lt hLe hStep
  have hNotAllFail : ¬ (∀ s ∈ d.support, ∃ j : Fin M,
      ¬ Goal (enum j) (traceOf (family.world (enum j)) ((candidate δ).agent s)
        (family.start (enum j)))) := by
    intro hAll
    have hOneLe : (1 : ℚ) ≤ (M : ℚ) * δ := by
      rw [← d.failProb_univ]
      exact le_trans (d.failProb_mono fun s hs _ => hAll s hs) hUnion
    exact not_lt_of_ge hOneLe hMulLtOne
  have hExists : ∃ s ∈ d.support, ∀ j : Fin M,
      Goal (enum j) (traceOf (family.world (enum j)) ((candidate δ).agent s)
        (family.start (enum j))) := by
    apply Classical.byContradiction
    intro hNone
    apply hNotAllFail
    intro s hs
    apply Classical.byContradiction
    intro hNoJ
    exact hNone ⟨s, hs, fun j => Classical.byContradiction fun hFail => hNoJ ⟨j, hFail⟩⟩
  obtain ⟨s, _, hGood⟩ := hExists
  refine ⟨δ, s, fun index => ?_⟩
  obtain ⟨j, rfl⟩ := surj index
  exact hGood j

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
      PolyAction.Legal mask (combine mask acts)) :
    PolyAgent piface where
  Memory := (j : Fin k) → (agents j).Memory
  initial := fun j => (agents j).initial
  act mem percept :=
    (combine percept.available (fun j => actProj j ((agents j).act (mem j) percept).1),
      fun j => ((agents j).act (mem j) percept).2)
  legal _ percept := combineLegal percept.available _

theorem parallelProductPolyAgentK_experienceFree {piface : PolyInterface} {k : ℕ}
    (agents : (j : Fin k) → PolyAgent piface)
    (ActChan : Fin k → Type)
    (actProj : (j : Fin k) → PolyAction piface → ActChan j)
    (combine : ActionMask piface.maxActions → ((j : Fin k) → ActChan j) → PolyAction piface)
    (combineLegal : ∀ (mask : ActionMask piface.maxActions) (acts : (j : Fin k) → ActChan j),
      PolyAction.Legal mask (combine mask acts))
    (allFree : ∀ j : Fin k, PolyExperienceFree (agents j)) :
    PolyExperienceFree (parallelProductPolyAgentK agents ActChan actProj combine combineLegal) := by
  let adv : (j : Fin k) → (agents j).Memory → (agents j).Memory :=
    fun j => Classical.choose (allFree j)
  refine ⟨fun mem j => adv j (mem j), fun mem percept => ?_⟩
  funext j
  exact Classical.choose_spec (allFree j) (mem j) percept

theorem parallelProductPolyAgentK_reactive {piface : PolyInterface} {k : ℕ}
    (agents : (j : Fin k) → PolyAgent piface)
    (ActChan : Fin k → Type)
    (actProj : (j : Fin k) → PolyAction piface → ActChan j)
    (combine : ActionMask piface.maxActions → ((j : Fin k) → ActChan j) → PolyAction piface)
    (combineLegal : ∀ (mask : ActionMask piface.maxActions) (acts : (j : Fin k) → ActChan j),
      PolyAction.Legal mask (combine mask acts))
    (allReact : ∀ j : Fin k, PolyReactive (agents j)) :
    PolyReactive (parallelProductPolyAgentK agents ActChan actProj combine combineLegal) := by
  let rule : (j : Fin k) → PolyPercept piface → PolyAction piface :=
    fun j => Classical.choose (allReact j)
  refine ⟨fun percept => combine percept.available (fun j => actProj j (rule j percept)),
    fun mem percept => ?_⟩
  change combine percept.available (fun j => actProj j ((agents j).act (mem j) percept).1) =
    combine percept.available (fun j => actProj j (rule j percept))
  congr 1
  funext j
  exact congrArg (actProj j) (Classical.choose_spec (allReact j) (mem j) percept)

def IsPolyConstituentParallelProduct {piface : PolyInterface}
    (constituents : PolyUncomposedConstituents piface) (agent : PolyAgent piface) : Prop :=
  ∃ (k : ℕ) (member : Fin k → constituents.ConstituentId)
    (ActChan : Fin k → Type)
    (actProj : (j : Fin k) → PolyAction piface → ActChan j)
    (combine : ActionMask piface.maxActions → ((j : Fin k) → ActChan j) → PolyAction piface)
    (combineLegal : ∀ (mask : ActionMask piface.maxActions) (acts : (j : Fin k) → ActChan j),
      PolyAction.Legal mask (combine mask acts)),
    agent = parallelProductPolyAgentK (fun j => constituents.agent (member j))
      ActChan actProj combine combineLegal

theorem IsPolyConstituentParallelProduct.experienceFree {piface : PolyInterface}
    {constituents : PolyUncomposedConstituents piface} {agent : PolyAgent piface}
    (hProd : IsPolyConstituentParallelProduct constituents agent)
    (allFree : ∀ c : constituents.ConstituentId, PolyExperienceFree (constituents.agent c)) :
    PolyExperienceFree agent := by
  rcases hProd with ⟨k, member, ActChan, actProj, combine, combineLegal, rfl⟩
  exact parallelProductPolyAgentK_experienceFree (fun j => constituents.agent (member j))
    ActChan actProj combine combineLegal fun j => allFree (member j)

theorem IsPolyConstituentParallelProduct.reactive {piface : PolyInterface}
    {constituents : PolyUncomposedConstituents piface} {agent : PolyAgent piface}
    (hProd : IsPolyConstituentParallelProduct constituents agent)
    (allReact : ∀ c : constituents.ConstituentId, PolyReactive (constituents.agent c)) :
    PolyReactive agent := by
  rcases hProd with ⟨k, member, ActChan, actProj, combine, combineLegal, rfl⟩
  exact parallelProductPolyAgentK_reactive (fun j => constituents.agent (member j))
    ActChan actProj combine combineLegal fun j => allReact (member j)

def uncoupledConstituentRouterPolyK {piface : PolyInterface} {k : ℕ}
    (agents : (j : Fin k) → PolyAgent piface)
    (ActChan : Fin k → Type)
    (actProj : (j : Fin k) → PolyAction piface → ActChan j)
    (stepGate : Fin k → ℕ → PolyPercept piface → Bool)
    (combine : ℕ → PolyPercept piface → ((j : Fin k) → ActChan j) → PolyAction piface)
    (combineLegal : ∀ (step : ℕ) (percept : PolyPercept piface) (acts : (j : Fin k) → ActChan j),
      PolyAction.Legal percept.available (combine step percept acts)) :
    PolyAgent piface where
  Memory := ℕ × ((j : Fin k) → (agents j).Memory)
  initial := (0, fun j => (agents j).initial)
  act mem percept :=
    (combine mem.1 percept (fun j => actProj j ((agents j).act (mem.2 j) percept).1),
      (mem.1 + 1,
        fun j =>
          if stepGate j mem.1 percept then ((agents j).act (mem.2 j) percept).2
          else mem.2 j))
  legal mem percept := combineLegal mem.1 percept _

theorem uncoupledConstituentRouterPolyK_experienceFree {piface : PolyInterface} {k : ℕ}
    (agents : (j : Fin k) → PolyAgent piface)
    (ActChan : Fin k → Type)
    (actProj : (j : Fin k) → PolyAction piface → ActChan j)
    (stepGate : Fin k → ℕ → PolyPercept piface → Bool)
    (combine : ℕ → PolyPercept piface → ((j : Fin k) → ActChan j) → PolyAction piface)
    (combineLegal : ∀ (step : ℕ) (percept : PolyPercept piface) (acts : (j : Fin k) → ActChan j),
      PolyAction.Legal percept.available (combine step percept acts))
    (allMemInv : ∀ (j : Fin k) (m : (agents j).Memory) (p : PolyPercept piface),
      ((agents j).act m p).2 = m) :
    PolyExperienceFree
      (uncoupledConstituentRouterPolyK agents ActChan actProj stepGate combine combineLegal) := by
  refine ⟨fun mem => (mem.1 + 1, mem.2), fun mem percept => ?_⟩
  refine Prod.ext rfl (funext fun j => ?_)
  dsimp only [uncoupledConstituentRouterPolyK]
  cases stepGate j mem.1 percept
  · rfl
  · exact allMemInv j (mem.2 j) percept

theorem uncoupledConstituentRouterPolyK_clocked_experienceFree {piface : PolyInterface} {k : ℕ}
    (agents : (j : Fin k) → PolyAgent piface)
    (ActChan : Fin k → Type)
    (actProj : (j : Fin k) → PolyAction piface → ActChan j)
    (stepGate : Fin k → ℕ → Bool)
    (combine : ℕ → PolyPercept piface → ((j : Fin k) → ActChan j) → PolyAction piface)
    (combineLegal : ∀ (step : ℕ) (percept : PolyPercept piface) (acts : (j : Fin k) → ActChan j),
      PolyAction.Legal percept.available (combine step percept acts))
    (allFree : ∀ j : Fin k, PolyExperienceFree (agents j)) :
    PolyExperienceFree
      (uncoupledConstituentRouterPolyK agents ActChan actProj (fun j step _ => stepGate j step)
        combine combineLegal) := by
  let adv : (j : Fin k) → (agents j).Memory → (agents j).Memory :=
    fun j => Classical.choose (allFree j)
  refine ⟨fun mem => (mem.1 + 1, fun j => if stepGate j mem.1 then adv j (mem.2 j) else mem.2 j),
    fun mem percept => ?_⟩
  refine Prod.ext rfl (funext fun j => ?_)
  dsimp only [uncoupledConstituentRouterPolyK]
  rw [Classical.choose_spec (allFree j) (mem.2 j) percept]

def selectedOnlyConstituentRouterPolyK {piface : PolyInterface} {k : ℕ}
    (agents : (j : Fin k) → PolyAgent piface)
    (route : ℕ → PolyPercept piface → Fin k) :
    PolyAgent piface :=
  uncoupledConstituentRouterPolyK agents (fun _ => PolyAction piface) (fun _ a => a)
    (fun j step percept => decide (j = route step percept))
    (fun step percept acts =>
      let a := acts (route step percept)
      if percept.available.allowed[a.val]'a.isLt = true then a
      else percept.available.firstLegal)
    (fun _ percept _ => by
      dsimp only
      split
      · rename_i h
        exact h
      · exact percept.available.firstLegal_allowed)

theorem selectedOnlyConstituentRouterPolyK_act_fst {piface : PolyInterface} {k : ℕ}
    (agents : (j : Fin k) → PolyAgent piface)
    (route : ℕ → PolyPercept piface → Fin k)
    (mem : (selectedOnlyConstituentRouterPolyK agents route).Memory)
    (percept : PolyPercept piface) :
    ((selectedOnlyConstituentRouterPolyK agents route).act mem percept).1 =
      ((agents (route mem.1 percept)).act (mem.2 (route mem.1 percept)) percept).1 := by
  dsimp only [selectedOnlyConstituentRouterPolyK, uncoupledConstituentRouterPolyK]
  have hLeg : PolyAction.Legal percept.available
      ((agents (route mem.1 percept)).act (mem.2 (route mem.1 percept)) percept).1 :=
    (agents (route mem.1 percept)).legal (mem.2 (route mem.1 percept)) percept
  exact ite_eq_left hLeg

theorem uncoupledConstituentRouterPolyK_alwaysOn_loop {piface : PolyInterface} {k : ℕ}
    (agents : (j : Fin k) → PolyAgent piface)
    (ActChan : Fin k → Type)
    (actProj : (j : Fin k) → PolyAction piface → ActChan j)
    (combine : ActionMask piface.maxActions → ((j : Fin k) → ActChan j) → PolyAction piface)
    (combineLegal : ∀ (mask : ActionMask piface.maxActions) (acts : (j : Fin k) → ActChan j),
      PolyAction.Legal mask (combine mask acts))
    (world : PolyWorld piface) (start : world.State) : ∀ t : ℕ,
    PolyKernel.loop world
      (uncoupledConstituentRouterPolyK agents ActChan actProj (fun _ _ _ => true)
        (fun _ percept acts => combine percept.available acts)
        (fun _ percept acts => combineLegal percept.available acts))
      start t =
      ((PolyKernel.loop world
          (parallelProductPolyAgentK agents ActChan actProj combine combineLegal) start t).1,
       (t, (PolyKernel.loop world
          (parallelProductPolyAgentK agents ActChan actProj combine combineLegal) start t).2))
  | 0 => rfl
  | t + 1 => by
    have ih := uncoupledConstituentRouterPolyK_alwaysOn_loop agents ActChan actProj combine
      combineLegal world start t
    change PolyKernel.interact world
        (uncoupledConstituentRouterPolyK agents ActChan actProj (fun _ _ _ => true)
          (fun _ percept acts => combine percept.available acts)
          (fun _ percept acts => combineLegal percept.available acts))
        (PolyKernel.loop world
          (uncoupledConstituentRouterPolyK agents ActChan actProj (fun _ _ _ => true)
            (fun _ percept acts => combine percept.available acts)
            (fun _ percept acts => combineLegal percept.available acts))
          start t) = _
    rw [ih]
    rfl

theorem uncoupledConstituentRouterPolyK_alwaysOn_trace_eq {piface : PolyInterface} {k : ℕ}
    (agents : (j : Fin k) → PolyAgent piface)
    (ActChan : Fin k → Type)
    (actProj : (j : Fin k) → PolyAction piface → ActChan j)
    (combine : ActionMask piface.maxActions → ((j : Fin k) → ActChan j) → PolyAction piface)
    (combineLegal : ∀ (mask : ActionMask piface.maxActions) (acts : (j : Fin k) → ActChan j),
      PolyAction.Legal mask (combine mask acts))
    (world : PolyWorld piface) (start : world.State) :
    polyTraceOf world
      (uncoupledConstituentRouterPolyK agents ActChan actProj (fun _ _ _ => true)
        (fun _ percept acts => combine percept.available acts)
        (fun _ percept acts => combineLegal percept.available acts))
      start =
      polyTraceOf world
        (parallelProductPolyAgentK agents ActChan actProj combine combineLegal) start := by
  funext t
  have hLoop := uncoupledConstituentRouterPolyK_alwaysOn_loop agents ActChan actProj combine
    combineLegal world start t
  dsimp only [polyTraceOf, PolyKernel.stateAt]
  refine Prod.ext ?_ ?_
  · have hSt := congrArg Prod.fst hLoop
    exact hSt
  · change ((uncoupledConstituentRouterPolyK agents ActChan actProj (fun _ _ _ => true)
        (fun _ percept acts => combine percept.available acts)
        (fun _ percept acts => combineLegal percept.available acts)).act
      (PolyKernel.loop world
        (uncoupledConstituentRouterPolyK agents ActChan actProj (fun _ _ _ => true)
          (fun _ percept acts => combine percept.available acts)
          (fun _ percept acts => combineLegal percept.available acts))
        start t).2
      (world.percept (PolyKernel.loop world
        (uncoupledConstituentRouterPolyK agents ActChan actProj (fun _ _ _ => true)
          (fun _ percept acts => combine percept.available acts)
          (fun _ percept acts => combineLegal percept.available acts))
        start t).1)).1 = _
    rw [hLoop]
    rfl

def IsPolyConstituentUncoupledRouter {piface : PolyInterface}
    (constituents : PolyUncomposedConstituents piface) (agent : PolyAgent piface) : Prop :=
  ∃ (k : ℕ) (member : Fin k → constituents.ConstituentId)
    (ActChan : Fin k → Type)
    (actProj : (j : Fin k) → PolyAction piface → ActChan j)
    (stepGate : Fin k → ℕ → PolyPercept piface → Bool)
    (combine : ℕ → PolyPercept piface → ((j : Fin k) → ActChan j) → PolyAction piface)
    (combineLegal : ∀ (step : ℕ) (percept : PolyPercept piface) (acts : (j : Fin k) → ActChan j),
      PolyAction.Legal percept.available (combine step percept acts)),
    agent = uncoupledConstituentRouterPolyK (fun j => constituents.agent (member j))
      ActChan actProj stepGate combine combineLegal

theorem selectedOnlyConstituentRouterPolyK_isUncoupledRouter {piface : PolyInterface} {k : ℕ}
    (constituents : PolyUncomposedConstituents piface)
    (member : Fin k → constituents.ConstituentId)
    (route : ℕ → PolyPercept piface → Fin k) :
    IsPolyConstituentUncoupledRouter constituents
      (selectedOnlyConstituentRouterPolyK (fun j => constituents.agent (member j)) route) :=
  ⟨k, member, fun _ => PolyAction piface, fun _ a => a,
    fun j step percept => decide (j = route step percept),
    fun step percept acts =>
      let a := acts (route step percept)
      if percept.available.allowed[a.val]'a.isLt = true then a
      else percept.available.firstLegal,
    fun _ percept _ => by
      dsimp only
      split
      · rename_i h
        exact h
      · exact percept.available.firstLegal_allowed,
    rfl⟩

theorem IsPolyConstituentUncoupledRouter.experienceFree {piface : PolyInterface}
    {constituents : PolyUncomposedConstituents piface} {agent : PolyAgent piface}
    (hRouter : IsPolyConstituentUncoupledRouter constituents agent)
    (allMemInv : ∀ (c : constituents.ConstituentId) (m : (constituents.agent c).Memory)
      (p : PolyPercept piface), ((constituents.agent c).act m p).2 = m) :
    PolyExperienceFree agent := by
  rcases hRouter with ⟨k, member, ActChan, actProj, stepGate, combine, combineLegal, rfl⟩
  exact uncoupledConstituentRouterPolyK_experienceFree (fun j => constituents.agent (member j))
    ActChan actProj stepGate combine combineLegal fun j m p => allMemInv (member j) m p

theorem IsPolyConstituentParallelProduct.exists_traceEq_uncoupledRouter {piface : PolyInterface}
    {constituents : PolyUncomposedConstituents piface} {agent : PolyAgent piface}
    (hProd : IsPolyConstituentParallelProduct constituents agent) :
    ∃ router : PolyAgent piface,
      IsPolyConstituentUncoupledRouter constituents router ∧
      ∀ (world : PolyWorld piface) (start : world.State),
        polyTraceOf world router start = polyTraceOf world agent start := by
  rcases hProd with ⟨k, member, ActChan, actProj, combine, combineLegal, rfl⟩
  refine ⟨uncoupledConstituentRouterPolyK (fun j => constituents.agent (member j))
      ActChan actProj (fun _ _ _ => true)
      (fun _ percept acts => combine percept.available acts)
      (fun _ percept acts => combineLegal percept.available acts),
    ⟨k, member, ActChan, actProj, fun _ _ _ => true,
      fun _ percept acts => combine percept.available acts,
      fun _ percept acts => combineLegal percept.available acts, rfl⟩,
    fun world start =>
      uncoupledConstituentRouterPolyK_alwaysOn_trace_eq (fun j => constituents.agent (member j))
        ActChan actProj combine combineLegal world start⟩

theorem parallelProductPolyAgentK_chanTrace_eq_within {piface : PolyInterface} {k : ℕ}
    (agents : (j : Fin k) → PolyAgent piface)
    (ActChan : Fin k → Type)
    (actProj : (j : Fin k) → PolyAction piface → ActChan j)
    (combine : ActionMask piface.maxActions → ((j : Fin k) → ActChan j) → PolyAction piface)
    (combineLegal : ∀ (mask : ActionMask piface.maxActions) (acts : (j : Fin k) → ActChan j),
      PolyAction.Legal mask (combine mask acts))
    (world : PolyWorld piface) (start : world.State)
    (splitHorizon : ℕ) (includeTerminalAct : Bool)
    (Allow : ℕ → world.State → PolyAction piface → Prop)
    (StateChan : Fin k → Type)
    (stateProj : (j : Fin k) → world.State → StateChan j)
    (stepChan : (j : Fin k) → StateChan j → ActChan j → StateChan j)
    (constituentAllow : ∀ (j : Fin k) (t : ℕ), t < splitHorizon →
      Allow t (PolyKernel.stateAt world (agents j) start t)
        (PolyKernel.actionAt world (agents j) start t))
    (jointRealizable : ∀ (t : ℕ), t < actSteps splitHorizon includeTerminalAct →
      ∀ (s : world.State), PolyExactReachableAct world start Allow t s →
      (∀ j, stateProj j s = stateProj j (PolyKernel.stateAt world (agents j) start t)) →
      ∃ a : PolyAction piface,
        PolyAction.Legal (world.percept s).available a ∧ Allow t s a ∧
        ∀ j, actProj j a = actProj j (PolyKernel.actionAt world (agents j) start t))
    (combineAllow : ∀ (t : ℕ), t < actSteps splitHorizon includeTerminalAct →
      ∀ (s : world.State), PolyExactReachableAct world start Allow t s →
      ∀ (acts : (j : Fin k) → ActChan j),
      (∃ a : PolyAction piface,
        PolyAction.Legal (world.percept s).available a ∧ Allow t s a ∧
        ∀ j', actProj j' a = acts j') →
      Allow t s (combine (world.percept s).available acts))
    (actProj_combine : ∀ (t : ℕ), t < actSteps splitHorizon includeTerminalAct →
      ∀ (s : world.State), PolyExactReachableAct world start Allow t s →
      ∀ (acts : (j : Fin k) → ActChan j),
      (∃ a : PolyAction piface,
        PolyAction.Legal (world.percept s).available a ∧ Allow t s a ∧
        ∀ j', actProj j' a = acts j') →
      ∀ (j : Fin k), actProj j (combine (world.percept s).available acts) = acts j)
    (nonInterfering : ∀ (j : Fin k) (t : ℕ), t < splitHorizon →
      ∀ (s : world.State), PolyExactReachableAct world start Allow t s →
      ∀ (a : PolyAction piface),
        PolyAction.Legal (world.percept s).available a → Allow t s a →
        stateProj j (world.step s a) = stepChan j (stateProj j s) (actProj j a))
    (MemEquiv : (j : Fin k) → ℕ → (agents j).Memory → (agents j).Memory → Prop)
    (memEquiv_init : ∀ j, MemEquiv j 0 (agents j).initial (agents j).initial)
    (channelLocal : ∀ (j : Fin k) (t : ℕ), t < actSteps splitHorizon includeTerminalAct →
      ∀ m₁ m₂ s₁ s₂,
      PolyExactReachableAct world start Allow t s₁ →
      PolyExactReachableAct world start Allow t s₂ →
      MemEquiv j t m₁ m₂ → stateProj j s₁ = stateProj j s₂ →
      actProj j ((agents j).act m₁ (world.percept s₁)).1 =
        actProj j ((agents j).act m₂ (world.percept s₂)).1 ∧
      (t + 1 < actSteps splitHorizon includeTerminalAct →
        MemEquiv j (t + 1) ((agents j).act m₁ (world.percept s₁)).2
          ((agents j).act m₂ (world.percept s₂)).2)) :
    PolyValidTraceWithinAct world start Allow splitHorizon includeTerminalAct
      (polyTraceOf world
        (parallelProductPolyAgentK agents ActChan actProj combine combineLegal) start) ∧
    ∀ j : Fin k,
      (fun t : Fin (splitHorizon + 1) =>
          stateProj j (polyTraceOf world
            (parallelProductPolyAgentK agents ActChan actProj combine combineLegal)
            start t.val).1,
       fun t : Fin (actSteps splitHorizon includeTerminalAct) =>
          actProj j (polyTraceOf world
            (parallelProductPolyAgentK agents ActChan actProj combine combineLegal)
            start t.val).2)
      =
      (fun t : Fin (splitHorizon + 1) =>
          stateProj j (polyTraceOf world (agents j) start t.val).1,
       fun t : Fin (actSteps splitHorizon includeTerminalAct) =>
          actProj j (polyTraceOf world (agents j) start t.val).2) := by
  let prod := parallelProductPolyAgentK agents ActChan actProj combine combineLegal
  have hReachJ : ∀ (j : Fin k) (t : ℕ), t ≤ splitHorizon →
      PolyExactReachableAct world start Allow t (PolyKernel.stateAt world (agents j) start t) := by
    intro j t
    induction t with
    | zero => intro _; exact .zero
    | succ t ih =>
      intro hLe
      have htLt : t < splitHorizon := Nat.lt_of_succ_le hLe
      exact .succ (ih (Nat.le_of_lt htLt)) (PolyKernel.actionAt world (agents j) start t)
        (PolyKernel.actionAt_legal world (agents j) start t) (constituentAllow j t htLt)
  have hInv : ∀ t, t ≤ splitHorizon →
      PolyExactReachableAct world start Allow t (PolyKernel.stateAt world prod start t) ∧
      (∀ j, stateProj j (PolyKernel.stateAt world prod start t) =
        stateProj j (PolyKernel.stateAt world (agents j) start t)) ∧
      (t < actSteps splitHorizon includeTerminalAct →
        ∀ j, MemEquiv j t (PolyKernel.memoryAt world prod start t j)
          (PolyKernel.memoryAt world (agents j) start t)) := by
    intro t
    induction t with
    | zero => intro _; exact ⟨.zero, fun _ => rfl, fun _ j => memEquiv_init j⟩
    | succ t ih =>
      intro hSucc
      have htLt : t < splitHorizon := Nat.lt_of_succ_le hSucc
      have htLe : t ≤ splitHorizon := Nat.le_of_lt htLt
      have htAct : t < actSteps splitHorizon includeTerminalAct :=
        Nat.lt_of_lt_of_le htLt (splitHorizon_le_actSteps splitHorizon includeTerminalAct)
      rcases ih htLe with ⟨hReachProd, hS, hMfn⟩
      have hM := hMfn htAct
      have hLoc : ∀ j,
          actProj j ((agents j).act (PolyKernel.memoryAt world prod start t j)
            (world.percept (PolyKernel.stateAt world prod start t))).1 =
          actProj j (PolyKernel.actionAt world (agents j) start t) ∧
          (t + 1 < actSteps splitHorizon includeTerminalAct →
            MemEquiv j (t + 1)
              ((agents j).act (PolyKernel.memoryAt world prod start t j)
                (world.percept (PolyKernel.stateAt world prod start t))).2
              (PolyKernel.memoryAt world (agents j) start (t + 1))) := fun j =>
        channelLocal j t htAct
          (PolyKernel.memoryAt world prod start t j)
          (PolyKernel.memoryAt world (agents j) start t)
          (PolyKernel.stateAt world prod start t)
          (PolyKernel.stateAt world (agents j) start t)
          hReachProd (hReachJ j t htLe) (hM j) (hS j)
      obtain ⟨aReal, hLegReal, hAllowReal, hProjReal⟩ :=
        jointRealizable t htAct (PolyKernel.stateAt world prod start t) hReachProd hS
      have hRealActs :
          ∃ a : PolyAction piface,
            PolyAction.Legal (world.percept (PolyKernel.stateAt world prod start t)).available a ∧
            Allow t (PolyKernel.stateAt world prod start t) a ∧
            ∀ j', actProj j' a =
              actProj j' ((agents j').act (PolyKernel.memoryAt world prod start t j')
                (world.percept (PolyKernel.stateAt world prod start t))).1 :=
        ⟨aReal, hLegReal, hAllowReal, fun j' => (hProjReal j').trans (hLoc j').1.symm⟩
      have hAllowProd : Allow t (PolyKernel.stateAt world prod start t)
          (PolyKernel.actionAt world prod start t) :=
        combineAllow t htAct (PolyKernel.stateAt world prod start t) hReachProd _ hRealActs
      have hAct : ∀ j, actProj j (PolyKernel.actionAt world prod start t) =
          actProj j (PolyKernel.actionAt world (agents j) start t) := fun j =>
        (actProj_combine t htAct (PolyKernel.stateAt world prod start t) hReachProd _
          hRealActs j).trans (hLoc j).1
      refine ⟨.succ hReachProd (PolyKernel.actionAt world prod start t)
          (PolyKernel.actionAt_legal world prod start t) hAllowProd,
        fun j => ?_, fun hNext j => (hLoc j).2 hNext⟩
      change stateProj j (world.step (PolyKernel.stateAt world prod start t)
          (PolyKernel.actionAt world prod start t)) =
        stateProj j (world.step (PolyKernel.stateAt world (agents j) start t)
          (PolyKernel.actionAt world (agents j) start t))
      rw [nonInterfering j t htLt _ hReachProd _ (PolyKernel.actionAt_legal world prod start t)
            hAllowProd,
        nonInterfering j t htLt _ (hReachJ j t htLe) _
            (PolyKernel.actionAt_legal world (agents j) start t) (constituentAllow j t htLt),
        hS j, hAct j]
  have hStepAct : ∀ t, t < actSteps splitHorizon includeTerminalAct →
      Allow t (PolyKernel.stateAt world prod start t) (PolyKernel.actionAt world prod start t) ∧
      ∀ j, actProj j (PolyKernel.actionAt world prod start t) =
        actProj j (PolyKernel.actionAt world (agents j) start t) := by
    intro t htAct
    have htLe : t ≤ splitHorizon :=
      Nat.le_of_lt_succ
        (Nat.lt_of_lt_of_le htAct (actSteps_le_succ splitHorizon includeTerminalAct))
    rcases hInv t htLe with ⟨hReachProd, hS, hMfn⟩
    have hM := hMfn htAct
    have hLoc : ∀ j,
        actProj j ((agents j).act (PolyKernel.memoryAt world prod start t j)
          (world.percept (PolyKernel.stateAt world prod start t))).1 =
        actProj j (PolyKernel.actionAt world (agents j) start t) := fun j =>
      (channelLocal j t htAct
        (PolyKernel.memoryAt world prod start t j)
        (PolyKernel.memoryAt world (agents j) start t)
        (PolyKernel.stateAt world prod start t)
        (PolyKernel.stateAt world (agents j) start t)
        hReachProd (hReachJ j t htLe) (hM j) (hS j)).1
    obtain ⟨aReal, hLegReal, hAllowReal, hProjReal⟩ :=
      jointRealizable t htAct (PolyKernel.stateAt world prod start t) hReachProd hS
    have hRealActs :
        ∃ a : PolyAction piface,
          PolyAction.Legal (world.percept (PolyKernel.stateAt world prod start t)).available a ∧
          Allow t (PolyKernel.stateAt world prod start t) a ∧
          ∀ j', actProj j' a =
            actProj j' ((agents j').act (PolyKernel.memoryAt world prod start t j')
              (world.percept (PolyKernel.stateAt world prod start t))).1 :=
      ⟨aReal, hLegReal, hAllowReal, fun j' => (hProjReal j').trans (hLoc j').symm⟩
    exact ⟨combineAllow t htAct (PolyKernel.stateAt world prod start t) hReachProd _ hRealActs,
      fun j =>
        (actProj_combine t htAct (PolyKernel.stateAt world prod start t) hReachProd _
          hRealActs j).trans (hLoc j)⟩
  refine ⟨⟨rfl, fun t _ => PolyKernel.actionAt_legal world prod start t,
      fun t htAct => (hStepAct t htAct).1, fun _ _ => rfl⟩, fun j => ?_⟩
  exact Prod.ext
    (funext fun t => (hInv t.val (Nat.le_of_lt_succ t.isLt)).2.1 j)
    (funext fun t => (hStepAct t.val t.isLt).2 j)

structure PolyParallelChannelFactorization {piface : PolyInterface} (task : PolyTask piface)
    (constituents : PolyUncomposedConstituents piface) : Type 1 where
  k : ℕ
  splitHorizon : ℕ
  includeTerminalAct : Bool
  member : Fin k → constituents.ConstituentId
  AdmissibleAct : (i : task.family.Index) → ℕ → (task.family.world i).State →
    PolyAction piface → Prop
  ActChan : Fin k → Type
  actProj : (j : Fin k) → PolyAction piface → ActChan j
  combine : ActionMask piface.maxActions → ((j : Fin k) → ActChan j) → PolyAction piface
  combineLegal : ∀ (mask : ActionMask piface.maxActions) (acts : (j : Fin k) → ActChan j),
    PolyAction.Legal mask (combine mask acts)
  StateChan : Fin k → task.family.Index → Type
  stateProj : (j : Fin k) → (i : task.family.Index) →
    (task.family.world i).State → StateChan j i
  stepChan : (j : Fin k) → (i : task.family.Index) →
    StateChan j i → ActChan j → StateChan j i
  constituentAdmissible : ∀ (j : Fin k) (i : task.family.Index) (t : ℕ), t < splitHorizon →
    AdmissibleAct i t
      (PolyKernel.stateAt (task.family.world i) (constituents.agent (member j))
        (task.family.start i) t)
      (PolyKernel.actionAt (task.family.world i) (constituents.agent (member j))
        (task.family.start i) t)
  jointRealizable : ∀ (i : task.family.Index) (t : ℕ),
    t < actSteps splitHorizon includeTerminalAct →
    ∀ (s : (task.family.world i).State),
    PolyExactReachableAct (task.family.world i) (task.family.start i) (AdmissibleAct i) t s →
    (∀ j, stateProj j i s = stateProj j i
      (PolyKernel.stateAt (task.family.world i) (constituents.agent (member j))
        (task.family.start i) t)) →
    ∃ a : PolyAction piface,
      PolyAction.Legal ((task.family.world i).percept s).available a ∧
      AdmissibleAct i t s a ∧
      ∀ j, actProj j a = actProj j
        (PolyKernel.actionAt (task.family.world i) (constituents.agent (member j))
          (task.family.start i) t)
  combineAdmissible : ∀ (i : task.family.Index) (t : ℕ),
    t < actSteps splitHorizon includeTerminalAct →
    ∀ (s : (task.family.world i).State),
    PolyExactReachableAct (task.family.world i) (task.family.start i) (AdmissibleAct i) t s →
    ∀ (acts : (j : Fin k) → ActChan j),
    (∃ a : PolyAction piface,
      PolyAction.Legal ((task.family.world i).percept s).available a ∧
      AdmissibleAct i t s a ∧ ∀ j', actProj j' a = acts j') →
    AdmissibleAct i t s (combine ((task.family.world i).percept s).available acts)
  actProj_combine : ∀ (i : task.family.Index) (t : ℕ),
    t < actSteps splitHorizon includeTerminalAct →
    ∀ (s : (task.family.world i).State),
    PolyExactReachableAct (task.family.world i) (task.family.start i) (AdmissibleAct i) t s →
    ∀ (acts : (j : Fin k) → ActChan j),
    (∃ a : PolyAction piface,
      PolyAction.Legal ((task.family.world i).percept s).available a ∧
      AdmissibleAct i t s a ∧ ∀ j', actProj j' a = acts j') →
    ∀ (j : Fin k), actProj j (combine ((task.family.world i).percept s).available acts) = acts j
  nonInterfering : ∀ (j : Fin k) (i : task.family.Index) (t : ℕ), t < splitHorizon →
    ∀ (s : (task.family.world i).State),
    PolyExactReachableAct (task.family.world i) (task.family.start i) (AdmissibleAct i) t s →
    ∀ (a : PolyAction piface),
      PolyAction.Legal ((task.family.world i).percept s).available a →
      AdmissibleAct i t s a →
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
    PolyExactReachableAct (task.family.world i) (task.family.start i) (AdmissibleAct i) t s₁ →
    PolyExactReachableAct (task.family.world i) (task.family.start i) (AdmissibleAct i) t s₂ →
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
    PolyValidTraceWithinAct (task.family.world i) (task.family.start i) (AdmissibleAct i)
      splitHorizon includeTerminalAct tr →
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

theorem PolyParallelChannelFactorization.isPolyConstituentParallelProduct {piface : PolyInterface}
    {task : PolyTask piface} {constituents : PolyUncomposedConstituents piface}
    (split : PolyParallelChannelFactorization task constituents) :
    IsPolyConstituentParallelProduct constituents split.parallelProduct :=
  ⟨split.k, split.member, split.ActChan, split.actProj, split.combine, split.combineLegal, rfl⟩

theorem PolyParallelChannelFactorization.parallelProduct_meets {piface : PolyInterface}
    {task : PolyTask piface} {constituents : PolyUncomposedConstituents piface}
    (split : PolyParallelChannelFactorization task constituents) :
    PolyMeetsSingle task split.parallelProduct := by
  intro i
  obtain ⟨hValid, hChans⟩ := parallelProductPolyAgentK_chanTrace_eq_within
    (fun j => constituents.agent (split.member j)) split.ActChan split.actProj split.combine
    split.combineLegal (task.family.world i) (task.family.start i) split.splitHorizon
    split.includeTerminalAct (split.AdmissibleAct i) (fun j => split.StateChan j i)
    (fun j => split.stateProj j i) (fun j => split.stepChan j i)
    (fun j => split.constituentAdmissible j i) (split.jointRealizable i)
    (split.combineAdmissible i) (split.actProj_combine i)
    (fun j => split.nonInterfering j i) (fun j => split.MemEquiv j i)
    (fun j => split.memEquiv_init j i) (fun j => split.channelLocal j i)
  refine split.goalOfChannels i _ hValid ?_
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
            (constituents.agent (split.member j)) (task.family.start i) t.val).2)) :=
    funext hChans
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

def polyFreezeAt {piface : PolyInterface} (cutoff : ℕ) (rival : PolyAgent piface) :
    PolyAgent piface where
  Memory := ℕ × rival.Memory
  initial := (0, rival.initial)
  act state percept :=
    let out := rival.act state.2 percept
    if state.1 < cutoff then
      (out.1, (state.1 + 1, out.2))
    else
      (out.1, (state.1 + 1, state.2))
  legal state percept := by
    dsimp only
    split
    · exact rival.legal state.2 percept
    · exact rival.legal state.2 percept

def polyFreezeWindowAt {piface : PolyInterface} (cutoff w : ℕ) (rival : PolyAgent piface)
    (postPolicy : rival.Memory → ℕ → (Fin w → Option (PolyPercept piface)) →
      PolyPercept piface → PolyAction piface)
    (postPolicyLegal : ∀ mem later win curr,
      PolyAction.Legal curr.available (postPolicy mem later win curr)) :
    PolyAgent piface where
  Memory := ℕ × rival.Memory × (Fin w → Option (PolyPercept piface))
  initial := (0, rival.initial, fun _ => none)
  act state percept :=
    if state.1 < cutoff then
      let out := rival.act state.2.1 percept
      (out.1, (state.1 + 1, out.2, state.2.2))
    else
      let action := postPolicy state.2.1 (state.1 - cutoff) state.2.2 percept
      let nextWin : Fin w → Option (PolyPercept piface) := fun i =>
        match i.val with
        | 0 => some percept
        | k + 1 => if h : k < w then state.2.2 ⟨k, h⟩ else none
      (action, (state.1 + 1, state.2.1, nextWin))
  legal state percept := by
    dsimp only
    split
    · exact rival.legal state.2.1 percept
    · exact postPolicyLegal state.2.1 (state.1 - cutoff) state.2.2 percept

theorem polyFreezeWindowAt_loop_le {piface : PolyInterface} (world : PolyWorld piface)
    (start : world.State) (cutoff w : ℕ) (rival : PolyAgent piface)
    (postPolicy : rival.Memory → ℕ → (Fin w → Option (PolyPercept piface)) →
      PolyPercept piface → PolyAction piface)
    (postPolicyLegal : ∀ mem later win curr,
      PolyAction.Legal curr.available (postPolicy mem later win curr)) :
    ∀ {t : ℕ}, t ≤ cutoff →
      PolyKernel.loop world (polyFreezeWindowAt cutoff w rival postPolicy postPolicyLegal)
          start t =
        (PolyKernel.stateAt world rival start t,
         (t, PolyKernel.memoryAt world rival start t, fun _ => none))
  | 0, _ => rfl
  | t + 1, hLe => by
    have htLt : t < cutoff := Nat.lt_of_succ_le hLe
    have ih := polyFreezeWindowAt_loop_le world start cutoff w rival postPolicy postPolicyLegal
      (Nat.le_of_lt htLt)
    change PolyKernel.interact world (polyFreezeWindowAt cutoff w rival postPolicy postPolicyLegal)
      (PolyKernel.loop world (polyFreezeWindowAt cutoff w rival postPolicy postPolicyLegal)
        start t) = _
    rw [ih]
    simp [PolyKernel.interact, polyFreezeWindowAt, htLt, PolyKernel.stateAt, PolyKernel.memoryAt,
      PolyKernel.loop]

theorem polyFreezeWindowAt_driven_from_cutoff {piface : PolyInterface} (cutoff w : ℕ)
    (rival : PolyAgent piface)
    (postPolicy : rival.Memory → ℕ → (Fin w → Option (PolyPercept piface)) →
      PolyPercept piface → PolyAction piface)
    (postPolicyLegal : ∀ mem later win curr,
      PolyAction.Legal curr.available (postPolicy mem later win curr))
    (frozen : rival.Memory) (percepts : ℕ → PolyPercept piface) :
    ∀ later : ℕ,
      PolyKernel.driven ((polyFreezeWindowAt cutoff w rival postPolicy postPolicyLegal).resume
        (cutoff, frozen, fun _ => none)) percepts later =
        (cutoff + later, frozen, recentPolyWindow percepts w later)
  | 0 => by
    change (cutoff, frozen, fun _ => none) =
      (cutoff + 0, frozen, recentPolyWindow percepts w 0)
    refine Prod.ext rfl (Prod.ext rfl (funext fun i => ?_))
    unfold recentPolyWindow
    have hNot : ¬ i.val + 1 ≤ 0 := by omega
    simp [hNot]
  | later + 1 => by
    have ih := polyFreezeWindowAt_driven_from_cutoff cutoff w rival postPolicy postPolicyLegal
      frozen percepts later
    have hNotLt : ¬ cutoff + later < cutoff := by omega
    change ((polyFreezeWindowAt cutoff w rival postPolicy postPolicyLegal).act
      (PolyKernel.driven ((polyFreezeWindowAt cutoff w rival postPolicy postPolicyLegal).resume
        (cutoff, frozen, fun _ => none)) percepts later) (percepts later)).2 = _
    rw [ih]
    simp only [polyFreezeWindowAt, hNotLt, ↓reduceIte]
    refine Prod.ext (by omega) (Prod.ext rfl (funext fun i => ?_))
    rcases i with ⟨iv, hi⟩
    cases iv with
    | zero =>
      simp [recentPolyWindow]
    | succ k =>
      have hk : k < w := Nat.lt_of_succ_lt hi
      simp only [hk, ↓reduceDIte, recentPolyWindow]
      by_cases hle : k + 1 ≤ later
      · have hle' : k + 1 + 1 ≤ later + 1 := by omega
        have hSub : later + 1 - (k + 1 + 1) = later - (k + 1) := by omega
        simp [hle, hle', hSub]
      · have hle' : ¬ k + 1 + 1 ≤ later + 1 := by omega
        simp [hle, hle']

theorem polyFreezeWindowAt_response_from_cutoff {piface : PolyInterface} (cutoff w : ℕ)
    (rival : PolyAgent piface)
    (postPolicy : rival.Memory → ℕ → (Fin w → Option (PolyPercept piface)) →
      PolyPercept piface → PolyAction piface)
    (postPolicyLegal : ∀ mem later win curr,
      PolyAction.Legal curr.available (postPolicy mem later win curr))
    (frozen : rival.Memory) (percepts : ℕ → PolyPercept piface) (later : ℕ) :
    PolyKernel.response ((polyFreezeWindowAt cutoff w rival postPolicy postPolicyLegal).resume
      (cutoff, frozen, fun _ => none)) percepts later =
      postPolicy frozen later (recentPolyWindow percepts w later) (percepts later) := by
  have hNotLt : ¬ cutoff + later < cutoff := by omega
  change ((polyFreezeWindowAt cutoff w rival postPolicy postPolicyLegal).act
    (PolyKernel.driven ((polyFreezeWindowAt cutoff w rival postPolicy postPolicyLegal).resume
      (cutoff, frozen, fun _ => none)) percepts later) (percepts later)).1 = _
  rw [polyFreezeWindowAt_driven_from_cutoff cutoff w rival postPolicy postPolicyLegal frozen
    percepts later]
  simp [polyFreezeWindowAt, hNotLt]

theorem polyFreezeWindowAt_freezesWithWindowOnClass {piface : PolyInterface}
    (family : PolyWorldClass piface) (cutoff w : ℕ) (rival : PolyAgent piface)
    (postPolicy : rival.Memory → ℕ → (Fin w → Option (PolyPercept piface)) →
      PolyPercept piface → PolyAction piface)
    (postPolicyLegal : ∀ mem later win curr,
      PolyAction.Legal curr.available (postPolicy mem later win curr)) :
    PolyFreezesWithWindowOnClass family
      (polyFreezeWindowAt cutoff w rival postPolicy postPolicyLegal) cutoff w := by
  intro index
  have hMem : PolyKernel.memoryAt (family.world index)
      (polyFreezeWindowAt cutoff w rival postPolicy postPolicyLegal)
      (family.start index) cutoff =
      (cutoff, PolyKernel.memoryAt (family.world index) rival (family.start index) cutoff,
        fun _ => none) :=
    congrArg Prod.snd (polyFreezeWindowAt_loop_le (family.world index) (family.start index)
      cutoff w rival postPolicy postPolicyLegal le_rfl)
  rw [PolyFreezesWithWindowAt, hMem]
  exact ⟨postPolicy (PolyKernel.memoryAt (family.world index) rival (family.start index) cutoff),
    fun percepts later => polyFreezeWindowAt_response_from_cutoff cutoff w rival postPolicy
      postPolicyLegal _ percepts later⟩

theorem polyFreezeAt_trace_eq_polyFreezeWindowAt {piface : PolyInterface}
    (world : PolyWorld piface) (start : world.State) (cutoff : ℕ) (rival : PolyAgent piface) :
    polyTraceOf world (polyFreezeAt cutoff rival) start =
      polyTraceOf world
        (polyFreezeWindowAt cutoff 0 rival (fun mem _ _ curr => (rival.act mem curr).1)
          (fun mem _ _ curr => rival.legal mem curr)) start := by
  let w0 := polyFreezeWindowAt cutoff 0 rival (fun mem _ _ curr => (rival.act mem curr).1)
    (fun mem _ _ curr => rival.legal mem curr)
  have hStepEq : ∀ (m1 : ℕ × rival.Memory)
      (m2 : ℕ × rival.Memory × (Fin 0 → Option (PolyPercept piface))) (p : PolyPercept piface),
      m1.1 = m2.1 → m1.2 = m2.2.1 →
      ((polyFreezeAt cutoff rival).act m1 p).1 = (w0.act m2 p).1 ∧
      ((polyFreezeAt cutoff rival).act m1 p).2.1 = (w0.act m2 p).2.1 ∧
      ((polyFreezeAt cutoff rival).act m1 p).2.2 = (w0.act m2 p).2.2.1 := by
    rintro ⟨n1, r1⟩ ⟨n2, r2, win2⟩ p rfl rfl
    by_cases hLt : n1 < cutoff <;> simp [polyFreezeAt, w0, polyFreezeWindowAt, hLt]
  have hLoop : ∀ t : ℕ,
      PolyKernel.stateAt world (polyFreezeAt cutoff rival) start t =
        PolyKernel.stateAt world w0 start t ∧
      (PolyKernel.memoryAt world (polyFreezeAt cutoff rival) start t).1 =
        (PolyKernel.memoryAt world w0 start t).1 ∧
      (PolyKernel.memoryAt world (polyFreezeAt cutoff rival) start t).2 =
        (PolyKernel.memoryAt world w0 start t).2.1 := by
    intro t
    induction t with
    | zero => exact ⟨rfl, rfl, rfl⟩
    | succ t ih =>
      rcases ih with ⟨hS, hT, hM⟩
      have hEq := hStepEq
        (PolyKernel.memoryAt world (polyFreezeAt cutoff rival) start t)
        (PolyKernel.memoryAt world w0 start t)
        (world.percept (PolyKernel.stateAt world w0 start t)) hT hM
      refine ⟨?_, ?_, ?_⟩
      · change world.step (PolyKernel.stateAt world (polyFreezeAt cutoff rival) start t)
            ((polyFreezeAt cutoff rival).act
              (PolyKernel.memoryAt world (polyFreezeAt cutoff rival) start t)
              (world.percept (PolyKernel.stateAt world (polyFreezeAt cutoff rival) start t))).1 =
          world.step (PolyKernel.stateAt world w0 start t)
            (w0.act (PolyKernel.memoryAt world w0 start t)
              (world.percept (PolyKernel.stateAt world w0 start t))).1
        rw [hS, hEq.1]
      · change ((polyFreezeAt cutoff rival).act
            (PolyKernel.memoryAt world (polyFreezeAt cutoff rival) start t)
            (world.percept (PolyKernel.stateAt world (polyFreezeAt cutoff rival) start t))).2.1 =
          (w0.act (PolyKernel.memoryAt world w0 start t)
            (world.percept (PolyKernel.stateAt world w0 start t))).2.1
        rw [hS]
        exact hEq.2.1
      · change ((polyFreezeAt cutoff rival).act
            (PolyKernel.memoryAt world (polyFreezeAt cutoff rival) start t)
            (world.percept (PolyKernel.stateAt world (polyFreezeAt cutoff rival) start t))).2.2 =
          (w0.act (PolyKernel.memoryAt world w0 start t)
            (world.percept (PolyKernel.stateAt world w0 start t))).2.2.1
        rw [hS]
        exact hEq.2.2
  funext t
  rcases hLoop t with ⟨hS, hT, hM⟩
  refine Prod.ext hS ?_
  change ((polyFreezeAt cutoff rival).act
      (PolyKernel.memoryAt world (polyFreezeAt cutoff rival) start t)
      (world.percept (PolyKernel.stateAt world (polyFreezeAt cutoff rival) start t))).1 =
    (w0.act (PolyKernel.memoryAt world w0 start t)
      (world.percept (PolyKernel.stateAt world w0 start t))).1
  rw [hS]
  exact (hStepEq _ _ _ hT hM).1

theorem polyFreezeAt_freezesOnClass {piface : PolyInterface} (family : PolyWorldClass piface)
    (cutoff : ℕ) (rival : PolyAgent piface) :
    PolyFreezesOnClass family (polyFreezeAt cutoff rival) cutoff := by
  intro index
  have hActFst : ∀ (m : ℕ × rival.Memory) (p : PolyPercept piface),
      ((polyFreezeAt cutoff rival).act m p).2.1 = m.1 + 1 := by
    rintro ⟨n, r⟩ p
    by_cases hLt : n < cutoff <;> simp [polyFreezeAt, hLt]
  have hActGe : ∀ (m : ℕ × rival.Memory) (p : PolyPercept piface), ¬ m.1 < cutoff →
      ((polyFreezeAt cutoff rival).act m p).2 = (m.1 + 1, m.2) := by
    rintro ⟨n, r⟩ p hGe
    simp [polyFreezeAt, hGe]
  have hLoop : ∀ t,
      (PolyKernel.memoryAt (family.world index) (polyFreezeAt cutoff rival)
        (family.start index) t).1 = t := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      exact (hActFst
        (PolyKernel.memoryAt (family.world index) (polyFreezeAt cutoff rival)
          (family.start index) t) _).trans (congrArg (· + 1) ih)
  refine ⟨fun p => (p.1 + 1, p.2), fun later percept => ?_⟩
  have hAdv : ∀ n,
      (Kernel.advanced (fun p : ℕ × rival.Memory => (p.1 + 1, p.2))
        (PolyKernel.memoryAt (family.world index) (polyFreezeAt cutoff rival)
          (family.start index) cutoff) n).1 = cutoff + n := by
    intro n
    induction n with
    | zero => exact hLoop cutoff
    | succ n ih =>
      change (Kernel.advanced (fun p : ℕ × rival.Memory => (p.1 + 1, p.2)) _ n).1 + 1 =
        cutoff + (n + 1)
      omega
  have hNotLt : ¬ (Kernel.advanced (fun p : ℕ × rival.Memory => (p.1 + 1, p.2))
      (PolyKernel.memoryAt (family.world index) (polyFreezeAt cutoff rival)
        (family.start index) cutoff) later).1 < cutoff := by
    rw [hAdv later]
    omega
  exact hActGe _ percept hNotLt

noncomputable def polyFreezeWindowPostPolicy {piface : PolyInterface} (agent : PolyAgent piface)
    (w : ℕ) :
    agent.Memory → ℕ → (Fin w → Option (PolyPercept piface)) →
      PolyPercept piface → PolyAction piface :=
  fun mem later win curr =>
    letI := Classical.propDecidable
    if h : PolyFreezesWithWindowFrom agent mem w then
      let raw := Classical.choose h later win curr
      if PolyAction.Legal curr.available raw then raw else curr.available.firstLegal
    else (agent.act mem curr).1

theorem polyFreezeWindowPostPolicy_legal {piface : PolyInterface} (agent : PolyAgent piface)
    (w : ℕ) (mem : agent.Memory) (later : ℕ) (win : Fin w → Option (PolyPercept piface))
    (curr : PolyPercept piface) :
    PolyAction.Legal curr.available (polyFreezeWindowPostPolicy agent w mem later win curr) := by
  unfold polyFreezeWindowPostPolicy
  let := Classical.propDecidable
  split
  · dsimp only
    split
    · rename_i h
      exact h
    · exact curr.available.firstLegal_allowed
  · exact agent.legal mem curr

theorem polyFreezeWindowAt_trace_eq_of_freezes {piface : PolyInterface}
    {family : PolyWorldClass piface} {agent : PolyAgent piface} {cutoff w : ℕ}
    (hFroz : PolyFreezesWithWindowOnClass family agent cutoff w) (index : family.Index) :
    polyTraceOf (family.world index)
      (polyFreezeWindowAt cutoff w agent (polyFreezeWindowPostPolicy agent w)
        (polyFreezeWindowPostPolicy_legal agent w)) (family.start index) =
      polyTraceOf (family.world index) agent (family.start index) := by
  let world := family.world index
  let start := family.start index
  let policy := polyFreezeWindowPostPolicy agent w
  let policyLeg := polyFreezeWindowPostPolicy_legal agent w
  let wrapped := polyFreezeWindowAt cutoff w agent policy policyLeg
  have hPreState : ∀ t, t ≤ cutoff →
      PolyKernel.stateAt world wrapped start t = PolyKernel.stateAt world agent start t :=
    fun t ht =>
      congrArg Prod.fst (polyFreezeWindowAt_loop_le world start cutoff w agent policy policyLeg ht)
  have hPreMem : ∀ t, t ≤ cutoff →
      PolyKernel.memoryAt world wrapped start t =
        (t, PolyKernel.memoryAt world agent start t, fun _ => none) := fun t ht =>
    congrArg Prod.snd (polyFreezeWindowAt_loop_le world start cutoff w agent policy policyLeg ht)
  have hPreAct : ∀ t, t < cutoff →
      PolyKernel.actionAt world wrapped start t = PolyKernel.actionAt world agent start t := by
    intro t ht
    unfold PolyKernel.actionAt PolyKernel.perceptAt
    rw [hPreState t (Nat.le_of_lt ht), hPreMem t (Nat.le_of_lt ht)]
    simp [wrapped, polyFreezeWindowAt, ht]
  have hPostAction : ∀ later,
      (∀ k, k ≤ later →
        PolyKernel.stateAt world wrapped start (cutoff + k) =
          PolyKernel.stateAt world agent start (cutoff + k)) →
      PolyKernel.actionAt world wrapped start (cutoff + later) =
        PolyKernel.actionAt world agent start (cutoff + later) := by
    intro later hAgreeState
    rw [polyActionAt_add world wrapped start cutoff later,
      polyActionAt_add world agent start cutoff later,
      PolyKernel.actionAt_response, PolyKernel.actionAt_response, hPreMem cutoff le_rfl]
    rw [polyFreezeWindowAt_response_from_cutoff]
    have hF : PolyFreezesWithWindowFrom agent (PolyKernel.memoryAt world agent start cutoff) w :=
      hFroz index
    have hPerceptEq : ∀ k, k ≤ later →
        PolyKernel.perceptAt world (wrapped.resume (PolyKernel.memoryAt world wrapped start cutoff))
          (PolyKernel.stateAt world wrapped start cutoff) k =
        PolyKernel.perceptAt world (agent.resume (PolyKernel.memoryAt world agent start cutoff))
          (PolyKernel.stateAt world agent start cutoff) k := by
      intro k hk
      rw [← polyPerceptAt_add world wrapped start cutoff k,
        ← polyPerceptAt_add world agent start cutoff k]
      exact congrArg world.percept (hAgreeState k hk)
    have hWinEq :
        recentPolyWindow
          (fun k => PolyKernel.perceptAt world
            (wrapped.resume (cutoff, PolyKernel.memoryAt world agent start cutoff, fun _ => none))
            (PolyKernel.stateAt world wrapped start cutoff) k) w later =
        recentPolyWindow
          (fun k => PolyKernel.perceptAt world
            (agent.resume (PolyKernel.memoryAt world agent start cutoff))
            (PolyKernel.stateAt world agent start cutoff) k) w later := by
      funext i
      unfold recentPolyWindow
      split
      · rename_i hle
        rw [← hPreMem cutoff le_rfl]
        exact congrArg some (hPerceptEq (later - (i.val + 1)) (Nat.sub_le _ _))
      · rfl
    have hCurrEq :
        PolyKernel.perceptAt world
          (wrapped.resume (cutoff, PolyKernel.memoryAt world agent start cutoff, fun _ => none))
          (PolyKernel.stateAt world wrapped start cutoff) later =
        PolyKernel.perceptAt world
          (agent.resume (PolyKernel.memoryAt world agent start cutoff))
          (PolyKernel.stateAt world agent start cutoff) later := by
      rw [← hPreMem cutoff le_rfl]
      exact hPerceptEq later le_rfl
    rw [hWinEq, hCurrEq]
    have hRespEq :
        Classical.choose hF later
          (recentPolyWindow
            (fun k => PolyKernel.perceptAt world
              (agent.resume (PolyKernel.memoryAt world agent start cutoff))
              (PolyKernel.stateAt world agent start cutoff) k) w later)
          (PolyKernel.perceptAt world
            (agent.resume (PolyKernel.memoryAt world agent start cutoff))
            (PolyKernel.stateAt world agent start cutoff) later) =
        PolyKernel.response (agent.resume (PolyKernel.memoryAt world agent start cutoff))
          (fun k => PolyKernel.perceptAt world
            (agent.resume (PolyKernel.memoryAt world agent start cutoff))
            (PolyKernel.stateAt world agent start cutoff) k) later :=
      (Classical.choose_spec hF _ later).symm
    have hLeg :
        PolyAction.Legal
          (PolyKernel.perceptAt world
            (agent.resume (PolyKernel.memoryAt world agent start cutoff))
            (PolyKernel.stateAt world agent start cutoff) later).available
          (PolyKernel.response (agent.resume (PolyKernel.memoryAt world agent start cutoff))
            (fun k => PolyKernel.perceptAt world
              (agent.resume (PolyKernel.memoryAt world agent start cutoff))
              (PolyKernel.stateAt world agent start cutoff) k) later) := by
      rw [← PolyKernel.actionAt_response]
      exact PolyKernel.actionAt_legal world _ _ later
    unfold policy polyFreezeWindowPostPolicy
    let := Classical.propDecidable
    rw [dite_eq_left hF]
    dsimp only
    rw [hRespEq, ite_eq_left hLeg]
  have hPostState : ∀ later k, k ≤ later →
      PolyKernel.stateAt world wrapped start (cutoff + k) =
        PolyKernel.stateAt world agent start (cutoff + k) := by
    intro later
    induction later with
    | zero =>
      intro k hk
      have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
      rw [hk0, Nat.add_zero]
      exact hPreState cutoff le_rfl
    | succ later ih =>
      intro k hk
      rcases Nat.eq_or_lt_of_le hk with rfl | hLt
      · change world.step (PolyKernel.stateAt world wrapped start (cutoff + later))
            (PolyKernel.actionAt world wrapped start (cutoff + later)) =
          world.step (PolyKernel.stateAt world agent start (cutoff + later))
            (PolyKernel.actionAt world agent start (cutoff + later))
        rw [ih later le_rfl, hPostAction later ih]
      · exact ih k (Nat.le_of_lt_succ hLt)
  funext t
  by_cases hLt : t < cutoff
  · exact Prod.ext (hPreState t (Nat.le_of_lt hLt)) (hPreAct t hLt)
  · have hEqT : t = cutoff + (t - cutoff) := by omega
    rw [hEqT]
    exact Prod.ext (hPostState (t - cutoff) (t - cutoff) le_rfl)
      (hPostAction (t - cutoff) (hPostState (t - cutoff)))

def IsPolyExternallyFrozenRival {piface : PolyInterface} (Within : PolyAgent piface → Prop)
    (cutoff freezeWindow : ℕ) (agent : PolyAgent piface) : Prop :=
  ∃ (rival : PolyAgent piface) (_ : Within rival) (t : ℕ) (_ : t ≤ cutoff)
    (w : ℕ) (_ : w ≤ freezeWindow)
    (postPolicy : rival.Memory → ℕ → (Fin w → Option (PolyPercept piface)) →
      PolyPercept piface → PolyAction piface)
    (postPolicyLegal : ∀ mem later win curr,
      PolyAction.Legal curr.available (postPolicy mem later win curr)),
    agent = polyFreezeWindowAt t w rival postPolicy postPolicyLegal

theorem IsPolyExternallyFrozenRival.freezesWithWindowOnClass {piface : PolyInterface}
    {Within : PolyAgent piface → Prop} {cutoff freezeWindow : ℕ}
    {agent : PolyAgent piface} (family : PolyWorldClass piface)
    (hExt : IsPolyExternallyFrozenRival Within cutoff freezeWindow agent) :
    ∃ w, w ≤ freezeWindow ∧ PolyFreezesWithWindowOnClass family agent cutoff w := by
  rcases hExt with ⟨rival, _, t, ht, w, hw, postPolicy, postPolicyLegal, rfl⟩
  exact ⟨w, hw,
    (polyFreezeWindowAt_freezesWithWindowOnClass family t w rival postPolicy
      postPolicyLegal).mono_time ht⟩

def PolyAgentsDifferWithin {piface : PolyInterface} (family : PolyWorldClass piface) (horizon : ℕ)
    (a₁ a₂ : PolyAgent piface) : Prop :=
  ∃ (i : family.Index) (t : ℕ), t ≤ horizon ∧
    (PolyKernel.stateAt (family.world i) a₁ (family.start i) t ≠
       PolyKernel.stateAt (family.world i) a₂ (family.start i) t ∨
     PolyKernel.actionAt (family.world i) a₁ (family.start i) t ≠
       PolyKernel.actionAt (family.world i) a₂ (family.start i) t)

def PolyHasDistinctConstituents {piface : PolyInterface} (family : PolyWorldClass piface)
    (horizon : ℕ) (constituents : PolyUncomposedConstituents piface) : Prop :=
  ∃ c₁ c₂ : constituents.ConstituentId, c₁ ≠ c₂ ∧
    PolyAgentsDifferWithin family horizon (constituents.agent c₁) (constituents.agent c₂)

theorem PolyHasDistinctConstituents.nonempty {piface : PolyInterface}
    {family : PolyWorldClass piface} {horizon : ℕ}
    {constituents : PolyUncomposedConstituents piface}
    (hDist : PolyHasDistinctConstituents family horizon constituents) :
    Nonempty constituents.ConstituentId :=
  let ⟨c₁, _⟩ := hDist
  ⟨c₁⟩

noncomputable def polySubstConstituent {piface : PolyInterface}
    {constituents : PolyUncomposedConstituents piface}
    (members : List constituents.ConstituentId)
    (target : constituents.ConstituentId) (alt : PolyAgent piface) :
    (c : constituents.ConstituentId) → c ∈ members → PolyAgent piface :=
  fun c _ =>
    letI := Classical.decEq constituents.ConstituentId
    if c = target then alt else constituents.agent c

theorem polySubstConstituent_self {piface : PolyInterface}
    {constituents : PolyUncomposedConstituents piface}
    (members : List constituents.ConstituentId)
    (target : constituents.ConstituentId) (alt : PolyAgent piface) (hMem : target ∈ members) :
    polySubstConstituent members target alt target hMem = alt := by
  unfold polySubstConstituent
  let := Classical.decEq constituents.ConstituentId
  exact ite_eq_left rfl

theorem polySubstConstituent_ne {piface : PolyInterface}
    {constituents : PolyUncomposedConstituents piface}
    (members : List constituents.ConstituentId)
    {c target : constituents.ConstituentId} (hNe : c ≠ target)
    (alt : PolyAgent piface) (hMem : c ∈ members) :
    polySubstConstituent members target alt c hMem = constituents.agent c := by
  unfold polySubstConstituent
  let := Classical.decEq constituents.ConstituentId
  exact ite_eq_right hNe

def PolyAgentsResponseEquiv {piface : PolyInterface} (a₁ a₂ : PolyAgent piface) : Prop :=
  ∀ (ps : ℕ → PolyPercept piface) (t : ℕ), PolyKernel.response a₁ ps t = PolyKernel.response a₂ ps t

def PolyNaiveWiringExtensional {piface : PolyInterface} {Within : PolyAgent piface → Prop}
    {constituents : PolyUncomposedConstituents piface}
    (naiveWiring : PolySoundNaiveWiring piface Within constituents)
    (p : naiveWiring.Params) : Prop :=
  ∀ (f g : (c : constituents.ConstituentId) → c ∈ naiveWiring.members p → PolyAgent piface),
    (∀ c (hc : c ∈ naiveWiring.members p), PolyAgentsResponseEquiv (f c hc) (g c hc)) →
    PolyAgentsResponseEquiv (naiveWiring.wire p f) (naiveWiring.wire p g)

def PolyNaiveWiringDependsOn {piface : PolyInterface} {Within : PolyAgent piface → Prop}
    {constituents : PolyUncomposedConstituents piface}
    (family : PolyWorldClass piface) (horizon : ℕ)
    (naiveWiring : PolySoundNaiveWiring piface Within constituents)
    (p : naiveWiring.Params) (c : constituents.ConstituentId) : Prop :=
  ∃ alt : PolyAgent piface, Within alt ∧
    PolyAgentsDifferWithin family horizon
      (naiveWiring.wired p)
      (naiveWiring.wire p (polySubstConstituent (naiveWiring.members p) c alt))

def PolyNaiveWiringCoversDistinct {piface : PolyInterface} {Within : PolyAgent piface → Prop}
    {constituents : PolyUncomposedConstituents piface}
    (family : PolyWorldClass piface) (horizon : ℕ)
    (naiveWiring : PolySoundNaiveWiring piface Within constituents) : Prop :=
  ∃ p, naiveWiring.Admissible p ∧
    PolyNaiveWiringExtensional naiveWiring p ∧
    ∃ c₁ ∈ naiveWiring.members p, ∃ c₂ ∈ naiveWiring.members p,
      c₁ ≠ c₂ ∧
      PolyAgentsDifferWithin family horizon (constituents.agent c₁) (constituents.agent c₂) ∧
      PolyNaiveWiringDependsOn family horizon naiveWiring p c₁ ∧
      PolyNaiveWiringDependsOn family horizon naiveWiring p c₂

theorem PolyNaiveWiringCoversDistinct.hasDistinctConstituents {piface : PolyInterface}
    {Within : PolyAgent piface → Prop} {constituents : PolyUncomposedConstituents piface}
    {family : PolyWorldClass piface} {horizon : ℕ}
    {naiveWiring : PolySoundNaiveWiring piface Within constituents}
    (hCov : PolyNaiveWiringCoversDistinct family horizon naiveWiring) :
    PolyHasDistinctConstituents family horizon constituents := by
  rcases hCov with ⟨_, _, _, c₁, _, c₂, _, hNe, hDiff, _, _⟩
  exact ⟨c₁, c₂, hNe, hDiff⟩

structure PolyResult {Seed : Type} [Nonempty Seed] {piface : PolyInterface}
    (scope : Frame2Scope) (task : PolyTask piface) (Within : PolyAgent piface → Prop)
    (cutoff freezeWindow : ℕ) (requirePerceiving : Bool)
    (publicSolvers : PolyPublicSolverClass piface Within)
    (constituents : PolyUncomposedConstituents piface)
    (naiveWiring : PolySoundNaiveWiring piface Within constituents)
    (candidate : SeededPolyAgent Seed piface) : Prop where
  cutoffPos : 0 < cutoff
  beforeHorizon : cutoff < task.horizon
  candidateMeets : PolyDeterministicMeets task candidate
  candidateWithin : ∀ seed, Within (candidate.agent seed)
  beatsExperienceFree : ∀ rival, PolyExperienceFree rival → PolyDeterministicFails task rival
  beatsReactive : ∀ rival, PolyReactive rival → PolyDeterministicFails task rival
  beatsRewardOnly : requirePerceiving = true →
    ∀ rival, PolyRunsAsRewardOnly task.family rival → PolyDeterministicFails task rival
  beatsStopsLearning : ∀ (rival : PolyAgent piface), Within rival →
    ∀ t, t ≤ cutoff → ∀ w, w ≤ freezeWindow →
    ∀ (postPolicy : rival.Memory → ℕ → (Fin w → Option (PolyPercept piface)) →
        PolyPercept piface → PolyAction piface)
      (postPolicyLegal : ∀ mem later win curr,
        PolyAction.Legal curr.available (postPolicy mem later win curr)),
      PolyDeterministicFails task (polyFreezeWindowAt t w rival postPolicy postPolicyLegal)
  beatsPublicSolver : ∀ p, publicSolvers.Admissible p →
    PolyDeterministicFails task (publicSolvers.solver p)
  constituentsDistinct : scope = .compositional →
    PolyHasDistinctConstituents task.family task.horizon constituents
  naiveWiringCovers : scope = .compositional →
    PolyNaiveWiringCoversDistinct task.family task.horizon naiveWiring
  constituentsFail : scope = .compositional →
    ∀ c, PolyDeterministicFails task (constituents.agent c)
  naiveWiringFails : scope = .compositional →
    ∀ p, naiveWiring.Admissible p → PolyDeterministicFails task (naiveWiring.wired p)
  beatsUncoupledRouter : scope = .compositional →
    ∀ rival, IsPolyConstituentUncoupledRouter constituents rival →
      PolyDeterministicFails task rival
  nonDecomposable : scope = .compositional → PolyNonDecomposableOver task constituents
  nonFactorized : scope = .compositional → PolyNonFactorizedOver task constituents

theorem PolyResult.beatsParallelProduct {Seed : Type} [Nonempty Seed] {piface : PolyInterface}
    {scope : Frame2Scope} {task : PolyTask piface} {Within : PolyAgent piface → Prop}
    {cutoff freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PolyPublicSolverClass piface Within}
    {constituents : PolyUncomposedConstituents piface}
    {naiveWiring : PolySoundNaiveWiring piface Within constituents}
    {candidate : SeededPolyAgent Seed piface}
    (res : PolyResult scope task Within cutoff freezeWindow requirePerceiving
      publicSolvers constituents naiveWiring candidate)
    (hScope : scope = .compositional) (rival : PolyAgent piface)
    (hProd : IsPolyConstituentParallelProduct constituents rival) :
    PolyDeterministicFails task rival := by
  obtain ⟨router, hRouter, hTr⟩ := hProd.exists_traceEq_uncoupledRouter
  obtain ⟨index, hFail⟩ := res.beatsUncoupledRouter hScope router hRouter
  refine ⟨index, ?_⟩
  rwa [← hTr (task.family.world index) (task.family.start index)]

theorem PolyResult.beatsFreezeAt_le {Seed : Type} [Nonempty Seed] {piface : PolyInterface}
    {scope : Frame2Scope} {task : PolyTask piface} {Within : PolyAgent piface → Prop}
    {cutoff freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PolyPublicSolverClass piface Within}
    {constituents : PolyUncomposedConstituents piface}
    {naiveWiring : PolySoundNaiveWiring piface Within constituents}
    {candidate : SeededPolyAgent Seed piface}
    (res : PolyResult scope task Within cutoff freezeWindow requirePerceiving
      publicSolvers constituents naiveWiring candidate)
    {t : ℕ} (ht : t ≤ cutoff) (rival : PolyAgent piface) (hWithin : Within rival) :
    PolyDeterministicFails task (polyFreezeAt t rival) := by
  obtain ⟨index, hFail⟩ := res.beatsStopsLearning rival hWithin t ht 0 (Nat.zero_le freezeWindow)
    (fun mem _ _ curr => (rival.act mem curr).1) (fun mem _ _ curr => rival.legal mem curr)
  refine ⟨index, ?_⟩
  rwa [polyFreezeAt_trace_eq_polyFreezeWindowAt]

theorem PolyResult.beatsFreezeAt {Seed : Type} [Nonempty Seed] {piface : PolyInterface}
    {scope : Frame2Scope} {task : PolyTask piface} {Within : PolyAgent piface → Prop}
    {cutoff freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PolyPublicSolverClass piface Within}
    {constituents : PolyUncomposedConstituents piface}
    {naiveWiring : PolySoundNaiveWiring piface Within constituents}
    {candidate : SeededPolyAgent Seed piface}
    (res : PolyResult scope task Within cutoff freezeWindow requirePerceiving
      publicSolvers constituents naiveWiring candidate)
    (rival : PolyAgent piface) (hWithin : Within rival) :
    PolyDeterministicFails task (polyFreezeAt cutoff rival) :=
  res.beatsFreezeAt_le le_rfl rival hWithin

theorem PolyResult.beatsInternalFrozen {Seed : Type} [Nonempty Seed] {piface : PolyInterface}
    {scope : Frame2Scope} {task : PolyTask piface} {Within : PolyAgent piface → Prop}
    {cutoff freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PolyPublicSolverClass piface Within}
    {constituents : PolyUncomposedConstituents piface}
    {naiveWiring : PolySoundNaiveWiring piface Within constituents}
    {candidate : SeededPolyAgent Seed piface}
    (res : PolyResult scope task Within cutoff freezeWindow requirePerceiving
      publicSolvers constituents naiveWiring candidate)
    (rival : PolyAgent piface) (hWithin : Within rival) {w : ℕ} (hw : w ≤ freezeWindow)
    (frozen : PolyFreezesWithWindowOnClass task.family rival cutoff w) :
    PolyDeterministicFails task rival := by
  obtain ⟨index, hFail⟩ := res.beatsStopsLearning rival hWithin cutoff le_rfl w hw
    (polyFreezeWindowPostPolicy rival w) (polyFreezeWindowPostPolicy_legal rival w)
  refine ⟨index, ?_⟩
  rwa [polyFreezeWindowAt_trace_eq_of_freezes frozen index] at hFail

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
    res.beatsInternalFrozen (candidate.agent seed) (res.candidateWithin seed) hw frozen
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

theorem PolyResult.refuses_uncoupledRouter {Seed : Type} [Nonempty Seed]
    {piface : PolyInterface} {scope : Frame2Scope} {task : PolyTask piface}
    {Within : PolyAgent piface → Prop} {cutoff freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PolyPublicSolverClass piface Within}
    {constituents : PolyUncomposedConstituents piface}
    {naiveWiring : PolySoundNaiveWiring piface Within constituents}
    {candidate : SeededPolyAgent Seed piface}
    (res : PolyResult scope task Within cutoff freezeWindow requirePerceiving
      publicSolvers constituents naiveWiring candidate)
    (hScope : scope = .compositional) (seed : Seed)
    (hRouter : IsPolyConstituentUncoupledRouter constituents (candidate.agent seed)) : False := by
  obtain ⟨index, hFail⟩ := res.beatsUncoupledRouter hScope (candidate.agent seed) hRouter
  exact hFail (res.candidateMeets seed index)

theorem PolyResult.refuses_parallelProduct {Seed : Type} [Nonempty Seed]
    {piface : PolyInterface} {scope : Frame2Scope} {task : PolyTask piface}
    {Within : PolyAgent piface → Prop} {cutoff freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PolyPublicSolverClass piface Within}
    {constituents : PolyUncomposedConstituents piface}
    {naiveWiring : PolySoundNaiveWiring piface Within constituents}
    {candidate : SeededPolyAgent Seed piface}
    (res : PolyResult scope task Within cutoff freezeWindow requirePerceiving
      publicSolvers constituents naiveWiring candidate)
    (hScope : scope = .compositional) (seed : Seed)
    (hProd : IsPolyConstituentParallelProduct constituents (candidate.agent seed)) : False := by
  obtain ⟨index, hFail⟩ := res.beatsParallelProduct hScope (candidate.agent seed) hProd
  exact hFail (res.candidateMeets seed index)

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

def IsPolyParallelProductMixture {Seed : Type} {piface : PolyInterface}
    (constituents : PolyUncomposedConstituents piface) (dist : SeedDist Seed)
    (rival : SeededPolyAgent Seed piface) : Prop :=
  ∀ seed ∈ dist.support, IsPolyConstituentParallelProduct constituents (rival.agent seed)

def IsPolyUncoupledRouterMixture {Seed : Type} {piface : PolyInterface}
    (constituents : PolyUncomposedConstituents piface) (dist : SeedDist Seed)
    (rival : SeededPolyAgent Seed piface) : Prop :=
  ∀ seed ∈ dist.support, IsPolyConstituentUncoupledRouter constituents (rival.agent seed)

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
  IsPolyExternallyFrozenRival Within cutoff freezeWindow agent ∨
  (∃ p, publicSolvers.Admissible p ∧ agent = publicSolvers.solver p) ∨
  (scope = .compositional ∧ ∃ c : constituents.ConstituentId, agent = constituents.agent c) ∨
  (scope = .compositional ∧ ∃ p, naiveWiring.Admissible p ∧ agent = naiveWiring.wired p) ∨
  (scope = .compositional ∧ IsPolyConstituentUncoupledRouter constituents agent)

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
  AdmissibleAct : (i : family.Index) → ℕ → (family.world i).State → PolyAction piface → Prop
  ActChan : Fin k → Type
  actProj : (j : Fin k) → PolyAction piface → ActChan j
  combine : ActionMask piface.maxActions → ((j : Fin k) → ActChan j) → PolyAction piface
  combineLegal : ∀ (mask : ActionMask piface.maxActions) (acts : (j : Fin k) → ActChan j),
    PolyAction.Legal mask (combine mask acts)
  StateChan : Fin k → family.Index → Type
  stateProj : (j : Fin k) → (i : family.Index) → (family.world i).State → StateChan j i
  stepChan : (j : Fin k) → (i : family.Index) → StateChan j i → ActChan j → StateChan j i
  constituentAdmissible : ∀ (j : Fin k) (seed : Seed), seed ∈ spec.dist.support →
    ∀ (i : family.Index) (t : ℕ), t < splitHorizon →
    AdmissibleAct i t
      (PolyKernel.stateAt (family.world i) ((member j).agent seed) (family.start i) t)
      (PolyKernel.actionAt (family.world i) ((member j).agent seed) (family.start i) t)
  jointRealizable : ∀ (seed : Seed), seed ∈ spec.dist.support →
    ∀ (i : family.Index) (t : ℕ), t < actSteps splitHorizon includeTerminalAct →
    ∀ (s : (family.world i).State),
    PolyExactReachableAct (family.world i) (family.start i) (AdmissibleAct i) t s →
    (∀ j, stateProj j i s = stateProj j i
      (PolyKernel.stateAt (family.world i) ((member j).agent seed) (family.start i) t)) →
    ∃ a : PolyAction piface,
      PolyAction.Legal ((family.world i).percept s).available a ∧
      AdmissibleAct i t s a ∧
      ∀ j, actProj j a = actProj j
        (PolyKernel.actionAt (family.world i) ((member j).agent seed) (family.start i) t)
  combineAdmissible : ∀ (i : family.Index) (t : ℕ),
    t < actSteps splitHorizon includeTerminalAct →
    ∀ (s : (family.world i).State),
    PolyExactReachableAct (family.world i) (family.start i) (AdmissibleAct i) t s →
    ∀ (acts : (j : Fin k) → ActChan j),
    (∃ a : PolyAction piface,
      PolyAction.Legal ((family.world i).percept s).available a ∧
      AdmissibleAct i t s a ∧ ∀ j', actProj j' a = acts j') →
    AdmissibleAct i t s (combine ((family.world i).percept s).available acts)
  actProj_combine : ∀ (i : family.Index) (t : ℕ),
    t < actSteps splitHorizon includeTerminalAct →
    ∀ (s : (family.world i).State),
    PolyExactReachableAct (family.world i) (family.start i) (AdmissibleAct i) t s →
    ∀ (acts : (j : Fin k) → ActChan j),
    (∃ a : PolyAction piface,
      PolyAction.Legal ((family.world i).percept s).available a ∧
      AdmissibleAct i t s a ∧ ∀ j', actProj j' a = acts j') →
    ∀ (j : Fin k), actProj j (combine ((family.world i).percept s).available acts) = acts j
  nonInterfering : ∀ (j : Fin k) (i : family.Index) (t : ℕ), t < splitHorizon →
    ∀ (s : (family.world i).State),
    PolyExactReachableAct (family.world i) (family.start i) (AdmissibleAct i) t s →
    ∀ (a : PolyAction piface),
      PolyAction.Legal ((family.world i).percept s).available a →
      AdmissibleAct i t s a →
      stateProj j i ((family.world i).step s a) =
        stepChan j i (stateProj j i s) (actProj j a)
  MemEquiv : (j : Fin k) → (seed : Seed) → (i : family.Index) → (t : ℕ) →
    ((member j).agent seed).Memory → ((member j).agent seed).Memory → Prop
  memEquiv_init : ∀ (j : Fin k) (seed : Seed) (i : family.Index),
    MemEquiv j seed i 0 ((member j).agent seed).initial ((member j).agent seed).initial
  channelLocal : ∀ (j : Fin k) (seed : Seed), seed ∈ spec.dist.support →
    ∀ (i : family.Index) (t : ℕ), t < actSteps splitHorizon includeTerminalAct →
    ∀ (m₁ m₂ : ((member j).agent seed).Memory) (s₁ s₂ : (family.world i).State),
    PolyExactReachableAct (family.world i) (family.start i) (AdmissibleAct i) t s₁ →
    PolyExactReachableAct (family.world i) (family.start i) (AdmissibleAct i) t s₂ →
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
    PolyValidTraceWithinAct (family.world i) (family.start i) (AdmissibleAct i)
      splitHorizon includeTerminalAct tr →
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

theorem PolyExpectedRegretParallelChannelFactorization.isPolyParallelProductMixture {Seed : Type}
    {piface : PolyInterface} {family : PolyWorldClass piface}
    {spec : PolyExpectedRegretSpec Seed piface family} {maxHorizon : ℕ}
    {constituents : PolyUncomposedConstituents piface}
    (split : PolyExpectedRegretParallelChannelFactorization spec maxHorizon constituents) :
    IsPolyParallelProductMixture constituents spec.dist split.parallelProduct := by
  intro seed hs
  let mem : Fin split.k → constituents.ConstituentId :=
    fun j => Classical.choose (split.memberMix j seed hs)
  have hFun : (fun j => (split.member j).agent seed) = fun j => constituents.agent (mem j) :=
    funext fun j => Classical.choose_spec (split.memberMix j seed hs)
  refine ⟨split.k, mem, split.ActChan, split.actProj, split.combine, split.combineLegal, ?_⟩
  change parallelProductPolyAgentK (fun j => (split.member j).agent seed)
    split.ActChan split.actProj split.combine split.combineLegal = _
  rw [hFun]

theorem PolyExpectedRegretParallelChannelFactorization.parallelProduct_meets {Seed : Type}
    {piface : PolyInterface} {family : PolyWorldClass piface}
    {spec : PolyExpectedRegretSpec Seed piface family} {maxHorizon : ℕ}
    {constituents : PolyUncomposedConstituents piface}
    (split : PolyExpectedRegretParallelChannelFactorization spec maxHorizon constituents) :
    PolyMeetsExpectedRegret (spec.upTo maxHorizon) split.parallelProduct := by
  rw [polyMeetsExpectedRegret_upTo_iff]
  intro i h hMin hLe
  have hPoint : ∀ seed ∈ spec.dist.support,
      spec.regret i h
          (polyTraceOf (family.world i) (split.parallelProduct.agent seed) (family.start i)) ≤
        split.jointRegret i h (fun j =>
          (fun t : Fin (split.splitHorizon + 1) =>
            split.stateProj j i (polyTraceOf (family.world i) ((split.member j).agent seed)
              (family.start i) t.val).1,
           fun t : Fin (actSteps split.splitHorizon split.includeTerminalAct) =>
            split.actProj j (polyTraceOf (family.world i) ((split.member j).agent seed)
              (family.start i) t.val).2)) := by
    intro seed hs
    obtain ⟨hValid, hChans⟩ := parallelProductPolyAgentK_chanTrace_eq_within
      (fun j => (split.member j).agent seed) split.ActChan split.actProj split.combine
      split.combineLegal (family.world i) (family.start i) split.splitHorizon
      split.includeTerminalAct (split.AdmissibleAct i) (fun j => split.StateChan j i)
      (fun j => split.stateProj j i) (fun j => split.stepChan j i)
      (fun j => split.constituentAdmissible j seed hs i) (split.jointRealizable seed hs i)
      (split.combineAdmissible i) (split.actProj_combine i)
      (fun j => split.nonInterfering j i) (fun j => split.MemEquiv j seed i)
      (fun j => split.memEquiv_init j seed i) (fun j => split.channelLocal j seed hs i)
    have hLeJoint := split.regretLeJoint i h hMin hLe
      (polyTraceOf (family.world i) (split.parallelProduct.agent seed) (family.start i)) hValid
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
              (family.start i) t.val).2)) :=
      funext hChans
    rwa [hEq] at hLeJoint
  exact le_trans (spec.dist.expect_mono hPoint) (split.jointExpectBound i h hMin hLe)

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
  AdmissibleAct := split.AdmissibleAct
  ActChan := split.ActChan
  actProj := split.actProj
  combine := split.combine
  combineLegal := split.combineLegal
  StateChan := split.StateChan
  stateProj := split.stateProj
  stepChan := split.stepChan
  constituentAdmissible := split.constituentAdmissible
  jointRealizable := split.jointRealizable
  combineAdmissible := split.combineAdmissible
  actProj_combine := split.actProj_combine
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
  cutoffPos : 0 < cutoff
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
  naiveWiringCovers : scope = .compositional →
    PolyNaiveWiringCoversDistinct family horizon naiveWiring
  nonDecomposable : scope = .compositional →
    PolyExpectedRegretNonDecomposableOver (spec.upTo horizon) constituents
  nonFactorized : scope = .compositional →
    PolyExpectedRegretNonFactorizedOver spec horizon constituents

theorem PolyExpectedRegretResult.beatsUnionRivalMixture_traceEq {Seed : Type}
    {piface : PolyInterface} {scope : Frame2Scope} {family : PolyWorldClass piface}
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
    (hMix : ∀ seed ∈ rivalDist.support, ∃ r : PolyAgent piface,
      IsPolyActiveRival scope family Within cutoff freezeWindow requirePerceiving
        publicSolvers constituents naiveWiring r ∧
      ∀ index, polyTraceOf (family.world index) r (family.start index) =
        polyTraceOf (family.world index) (rival.agent seed) (family.start index)) :
    ¬ PolyMeetsExpectedRegret ((spec.withDist rivalDist).upTo horizon) rival := by
  let := Classical.propDecidable
  let wrapped : SeededPolyAgent RivalSeed piface :=
    ⟨fun s =>
      if hs : s ∈ rivalDist.support then Classical.choose (hMix s hs) else rival.agent s⟩
  intro hMet
  refine res.beatsUnionRivalMixture RivalSeed rivalDist wrapped (fun s hs => ?_) ?_
  · simp only [wrapped, hs, ↓reduceDIte]
    exact (Classical.choose_spec (hMix s hs)).1
  · rw [polyMeetsExpectedRegret_upTo_iff] at hMet ⊢
    intro index h hMin hLe
    have hEq : rivalDist.expect (fun s =>
        spec.regret index h
          (polyTraceOf (family.world index) (wrapped.agent s) (family.start index))) =
      rivalDist.expect (fun s =>
        spec.regret index h
          (polyTraceOf (family.world index) (rival.agent s) (family.start index))) := by
      refine rivalDist.expect_congr fun s hs => ?_
      simp only [wrapped, hs, ↓reduceDIte]
      rw [(Classical.choose_spec (hMix s hs)).2 index]
    dsimp only [PolyExpectedRegretSpec.withDist]
    rw [hEq]
    exact hMet index h hMin hLe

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

theorem PolyExpectedRegretResult.beatsExternallyFrozen {Seed : Type} {piface : PolyInterface}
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
    (frozen : ∀ seed ∈ rivalDist.support,
      IsPolyExternallyFrozenRival Within cutoff freezeWindow (rival.agent seed)) :
    ¬ PolyMeetsExpectedRegret ((spec.withDist rivalDist).upTo horizon) rival :=
  res.beatsUnionRivalMixture RivalSeed rivalDist rival fun s hs =>
    Or.inr (Or.inr (Or.inr (Or.inl (frozen s hs))))

theorem PolyExpectedRegretResult.beatsFreezeAt_le {Seed : Type} {piface : PolyInterface}
    {scope : Frame2Scope} {family : PolyWorldClass piface}
    {spec : PolyExpectedRegretSpec Seed piface family} {Within : PolyAgent piface → Prop}
    {cutoff horizon freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PolyPublicSolverClass piface Within}
    {constituents : PolyUncomposedConstituents piface}
    {naiveWiring : PolySoundNaiveWiring piface Within constituents}
    {candidate : SeededPolyAgent Seed piface}
    (res : PolyExpectedRegretResult scope family spec Within cutoff horizon freezeWindow
      requirePerceiving publicSolvers constituents naiveWiring candidate)
    {t : ℕ} (ht : t ≤ cutoff) (RivalSeed : Type) (rivalDist : SeedDist RivalSeed)
    (rival : SeededPolyAgent RivalSeed piface)
    (fits : ∀ seed ∈ rivalDist.support, Within (rival.agent seed)) :
    ¬ PolyMeetsExpectedRegret ((spec.withDist rivalDist).upTo horizon)
      ⟨fun s => polyFreezeAt t (rival.agent s)⟩ := by
  intro hMet
  let wrapped : SeededPolyAgent RivalSeed piface :=
    ⟨fun s => polyFreezeWindowAt t 0 (rival.agent s)
      (fun mem _ _ curr => ((rival.agent s).act mem curr).1)
      (fun mem _ _ curr => (rival.agent s).legal mem curr)⟩
  refine res.beatsExternallyFrozen RivalSeed rivalDist wrapped
    (fun s hs => ⟨rival.agent s, fits s hs, t, ht, 0, Nat.zero_le freezeWindow,
      fun mem _ _ curr => ((rival.agent s).act mem curr).1,
      fun mem _ _ curr => (rival.agent s).legal mem curr, rfl⟩) ?_
  intro index h hMin
  have hEq : rivalDist.expect (fun s => ((spec.withDist rivalDist).upTo horizon).regret index h
      (polyTraceOf (family.world index) (wrapped.agent s) (family.start index))) =
    rivalDist.expect (fun s => ((spec.withDist rivalDist).upTo horizon).regret index h
      (polyTraceOf (family.world index) (polyFreezeAt t (rival.agent s))
        (family.start index))) :=
    rivalDist.expect_congr fun s _ =>
      congrArg _ (polyFreezeAt_trace_eq_polyFreezeWindowAt (family.world index) (family.start index)
        t (rival.agent s)).symm
  change rivalDist.expect _ ≤ _
  rw [hEq]
  exact hMet index h hMin

theorem PolyExpectedRegretResult.beatsFreezeAt {Seed : Type} {piface : PolyInterface}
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
    (fits : ∀ seed ∈ rivalDist.support, Within (rival.agent seed)) :
    ¬ PolyMeetsExpectedRegret ((spec.withDist rivalDist).upTo horizon)
      ⟨fun s => polyFreezeAt cutoff (rival.agent s)⟩ :=
  res.beatsFreezeAt_le le_rfl RivalSeed rivalDist rival fits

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
    ¬ PolyMeetsExpectedRegret ((spec.withDist rivalDist).upTo horizon) rival := by
  intro hMet
  let wrapped : SeededPolyAgent RivalSeed piface :=
    ⟨fun s => polyFreezeWindowAt cutoff w (rival.agent s)
      (polyFreezeWindowPostPolicy (rival.agent s) w)
      (polyFreezeWindowPostPolicy_legal (rival.agent s) w)⟩
  refine res.beatsExternallyFrozen RivalSeed rivalDist wrapped
    (fun s hs => ⟨rival.agent s, fits s hs, cutoff, le_rfl, w, hw,
      polyFreezeWindowPostPolicy (rival.agent s) w,
      polyFreezeWindowPostPolicy_legal (rival.agent s) w, rfl⟩) ?_
  intro index h hMin
  have hEq : rivalDist.expect (fun s => ((spec.withDist rivalDist).upTo horizon).regret index h
      (polyTraceOf (family.world index) (wrapped.agent s) (family.start index))) =
    rivalDist.expect (fun s => ((spec.withDist rivalDist).upTo horizon).regret index h
      (polyTraceOf (family.world index) (rival.agent s) (family.start index))) :=
    rivalDist.expect_congr fun s hs =>
      congrArg _ (polyFreezeWindowAt_trace_eq_of_freezes (frozen s hs) index)
  change rivalDist.expect _ ≤ _
  rw [hEq]
  exact hMet index h hMin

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
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hScope, hNaive s hs⟩))))))

theorem PolyExpectedRegretResult.beatsUncoupledRouter {Seed : Type} {piface : PolyInterface}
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
    (hRouter : IsPolyUncoupledRouterMixture constituents rivalDist rival) :
    ¬ PolyMeetsExpectedRegret ((spec.withDist rivalDist).upTo horizon) rival :=
  res.beatsUnionRivalMixture RivalSeed rivalDist rival fun s hs =>
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hScope, hRouter s hs⟩))))))

theorem PolyExpectedRegretResult.beatsParallelProduct {Seed : Type} {piface : PolyInterface}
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
    (hProd : IsPolyParallelProductMixture constituents rivalDist rival) :
    ¬ PolyMeetsExpectedRegret ((spec.withDist rivalDist).upTo horizon) rival :=
  res.beatsUnionRivalMixture_traceEq RivalSeed rivalDist rival fun s hs => by
    obtain ⟨router, hRouter, hTr⟩ := (hProd s hs).exists_traceEq_uncoupledRouter
    exact ⟨router,
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hScope, hRouter⟩)))))),
      fun index => hTr (family.world index) (family.start index)⟩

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

theorem PolyExpectedRegretResult.refuses_uncoupledRouter {Seed : Type} {piface : PolyInterface}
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
    (hRouter : IsPolyUncoupledRouterMixture constituents spec.dist candidate) : False :=
  res.beatsUncoupledRouter hScope Seed spec.dist candidate hRouter (res.candidateMeets.upTo horizon)

theorem PolyExpectedRegretResult.refuses_parallelProduct {Seed : Type} {piface : PolyInterface}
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
    (hProd : IsPolyParallelProductMixture constituents spec.dist candidate) : False :=
  res.beatsParallelProduct hScope Seed spec.dist candidate hProd (res.candidateMeets.upTo horizon)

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
  AdmissibleAct : (i : family.Index) → ℕ → (family.world i).State → PolyAction piface → Prop
  ActChan : Fin k → Type
  actProj : (j : Fin k) → PolyAction piface → ActChan j
  combine : ActionMask piface.maxActions → ((j : Fin k) → ActChan j) → PolyAction piface
  combineLegal : ∀ (mask : ActionMask piface.maxActions) (acts : (j : Fin k) → ActChan j),
    PolyAction.Legal mask (combine mask acts)
  StateChan : Fin k → family.Index → Type
  stateProj : (j : Fin k) → (i : family.Index) → (family.world i).State → StateChan j i
  stepChan : (j : Fin k) → (i : family.Index) → StateChan j i → ActChan j → StateChan j i
  constituentAdmissible : ∀ (j : Fin k) (seed : Seed), seed ∈ spec.dist.support →
    ∀ (i : family.Index) (t : ℕ), t < splitHorizon →
    AdmissibleAct i t
      (PolyKernel.stateAt (family.world i) ((member j).agent seed) (family.start i) t)
      (PolyKernel.actionAt (family.world i) ((member j).agent seed) (family.start i) t)
  jointRealizable : ∀ (seed : Seed), seed ∈ spec.dist.support →
    ∀ (i : family.Index) (t : ℕ), t < actSteps splitHorizon includeTerminalAct →
    ∀ (s : (family.world i).State),
    PolyExactReachableAct (family.world i) (family.start i) (AdmissibleAct i) t s →
    (∀ j, stateProj j i s = stateProj j i
      (PolyKernel.stateAt (family.world i) ((member j).agent seed) (family.start i) t)) →
    ∃ a : PolyAction piface,
      PolyAction.Legal ((family.world i).percept s).available a ∧
      AdmissibleAct i t s a ∧
      ∀ j, actProj j a = actProj j
        (PolyKernel.actionAt (family.world i) ((member j).agent seed) (family.start i) t)
  combineAdmissible : ∀ (i : family.Index) (t : ℕ),
    t < actSteps splitHorizon includeTerminalAct →
    ∀ (s : (family.world i).State),
    PolyExactReachableAct (family.world i) (family.start i) (AdmissibleAct i) t s →
    ∀ (acts : (j : Fin k) → ActChan j),
    (∃ a : PolyAction piface,
      PolyAction.Legal ((family.world i).percept s).available a ∧
      AdmissibleAct i t s a ∧ ∀ j', actProj j' a = acts j') →
    AdmissibleAct i t s (combine ((family.world i).percept s).available acts)
  actProj_combine : ∀ (i : family.Index) (t : ℕ),
    t < actSteps splitHorizon includeTerminalAct →
    ∀ (s : (family.world i).State),
    PolyExactReachableAct (family.world i) (family.start i) (AdmissibleAct i) t s →
    ∀ (acts : (j : Fin k) → ActChan j),
    (∃ a : PolyAction piface,
      PolyAction.Legal ((family.world i).percept s).available a ∧
      AdmissibleAct i t s a ∧ ∀ j', actProj j' a = acts j') →
    ∀ (j : Fin k), actProj j (combine ((family.world i).percept s).available acts) = acts j
  nonInterfering : ∀ (j : Fin k) (i : family.Index) (t : ℕ), t < splitHorizon →
    ∀ (s : (family.world i).State),
    PolyExactReachableAct (family.world i) (family.start i) (AdmissibleAct i) t s →
    ∀ (a : PolyAction piface),
      PolyAction.Legal ((family.world i).percept s).available a →
      AdmissibleAct i t s a →
      stateProj j i ((family.world i).step s a) =
        stepChan j i (stateProj j i s) (actProj j a)
  MemEquiv : (j : Fin k) → (seed : Seed) → (i : family.Index) → (t : ℕ) →
    ((member j).agent seed).Memory → ((member j).agent seed).Memory → Prop
  memEquiv_init : ∀ (j : Fin k) (seed : Seed) (i : family.Index),
    MemEquiv j seed i 0 ((member j).agent seed).initial ((member j).agent seed).initial
  channelLocal : ∀ (j : Fin k) (seed : Seed), seed ∈ spec.dist.support →
    ∀ (i : family.Index) (t : ℕ), t < actSteps splitHorizon includeTerminalAct →
    ∀ (m₁ m₂ : ((member j).agent seed).Memory) (s₁ s₂ : (family.world i).State),
    PolyExactReachableAct (family.world i) (family.start i) (AdmissibleAct i) t s₁ →
    PolyExactReachableAct (family.world i) (family.start i) (AdmissibleAct i) t s₂ →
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
    PolyValidTraceWithinAct (family.world i) (family.start i) (AdmissibleAct i)
      splitHorizon includeTerminalAct tr →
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

theorem PolyHighProbParallelChannelFactorization.isPolyParallelProductMixture {Seed : Type}
    {piface : PolyInterface} {family : PolyWorldClass piface}
    {spec : PolyHighProbSpec Seed piface family}
    {constituents : PolyUncomposedConstituents piface}
    (split : PolyHighProbParallelChannelFactorization spec constituents) :
    IsPolyParallelProductMixture constituents spec.dist split.parallelProduct := by
  intro seed hs
  let mem : Fin split.k → constituents.ConstituentId :=
    fun j => Classical.choose (split.memberMix j seed hs)
  have hFun : (fun j => (split.member j).agent seed) = fun j => constituents.agent (mem j) :=
    funext fun j => Classical.choose_spec (split.memberMix j seed hs)
  refine ⟨split.k, mem, split.ActChan, split.actProj, split.combine, split.combineLegal, ?_⟩
  change parallelProductPolyAgentK (fun j => (split.member j).agent seed)
    split.ActChan split.actProj split.combine split.combineLegal = _
  rw [hFun]

theorem PolyHighProbParallelChannelFactorization.parallelProduct_meets {Seed : Type}
    {piface : PolyInterface} {family : PolyWorldClass piface}
    {spec : PolyHighProbSpec Seed piface family}
    {constituents : PolyUncomposedConstituents piface}
    (split : PolyHighProbParallelChannelFactorization spec constituents) :
    PolyMeetsHighProb spec split.parallelProduct := by
  intro i
  refine le_trans (spec.dist.failProb_mono fun seed hs hNotGoal => ?_) (split.jointSmallFailure i)
  intro hJoint
  apply hNotGoal
  obtain ⟨hValid, hChans⟩ := parallelProductPolyAgentK_chanTrace_eq_within
    (fun j => (split.member j).agent seed) split.ActChan split.actProj split.combine
    split.combineLegal (family.world i) (family.start i) split.splitHorizon
    split.includeTerminalAct (split.AdmissibleAct i) (fun j => split.StateChan j i)
    (fun j => split.stateProj j i) (fun j => split.stepChan j i)
    (fun j => split.constituentAdmissible j seed hs i) (split.jointRealizable seed hs i)
    (split.combineAdmissible i) (split.actProj_combine i)
    (fun j => split.nonInterfering j i) (fun j => split.MemEquiv j seed i)
    (fun j => split.memEquiv_init j seed i) (fun j => split.channelLocal j seed hs i)
  refine split.goalOfChannels i _ hValid ?_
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
            (family.start i) t.val).2)) :=
    funext hChans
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
  cutoffPos : 0 < cutoff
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
  naiveWiringCovers : scope = .compositional →
    PolyNaiveWiringCoversDistinct family spec.horizon naiveWiring
  nonDecomposable : scope = .compositional → PolyHighProbNonDecomposableOver spec constituents
  nonFactorized : scope = .compositional → PolyHighProbNonFactorizedOver spec constituents

theorem PolyHighProbResult.beatsUnionRivalMixture_traceEq {Seed : Type} {piface : PolyInterface}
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
    (hMix : ∀ seed ∈ rivalDist.support, ∃ r : PolyAgent piface,
      IsPolyActiveRival scope family Within cutoff freezeWindow requirePerceiving
        publicSolvers constituents naiveWiring r ∧
      ∀ index, polyTraceOf (family.world index) r (family.start index) =
        polyTraceOf (family.world index) (rival.agent seed) (family.start index)) :
    ¬ PolyMeetsHighProb (spec.withDist rivalDist) rival := by
  let := Classical.propDecidable
  let wrapped : SeededPolyAgent RivalSeed piface :=
    ⟨fun s =>
      if hs : s ∈ rivalDist.support then Classical.choose (hMix s hs) else rival.agent s⟩
  intro hMet
  refine res.beatsUnionRivalMixture RivalSeed rivalDist wrapped (fun s hs => ?_) ?_
  · simp only [wrapped, hs, ↓reduceDIte]
    exact (Classical.choose_spec (hMix s hs)).1
  · intro index
    refine le_trans (rivalDist.failProb_mono fun s hs hNot => ?_) (hMet index)
    simp only [wrapped, hs, ↓reduceDIte] at hNot
    rwa [(Classical.choose_spec (hMix s hs)).2 index] at hNot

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

theorem PolyHighProbResult.beatsExternallyFrozen {Seed : Type} {piface : PolyInterface}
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
    (frozen : ∀ seed ∈ rivalDist.support,
      IsPolyExternallyFrozenRival Within cutoff freezeWindow (rival.agent seed)) :
    ¬ PolyMeetsHighProb (spec.withDist rivalDist) rival :=
  res.beatsUnionRivalMixture RivalSeed rivalDist rival fun s hs =>
    Or.inr (Or.inr (Or.inr (Or.inl (frozen s hs))))

theorem PolyHighProbResult.beatsFreezeAt_le {Seed : Type} {piface : PolyInterface}
    {scope : Frame2Scope} {family : PolyWorldClass piface}
    {spec : PolyHighProbSpec Seed piface family} {Within : PolyAgent piface → Prop}
    {cutoff freezeWindow : ℕ} {requirePerceiving : Bool}
    {publicSolvers : PolyPublicSolverClass piface Within}
    {constituents : PolyUncomposedConstituents piface}
    {naiveWiring : PolySoundNaiveWiring piface Within constituents}
    {candidate : SeededPolyAgent Seed piface}
    (res : PolyHighProbResult scope family spec Within cutoff freezeWindow
      requirePerceiving publicSolvers constituents naiveWiring candidate)
    {t : ℕ} (ht : t ≤ cutoff) (RivalSeed : Type) (rivalDist : SeedDist RivalSeed)
    (rival : SeededPolyAgent RivalSeed piface)
    (fits : ∀ seed ∈ rivalDist.support, Within (rival.agent seed)) :
    ¬ PolyMeetsHighProb (spec.withDist rivalDist) ⟨fun s => polyFreezeAt t (rival.agent s)⟩ :=
  by
    intro hMet
    let wrapped : SeededPolyAgent RivalSeed piface :=
      ⟨fun s => polyFreezeWindowAt t 0 (rival.agent s)
        (fun mem _ _ curr => ((rival.agent s).act mem curr).1)
        (fun mem _ _ curr => (rival.agent s).legal mem curr)⟩
    refine res.beatsExternallyFrozen RivalSeed rivalDist wrapped
      (fun s hs => ⟨rival.agent s, fits s hs, t, ht, 0, Nat.zero_le freezeWindow,
        fun mem _ _ curr => ((rival.agent s).act mem curr).1,
        fun mem _ _ curr => (rival.agent s).legal mem curr, rfl⟩) ?_
    intro index
    refine le_trans (rivalDist.failProb_mono fun s _ hNot => ?_) (hMet index)
    rwa [polyFreezeAt_trace_eq_polyFreezeWindowAt]

theorem PolyHighProbResult.beatsFreezeAt {Seed : Type} {piface : PolyInterface}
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
    (fits : ∀ seed ∈ rivalDist.support, Within (rival.agent seed)) :
    ¬ PolyMeetsHighProb (spec.withDist rivalDist) ⟨fun s => polyFreezeAt cutoff (rival.agent s)⟩ :=
  res.beatsFreezeAt_le le_rfl RivalSeed rivalDist rival fits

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
    ¬ PolyMeetsHighProb (spec.withDist rivalDist) rival := by
  intro hMet
  let wrapped : SeededPolyAgent RivalSeed piface :=
    ⟨fun s => polyFreezeWindowAt cutoff w (rival.agent s)
      (polyFreezeWindowPostPolicy (rival.agent s) w)
      (polyFreezeWindowPostPolicy_legal (rival.agent s) w)⟩
  refine res.beatsExternallyFrozen RivalSeed rivalDist wrapped
    (fun s hs => ⟨rival.agent s, fits s hs, cutoff, le_rfl, w, hw,
      polyFreezeWindowPostPolicy (rival.agent s) w,
      polyFreezeWindowPostPolicy_legal (rival.agent s) w, rfl⟩) ?_
  intro index
  refine le_trans (rivalDist.failProb_mono fun s hs hNot => ?_) (hMet index)
  rwa [polyFreezeWindowAt_trace_eq_of_freezes (frozen s hs) index] at hNot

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
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hScope, hNaive s hs⟩))))))

theorem PolyHighProbResult.beatsUncoupledRouter {Seed : Type} {piface : PolyInterface}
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
    (hRouter : IsPolyUncoupledRouterMixture constituents rivalDist rival) :
    ¬ PolyMeetsHighProb (spec.withDist rivalDist) rival :=
  res.beatsUnionRivalMixture RivalSeed rivalDist rival fun s hs =>
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hScope, hRouter s hs⟩))))))

theorem PolyHighProbResult.beatsParallelProduct {Seed : Type} {piface : PolyInterface}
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
    (hProd : IsPolyParallelProductMixture constituents rivalDist rival) :
    ¬ PolyMeetsHighProb (spec.withDist rivalDist) rival :=
  res.beatsUnionRivalMixture_traceEq RivalSeed rivalDist rival fun s hs => by
    obtain ⟨router, hRouter, hTr⟩ := (hProd s hs).exists_traceEq_uncoupledRouter
    exact ⟨router,
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hScope, hRouter⟩)))))),
      fun index => hTr (family.world index) (family.start index)⟩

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

theorem PolyHighProbResult.refuses_uncoupledRouter {Seed : Type} {piface : PolyInterface}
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
    (hRouter : IsPolyUncoupledRouterMixture constituents spec.dist candidate) : False :=
  res.beatsUncoupledRouter hScope Seed spec.dist candidate hRouter res.candidateMeets

theorem PolyHighProbResult.refuses_parallelProduct {Seed : Type} {piface : PolyInterface}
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
    (hProd : IsPolyParallelProductMixture constituents spec.dist candidate) : False :=
  res.beatsParallelProduct hScope Seed spec.dist candidate hProd res.candidateMeets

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
    (scope : Frame2Scope) (family : PolyWorldClass piface)
    (horizon : ℚ → ℕ)
    (Goal : (δ : ℚ) → (index : family.Index) →
      (ℕ → (family.world index).State × PolyAction piface) → Prop)
    (withinHorizon : ∀ (δ : ℚ) (index : family.Index)
      (tr₁ tr₂ : ℕ → (family.world index).State × PolyAction piface),
      (∀ t, t ≤ horizon δ → tr₁ t = tr₂ t) → Goal δ index tr₁ → Goal δ index tr₂)
    (sameWorld : ∀ (δ : ℚ) (first second : family.Index)
      (hw : family.world first = family.world second),
      hw ▸ family.start first = family.start second →
      ∀ trace : ℕ → (family.world first).State × PolyAction piface,
        Goal δ first trace → Goal δ second (hw ▸ trace))
    (maxFailBound : ℚ)
    (Seed : ℚ → Type)
    (dist : ∀ δ, 0 < δ → δ ≤ maxFailBound → SeedDist (Seed δ))
    (Within : ℚ → PolyAgent piface → Prop)
    (cutoff freezeWindow : ℚ → ℕ) (requirePerceiving : Bool)
    (publicSolvers : (δ : ℚ) → PolyPublicSolverClass piface (Within δ))
    (constituents : PolyUncomposedConstituents piface)
    (naiveWiring : (δ : ℚ) → PolySoundNaiveWiring piface (Within δ) constituents)
    (candidate : ∀ δ, SeededPolyAgent (Seed δ) piface) : Prop where
  maxFailBoundPos : 0 < maxFailBound
  maxFailBoundLtOne : maxFailBound < 1
  cutoffPos : ∀ (δ : ℚ), 0 < δ → δ ≤ maxFailBound → 0 < cutoff δ
  atDelta : ∀ (δ : ℚ) (hPos : 0 < δ) (hLe : δ ≤ maxFailBound),
    PolyHighProbResult scope family
      ⟨dist δ hPos hLe, horizon δ, δ, hPos, lt_of_le_of_lt hLe maxFailBoundLtOne, Goal δ,
        withinHorizon δ, sameWorld δ⟩
      (Within δ) (cutoff δ) (freezeWindow δ) requirePerceiving
      (publicSolvers δ) constituents (naiveWiring δ) (candidate δ)

theorem polyFixedHorizon_pac_finite_collapses_to_det {piface : PolyInterface}
    {family : PolyWorldClass piface} {M : ℕ} (enum : Fin M → family.Index)
    (surj : Function.Surjective enum)
    {Goal : (index : family.Index) →
      (ℕ → (family.world index).State × PolyAction piface) → Prop}
    {maxFailBound : ℚ} (hMaxPos : 0 < maxFailBound)
    {Seed : ℚ → Type}
    {dist : ∀ δ, 0 < δ → δ ≤ maxFailBound → SeedDist (Seed δ)}
    {candidate : ∀ δ, SeededPolyAgent (Seed δ) piface}
    (hPac : ∀ (δ : ℚ) (hPos : 0 < δ) (hLe : δ ≤ maxFailBound) (index : family.Index),
      (dist δ hPos hLe).failProb (fun s =>
        ¬ Goal index (polyTraceOf (family.world index) ((candidate δ).agent s)
          (family.start index))) ≤ δ) :
    ∃ (δ : ℚ) (s : Seed δ), ∀ index : family.Index,
      Goal index (polyTraceOf (family.world index) ((candidate δ).agent s)
        (family.start index)) := by
  have hM1Pos : (0 : ℚ) < (M : ℚ) + 1 := by
    have hNonneg : (0 : ℚ) ≤ (M : ℚ) := Nat.cast_nonneg M
    exact add_pos_of_nonneg_of_pos hNonneg zero_lt_one
  let invM1 : ℚ := (1 : ℚ) / ((M : ℚ) + 1)
  have hInvPos : 0 < invM1 := div_pos zero_lt_one hM1Pos
  let δ : ℚ := min maxFailBound invM1
  have hDeltaPos : 0 < δ := lt_min hMaxPos hInvPos
  have hDeltaLeMax : δ ≤ maxFailBound := min_le_left _ _
  have hDeltaLeInv : δ ≤ invM1 := min_le_right _ _
  let d := dist δ hDeltaPos hDeltaLeMax
  have hUnion :
      d.failProb (fun s => ∃ j : Fin M,
        ¬ Goal (enum j) (polyTraceOf (family.world (enum j)) ((candidate δ).agent s)
          (family.start (enum j)))) ≤ (M : ℚ) * δ := by
    refine le_trans (d.failProb_finExists_le _) ?_
    exact finSum_le_mul_const fun j => hPac δ hDeltaPos hDeltaLeMax (enum j)
  have hMulLtOne : (M : ℚ) * δ < 1 := by
    have hLe : (M : ℚ) * δ ≤ (M : ℚ) * invM1 :=
      mul_le_mul_of_nonneg_left hDeltaLeInv (Nat.cast_nonneg M)
    have hStep : (M : ℚ) * invM1 < 1 := by
      have hLt : (M : ℚ) < (M : ℚ) + 1 := lt_add_one (M : ℚ)
      have hDiv : (M : ℚ) / ((M : ℚ) + 1) < ((M : ℚ) + 1) / ((M : ℚ) + 1) :=
        div_lt_div_of_pos_right hLt hM1Pos
      rw [div_self (ne_of_gt hM1Pos)] at hDiv
      dsimp only [invM1]
      rwa [mul_one_div]
    exact lt_of_le_of_lt hLe hStep
  have hNotAllFail : ¬ (∀ s ∈ d.support, ∃ j : Fin M,
      ¬ Goal (enum j) (polyTraceOf (family.world (enum j)) ((candidate δ).agent s)
        (family.start (enum j)))) := by
    intro hAll
    have hOneLe : (1 : ℚ) ≤ (M : ℚ) * δ := by
      rw [← d.failProb_univ]
      exact le_trans (d.failProb_mono fun s hs _ => hAll s hs) hUnion
    exact not_lt_of_ge hOneLe hMulLtOne
  have hExists : ∃ s ∈ d.support, ∀ j : Fin M,
      Goal (enum j) (polyTraceOf (family.world (enum j)) ((candidate δ).agent s)
        (family.start (enum j))) := by
    apply Classical.byContradiction
    intro hNone
    apply hNotAllFail
    intro s hs
    apply Classical.byContradiction
    intro hNoJ
    exact hNone ⟨s, hs, fun j => Classical.byContradiction fun hFail => hNoJ ⟨j, hFail⟩⟩
  obtain ⟨s, _, hGood⟩ := hExists
  refine ⟨δ, s, fun index => ?_⟩
  obtain ⟨j, rfl⟩ := surj index
  exact hGood j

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
