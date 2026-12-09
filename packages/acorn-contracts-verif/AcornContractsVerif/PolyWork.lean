module

public import AcornContracts.Composition
public import AcornContracts.Cost
public import AcornContracts.Format
public import AcornContracts.Poly
public import AcornContractsVerif.Capacity
public import AcornContractsVerif.Kernel
public import AcornContractsVerif.PolyKernel
public import AcornContractsVerif.Targets.TrackBRung
public import AcornContractsVerif.Visits

@[expose] public section

namespace AcornVerif.PolyWork
open Acorn Acorn.Features Acorn.Poly Acorn.Composition Acorn.Checkpoint
open AcornVerif.Kernel AcornVerif.PolyKernel AcornVerif.Targets.TrackBRung

def repeatCharge {σ α : Type} : Nat → σ → CostedWith σ α → CostedWith σ α
  | 0, _, rest => rest
  | n + 1, site, rest => CostedWith.charge site (repeatCharge n site rest)

theorem repeatCharge_val {σ α : Type} (count : Nat) (site : σ) (rest : CostedWith σ α) :
    (repeatCharge count site rest).val = rest.val := by
  induction count with
  | zero => rfl
  | succ n ih => exact (CostedWith.charge_val site _).trans ih

theorem repeatCharge_work {σ α : Type} (count : Nat) (site : σ) (rest : CostedWith σ α)
    (κ : CostsOf σ) {base : Nat} (hBase : rest.work κ base) :
    (repeatCharge count site rest).work κ (count * κ site + base) := by
  induction count with
  | zero =>
    simpa [repeatCharge] using hBase
  | succ n ih =>
    refine (CostedWith.charge_work site (repeatCharge n site rest) κ _).mpr ?_
    refine ⟨n * κ site + base, ih, ?_⟩
    rw [Nat.succ_mul]
    omega

theorem repeatCharge_within {σ α : Type} (count : Nat) (site : σ) {rest : CostedWith σ α}
    {κ : CostsOf σ} {bound : Nat} (hRest : rest.Within κ bound) :
    (repeatCharge count site rest).Within κ (count * κ site + bound) := by
  induction count with
  | zero =>
    simpa [repeatCharge] using hRest
  | succ n ih =>
    refine (CostedWith.charge_within ih).mono ?_
    rw [Nat.succ_mul]
    omega

theorem not_within_of_work_lt {σ α : Type} {x : CostedWith σ α} {κ : CostsOf σ} {bound n : Nat}
    (hWork : x.work κ n) (hLt : bound < n) : ¬ x.Within κ bound :=
  fun hWithin => Nat.not_le.mpr hLt (hWithin n hWork)

theorem repeatCharge_op_work {σ α : Type} (count : Nat) (site : σ) (value : α) (κ : CostsOf σ) :
    (repeatCharge count site (CostedWith.op site value)).work κ (count * κ site + κ site) :=
  repeatCharge_work count site (CostedWith.op site value) κ
    ((CostedWith.op_work site value κ (κ site)).mpr rfl)

theorem repeatCharge_op_unit_work {σ α : Type} (count : Nat) (site : σ) (value : α) :
    (repeatCharge count site (CostedWith.op site value)).work (fun _ => 1) (count + 1) := by
  simpa using repeatCharge_op_work count site value (fun _ => 1)

theorem repeatCharge_op_within {σ α : Type} (count : Nat) (site : σ) (value : α) (κ : CostsOf σ) :
    (repeatCharge count site (CostedWith.op site value)).Within κ (count * κ site + κ site) :=
  repeatCharge_within count site (CostedWith.op_within site value κ)

theorem repeatCharge_op_not_within {σ α : Type} (count : Nat) (site : σ) (value : α)
    {bound : Nat} (hLe : bound ≤ count) :
    ¬ (repeatCharge count site (CostedWith.op site value)).Within (fun _ => 1) bound :=
  not_within_of_work_lt (repeatCharge_op_unit_work count site value) (Nat.lt_succ_of_le hLe)

theorem replicate_not_within_of_le {σ α : Type} [CostSite σ] (count : Nat) (value : α)
    {bound : Nat} (hLe : bound ≤ count) :
    ¬ (CostedWith.replicate (σ := σ) count value).Within (fun _ => 1) bound := by
  have hWork : (CostedWith.replicate (σ := σ) count value).work (fun _ => 1) (count + 1) := by
    refine (CostedWith.replicate_work count value (fun _ => 1) (count + 1)).mpr ?_
    simp [Library.control, Library.passes]
  exact not_within_of_work_lt hWork (Nat.lt_succ_of_le hLe)

theorem foldl_not_within_of_le {σ α β : Type} [CostSite σ]
    (step : β → α → CostedWith σ β) (init : β) (items : List α)
    {bound : Nat} (hLe : bound ≤ items.length) :
    ¬ (CostedWith.foldl step init items).Within (fun _ => 1) bound := by
  obtain ⟨steps, hSteps, _⟩ := CostedWith.foldlSteps_single step (fun _ => 1) items init
  have hCtrl : Library.foldl.control 1 items.length = items.length + 1 := by
    simp [Library.control, Library.passes]
  have hWork : (CostedWith.foldl step init items).work (fun _ => 1)
      (steps + (items.length + 1)) := by
    refine (CostedWith.foldl_work step init items (fun _ => 1) _).mpr ?_
    exact ⟨steps, hSteps, by rw [hCtrl]⟩
  exact not_within_of_work_lt hWork (by omega)

structure CostedKernelAgent (interface : Features.Interface) where
  agent : Kernel.Agent interface
  costSite : Type
  stepCosted : agent.Memory → Features.Percept interface →
    CostedWith costSite (Kernel.Act interface × agent.Memory)
  stepMatches : ∀ memory percept, (stepCosted memory percept).val = agent.act memory percept

def KernelWorkWithinAt {interface : Features.Interface} (costed : CostedKernelAgent interface)
    (κ : CostsOf costed.costSite) (maxWorkPerStep : Nat) : Prop :=
  ∀ memory percept, (costed.stepCosted memory percept).Within κ maxWorkPerStep

def KernelWorkWithin {interface : Features.Interface} (costed : CostedKernelAgent interface)
    (maxWorkPerStep : Nat) : Prop :=
  KernelWorkWithinAt costed (fun _ => 1) maxWorkPerStep

def KernelParametricWorkWithin {interface : Features.Interface}
    (costed : CostedKernelAgent interface) (stepWork : CostsOf costed.costSite → Nat) : Prop :=
  ∀ κ, KernelWorkWithinAt costed κ (stepWork κ)

structure KernelWorkAgent (interface : Features.Interface) extends
    CostedKernelAgent interface where
  maxWorkPerStep : Nat
  workWithin : KernelWorkWithin toCostedKernelAgent maxWorkPerStep

theorem KernelWorkWithinAt.mono {interface : Features.Interface}
    {costed : CostedKernelAgent interface} {κ : CostsOf costed.costSite} {a b : Nat}
    (hFits : KernelWorkWithinAt costed κ a) (hLe : a ≤ b) :
    KernelWorkWithinAt costed κ b :=
  fun memory percept => (hFits memory percept).mono hLe

theorem KernelWorkWithin.mono {interface : Features.Interface}
    {costed : CostedKernelAgent interface} {a b : Nat}
    (hFits : KernelWorkWithin costed a) (hLe : a ≤ b) :
    KernelWorkWithin costed b :=
  KernelWorkWithinAt.mono hFits hLe

theorem KernelParametricWorkWithin.toKernelWorkWithin {interface : Features.Interface}
    {costed : CostedKernelAgent interface} {stepWork : CostsOf costed.costSite → Nat}
    {maxWorkPerStep : Nat} (hParam : KernelParametricWorkWithin costed stepWork)
    (hUnit : stepWork (fun _ => 1) ≤ maxWorkPerStep) :
    KernelWorkWithin costed maxWorkPerStep :=
  (hParam (fun _ => 1)).mono hUnit

theorem KernelWorkWithin.exists_stepCost {interface : Features.Interface}
    {costed : CostedKernelAgent interface} {maxWorkPerStep : Nat}
    (hFits : KernelWorkWithin costed maxWorkPerStep)
    (memory : costed.agent.Memory) (percept : Features.Percept interface) :
    ∃ n, (costed.stepCosted memory percept).work (fun _ => 1) n ∧ n ≤ maxWorkPerStep ∧
      ∀ m, (costed.stepCosted memory percept).work (fun _ => 1) m → m = n := by
  obtain ⟨n, hWork, hUniq⟩ := (costed.stepCosted memory percept).single (fun _ => 1)
  exact ⟨n, hWork, hFits memory percept n hWork, hUniq⟩

theorem KernelWorkWithin.not_of_witness {interface : Features.Interface}
    {costed : CostedKernelAgent interface} {maxWorkPerStep n : Nat}
    (memory : costed.agent.Memory) (percept : Features.Percept interface)
    (hWork : (costed.stepCosted memory percept).work (fun _ => 1) n)
    (hLt : maxWorkPerStep < n) : ¬ KernelWorkWithin costed maxWorkPerStep :=
  fun hWithin => not_within_of_work_lt hWork hLt (hWithin memory percept)

def CostedKernelAgent.resume {interface : Features.Interface}
    (costed : CostedKernelAgent interface) (memory : costed.agent.Memory) :
    CostedKernelAgent interface where
  agent := costed.agent.resume memory
  costSite := costed.costSite
  stepCosted := costed.stepCosted
  stepMatches := costed.stepMatches

theorem CostedKernelAgent.resume_workWithinAt {interface : Features.Interface}
    (costed : CostedKernelAgent interface) (memory : costed.agent.Memory)
    (κ : CostsOf costed.costSite) (maxWorkPerStep : Nat) :
    KernelWorkWithinAt (costed.resume memory) κ maxWorkPerStep ↔
      KernelWorkWithinAt costed κ maxWorkPerStep :=
  Iff.rfl

theorem CostedKernelAgent.resume_workWithin {interface : Features.Interface}
    (costed : CostedKernelAgent interface) (memory : costed.agent.Memory)
    (maxWorkPerStep : Nat) :
    KernelWorkWithin (costed.resume memory) maxWorkPerStep ↔
      KernelWorkWithin costed maxWorkPerStep :=
  Iff.rfl

def KernelWorkAgent.resume {interface : Features.Interface}
    (workAgent : KernelWorkAgent interface) (memory : workAgent.agent.Memory) :
    KernelWorkAgent interface where
  toCostedKernelAgent := workAgent.toCostedKernelAgent.resume memory
  maxWorkPerStep := workAgent.maxWorkPerStep
  workWithin := workAgent.workWithin

def KernelWorkAgent.weaken {interface : Features.Interface}
    (workAgent : KernelWorkAgent interface) {bound : Nat}
    (hLe : workAgent.maxWorkPerStep ≤ bound) : KernelWorkAgent interface where
  toCostedKernelAgent := workAgent.toCostedKernelAgent
  maxWorkPerStep := bound
  workWithin := workAgent.workWithin.mono hLe

def CostedKernelAgent.mapSite {interface : Features.Interface} {τ : Type}
    (costed : CostedKernelAgent interface) (f : costed.costSite → τ) :
    CostedKernelAgent interface where
  agent := costed.agent
  costSite := τ
  stepCosted memory percept := (costed.stepCosted memory percept).mapSite f
  stepMatches memory percept :=
    (CostedWith.mapSite_val f _).trans (costed.stepMatches memory percept)

theorem CostedKernelAgent.mapSite_workWithinAt_iff {interface : Features.Interface} {τ : Type}
    (costed : CostedKernelAgent interface) (f : costed.costSite → τ)
    (κ : CostsOf τ) (maxWorkPerStep : Nat) :
    KernelWorkWithinAt (costed.mapSite f) κ maxWorkPerStep ↔
      KernelWorkWithinAt costed (fun s => κ (f s)) maxWorkPerStep := by
  constructor
  · intro h memory percept
    exact (CostedWith.mapSite_within_iff f _ κ maxWorkPerStep).mp (h memory percept)
  · intro h memory percept
    exact (CostedWith.mapSite_within_iff f _ κ maxWorkPerStep).mpr (h memory percept)

theorem CostedKernelAgent.mapSite_workWithin_iff {interface : Features.Interface} {τ : Type}
    (costed : CostedKernelAgent interface) (f : costed.costSite → τ) (maxWorkPerStep : Nat) :
    KernelWorkWithin (costed.mapSite f) maxWorkPerStep ↔
      KernelWorkWithin costed maxWorkPerStep :=
  CostedKernelAgent.mapSite_workWithinAt_iff costed f (fun _ => 1) maxWorkPerStep

structure CostedPolyAgent (iface : PolyInterface) where
  agent : PolyAgent iface
  costSite : Type
  stepCosted : agent.Memory → PolyPercept iface →
    CostedWith costSite (PolyAction iface × agent.Memory)
  stepMatches : ∀ memory percept, (stepCosted memory percept).val = agent.act memory percept

def WorkWithinAt {iface : PolyInterface} (costed : CostedPolyAgent iface)
    (κ : CostsOf costed.costSite) (maxWorkPerStep : Nat) : Prop :=
  ∀ memory percept, (costed.stepCosted memory percept).Within κ maxWorkPerStep

def WorkWithin {iface : PolyInterface} (costed : CostedPolyAgent iface)
    (maxWorkPerStep : Nat) : Prop :=
  WorkWithinAt costed (fun _ => 1) maxWorkPerStep

def ParametricWorkWithin {iface : PolyInterface} (costed : CostedPolyAgent iface)
    (stepWork : CostsOf costed.costSite → Nat) : Prop :=
  ∀ κ, WorkWithinAt costed κ (stepWork κ)

structure PolyWorkAgent (iface : PolyInterface) extends CostedPolyAgent iface where
  maxWorkPerStep : Nat
  workWithin : WorkWithin toCostedPolyAgent maxWorkPerStep

theorem WorkWithinAt.mono {iface : PolyInterface} {costed : CostedPolyAgent iface}
    {κ : CostsOf costed.costSite} {a b : Nat}
    (hFits : WorkWithinAt costed κ a) (hLe : a ≤ b) :
    WorkWithinAt costed κ b :=
  fun memory percept => (hFits memory percept).mono hLe

theorem WorkWithin.mono {iface : PolyInterface} {costed : CostedPolyAgent iface} {a b : Nat}
    (hFits : WorkWithin costed a) (hLe : a ≤ b) :
    WorkWithin costed b :=
  WorkWithinAt.mono hFits hLe

theorem ParametricWorkWithin.toWorkWithin {iface : PolyInterface}
    {costed : CostedPolyAgent iface} {stepWork : CostsOf costed.costSite → Nat}
    {maxWorkPerStep : Nat} (hParam : ParametricWorkWithin costed stepWork)
    (hUnit : stepWork (fun _ => 1) ≤ maxWorkPerStep) :
    WorkWithin costed maxWorkPerStep :=
  (hParam (fun _ => 1)).mono hUnit

theorem WorkWithin.exists_stepCost {iface : PolyInterface} {costed : CostedPolyAgent iface}
    {maxWorkPerStep : Nat} (hFits : WorkWithin costed maxWorkPerStep)
    (memory : costed.agent.Memory) (percept : PolyPercept iface) :
    ∃ n, (costed.stepCosted memory percept).work (fun _ => 1) n ∧ n ≤ maxWorkPerStep ∧
      ∀ m, (costed.stepCosted memory percept).work (fun _ => 1) m → m = n := by
  obtain ⟨n, hWork, hUniq⟩ := (costed.stepCosted memory percept).single (fun _ => 1)
  exact ⟨n, hWork, hFits memory percept n hWork, hUniq⟩

theorem WorkWithin.not_of_witness {iface : PolyInterface} {costed : CostedPolyAgent iface}
    {maxWorkPerStep n : Nat} (memory : costed.agent.Memory) (percept : PolyPercept iface)
    (hWork : (costed.stepCosted memory percept).work (fun _ => 1) n)
    (hLt : maxWorkPerStep < n) : ¬ WorkWithin costed maxWorkPerStep :=
  fun hWithin => not_within_of_work_lt hWork hLt (hWithin memory percept)

def CostedPolyAgent.resume {iface : PolyInterface} (costed : CostedPolyAgent iface)
    (memory : costed.agent.Memory) : CostedPolyAgent iface where
  agent := costed.agent.resume memory
  costSite := costed.costSite
  stepCosted := costed.stepCosted
  stepMatches := costed.stepMatches

theorem CostedPolyAgent.resume_workWithinAt {iface : PolyInterface}
    (costed : CostedPolyAgent iface) (memory : costed.agent.Memory)
    (κ : CostsOf costed.costSite) (maxWorkPerStep : Nat) :
    WorkWithinAt (costed.resume memory) κ maxWorkPerStep ↔
      WorkWithinAt costed κ maxWorkPerStep :=
  Iff.rfl

theorem CostedPolyAgent.resume_workWithin {iface : PolyInterface}
    (costed : CostedPolyAgent iface) (memory : costed.agent.Memory) (maxWorkPerStep : Nat) :
    WorkWithin (costed.resume memory) maxWorkPerStep ↔ WorkWithin costed maxWorkPerStep :=
  Iff.rfl

def PolyWorkAgent.resume {iface : PolyInterface} (workAgent : PolyWorkAgent iface)
    (memory : workAgent.agent.Memory) : PolyWorkAgent iface where
  toCostedPolyAgent := workAgent.toCostedPolyAgent.resume memory
  maxWorkPerStep := workAgent.maxWorkPerStep
  workWithin := workAgent.workWithin

def PolyWorkAgent.weaken {iface : PolyInterface} (workAgent : PolyWorkAgent iface)
    {bound : Nat} (hLe : workAgent.maxWorkPerStep ≤ bound) : PolyWorkAgent iface where
  toCostedPolyAgent := workAgent.toCostedPolyAgent
  maxWorkPerStep := bound
  workWithin := workAgent.workWithin.mono hLe

def CostedPolyAgent.mapSite {iface : PolyInterface} {τ : Type}
    (costed : CostedPolyAgent iface) (f : costed.costSite → τ) : CostedPolyAgent iface where
  agent := costed.agent
  costSite := τ
  stepCosted memory percept := (costed.stepCosted memory percept).mapSite f
  stepMatches memory percept :=
    (CostedWith.mapSite_val f _).trans (costed.stepMatches memory percept)

theorem CostedPolyAgent.mapSite_workWithinAt_iff {iface : PolyInterface} {τ : Type}
    (costed : CostedPolyAgent iface) (f : costed.costSite → τ)
    (κ : CostsOf τ) (maxWorkPerStep : Nat) :
    WorkWithinAt (costed.mapSite f) κ maxWorkPerStep ↔
      WorkWithinAt costed (fun s => κ (f s)) maxWorkPerStep := by
  constructor
  · intro h memory percept
    exact (CostedWith.mapSite_within_iff f _ κ maxWorkPerStep).mp (h memory percept)
  · intro h memory percept
    exact (CostedWith.mapSite_within_iff f _ κ maxWorkPerStep).mpr (h memory percept)

theorem CostedPolyAgent.mapSite_workWithin_iff {iface : PolyInterface} {τ : Type}
    (costed : CostedPolyAgent iface) (f : costed.costSite → τ) (maxWorkPerStep : Nat) :
    WorkWithin (costed.mapSite f) maxWorkPerStep ↔ WorkWithin costed maxWorkPerStep :=
  CostedPolyAgent.mapSite_workWithinAt_iff costed f (fun _ => 1) maxWorkPerStep

def CostedPolyAgent.pureOf {iface : PolyInterface} (agent : PolyAgent iface) :
    CostedPolyAgent iface where
  agent := agent
  costSite := Unit
  stepCosted memory percept := CostedWith.pure (agent.act memory percept)
  stepMatches _ _ := CostedWith.pure_val _

theorem CostedPolyAgent.pureOf_workWithin_zero {iface : PolyInterface} (agent : PolyAgent iface) :
    WorkWithin (CostedPolyAgent.pureOf agent) 0 :=
  fun memory percept => CostedWith.pure_within (agent.act memory percept) (fun _ => 1)

def CostedPolyAgent.toKernel {fixed : Features.Interface}
    (costed : CostedPolyAgent (PolyInterface.ofFixed fixed)) : CostedKernelAgent fixed where
  agent := costed.agent.toKernel
  costSite := costed.costSite
  stepCosted memory percept := costed.stepCosted memory (PolyPercept.ofFixed percept)
  stepMatches memory percept := costed.stepMatches memory (PolyPercept.ofFixed percept)

theorem CostedPolyAgent.toKernel_workWithinAt {fixed : Features.Interface}
    {costed : CostedPolyAgent (PolyInterface.ofFixed fixed)}
    {κ : CostsOf costed.costSite} {maxWorkPerStep : Nat}
    (hFits : WorkWithinAt costed κ maxWorkPerStep) :
    KernelWorkWithinAt costed.toKernel κ maxWorkPerStep :=
  fun memory percept => hFits memory (PolyPercept.ofFixed percept)

theorem CostedPolyAgent.toKernel_workWithin {fixed : Features.Interface}
    {costed : CostedPolyAgent (PolyInterface.ofFixed fixed)} {maxWorkPerStep : Nat}
    (hFits : WorkWithin costed maxWorkPerStep) :
    KernelWorkWithin costed.toKernel maxWorkPerStep :=
  CostedPolyAgent.toKernel_workWithinAt hFits

def PolyWorkAgent.toKernel {fixed : Features.Interface}
    (workAgent : PolyWorkAgent (PolyInterface.ofFixed fixed)) : KernelWorkAgent fixed where
  toCostedKernelAgent := workAgent.toCostedPolyAgent.toKernel
  maxWorkPerStep := workAgent.maxWorkPerStep
  workWithin := CostedPolyAgent.toKernel_workWithin workAgent.workWithin

def CostedKernelAgent.ofKernelWith {fixed : Features.Interface}
    (costed : CostedKernelAgent fixed)
    (retract : PolyPercept (PolyInterface.ofFixed fixed) → Features.Percept fixed) :
    CostedPolyAgent (PolyInterface.ofFixed fixed) where
  agent := PolyAgent.ofKernelWith costed.agent retract
  costSite := costed.costSite
  stepCosted memory percept :=
    costed.stepCosted memory (retract percept) >>= fun res =>
      CostedWith.pure
        (if percept.available.allowed[res.1] = true then res.1
          else percept.available.firstLegal, res.2)
  stepMatches memory percept := by
    have hStep := costed.stepMatches memory (retract percept)
    simp only [CostedWith.bind_val, CostedWith.pure_val, hStep]
    rfl

theorem CostedKernelAgent.ofKernelWith_workWithinAt {fixed : Features.Interface}
    {costed : CostedKernelAgent fixed}
    (retract : PolyPercept (PolyInterface.ofFixed fixed) → Features.Percept fixed)
    {κ : CostsOf costed.costSite} {maxWorkPerStep : Nat}
    (hFits : KernelWorkWithinAt costed κ maxWorkPerStep) :
    WorkWithinAt (costed.ofKernelWith retract) κ maxWorkPerStep := by
  intro memory percept
  refine (CostedWith.bind_within (hFits memory (retract percept)) ?_).mono
    (Nat.le_of_eq (Nat.add_zero maxWorkPerStep))
  exact CostedWith.pure_within _ κ

theorem CostedKernelAgent.ofKernelWith_workWithin {fixed : Features.Interface}
    {costed : CostedKernelAgent fixed}
    (retract : PolyPercept (PolyInterface.ofFixed fixed) → Features.Percept fixed)
    {maxWorkPerStep : Nat} (hFits : KernelWorkWithin costed maxWorkPerStep) :
    WorkWithin (costed.ofKernelWith retract) maxWorkPerStep :=
  CostedKernelAgent.ofKernelWith_workWithinAt retract hFits

theorem CostedKernelAgent.ofKernelWith_work_iff {fixed : Features.Interface}
    (costed : CostedKernelAgent fixed)
    (retract : PolyPercept (PolyInterface.ofFixed fixed) → Features.Percept fixed)
    (memory : costed.agent.Memory) (percept : PolyPercept (PolyInterface.ofFixed fixed))
    (κ : CostsOf costed.costSite) (n : Nat) :
    ((costed.ofKernelWith retract).stepCosted memory percept).work κ n ↔
      (costed.stepCosted memory (retract percept)).work κ n := by
  refine (CostedWith.bind_work _ _ κ n).trans ?_
  constructor
  · rintro ⟨here, later, hHere, hLater, hEq⟩
    have hZero : later = 0 := (CostedWith.pure_work _ κ later).mp hLater
    rw [hEq, hZero, Nat.add_zero]
    exact hHere
  · intro hHere
    exact ⟨n, 0, hHere, (CostedWith.pure_work _ κ 0).mpr rfl, (Nat.add_zero n).symm⟩

theorem CostedKernelAgent.ofKernelWith_workWithin_iff {fixed : Features.Interface}
    (costed : CostedKernelAgent fixed)
    (retract : PolyPercept (PolyInterface.ofFixed fixed) → Features.Percept fixed)
    (hSection : ∀ p : Features.Percept fixed, retract (PolyPercept.ofFixed p) = p)
    (maxWorkPerStep : Nat) :
    WorkWithin (costed.ofKernelWith retract) maxWorkPerStep ↔
      KernelWorkWithin costed maxWorkPerStep := by
  constructor
  · intro hPoly memory percept n hWork
    have hLifted : ((costed.ofKernelWith retract).stepCosted memory
        (PolyPercept.ofFixed percept)).work (fun _ => 1) n := by
      refine (CostedKernelAgent.ofKernelWith_work_iff costed retract memory
        (PolyPercept.ofFixed percept) (fun _ => 1) n).mpr ?_
      rw [hSection percept]
      exact hWork
    exact hPoly memory (PolyPercept.ofFixed percept) n hLifted
  · exact CostedKernelAgent.ofKernelWith_workWithin retract

def KernelWorkAgent.ofKernelWith {fixed : Features.Interface}
    (workAgent : KernelWorkAgent fixed)
    (retract : PolyPercept (PolyInterface.ofFixed fixed) → Features.Percept fixed) :
    PolyWorkAgent (PolyInterface.ofFixed fixed) where
  toCostedPolyAgent := workAgent.toCostedKernelAgent.ofKernelWith retract
  maxWorkPerStep := workAgent.maxWorkPerStep
  workWithin := CostedKernelAgent.ofKernelWith_workWithin retract workAgent.workWithin

theorem CostedKernelAgent.ofKernelWith_loop_eq {fixed : Features.Interface}
    (world : Kernel.World fixed) (costed : CostedKernelAgent fixed)
    (retract : PolyPercept (PolyInterface.ofFixed fixed) → Features.Percept fixed)
    (exact : ∀ state, retract (PolyPercept.ofFixed (world.percept state)) = world.percept state)
    (start : world.State) (time : ℕ) :
    PolyKernel.loop (PolyWorld.ofKernel world) (costed.ofKernelWith retract).agent start time =
      Kernel.loop world costed.agent start time :=
  loop_ofKernel_ofKernelWith world costed.agent retract exact start time

def CostedKernelAgent.ofKernelWithCosted {fixed : Features.Interface}
    (costed : CostedKernelAgent fixed)
    (retract : PolyPercept (PolyInterface.ofFixed fixed) → Features.Percept fixed)
    (retractCosted : PolyPercept (PolyInterface.ofFixed fixed) →
      CostedWith costed.costSite (Features.Percept fixed))
    (retractMatches : ∀ percept, (retractCosted percept).val = retract percept)
    (guardCosted : PolyPercept (PolyInterface.ofFixed fixed) →
      Kernel.Act fixed × costed.agent.Memory →
      CostedWith costed.costSite (PolyAction (PolyInterface.ofFixed fixed) × costed.agent.Memory))
    (guardMatches : ∀ percept res, (guardCosted percept res).val =
      (if percept.available.allowed[res.1] = true then res.1
        else percept.available.firstLegal, res.2)) :
    CostedPolyAgent (PolyInterface.ofFixed fixed) where
  agent := PolyAgent.ofKernelWith costed.agent retract
  costSite := costed.costSite
  stepCosted memory percept :=
    retractCosted percept >>= fun fixedPercept =>
      costed.stepCosted memory fixedPercept >>= fun res =>
        guardCosted percept res
  stepMatches (memory : costed.agent.Memory) percept :=
    (CostedWith.bind_val _ _).trans <|
      (congrArg (fun fp => (costed.stepCosted memory fp >>= guardCosted percept).val)
        (retractMatches percept)).trans <|
        (CostedWith.bind_val _ _).trans <|
          (guardMatches percept _).trans <| by
            have hStep := costed.stepMatches memory (retract percept)
            simp only [hStep]
            rfl

theorem CostedKernelAgent.ofKernelWithCosted_workWithinAt {fixed : Features.Interface}
    {costed : CostedKernelAgent fixed}
    {retract : PolyPercept (PolyInterface.ofFixed fixed) → Features.Percept fixed}
    {retractCosted : PolyPercept (PolyInterface.ofFixed fixed) →
      CostedWith costed.costSite (Features.Percept fixed)}
    {retractMatches : ∀ percept, (retractCosted percept).val = retract percept}
    {guardCosted : PolyPercept (PolyInterface.ofFixed fixed) →
      Kernel.Act fixed × costed.agent.Memory →
      CostedWith costed.costSite (PolyAction (PolyInterface.ofFixed fixed) × costed.agent.Memory)}
    {guardMatches : ∀ percept res, (guardCosted percept res).val =
      (if percept.available.allowed[res.1] = true then res.1
        else percept.available.firstLegal, res.2)}
    {κ : CostsOf costed.costSite} {retractBound stepBound guardBound : Nat}
    (hRetract : ∀ percept, (retractCosted percept).Within κ retractBound)
    (hStep : KernelWorkWithinAt costed κ stepBound)
    (hGuard : ∀ percept res, (guardCosted percept res).Within κ guardBound) :
    WorkWithinAt
      (costed.ofKernelWithCosted retract retractCosted retractMatches guardCosted guardMatches)
      κ (retractBound + (stepBound + guardBound)) := by
  intro memory percept
  exact CostedWith.bind_within (hRetract percept)
    (CostedWith.bind_within (hStep memory _) (hGuard percept _))

theorem CostedKernelAgent.ofKernelWithCosted_workWithin {fixed : Features.Interface}
    {costed : CostedKernelAgent fixed}
    {retract : PolyPercept (PolyInterface.ofFixed fixed) → Features.Percept fixed}
    {retractCosted : PolyPercept (PolyInterface.ofFixed fixed) →
      CostedWith costed.costSite (Features.Percept fixed)}
    {retractMatches : ∀ percept, (retractCosted percept).val = retract percept}
    {guardCosted : PolyPercept (PolyInterface.ofFixed fixed) →
      Kernel.Act fixed × costed.agent.Memory →
      CostedWith costed.costSite (PolyAction (PolyInterface.ofFixed fixed) × costed.agent.Memory)}
    {guardMatches : ∀ percept res, (guardCosted percept res).val =
      (if percept.available.allowed[res.1] = true then res.1
        else percept.available.firstLegal, res.2)}
    {retractBound stepBound guardBound : Nat}
    (hRetract : ∀ percept, (retractCosted percept).Within (fun _ => 1) retractBound)
    (hStep : KernelWorkWithin costed stepBound)
    (hGuard : ∀ percept res, (guardCosted percept res).Within (fun _ => 1) guardBound) :
    WorkWithin
      (costed.ofKernelWithCosted retract retractCosted retractMatches guardCosted guardMatches)
      (retractBound + (stepBound + guardBound)) :=
  CostedKernelAgent.ofKernelWithCosted_workWithinAt hRetract hStep hGuard

def encodeBytesTag : List UInt8 → Nat
  | [] => 1
  | b :: rest => b.toNat + 256 * encodeBytesTag rest

theorem encodeBytesTag_pos : ∀ xs : List UInt8, 1 ≤ encodeBytesTag xs
  | [] => le_rfl
  | _ :: rest => by
    have hRest := encodeBytesTag_pos rest
    unfold encodeBytesTag
    omega

theorem encodeBytesTag_injective : Function.Injective encodeBytesTag := by
  intro xs
  induction xs with
  | nil =>
    intro ys hEq
    cases ys with
    | nil => rfl
    | cons b rest =>
      have hPos := encodeBytesTag_pos rest
      unfold encodeBytesTag at hEq
      omega
  | cons a xs ih =>
    intro ys hEq
    cases ys with
    | nil =>
      have hPos := encodeBytesTag_pos xs
      unfold encodeBytesTag at hEq
      omega
    | cons b rest =>
      have ha : a.toNat < 256 := a.toBitVec.isLt
      have hb : b.toNat < 256 := b.toBitVec.isLt
      unfold encodeBytesTag at hEq
      have hHeadNat : a.toNat = b.toNat := by omega
      have hTailEq : encodeBytesTag xs = encodeBytesTag rest := by omega
      have hHead : a = b := by
        rw [← UInt8.ofBitVec_toBitVec a, ← UInt8.ofBitVec_toBitVec b,
          BitVec.eq_of_toNat_eq hHeadNat]
      rw [hHead, ih hTailEq]

theorem encodeBytesTag_lt : ∀ xs : List UInt8, encodeBytesTag xs < 2 ^ (8 * (xs.length + 1))
  | [] => by decide
  | b :: rest => by
    have hb : b.toNat < 256 := b.toBitVec.isLt
    have ih := encodeBytesTag_lt rest
    have hPow : 2 ^ (8 * (rest.length + 1 + 1)) = 256 * 2 ^ (8 * (rest.length + 1)) := by
      have hExp : 8 * (rest.length + 1 + 1) = 8 + 8 * (rest.length + 1) := by omega
      rw [hExp, Nat.pow_add]
    unfold encodeBytesTag
    simp only [List.length_cons]
    rw [hPow]
    omega

def MemoryBitsWithin {iface : PolyInterface} (agent : PolyAgent iface) (bits : ℕ) : Prop :=
  Nonempty (agent.Memory ↪ Fin (2 ^ bits))

theorem polyCodecWithin_mono {iface : PolyInterface} {agent : PolyAgent iface}
    {b₁ e₁ d₁ m₁ b₂ e₂ d₂ m₂ : Nat}
    (hb : b₁ ≤ b₂) (he : e₁ ≤ e₂) (hd : d₁ ≤ d₂) (hm : m₁ ≤ m₂)
    (hCodec : PolyCodecWithin agent b₁ e₁ d₁ m₁) :
    PolyCodecWithin agent b₂ e₂ d₂ m₂ := by
  rcases hCodec with ⟨σ, codec, hB, hE, hD, hM, hBM⟩
  exact ⟨σ, codec, hB.trans hb, hE.trans he, hD.trans hd, hM.trans hm, hBM⟩

theorem polyCodecWithin_resume {iface : PolyInterface} (agent : PolyAgent iface)
    (memory : agent.Memory) (maxBytes maxEncodeWork maxDecodeWork maxMemoryBytes : Nat) :
    PolyCodecWithin (agent.resume memory) maxBytes maxEncodeWork maxDecodeWork maxMemoryBytes ↔
      PolyCodecWithin agent maxBytes maxEncodeWork maxDecodeWork maxMemoryBytes :=
  Iff.rfl

theorem polyCodecWithin_memoryBitsWithin {iface : PolyInterface} {agent : PolyAgent iface}
    {maxBytes maxEncodeWork maxDecodeWork maxMemoryBytes : Nat}
    (hCodec : PolyCodecWithin agent maxBytes maxEncodeWork maxDecodeWork maxMemoryBytes) :
    MemoryBitsWithin agent (8 * (maxBytes + 1)) := by
  rcases hCodec with ⟨_, codec, hBytes, _, _, _, _⟩
  refine ⟨⟨fun mem => ⟨encodeBytesTag (codec.format.encode mem), ?_⟩, ?_⟩⟩
  · have hLen : (codec.format.encode mem).length ≤ maxBytes :=
      Nat.le_trans (codec.encodedBounded mem) hBytes
    have hLt := encodeBytesTag_lt (codec.format.encode mem)
    have hMono : 2 ^ (8 * ((codec.format.encode mem).length + 1)) ≤ 2 ^ (8 * (maxBytes + 1)) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    exact Nat.lt_of_lt_of_le hLt hMono
  · intro x y hEq
    have hTag : encodeBytesTag (codec.format.encode x) =
        encodeBytesTag (codec.format.encode y) := congrArg Fin.val hEq
    have hEnc : codec.format.encode x = codec.format.encode y := encodeBytesTag_injective hTag
    have hRx := codec.exact.lawful x []
    have hRy := codec.exact.lawful y []
    rw [hEnc] at hRx
    exact congrArg Prod.fst (Option.some.inj (hRx.symm.trans hRy))

theorem polyCodecWithin_toKernel_memoryWithin {fixed : Features.Interface}
    {agent : PolyAgent (PolyInterface.ofFixed fixed)}
    {maxBytes maxEncodeWork maxDecodeWork maxMemoryBytes : Nat}
    (hCodec : PolyCodecWithin agent maxBytes maxEncodeWork maxDecodeWork maxMemoryBytes) :
    Kernel.MemoryWithin agent.toKernel (8 * (maxBytes + 1)) :=
  polyCodecWithin_memoryBitsWithin hCodec

structure PolyResourceBudget where
  maxBytes : Nat
  maxEncodeWork : Nat
  maxDecodeWork : Nat
  maxMemoryBytes : Nat
  maxWorkPerStep : Nat
  deriving DecidableEq

def PolyResourceBudget.le (tight loose : PolyResourceBudget) : Prop :=
  tight.maxBytes ≤ loose.maxBytes ∧
  tight.maxEncodeWork ≤ loose.maxEncodeWork ∧
  tight.maxDecodeWork ≤ loose.maxDecodeWork ∧
  tight.maxMemoryBytes ≤ loose.maxMemoryBytes ∧
  tight.maxWorkPerStep ≤ loose.maxWorkPerStep

theorem PolyResourceBudget.le_refl (budget : PolyResourceBudget) : budget.le budget :=
  ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩

theorem PolyResourceBudget.le_trans {a b c : PolyResourceBudget}
    (h₁ : a.le b) (h₂ : b.le c) : a.le c :=
  ⟨h₁.1.trans h₂.1, h₁.2.1.trans h₂.2.1, h₁.2.2.1.trans h₂.2.2.1,
    h₁.2.2.2.1.trans h₂.2.2.2.1, h₁.2.2.2.2.trans h₂.2.2.2.2⟩

theorem PolyResourceBudget.le_antisymm {a b : PolyResourceBudget}
    (h₁ : a.le b) (h₂ : b.le a) : a = b := by
  cases a
  cases b
  simp only [PolyResourceBudget.le] at h₁ h₂
  have hb : _ = _ := Nat.le_antisymm h₁.1 h₂.1
  have he : _ = _ := Nat.le_antisymm h₁.2.1 h₂.2.1
  have hd : _ = _ := Nat.le_antisymm h₁.2.2.1 h₂.2.2.1
  have hm : _ = _ := Nat.le_antisymm h₁.2.2.2.1 h₂.2.2.2.1
  have hw : _ = _ := Nat.le_antisymm h₁.2.2.2.2 h₂.2.2.2.2
  subst hb; subst he; subst hd; subst hm; subst hw
  rfl

def ResourceBoundedPolyAgent {iface : PolyInterface} (costed : CostedPolyAgent iface)
    (budget : PolyResourceBudget) : Prop :=
  PolyCodecWithin costed.agent budget.maxBytes budget.maxEncodeWork
    budget.maxDecodeWork budget.maxMemoryBytes ∧
  WorkWithin costed budget.maxWorkPerStep

theorem ResourceBoundedPolyAgent.polyCodecWithin {iface : PolyInterface}
    {costed : CostedPolyAgent iface} {budget : PolyResourceBudget}
    (hBound : ResourceBoundedPolyAgent costed budget) :
    PolyCodecWithin costed.agent budget.maxBytes budget.maxEncodeWork
      budget.maxDecodeWork budget.maxMemoryBytes :=
  hBound.1

theorem ResourceBoundedPolyAgent.workWithin {iface : PolyInterface}
    {costed : CostedPolyAgent iface} {budget : PolyResourceBudget}
    (hBound : ResourceBoundedPolyAgent costed budget) :
    WorkWithin costed budget.maxWorkPerStep :=
  hBound.2

theorem ResourceBoundedPolyAgent.memoryBitsWithin {iface : PolyInterface}
    {costed : CostedPolyAgent iface} {budget : PolyResourceBudget}
    (hBound : ResourceBoundedPolyAgent costed budget) :
    MemoryBitsWithin costed.agent (8 * (budget.maxBytes + 1)) :=
  polyCodecWithin_memoryBitsWithin hBound.1

def ResourceBoundedPolyAgent.toPolyWorkAgent {iface : PolyInterface}
    {costed : CostedPolyAgent iface} {budget : PolyResourceBudget}
    (hBound : ResourceBoundedPolyAgent costed budget) : PolyWorkAgent iface where
  toCostedPolyAgent := costed
  maxWorkPerStep := budget.maxWorkPerStep
  workWithin := hBound.2

theorem ResourceBoundedPolyAgent.mono {iface : PolyInterface} {costed : CostedPolyAgent iface}
    {tight loose : PolyResourceBudget} (hLe : tight.le loose)
    (hBound : ResourceBoundedPolyAgent costed tight) :
    ResourceBoundedPolyAgent costed loose :=
  ⟨polyCodecWithin_mono hLe.1 hLe.2.1 hLe.2.2.1 hLe.2.2.2.1 hBound.1,
    hBound.2.mono hLe.2.2.2.2⟩

theorem ResourceBoundedPolyAgent.relax_bytes_work {iface : PolyInterface}
    {costed : CostedPolyAgent iface} {budget : PolyResourceBudget}
    {maxBytes' maxWorkPerStep' : Nat}
    (hBytes : budget.maxBytes ≤ maxBytes') (hWork : budget.maxWorkPerStep ≤ maxWorkPerStep')
    (hBound : ResourceBoundedPolyAgent costed budget) :
    ResourceBoundedPolyAgent costed
      { budget with maxBytes := maxBytes', maxWorkPerStep := maxWorkPerStep' } :=
  hBound.mono ⟨hBytes, le_rfl, le_rfl, le_rfl, hWork⟩

theorem ResourceBoundedPolyAgent.resume {iface : PolyInterface}
    {costed : CostedPolyAgent iface} {budget : PolyResourceBudget}
    (memory : costed.agent.Memory) (hBound : ResourceBoundedPolyAgent costed budget) :
    ResourceBoundedPolyAgent (costed.resume memory) budget :=
  hBound

theorem ResourceBoundedPolyAgent.mapSite_iff {iface : PolyInterface} {τ : Type}
    (costed : CostedPolyAgent iface) (f : costed.costSite → τ) (budget : PolyResourceBudget) :
    ResourceBoundedPolyAgent (costed.mapSite f) budget ↔
      ResourceBoundedPolyAgent costed budget :=
  and_congr Iff.rfl (CostedPolyAgent.mapSite_workWithin_iff costed f budget.maxWorkPerStep)

theorem ResourceBoundedPolyAgent.ofKernelWith {fixed : Features.Interface}
    {costed : CostedKernelAgent fixed}
    (retract : PolyPercept (PolyInterface.ofFixed fixed) → Features.Percept fixed)
    {budget : PolyResourceBudget} {σ : Type} (codec : ExactCodec costed.agent.Memory σ)
    (hBytes : codec.budget.maxBytes ≤ budget.maxBytes)
    (hEnc : codec.budget.encodeWorkBound ≤ budget.maxEncodeWork)
    (hDec : codec.budget.decodeWorkBound ≤ budget.maxDecodeWork)
    (hMem : codec.budget.memoryBoundBytes ≤ budget.maxMemoryBytes)
    (hFit : codec.budget.maxBytes ≤ codec.budget.memoryBoundBytes)
    (hWork : KernelWorkWithin costed budget.maxWorkPerStep) :
    ResourceBoundedPolyAgent (costed.ofKernelWith retract) budget :=
  ⟨⟨σ, codec, hBytes, hEnc, hDec, hMem, hFit⟩,
    CostedKernelAgent.ofKernelWith_workWithin retract hWork⟩

def trackBCandidateCosted {Seed : Type} {iface : PolyInterface}
    (candidate : TrackBCandidate Seed iface) (seed : Seed) : CostedPolyAgent iface where
  agent := candidate.seeded.agent seed
  costSite := candidate.costSite
  stepCosted := candidate.actCosted seed
  stepMatches := candidate.actMatches seed

theorem trackBCandidate_parametricWorkWithin {Seed : Type} {iface : PolyInterface}
    (candidate : TrackBCandidate Seed iface) (seed : Seed) :
    ParametricWorkWithin (trackBCandidateCosted candidate seed) (candidate.stepWork seed) :=
  fun κ memory percept => candidate.stepWithin seed κ memory percept

def trackBRungBudget {Seed : Type} [Nonempty Seed] {iface : PolyInterface}
    (spec : TrackBRungSpec Seed iface) : PolyResourceBudget where
  maxBytes := spec.maxBytes
  maxEncodeWork := spec.maxEncodeWork
  maxDecodeWork := spec.maxDecodeWork
  maxMemoryBytes := spec.maxMemoryBytes
  maxWorkPerStep := spec.maxWorkPerStep

theorem trackBRungStatement_resourceBounded {Seed : Type} [Nonempty Seed] {iface : PolyInterface}
    {spec : TrackBRungSpec Seed iface} {candidate : TrackBCandidate Seed iface}
    (holds : TrackBRungStatement spec candidate) (seed : Seed) :
    ResourceBoundedPolyAgent (trackBCandidateCosted candidate seed) (trackBRungBudget spec) :=
  ⟨holds.candidate_polyCodecWithin seed, holds.step_unit_within seed⟩

def trackBRungStatement_polyWorkAgent {Seed : Type} [Nonempty Seed] {iface : PolyInterface}
    {spec : TrackBRungSpec Seed iface} {candidate : TrackBCandidate Seed iface}
    (holds : TrackBRungStatement spec candidate) (seed : Seed) : PolyWorkAgent iface :=
  (trackBRungStatement_resourceBounded holds seed).toPolyWorkAgent

def trackBExpectedRegretBudget {Seed : Type} {iface : PolyInterface}
    (rspec : TrackBExpectedRegretSpec Seed iface) : PolyResourceBudget where
  maxBytes := rspec.maxBytes
  maxEncodeWork := rspec.maxEncodeWork
  maxDecodeWork := rspec.maxDecodeWork
  maxMemoryBytes := rspec.maxMemoryBytes
  maxWorkPerStep := rspec.maxWorkPerStep

theorem trackBExpectedRegretStatement_resourceBounded {Seed : Type} {iface : PolyInterface}
    {rspec : TrackBExpectedRegretSpec Seed iface} {candidate : TrackBCandidate Seed iface}
    (holds : TrackBExpectedRegretStatement rspec candidate) (seed : Seed) :
    ResourceBoundedPolyAgent (trackBCandidateCosted candidate seed)
      (trackBExpectedRegretBudget rspec) :=
  ⟨⟨candidate.costSite, candidate.codec seed, holds.codecWithin seed⟩,
    fun memory percept =>
      (candidate.stepWithin seed (fun _ => 1) memory percept).mono (holds.stepWorkWithin seed)⟩

def trackBHighProbBudget {Seed : Type} {iface : PolyInterface}
    (hspec : TrackBHighProbSpec Seed iface) : PolyResourceBudget where
  maxBytes := hspec.maxBytes
  maxEncodeWork := hspec.maxEncodeWork
  maxDecodeWork := hspec.maxDecodeWork
  maxMemoryBytes := hspec.maxMemoryBytes
  maxWorkPerStep := hspec.maxWorkPerStep

theorem trackBHighProbStatement_resourceBounded {Seed : Type} {iface : PolyInterface}
    {hspec : TrackBHighProbSpec Seed iface} {candidate : TrackBCandidate Seed iface}
    (holds : TrackBHighProbStatement hspec candidate) (seed : Seed) :
    ResourceBoundedPolyAgent (trackBCandidateCosted candidate seed) (trackBHighProbBudget hspec) :=
  ⟨⟨candidate.costSite, candidate.codec seed, holds.codecWithin seed⟩,
    fun memory percept =>
      (candidate.stepWithin seed (fun _ => 1) memory percept).mono (holds.stepWorkWithin seed)⟩

def trackBPacHighProbBudget {iface : PolyInterface} (pspec : TrackBPacHighProbSpec iface)
    (δ : ℚ) : PolyResourceBudget where
  maxBytes := pspec.maxBytes δ
  maxEncodeWork := pspec.maxEncodeWork δ
  maxDecodeWork := pspec.maxDecodeWork δ
  maxMemoryBytes := pspec.maxMemoryBytes δ
  maxWorkPerStep := pspec.maxWorkPerStep δ

theorem trackBPacHighProbStatement_resourceBounded {iface : PolyInterface}
    {pspec : TrackBPacHighProbSpec iface}
    {candidate : ∀ δ, TrackBCandidate (pspec.Seed δ) iface}
    (holds : TrackBPacHighProbStatement pspec candidate)
    (δ : ℚ) (hPos : 0 < δ) (hLe : δ ≤ pspec.maxFailBound) (seed : pspec.Seed δ) :
    ResourceBoundedPolyAgent (trackBCandidateCosted (candidate δ) seed)
      (trackBPacHighProbBudget pspec δ) :=
  trackBHighProbStatement_resourceBounded (holds.atDelta δ hPos hLe) seed

structure KernelResourceBudget where
  memoryBits : ℕ
  maxWorkPerStep : ℕ
  deriving DecidableEq

def KernelResourceBudget.le (tight loose : KernelResourceBudget) : Prop :=
  tight.memoryBits ≤ loose.memoryBits ∧ tight.maxWorkPerStep ≤ loose.maxWorkPerStep

theorem KernelResourceBudget.le_refl (budget : KernelResourceBudget) : budget.le budget :=
  ⟨le_rfl, le_rfl⟩

theorem KernelResourceBudget.le_trans {a b c : KernelResourceBudget}
    (h₁ : a.le b) (h₂ : b.le c) : a.le c :=
  ⟨h₁.1.trans h₂.1, h₁.2.trans h₂.2⟩

theorem KernelResourceBudget.le_antisymm {a b : KernelResourceBudget}
    (h₁ : a.le b) (h₂ : b.le a) : a = b := by
  cases a
  cases b
  simp only [KernelResourceBudget.le] at h₁ h₂
  have hm : _ = _ := Nat.le_antisymm h₁.1 h₂.1
  have hw : _ = _ := Nat.le_antisymm h₁.2 h₂.2
  subst hm; subst hw
  rfl

def ResourceBoundedKernelAgent {interface : Features.Interface}
    (costed : CostedKernelAgent interface) (budget : KernelResourceBudget) : Prop :=
  Kernel.MemoryWithin costed.agent budget.memoryBits ∧
  KernelWorkWithin costed budget.maxWorkPerStep

theorem ResourceBoundedKernelAgent.mono {interface : Features.Interface}
    {costed : CostedKernelAgent interface} {tight loose : KernelResourceBudget}
    (hLe : tight.le loose) (hBound : ResourceBoundedKernelAgent costed tight) :
    ResourceBoundedKernelAgent costed loose := by
  obtain ⟨⟨embed⟩, hWork⟩ := hBound
  refine ⟨⟨embed.trans
      ⟨Fin.castLE (Nat.pow_le_pow_right (by decide) hLe.1), Fin.castLE_injective _⟩⟩,
    hWork.mono hLe.2⟩

theorem ResourceBoundedKernelAgent.resume {interface : Features.Interface}
    {costed : CostedKernelAgent interface} {budget : KernelResourceBudget}
    (memory : costed.agent.Memory) (hBound : ResourceBoundedKernelAgent costed budget) :
    ResourceBoundedKernelAgent (costed.resume memory) budget :=
  hBound

theorem ResourceBoundedPolyAgent.toKernel {fixed : Features.Interface}
    {costed : CostedPolyAgent (PolyInterface.ofFixed fixed)} {budget : PolyResourceBudget}
    (hBound : ResourceBoundedPolyAgent costed budget) :
    ResourceBoundedKernelAgent costed.toKernel ⟨8 * (budget.maxBytes + 1), budget.maxWorkPerStep⟩ :=
  ⟨polyCodecWithin_toKernel_memoryWithin hBound.1, CostedPolyAgent.toKernel_workWithin hBound.2⟩

theorem beyondCapacity_unsolved_resourceBounded {interface : Features.Interface}
    {family : Kernel.WorldClass interface} {goals : family.Goals}
    {length slots bits margin : ℕ}
    (beyond : BeyondCapacity family goals length slots bits margin)
    (costed : CostedKernelAgent interface) {budget : KernelResourceBudget}
    (hBits : budget.memoryBits ≤ bits)
    (hBound : ResourceBoundedKernelAgent costed budget) (cycle : ℕ) :
    ∃ assignment : Fin (slots + 1) → family.Index,
      (∀ slot, assignment slot ∈ beyond.members) ∧
        ¬ ∀ slot, SolvesSlot family goals length slots assignment costed.agent cycle slot := by
  have hFits : ResourceBoundedKernelAgent costed ⟨bits, budget.maxWorkPerStep⟩ :=
    hBound.mono ⟨hBits, le_rfl⟩
  exact beyond.unsolved costed.agent hFits.1 cycle

theorem beyondCapacity_solved_bound_resourceBounded {interface : Features.Interface}
    {family : Kernel.WorldClass interface} {goals : family.Goals}
    {length slots bits margin : ℕ}
    (beyond : BeyondCapacity family goals length slots bits margin)
    (costed : CostedKernelAgent interface) {budget : KernelResourceBudget}
    (hBits : budget.memoryBits ≤ bits)
    (hBound : ResourceBoundedKernelAgent costed budget) (cycle : ℕ)
    (solved : Finset (Fin (slots + 1) → family.Index))
    (each : ∀ assignment ∈ solved,
      ∀ slot, SolvesSlot family goals length slots assignment costed.agent cycle slot) :
    solved.card ≤ 2 ^ bits * beyond.cover ^ (slots + 1) ∧
      2 ^ margin * solved.card < beyond.members.card ^ (slots + 1) := by
  have hFits : ResourceBoundedKernelAgent costed ⟨bits, budget.maxWorkPerStep⟩ :=
    hBound.mono ⟨hBits, le_rfl⟩
  exact beyond.solved_bound costed.agent hFits.1 cycle solved each

theorem beyondCapacity_unsolved_polyResourceBounded {fixed : Features.Interface}
    {family : Kernel.WorldClass fixed} {goals : family.Goals}
    {length slots bits margin : ℕ}
    (beyond : BeyondCapacity family goals length slots bits margin)
    (costed : CostedPolyAgent (PolyInterface.ofFixed fixed)) {budget : PolyResourceBudget}
    (hBits : 8 * (budget.maxBytes + 1) ≤ bits)
    (hBound : ResourceBoundedPolyAgent costed budget) (cycle : ℕ) :
    ∃ assignment : Fin (slots + 1) → family.Index,
      (∀ slot, assignment slot ∈ beyond.members) ∧
        ¬ ∀ slot,
          SolvesSlot family goals length slots assignment costed.agent.toKernel cycle slot :=
  beyondCapacity_unsolved_resourceBounded beyond costed.toKernel hBits hBound.toKernel cycle

structure CostedPolyClass (iface : PolyInterface) where
  Code : Type
  decode : Code → CostedPolyAgent iface

def WithinCostedPolyClass {iface : PolyInterface} (arch : CostedPolyClass iface)
    (budget : PolyResourceBudget) (costed : CostedPolyAgent iface) : Prop :=
  ResourceBoundedPolyAgent costed budget ∧ ∃ code : arch.Code, arch.decode code = costed

theorem WithinCostedPolyClass.mono {iface : PolyInterface} {arch : CostedPolyClass iface}
    {tight loose : PolyResourceBudget} {costed : CostedPolyAgent iface}
    (hLe : tight.le loose) (hFits : WithinCostedPolyClass arch tight costed) :
    WithinCostedPolyClass arch loose costed :=
  ⟨hFits.1.mono hLe, hFits.2⟩

structure ClassResourceGap {iface : PolyInterface} {Score : Type} [LT Score]
    (arch : CostedPolyClass iface) (score : PolyAgent iface → Score)
    (tight loose : PolyResourceBudget) : Prop where
  looser : tight.le loose
  strictlyBetter : ∃ costed : CostedPolyAgent iface,
    WithinCostedPolyClass arch loose costed ∧
    ∀ bounded : CostedPolyAgent iface,
      WithinCostedPolyClass arch tight bounded →
      score bounded.agent < score costed.agent

def WorkDependent (decision : ℕ → Prop) (tight loose : ℕ) : Prop :=
  tight ≤ loose ∧ decision tight ∧ ¬ decision loose

theorem ClassResourceGap.workDependent {iface : PolyInterface} {Score : Type} [LT Score]
    (irrefl : ∀ x : Score, ¬ x < x) {arch : CostedPolyClass iface}
    {score : PolyAgent iface → Score} {maxBytes maxEnc maxDec maxMem tightWork looseWork : Nat}
    (gap : ClassResourceGap arch score
      ⟨maxBytes, maxEnc, maxDec, maxMem, tightWork⟩
      ⟨maxBytes, maxEnc, maxDec, maxMem, looseWork⟩) :
    ∃ target : Score, WorkDependent
      (fun work => ∀ costed : CostedPolyAgent iface,
        WithinCostedPolyClass arch ⟨maxBytes, maxEnc, maxDec, maxMem, work⟩ costed →
        score costed.agent < target)
      tightWork looseWork := by
  obtain ⟨costed, hFits, hBetter⟩ := gap.strictlyBetter
  exact ⟨score costed.agent, gap.looser.2.2.2.2, hBetter,
    fun hAll => irrefl (score costed.agent) (hAll costed hFits)⟩

theorem not_classResourceGap_self {iface : PolyInterface} {Score : Type} [LT Score]
    (irrefl : ∀ x : Score, ¬ x < x) (arch : CostedPolyClass iface)
    (score : PolyAgent iface → Score) (budget : PolyResourceBudget) :
    ¬ ClassResourceGap arch score budget budget := by
  intro gap
  obtain ⟨costed, hFits, hBetter⟩ := gap.strictlyBetter
  exact irrefl (score costed.agent) (hBetter costed hFits)

structure CostedKernelClass (interface : Features.Interface) where
  Code : Type
  decode : Code → CostedKernelAgent interface
  codeBits : Code → ℕ
  workBound : Code → ℕ
  workValid : ∀ code, KernelWorkWithin (decode code) (workBound code)

def CostedKernelClass.toParameterizedClass {interface : Features.Interface}
    (arch : CostedKernelClass interface) : ParameterizedClass interface where
  Code := arch.Code
  decode code := (arch.decode code).agent
  codeBits := arch.codeBits
  stepWork := arch.workBound

theorem CostedKernelClass.withinResourceBudget_of_code {interface : Features.Interface}
    (arch : CostedKernelClass interface) (code : arch.Code) (budget : ResourceBudget)
    (hMem : Kernel.MemoryWithin (arch.decode code).agent budget.mutableBits)
    (hCode : arch.codeBits code ≤ budget.staticBits)
    (hWork : arch.workBound code ≤ budget.workPerStep) :
    WithinResourceBudget arch.toParameterizedClass budget (arch.decode code).agent ∧
      ResourceBoundedKernelAgent (arch.decode code) ⟨budget.mutableBits, budget.workPerStep⟩ :=
  ⟨⟨hMem, code, rfl, hCode, hWork⟩, ⟨hMem, (arch.workValid code).mono hWork⟩⟩

def zeroByteExactCodec : ExactCodec Unit Unit where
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

def defaultPolyPercept (iface : PolyInterface) : PolyPercept iface where
  obs :=
    { tokens := []
      tokensBounded := Nat.zero_le iface.maxTokens
      scalars := Vector.replicate iface.maxScalars (Bounded32.project unitSigned .zero)
      scalarMask := Vector.replicate iface.maxScalars false }
  available := ActionMask.all iface.maxActions
  reward := .zero
  signals := Vector.replicate iface.signalCount .zero

def rewardPolyPercept (iface : PolyInterface) (rawReward : UInt32) : PolyPercept iface where
  obs := (defaultPolyPercept iface).obs
  available := ActionMask.all iface.maxActions
  reward := ⟨rawReward⟩
  signals := Vector.replicate iface.signalCount .zero

def constPolyAgent (iface : PolyInterface) : PolyAgent iface where
  Memory := Unit
  initial := ()
  act _ percept := (percept.available.firstLegal, ())
  legal _ percept := percept.available.firstLegal_allowed

def constPolyWorkAgent (iface : PolyInterface) : PolyWorkAgent iface where
  agent := constPolyAgent iface
  costSite := Unit
  stepCosted _ percept := CostedWith.op () (percept.available.firstLegal, ())
  stepMatches _ _ := CostedWith.op_val () _
  maxWorkPerStep := 1
  workWithin _ _ := CostedWith.op_within () _ (fun _ => 1)

theorem constPolyWorkAgent_resourceBounded (iface : PolyInterface) :
    ResourceBoundedPolyAgent (constPolyWorkAgent iface).toCostedPolyAgent ⟨0, 1, 1, 0, 1⟩ :=
  ⟨⟨Unit, zeroByteExactCodec, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩,
    (constPolyWorkAgent iface).workWithin⟩

theorem inhabited_polyWorkAgent (iface : PolyInterface) :
    Nonempty (PolyWorkAgent iface) :=
  ⟨constPolyWorkAgent iface⟩

theorem inhabited_resourceBoundedPolyAgent (iface : PolyInterface) :
    ∃ (costed : CostedPolyAgent iface), ResourceBoundedPolyAgent costed ⟨0, 1, 1, 0, 1⟩ :=
  ⟨(constPolyWorkAgent iface).toCostedPolyAgent, constPolyWorkAgent_resourceBounded iface⟩

def unboundedClockPolyAgent (iface : PolyInterface) : PolyAgent iface where
  Memory := ℕ
  initial := 0
  act time percept := (percept.available.firstLegal, time + 1)
  legal _ percept := percept.available.firstLegal_allowed

def unboundedClockWorkAgent (iface : PolyInterface) : CostedPolyAgent iface where
  agent := unboundedClockPolyAgent iface
  costSite := Unit
  stepCosted (time : ℕ) percept :=
    repeatCharge time () (CostedWith.op () (percept.available.firstLegal, time + 1))
  stepMatches (time : ℕ) _ :=
    (repeatCharge_val time () _).trans (CostedWith.op_val () _)

theorem unboundedClockWorkAgent_refused_all_work (iface : PolyInterface)
    (maxWorkPerStep : Nat) :
    ¬ WorkWithin (unboundedClockWorkAgent iface) maxWorkPerStep :=
  WorkWithin.not_of_witness maxWorkPerStep (defaultPolyPercept iface)
    (repeatCharge_op_unit_work maxWorkPerStep () _) (Nat.lt_succ_self maxWorkPerStep)

def heavyZeroByteAgent (iface : PolyInterface) (extraWork : Nat) : CostedPolyAgent iface where
  agent := constPolyAgent iface
  costSite := Unit
  stepCosted _ percept :=
    repeatCharge extraWork () (CostedWith.op () (percept.available.firstLegal, ()))
  stepMatches _ _ :=
    (repeatCharge_val extraWork () _).trans (CostedWith.op_val () _)

theorem heavyZeroByteAgent_codec_admitted_work_refused (iface : PolyInterface)
    (maxWorkPerStep : Nat) :
    PolyCodecWithin (heavyZeroByteAgent iface maxWorkPerStep).agent 0 1 1 0 ∧
      MemoryBitsWithin (heavyZeroByteAgent iface maxWorkPerStep).agent 0 ∧
      ¬ WorkWithin (heavyZeroByteAgent iface maxWorkPerStep) maxWorkPerStep ∧
      ∀ (maxBytes maxEnc maxDec maxMem : Nat),
        ¬ ResourceBoundedPolyAgent (heavyZeroByteAgent iface maxWorkPerStep)
          ⟨maxBytes, maxEnc, maxDec, maxMem, maxWorkPerStep⟩ := by
  have hCodec : PolyCodecWithin (heavyZeroByteAgent iface maxWorkPerStep).agent 0 1 1 0 :=
    ⟨Unit, zeroByteExactCodec, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩
  have hBits : MemoryBitsWithin (heavyZeroByteAgent iface maxWorkPerStep).agent 0 :=
    ⟨⟨fun _ => ⟨0, by decide⟩, fun _ _ _ => rfl⟩⟩
  have hNoWork : ¬ WorkWithin (heavyZeroByteAgent iface maxWorkPerStep) maxWorkPerStep :=
    WorkWithin.not_of_witness () (defaultPolyPercept iface)
      (repeatCharge_op_unit_work maxWorkPerStep () _) (Nat.lt_succ_self maxWorkPerStep)
  exact ⟨hCodec, hBits, hNoWork, fun _ _ _ _ hRes => hNoWork hRes.2⟩

def rewardLoopZeroByteAgent (iface : PolyInterface) : CostedPolyAgent iface where
  agent := constPolyAgent iface
  costSite := Unit
  stepCosted _ percept :=
    repeatCharge percept.reward.bits.toNat ()
      (CostedWith.op () (percept.available.firstLegal, ()))
  stepMatches _ percept :=
    (repeatCharge_val percept.reward.bits.toNat () _).trans (CostedWith.op_val () _)

theorem rewardLoopZeroByteAgent_codec_admitted_work_refused (iface : PolyInterface) :
    PolyCodecWithin (rewardLoopZeroByteAgent iface).agent 0 1 1 0 ∧
      MemoryBitsWithin (rewardLoopZeroByteAgent iface).agent 0 ∧
      ∀ maxWorkPerStep : Nat, maxWorkPerStep < UInt32.size →
        ¬ WorkWithin (rewardLoopZeroByteAgent iface) maxWorkPerStep := by
  refine ⟨⟨Unit, zeroByteExactCodec, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩,
    ⟨⟨fun _ => ⟨0, by decide⟩, fun _ _ _ => rfl⟩⟩, ?_⟩
  intro maxWorkPerStep hSmall
  let p := rewardPolyPercept iface (UInt32.ofNat maxWorkPerStep)
  have hBits : p.reward.bits.toNat = maxWorkPerStep :=
    UInt32.toNat_ofNat_of_lt hSmall
  have hWork : ((rewardLoopZeroByteAgent iface).stepCosted () p).work (fun _ => 1)
      (maxWorkPerStep + 1) := by
    change (repeatCharge p.reward.bits.toNat () _).work (fun _ => 1) (maxWorkPerStep + 1)
    rw [hBits]
    exact repeatCharge_op_unit_work maxWorkPerStep () _
  exact WorkWithin.not_of_witness () p hWork (Nat.lt_succ_self maxWorkPerStep)

def workBitAct {iface : PolyInterface} (two : 2 ≤ iface.maxActions.word.toNat)
    (choice : Bool) : PolyAction iface :=
  if choice then ⟨1, by omega⟩ else ⟨0, by omega⟩

def legalizeAction {iface : PolyInterface} (mask : ActionMask iface.maxActions)
    (a : PolyAction iface) : PolyAction iface :=
  if mask.allowed[a] = true then a else mask.firstLegal

theorem legalizeAction_legal {iface : PolyInterface} (mask : ActionMask iface.maxActions)
    (a : PolyAction iface) : PolyAction.Legal mask (legalizeAction mask a) := by
  unfold PolyAction.Legal legalizeAction
  by_cases h : mask.allowed[a] = true
  · rw [ite_eq_left h]
    exact h
  · rw [ite_eq_right h]
    exact mask.firstLegal_allowed

private theorem legalizeAction_all {iface : PolyInterface} (a : PolyAction iface) :
    legalizeAction (ActionMask.all iface.maxActions) a = a := by
  unfold legalizeAction
  have hAll : (ActionMask.all iface.maxActions).allowed[a] = true := ActionMask.all_legal a
  simp only [hAll, ↓reduceIte]

def polyObservablePairScore {iface : PolyInterface} (cue : Bool → PolyPercept iface)
    (agent : PolyAgent iface) : ℕ :=
  (if (agent.act agent.initial (cue false)).1.val = 0 then 1 else 0) +
    (if (agent.act agent.initial (cue true)).1.val = 1 then 1 else 0)

def constChoiceWorkAgent {iface : PolyInterface} (two : 2 ≤ iface.maxActions.word.toNat)
    (choice : Bool) : CostedPolyAgent iface where
  agent :=
    { Memory := Unit
      initial := ()
      act _ percept := (legalizeAction percept.available (workBitAct two choice), ())
      legal _ percept := legalizeAction_legal percept.available _ }
  costSite := Unit
  stepCosted _ percept :=
    CostedWith.op () (legalizeAction percept.available (workBitAct two choice), ())
  stepMatches _ _ := CostedWith.op_val () _

def cueReaderWorkAgent {iface : PolyInterface} (two : 2 ≤ iface.maxActions.word.toNat)
    (readCue : PolyPercept iface → Bool) : CostedPolyAgent iface where
  agent :=
    { Memory := Unit
      initial := ()
      act _ percept := (legalizeAction percept.available (workBitAct two (readCue percept)), ())
      legal _ percept := legalizeAction_legal percept.available _ }
  costSite := Unit
  stepCosted _ percept :=
    CostedWith.charge ()
      (CostedWith.op () (legalizeAction percept.available (workBitAct two (readCue percept)), ()))
  stepMatches _ _ := (CostedWith.charge_val () _).trans (CostedWith.op_val () _)

def workPairClass {iface : PolyInterface} (two : 2 ≤ iface.maxActions.word.toNat)
    (readCue : PolyPercept iface → Bool) : CostedPolyClass iface where
  Code := Option Bool
  decode
    | none => cueReaderWorkAgent two readCue
    | some choice => constChoiceWorkAgent two choice

theorem cueReaderWorkAgent_resourceBounded_two {iface : PolyInterface}
    (two : 2 ≤ iface.maxActions.word.toNat) (readCue : PolyPercept iface → Bool) :
    ResourceBoundedPolyAgent (cueReaderWorkAgent two readCue) ⟨0, 1, 1, 0, 2⟩ := by
  refine ⟨⟨Unit, zeroByteExactCodec, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩, ?_⟩
  intro _ percept
  exact CostedWith.charge_within (CostedWith.op_within () _ (fun _ => 1))

theorem cueReaderWorkAgent_not_workWithin_one {iface : PolyInterface}
    (two : 2 ≤ iface.maxActions.word.toNat) (readCue : PolyPercept iface → Bool) :
    ¬ WorkWithin (cueReaderWorkAgent two readCue) 1 := by
  have hWork : ((cueReaderWorkAgent two readCue).stepCosted ()
      (defaultPolyPercept iface)).work (fun _ => 1) 2 := by
    refine (CostedWith.charge_work () _ (fun _ => 1) 2).mpr ?_
    exact ⟨1, (CostedWith.op_work () _ (fun _ => 1) 1).mpr rfl, rfl⟩
  exact WorkWithin.not_of_witness () (defaultPolyPercept iface) hWork (by decide)

theorem workOnly_classResourceGap {iface : PolyInterface}
    (two : 2 ≤ iface.maxActions.word.toNat)
    (cue : Bool → PolyPercept iface) (readCue : PolyPercept iface → Bool)
    (reads : ∀ b, readCue (cue b) = b)
    (avail : ∀ b, (cue b).available = ActionMask.all iface.maxActions) :
    ClassResourceGap (workPairClass two readCue) (polyObservablePairScore cue)
      ⟨0, 1, 1, 0, 1⟩ ⟨0, 1, 1, 0, 2⟩ := by
  have hCueScore : polyObservablePairScore cue (cueReaderWorkAgent two readCue).agent = 2 := by
    simp [polyObservablePairScore, cueReaderWorkAgent, avail, reads, legalizeAction_all,
      workBitAct]
  refine ⟨⟨le_rfl, le_rfl, le_rfl, le_rfl, by decide⟩,
    cueReaderWorkAgent two readCue,
    ⟨cueReaderWorkAgent_resourceBounded_two two readCue, none, rfl⟩, ?_⟩
  intro bounded ⟨hRes, code, hEq⟩
  rw [hCueScore]
  cases code with
  | none =>
    rw [← hEq] at hRes
    exact False.elim (cueReaderWorkAgent_not_workWithin_one two readCue hRes.2)
  | some choice =>
    rw [← hEq]
    cases choice <;>
      simp [polyObservablePairScore, workPairClass, constChoiceWorkAgent, avail,
        legalizeAction_all, workBitAct]

theorem workOnly_workDependent {iface : PolyInterface}
    (two : 2 ≤ iface.maxActions.word.toNat)
    (cue : Bool → PolyPercept iface) (readCue : PolyPercept iface → Bool)
    (reads : ∀ b, readCue (cue b) = b)
    (avail : ∀ b, (cue b).available = ActionMask.all iface.maxActions) :
    ∃ target : ℕ, WorkDependent
      (fun work => ∀ costed : CostedPolyAgent iface,
        WithinCostedPolyClass (workPairClass two readCue) ⟨0, 1, 1, 0, work⟩ costed →
        polyObservablePairScore cue costed.agent < target)
      1 2 :=
  (workOnly_classResourceGap two cue readCue reads avail).workDependent Nat.lt_irrefl

theorem workOnly_classResourceGap_inhabited {iface : PolyInterface}
    (two : 2 ≤ iface.maxActions.word.toNat) :
    ∃ (cue : Bool → PolyPercept iface) (readCue : PolyPercept iface → Bool),
      ClassResourceGap (workPairClass two readCue) (polyObservablePairScore cue)
        ⟨0, 1, 1, 0, 1⟩ ⟨0, 1, 1, 0, 2⟩ := by
  let cue : Bool → PolyPercept iface := fun b =>
    rewardPolyPercept iface (if b then 1 else 0)
  let readCue : PolyPercept iface → Bool := fun p => p.reward.bits == 1
  refine ⟨cue, readCue, workOnly_classResourceGap two cue readCue ?_ ?_⟩
  · intro b
    cases b <;> rfl
  · intro _
    rfl

end AcornVerif.PolyWork
