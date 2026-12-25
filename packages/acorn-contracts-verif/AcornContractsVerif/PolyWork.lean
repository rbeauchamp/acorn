module

public import AcornContractsVerif.Targets.TrackBRung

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

inductive QueryTree (Idx Val Ans : Type) where
  | done (value : Ans)
  | probe (idx : Idx) (next : Val → QueryTree Idx Val Ans)

def QueryTree.map {Idx Val α β : Type} (f : α → β) :
    QueryTree Idx Val α → QueryTree Idx Val β
  | .done value => .done (f value)
  | .probe idx next => .probe idx (fun v => (next v).map f)

def QueryTree.eval {Idx Val Ans : Type} (read : Idx → Val) :
    QueryTree Idx Val Ans → Ans
  | .done value => value
  | .probe idx next => (next (read idx)).eval read

def QueryTree.queries {Idx Val Ans : Type} (read : Idx → Val) :
    QueryTree Idx Val Ans → Nat
  | .done _ => 0
  | .probe idx next => (next (read idx)).queries read + 1

def QueryTree.visited {Idx Val Ans : Type} (read : Idx → Val) :
    QueryTree Idx Val Ans → List Idx
  | .done _ => []
  | .probe idx next => idx :: (next (read idx)).visited read

def QueryTree.toCosted {σ Idx Val Ans : Type} (site : σ) (read : Idx → Val) :
    QueryTree Idx Val Ans → CostedWith σ Ans
  | .done value => CostedWith.pure value
  | .probe idx next => CostedWith.charge site ((next (read idx)).toCosted site read)

theorem QueryTree.map_eval {Idx Val α β : Type} (f : α → β) (read : Idx → Val)
    (tree : QueryTree Idx Val α) :
    (tree.map f).eval read = f (tree.eval read) := by
  induction tree with
  | done _ => rfl
  | probe idx _ ih => exact ih (read idx)

theorem QueryTree.map_queries {Idx Val α β : Type} (f : α → β) (read : Idx → Val)
    (tree : QueryTree Idx Val α) :
    (tree.map f).queries read = tree.queries read := by
  induction tree with
  | done _ => rfl
  | probe idx _ ih => exact congrArg Nat.succ (ih (read idx))

theorem QueryTree.map_visited {Idx Val α β : Type} (f : α → β) (read : Idx → Val)
    (tree : QueryTree Idx Val α) :
    (tree.map f).visited read = tree.visited read := by
  induction tree with
  | done _ => rfl
  | probe idx _ ih => exact congrArg (List.cons idx) (ih (read idx))

theorem QueryTree.visited_length {Idx Val Ans : Type} (read : Idx → Val)
    (tree : QueryTree Idx Val Ans) :
    (tree.visited read).length = tree.queries read := by
  induction tree with
  | done _ => rfl
  | probe idx _ ih => exact congrArg Nat.succ (ih (read idx))

theorem QueryTree.toCosted_val {σ Idx Val Ans : Type} (site : σ) (read : Idx → Val)
    (tree : QueryTree Idx Val Ans) :
    (tree.toCosted site read).val = tree.eval read := by
  induction tree with
  | done value => exact CostedWith.pure_val value
  | probe idx _ ih => exact (CostedWith.charge_val site _).trans (ih (read idx))

theorem QueryTree.toCosted_work_iff {σ Idx Val Ans : Type} (site : σ) (read : Idx → Val)
    (tree : QueryTree Idx Val Ans) (κ : CostsOf σ) (n : Nat) :
    (tree.toCosted site read).work κ n ↔ n = tree.queries read * κ site := by
  induction tree generalizing n with
  | done value =>
    simpa only [QueryTree.toCosted, QueryTree.queries, Nat.zero_mul] using
      CostedWith.pure_work value κ n
  | probe idx next ih =>
    refine (CostedWith.charge_work site _ κ n).trans ?_
    constructor
    · rintro ⟨later, hLater, hEq⟩
      have hLaterEq : later = (next (read idx)).queries read * κ site :=
        (ih (read idx) later).mp hLater
      rw [hEq, hLaterEq]
      simp only [QueryTree.queries, Nat.succ_mul]
      omega
    · intro hEq
      refine ⟨(next (read idx)).queries read * κ site, (ih (read idx) _).mpr rfl, ?_⟩
      rw [hEq]
      simp only [QueryTree.queries, Nat.succ_mul]
      omega

theorem QueryTree.toCosted_within_iff {σ Idx Val Ans : Type} (site : σ) (read : Idx → Val)
    (tree : QueryTree Idx Val Ans) (κ : CostsOf σ) (bound : Nat) :
    (tree.toCosted site read).Within κ bound ↔ tree.queries read * κ site ≤ bound := by
  constructor
  · intro hWithin
    exact hWithin _ ((tree.toCosted_work_iff site read κ _).mpr rfl)
  · intro hLe n hWork
    rw [(tree.toCosted_work_iff site read κ n).mp hWork]
    exact hLe

theorem QueryTree.toCosted_within_unit_iff {σ Idx Val Ans : Type} (site : σ) (read : Idx → Val)
    (tree : QueryTree Idx Val Ans) (bound : Nat) :
    (tree.toCosted site read).Within (fun _ => 1) bound ↔ tree.queries read ≤ bound := by
  simpa only [Nat.mul_one] using tree.toCosted_within_iff site read (fun _ => 1) bound

theorem QueryTree.eq_of_agree_visited {Idx Val Ans : Type}
    (read₁ read₂ : Idx → Val) (tree : QueryTree Idx Val Ans)
    (hAgree : ∀ idx ∈ tree.visited read₁, read₁ idx = read₂ idx) :
    tree.eval read₁ = tree.eval read₂ ∧
      tree.visited read₁ = tree.visited read₂ ∧
      tree.queries read₁ = tree.queries read₂ := by
  induction tree with
  | done _ => exact ⟨rfl, rfl, rfl⟩
  | probe idx next ih =>
    have hHead : read₁ idx = read₂ idx := hAgree idx (by simp [QueryTree.visited])
    have hTail : ∀ j ∈ (next (read₁ idx)).visited read₁, read₁ j = read₂ j := fun j hj =>
      hAgree j (by simp [QueryTree.visited, hj])
    obtain ⟨hEval, hVis, hQ⟩ := ih (read₁ idx) hTail
    refine ⟨?_, ?_, ?_⟩
    · simp only [QueryTree.eval, ← hHead, hEval]
    · simp only [QueryTree.visited, ← hHead, hVis]
    · simp only [QueryTree.queries, ← hHead, hQ]

def queryStepCosted {iface : PolyInterface} {Idx Val Memory : Type}
    (read : PolyPercept iface → Idx → Val)
    (step : Memory → QueryTree Idx Val (PolyAction iface × Memory))
    (memory : Memory) (percept : PolyPercept iface) :
    CostedWith Unit (PolyAction iface × Memory) :=
  ((step memory).map fun res => (legalizeAction percept.available res.1, res.2)).toCosted
    () (read percept)

theorem queryStepCosted_val {iface : PolyInterface} {Idx Val Memory : Type}
    (read : PolyPercept iface → Idx → Val)
    (step : Memory → QueryTree Idx Val (PolyAction iface × Memory))
    (memory : Memory) (percept : PolyPercept iface) :
    (queryStepCosted read step memory percept).val =
      (legalizeAction percept.available ((step memory).eval (read percept)).1,
        ((step memory).eval (read percept)).2) :=
  (QueryTree.toCosted_val () (read percept) _).trans (QueryTree.map_eval _ (read percept) _)

theorem queryStepCosted_within_unit_iff {iface : PolyInterface} {Idx Val Memory : Type}
    (read : PolyPercept iface → Idx → Val)
    (step : Memory → QueryTree Idx Val (PolyAction iface × Memory))
    (memory : Memory) (percept : PolyPercept iface) (bound : Nat) :
    (queryStepCosted read step memory percept).Within (fun _ => 1) bound ↔
      (step memory).queries (read percept) ≤ bound := by
  refine (QueryTree.toCosted_within_unit_iff () (read percept) _ bound).trans ?_
  rw [QueryTree.map_queries]

structure QueryWorkAgent (iface : PolyInterface) (Idx Val : Type)
    (read : PolyPercept iface → Idx → Val) where
  Memory : Type
  initial : Memory
  step : Memory → QueryTree Idx Val (PolyAction iface × Memory)
  maxWorkPerStep : Nat
  queriesWithin : ∀ memory percept, (step memory).queries (read percept) ≤ maxWorkPerStep

def QueryWorkAgent.toCostedPolyAgent {iface : PolyInterface} {Idx Val : Type}
    {read : PolyPercept iface → Idx → Val}
    (qa : QueryWorkAgent iface Idx Val read) : CostedPolyAgent iface where
  agent :=
    { Memory := qa.Memory
      initial := qa.initial
      act memory percept :=
        let res := (qa.step memory).eval (read percept)
        (legalizeAction percept.available res.1, res.2)
      legal _ percept := legalizeAction_legal percept.available _ }
  costSite := Unit
  stepCosted := queryStepCosted read qa.step
  stepMatches := queryStepCosted_val read qa.step

theorem QueryWorkAgent.toCostedPolyAgent_workWithin_iff {iface : PolyInterface} {Idx Val : Type}
    {read : PolyPercept iface → Idx → Val}
    (qa : QueryWorkAgent iface Idx Val read) (bound : Nat) :
    WorkWithin qa.toCostedPolyAgent bound ↔
      ∀ memory percept, (qa.step memory).queries (read percept) ≤ bound := by
  constructor
  · intro hWithin memory percept
    exact (queryStepCosted_within_unit_iff read qa.step memory percept bound).mp
      (hWithin memory percept)
  · intro hQ memory percept
    exact (queryStepCosted_within_unit_iff read qa.step memory percept bound).mpr
      (hQ memory percept)

theorem QueryWorkAgent.toCostedPolyAgent_workWithin {iface : PolyInterface} {Idx Val : Type}
    {read : PolyPercept iface → Idx → Val}
    (qa : QueryWorkAgent iface Idx Val read) :
    WorkWithin qa.toCostedPolyAgent qa.maxWorkPerStep :=
  (qa.toCostedPolyAgent_workWithin_iff qa.maxWorkPerStep).mpr qa.queriesWithin

def QueryWorkAgent.toPolyWorkAgent {iface : PolyInterface} {Idx Val : Type}
    {read : PolyPercept iface → Idx → Val}
    (qa : QueryWorkAgent iface Idx Val read) : PolyWorkAgent iface where
  toCostedPolyAgent := qa.toCostedPolyAgent
  maxWorkPerStep := qa.maxWorkPerStep
  workWithin := qa.toCostedPolyAgent_workWithin

def QueryWorkAgent.weaken {iface : PolyInterface} {Idx Val : Type}
    {read : PolyPercept iface → Idx → Val}
    (qa : QueryWorkAgent iface Idx Val read) {bound : Nat}
    (hLe : qa.maxWorkPerStep ≤ bound) : QueryWorkAgent iface Idx Val read where
  Memory := qa.Memory
  initial := qa.initial
  step := qa.step
  maxWorkPerStep := bound
  queriesWithin memory percept := (qa.queriesWithin memory percept).trans hLe

def QueryWorkAgent.resume {iface : PolyInterface} {Idx Val : Type}
    {read : PolyPercept iface → Idx → Val}
    (qa : QueryWorkAgent iface Idx Val read) (memory : qa.Memory) :
    QueryWorkAgent iface Idx Val read where
  Memory := qa.Memory
  initial := memory
  step := qa.step
  maxWorkPerStep := qa.maxWorkPerStep
  queriesWithin := qa.queriesWithin

theorem QueryWorkAgent.toCostedPolyAgent_resourceBounded {iface : PolyInterface} {Idx Val : Type}
    {read : PolyPercept iface → Idx → Val}
    (qa : QueryWorkAgent iface Idx Val read) {budget : PolyResourceBudget}
    (hCodec : PolyCodecWithin qa.toCostedPolyAgent.agent budget.maxBytes budget.maxEncodeWork
      budget.maxDecodeWork budget.maxMemoryBytes)
    (hWork : qa.maxWorkPerStep ≤ budget.maxWorkPerStep) :
    ResourceBoundedPolyAgent qa.toCostedPolyAgent budget :=
  ⟨hCodec, qa.toCostedPolyAgent_workWithin.mono hWork⟩

def finOneExactCodec : ExactCodec (Fin 1) Unit where
  format := Format.unit.map (fun _ => (0 : Fin 1)) (fun _ => ())
  exact := Format.map_exact Format.unit_exact
    (fun x => Fin.ext (by omega)) (fun u => by cases u; rfl)
  budget :=
    { maxBytes := 0
      encodeWorkBound := 1
      decodeWorkBound := 1
      memoryBoundBytes := 0 }
  encodedBounded _ := Nat.le_refl 0
  encodeCosted x :=
    CostedWith.op () ((Format.unit.map (fun _ => (0 : Fin 1)) (fun _ => ())).encode x)
  decodeCosted bytes :=
    CostedWith.op () ((Format.unit.map (fun _ => (0 : Fin 1)) (fun _ => ())).decode bytes)
  encodeMatches _ := CostedWith.op_val () _
  decodeMatches _ := CostedWith.op_val () _
  encodeWork κ := κ ()
  decodeWork κ := κ ()
  encodeWithin κ _ := CostedWith.op_within () _ κ
  decodeWithin κ _ := CostedWith.op_within () _ κ
  encodeUnitBound := le_rfl
  decodeUnitBound := le_rfl

structure QueryCode (iface : PolyInterface) (Idx Val : Type) where
  memStates : Nat
  initial : Fin (memStates + 1)
  step : Fin (memStates + 1) → QueryTree Idx Val (PolyAction iface × Fin (memStates + 1))

def QueryCode.toCostedPolyAgent {iface : PolyInterface} {Idx Val : Type}
    (read : PolyPercept iface → Idx → Val) (code : QueryCode iface Idx Val) :
    CostedPolyAgent iface where
  agent :=
    { Memory := Fin (code.memStates + 1)
      initial := code.initial
      act memory percept :=
        let res := (code.step memory).eval (read percept)
        (legalizeAction percept.available res.1, res.2)
      legal _ percept := legalizeAction_legal percept.available _ }
  costSite := Unit
  stepCosted := queryStepCosted read code.step
  stepMatches := queryStepCosted_val read code.step

def QueryCode.toQueryWorkAgent {iface : PolyInterface} {Idx Val : Type}
    (read : PolyPercept iface → Idx → Val) (code : QueryCode iface Idx Val)
    (maxWorkPerStep : Nat)
    (hBound : ∀ memory percept, (code.step memory).queries (read percept) ≤ maxWorkPerStep) :
    QueryWorkAgent iface Idx Val read where
  Memory := Fin (code.memStates + 1)
  initial := code.initial
  step := code.step
  maxWorkPerStep := maxWorkPerStep
  queriesWithin := hBound

theorem QueryCode.toQueryWorkAgent_toCostedPolyAgent {iface : PolyInterface} {Idx Val : Type}
    (read : PolyPercept iface → Idx → Val) (code : QueryCode iface Idx Val)
    (maxWorkPerStep : Nat)
    (hBound : ∀ memory percept, (code.step memory).queries (read percept) ≤ maxWorkPerStep) :
    (code.toQueryWorkAgent read maxWorkPerStep hBound).toCostedPolyAgent =
      code.toCostedPolyAgent read :=
  rfl

theorem QueryCode.workWithin_iff {iface : PolyInterface} {Idx Val : Type}
    (read : PolyPercept iface → Idx → Val) (code : QueryCode iface Idx Val) (bound : Nat) :
    WorkWithin (code.toCostedPolyAgent read) bound ↔
      ∀ memory percept, (code.step memory).queries (read percept) ≤ bound := by
  constructor
  · intro hWithin memory percept
    exact (queryStepCosted_within_unit_iff read code.step memory percept bound).mp
      (hWithin memory percept)
  · intro hQ memory percept
    exact (queryStepCosted_within_unit_iff read code.step memory percept bound).mpr
      (hQ memory percept)

def queryWorkClass (iface : PolyInterface) (Idx Val : Type)
    (read : PolyPercept iface → Idx → Val) : CostedPolyClass iface where
  Code := QueryCode iface Idx Val
  decode := QueryCode.toCostedPolyAgent read

theorem QueryWorkAgent.exists_queryCode_bisim_of_codecWithin {iface : PolyInterface}
    {Idx Val : Type} {read : PolyPercept iface → Idx → Val}
    (qa : QueryWorkAgent iface Idx Val read)
    {maxBytes maxEnc maxDec maxMem : Nat}
    (hCodec : PolyCodecWithin qa.toCostedPolyAgent.agent maxBytes maxEnc maxDec maxMem) :
    ∃ code : QueryCode iface Idx Val,
      code.memStates + 1 = 2 ^ (8 * (maxBytes + 1)) ∧
      (∀ memory percept, (code.step memory).queries (read percept) ≤ qa.maxWorkPerStep) ∧
      WorkWithin (code.toCostedPolyAgent read) qa.maxWorkPerStep ∧
      ∀ (world : PolyWorld iface) (start : world.State) (time : Nat),
        PolyKernel.stateAt world (code.toCostedPolyAgent read).agent start time =
          PolyKernel.stateAt world qa.toCostedPolyAgent.agent start time ∧
        PolyKernel.actionAt world (code.toCostedPolyAgent read).agent start time =
          PolyKernel.actionAt world qa.toCostedPolyAgent.agent start time := by
  classical
  obtain ⟨embed⟩ := polyCodecWithin_memoryBitsWithin hCodec
  have hPos : 0 < 2 ^ (8 * (maxBytes + 1)) := Nat.pow_pos (by decide)
  let memStates : Nat := 2 ^ (8 * (maxBytes + 1)) - 1
  have hSize : memStates + 1 = 2 ^ (8 * (maxBytes + 1)) := by omega
  let e : qa.Memory ↪ Fin (memStates + 1) :=
    embed.trans ⟨Fin.cast hSize.symm, fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h)⟩
  let stepFn : Fin (memStates + 1) → QueryTree Idx Val (PolyAction iface × Fin (memStates + 1)) :=
    fun s =>
      if h : ∃ m : qa.Memory, e m = s then
        (qa.step (Classical.choose h)).map (fun res => (res.1, e res.2))
      else
        .done ((ActionMask.all iface.maxActions).firstLegal, s)
  let code : QueryCode iface Idx Val := ⟨memStates, e qa.initial, stepFn⟩
  have hQ : ∀ s percept, (code.step s).queries (read percept) ≤ qa.maxWorkPerStep := by
    intro s percept
    change (stepFn s).queries (read percept) ≤ qa.maxWorkPerStep
    dsimp only [stepFn]
    split
    · rw [QueryTree.map_queries]
      exact qa.queriesWithin _ percept
    · exact Nat.zero_le _
  have hWork : WorkWithin (code.toCostedPolyAgent read) qa.maxWorkPerStep :=
    (code.workWithin_iff read qa.maxWorkPerStep).mpr hQ
  have hStepEq : ∀ m percept,
      (code.step (e m)).eval (read percept) =
        (((qa.step m).eval (read percept)).1, e ((qa.step m).eval (read percept)).2) := by
    intro m percept
    have hEx : ∃ m₀ : qa.Memory, e m₀ = e m := ⟨m, rfl⟩
    change (stepFn (e m)).eval (read percept) = _
    dsimp only [stepFn]
    rw [dite_eq_left hEx, QueryTree.map_eval]
    have hChosen : Classical.choose hEx = m := e.injective (Classical.choose_spec hEx)
    rw [hChosen]
  have hLoop : ∀ (world : PolyWorld iface) (start : world.State) (time : Nat),
      PolyKernel.loop world (code.toCostedPolyAgent read).agent start time =
        ((PolyKernel.loop world qa.toCostedPolyAgent.agent start time).1,
          e (PolyKernel.loop world qa.toCostedPolyAgent.agent start time).2) := by
    intro world start time
    induction time with
    | zero => rfl
    | succ time ih =>
      change PolyKernel.interact world (code.toCostedPolyAgent read).agent
          (PolyKernel.loop world (code.toCostedPolyAgent read).agent start time) =
        ((PolyKernel.interact world qa.toCostedPolyAgent.agent
            (PolyKernel.loop world qa.toCostedPolyAgent.agent start time)).1,
          e (PolyKernel.interact world qa.toCostedPolyAgent.agent
            (PolyKernel.loop world qa.toCostedPolyAgent.agent start time)).2)
      rw [ih]
      generalize PolyKernel.loop world qa.toCostedPolyAgent.agent start time = pair
      simp only [PolyKernel.interact, QueryCode.toCostedPolyAgent,
        QueryWorkAgent.toCostedPolyAgent]
      rw [hStepEq pair.2 (world.percept pair.1)]
  refine ⟨code, hSize, hQ, hWork, fun world start time => ?_⟩
  have hL := hLoop world start time
  constructor
  · exact congrArg Prod.fst hL
  · unfold PolyKernel.actionAt PolyKernel.memoryAt PolyKernel.perceptAt PolyKernel.stateAt
    rw [hL]
    simp only [QueryCode.toCostedPolyAgent, QueryWorkAgent.toCostedPolyAgent,
      hStepEq _ _]

def boolParity : (k : Nat) → (Fin k → Bool) → Bool
  | 0, _ => false
  | k + 1, x => xor (x 0) (boolParity k (fun i => x i.succ))

def flipCoord {k : Nat} (x : Fin k → Bool) (j : Fin k) : Fin k → Bool :=
  fun i => if i = j then !x i else x i

theorem flipCoord_involutive {k : Nat} (x : Fin k → Bool) (j : Fin k) :
    flipCoord (flipCoord x j) j = x := by
  funext i
  unfold flipCoord
  by_cases h : i = j
  · simp [h]
  · simp [h]

theorem flipCoord_ne {k : Nat} (x : Fin k → Bool) {i j : Fin k} (hNe : i ≠ j) :
    flipCoord x j i = x i := by
  simp [flipCoord, hNe]

theorem boolParity_flipCoord : ∀ (k : Nat) (x : Fin k → Bool) (j : Fin k),
    boolParity k (flipCoord x j) = !(boolParity k x)
  | 0, _, j => Fin.elim0 j
  | k + 1, x, j => by
    cases j using Fin.cases with
    | zero =>
      have hHead : flipCoord x 0 0 = !(x 0) := by simp [flipCoord]
      have hTail : (fun i : Fin k => flipCoord x 0 i.succ) = fun i : Fin k => x i.succ := by
        funext i
        exact flipCoord_ne x (Fin.succ_ne_zero i)
      rw [boolParity, boolParity, hHead, hTail]
      cases x 0 <;> cases boolParity k (fun i => x i.succ) <;> rfl
    | succ j' =>
      have hHead : flipCoord x j'.succ 0 = x 0 :=
        flipCoord_ne x (Fin.succ_ne_zero j').symm
      have hTail : (fun i : Fin k => flipCoord x j'.succ i.succ) =
          flipCoord (fun i : Fin k => x i.succ) j' := by
        funext i
        unfold flipCoord
        by_cases h : i = j'
        · subst h
          simp
        · have hNe : i.succ ≠ j'.succ := fun eq => h (Fin.succ_inj.mp eq)
          simp [h, hNe]
      simp only [boolParity, hHead, hTail, boolParity_flipCoord k (fun i => x i.succ) j']
      cases x 0 <;> cases boolParity k (fun i => x i.succ) <;> rfl

theorem exists_unvisited_coord {Idx : Type} {k : Nat} {coord : Fin k → Idx}
    (hInj : Function.Injective coord) (visited : List Idx) (hLt : visited.length < k) :
    ∃ j : Fin k, coord j ∉ visited := by
  classical
  by_contra hNone
  have hAll : ∀ j : Fin k, coord j ∈ visited := fun j =>
    Classical.byContradiction fun hNot => hNone ⟨j, hNot⟩
  have hSub : Finset.univ.image coord ⊆ visited.toFinset := by
    intro idx hMem
    rcases Finset.mem_image.mp hMem with ⟨j, _, rfl⟩
    exact List.mem_toFinset.mpr (hAll j)
  have hCardImg : (Finset.univ.image coord).card = k := by
    rw [Finset.card_image_of_injective _ hInj, Finset.card_univ, Fintype.card_fin]
  have hCardLe : k ≤ visited.length := by
    calc k = (Finset.univ.image coord).card := hCardImg.symm
      _ ≤ visited.toFinset.card := Finset.card_le_card hSub
      _ ≤ visited.length := List.toFinset_card_le visited
  omega

def perceptWithReward {iface : PolyInterface} (percept : PolyPercept iface) (reward : Binary32) :
    PolyPercept iface where
  obs := percept.obs
  available := percept.available
  reward := reward
  signals := percept.signals

private theorem perceptWithReward_available {iface : PolyInterface}
    (percept : PolyPercept iface) (reward : Binary32) :
    (perceptWithReward percept reward).available = percept.available :=
  rfl

structure ParityChannelCue {iface : PolyInterface} {Idx Val : Type}
    (read : PolyPercept iface → Idx → Val) (k : Nat) where
  coord : Fin k → Idx
  coordInjective : Function.Injective coord
  cue : (Fin k → Bool) → PolyPercept iface
  availAll : ∀ x, (cue x).available = ActionMask.all iface.maxActions
  nonLeaking : ∀ (x y : Fin k → Bool) (r : Binary32) (idx : Idx),
    (∀ i : Fin k, idx = coord i → x i = y i) →
    read (perceptWithReward (cue x) r) idx = read (perceptWithReward (cue y) r) idx
  decodeVal : Val → Bool
  readsCoord : ∀ (x : Fin k → Bool) (r : Binary32) (i : Fin k),
    decodeVal (read (perceptWithReward (cue x) r) (coord i)) = x i

def scalarMaskProbe (iface : PolyInterface) (percept : PolyPercept iface)
    (idx : Fin iface.maxScalars) : Bool :=
  percept.obs.scalarMask[idx]

def scalarMaskParityPercept (iface : PolyInterface) (k : Nat) (x : Fin k → Bool) :
    PolyPercept iface where
  obs :=
    { tokens := []
      tokensBounded := Nat.zero_le iface.maxTokens
      scalars := Vector.replicate iface.maxScalars (Bounded32.project unitSigned .zero)
      scalarMask := Vector.ofFn fun idx =>
        if h : idx.val < k then x ⟨idx.val, h⟩ else false }
  available := ActionMask.all iface.maxActions
  reward := .zero
  signals := Vector.replicate iface.signalCount .zero

def scalarMaskParityCue {iface : PolyInterface} {k : Nat} (hk : k ≤ iface.maxScalars) :
    ParityChannelCue (scalarMaskProbe iface) k where
  coord i := ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩
  coordInjective _ _ hEq := Fin.ext (by
    exact congrArg (fun idx : Fin iface.maxScalars => idx.val) hEq)
  cue := scalarMaskParityPercept iface k
  availAll _ := rfl
  nonLeaking x y _ idx hAgree := by
    change (Vector.ofFn (fun j : Fin iface.maxScalars =>
        if h : j.val < k then x ⟨j.val, h⟩ else false))[idx.val] =
      (Vector.ofFn (fun j : Fin iface.maxScalars =>
        if h : j.val < k then y ⟨j.val, h⟩ else false))[idx.val]
    rw [Vector.getElem_ofFn, Vector.getElem_ofFn]
    by_cases hlt : idx.val < k
    · rw [dite_eq_left hlt, dite_eq_left hlt]
      exact hAgree ⟨idx.val, hlt⟩ (Fin.ext rfl)
    · rw [dite_eq_right hlt, dite_eq_right hlt]
  decodeVal := id
  readsCoord x _ i := by
    change (Vector.ofFn (fun j : Fin iface.maxScalars =>
        if h : j.val < k then x ⟨j.val, h⟩ else false))[i.val] = x i
    rw [Vector.getElem_ofFn, dite_eq_left i.isLt]

def parityStepHit {iface : PolyInterface} {k : Nat}
    (two : 2 ≤ iface.maxActions.word.toNat) (x : Fin k → Bool) (action : PolyAction iface) :
    Bool :=
  decide (action.val = (workBitAct two (boolParity k x)).val)

def parityStreamWorld {iface : PolyInterface} {Idx Val : Type}
    {read : PolyPercept iface → Idx → Val} {k : Nat}
    (two : 2 ≤ iface.maxActions.word.toNat) (ch : ParityChannelCue read k) (T : Nat)
    (stream : Fin T → Fin k → Bool) : PolyWorld iface where
  State := Nat × Nat × Bool
  step state action :=
    if h : state.1 < T then
      let hit := parityStepHit two (stream ⟨state.1, h⟩) action
      (state.1 + 1, state.2.1 + (if hit then 1 else 0), hit)
    else
      (state.1 + 1, state.2.1, false)
  percept state :=
    if h : state.1 < T then
      perceptWithReward (ch.cue (stream ⟨state.1, h⟩))
        (if state.2.2 then ⟨0x3f800000⟩ else .zero)
    else
      defaultPolyPercept iface

def parityStreamWorldClass {iface : PolyInterface} {Idx Val : Type}
    {read : PolyPercept iface → Idx → Val} {k : Nat}
    (two : 2 ≤ iface.maxActions.word.toNat) (ch : ParityChannelCue read k) (T : Nat) :
    PolyWorldClass iface where
  Index := Fin T → Fin k → Bool
  world := parityStreamWorld two ch T
  start _ := (0, 0, false)

def parityStreamScore {iface : PolyInterface} {Idx Val : Type}
    {read : PolyPercept iface → Idx → Val} {k : Nat}
    (two : 2 ≤ iface.maxActions.word.toNat) (ch : ParityChannelCue read k) (T : Nat)
    (agent : PolyAgent iface) : Nat :=
  ∑ stream : Fin T → Fin k → Bool,
    (PolyKernel.stateAt (parityStreamWorld two ch T stream) agent (0, 0, false) T).2.1

theorem parityStream_state_fst {iface : PolyInterface} {Idx Val : Type}
    {read : PolyPercept iface → Idx → Val} {k : Nat}
    (two : 2 ≤ iface.maxActions.word.toNat) (ch : ParityChannelCue read k) (T : Nat)
    (stream : Fin T → Fin k → Bool) (agent : PolyAgent iface) :
    ∀ t : Nat,
      (PolyKernel.stateAt (parityStreamWorld two ch T stream) agent (0, 0, false) t).1 = t
  | 0 => rfl
  | t + 1 => by
    have ih := parityStream_state_fst two ch T stream agent t
    change ((parityStreamWorld two ch T stream).step
      (PolyKernel.stateAt (parityStreamWorld two ch T stream) agent (0, 0, false) t)
      (PolyKernel.actionAt (parityStreamWorld two ch T stream) agent (0, 0, false) t)).1 = t + 1
    dsimp only [parityStreamWorld]
    split <;> exact congrArg Nat.succ ih

private theorem parityStreamWorld_step_lt {iface : PolyInterface} {Idx Val : Type}
    {read : PolyPercept iface → Idx → Val} {k : Nat}
    (two : 2 ≤ iface.maxActions.word.toNat) (ch : ParityChannelCue read k) (T : Nat)
    (stream : Fin T → Fin k → Bool) (state : Nat × Nat × Bool) (action : PolyAction iface)
    (hLt : state.1 < T) :
    (parityStreamWorld two ch T stream).step state action =
      (state.1 + 1,
        state.2.1 + (if parityStepHit two (stream ⟨state.1, hLt⟩) action then 1 else 0),
        parityStepHit two (stream ⟨state.1, hLt⟩) action) := by
  simp only [parityStreamWorld, hLt, dite_true]

private theorem parityStreamWorld_percept_lt {iface : PolyInterface} {Idx Val : Type}
    {read : PolyPercept iface → Idx → Val} {k : Nat}
    (two : 2 ≤ iface.maxActions.word.toNat) (ch : ParityChannelCue read k) (T : Nat)
    (stream : Fin T → Fin k → Bool) (state : Nat × Nat × Bool) (hLt : state.1 < T) :
    (parityStreamWorld two ch T stream).percept state =
      perceptWithReward (ch.cue (stream ⟨state.1, hLt⟩))
        (if state.2.2 then ⟨0x3f800000⟩ else .zero) := by
  simp only [parityStreamWorld, hLt, dite_true]

theorem parityStream_lastHit_eq {iface : PolyInterface} {Idx Val : Type}
    {read : PolyPercept iface → Idx → Val} {k : Nat}
    (two : 2 ≤ iface.maxActions.word.toNat) (ch : ParityChannelCue read k) (T : Nat)
    (stream : Fin T → Fin k → Bool) (agent : PolyAgent iface) (t : Fin T) :
    (PolyKernel.stateAt (parityStreamWorld two ch T stream) agent (0, 0, false) (t.val + 1)).2.2 =
      parityStepHit two (stream t)
        (PolyKernel.actionAt (parityStreamWorld two ch T stream) agent (0, 0, false) t.val) := by
  have hFst := parityStream_state_fst two ch T stream agent t.val
  have hLt : (PolyKernel.stateAt (parityStreamWorld two ch T stream)
      agent (0, 0, false) t.val).1 < T := by
    rw [hFst]
    exact t.isLt
  have hStep := parityStreamWorld_step_lt two ch T stream
    (PolyKernel.stateAt (parityStreamWorld two ch T stream) agent (0, 0, false) t.val)
    (PolyKernel.actionAt (parityStreamWorld two ch T stream) agent (0, 0, false) t.val) hLt
  change ((parityStreamWorld two ch T stream).step
    (PolyKernel.stateAt (parityStreamWorld two ch T stream) agent (0, 0, false) t.val)
    (PolyKernel.actionAt (parityStreamWorld two ch T stream) agent (0, 0, false) t.val)).2.2 = _
  rw [hStep]
  have hFin : (⟨(PolyKernel.stateAt (parityStreamWorld two ch T stream)
      agent (0, 0, false) t.val).1, hLt⟩ : Fin T) = t := Fin.ext hFst
  rw [hFin]

theorem parityStream_reward_eq_hit {iface : PolyInterface} {Idx Val : Type}
    {read : PolyPercept iface → Idx → Val} {k : Nat}
    (two : 2 ≤ iface.maxActions.word.toNat) (ch : ParityChannelCue read k) (T : Nat)
    (stream : Fin T → Fin k → Bool) (agent : PolyAgent iface) (t : Fin T)
    (hNext : t.val + 1 < T) :
    (PolyKernel.perceptAt (parityStreamWorld two ch T stream) agent (0, 0, false)
        (t.val + 1)).reward =
      if parityStepHit two (stream t)
          (PolyKernel.actionAt (parityStreamWorld two ch T stream) agent (0, 0, false) t.val)
      then ⟨0x3f800000⟩ else .zero := by
  have hFst := parityStream_state_fst two ch T stream agent (t.val + 1)
  have hLt : (PolyKernel.stateAt (parityStreamWorld two ch T stream)
      agent (0, 0, false) (t.val + 1)).1 < T := by
    rw [hFst]
    exact hNext
  have hP := parityStreamWorld_percept_lt two ch T stream
    (PolyKernel.stateAt (parityStreamWorld two ch T stream) agent (0, 0, false) (t.val + 1)) hLt
  have hLast := parityStream_lastHit_eq two ch T stream agent t
  unfold PolyKernel.perceptAt
  rw [hP]
  change (if _ then (⟨0x3f800000⟩ : Binary32) else Binary32.zero) = _
  rw [hLast]

theorem parityStream_hits_eq_sum_range {iface : PolyInterface} {Idx Val : Type}
    {read : PolyPercept iface → Idx → Val} {k : Nat}
    (two : 2 ≤ iface.maxActions.word.toNat) (ch : ParityChannelCue read k) (T : Nat)
    (stream : Fin T → Fin k → Bool) (agent : PolyAgent iface) :
    ∀ n : Nat, n ≤ T →
      (PolyKernel.stateAt (parityStreamWorld two ch T stream) agent (0, 0, false) n).2.1 =
        ∑ t : Fin T, if t.val < n then
          if parityStepHit two (stream t)
              (PolyKernel.actionAt (parityStreamWorld two ch T stream) agent (0, 0, false) t.val)
          then 1 else 0
        else 0
  | 0, _ => by simp [PolyKernel.stateAt, PolyKernel.loop]
  | n + 1, hn => by
    have ih := parityStream_hits_eq_sum_range two ch T stream agent n (Nat.le_of_succ_le hn)
    have hFst := parityStream_state_fst two ch T stream agent n
    have hLt : n < T := Nat.lt_of_succ_le hn
    have hStLt : (PolyKernel.stateAt (parityStreamWorld two ch T stream)
        agent (0, 0, false) n).1 < T := by
      rw [hFst]
      exact hLt
    have hStep :
        (PolyKernel.stateAt (parityStreamWorld two ch T stream) agent (0, 0, false) (n + 1)).2.1 =
          (PolyKernel.stateAt (parityStreamWorld two ch T stream) agent (0, 0, false) n).2.1 +
            (if parityStepHit two (stream ⟨n, hLt⟩)
                (PolyKernel.actionAt (parityStreamWorld two ch T stream) agent (0, 0, false) n)
              then 1 else 0) := by
      have hS := parityStreamWorld_step_lt two ch T stream
        (PolyKernel.stateAt (parityStreamWorld two ch T stream) agent (0, 0, false) n)
        (PolyKernel.actionAt (parityStreamWorld two ch T stream) agent (0, 0, false) n) hStLt
      change ((parityStreamWorld two ch T stream).step
        (PolyKernel.stateAt (parityStreamWorld two ch T stream) agent (0, 0, false) n)
        (PolyKernel.actionAt (parityStreamWorld two ch T stream) agent (0, 0, false) n)).2.1 = _
      rw [hS]
      have hFin : (⟨(PolyKernel.stateAt (parityStreamWorld two ch T stream)
          agent (0, 0, false) n).1, hStLt⟩ : Fin T) = ⟨n, hLt⟩ := Fin.ext hFst
      rw [hFin]
    rw [hStep, ih]
    have hSplit : ∀ t : Fin T,
        (if t.val < n + 1 then
          if parityStepHit two (stream t)
              (PolyKernel.actionAt (parityStreamWorld two ch T stream) agent (0, 0, false) t.val)
          then 1 else 0
        else 0) =
        (if t.val < n then
          if parityStepHit two (stream t)
              (PolyKernel.actionAt (parityStreamWorld two ch T stream) agent (0, 0, false) t.val)
          then 1 else 0
        else 0) +
        (if t = ⟨n, hLt⟩ then
          if parityStepHit two (stream ⟨n, hLt⟩)
              (PolyKernel.actionAt (parityStreamWorld two ch T stream) agent (0, 0, false) n)
          then 1 else 0
        else 0) := by
      intro t
      by_cases hEq : t = ⟨n, hLt⟩
      · subst hEq
        simp
      · have hNe : t.val ≠ n := fun eq => hEq (Fin.ext eq)
        have hIff : t.val < n + 1 ↔ t.val < n := by omega
        simp [hEq, hIff]
    simp_rw [hSplit, Finset.sum_add_distrib]
    congr 1
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem parityStream_score_eq_sum_hits {iface : PolyInterface} {Idx Val : Type}
    {read : PolyPercept iface → Idx → Val} {k : Nat}
    (two : 2 ≤ iface.maxActions.word.toNat) (ch : ParityChannelCue read k) (T : Nat)
    (agent : PolyAgent iface) :
    parityStreamScore two ch T agent =
      ∑ t : Fin T, ∑ stream : Fin T → Fin k → Bool,
        if parityStepHit two (stream t)
            (PolyKernel.actionAt (parityStreamWorld two ch T stream) agent (0, 0, false) t.val)
        then 1 else 0 := by
  unfold parityStreamScore
  have hEach : ∀ stream : Fin T → Fin k → Bool,
      (PolyKernel.stateAt (parityStreamWorld two ch T stream) agent (0, 0, false) T).2.1 =
        ∑ t : Fin T,
          if parityStepHit two (stream t)
              (PolyKernel.actionAt (parityStreamWorld two ch T stream) agent (0, 0, false) t.val)
          then 1 else 0 := by
    intro stream
    rw [parityStream_hits_eq_sum_range two ch T stream agent T (Nat.le_refl T)]
    apply Finset.sum_congr rfl
    intro t _
    simp [t.isLt]
  simp_rw [hEach]
  exact Finset.sum_comm

private theorem parityStream_loop_congr {iface : PolyInterface} {Idx Val : Type}
    {read : PolyPercept iface → Idx → Val} {k : Nat}
    (two : 2 ≤ iface.maxActions.word.toNat) (ch : ParityChannelCue read k) (T : Nat)
    (agent : PolyAgent iface) (s₁ s₂ : Fin T → Fin k → Bool) :
    ∀ n : Nat,
      (∀ i : Fin T, i.val < n → s₁ i = s₂ i) →
      PolyKernel.loop (parityStreamWorld two ch T s₁) agent (0, 0, false) n =
        PolyKernel.loop (parityStreamWorld two ch T s₂) agent (0, 0, false) n
  | 0, _ => rfl
  | n + 1, hAgree => by
    have ih := parityStream_loop_congr two ch T agent s₁ s₂ n
      (fun i hi => hAgree i (Nat.lt_succ_of_lt hi))
    change PolyKernel.interact (parityStreamWorld two ch T s₁) agent
        (PolyKernel.loop (parityStreamWorld two ch T s₁) agent (0, 0, false) n) =
      PolyKernel.interact (parityStreamWorld two ch T s₂) agent
        (PolyKernel.loop (parityStreamWorld two ch T s₂) agent (0, 0, false) n)
    rw [ih]
    have hFst := parityStream_state_fst two ch T s₂ agent n
    generalize hL : PolyKernel.loop (parityStreamWorld two ch T s₂) agent (0, 0, false) n = pair
    have hFstPair : pair.1.1 = n := by
      unfold PolyKernel.stateAt at hFst
      rw [hL] at hFst
      exact hFst
    simp only [PolyKernel.interact, parityStreamWorld, hFstPair]
    by_cases hLt : n < T
    · simp only [hLt, ↓reduceDIte, hAgree ⟨n, hLt⟩ (Nat.lt_succ_self n)]
    · simp only [hLt, ↓reduceDIte]

def parityQueryTree {iface : PolyInterface} {Idx Val : Type}
    {read : PolyPercept iface → Idx → Val} {k : Nat}
    (two : 2 ≤ iface.maxActions.word.toNat) (ch : ParityChannelCue read k) :
    QueryTree Idx Val (PolyAction iface × Fin 1) :=
  let rec go : (n : Nat) → (Fin n → Idx) → QueryTree Idx Val (Fin n → Bool)
    | 0, _ => .done Fin.elim0
    | n + 1, coord =>
      .probe (coord 0) fun v =>
        (go n (fun i => coord i.succ)).map (Fin.cons (ch.decodeVal v))
  (go k ch.coord).map fun bits => (workBitAct two (boolParity k bits), (0 : Fin 1))

private theorem parityQueryTree_go_eval {iface : PolyInterface} {Idx Val : Type}
    {read : PolyPercept iface → Idx → Val} {k : Nat}
    (two : 2 ≤ iface.maxActions.word.toNat) (ch : ParityChannelCue read k)
    (r : Idx → Val) : ∀ (n : Nat) (coord : Fin n → Idx),
    (parityQueryTree.go ch n coord).eval r = fun i => ch.decodeVal (r (coord i))
  | 0, _ => by
    funext i
    exact Fin.elim0 i
  | n + 1, coord => by
    funext i
    simp only [parityQueryTree.go, QueryTree.eval, QueryTree.map_eval,
      parityQueryTree_go_eval two ch r n]
    cases i using Fin.cases with
    | zero => rfl
    | succ j => rfl

private theorem parityQueryTree_go_queries {iface : PolyInterface} {Idx Val : Type}
    {read : PolyPercept iface → Idx → Val} {k : Nat}
    (two : 2 ≤ iface.maxActions.word.toNat) (ch : ParityChannelCue read k)
    (r : Idx → Val) : ∀ (n : Nat) (coord : Fin n → Idx),
    (parityQueryTree.go ch n coord).queries r = n
  | 0, _ => rfl
  | n + 1, coord => by
    simp only [parityQueryTree.go, QueryTree.queries, QueryTree.map_queries,
      parityQueryTree_go_queries two ch r n]

def parityQueryCode {iface : PolyInterface} {Idx Val : Type}
    {read : PolyPercept iface → Idx → Val} {k : Nat}
    (two : 2 ≤ iface.maxActions.word.toNat) (ch : ParityChannelCue read k) :
    QueryCode iface Idx Val where
  memStates := 0
  initial := 0
  step _ := parityQueryTree two ch

theorem parityQueryCode_queries {iface : PolyInterface} {Idx Val : Type}
    {read : PolyPercept iface → Idx → Val} {k : Nat}
    (two : 2 ≤ iface.maxActions.word.toNat) (ch : ParityChannelCue read k)
    (m : Fin 1) (percept : PolyPercept iface) :
    ((parityQueryCode two ch).step m).queries (read percept) = k := by
  simp only [parityQueryCode, parityQueryTree, QueryTree.map_queries,
    parityQueryTree_go_queries two ch (read percept) k ch.coord]

theorem parityQueryCode_resourceBounded {iface : PolyInterface} {Idx Val : Type}
    {read : PolyPercept iface → Idx → Val} {k : Nat}
    (two : 2 ≤ iface.maxActions.word.toNat) (ch : ParityChannelCue read k)
    {maxBytes maxEnc maxDec maxMem : Nat} (hEnc : 1 ≤ maxEnc) (hDec : 1 ≤ maxDec) :
    ResourceBoundedPolyAgent ((parityQueryCode two ch).toCostedPolyAgent read)
      ⟨maxBytes, maxEnc, maxDec, maxMem, k⟩ := by
  have hCodec : PolyCodecWithin ((parityQueryCode two ch).toCostedPolyAgent read).agent
      maxBytes maxEnc maxDec maxMem :=
    ⟨Unit, finOneExactCodec, Nat.zero_le maxBytes, hEnc, hDec, Nat.zero_le maxMem, Nat.le_refl 0⟩
  have hWork : WorkWithin ((parityQueryCode two ch).toCostedPolyAgent read) k :=
    ((parityQueryCode two ch).workWithin_iff read k).mpr fun m p =>
      Nat.le_of_eq (parityQueryCode_queries two ch m p)
  exact ⟨hCodec, hWork⟩

theorem parityQueryCode_score {iface : PolyInterface} {Idx Val : Type}
    {read : PolyPercept iface → Idx → Val} {k : Nat}
    (two : 2 ≤ iface.maxActions.word.toNat) (ch : ParityChannelCue read k) (T : Nat) :
    parityStreamScore two ch T ((parityQueryCode two ch).toCostedPolyAgent read).agent =
      T * 2 ^ (k * T) := by
  rw [parityStream_score_eq_sum_hits]
  have hHit : ∀ (t : Fin T) (stream : Fin T → Fin k → Bool),
      parityStepHit two (stream t)
        (PolyKernel.actionAt (parityStreamWorld two ch T stream)
          ((parityQueryCode two ch).toCostedPolyAgent read).agent (0, 0, false) t.val) = true := by
    intro t stream
    have hFst := parityStream_state_fst two ch T stream
      ((parityQueryCode two ch).toCostedPolyAgent read).agent t.val
    have hStLt : (PolyKernel.stateAt (parityStreamWorld two ch T stream)
        ((parityQueryCode two ch).toCostedPolyAgent read).agent (0, 0, false) t.val).1 < T := by
      rw [hFst]
      exact t.isLt
    have hP := parityStreamWorld_percept_lt two ch T stream
      (PolyKernel.stateAt (parityStreamWorld two ch T stream)
        ((parityQueryCode two ch).toCostedPolyAgent read).agent (0, 0, false) t.val) hStLt
    have hFin : (⟨(PolyKernel.stateAt (parityStreamWorld two ch T stream)
        ((parityQueryCode two ch).toCostedPolyAgent read).agent (0, 0, false) t.val).1,
        hStLt⟩ : Fin T) = t := Fin.ext hFst
    unfold PolyKernel.actionAt PolyKernel.perceptAt
    rw [hP, hFin]
    simp only [QueryCode.toCostedPolyAgent, parityQueryCode, parityQueryTree, QueryTree.map_eval,
      parityQueryTree_go_eval two ch _ k ch.coord, ch.readsCoord, perceptWithReward_available,
      ch.availAll, legalizeAction_all, parityStepHit, decide_eq_true_eq]
  have hCard : Fintype.card (Fin T → Fin k → Bool) = 2 ^ (k * T) := by
    simp [Nat.pow_mul]
  simp [hHit, hCard]

theorem queryWorkAgent_parityStream_score_le_half {iface : PolyInterface} {Idx Val : Type}
    {read : PolyPercept iface → Idx → Val} {k : Nat}
    (two : 2 ≤ iface.maxActions.word.toNat) (ch : ParityChannelCue read k) (T : Nat)
    (qa : QueryWorkAgent iface Idx Val read) (hLt : qa.maxWorkPerStep < k) :
    2 * parityStreamScore two ch T qa.toCostedPolyAgent.agent ≤ T * 2 ^ (k * T) := by
  classical
  rw [parityStream_score_eq_sum_hits]
  have hPerTime : ∀ t : Fin T,
      2 * (∑ stream : Fin T → Fin k → Bool,
        if parityStepHit two (stream t)
            (PolyKernel.actionAt (parityStreamWorld two ch T stream)
              qa.toCostedPolyAgent.agent (0, 0, false) t.val)
        then 1 else 0) ≤ 2 ^ (k * T) := by
    intro t
    let hitPred : (Fin T → Fin k → Bool) → Bool := fun stream =>
      parityStepHit two (stream t)
        (PolyKernel.actionAt (parityStreamWorld two ch T stream)
          qa.toCostedPolyAgent.agent (0, 0, false) t.val)
    let rAt : (Fin T → Fin k → Bool) → Binary32 := fun stream =>
      if (PolyKernel.stateAt (parityStreamWorld two ch T stream)
            qa.toCostedPolyAgent.agent (0, 0, false) t.val).2.2
      then ⟨0x3f800000⟩ else .zero
    let pAt : (Fin T → Fin k → Bool) → PolyPercept iface := fun stream =>
      perceptWithReward (ch.cue (stream t)) (rAt stream)
    let visAt : (Fin T → Fin k → Bool) → List Idx := fun stream =>
      (qa.step (PolyKernel.memoryAt (parityStreamWorld two ch T stream)
        qa.toCostedPolyAgent.agent (0, 0, false) t.val)).visited (read (pAt stream))
    have hVisLt : ∀ stream, (visAt stream).length < k := fun stream => by
      rw [QueryTree.visited_length]
      exact Nat.lt_of_le_of_lt (qa.queriesWithin _ (pAt stream)) hLt
    let chooseFree (v : List Idx) (hv : v.length < k) : Fin k :=
      Classical.choose (exists_unvisited_coord ch.coordInjective v hv)
    let freeCoord : (Fin T → Fin k → Bool) → Fin k := fun stream =>
      chooseFree (visAt stream) (hVisLt stream)
    have hFreeNotVis : ∀ stream, ch.coord (freeCoord stream) ∉ visAt stream := fun stream =>
      Classical.choose_spec
        (exists_unvisited_coord ch.coordInjective (visAt stream) (hVisLt stream))
    let partner : (Fin T → Fin k → Bool) → (Fin T → Fin k → Bool) := fun stream i =>
      if i = t then flipCoord (stream t) (freeCoord stream) else stream i
    have hPrefixEq : ∀ stream,
        PolyKernel.loop (parityStreamWorld two ch T (partner stream))
          qa.toCostedPolyAgent.agent (0, 0, false) t.val =
        PolyKernel.loop (parityStreamWorld two ch T stream)
          qa.toCostedPolyAgent.agent (0, 0, false) t.val := by
      intro stream
      apply parityStream_loop_congr
      intro i hi
      have hNe : i ≠ t := fun eq => Nat.lt_irrefl t.val (by rwa [eq] at hi)
      simp [partner, hNe]
    have hMemEq : ∀ stream,
        PolyKernel.memoryAt (parityStreamWorld two ch T (partner stream))
          qa.toCostedPolyAgent.agent (0, 0, false) t.val =
        PolyKernel.memoryAt (parityStreamWorld two ch T stream)
          qa.toCostedPolyAgent.agent (0, 0, false) t.val := fun stream =>
      congrArg Prod.snd (hPrefixEq stream)
    have hRewardEq : ∀ stream, rAt (partner stream) = rAt stream := fun stream =>
      congrArg (fun pair => if pair.1.2.2 then (⟨0x3f800000⟩ : Binary32) else Binary32.zero)
        (hPrefixEq stream)
    have hAgree : ∀ stream idx, idx ∈ visAt stream →
        read (pAt stream) idx = read (pAt (partner stream)) idx := by
      intro stream idx hMem
      dsimp only [pAt]
      rw [hRewardEq stream]
      apply ch.nonLeaking
      intro i hIdx
      have hNe : i ≠ freeCoord stream := by
        intro hEq
        subst hEq
        rw [hIdx] at hMem
        exact hFreeNotVis stream hMem
      simp [partner, flipCoord_ne (stream t) hNe]
    have hTreeEq : ∀ stream,
        (qa.step (PolyKernel.memoryAt (parityStreamWorld two ch T stream)
            qa.toCostedPolyAgent.agent (0, 0, false) t.val)).eval (read (pAt stream)) =
          (qa.step (PolyKernel.memoryAt (parityStreamWorld two ch T stream)
            qa.toCostedPolyAgent.agent (0, 0, false) t.val)).eval (read (pAt (partner stream))) ∧
        visAt stream = visAt (partner stream) := by
      intro stream
      obtain ⟨hEval, hVis, _⟩ := QueryTree.eq_of_agree_visited
        (read (pAt stream)) (read (pAt (partner stream)))
        (qa.step (PolyKernel.memoryAt (parityStreamWorld two ch T stream)
          qa.toCostedPolyAgent.agent (0, 0, false) t.val))
        (hAgree stream)
      refine ⟨hEval, ?_⟩
      change _ = (qa.step (PolyKernel.memoryAt (parityStreamWorld two ch T (partner stream))
        qa.toCostedPolyAgent.agent (0, 0, false) t.val)).visited (read (pAt (partner stream)))
      rw [hMemEq stream]
      exact hVis
    have hChooseFreeCongr : ∀ (v₁ v₂ : List Idx) (h₁ : v₁.length < k) (h₂ : v₂.length < k),
        v₁ = v₂ → chooseFree v₁ h₁ = chooseFree v₂ h₂ := by
      rintro v _ h₁ h₂ rfl
      rfl
    have hFreeEq : ∀ stream, freeCoord (partner stream) = freeCoord stream := fun stream =>
      hChooseFreeCongr (visAt (partner stream)) (visAt stream)
        (hVisLt (partner stream)) (hVisLt stream) (hTreeEq stream).2.symm
    have hInvol : ∀ stream, partner (partner stream) = stream := by
      intro stream
      funext i
      by_cases h : i = t
      · subst h
        simp only [partner, ite_true]
        rw [hFreeEq stream, flipCoord_involutive]
      · dsimp only [partner]
        simp only [h, ite_false]
    have hPerceptAt : ∀ stream,
        PolyKernel.perceptAt (parityStreamWorld two ch T stream)
          qa.toCostedPolyAgent.agent (0, 0, false) t.val = pAt stream := by
      intro stream
      have hFst := parityStream_state_fst two ch T stream qa.toCostedPolyAgent.agent t.val
      have hStLt : (PolyKernel.stateAt (parityStreamWorld two ch T stream)
          qa.toCostedPolyAgent.agent (0, 0, false) t.val).1 < T := by
        rw [hFst]
        exact t.isLt
      have hP := parityStreamWorld_percept_lt two ch T stream
        (PolyKernel.stateAt (parityStreamWorld two ch T stream)
          qa.toCostedPolyAgent.agent (0, 0, false) t.val) hStLt
      have hFin : (⟨(PolyKernel.stateAt (parityStreamWorld two ch T stream)
          qa.toCostedPolyAgent.agent (0, 0, false) t.val).1, hStLt⟩ : Fin T) = t := Fin.ext hFst
      unfold PolyKernel.perceptAt
      rw [hP, hFin]
    have hActionEq : ∀ stream,
        PolyKernel.actionAt (parityStreamWorld two ch T (partner stream))
          qa.toCostedPolyAgent.agent (0, 0, false) t.val =
        PolyKernel.actionAt (parityStreamWorld two ch T stream)
          qa.toCostedPolyAgent.agent (0, 0, false) t.val := by
      intro stream
      unfold PolyKernel.actionAt
      rw [hPerceptAt (partner stream), hPerceptAt stream, hMemEq stream]
      simp only [QueryWorkAgent.toCostedPolyAgent, pAt, perceptWithReward_available,
        ch.availAll, legalizeAction_all]
      exact congrArg Prod.fst (hTreeEq stream).1.symm
    have hHitFlip : ∀ stream, hitPred stream = true → hitPred (partner stream) = false := by
      intro stream hTrue
      let aVal := (PolyKernel.actionAt (parityStreamWorld two ch T stream)
        qa.toCostedPolyAgent.agent (0, 0, false) t.val).val
      have hMatch : aVal = (workBitAct two (boolParity k (stream t))).val :=
        decide_eq_true_eq.mp hTrue
      change decide (
        (PolyKernel.actionAt (parityStreamWorld two ch T (partner stream))
          qa.toCostedPolyAgent.agent (0, 0, false) t.val).val =
        (workBitAct two (boolParity k (partner stream t))).val) = false
      rw [hActionEq stream]
      simp only [partner, ite_true, boolParity_flipCoord k (stream t) (freeCoord stream)]
      change decide (aVal = (workBitAct two (!(boolParity k (stream t)))).val) = false
      rw [hMatch]
      cases boolParity k (stream t) <;> simp [workBitAct]
    let S := Finset.univ.filter (fun s : Fin T → Fin k → Bool => hitPred s = true)
    let M := Finset.univ.filter (fun s : Fin T → Fin k → Bool => hitPred s = false)
    have hSCard : (∑ stream : Fin T → Fin k → Bool, if hitPred stream then 1 else 0) = S.card := by
      simp [S, Finset.sum_boole]
    have hSLeM : S.card ≤ M.card := by
      refine Finset.card_le_card_of_injOn partner ?_ ?_
      · intro s hs
        have hTrue : hitPred s = true := (Finset.mem_filter.mp hs).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hHitFlip s hTrue⟩
      · intro s₁ _ s₂ _ hEq
        have := congrArg partner hEq
        rwa [hInvol s₁, hInvol s₂] at this
    have hSumCard : S.card + M.card = 2 ^ (k * T) := by
      have hNeg : M = Finset.univ.filter (fun s : Fin T → Fin k → Bool => ¬ hitPred s = true) := by
        ext s
        simp [M]
      rw [hNeg, Finset.card_filter_add_card_filter_not]
      simp [Nat.pow_mul]
    change 2 * (∑ stream : Fin T → Fin k → Bool, if hitPred stream then 1 else 0) ≤ 2 ^ (k * T)
    rw [hSCard]
    omega
  calc 2 * (∑ t : Fin T, ∑ stream : Fin T → Fin k → Bool,
        if parityStepHit two (stream t)
            (PolyKernel.actionAt (parityStreamWorld two ch T stream)
              qa.toCostedPolyAgent.agent (0, 0, false) t.val)
        then 1 else 0)
      = ∑ t : Fin T, 2 * (∑ stream : Fin T → Fin k → Bool,
        if parityStepHit two (stream t)
            (PolyKernel.actionAt (parityStreamWorld two ch T stream)
              qa.toCostedPolyAgent.agent (0, 0, false) t.val)
        then 1 else 0) := by rw [Finset.mul_sum]
    _ ≤ ∑ _ : Fin T, 2 ^ (k * T) := Finset.sum_le_sum fun t _ => hPerTime t
    _ = T * 2 ^ (k * T) := by simp

theorem queryWork_parityStream_classResourceGap {iface : PolyInterface} {Idx Val : Type}
    {read : PolyPercept iface → Idx → Val} {k T : Nat} (hk : 1 ≤ k) (hT : 1 ≤ T)
    (two : 2 ≤ iface.maxActions.word.toNat) (ch : ParityChannelCue read k)
    {maxBytes maxEnc maxDec maxMem : Nat} (hEnc : 1 ≤ maxEnc) (hDec : 1 ≤ maxDec) :
    ClassResourceGap (queryWorkClass iface Idx Val read) (parityStreamScore two ch T)
      ⟨maxBytes, maxEnc, maxDec, maxMem, k - 1⟩
      ⟨maxBytes, maxEnc, maxDec, maxMem, k⟩ := by
  refine ⟨⟨le_rfl, le_rfl, le_rfl, le_rfl, Nat.sub_le k 1⟩,
    (parityQueryCode two ch).toCostedPolyAgent read,
    ⟨parityQueryCode_resourceBounded two ch hEnc hDec, parityQueryCode two ch, rfl⟩, ?_⟩
  intro bounded ⟨hRes, code, hEq⟩
  rw [parityQueryCode_score two ch T]
  rw [← hEq] at hRes ⊢
  have hQ : ∀ m p, (code.step m).queries (read p) ≤ k - 1 :=
    (code.workWithin_iff read (k - 1)).mp hRes.2
  have hHalf := queryWorkAgent_parityStream_score_le_half two ch T
    (code.toQueryWorkAgent read (k - 1) hQ) (Nat.sub_lt hk Nat.one_pos)
  have hPos : 0 < T * 2 ^ (k * T) := Nat.mul_pos hT (Nat.pow_pos (by decide))
  change parityStreamScore two ch T (code.toCostedPolyAgent read).agent < T * 2 ^ (k * T)
  have hHalf' :
      2 * parityStreamScore two ch T (code.toCostedPolyAgent read).agent ≤ T * 2 ^ (k * T) := hHalf
  omega

theorem queryWork_parityStream_workDependent {iface : PolyInterface} {Idx Val : Type}
    {read : PolyPercept iface → Idx → Val} {k T : Nat} (hk : 1 ≤ k) (hT : 1 ≤ T)
    (two : 2 ≤ iface.maxActions.word.toNat) (ch : ParityChannelCue read k)
    {maxBytes maxEnc maxDec maxMem : Nat} (hEnc : 1 ≤ maxEnc) (hDec : 1 ≤ maxDec) :
    ∃ target : Nat, WorkDependent
      (fun work => ∀ costed : CostedPolyAgent iface,
        WithinCostedPolyClass (queryWorkClass iface Idx Val read)
          ⟨maxBytes, maxEnc, maxDec, maxMem, work⟩ costed →
        parityStreamScore two ch T costed.agent < target)
      (k - 1) k :=
  (queryWork_parityStream_classResourceGap hk hT two ch hEnc hDec).workDependent Nat.lt_irrefl

def parityIface (k : Nat) : PolyInterface where
  maxActions := ⟨2, by decide⟩
  maxTokens := 0
  maxScalars := k
  signalCount := 0

theorem parityIface_two (k : Nat) : 2 ≤ (parityIface k).maxActions.word.toNat := by
  dsimp only [parityIface]
  decide

theorem queryWork_scalarMask_parity_family (k T : Nat) (hk : 1 ≤ k) (hT : 1 ≤ T)
    (maxBytes maxEnc maxDec maxMem : Nat) (hEnc : 1 ≤ maxEnc) (hDec : 1 ≤ maxDec) :
    ClassResourceGap
      (queryWorkClass (parityIface k) (Fin k) Bool (scalarMaskProbe (parityIface k)))
      (parityStreamScore (two := parityIface_two k)
        (scalarMaskParityCue (iface := parityIface k) (Nat.le_refl k)) T)
      ⟨maxBytes, maxEnc, maxDec, maxMem, k - 1⟩
      ⟨maxBytes, maxEnc, maxDec, maxMem, k⟩ ∧
    ∃ target : Nat, WorkDependent
      (fun work => ∀ costed : CostedPolyAgent (parityIface k),
        WithinCostedPolyClass
          (queryWorkClass (parityIface k) (Fin k) Bool (scalarMaskProbe (parityIface k)))
          ⟨maxBytes, maxEnc, maxDec, maxMem, work⟩ costed →
        parityStreamScore (two := parityIface_two k)
          (scalarMaskParityCue (iface := parityIface k) (Nat.le_refl k)) T costed.agent < target)
      (k - 1) k := by
  have hGap := queryWork_parityStream_classResourceGap hk hT
    (two := parityIface_two k)
    (scalarMaskParityCue (iface := parityIface k) (Nat.le_refl k))
    (maxBytes := maxBytes) (maxMem := maxMem) hEnc hDec
  exact ⟨hGap, hGap.workDependent Nat.lt_irrefl⟩

def unchargedOpParityAgent {iface : PolyInterface} {Idx Val : Type}
    {read : PolyPercept iface → Idx → Val} {k : Nat}
    (two : 2 ≤ iface.maxActions.word.toNat) (ch : ParityChannelCue read k) :
    CostedPolyAgent iface where
  agent :=
    { Memory := Unit
      initial := ()
      act _ percept :=
        (legalizeAction percept.available
          (workBitAct two (boolParity k (fun i => ch.decodeVal (read percept (ch.coord i))))), ())
      legal _ percept := legalizeAction_legal percept.available _ }
  costSite := Unit
  stepCosted _ percept :=
    CostedWith.op ()
      (legalizeAction percept.available
        (workBitAct two (boolParity k (fun i => ch.decodeVal (read percept (ch.coord i))))), ())
  stepMatches _ _ := CostedWith.op_val () _

theorem unchargedOpParityAgent_resourceBounded {iface : PolyInterface} {Idx Val : Type}
    {read : PolyPercept iface → Idx → Val} {k : Nat}
    (two : 2 ≤ iface.maxActions.word.toNat) (ch : ParityChannelCue read k)
    {maxBytes maxEnc maxDec maxMem : Nat} (hEnc : 1 ≤ maxEnc) (hDec : 1 ≤ maxDec) :
    ResourceBoundedPolyAgent (unchargedOpParityAgent two ch)
      ⟨maxBytes, maxEnc, maxDec, maxMem, 1⟩ :=
  ⟨⟨Unit, zeroByteExactCodec, Nat.zero_le maxBytes, hEnc, hDec, Nat.zero_le maxMem, Nat.le_refl 0⟩,
    fun _ _ => CostedWith.op_within () _ (fun _ => 1)⟩

theorem unchargedOpParityAgent_score {iface : PolyInterface} {Idx Val : Type}
    {read : PolyPercept iface → Idx → Val} {k : Nat}
    (two : 2 ≤ iface.maxActions.word.toNat) (ch : ParityChannelCue read k) (T : Nat) :
    parityStreamScore two ch T (unchargedOpParityAgent two ch).agent = T * 2 ^ (k * T) := by
  rw [parityStream_score_eq_sum_hits]
  have hHit : ∀ (t : Fin T) (stream : Fin T → Fin k → Bool),
      parityStepHit two (stream t)
        (PolyKernel.actionAt (parityStreamWorld two ch T stream)
          (unchargedOpParityAgent two ch).agent (0, 0, false) t.val) = true := by
    intro t stream
    have hFst := parityStream_state_fst two ch T stream
      (unchargedOpParityAgent two ch).agent t.val
    have hStLt : (PolyKernel.stateAt (parityStreamWorld two ch T stream)
        (unchargedOpParityAgent two ch).agent (0, 0, false) t.val).1 < T := by
      rw [hFst]
      exact t.isLt
    have hP := parityStreamWorld_percept_lt two ch T stream
      (PolyKernel.stateAt (parityStreamWorld two ch T stream)
        (unchargedOpParityAgent two ch).agent (0, 0, false) t.val) hStLt
    have hFin : (⟨(PolyKernel.stateAt (parityStreamWorld two ch T stream)
        (unchargedOpParityAgent two ch).agent (0, 0, false) t.val).1,
        hStLt⟩ : Fin T) = t := Fin.ext hFst
    unfold PolyKernel.actionAt PolyKernel.perceptAt
    rw [hP, hFin]
    simp only [unchargedOpParityAgent, ch.readsCoord, perceptWithReward_available,
      ch.availAll, legalizeAction_all, parityStepHit, decide_eq_true_eq]
  have hCard : Fintype.card (Fin T → Fin k → Bool) = 2 ^ (k * T) := by
    simp [Nat.pow_mul]
  simp [hHit, hCard]

theorem parityStreamScore_le_full {iface : PolyInterface} {Idx Val : Type}
    {read : PolyPercept iface → Idx → Val} {k : Nat}
    (two : 2 ≤ iface.maxActions.word.toNat) (ch : ParityChannelCue read k) (T : Nat)
    (agent : PolyAgent iface) :
    parityStreamScore two ch T agent ≤ T * 2 ^ (k * T) := by
  rw [parityStream_score_eq_sum_hits]
  have hCard : Fintype.card (Fin T → Fin k → Bool) = 2 ^ (k * T) := by
    simp [Nat.pow_mul]
  calc ∑ t : Fin T, ∑ stream : Fin T → Fin k → Bool,
        (if parityStepHit two (stream t)
            (PolyKernel.actionAt (parityStreamWorld two ch T stream) agent (0, 0, false) t.val)
          then 1 else 0)
      ≤ ∑ _ : Fin T, ∑ _ : Fin T → Fin k → Bool, 1 := by
        refine Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => ?_
        split <;> decide
    _ = T * 2 ^ (k * T) := by simp [hCard]

theorem unchargedOp_no_classResourceGap {iface : PolyInterface} {Idx Val : Type}
    {read : PolyPercept iface → Idx → Val} {k T : Nat}
    (two : 2 ≤ iface.maxActions.word.toNat) (ch : ParityChannelCue read k)
    (arch : CostedPolyClass iface)
    (hAdmit : ∃ code : arch.Code, arch.decode code = unchargedOpParityAgent two ch)
    {maxBytes maxEnc maxDec maxMem looseWork : Nat} (hEnc : 1 ≤ maxEnc) (hDec : 1 ≤ maxDec) :
    ¬ ClassResourceGap arch (parityStreamScore two ch T)
      ⟨maxBytes, maxEnc, maxDec, maxMem, 1⟩
      ⟨maxBytes, maxEnc, maxDec, maxMem, looseWork⟩ := by
  intro gap
  obtain ⟨costed, _, hBetter⟩ := gap.strictlyBetter
  have hLt := hBetter (unchargedOpParityAgent two ch)
    ⟨unchargedOpParityAgent_resourceBounded two ch hEnc hDec, hAdmit⟩
  rw [unchargedOpParityAgent_score two ch T] at hLt
  have hMax := parityStreamScore_le_full two ch T costed.agent
  omega

def unchargedPureParityAgent {iface : PolyInterface} {Idx Val : Type}
    {read : PolyPercept iface → Idx → Val} {k : Nat}
    (two : 2 ≤ iface.maxActions.word.toNat) (ch : ParityChannelCue read k) :
    CostedPolyAgent iface where
  agent :=
    { Memory := Unit
      initial := ()
      act _ percept :=
        (legalizeAction percept.available
          (workBitAct two (boolParity k (fun i => ch.decodeVal (read percept (ch.coord i))))), ())
      legal _ percept := legalizeAction_legal percept.available _ }
  costSite := Unit
  stepCosted _ percept :=
    CostedWith.pure
      (legalizeAction percept.available
        (workBitAct two (boolParity k (fun i => ch.decodeVal (read percept (ch.coord i))))), ())
  stepMatches _ _ := CostedWith.pure_val _

theorem unchargedPureParityAgent_resourceBounded {iface : PolyInterface} {Idx Val : Type}
    {read : PolyPercept iface → Idx → Val} {k : Nat}
    (two : 2 ≤ iface.maxActions.word.toNat) (ch : ParityChannelCue read k)
    {maxBytes maxEnc maxDec maxMem : Nat} (hEnc : 1 ≤ maxEnc) (hDec : 1 ≤ maxDec) :
    ResourceBoundedPolyAgent (unchargedPureParityAgent two ch)
      ⟨maxBytes, maxEnc, maxDec, maxMem, 0⟩ :=
  ⟨⟨Unit, zeroByteExactCodec, Nat.zero_le maxBytes, hEnc, hDec, Nat.zero_le maxMem, Nat.le_refl 0⟩,
    fun _ _ => CostedWith.pure_within _ (fun _ => 1)⟩

theorem unchargedPureParityAgent_score {iface : PolyInterface} {Idx Val : Type}
    {read : PolyPercept iface → Idx → Val} {k : Nat}
    (two : 2 ≤ iface.maxActions.word.toNat) (ch : ParityChannelCue read k) (T : Nat) :
    parityStreamScore two ch T (unchargedPureParityAgent two ch).agent = T * 2 ^ (k * T) := by
  have hSame : (unchargedPureParityAgent two ch).agent =
      (unchargedOpParityAgent two ch).agent := rfl
  rw [hSame]
  exact unchargedOpParityAgent_score two ch T

theorem unchargedPure_no_classResourceGap {iface : PolyInterface} {Idx Val : Type}
    {read : PolyPercept iface → Idx → Val} {k T : Nat}
    (two : 2 ≤ iface.maxActions.word.toNat) (ch : ParityChannelCue read k)
    (arch : CostedPolyClass iface)
    (hAdmit : ∃ code : arch.Code, arch.decode code = unchargedPureParityAgent two ch)
    {maxBytes maxEnc maxDec maxMem looseWork : Nat} (hEnc : 1 ≤ maxEnc) (hDec : 1 ≤ maxDec) :
    ¬ ClassResourceGap arch (parityStreamScore two ch T)
      ⟨maxBytes, maxEnc, maxDec, maxMem, 0⟩
      ⟨maxBytes, maxEnc, maxDec, maxMem, looseWork⟩ := by
  intro gap
  obtain ⟨costed, _, hBetter⟩ := gap.strictlyBetter
  have hLt := hBetter (unchargedPureParityAgent two ch)
    ⟨unchargedPureParityAgent_resourceBounded two ch hEnc hDec, hAdmit⟩
  rw [unchargedPureParityAgent_score two ch T] at hLt
  have hMax := parityStreamScore_le_full two ch T costed.agent
  omega

theorem queryWork_vs_uncharged_separation {iface : PolyInterface} {Idx Val : Type}
    {read : PolyPercept iface → Idx → Val} {k T : Nat} (hk : 2 ≤ k) (hT : 1 ≤ T)
    (two : 2 ≤ iface.maxActions.word.toNat) (ch : ParityChannelCue read k)
    (unchargedArch : CostedPolyClass iface)
    (hAdmit : ∃ code : unchargedArch.Code,
      unchargedArch.decode code = unchargedOpParityAgent two ch)
    {maxBytes maxEnc maxDec maxMem : Nat} (hEnc : 1 ≤ maxEnc) (hDec : 1 ≤ maxDec) :
    ClassResourceGap (queryWorkClass iface Idx Val read) (parityStreamScore two ch T)
      ⟨maxBytes, maxEnc, maxDec, maxMem, 1⟩
      ⟨maxBytes, maxEnc, maxDec, maxMem, k⟩ ∧
    ¬ ClassResourceGap unchargedArch (parityStreamScore two ch T)
      ⟨maxBytes, maxEnc, maxDec, maxMem, 1⟩
      ⟨maxBytes, maxEnc, maxDec, maxMem, k⟩ := by
  refine ⟨?_, unchargedOp_no_classResourceGap two ch unchargedArch hAdmit hEnc hDec⟩
  refine ⟨⟨le_rfl, le_rfl, le_rfl, le_rfl, Nat.le_trans (by decide : 1 ≤ 2) hk⟩,
    (parityQueryCode two ch).toCostedPolyAgent read,
    ⟨parityQueryCode_resourceBounded two ch hEnc hDec, parityQueryCode two ch, rfl⟩, ?_⟩
  intro bounded ⟨hRes, code, hEq⟩
  rw [parityQueryCode_score two ch T]
  rw [← hEq] at hRes ⊢
  have hQ : ∀ m p, (code.step m).queries (read p) ≤ 1 :=
    (code.workWithin_iff read 1).mp hRes.2
  have hHalf := queryWorkAgent_parityStream_score_le_half
    two ch T (code.toQueryWorkAgent read 1 hQ) (Nat.lt_of_lt_of_le (by decide : 1 < 2) hk)
  have hPos : 0 < T * 2 ^ (k * T) := Nat.mul_pos hT (Nat.pow_pos (by decide))
  change parityStreamScore two ch T (code.toCostedPolyAgent read).agent < T * 2 ^ (k * T)
  have hHalf' :
      2 * parityStreamScore two ch T (code.toCostedPolyAgent read).agent ≤ T * 2 ^ (k * T) := hHalf
  omega

def padBytes (width : Nat) (bytes : List UInt8) : List UInt8 :=
  bytes ++ List.replicate (width - bytes.length) 0

theorem padBytes_length {width : Nat} {bytes : List UInt8} (hLe : bytes.length ≤ width) :
    (padBytes width bytes).length = width := by
  simp only [padBytes, List.length_append, List.length_replicate]
  omega

def bytesToNat : List UInt8 → Nat
  | [] => 0
  | b :: rest => b.toNat + 256 * bytesToNat rest

theorem bytesToNat_lt : ∀ bytes : List UInt8, bytesToNat bytes < 256 ^ bytes.length
  | [] => by decide
  | b :: rest => by
    have hb : b.toNat < 256 := b.toBitVec.isLt
    have ih := bytesToNat_lt rest
    simp only [bytesToNat, List.length_cons, Nat.pow_succ]
    omega

theorem bytesToNat_injective_of_length_eq : ∀ {xs ys : List UInt8},
    xs.length = ys.length → bytesToNat xs = bytesToNat ys → xs = ys
  | [], [], _, _ => rfl
  | [], _ :: _, hLen, _ => by simp at hLen
  | _ :: _, [], hLen, _ => by simp at hLen
  | a :: xs, b :: ys, hLen, hEq => by
    have ha : a.toNat < 256 := a.toBitVec.isLt
    have hb : b.toNat < 256 := b.toBitVec.isLt
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hLen
    unfold bytesToNat at hEq
    have hHeadNat : a.toNat = b.toNat := by omega
    have hTailEq : bytesToNat xs = bytesToNat ys := by omega
    have hHead : a = b := by
      rw [← UInt8.ofBitVec_toBitVec a, ← UInt8.ofBitVec_toBitVec b,
        BitVec.eq_of_toNat_eq hHeadNat]
    rw [hHead, bytesToNat_injective_of_length_eq hLen hTailEq]

theorem two_pow_eight_mul (n : Nat) : 2 ^ (8 * n) = 256 ^ n := by
  rw [Nat.pow_mul]

theorem format_lawful_padBytes_injective {α : Type} {format : Format α}
    (hLawful : format.Lawful) (maxBytes : Nat) :
    Function.Injective (fun x => padBytes maxBytes (format.encode x)) := by
  intro x y hEq
  have hDec : format.decode (padBytes maxBytes (format.encode x)) =
      format.decode (padBytes maxBytes (format.encode y)) := congrArg format.decode hEq
  unfold padBytes at hDec
  rw [hLawful x _, hLawful y _] at hDec
  exact congrArg Prod.fst (Option.some.inj hDec)

theorem format_lawful_embed_exactBytes {α : Type} {format : Format α}
    (hLawful : format.Lawful) {maxBytes : Nat}
    (hBounded : ∀ x, (format.encode x).length ≤ maxBytes) :
    Nonempty (α ↪ Fin (2 ^ (8 * maxBytes))) := by
  refine ⟨⟨fun x => ⟨bytesToNat (padBytes maxBytes (format.encode x)), ?_⟩, ?_⟩⟩
  · rw [two_pow_eight_mul]
    have hLen : (padBytes maxBytes (format.encode x)).length = maxBytes :=
      padBytes_length (hBounded x)
    simpa [hLen] using bytesToNat_lt (padBytes maxBytes (format.encode x))
  · intro x y hEq
    have hNat : bytesToNat (padBytes maxBytes (format.encode x)) =
        bytesToNat (padBytes maxBytes (format.encode y)) := congrArg Fin.val hEq
    have hLen : (padBytes maxBytes (format.encode x)).length =
        (padBytes maxBytes (format.encode y)).length := by
      rw [padBytes_length (hBounded x), padBytes_length (hBounded y)]
    exact format_lawful_padBytes_injective hLawful maxBytes
      (bytesToNat_injective_of_length_eq hLen hNat)

theorem polyCodecWithin_memoryBitsWithin_tight {iface : PolyInterface} {agent : PolyAgent iface}
    {maxBytes maxEncodeWork maxDecodeWork maxMemoryBytes : Nat}
    (hCodec : PolyCodecWithin agent maxBytes maxEncodeWork maxDecodeWork maxMemoryBytes) :
    MemoryBitsWithin agent (8 * maxBytes) := by
  rcases hCodec with ⟨_, codec, hBytes, _, _, _, _⟩
  exact format_lawful_embed_exactBytes codec.exact.lawful
    (fun m => Nat.le_trans (codec.encodedBounded m) hBytes)

theorem polyCodecWithin_toKernel_memoryWithin_tight {fixed : Features.Interface}
    {agent : PolyAgent (PolyInterface.ofFixed fixed)}
    {maxBytes maxEncodeWork maxDecodeWork maxMemoryBytes : Nat}
    (hCodec : PolyCodecWithin agent maxBytes maxEncodeWork maxDecodeWork maxMemoryBytes) :
    Kernel.MemoryWithin agent.toKernel (8 * maxBytes) :=
  polyCodecWithin_memoryBitsWithin_tight hCodec

theorem ResourceBoundedPolyAgent.memoryBitsWithin_tight {iface : PolyInterface}
    {costed : CostedPolyAgent iface} {budget : PolyResourceBudget}
    (hBound : ResourceBoundedPolyAgent costed budget) :
    MemoryBitsWithin costed.agent (8 * budget.maxBytes) :=
  polyCodecWithin_memoryBitsWithin_tight hBound.1

def ExactCodec.mapEquiv {α β σ : Type} (codec : ExactCodec α σ) (e : α ≃ β) :
    ExactCodec β σ where
  format := codec.format.map e e.symm
  exact := Format.map_exact codec.exact e.apply_symm_apply e.symm_apply_apply
  budget := codec.budget
  encodedBounded b := codec.encodedBounded (e.symm b)
  encodeCosted b := codec.encodeCosted (e.symm b)
  decodeCosted bytes :=
    codec.decodeCosted bytes >>= fun res =>
      CostedWith.pure (res.bind fun p => some (e p.1, p.2))
  encodeMatches b := codec.encodeMatches (e.symm b)
  decodeMatches bytes := by
    rw [CostedWith.bind_val, CostedWith.pure_val, codec.decodeMatches bytes]
    rfl
  encodeWork := codec.encodeWork
  decodeWork := codec.decodeWork
  encodeWithin κ b := codec.encodeWithin κ (e.symm b)
  decodeWithin κ bytes := by
    refine (CostedWith.bind_within (codec.decodeWithin κ bytes) ?_).mono
      (Nat.le_of_eq (Nat.add_zero _))
    exact CostedWith.pure_within _ κ
  encodeUnitBound := codec.encodeUnitBound
  decodeUnitBound := codec.decodeUnitBound

def finExactCodec (width count : Nat) (hFits : count ≤ 256 ^ width) :
    ExactCodec (Fin count) Unit where
  format := Format.fin width count
  exact := Format.fin_exact width count hFits
  budget :=
    { maxBytes := width
      encodeWorkBound := width + 1
      decodeWorkBound := width + 1
      memoryBoundBytes := width }
  encodedBounded _ := Nat.le_of_eq (Codec.wordCodec_length width _)
  encodeCosted x := repeatCharge width () (CostedWith.op () ((Format.fin width count).encode x))
  decodeCosted bytes :=
    repeatCharge width () (CostedWith.op () ((Format.fin width count).decode bytes))
  encodeMatches x := (repeatCharge_val width () _).trans (CostedWith.op_val () _)
  decodeMatches bytes := (repeatCharge_val width () _).trans (CostedWith.op_val () _)
  encodeWork κ := width * κ () + κ ()
  decodeWork κ := width * κ () + κ ()
  encodeWithin κ x := repeatCharge_op_within width () ((Format.fin width count).encode x) κ
  decodeWithin κ bytes := repeatCharge_op_within width () ((Format.fin width count).decode bytes) κ
  encodeUnitBound := by simp
  decodeUnitBound := by simp

theorem finExactCodec_length (width count : Nat) (hFits : count ≤ 256 ^ width)
    (x : Fin count) : ((finExactCodec width count hFits).format.encode x).length = width :=
  Codec.wordCodec_length width _

private theorem exists_exactEquiv_of_exactCodec {α σ : Type}
    (init : α) (codec : ExactCodec α σ) :
    ∃ memStates : Nat,
      Nonempty (α ≃ Fin (memStates + 1)) ∧
      memStates + 1 ≤ 256 ^ codec.budget.maxBytes := by
  classical
  obtain ⟨embed⟩ := format_lawful_embed_exactBytes codec.exact.lawful codec.encodedBounded
  let : Fintype α := Fintype.ofInjective embed embed.injective
  have hPos : 0 < Fintype.card α := @Fintype.card_pos α _ ⟨init⟩
  let memStates : Nat := Fintype.card α - 1
  have hSize : memStates + 1 = Fintype.card α := by omega
  have hCardLe : Fintype.card α ≤ 256 ^ codec.budget.maxBytes := by
    have hLe := Fintype.card_le_of_injective embed embed.injective
    simpa [Fintype.card_fin, two_pow_eight_mul] using hLe
  let e : α ≃ Fin (memStates + 1) :=
    (Fintype.equivFin α).trans (finCongr hSize.symm)
  exact ⟨memStates, ⟨e⟩, by omega⟩

theorem QueryWorkAgent.exists_queryCode_bisim_same_budget {iface : PolyInterface}
    {Idx Val : Type} {read : PolyPercept iface → Idx → Val}
    (qa : QueryWorkAgent iface Idx Val read)
    {maxBytes maxEnc maxDec maxMem : Nat}
    (hCodec : PolyCodecWithin qa.toCostedPolyAgent.agent maxBytes maxEnc maxDec maxMem) :
    ∃ code : QueryCode iface Idx Val,
      code.memStates + 1 ≤ 2 ^ (8 * maxBytes) ∧
      PolyCodecWithin (code.toCostedPolyAgent read).agent maxBytes maxEnc maxDec maxMem ∧
      (∀ memory percept, (code.step memory).queries (read percept) ≤ qa.maxWorkPerStep) ∧
      WorkWithin (code.toCostedPolyAgent read) qa.maxWorkPerStep ∧
      WithinCostedPolyClass (queryWorkClass iface Idx Val read)
        ⟨maxBytes, maxEnc, maxDec, maxMem, qa.maxWorkPerStep⟩ (code.toCostedPolyAgent read) ∧
      ∀ (world : PolyWorld iface) (start : world.State) (time : Nat),
        PolyKernel.stateAt world (code.toCostedPolyAgent read).agent start time =
          PolyKernel.stateAt world qa.toCostedPolyAgent.agent start time ∧
        PolyKernel.actionAt world (code.toCostedPolyAgent read).agent start time =
          PolyKernel.actionAt world qa.toCostedPolyAgent.agent start time := by
  rcases hCodec with ⟨σ, codec, hB, hE, hD, hM, hBM⟩
  obtain ⟨memStates, ⟨e⟩, hCardLe⟩ := exists_exactEquiv_of_exactCodec qa.initial codec
  let code : QueryCode iface Idx Val :=
    { memStates := memStates
      initial := e qa.initial
      step s := (qa.step (e.symm s)).map (fun res => (res.1, e res.2)) }
  have hSizeBound : code.memStates + 1 ≤ 2 ^ (8 * maxBytes) := by
    rw [two_pow_eight_mul]
    exact Nat.le_trans hCardLe (Nat.pow_le_pow_right (by decide) hB)
  have hCodeCodec : PolyCodecWithin (code.toCostedPolyAgent read).agent
      maxBytes maxEnc maxDec maxMem :=
    ⟨σ, ExactCodec.mapEquiv codec e, hB, hE, hD, hM, hBM⟩
  have hQ : ∀ s percept, (code.step s).queries (read percept) ≤ qa.maxWorkPerStep := by
    intro s percept
    change ((qa.step (e.symm s)).map _).queries (read percept) ≤ qa.maxWorkPerStep
    rw [QueryTree.map_queries]
    exact qa.queriesWithin (e.symm s) percept
  have hWork : WorkWithin (code.toCostedPolyAgent read) qa.maxWorkPerStep :=
    (code.workWithin_iff read qa.maxWorkPerStep).mpr hQ
  have hStepEq : ∀ m percept,
      (code.step (e m)).eval (read percept) =
        (((qa.step m).eval (read percept)).1, e ((qa.step m).eval (read percept)).2) := by
    intro m percept
    change ((qa.step (e.symm (e m))).map _).eval (read percept) = _
    rw [e.symm_apply_apply, QueryTree.map_eval]
  have hLoop : ∀ (world : PolyWorld iface) (start : world.State) (time : Nat),
      PolyKernel.loop world (code.toCostedPolyAgent read).agent start time =
        ((PolyKernel.loop world qa.toCostedPolyAgent.agent start time).1,
          e (PolyKernel.loop world qa.toCostedPolyAgent.agent start time).2) := by
    intro world start time
    induction time with
    | zero => rfl
    | succ time ih =>
      change PolyKernel.interact world (code.toCostedPolyAgent read).agent
          (PolyKernel.loop world (code.toCostedPolyAgent read).agent start time) =
        ((PolyKernel.interact world qa.toCostedPolyAgent.agent
            (PolyKernel.loop world qa.toCostedPolyAgent.agent start time)).1,
          e (PolyKernel.interact world qa.toCostedPolyAgent.agent
            (PolyKernel.loop world qa.toCostedPolyAgent.agent start time)).2)
      rw [ih]
      generalize PolyKernel.loop world qa.toCostedPolyAgent.agent start time = pair
      simp only [PolyKernel.interact, QueryCode.toCostedPolyAgent,
        QueryWorkAgent.toCostedPolyAgent]
      rw [hStepEq pair.2 (world.percept pair.1)]
  refine ⟨code, hSizeBound, hCodeCodec, hQ, hWork, ⟨⟨hCodeCodec, hWork⟩, code, rfl⟩,
    fun world start time => ?_⟩
  have hL := hLoop world start time
  constructor
  · exact congrArg Prod.fst hL
  · unfold PolyKernel.actionAt PolyKernel.memoryAt PolyKernel.perceptAt PolyKernel.stateAt
    rw [hL]
    simp only [QueryCode.toCostedPolyAgent, QueryWorkAgent.toCostedPolyAgent, hStepEq _ _]

theorem QueryWorkAgent.exists_queryCode_bisim_fixedWidth {iface : PolyInterface}
    {Idx Val : Type} {read : PolyPercept iface → Idx → Val}
    (qa : QueryWorkAgent iface Idx Val read)
    {maxBytes maxEnc maxDec maxMem : Nat}
    (hCodec : PolyCodecWithin qa.toCostedPolyAgent.agent maxBytes maxEnc maxDec maxMem) :
    ∃ (width : Nat) (code : QueryCode iface Idx Val) (hFits : code.memStates + 1 ≤ 256 ^ width),
      width ≤ maxBytes ∧
      width ≤ maxMem ∧
      (∀ s, ((finExactCodec width (code.memStates + 1) hFits).format.encode s).length = width) ∧
      PolyCodecWithin (code.toCostedPolyAgent read).agent
        maxBytes (max maxEnc (width + 1)) (max maxDec (width + 1)) maxMem ∧
      WorkWithin (code.toCostedPolyAgent read) qa.maxWorkPerStep ∧
      ∀ (world : PolyWorld iface) (start : world.State) (time : Nat),
        PolyKernel.stateAt world (code.toCostedPolyAgent read).agent start time =
          PolyKernel.stateAt world qa.toCostedPolyAgent.agent start time ∧
        PolyKernel.actionAt world (code.toCostedPolyAgent read).agent start time =
          PolyKernel.actionAt world qa.toCostedPolyAgent.agent start time := by
  rcases hCodec with ⟨σ, codec, hB, _, _, hM, hBM⟩
  obtain ⟨memStates, ⟨e⟩, hCardLe⟩ := exists_exactEquiv_of_exactCodec qa.initial codec
  let width := codec.budget.maxBytes
  let code : QueryCode iface Idx Val :=
    { memStates := memStates
      initial := e qa.initial
      step s := (qa.step (e.symm s)).map (fun res => (res.1, e res.2)) }
  have hFits : code.memStates + 1 ≤ 256 ^ width := hCardLe
  have hCodeCodec : PolyCodecWithin (code.toCostedPolyAgent read).agent
      maxBytes (max maxEnc (width + 1)) (max maxDec (width + 1)) maxMem :=
    ⟨Unit, finExactCodec width (code.memStates + 1) hFits,
      hB, Nat.le_max_right _ _, Nat.le_max_right _ _, Nat.le_trans hBM hM, le_rfl⟩
  have hQ : ∀ s percept, (code.step s).queries (read percept) ≤ qa.maxWorkPerStep := by
    intro s percept
    change ((qa.step (e.symm s)).map _).queries (read percept) ≤ qa.maxWorkPerStep
    rw [QueryTree.map_queries]
    exact qa.queriesWithin (e.symm s) percept
  have hWork : WorkWithin (code.toCostedPolyAgent read) qa.maxWorkPerStep :=
    (code.workWithin_iff read qa.maxWorkPerStep).mpr hQ
  have hStepEq : ∀ m percept,
      (code.step (e m)).eval (read percept) =
        (((qa.step m).eval (read percept)).1, e ((qa.step m).eval (read percept)).2) := by
    intro m percept
    change ((qa.step (e.symm (e m))).map _).eval (read percept) = _
    rw [e.symm_apply_apply, QueryTree.map_eval]
  have hLoop : ∀ (world : PolyWorld iface) (start : world.State) (time : Nat),
      PolyKernel.loop world (code.toCostedPolyAgent read).agent start time =
        ((PolyKernel.loop world qa.toCostedPolyAgent.agent start time).1,
          e (PolyKernel.loop world qa.toCostedPolyAgent.agent start time).2) := by
    intro world start time
    induction time with
    | zero => rfl
    | succ time ih =>
      change PolyKernel.interact world (code.toCostedPolyAgent read).agent
          (PolyKernel.loop world (code.toCostedPolyAgent read).agent start time) =
        ((PolyKernel.interact world qa.toCostedPolyAgent.agent
            (PolyKernel.loop world qa.toCostedPolyAgent.agent start time)).1,
          e (PolyKernel.interact world qa.toCostedPolyAgent.agent
            (PolyKernel.loop world qa.toCostedPolyAgent.agent start time)).2)
      rw [ih]
      generalize PolyKernel.loop world qa.toCostedPolyAgent.agent start time = pair
      simp only [PolyKernel.interact, QueryCode.toCostedPolyAgent,
        QueryWorkAgent.toCostedPolyAgent]
      rw [hStepEq pair.2 (world.percept pair.1)]
  refine ⟨width, code, hFits, hB, Nat.le_trans hBM hM,
    finExactCodec_length width (code.memStates + 1) hFits,
    hCodeCodec, hWork, fun world start time => ?_⟩
  have hL := hLoop world start time
  constructor
  · exact congrArg Prod.fst hL
  · unfold PolyKernel.actionAt PolyKernel.memoryAt PolyKernel.perceptAt PolyKernel.stateAt
    rw [hL]
    simp only [QueryCode.toCostedPolyAgent, QueryWorkAgent.toCostedPolyAgent, hStepEq _ _]

def rawVarLenEncode (maxBytes : Nat) (x : Fin (256 ^ maxBytes + 1)) : List UInt8 :=
  if x.val < 256 ^ maxBytes then encodeNat maxBytes x.val else []

theorem rawVarLenEncode_length_le (maxBytes : Nat) (x : Fin (256 ^ maxBytes + 1)) :
    (rawVarLenEncode maxBytes x).length ≤ maxBytes := by
  unfold rawVarLenEncode
  split
  · exact Nat.le_of_eq (Codec.encodeNat_length maxBytes x.val)
  · exact Nat.zero_le maxBytes

theorem rawVarLenEncode_injective {maxBytes : Nat} (hPos : 1 ≤ maxBytes) :
    Function.Injective (rawVarLenEncode maxBytes) := by
  intro x y hEq
  unfold rawVarLenEncode at hEq
  split at hEq <;> rename_i hx
  · split at hEq <;> rename_i hy
    · have hDec : decodeNat maxBytes (encodeNat maxBytes x.val ++ []) =
          decodeNat maxBytes (encodeNat maxBytes y.val ++ []) := by
        rw [hEq]
      rw [nat_roundtrip maxBytes x.val hx [], nat_roundtrip maxBytes y.val hy []] at hDec
      exact Fin.ext (congrArg Prod.fst (Option.some.inj hDec))
    · have hLen : (encodeNat maxBytes x.val).length = 0 := by rw [hEq]; rfl
      rw [Codec.encodeNat_length] at hLen
      omega
  · split at hEq <;> rename_i hy
    · have hLen : (encodeNat maxBytes y.val).length = 0 := by rw [← hEq]; rfl
      rw [Codec.encodeNat_length] at hLen
      omega
    · exact Fin.ext (by omega)

theorem rawVarLen_no_sameWidth_embed (maxBytes : Nat) :
    ¬ Nonempty (Fin (256 ^ maxBytes + 1) ↪ Fin (2 ^ (8 * maxBytes))) := by
  rintro ⟨embed⟩
  have hLe := Fintype.card_le_of_injective embed embed.injective
  simp only [Fintype.card_fin, two_pow_eight_mul] at hLe
  omega

theorem rawVarLen_no_prefixFree_format (maxBytes : Nat)
    (format : Format (Fin (256 ^ maxBytes + 1)))
    (hBounded : ∀ x, (format.encode x).length ≤ maxBytes) :
    ¬ format.Lawful :=
  fun hLawful =>
    rawVarLen_no_sameWidth_embed maxBytes (format_lawful_embed_exactBytes hLawful hBounded)

theorem rawVarLen_encodeBytesTag_embed_plusOne {maxBytes : Nat} (hPos : 1 ≤ maxBytes) :
    Nonempty (Fin (256 ^ maxBytes + 1) ↪ Fin (2 ^ (8 * (maxBytes + 1)))) := by
  refine ⟨⟨fun x => ⟨encodeBytesTag (rawVarLenEncode maxBytes x), ?_⟩, ?_⟩⟩
  · have hLt := encodeBytesTag_lt (rawVarLenEncode maxBytes x)
    have hLen := rawVarLenEncode_length_le maxBytes x
    have hMono :
        2 ^ (8 * ((rawVarLenEncode maxBytes x).length + 1)) ≤ 2 ^ (8 * (maxBytes + 1)) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    exact Nat.lt_of_lt_of_le hLt hMono
  · intro x y hEq
    exact rawVarLenEncode_injective hPos (encodeBytesTag_injective (congrArg Fin.val hEq))

theorem varLenByteLists_exceed_sameWidth {maxBytes : Nat} (hPos : 1 ≤ maxBytes) :
    ¬ Nonempty ({ bs : List UInt8 // bs.length ≤ maxBytes } ↪ Fin (2 ^ (8 * maxBytes))) := by
  rintro ⟨embed⟩
  let inj : Fin (256 ^ maxBytes + 1) ↪ { bs : List UInt8 // bs.length ≤ maxBytes } :=
    ⟨fun x => ⟨rawVarLenEncode maxBytes x, rawVarLenEncode_length_le maxBytes x⟩,
      fun _ _ h => rawVarLenEncode_injective hPos (congrArg Subtype.val h)⟩
  exact rawVarLen_no_sameWidth_embed maxBytes ⟨inj.trans embed⟩

inductive CircuitSite where
  | const
  | probeObs
  | probeMask
  | gate1
  | gate2
  | branch
  | legalize
  deriving DecidableEq

def findLegalFromCosted {σ : Type} {n : Nat} (site : σ)
    (allowed : Vector Bool n) (idx : Nat) : CostedWith σ (Option (Fin n)) :=
  if h : idx < n then
    CostedWith.charge site <|
      if allowed[idx] = true then
        CostedWith.pure (some ⟨idx, h⟩)
      else
        findLegalFromCosted site allowed (idx + 1)
  else
    CostedWith.pure none
termination_by n - idx

theorem findLegalFromCosted_val {σ : Type} {n : Nat} (site : σ)
    (allowed : Vector Bool n) (idx : Nat) :
    (findLegalFromCosted site allowed idx).val = findLegalFrom allowed idx := by
  unfold findLegalFromCosted findLegalFrom
  split
  · rw [CostedWith.charge_val]
    split
    · exact CostedWith.pure_val _
    · exact findLegalFromCosted_val site allowed (idx + 1)
  · exact CostedWith.pure_val _
termination_by n - idx

theorem findLegalFromCosted_work_some {σ : Type} {n : Nat} (site : σ)
    (allowed : Vector Bool n) (idx : Nat) (a : Fin n)
    (hFound : findLegalFrom allowed idx = some a) (κ : CostsOf σ) :
    (findLegalFromCosted site allowed idx).work κ ((a.val - idx + 1) * κ site) := by
  unfold findLegalFromCosted
  unfold findLegalFrom at hFound
  split at hFound
  · rename_i hlt
    rw [dite_eq_left hlt]
    split at hFound
    · rename_i htrue
      simp only [Option.some.injEq] at hFound
      subst hFound
      rw [ite_eq_left htrue]
      refine (CostedWith.charge_work site _ κ _).mpr ?_
      refine ⟨0, (CostedWith.pure_work _ κ 0).mpr rfl, ?_⟩
      simp
    · rename_i hfalse
      rw [ite_eq_right hfalse]
      have hGe := (findLegalFrom_allowed allowed (idx + 1) a hFound).1
      have ih := findLegalFromCosted_work_some site allowed (idx + 1) a hFound κ
      refine (CostedWith.charge_work site _ κ _).mpr ?_
      refine ⟨(a.val - (idx + 1) + 1) * κ site, ih, ?_⟩
      have hSub : a.val - idx + 1 = (a.val - (idx + 1) + 1) + 1 := by omega
      rw [hSub, Nat.add_mul, Nat.one_mul]
      omega
  · contradiction
termination_by n - idx

def legalizeReads {iface : PolyInterface} (mask : ActionMask iface.maxActions)
    (a : PolyAction iface) : Nat :=
  if mask.allowed[a] = true then 1 else mask.firstLegal.val + 2

theorem legalizeReads_ge_one {iface : PolyInterface} (mask : ActionMask iface.maxActions)
    (a : PolyAction iface) : 1 ≤ legalizeReads mask a := by
  unfold legalizeReads
  split <;> omega

theorem legalizeReads_le_succ {iface : PolyInterface} (mask : ActionMask iface.maxActions)
    (a : PolyAction iface) : legalizeReads mask a ≤ iface.maxActions.word.toNat + 1 := by
  unfold legalizeReads
  split
  · have hPos := iface.maxActions.positive
    omega
  · have hLt := mask.firstLegal.isLt
    omega

theorem legalizeReads_of_legal {iface : PolyInterface} {mask : ActionMask iface.maxActions}
    {a : PolyAction iface} (hLegal : PolyAction.Legal mask a) :
    legalizeReads mask a = 1 := by
  unfold PolyAction.Legal at hLegal
  unfold legalizeReads
  rw [ite_eq_left hLegal]

theorem legalizeReads_of_not_legal {iface : PolyInterface} {mask : ActionMask iface.maxActions}
    {a : PolyAction iface} (hIllegal : ¬ PolyAction.Legal mask a) :
    legalizeReads mask a = mask.firstLegal.val + 2 := by
  unfold PolyAction.Legal at hIllegal
  unfold legalizeReads
  rw [ite_eq_right hIllegal]

def legalizeActionCosted {σ : Type} {iface : PolyInterface} (site : σ)
    (mask : ActionMask iface.maxActions) (a : PolyAction iface) :
    CostedWith σ (PolyAction iface) :=
  CostedWith.charge site <|
    if mask.allowed[a] = true then
      CostedWith.pure a
    else
      findLegalFromCosted site mask.allowed 0 >>= fun found =>
        CostedWith.pure (found.getD mask.firstLegal)

theorem legalizeActionCosted_val {σ : Type} {iface : PolyInterface} (site : σ)
    (mask : ActionMask iface.maxActions) (a : PolyAction iface) :
    (legalizeActionCosted site mask a).val = legalizeAction mask a := by
  unfold legalizeActionCosted legalizeAction
  rw [CostedWith.charge_val]
  split
  · exact CostedWith.pure_val a
  · rw [CostedWith.bind_val, CostedWith.pure_val, findLegalFromCosted_val]
    cases h : findLegal mask.allowed with
    | some b =>
      unfold findLegal at h
      simp [ActionMask.firstLegal, findLegal, h]
    | none =>
      exact False.elim (findLegal_none_refutes h mask.nonempty)

theorem legalizeActionCosted_legal {σ : Type} {iface : PolyInterface} (site : σ)
    (mask : ActionMask iface.maxActions) (a : PolyAction iface) :
    PolyAction.Legal mask (legalizeActionCosted site mask a).val := by
  rw [legalizeActionCosted_val]
  exact legalizeAction_legal mask a

theorem legalizeActionCosted_work_iff {σ : Type} {iface : PolyInterface} (site : σ)
    (mask : ActionMask iface.maxActions) (a : PolyAction iface) (κ : CostsOf σ) (n : Nat) :
    (legalizeActionCosted site mask a).work κ n ↔ n = legalizeReads mask a * κ site := by
  have hExact : (legalizeActionCosted site mask a).work κ (legalizeReads mask a * κ site) := by
    unfold legalizeActionCosted legalizeReads
    split
    · refine (CostedWith.charge_work site _ κ _).mpr ?_
      refine ⟨0, (CostedWith.pure_work a κ 0).mpr rfl, ?_⟩
      simp
    · cases h : findLegal mask.allowed with
      | none => exact False.elim (findLegal_none_refutes h mask.nonempty)
      | some b =>
        have hFirst : mask.firstLegal = b := by simp [ActionMask.firstLegal, h]
        rw [hFirst]
        have hScan := findLegalFromCosted_work_some site mask.allowed 0 b h κ
        simp only [Nat.sub_zero] at hScan
        refine (CostedWith.charge_work site _ κ _).mpr ?_
        refine ⟨(b.val + 1) * κ site, ?_, ?_⟩
        · refine (CostedWith.bind_work _ _ κ _).mpr ?_
          exact ⟨(b.val + 1) * κ site, 0, hScan, (CostedWith.pure_work _ κ 0).mpr rfl,
            (Nat.add_zero _).symm⟩
        · have hAdd : b.val + 2 = (b.val + 1) + 1 := by omega
          rw [hAdd, Nat.add_mul, Nat.one_mul]
          omega
  constructor
  · intro hW
    obtain ⟨w, _, hUniq⟩ := (legalizeActionCosted site mask a).single κ
    exact (hUniq n hW).trans (hUniq _ hExact).symm
  · intro hEq
    rwa [hEq]

theorem legalizeActionCosted_within_unit {σ : Type} {iface : PolyInterface} (site : σ)
    (mask : ActionMask iface.maxActions) (a : PolyAction iface) :
    (legalizeActionCosted site mask a).Within (fun _ => 1) (iface.maxActions.word.toNat + 1) := by
  intro n hW
  rw [(legalizeActionCosted_work_iff site mask a (fun _ => 1) n).mp hW, Nat.mul_one]
  exact legalizeReads_le_succ mask a

def snocWire {α : Type} {n : Nat} (env : Fin n → α) (v : α) : Fin (n + 1) → α :=
  fun i => if h : i.val < n then env ⟨i.val, h⟩ else v

private theorem snocWire_castSucc {α : Type} {n : Nat} (env : Fin n → α) (v : α) (i : Fin n) :
    snocWire env v i.castSucc = env i := by
  simp [snocWire, i.isLt]

private theorem snocWire_last {α : Type} {n : Nat} (env : Fin n → α) (v : α) :
    snocWire env v (Fin.last n) = v := by
  simp [snocWire]

inductive CircuitTree (iface : PolyInterface) (Idx Ans : Type) : Nat → Type where
  | halt {n : Nat} (value : Ans) : CircuitTree iface Idx Ans n
  | const {n : Nat} (b : Bool) (next : CircuitTree iface Idx Ans (n + 1)) :
      CircuitTree iface Idx Ans n
  | probeObs {n : Nat} (idx : Idx) (next : CircuitTree iface Idx Ans (n + 1)) :
      CircuitTree iface Idx Ans n
  | probeMask {n : Nat} (a : PolyAction iface) (next : CircuitTree iface Idx Ans (n + 1)) :
      CircuitTree iface Idx Ans n
  | gate1 {n : Nat} (op : Bool → Bool) (u : Fin n) (next : CircuitTree iface Idx Ans (n + 1)) :
      CircuitTree iface Idx Ans n
  | gate2 {n : Nat} (op : Bool → Bool → Bool) (u v : Fin n)
      (next : CircuitTree iface Idx Ans (n + 1)) : CircuitTree iface Idx Ans n
  | branch {n : Nat} (u : Fin n) (onFalse onTrue : CircuitTree iface Idx Ans n) :
      CircuitTree iface Idx Ans n

def CircuitTree.map {iface : PolyInterface} {Idx α β : Type} (f : α → β) :
    {n : Nat} → CircuitTree iface Idx α n → CircuitTree iface Idx β n
  | _, .halt value => .halt (f value)
  | _, .const b next => .const b (next.map f)
  | _, .probeObs idx next => .probeObs idx (next.map f)
  | _, .probeMask a next => .probeMask a (next.map f)
  | _, .gate1 op u next => .gate1 op u (next.map f)
  | _, .gate2 op u v next => .gate2 op u v (next.map f)
  | _, .branch u onFalse onTrue => .branch u (onFalse.map f) (onTrue.map f)

def CircuitTree.eval {iface : PolyInterface} {Idx Ans : Type}
    (read : PolyPercept iface → Idx → Bool) (percept : PolyPercept iface) :
    {n : Nat} → (Fin n → Bool) → CircuitTree iface Idx Ans n → Ans
  | _, _, .halt value => value
  | _, env, .const b next => next.eval read percept (snocWire env b)
  | _, env, .probeObs idx next => next.eval read percept (snocWire env (read percept idx))
  | _, env, .probeMask a next =>
    next.eval read percept (snocWire env percept.available.allowed[a])
  | _, env, .gate1 op u next => next.eval read percept (snocWire env (op (env u)))
  | _, env, .gate2 op u v next => next.eval read percept (snocWire env (op (env u) (env v)))
  | _, env, .branch u onFalse onTrue =>
    if env u then onTrue.eval read percept env else onFalse.eval read percept env

def CircuitTree.ops {iface : PolyInterface} {Idx Ans : Type}
    (read : PolyPercept iface → Idx → Bool) (percept : PolyPercept iface) :
    {n : Nat} → (Fin n → Bool) → CircuitTree iface Idx Ans n → Nat
  | _, _, .halt _ => 0
  | _, env, .const b next => next.ops read percept (snocWire env b) + 1
  | _, env, .probeObs idx next => next.ops read percept (snocWire env (read percept idx)) + 1
  | _, env, .probeMask a next =>
    next.ops read percept (snocWire env percept.available.allowed[a]) + 1
  | _, env, .gate1 op u next => next.ops read percept (snocWire env (op (env u))) + 1
  | _, env, .gate2 op u v next => next.ops read percept (snocWire env (op (env u) (env v))) + 1
  | _, env, .branch u onFalse onTrue =>
    (if env u then onTrue.ops read percept env else onFalse.ops read percept env) + 1

def CircuitTree.probeCount {iface : PolyInterface} {Idx Ans : Type}
    (read : PolyPercept iface → Idx → Bool) (percept : PolyPercept iface) :
    {n : Nat} → (Fin n → Bool) → CircuitTree iface Idx Ans n → Nat
  | _, _, .halt _ => 0
  | _, env, .const b next => next.probeCount read percept (snocWire env b)
  | _, env, .probeObs idx next =>
    next.probeCount read percept (snocWire env (read percept idx)) + 1
  | _, env, .probeMask a next =>
    next.probeCount read percept (snocWire env percept.available.allowed[a]) + 1
  | _, env, .gate1 op u next => next.probeCount read percept (snocWire env (op (env u)))
  | _, env, .gate2 op u v next =>
    next.probeCount read percept (snocWire env (op (env u) (env v)))
  | _, env, .branch u onFalse onTrue =>
    if env u then onTrue.probeCount read percept env else onFalse.probeCount read percept env

def CircuitTree.combineCount {iface : PolyInterface} {Idx Ans : Type}
    (read : PolyPercept iface → Idx → Bool) (percept : PolyPercept iface) :
    {n : Nat} → (Fin n → Bool) → CircuitTree iface Idx Ans n → Nat
  | _, _, .halt _ => 0
  | _, env, .const b next => next.combineCount read percept (snocWire env b)
  | _, env, .probeObs idx next =>
    next.combineCount read percept (snocWire env (read percept idx))
  | _, env, .probeMask a next =>
    next.combineCount read percept (snocWire env percept.available.allowed[a])
  | _, env, .gate1 op u next => next.combineCount read percept (snocWire env (op (env u)))
  | _, env, .gate2 op u v next =>
    next.combineCount read percept (snocWire env (op (env u) (env v))) + 1
  | _, env, .branch u onFalse onTrue =>
    (if env u then onTrue.combineCount read percept env else onFalse.combineCount read percept env)
      + 1

def CircuitTree.toCosted {iface : PolyInterface} {Idx Ans : Type}
    (read : PolyPercept iface → Idx → Bool) (percept : PolyPercept iface) :
    {n : Nat} → (Fin n → Bool) → CircuitTree iface Idx Ans n → CostedWith CircuitSite Ans
  | _, _, .halt value => CostedWith.pure value
  | _, env, .const b next =>
    CostedWith.charge .const (next.toCosted read percept (snocWire env b))
  | _, env, .probeObs idx next =>
    CostedWith.charge .probeObs (next.toCosted read percept (snocWire env (read percept idx)))
  | _, env, .probeMask a next =>
    CostedWith.charge .probeMask
      (next.toCosted read percept (snocWire env percept.available.allowed[a]))
  | _, env, .gate1 op u next =>
    CostedWith.charge .gate1 (next.toCosted read percept (snocWire env (op (env u))))
  | _, env, .gate2 op u v next =>
    CostedWith.charge .gate2 (next.toCosted read percept (snocWire env (op (env u) (env v))))
  | _, env, .branch u onFalse onTrue =>
    CostedWith.charge .branch
      (if env u then onTrue.toCosted read percept env else onFalse.toCosted read percept env)

theorem CircuitTree.map_eval {iface : PolyInterface} {Idx α β : Type} (f : α → β)
    (read : PolyPercept iface → Idx → Bool) (percept : PolyPercept iface) :
    ∀ {n : Nat} (env : Fin n → Bool) (tree : CircuitTree iface Idx α n),
      (tree.map f).eval read percept env = f (tree.eval read percept env)
  | _, _, .halt _ => rfl
  | _, env, .const b next => next.map_eval f read percept (snocWire env b)
  | _, env, .probeObs idx next => next.map_eval f read percept (snocWire env (read percept idx))
  | _, env, .probeMask a next =>
    next.map_eval f read percept (snocWire env percept.available.allowed[a])
  | _, env, .gate1 op u next => next.map_eval f read percept (snocWire env (op (env u)))
  | _, env, .gate2 op u v next =>
    next.map_eval f read percept (snocWire env (op (env u) (env v)))
  | _, env, .branch u onFalse onTrue => by
    simp only [CircuitTree.map, CircuitTree.eval]
    split
    · exact onTrue.map_eval f read percept env
    · exact onFalse.map_eval f read percept env

theorem CircuitTree.map_ops {iface : PolyInterface} {Idx α β : Type} (f : α → β)
    (read : PolyPercept iface → Idx → Bool) (percept : PolyPercept iface) :
    ∀ {n : Nat} (env : Fin n → Bool) (tree : CircuitTree iface Idx α n),
      (tree.map f).ops read percept env = tree.ops read percept env
  | _, _, .halt _ => rfl
  | _, env, .const b next => congrArg Nat.succ (next.map_ops f read percept (snocWire env b))
  | _, env, .probeObs idx next =>
    congrArg Nat.succ (next.map_ops f read percept (snocWire env (read percept idx)))
  | _, env, .probeMask a next =>
    congrArg Nat.succ (next.map_ops f read percept (snocWire env percept.available.allowed[a]))
  | _, env, .gate1 op u next =>
    congrArg Nat.succ (next.map_ops f read percept (snocWire env (op (env u))))
  | _, env, .gate2 op u v next =>
    congrArg Nat.succ (next.map_ops f read percept (snocWire env (op (env u) (env v))))
  | _, env, .branch u onFalse onTrue => by
    simp only [CircuitTree.map, CircuitTree.ops]
    split
    · exact congrArg Nat.succ (onTrue.map_ops f read percept env)
    · exact congrArg Nat.succ (onFalse.map_ops f read percept env)

theorem CircuitTree.probeCount_add_combineCount_le_ops {iface : PolyInterface} {Idx Ans : Type}
    (read : PolyPercept iface → Idx → Bool) (percept : PolyPercept iface) :
    ∀ {n : Nat} (env : Fin n → Bool) (tree : CircuitTree iface Idx Ans n),
      tree.probeCount read percept env + tree.combineCount read percept env ≤
        tree.ops read percept env
  | _, _, .halt _ => Nat.le_refl 0
  | _, env, .const b next =>
    Nat.le_trans (next.probeCount_add_combineCount_le_ops read percept (snocWire env b))
      (Nat.le_succ _)
  | _, env, .probeObs idx next => by
    have ih := next.probeCount_add_combineCount_le_ops read percept
      (snocWire env (read percept idx))
    simp only [CircuitTree.probeCount, CircuitTree.combineCount, CircuitTree.ops]
    omega
  | _, env, .probeMask a next => by
    have ih := next.probeCount_add_combineCount_le_ops read percept
      (snocWire env percept.available.allowed[a])
    simp only [CircuitTree.probeCount, CircuitTree.combineCount, CircuitTree.ops]
    omega
  | _, env, .gate1 op u next =>
    Nat.le_trans (next.probeCount_add_combineCount_le_ops read percept (snocWire env (op (env u))))
      (Nat.le_succ _)
  | _, env, .gate2 op u v next => by
    have ih := next.probeCount_add_combineCount_le_ops read percept
      (snocWire env (op (env u) (env v)))
    simp only [CircuitTree.probeCount, CircuitTree.combineCount, CircuitTree.ops]
    omega
  | _, env, .branch u onFalse onTrue => by
    simp only [CircuitTree.probeCount, CircuitTree.combineCount, CircuitTree.ops]
    split
    · have ih := onTrue.probeCount_add_combineCount_le_ops read percept env
      omega
    · have ih := onFalse.probeCount_add_combineCount_le_ops read percept env
      omega

theorem CircuitTree.toCosted_val {iface : PolyInterface} {Idx Ans : Type}
    (read : PolyPercept iface → Idx → Bool) (percept : PolyPercept iface) :
    ∀ {n : Nat} (env : Fin n → Bool) (tree : CircuitTree iface Idx Ans n),
      (tree.toCosted read percept env).val = tree.eval read percept env
  | _, _, .halt value => CostedWith.pure_val value
  | _, env, .const b next =>
    (CostedWith.charge_val CircuitSite.const _).trans
      (next.toCosted_val read percept (snocWire env b))
  | _, env, .probeObs idx next =>
    (CostedWith.charge_val CircuitSite.probeObs _).trans
      (next.toCosted_val read percept (snocWire env (read percept idx)))
  | _, env, .probeMask a next =>
    (CostedWith.charge_val CircuitSite.probeMask _).trans
      (next.toCosted_val read percept (snocWire env percept.available.allowed[a]))
  | _, env, .gate1 op u next =>
    (CostedWith.charge_val CircuitSite.gate1 _).trans
      (next.toCosted_val read percept (snocWire env (op (env u))))
  | _, env, .gate2 op u v next =>
    (CostedWith.charge_val CircuitSite.gate2 _).trans
      (next.toCosted_val read percept (snocWire env (op (env u) (env v))))
  | _, env, .branch u onFalse onTrue => by
    simp only [CircuitTree.toCosted, CircuitTree.eval, CostedWith.charge_val]
    split
    · exact onTrue.toCosted_val read percept env
    · exact onFalse.toCosted_val read percept env

theorem CircuitTree.toCosted_work_unit_iff {iface : PolyInterface} {Idx Ans : Type}
    (read : PolyPercept iface → Idx → Bool) (percept : PolyPercept iface) :
    ∀ {n : Nat} (env : Fin n → Bool) (tree : CircuitTree iface Idx Ans n) (w : Nat),
      (tree.toCosted read percept env).work (fun _ => 1) w ↔
        w = tree.ops read percept env
  | _, _, .halt value, w => CostedWith.pure_work value (fun _ => 1) w
  | _, env, .const b next, w => by
    refine (CostedWith.charge_work CircuitSite.const _ (fun _ => 1) w).trans ?_
    constructor
    · rintro ⟨later, hL, hEq⟩
      rw [(next.toCosted_work_unit_iff read percept (snocWire env b) later).mp hL] at hEq
      simp only [CircuitTree.ops]
      omega
    · intro hEq
      exact ⟨next.ops read percept (snocWire env b),
        (next.toCosted_work_unit_iff read percept (snocWire env b) _).mpr rfl,
        by simp only [CircuitTree.ops] at hEq; omega⟩
  | _, env, .probeObs idx next, w => by
    refine (CostedWith.charge_work CircuitSite.probeObs _ (fun _ => 1) w).trans ?_
    constructor
    · rintro ⟨later, hL, hEq⟩
      rw [(next.toCosted_work_unit_iff read percept (snocWire env (read percept idx)) later).mp hL]
        at hEq
      simp only [CircuitTree.ops]
      omega
    · intro hEq
      exact ⟨next.ops read percept (snocWire env (read percept idx)),
        (next.toCosted_work_unit_iff read percept (snocWire env (read percept idx)) _).mpr rfl,
        by simp only [CircuitTree.ops] at hEq; omega⟩
  | _, env, .probeMask a next, w => by
    refine (CostedWith.charge_work CircuitSite.probeMask _ (fun _ => 1) w).trans ?_
    constructor
    · rintro ⟨later, hL, hEq⟩
      rw [(next.toCosted_work_unit_iff read percept
        (snocWire env percept.available.allowed[a]) later).mp hL] at hEq
      simp only [CircuitTree.ops]
      omega
    · intro hEq
      exact ⟨next.ops read percept (snocWire env percept.available.allowed[a]),
        (next.toCosted_work_unit_iff read percept
          (snocWire env percept.available.allowed[a]) _).mpr rfl,
        by simp only [CircuitTree.ops] at hEq; omega⟩
  | _, env, .gate1 op u next, w => by
    refine (CostedWith.charge_work CircuitSite.gate1 _ (fun _ => 1) w).trans ?_
    constructor
    · rintro ⟨later, hL, hEq⟩
      rw [(next.toCosted_work_unit_iff read percept (snocWire env (op (env u))) later).mp hL] at hEq
      simp only [CircuitTree.ops]
      omega
    · intro hEq
      exact ⟨next.ops read percept (snocWire env (op (env u))),
        (next.toCosted_work_unit_iff read percept (snocWire env (op (env u))) _).mpr rfl,
        by simp only [CircuitTree.ops] at hEq; omega⟩
  | _, env, .gate2 op u v next, w => by
    refine (CostedWith.charge_work CircuitSite.gate2 _ (fun _ => 1) w).trans ?_
    constructor
    · rintro ⟨later, hL, hEq⟩
      rw [(next.toCosted_work_unit_iff read percept
        (snocWire env (op (env u) (env v))) later).mp hL] at hEq
      simp only [CircuitTree.ops]
      omega
    · intro hEq
      exact ⟨next.ops read percept (snocWire env (op (env u) (env v))),
        (next.toCosted_work_unit_iff read percept
          (snocWire env (op (env u) (env v))) _).mpr rfl,
        by simp only [CircuitTree.ops] at hEq; omega⟩
  | _, env, .branch u onFalse onTrue, w => by
    refine (CostedWith.charge_work CircuitSite.branch _ (fun _ => 1) w).trans ?_
    by_cases hu : env u = true
    · simp only [hu, ↓reduceIte, CircuitTree.ops]
      constructor
      · rintro ⟨later, hL, hEq⟩
        rw [(onTrue.toCosted_work_unit_iff read percept env later).mp hL] at hEq
        omega
      · intro hEq
        exact ⟨onTrue.ops read percept env,
          (onTrue.toCosted_work_unit_iff read percept env _).mpr rfl, by omega⟩
    · have hFalse : env u = false := Bool.eq_false_iff.mpr hu
      simp only [hFalse, Bool.false_eq_true, ↓reduceIte, CircuitTree.ops]
      constructor
      · rintro ⟨later, hL, hEq⟩
        rw [(onFalse.toCosted_work_unit_iff read percept env later).mp hL] at hEq
        omega
      · intro hEq
        exact ⟨onFalse.ops read percept env,
          (onFalse.toCosted_work_unit_iff read percept env _).mpr rfl, by omega⟩

theorem CircuitTree.toCosted_within_unit_iff {iface : PolyInterface} {Idx Ans : Type}
    (read : PolyPercept iface → Idx → Bool) (percept : PolyPercept iface)
    {n : Nat} (env : Fin n → Bool) (tree : CircuitTree iface Idx Ans n) (bound : Nat) :
    (tree.toCosted read percept env).Within (fun _ => 1) bound ↔
      tree.ops read percept env ≤ bound := by
  constructor
  · intro hWithin
    exact hWithin _ ((tree.toCosted_work_unit_iff read percept env _).mpr rfl)
  · intro hLe w hW
    rw [(tree.toCosted_work_unit_iff read percept env w).mp hW]
    exact hLe

def readSource {iface : PolyInterface} {Idx : Type}
    (read : PolyPercept iface → Idx → Bool) (percept : PolyPercept iface) :
    Idx ⊕ PolyAction iface → Bool
  | .inl idx => read percept idx
  | .inr a => percept.available.allowed[a]

def CircuitTree.branchDeps {iface : PolyInterface} {Idx Ans : Type} [DecidableEq Idx]
    (read : PolyPercept iface → Idx → Bool) (percept : PolyPercept iface) :
    {n : Nat} → (Fin n → Bool) → (Fin n → Finset (Idx ⊕ PolyAction iface)) →
    CircuitTree iface Idx Ans n → Finset (Idx ⊕ PolyAction iface)
  | _, _, _, .halt _ => ∅
  | _, env, deps, .const b next =>
    next.branchDeps read percept (snocWire env b) (snocWire deps ∅)
  | _, env, deps, .probeObs idx next =>
    next.branchDeps read percept (snocWire env (read percept idx)) (snocWire deps {.inl idx})
  | _, env, deps, .probeMask a next =>
    next.branchDeps read percept (snocWire env percept.available.allowed[a])
      (snocWire deps {.inr a})
  | _, env, deps, .gate1 op u next =>
    next.branchDeps read percept (snocWire env (op (env u))) (snocWire deps (deps u))
  | _, env, deps, .gate2 op u v next =>
    next.branchDeps read percept (snocWire env (op (env u) (env v)))
      (snocWire deps (deps u ∪ deps v))
  | _, env, deps, .branch u onFalse onTrue =>
    deps u ∪ (if env u then onTrue.branchDeps read percept env deps
      else onFalse.branchDeps read percept env deps)

private theorem CircuitTree.eq_of_agree_branchDeps_aux {iface : PolyInterface} {Idx Ans : Type}
    [DecidableEq Idx] (read : PolyPercept iface → Idx → Bool) (p₁ p₂ : PolyPercept iface) :
    ∀ {n : Nat} (env₁ env₂ : Fin n → Bool) (deps : Fin n → Finset (Idx ⊕ PolyAction iface))
      (tree : CircuitTree iface Idx Ans n),
      (∀ i : Fin n, (∀ s ∈ deps i, readSource read p₁ s = readSource read p₂ s) →
        env₁ i = env₂ i) →
      (∀ s ∈ tree.branchDeps read p₁ env₁ deps, readSource read p₁ s = readSource read p₂ s) →
      tree.eval read p₁ env₁ = tree.eval read p₂ env₂ ∧
        tree.branchDeps read p₁ env₁ deps = tree.branchDeps read p₂ env₂ deps ∧
        tree.ops read p₁ env₁ = tree.ops read p₂ env₂
  | _, _, _, _, .halt _, _, _ => ⟨rfl, rfl, rfl⟩
  | n, env₁, env₂, deps, .const b next, hEnv, hAgree => by
    have hNextEnv : ∀ i : Fin (n + 1),
        (∀ s ∈ snocWire deps ∅ i, readSource read p₁ s = readSource read p₂ s) →
        snocWire env₁ b i = snocWire env₂ b i := by
      intro i hS
      by_cases hlt : i.val < n
      · simp only [snocWire, hlt, ↓reduceDIte] at hS ⊢
        exact hEnv ⟨i.val, hlt⟩ hS
      · simp only [snocWire, hlt, ↓reduceDIte]
    obtain ⟨hE, hB, hO⟩ := next.eq_of_agree_branchDeps_aux read p₁ p₂
      (snocWire env₁ b) (snocWire env₂ b) (snocWire deps ∅) hNextEnv hAgree
    exact ⟨hE, hB, congrArg Nat.succ hO⟩
  | n, env₁, env₂, deps, .probeObs idx next, hEnv, hAgree => by
    have hNextEnv : ∀ i : Fin (n + 1),
        (∀ s ∈ snocWire deps ({Sum.inl idx} : Finset (Idx ⊕ PolyAction iface)) i,
          readSource read p₁ s = readSource read p₂ s) →
        snocWire env₁ (read p₁ idx) i = snocWire env₂ (read p₂ idx) i := by
      intro i hS
      by_cases hlt : i.val < n
      · simp only [snocWire, hlt, ↓reduceDIte] at hS ⊢
        exact hEnv ⟨i.val, hlt⟩ hS
      · simp only [snocWire, hlt, ↓reduceDIte] at hS ⊢
        exact hS (Sum.inl idx) (Finset.mem_singleton_self _)
    have hSub : ∀ s ∈ next.branchDeps read p₁ (snocWire env₁ (read p₁ idx))
        (snocWire deps ({Sum.inl idx} : Finset (Idx ⊕ PolyAction iface))),
        readSource read p₁ s = readSource read p₂ s := hAgree
    obtain ⟨hE, hB, hO⟩ := next.eq_of_agree_branchDeps_aux read p₁ p₂
      (snocWire env₁ (read p₁ idx)) (snocWire env₂ (read p₂ idx))
      (snocWire deps ({Sum.inl idx} : Finset (Idx ⊕ PolyAction iface))) hNextEnv hSub
    exact ⟨hE, hB, congrArg Nat.succ hO⟩
  | n, env₁, env₂, deps, .probeMask a next, hEnv, hAgree => by
    have hNextEnv : ∀ i : Fin (n + 1),
        (∀ s ∈ snocWire deps ({Sum.inr a} : Finset (Idx ⊕ PolyAction iface)) i,
          readSource read p₁ s = readSource read p₂ s) →
        snocWire env₁ p₁.available.allowed[a] i = snocWire env₂ p₂.available.allowed[a] i := by
      intro i hS
      by_cases hlt : i.val < n
      · simp only [snocWire, hlt, ↓reduceDIte] at hS ⊢
        exact hEnv ⟨i.val, hlt⟩ hS
      · simp only [snocWire, hlt, ↓reduceDIte] at hS ⊢
        exact hS (Sum.inr a) (Finset.mem_singleton_self _)
    have hSub : ∀ s ∈ next.branchDeps read p₁ (snocWire env₁ p₁.available.allowed[a])
        (snocWire deps ({Sum.inr a} : Finset (Idx ⊕ PolyAction iface))),
        readSource read p₁ s = readSource read p₂ s := hAgree
    obtain ⟨hE, hB, hO⟩ := next.eq_of_agree_branchDeps_aux read p₁ p₂
      (snocWire env₁ p₁.available.allowed[a]) (snocWire env₂ p₂.available.allowed[a])
      (snocWire deps ({Sum.inr a} : Finset (Idx ⊕ PolyAction iface))) hNextEnv hSub
    exact ⟨hE, hB, congrArg Nat.succ hO⟩
  | n, env₁, env₂, deps, .gate1 op u next, hEnv, hAgree => by
    have hNextEnv : ∀ i : Fin (n + 1),
        (∀ s ∈ snocWire deps (deps u) i, readSource read p₁ s = readSource read p₂ s) →
        snocWire env₁ (op (env₁ u)) i = snocWire env₂ (op (env₂ u)) i := by
      intro i hS
      by_cases hlt : i.val < n
      · simp only [snocWire, hlt, ↓reduceDIte] at hS ⊢
        exact hEnv ⟨i.val, hlt⟩ hS
      · simp only [snocWire, hlt, ↓reduceDIte] at hS ⊢
        exact congrArg op (hEnv u hS)
    obtain ⟨hE, hB, hO⟩ := next.eq_of_agree_branchDeps_aux read p₁ p₂
      (snocWire env₁ (op (env₁ u))) (snocWire env₂ (op (env₂ u)))
      (snocWire deps (deps u)) hNextEnv hAgree
    exact ⟨hE, hB, congrArg Nat.succ hO⟩
  | n, env₁, env₂, deps, .gate2 op u v next, hEnv, hAgree => by
    have hNextEnv : ∀ i : Fin (n + 1),
        (∀ s ∈ snocWire deps (deps u ∪ deps v) i, readSource read p₁ s = readSource read p₂ s) →
        snocWire env₁ (op (env₁ u) (env₁ v)) i = snocWire env₂ (op (env₂ u) (env₂ v)) i := by
      intro i hS
      by_cases hlt : i.val < n
      · simp only [snocWire, hlt, ↓reduceDIte] at hS ⊢
        exact hEnv ⟨i.val, hlt⟩ hS
      · simp only [snocWire, hlt, ↓reduceDIte] at hS ⊢
        have hu := hEnv u fun s hs => hS s (Finset.mem_union_left _ hs)
        have hv := hEnv v fun s hs => hS s (Finset.mem_union_right _ hs)
        rw [hu, hv]
    obtain ⟨hE, hB, hO⟩ := next.eq_of_agree_branchDeps_aux read p₁ p₂
      (snocWire env₁ (op (env₁ u) (env₁ v))) (snocWire env₂ (op (env₂ u) (env₂ v)))
      (snocWire deps (deps u ∪ deps v)) hNextEnv hAgree
    exact ⟨hE, hB, congrArg Nat.succ hO⟩
  | _, env₁, env₂, deps, .branch u onFalse onTrue, hEnv, hAgree => by
    have hU : env₁ u = env₂ u :=
      hEnv u fun s hs => hAgree s (Finset.mem_union_left _ hs)
    by_cases hb : env₁ u = true
    · have hb₂ : env₂ u = true := by rw [← hU, hb]
      have hSub : ∀ s ∈ onTrue.branchDeps read p₁ env₁ deps,
          readSource read p₁ s = readSource read p₂ s := fun s hs =>
        hAgree s (Finset.mem_union_right _ (by simp [hb, hs]))
      obtain ⟨hE, hB, hO⟩ := onTrue.eq_of_agree_branchDeps_aux read p₁ p₂ env₁ env₂ deps hEnv hSub
      refine ⟨by simp [CircuitTree.eval, hb, hb₂, hE],
        by simp [CircuitTree.branchDeps, hb, hb₂, hB],
        by simp [CircuitTree.ops, hb, hb₂, hO]⟩
    · have hb₂ : env₂ u ≠ true := by rw [← hU]; exact hb
      have hSub : ∀ s ∈ onFalse.branchDeps read p₁ env₁ deps,
          readSource read p₁ s = readSource read p₂ s := fun s hs =>
        hAgree s (Finset.mem_union_right _ (by simp [hb, hs]))
      obtain ⟨hE, hB, hO⟩ := onFalse.eq_of_agree_branchDeps_aux read p₁ p₂ env₁ env₂ deps hEnv hSub
      refine ⟨by simp [CircuitTree.eval, hb, hb₂, hE],
        by simp [CircuitTree.branchDeps, hb, hb₂, hB],
        by simp [CircuitTree.ops, hb, hb₂, hO]⟩

theorem CircuitTree.eq_of_agree_branchDeps {iface : PolyInterface} {Idx Ans : Type}
    [DecidableEq Idx] (read : PolyPercept iface → Idx → Bool) (p₁ p₂ : PolyPercept iface)
    (tree : CircuitTree iface Idx Ans 0)
    (hAgree : ∀ s ∈ tree.branchDeps read p₁ Fin.elim0 Fin.elim0,
      readSource read p₁ s = readSource read p₂ s) :
    tree.eval read p₁ Fin.elim0 = tree.eval read p₂ Fin.elim0 ∧
      tree.branchDeps read p₁ Fin.elim0 Fin.elim0 = tree.branchDeps read p₂ Fin.elim0 Fin.elim0 ∧
      tree.ops read p₁ Fin.elim0 = tree.ops read p₂ Fin.elim0 :=
  tree.eq_of_agree_branchDeps_aux read p₁ p₂ Fin.elim0 Fin.elim0 Fin.elim0
    (fun i => Fin.elim0 i) hAgree

private theorem CircuitTree.branchDeps_subset_of_covered {iface : PolyInterface} {Idx Ans : Type}
    [DecidableEq Idx] (read : PolyPercept iface → Idx → Bool) (percept : PolyPercept iface) :
    ∀ {n : Nat} (env : Fin n → Bool) (deps : Fin n → Finset (Idx ⊕ PolyAction iface))
      (S : Finset (Idx ⊕ PolyAction iface)) (tree : CircuitTree iface Idx Ans n),
      (∀ i : Fin n, deps i ⊆ S) →
      ∃ T : Finset (Idx ⊕ PolyAction iface),
        tree.branchDeps read percept env deps ⊆ S ∪ T ∧
        T.card ≤ tree.probeCount read percept env
  | _, _, _, _, .halt _, _ => ⟨∅, Finset.empty_subset _, Nat.le_refl 0⟩
  | _, env, deps, S, .const b next, hCov => by
    refine next.branchDeps_subset_of_covered read percept (snocWire env b) (snocWire deps ∅) S ?_
    intro i
    unfold snocWire
    split
    · exact hCov _
    · exact Finset.empty_subset S
  | _, env, deps, S, .probeObs idx next, hCov => by
    have hCov' : ∀ i, snocWire deps {.inl idx} i ⊆ insert (.inl idx) S := by
      intro i
      unfold snocWire
      split
      · exact Finset.Subset.trans (hCov _) (Finset.subset_insert _ _)
      · intro s hs
        rw [Finset.mem_singleton.mp hs]
        exact Finset.mem_insert_self _ _
    obtain ⟨T, hSub, hCard⟩ := next.branchDeps_subset_of_covered read percept
      (snocWire env (read percept idx)) (snocWire deps {.inl idx}) (insert (.inl idx) S) hCov'
    refine ⟨insert (.inl idx) T, ?_, ?_⟩
    · intro s hs
      have hMem := hSub hs
      simp only [Finset.mem_union, Finset.mem_insert] at hMem ⊢
      tauto
    · calc (insert (.inl idx) T).card ≤ T.card + 1 := Finset.card_insert_le _ _
        _ ≤ next.probeCount read percept (snocWire env (read percept idx)) + 1 :=
          Nat.add_le_add_right hCard 1
  | _, env, deps, S, .probeMask a next, hCov => by
    have hCov' : ∀ i, snocWire deps {.inr a} i ⊆ insert (.inr a) S := by
      intro i
      unfold snocWire
      split
      · exact Finset.Subset.trans (hCov _) (Finset.subset_insert _ _)
      · intro s hs
        rw [Finset.mem_singleton.mp hs]
        exact Finset.mem_insert_self _ _
    obtain ⟨T, hSub, hCard⟩ := next.branchDeps_subset_of_covered read percept
      (snocWire env percept.available.allowed[a]) (snocWire deps {.inr a}) (insert (.inr a) S) hCov'
    refine ⟨insert (.inr a) T, ?_, ?_⟩
    · intro s hs
      have hMem := hSub hs
      simp only [Finset.mem_union, Finset.mem_insert] at hMem ⊢
      tauto
    · calc (insert (.inr a) T).card ≤ T.card + 1 := Finset.card_insert_le _ _
        _ ≤ next.probeCount read percept (snocWire env percept.available.allowed[a]) + 1 :=
          Nat.add_le_add_right hCard 1
  | _, env, deps, S, .gate1 op u next, hCov => by
    refine next.branchDeps_subset_of_covered read percept
      (snocWire env (op (env u))) (snocWire deps (deps u)) S ?_
    intro i
    unfold snocWire
    split
    · exact hCov _
    · exact hCov u
  | _, env, deps, S, .gate2 op u v next, hCov => by
    refine next.branchDeps_subset_of_covered read percept
      (snocWire env (op (env u) (env v))) (snocWire deps (deps u ∪ deps v)) S ?_
    intro i
    unfold snocWire
    split
    · exact hCov _
    · exact Finset.union_subset (hCov u) (hCov v)
  | _, env, deps, S, .branch u onFalse onTrue, hCov => by
    by_cases hb : env u = true
    · obtain ⟨T, hSub, hCard⟩ := onTrue.branchDeps_subset_of_covered read percept env deps S hCov
      refine ⟨T, ?_, by simpa [CircuitTree.probeCount, hb] using hCard⟩
      simp only [CircuitTree.branchDeps, hb, ↓reduceIte]
      exact Finset.union_subset (Finset.Subset.trans (hCov u) Finset.subset_union_left) hSub
    · obtain ⟨T, hSub, hCard⟩ := onFalse.branchDeps_subset_of_covered read percept env deps S hCov
      refine ⟨T, ?_, by simpa [CircuitTree.probeCount, hb] using hCard⟩
      simp only [CircuitTree.branchDeps, hb]
      exact Finset.union_subset (Finset.Subset.trans (hCov u) Finset.subset_union_left) hSub

theorem CircuitTree.branchDeps_card_le_probeCount {iface : PolyInterface} {Idx Ans : Type}
    [DecidableEq Idx] (read : PolyPercept iface → Idx → Bool) (percept : PolyPercept iface)
    (tree : CircuitTree iface Idx Ans 0) :
    (tree.branchDeps read percept Fin.elim0 Fin.elim0).card ≤
      tree.probeCount read percept Fin.elim0 := by
  obtain ⟨T, hSub, hCard⟩ := tree.branchDeps_subset_of_covered read percept
    Fin.elim0 Fin.elim0 ∅ (fun i => Fin.elim0 i)
  rw [Finset.empty_union] at hSub
  exact Nat.le_trans (Finset.card_le_card hSub) hCard

private def GateBounded {α : Type} [DecidableEq α] {n : Nat}
    (deps : Fin n → Finset α) (G : Nat) : Prop :=
  ∀ W : Finset (Fin n), (W.biUnion deps).card ≤ W.card + G

private def lowerFinset {n : Nat} (W : Finset (Fin (n + 1))) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n => i.castSucc ∈ W

private theorem lowerFinset_card_of_not_mem {n : Nat} {W : Finset (Fin (n + 1))}
    (hNot : Fin.last n ∉ W) : (lowerFinset W).card = W.card := by
  have hImg : (lowerFinset W).image Fin.castSucc = W := by
    ext x
    simp only [Finset.mem_image, lowerFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact hi
    · intro hx
      have hNe : x ≠ Fin.last n := fun eq => hNot (eq ▸ hx)
      have hLt : x.val < n := by
        have hValNe : x.val ≠ n := fun eq => hNe (Fin.ext eq)
        omega
      exact ⟨⟨x.val, hLt⟩, by simpa using hx, Fin.ext rfl⟩
  have hCard := Finset.card_image_of_injective (lowerFinset W) (Fin.castSucc_injective n)
  rw [hImg] at hCard
  exact hCard.symm

private theorem lowerFinset_card_of_mem {n : Nat} {W : Finset (Fin (n + 1))}
    (hMem : Fin.last n ∈ W) : (lowerFinset W).card + 1 = W.card := by
  have hNot : Fin.last n ∉ W.erase (Fin.last n) := Finset.notMem_erase _ _
  have hEq : lowerFinset (W.erase (Fin.last n)) = lowerFinset W := by
    ext i
    simp [lowerFinset, Fin.castSucc_ne_last]
  have hCard := lowerFinset_card_of_not_mem hNot
  rw [hEq, Finset.card_erase_of_mem hMem] at hCard
  have hPos : 1 ≤ W.card := Finset.card_pos.mpr ⟨Fin.last n, hMem⟩
  omega

private theorem biUnion_snocWire_of_not_mem {α : Type} [DecidableEq α] {n : Nat}
    (deps : Fin n → Finset α) (d : Finset α) {W : Finset (Fin (n + 1))}
    (hNot : Fin.last n ∉ W) :
    W.biUnion (snocWire deps d) = (lowerFinset W).biUnion deps := by
  ext x
  simp only [Finset.mem_biUnion, lowerFinset, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, hi, hx⟩
    have hNe : i ≠ Fin.last n := fun eq => hNot (eq ▸ hi)
    have hLt : i.val < n := by
      have hValNe : i.val ≠ n := fun eq => hNe (Fin.ext eq)
      omega
    refine ⟨⟨i.val, hLt⟩, by simpa using hi, ?_⟩
    simpa [snocWire, hLt] using hx
  · rintro ⟨i, hi, hx⟩
    exact ⟨i.castSucc, hi, by rwa [snocWire_castSucc]⟩

private theorem biUnion_snocWire_of_mem {α : Type} [DecidableEq α] {n : Nat}
    (deps : Fin n → Finset α) (d : Finset α) {W : Finset (Fin (n + 1))}
    (hMem : Fin.last n ∈ W) :
    W.biUnion (snocWire deps d) = (lowerFinset W).biUnion deps ∪ d := by
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_union, lowerFinset, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, hi, hx⟩
    by_cases hLast : i = Fin.last n
    · subst hLast
      rw [snocWire_last] at hx
      exact Or.inr hx
    · have hLt : i.val < n := by
        have hValNe : i.val ≠ n := fun eq => hLast (Fin.ext eq)
        omega
      refine Or.inl ⟨⟨i.val, hLt⟩, by simpa using hi, ?_⟩
      simpa [snocWire, hLt] using hx
  · rintro (⟨i, hi, hx⟩ | hx)
    · exact ⟨i.castSucc, hi, by rwa [snocWire_castSucc]⟩
    · exact ⟨Fin.last n, hMem, by rwa [snocWire_last]⟩

private theorem gateBounded_snoc_empty {α : Type} [DecidableEq α] {n G : Nat}
    {deps : Fin n → Finset α} (hG : GateBounded deps G) :
    GateBounded (snocWire deps ∅) G := by
  intro W
  by_cases hMem : Fin.last n ∈ W
  · rw [biUnion_snocWire_of_mem deps ∅ hMem, Finset.union_empty]
    have hC := lowerFinset_card_of_mem hMem
    have hB := hG (lowerFinset W)
    omega
  · rw [biUnion_snocWire_of_not_mem deps ∅ hMem, ← lowerFinset_card_of_not_mem hMem]
    exact hG (lowerFinset W)

private theorem gateBounded_snoc_singleton {α : Type} [DecidableEq α] {n G : Nat}
    {deps : Fin n → Finset α} (hG : GateBounded deps G) (a : α) :
    GateBounded (snocWire deps {a}) G := by
  intro W
  by_cases hMem : Fin.last n ∈ W
  · rw [biUnion_snocWire_of_mem deps {a} hMem]
    have hC := lowerFinset_card_of_mem hMem
    have hB := hG (lowerFinset W)
    have hU := Finset.card_union_le ((lowerFinset W).biUnion deps) {a}
    simp only [Finset.card_singleton] at hU
    omega
  · rw [biUnion_snocWire_of_not_mem deps {a} hMem, ← lowerFinset_card_of_not_mem hMem]
    exact hG (lowerFinset W)

private theorem gateBounded_snoc_wire {α : Type} [DecidableEq α] {n G : Nat}
    {deps : Fin n → Finset α} (hG : GateBounded deps G) (u : Fin n) :
    GateBounded (snocWire deps (deps u)) G := by
  intro W
  by_cases hMem : Fin.last n ∈ W
  · rw [biUnion_snocWire_of_mem deps (deps u) hMem]
    have hEq : (lowerFinset W).biUnion deps ∪ deps u = (insert u (lowerFinset W)).biUnion deps := by
      rw [Finset.biUnion_insert, Finset.union_comm]
    rw [hEq]
    have hC := lowerFinset_card_of_mem hMem
    have hIns : (insert u (lowerFinset W)).card ≤ (lowerFinset W).card + 1 :=
      Finset.card_insert_le _ _
    have hB := hG (insert u (lowerFinset W))
    omega
  · rw [biUnion_snocWire_of_not_mem deps (deps u) hMem, ← lowerFinset_card_of_not_mem hMem]
    exact hG (lowerFinset W)

private theorem gateBounded_snoc_union {α : Type} [DecidableEq α] {n G : Nat}
    {deps : Fin n → Finset α} (hG : GateBounded deps G) (u v : Fin n) :
    GateBounded (snocWire deps (deps u ∪ deps v)) (G + 1) := by
  intro W
  by_cases hMem : Fin.last n ∈ W
  · rw [biUnion_snocWire_of_mem deps (deps u ∪ deps v) hMem]
    have hEq : (lowerFinset W).biUnion deps ∪ (deps u ∪ deps v) =
        (insert u (insert v (lowerFinset W))).biUnion deps := by
      rw [Finset.biUnion_insert, Finset.biUnion_insert, Finset.union_comm, Finset.union_assoc]
    rw [hEq]
    have hC := lowerFinset_card_of_mem hMem
    have hIns₁ : (insert v (lowerFinset W)).card ≤ (lowerFinset W).card + 1 :=
      Finset.card_insert_le _ _
    have hIns₂ : (insert u (insert v (lowerFinset W))).card ≤
        (insert v (lowerFinset W)).card + 1 := Finset.card_insert_le _ _
    have hB := hG (insert u (insert v (lowerFinset W)))
    omega
  · rw [biUnion_snocWire_of_not_mem deps (deps u ∪ deps v) hMem,
      ← lowerFinset_card_of_not_mem hMem]
    have hB := hG (lowerFinset W)
    omega

private theorem liftFinset_props {α : Type} [DecidableEq α] {n : Nat}
    (deps : Fin n → Finset α) (d : Finset α) (W : Finset (Fin n)) :
    (W.image Fin.castSucc).card = W.card ∧
      (W.image Fin.castSucc).biUnion (snocWire deps d) = W.biUnion deps := by
  refine ⟨Finset.card_image_of_injective W (Fin.castSucc_injective n), ?_⟩
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨i, hi, rfl⟩, hx⟩
    rw [snocWire_castSucc] at hx
    exact ⟨i, hi, hx⟩
  · rintro ⟨i, hi, hx⟩
    exact ⟨i.castSucc, ⟨i, hi, rfl⟩, by rwa [snocWire_castSucc]⟩

private theorem CircuitTree.branchDeps_card_le_combineCount_aux {iface : PolyInterface}
    {Idx Ans : Type} [DecidableEq Idx]
    (read : PolyPercept iface → Idx → Bool) (percept : PolyPercept iface) :
    ∀ {n : Nat} (env : Fin n → Bool) (deps : Fin n → Finset (Idx ⊕ PolyAction iface))
      (G : Nat) (W : Finset (Fin n)) (tree : CircuitTree iface Idx Ans n),
      GateBounded deps G →
      (W.biUnion deps ∪ tree.branchDeps read percept env deps).card ≤
        W.card + G + tree.combineCount read percept env
  | _, _, deps, G, W, .halt _, hG => by
    change (W.biUnion deps ∪ ∅).card ≤ W.card + G + 0
    rw [Finset.union_empty, Nat.add_zero]
    exact hG W
  | _, env, deps, G, W, .const b next, hG => by
    obtain ⟨hC, hU⟩ := liftFinset_props deps ∅ W
    have ih := next.branchDeps_card_le_combineCount_aux read percept
      (snocWire env b) (snocWire deps ∅) G (W.image Fin.castSucc) (gateBounded_snoc_empty hG)
    rw [hC, hU] at ih
    exact ih
  | _, env, deps, G, W, .probeObs idx next, hG => by
    obtain ⟨hC, hU⟩ := liftFinset_props deps ({Sum.inl idx} : Finset (Idx ⊕ PolyAction iface)) W
    have ih := next.branchDeps_card_le_combineCount_aux read percept
      (snocWire env (read percept idx))
      (snocWire deps ({Sum.inl idx} : Finset (Idx ⊕ PolyAction iface))) G (W.image Fin.castSucc)
      (gateBounded_snoc_singleton hG (Sum.inl idx : Idx ⊕ PolyAction iface))
    rw [hC, hU] at ih
    exact ih
  | _, env, deps, G, W, .probeMask a next, hG => by
    obtain ⟨hC, hU⟩ := liftFinset_props deps ({Sum.inr a} : Finset (Idx ⊕ PolyAction iface)) W
    have ih := next.branchDeps_card_le_combineCount_aux read percept
      (snocWire env percept.available.allowed[a])
      (snocWire deps ({Sum.inr a} : Finset (Idx ⊕ PolyAction iface))) G (W.image Fin.castSucc)
      (gateBounded_snoc_singleton hG (Sum.inr a : Idx ⊕ PolyAction iface))
    rw [hC, hU] at ih
    exact ih
  | _, env, deps, G, W, .gate1 op u next, hG => by
    obtain ⟨hC, hU⟩ := liftFinset_props deps (deps u) W
    have ih := next.branchDeps_card_le_combineCount_aux read percept
      (snocWire env (op (env u))) (snocWire deps (deps u)) G (W.image Fin.castSucc)
      (gateBounded_snoc_wire hG u)
    rw [hC, hU] at ih
    exact ih
  | _, env, deps, G, W, .gate2 op u v next, hG => by
    obtain ⟨hC, hU⟩ := liftFinset_props deps (deps u ∪ deps v) W
    have ih := next.branchDeps_card_le_combineCount_aux read percept
      (snocWire env (op (env u) (env v))) (snocWire deps (deps u ∪ deps v)) (G + 1)
      (W.image Fin.castSucc) (gateBounded_snoc_union hG u v)
    rw [hC, hU] at ih
    change (W.biUnion deps ∪ next.branchDeps read percept _ _).card ≤
      W.card + G + (next.combineCount read percept _ + 1)
    omega
  | _, env, deps, G, W, .branch u onFalse onTrue, hG => by
    have hIns : (insert u W).card ≤ W.card + 1 := Finset.card_insert_le u W
    have hEqU : ∀ B : Finset (Idx ⊕ PolyAction iface),
        W.biUnion deps ∪ (deps u ∪ B) = (insert u W).biUnion deps ∪ B := by
      intro B
      rw [Finset.biUnion_insert, ← Finset.union_assoc, Finset.union_comm (W.biUnion deps) (deps u)]
    by_cases hb : env u = true
    · have ih := onTrue.branchDeps_card_le_combineCount_aux read percept env deps G (insert u W) hG
      simp only [CircuitTree.branchDeps, CircuitTree.combineCount, hb, ↓reduceIte]
      rw [hEqU]
      omega
    · have ih := onFalse.branchDeps_card_le_combineCount_aux read percept env deps G (insert u W) hG
      have hFalse : env u = false := Bool.eq_false_iff.mpr hb
      simp only [CircuitTree.branchDeps, CircuitTree.combineCount, hFalse, Bool.false_eq_true,
        ↓reduceIte]
      rw [hEqU]
      omega

theorem CircuitTree.branchDeps_card_le_combineCount {iface : PolyInterface} {Idx Ans : Type}
    [DecidableEq Idx] (read : PolyPercept iface → Idx → Bool) (percept : PolyPercept iface)
    (tree : CircuitTree iface Idx Ans 0) :
    (tree.branchDeps read percept Fin.elim0 Fin.elim0).card ≤
      tree.combineCount read percept Fin.elim0 := by
  have hG0 : GateBounded (Fin.elim0 : Fin 0 → Finset (Idx ⊕ PolyAction iface)) 0 := fun W => by
    have hEmpty : W = ∅ := by
      ext i
      exact Fin.elim0 i
    subst hEmpty
    simp
  have h := tree.branchDeps_card_le_combineCount_aux read percept Fin.elim0 Fin.elim0 0 ∅ hG0
  simpa using h

theorem CircuitTree.two_mul_branchDeps_card_le_ops {iface : PolyInterface} {Idx Ans : Type}
    [DecidableEq Idx] (read : PolyPercept iface → Idx → Bool) (percept : PolyPercept iface)
    (tree : CircuitTree iface Idx Ans 0) :
    2 * (tree.branchDeps read percept Fin.elim0 Fin.elim0).card ≤
      tree.ops read percept Fin.elim0 := by
  have hP := tree.branchDeps_card_le_probeCount read percept
  have hC := tree.branchDeps_card_le_combineCount read percept
  have hSum := tree.probeCount_add_combineCount_le_ops read percept Fin.elim0
  omega

def circuitStepCosted {iface : PolyInterface} {Idx Memory : Type}
    (read : PolyPercept iface → Idx → Bool)
    (step : Memory → CircuitTree iface Idx (PolyAction iface × Memory) 0)
    (memory : Memory) (percept : PolyPercept iface) :
    CostedWith CircuitSite (PolyAction iface × Memory) :=
  (step memory).toCosted read percept Fin.elim0 >>= fun res =>
    legalizeActionCosted .legalize percept.available res.1 >>= fun act =>
      CostedWith.pure (act, res.2)

theorem circuitStepCosted_val {iface : PolyInterface} {Idx Memory : Type}
    (read : PolyPercept iface → Idx → Bool)
    (step : Memory → CircuitTree iface Idx (PolyAction iface × Memory) 0)
    (memory : Memory) (percept : PolyPercept iface) :
    (circuitStepCosted read step memory percept).val =
      (legalizeAction percept.available ((step memory).eval read percept Fin.elim0).1,
        ((step memory).eval read percept Fin.elim0).2) := by
  unfold circuitStepCosted
  rw [CostedWith.bind_val, CircuitTree.toCosted_val, CostedWith.bind_val,
    legalizeActionCosted_val, CostedWith.pure_val]

theorem circuitStepCosted_work_unit_iff {iface : PolyInterface} {Idx Memory : Type}
    (read : PolyPercept iface → Idx → Bool)
    (step : Memory → CircuitTree iface Idx (PolyAction iface × Memory) 0)
    (memory : Memory) (percept : PolyPercept iface) (w : Nat) :
    (circuitStepCosted read step memory percept).work (fun _ => 1) w ↔
      w = (step memory).ops read percept Fin.elim0 +
        legalizeReads percept.available ((step memory).eval read percept Fin.elim0).1 := by
  unfold circuitStepCosted
  refine (CostedWith.bind_work _ _ (fun _ => 1) w).trans ?_
  constructor
  · rintro ⟨here, later, hHere, hLater, hEq⟩
    have hH := ((step memory).toCosted_work_unit_iff read percept Fin.elim0 here).mp hHere
    rw [CircuitTree.toCosted_val] at hLater
    obtain ⟨leg, tail, hLeg, hTail, hLaterEq⟩ :=
      (CostedWith.bind_work _ _ (fun _ => 1) later).mp hLater
    have hL := (legalizeActionCosted_work_iff CircuitSite.legalize
      percept.available _ (fun _ => 1) leg).mp hLeg
    have hT := (CostedWith.pure_work _ (fun _ => 1) tail).mp hTail
    omega
  · intro hEq
    refine ⟨(step memory).ops read percept Fin.elim0,
      legalizeReads percept.available ((step memory).eval read percept Fin.elim0).1,
      ((step memory).toCosted_work_unit_iff read percept Fin.elim0 _).mpr rfl, ?_, hEq⟩
    rw [CircuitTree.toCosted_val]
    refine (CostedWith.bind_work _ _ (fun _ => 1) _).mpr ?_
    exact ⟨legalizeReads percept.available ((step memory).eval read percept Fin.elim0).1, 0,
      (legalizeActionCosted_work_iff CircuitSite.legalize percept.available _ (fun _ => 1) _).mpr
        (Nat.mul_one _).symm,
      (CostedWith.pure_work _ (fun _ => 1) 0).mpr rfl, (Nat.add_zero _).symm⟩

theorem circuitStepCosted_within_unit_iff {iface : PolyInterface} {Idx Memory : Type}
    (read : PolyPercept iface → Idx → Bool)
    (step : Memory → CircuitTree iface Idx (PolyAction iface × Memory) 0)
    (memory : Memory) (percept : PolyPercept iface) (bound : Nat) :
    (circuitStepCosted read step memory percept).Within (fun _ => 1) bound ↔
      (step memory).ops read percept Fin.elim0 +
        legalizeReads percept.available ((step memory).eval read percept Fin.elim0).1 ≤ bound := by
  constructor
  · intro hWithin
    exact hWithin _ ((circuitStepCosted_work_unit_iff read step memory percept _).mpr rfl)
  · intro hLe w hW
    rw [(circuitStepCosted_work_unit_iff read step memory percept w).mp hW]
    exact hLe

structure CircuitWorkAgent (iface : PolyInterface) (Idx : Type)
    (read : PolyPercept iface → Idx → Bool) where
  Memory : Type
  initial : Memory
  step : Memory → CircuitTree iface Idx (PolyAction iface × Memory) 0
  maxWorkPerStep : Nat
  workBounded : ∀ memory percept,
    (step memory).ops read percept Fin.elim0 +
      legalizeReads percept.available ((step memory).eval read percept Fin.elim0).1 ≤
      maxWorkPerStep

def CircuitWorkAgent.toCostedPolyAgent {iface : PolyInterface} {Idx : Type}
    {read : PolyPercept iface → Idx → Bool}
    (ca : CircuitWorkAgent iface Idx read) : CostedPolyAgent iface where
  agent :=
    { Memory := ca.Memory
      initial := ca.initial
      act memory percept :=
        let res := (ca.step memory).eval read percept Fin.elim0
        (legalizeAction percept.available res.1, res.2)
      legal _ percept := legalizeAction_legal percept.available _ }
  costSite := CircuitSite
  stepCosted := circuitStepCosted read ca.step
  stepMatches := circuitStepCosted_val read ca.step

theorem CircuitWorkAgent.toCostedPolyAgent_workWithin_iff {iface : PolyInterface} {Idx : Type}
    {read : PolyPercept iface → Idx → Bool}
    (ca : CircuitWorkAgent iface Idx read) (bound : Nat) :
    WorkWithin ca.toCostedPolyAgent bound ↔
      ∀ memory percept,
        (ca.step memory).ops read percept Fin.elim0 +
          legalizeReads percept.available ((ca.step memory).eval read percept Fin.elim0).1 ≤
          bound := by
  constructor
  · intro hWithin memory percept
    exact (circuitStepCosted_within_unit_iff read ca.step memory percept bound).mp
      (hWithin memory percept)
  · intro hB memory percept
    exact (circuitStepCosted_within_unit_iff read ca.step memory percept bound).mpr
      (hB memory percept)

theorem CircuitWorkAgent.toCostedPolyAgent_workWithin {iface : PolyInterface} {Idx : Type}
    {read : PolyPercept iface → Idx → Bool}
    (ca : CircuitWorkAgent iface Idx read) :
    WorkWithin ca.toCostedPolyAgent ca.maxWorkPerStep :=
  (ca.toCostedPolyAgent_workWithin_iff ca.maxWorkPerStep).mpr ca.workBounded

def CircuitWorkAgent.toPolyWorkAgent {iface : PolyInterface} {Idx : Type}
    {read : PolyPercept iface → Idx → Bool}
    (ca : CircuitWorkAgent iface Idx read) : PolyWorkAgent iface where
  toCostedPolyAgent := ca.toCostedPolyAgent
  maxWorkPerStep := ca.maxWorkPerStep
  workWithin := ca.toCostedPolyAgent_workWithin

def CircuitWorkAgent.weaken {iface : PolyInterface} {Idx : Type}
    {read : PolyPercept iface → Idx → Bool}
    (ca : CircuitWorkAgent iface Idx read) {bound : Nat}
    (hLe : ca.maxWorkPerStep ≤ bound) : CircuitWorkAgent iface Idx read where
  Memory := ca.Memory
  initial := ca.initial
  step := ca.step
  maxWorkPerStep := bound
  workBounded memory percept := (ca.workBounded memory percept).trans hLe

def CircuitWorkAgent.resume {iface : PolyInterface} {Idx : Type}
    {read : PolyPercept iface → Idx → Bool}
    (ca : CircuitWorkAgent iface Idx read) (memory : ca.Memory) :
    CircuitWorkAgent iface Idx read where
  Memory := ca.Memory
  initial := memory
  step := ca.step
  maxWorkPerStep := ca.maxWorkPerStep
  workBounded := ca.workBounded

theorem CircuitWorkAgent.toCostedPolyAgent_resourceBounded {iface : PolyInterface} {Idx : Type}
    {read : PolyPercept iface → Idx → Bool}
    (ca : CircuitWorkAgent iface Idx read) {budget : PolyResourceBudget}
    (hCodec : PolyCodecWithin ca.toCostedPolyAgent.agent budget.maxBytes budget.maxEncodeWork
      budget.maxDecodeWork budget.maxMemoryBytes)
    (hWork : ca.maxWorkPerStep ≤ budget.maxWorkPerStep) :
    ResourceBoundedPolyAgent ca.toCostedPolyAgent budget :=
  ⟨hCodec, ca.toCostedPolyAgent_workWithin.mono hWork⟩

structure CircuitCode (iface : PolyInterface) (Idx : Type) where
  memStates : Nat
  initial : Fin (memStates + 1)
  step : Fin (memStates + 1) → CircuitTree iface Idx (PolyAction iface × Fin (memStates + 1)) 0

def CircuitCode.toCostedPolyAgent {iface : PolyInterface} {Idx : Type}
    (read : PolyPercept iface → Idx → Bool) (code : CircuitCode iface Idx) :
    CostedPolyAgent iface where
  agent :=
    { Memory := Fin (code.memStates + 1)
      initial := code.initial
      act memory percept :=
        let res := (code.step memory).eval read percept Fin.elim0
        (legalizeAction percept.available res.1, res.2)
      legal _ percept := legalizeAction_legal percept.available _ }
  costSite := CircuitSite
  stepCosted := circuitStepCosted read code.step
  stepMatches := circuitStepCosted_val read code.step

def CircuitCode.toCircuitWorkAgent {iface : PolyInterface} {Idx : Type}
    (read : PolyPercept iface → Idx → Bool) (code : CircuitCode iface Idx)
    (maxWorkPerStep : Nat)
    (hBound : ∀ memory percept,
      (code.step memory).ops read percept Fin.elim0 +
        legalizeReads percept.available ((code.step memory).eval read percept Fin.elim0).1 ≤
        maxWorkPerStep) :
    CircuitWorkAgent iface Idx read where
  Memory := Fin (code.memStates + 1)
  initial := code.initial
  step := code.step
  maxWorkPerStep := maxWorkPerStep
  workBounded := hBound

theorem CircuitCode.toCircuitWorkAgent_toCostedPolyAgent {iface : PolyInterface} {Idx : Type}
    (read : PolyPercept iface → Idx → Bool) (code : CircuitCode iface Idx)
    (maxWorkPerStep : Nat)
    (hBound : ∀ memory percept,
      (code.step memory).ops read percept Fin.elim0 +
        legalizeReads percept.available ((code.step memory).eval read percept Fin.elim0).1 ≤
        maxWorkPerStep) :
    (code.toCircuitWorkAgent read maxWorkPerStep hBound).toCostedPolyAgent =
      code.toCostedPolyAgent read :=
  rfl

theorem CircuitCode.workWithin_iff {iface : PolyInterface} {Idx : Type}
    (read : PolyPercept iface → Idx → Bool) (code : CircuitCode iface Idx) (bound : Nat) :
    WorkWithin (code.toCostedPolyAgent read) bound ↔
      ∀ memory percept,
        (code.step memory).ops read percept Fin.elim0 +
          legalizeReads percept.available ((code.step memory).eval read percept Fin.elim0).1 ≤
          bound := by
  constructor
  · intro hWithin memory percept
    exact (circuitStepCosted_within_unit_iff read code.step memory percept bound).mp
      (hWithin memory percept)
  · intro hB memory percept
    exact (circuitStepCosted_within_unit_iff read code.step memory percept bound).mpr
      (hB memory percept)

def circuitWorkClass (iface : PolyInterface) (Idx : Type)
    (read : PolyPercept iface → Idx → Bool) : CostedPolyClass iface where
  Code := CircuitCode iface Idx
  decode := CircuitCode.toCostedPolyAgent read

theorem CircuitWorkAgent.exists_circuitCode_bisim_same_budget {iface : PolyInterface} {Idx : Type}
    {read : PolyPercept iface → Idx → Bool}
    (ca : CircuitWorkAgent iface Idx read)
    {maxBytes maxEnc maxDec maxMem : Nat}
    (hCodec : PolyCodecWithin ca.toCostedPolyAgent.agent maxBytes maxEnc maxDec maxMem) :
    ∃ code : CircuitCode iface Idx,
      code.memStates + 1 ≤ 2 ^ (8 * maxBytes) ∧
      PolyCodecWithin (code.toCostedPolyAgent read).agent maxBytes maxEnc maxDec maxMem ∧
      WorkWithin (code.toCostedPolyAgent read) ca.maxWorkPerStep ∧
      WithinCostedPolyClass (circuitWorkClass iface Idx read)
        ⟨maxBytes, maxEnc, maxDec, maxMem, ca.maxWorkPerStep⟩ (code.toCostedPolyAgent read) ∧
      ∀ (world : PolyWorld iface) (start : world.State) (time : Nat),
        PolyKernel.stateAt world (code.toCostedPolyAgent read).agent start time =
          PolyKernel.stateAt world ca.toCostedPolyAgent.agent start time ∧
        PolyKernel.actionAt world (code.toCostedPolyAgent read).agent start time =
          PolyKernel.actionAt world ca.toCostedPolyAgent.agent start time := by
  rcases hCodec with ⟨σ, codec, hB, hE, hD, hM, hBM⟩
  obtain ⟨memStates, ⟨e⟩, hCardLe⟩ := exists_exactEquiv_of_exactCodec ca.initial codec
  let code : CircuitCode iface Idx :=
    { memStates := memStates
      initial := e ca.initial
      step s := (ca.step (e.symm s)).map (fun res => (res.1, e res.2)) }
  have hSizeBound : code.memStates + 1 ≤ 2 ^ (8 * maxBytes) := by
    rw [two_pow_eight_mul]
    exact Nat.le_trans hCardLe (Nat.pow_le_pow_right (by decide) hB)
  have hCodeCodec : PolyCodecWithin (code.toCostedPolyAgent read).agent
      maxBytes maxEnc maxDec maxMem :=
    ⟨σ, ExactCodec.mapEquiv codec e, hB, hE, hD, hM, hBM⟩
  have hWork : WorkWithin (code.toCostedPolyAgent read) ca.maxWorkPerStep := by
    refine (code.workWithin_iff read ca.maxWorkPerStep).mpr fun s percept => ?_
    change ((ca.step (e.symm s)).map (fun res => (res.1, e res.2))).ops read percept Fin.elim0 +
        legalizeReads percept.available
          (((ca.step (e.symm s)).map (fun res => (res.1, e res.2))).eval
            read percept Fin.elim0).1 ≤ ca.maxWorkPerStep
    rw [CircuitTree.map_ops, CircuitTree.map_eval]
    exact ca.workBounded (e.symm s) percept
  have hStepEq : ∀ m percept,
      (code.step (e m)).eval read percept Fin.elim0 =
        (((ca.step m).eval read percept Fin.elim0).1,
          e ((ca.step m).eval read percept Fin.elim0).2) := by
    intro m percept
    change ((ca.step (e.symm (e m))).map _).eval read percept Fin.elim0 = _
    rw [e.symm_apply_apply, CircuitTree.map_eval]
  have hLoop : ∀ (world : PolyWorld iface) (start : world.State) (time : Nat),
      PolyKernel.loop world (code.toCostedPolyAgent read).agent start time =
        ((PolyKernel.loop world ca.toCostedPolyAgent.agent start time).1,
          e (PolyKernel.loop world ca.toCostedPolyAgent.agent start time).2) := by
    intro world start time
    induction time with
    | zero => rfl
    | succ time ih =>
      change PolyKernel.interact world (code.toCostedPolyAgent read).agent
          (PolyKernel.loop world (code.toCostedPolyAgent read).agent start time) =
        ((PolyKernel.interact world ca.toCostedPolyAgent.agent
            (PolyKernel.loop world ca.toCostedPolyAgent.agent start time)).1,
          e (PolyKernel.interact world ca.toCostedPolyAgent.agent
            (PolyKernel.loop world ca.toCostedPolyAgent.agent start time)).2)
      rw [ih]
      generalize PolyKernel.loop world ca.toCostedPolyAgent.agent start time = pair
      simp only [PolyKernel.interact, CircuitCode.toCostedPolyAgent,
        CircuitWorkAgent.toCostedPolyAgent]
      rw [hStepEq pair.2 (world.percept pair.1)]
  refine ⟨code, hSizeBound, hCodeCodec, hWork, ⟨⟨hCodeCodec, hWork⟩, code, rfl⟩,
    fun world start time => ?_⟩
  have hL := hLoop world start time
  constructor
  · exact congrArg Prod.fst hL
  · unfold PolyKernel.actionAt PolyKernel.memoryAt PolyKernel.perceptAt PolyKernel.stateAt
    rw [hL]
    simp only [CircuitCode.toCostedPolyAgent, CircuitWorkAgent.toCostedPolyAgent, hStepEq _ _]

def singletonMask (maxActions : Word.Count) (j : Fin maxActions.word.toNat) :
    ActionMask maxActions where
  allowed := Vector.ofFn fun i : Fin maxActions.word.toNat => decide (i = j)
  nonempty := ⟨j, by simp⟩

theorem singletonMask_allowed {maxActions : Word.Count} (j i : Fin maxActions.word.toNat) :
    (singletonMask maxActions j).allowed[i] = decide (i = j) := by
  change (Vector.ofFn (fun k : Fin maxActions.word.toNat => decide (k = j)))[i.val] = _
  rw [Vector.getElem_ofFn]

theorem singletonMask_firstLegal {maxActions : Word.Count} (j : Fin maxActions.word.toNat) :
    (singletonMask maxActions j).firstLegal = j := by
  have hAllowed := (singletonMask maxActions j).firstLegal_allowed
  rw [singletonMask_allowed] at hAllowed
  exact decide_eq_true_eq.mp hAllowed

def singletonMaskPercept (iface : PolyInterface) (j : PolyAction iface) : PolyPercept iface where
  obs := (defaultPolyPercept iface).obs
  available := singletonMask iface.maxActions j
  reward := .zero
  signals := (defaultPolyPercept iface).signals

private def evalWithOracle {iface : PolyInterface} {Idx Ans : Type}
    (obsVal : Idx → Bool) (maskVal : PolyAction iface → Bool) :
    {n : Nat} → (Fin n → Bool) → CircuitTree iface Idx Ans n → Ans
  | _, _, .halt value => value
  | _, env, .const b next => evalWithOracle obsVal maskVal (snocWire env b) next
  | _, env, .probeObs idx next => evalWithOracle obsVal maskVal (snocWire env (obsVal idx)) next
  | _, env, .probeMask a next => evalWithOracle obsVal maskVal (snocWire env (maskVal a)) next
  | _, env, .gate1 op u next => evalWithOracle obsVal maskVal (snocWire env (op (env u))) next
  | _, env, .gate2 op u v next =>
    evalWithOracle obsVal maskVal (snocWire env (op (env u) (env v))) next
  | _, env, .branch u onFalse onTrue =>
    if env u then evalWithOracle obsVal maskVal env onTrue
    else evalWithOracle obsVal maskVal env onFalse

private def opsWithOracle {iface : PolyInterface} {Idx Ans : Type}
    (obsVal : Idx → Bool) (maskVal : PolyAction iface → Bool) :
    {n : Nat} → (Fin n → Bool) → CircuitTree iface Idx Ans n → Nat
  | _, _, .halt _ => 0
  | _, env, .const b next => opsWithOracle obsVal maskVal (snocWire env b) next + 1
  | _, env, .probeObs idx next =>
    opsWithOracle obsVal maskVal (snocWire env (obsVal idx)) next + 1
  | _, env, .probeMask a next =>
    opsWithOracle obsVal maskVal (snocWire env (maskVal a)) next + 1
  | _, env, .gate1 op u next => opsWithOracle obsVal maskVal (snocWire env (op (env u))) next + 1
  | _, env, .gate2 op u v next =>
    opsWithOracle obsVal maskVal (snocWire env (op (env u) (env v))) next + 1
  | _, env, .branch u onFalse onTrue =>
    (if env u then opsWithOracle obsVal maskVal env onTrue
      else opsWithOracle obsVal maskVal env onFalse) + 1

private def maskProbesWithOracle {iface : PolyInterface} {Idx Ans : Type}
    (obsVal : Idx → Bool) (maskVal : PolyAction iface → Bool) :
    {n : Nat} → (Fin n → Bool) → CircuitTree iface Idx Ans n → Finset (PolyAction iface)
  | _, _, .halt _ => ∅
  | _, env, .const b next => maskProbesWithOracle obsVal maskVal (snocWire env b) next
  | _, env, .probeObs idx next =>
    maskProbesWithOracle obsVal maskVal (snocWire env (obsVal idx)) next
  | _, env, .probeMask a next =>
    insert a (maskProbesWithOracle obsVal maskVal (snocWire env (maskVal a)) next)
  | _, env, .gate1 op u next =>
    maskProbesWithOracle obsVal maskVal (snocWire env (op (env u))) next
  | _, env, .gate2 op u v next =>
    maskProbesWithOracle obsVal maskVal (snocWire env (op (env u) (env v))) next
  | _, env, .branch u onFalse onTrue =>
    if env u then maskProbesWithOracle obsVal maskVal env onTrue
    else maskProbesWithOracle obsVal maskVal env onFalse

private theorem allFalse_trace_match {iface : PolyInterface} {Idx Ans : Type}
    (read : PolyPercept iface → Idx → Bool) (obsVal : Idx → Bool)
    (j : PolyAction iface) (hObs : ∀ idx, read (singletonMaskPercept iface j) idx = obsVal idx) :
    ∀ {n : Nat} (env : Fin n → Bool) (tree : CircuitTree iface Idx Ans n),
      j ∉ maskProbesWithOracle obsVal (fun _ => false) env tree →
      tree.eval read (singletonMaskPercept iface j) env =
          evalWithOracle obsVal (fun _ => false) env tree ∧
        tree.ops read (singletonMaskPercept iface j) env =
          opsWithOracle obsVal (fun _ => false) env tree
  | _, _, .halt _, _ => ⟨rfl, rfl⟩
  | _, env, .const b next, hNot => by
    obtain ⟨hE, hO⟩ := allFalse_trace_match read obsVal j hObs (snocWire env b) next hNot
    exact ⟨hE, congrArg Nat.succ hO⟩
  | _, env, .probeObs idx next, hNot => by
    have hEq := hObs idx
    obtain ⟨hE, hO⟩ := allFalse_trace_match read obsVal j hObs (snocWire env (obsVal idx)) next hNot
    exact ⟨by simp [CircuitTree.eval, evalWithOracle, hEq, hE],
      by simp [CircuitTree.ops, opsWithOracle, hEq, hO]⟩
  | _, env, .probeMask a next, hNot => by
    have hNe : j ≠ a := fun eq => hNot (by simp [maskProbesWithOracle, eq])
    have hSub : j ∉ maskProbesWithOracle obsVal (fun _ => false) (snocWire env false) next :=
      fun hMem => hNot (Finset.mem_insert_of_mem hMem)
    have hMaskFalse : (singletonMaskPercept iface j).available.allowed[a] = false := by
      change (singletonMask iface.maxActions j).allowed[a] = false
      rw [singletonMask_allowed]
      exact decide_eq_false hNe.symm
    obtain ⟨hE, hO⟩ := allFalse_trace_match read obsVal j hObs (snocWire env false) next hSub
    exact ⟨by simp [CircuitTree.eval, evalWithOracle, hMaskFalse, hE],
      by simp [CircuitTree.ops, opsWithOracle, hMaskFalse, hO]⟩
  | _, env, .gate1 op u next, hNot => by
    obtain ⟨hE, hO⟩ :=
      allFalse_trace_match read obsVal j hObs (snocWire env (op (env u))) next hNot
    exact ⟨hE, congrArg Nat.succ hO⟩
  | _, env, .gate2 op u v next, hNot => by
    obtain ⟨hE, hO⟩ :=
      allFalse_trace_match read obsVal j hObs (snocWire env (op (env u) (env v))) next hNot
    exact ⟨hE, congrArg Nat.succ hO⟩
  | _, env, .branch u onFalse onTrue, hNot => by
    by_cases hb : env u = true
    · have hSub : j ∉ maskProbesWithOracle obsVal (fun _ => false) env onTrue := by
        simpa [maskProbesWithOracle, hb] using hNot
      obtain ⟨hE, hO⟩ := allFalse_trace_match read obsVal j hObs env onTrue hSub
      exact ⟨by simp [CircuitTree.eval, evalWithOracle, hb, hE],
        by simp [CircuitTree.ops, opsWithOracle, hb, hO]⟩
    · have hSub : j ∉ maskProbesWithOracle obsVal (fun _ => false) env onFalse := by
        simpa [maskProbesWithOracle, hb] using hNot
      obtain ⟨hE, hO⟩ := allFalse_trace_match read obsVal j hObs env onFalse hSub
      exact ⟨by simp [CircuitTree.eval, evalWithOracle, hb, hE],
        by simp [CircuitTree.ops, opsWithOracle, hb, hO]⟩

private theorem maskProbes_card_le_ops {iface : PolyInterface} {Idx Ans : Type}
    (obsVal : Idx → Bool) (maskVal : PolyAction iface → Bool) :
    ∀ {n : Nat} (env : Fin n → Bool) (tree : CircuitTree iface Idx Ans n),
      (maskProbesWithOracle obsVal maskVal env tree).card ≤
        opsWithOracle obsVal maskVal env tree
  | _, _, .halt _ => Nat.le_refl 0
  | _, env, .const b next =>
    Nat.le_trans (maskProbes_card_le_ops obsVal maskVal (snocWire env b) next) (Nat.le_succ _)
  | _, env, .probeObs idx next =>
    Nat.le_trans (maskProbes_card_le_ops obsVal maskVal (snocWire env (obsVal idx)) next)
      (Nat.le_succ _)
  | _, env, .probeMask a next => by
    have ih := maskProbes_card_le_ops obsVal maskVal (snocWire env (maskVal a)) next
    have hIns := Finset.card_insert_le a (maskProbesWithOracle obsVal maskVal
      (snocWire env (maskVal a)) next)
    simp only [maskProbesWithOracle, opsWithOracle]
    omega
  | _, env, .gate1 op u next =>
    Nat.le_trans (maskProbes_card_le_ops obsVal maskVal (snocWire env (op (env u))) next)
      (Nat.le_succ _)
  | _, env, .gate2 op u v next =>
    Nat.le_trans (maskProbes_card_le_ops obsVal maskVal (snocWire env (op (env u) (env v))) next)
      (Nat.le_succ _)
  | _, env, .branch u onFalse onTrue => by
    simp only [maskProbesWithOracle, opsWithOracle]
    split
    · exact Nat.le_trans (maskProbes_card_le_ops obsVal maskVal env onTrue) (Nat.le_succ _)
    · exact Nat.le_trans (maskProbes_card_le_ops obsVal maskVal env onFalse) (Nat.le_succ _)

private theorem allFalse_prefix_dichotomy {iface : PolyInterface} {Idx Ans : Type}
    (read : PolyPercept iface → Idx → Bool) (obsVal : Idx → Bool)
    (hObs : ∀ j idx, read (singletonMaskPercept iface j) idx = obsVal idx) :
    ∀ {n : Nat} (env : Fin n → Bool) (tree : CircuitTree iface Idx Ans n) (budget : Nat),
      opsWithOracle obsVal (fun _ => false) env tree ≤ budget ∨
      ∃ S : Finset (PolyAction iface), S.card ≤ budget ∧
        ∀ j : PolyAction iface, j ∉ S →
          budget < tree.ops read (singletonMaskPercept iface j) env
  | _, _, .halt _, _ => Or.inl (Nat.zero_le _)
  | _, env, .const b next, budget => by
    cases budget with
    | zero =>
      exact Or.inr ⟨∅, Nat.le_refl 0, fun _ _ => Nat.succ_pos _⟩
    | succ k =>
      rcases allFalse_prefix_dichotomy read obsVal hObs (snocWire env b) next k with
        hLe | ⟨S, hC, hGt⟩
      · exact Or.inl (Nat.succ_le_succ hLe)
      · exact Or.inr ⟨S, Nat.le_trans hC (Nat.le_succ k), fun j hj => Nat.succ_lt_succ (hGt j hj)⟩
  | _, env, .probeObs idx next, budget => by
    cases budget with
    | zero =>
      exact Or.inr ⟨∅, Nat.le_refl 0, fun _ _ => Nat.succ_pos _⟩
    | succ k =>
      rcases allFalse_prefix_dichotomy read obsVal hObs (snocWire env (obsVal idx)) next k with
        hLe | ⟨S, hC, hGt⟩
      · exact Or.inl (Nat.succ_le_succ hLe)
      · refine Or.inr ⟨S, Nat.le_trans hC (Nat.le_succ k), fun j hj => ?_⟩
        simp only [CircuitTree.ops, hObs j idx]
        exact Nat.succ_lt_succ (hGt j hj)
  | _, env, .probeMask a next, budget => by
    cases budget with
    | zero =>
      exact Or.inr ⟨∅, Nat.le_refl 0, fun _ _ => Nat.succ_pos _⟩
    | succ k =>
      rcases allFalse_prefix_dichotomy read obsVal hObs (snocWire env false) next k with
        hLe | ⟨S, hC, hGt⟩
      · exact Or.inl (Nat.succ_le_succ hLe)
      · refine Or.inr ⟨insert a S, Nat.le_trans (Finset.card_insert_le a S) (Nat.succ_le_succ hC),
          fun j hj => ?_⟩
        have hNe : j ≠ a := fun eq => hj (eq ▸ Finset.mem_insert_self a S)
        have hNotS : j ∉ S := fun hMem => hj (Finset.mem_insert_of_mem hMem)
        have hMaskFalse : (singletonMaskPercept iface j).available.allowed[a] = false := by
          change (singletonMask iface.maxActions j).allowed[a] = false
          rw [singletonMask_allowed]
          exact decide_eq_false hNe.symm
        simp only [CircuitTree.ops, hMaskFalse]
        exact Nat.succ_lt_succ (hGt j hNotS)
  | _, env, .gate1 op u next, budget => by
    cases budget with
    | zero =>
      exact Or.inr ⟨∅, Nat.le_refl 0, fun _ _ => Nat.succ_pos _⟩
    | succ k =>
      rcases allFalse_prefix_dichotomy read obsVal hObs (snocWire env (op (env u))) next k with
        hLe | ⟨S, hC, hGt⟩
      · exact Or.inl (Nat.succ_le_succ hLe)
      · exact Or.inr ⟨S, Nat.le_trans hC (Nat.le_succ k), fun j hj => Nat.succ_lt_succ (hGt j hj)⟩
  | _, env, .gate2 op u v next, budget => by
    cases budget with
    | zero =>
      exact Or.inr ⟨∅, Nat.le_refl 0, fun _ _ => Nat.succ_pos _⟩
    | succ k =>
      rcases allFalse_prefix_dichotomy read obsVal hObs (snocWire env (op (env u) (env v))) next k
        with hLe | ⟨S, hC, hGt⟩
      · exact Or.inl (Nat.succ_le_succ hLe)
      · exact Or.inr ⟨S, Nat.le_trans hC (Nat.le_succ k), fun j hj => Nat.succ_lt_succ (hGt j hj)⟩
  | _, env, .branch u onFalse onTrue, budget => by
    cases budget with
    | zero =>
      exact Or.inr ⟨∅, Nat.le_refl 0, fun _ _ => Nat.succ_pos _⟩
    | succ k =>
      by_cases hb : env u = true
      · rcases allFalse_prefix_dichotomy read obsVal hObs env onTrue k with hLe | ⟨S, hC, hGt⟩
        · exact Or.inl (by simpa [opsWithOracle, hb] using Nat.succ_le_succ hLe)
        · exact Or.inr ⟨S, Nat.le_trans hC (Nat.le_succ k), fun j hj => by
            simpa [CircuitTree.ops, hb] using Nat.succ_lt_succ (hGt j hj)⟩
      · rcases allFalse_prefix_dichotomy read obsVal hObs env onFalse k with hLe | ⟨S, hC, hGt⟩
        · exact Or.inl (by simpa [opsWithOracle, hb] using Nat.succ_le_succ hLe)
        · exact Or.inr ⟨S, Nat.le_trans hC (Nat.le_succ k), fun j hj => by
            simpa [CircuitTree.ops, hb] using Nat.succ_lt_succ (hGt j hj)⟩

def MaskIndependentProbe {iface : PolyInterface} {Idx : Type}
    (read : PolyPercept iface → Idx → Bool) : Prop :=
  ∀ p₁ p₂ : PolyPercept iface,
    p₁.obs = p₂.obs → p₁.reward = p₂.reward → p₁.signals = p₂.signals →
    ∀ idx, read p₁ idx = read p₂ idx

theorem scalarMaskProbe_maskIndependent (iface : PolyInterface) :
    MaskIndependentProbe (scalarMaskProbe iface) :=
  fun _ _ hObs _ _ idx => by simp [scalarMaskProbe, hObs]

theorem emptyProbe_maskIndependent (iface : PolyInterface) :
    MaskIndependentProbe (fun (_ : PolyPercept iface) (idx : Empty) => idx.elim) :=
  fun _ _ _ _ _ idx => idx.elim

theorem circuitWorkAgent_work_ge_maxActions {iface : PolyInterface} {Idx : Type}
    {read : PolyPercept iface → Idx → Bool} (hIndep : MaskIndependentProbe read)
    (ca : CircuitWorkAgent iface Idx read) :
    iface.maxActions.word.toNat ≤ ca.maxWorkPerStep := by
  let m := iface.maxActions.word.toNat
  have hPos : 0 < m := iface.maxActions.positive
  by_cases hm : m = 1
  · have hB := ca.workBounded ca.initial (defaultPolyPercept iface)
    have hLeg := legalizeReads_ge_one (defaultPolyPercept iface).available
      ((ca.step ca.initial).eval read (defaultPolyPercept iface) Fin.elim0).1
    omega
  · have hm2 : 2 ≤ m := by omega
    let obsVal : Idx → Bool := read (defaultPolyPercept iface)
    have hObs : ∀ j idx, read (singletonMaskPercept iface j) idx = obsVal idx := fun j idx =>
      hIndep (singletonMaskPercept iface j) (defaultPolyPercept iface) rfl rfl rfl idx
    rcases allFalse_prefix_dichotomy read obsVal hObs Fin.elim0 (ca.step ca.initial) (m - 2) with
      hShort | ⟨S, hSCard, hGt⟩
    · let p := opsWithOracle obsVal (fun _ => false) Fin.elim0 (ca.step ca.initial)
      let S := maskProbesWithOracle obsVal (fun _ => false) Fin.elim0 (ca.step ca.initial)
      let a := (evalWithOracle obsVal (fun _ => false) Fin.elim0 (ca.step ca.initial)).1
      have hSLe : S.card ≤ p := maskProbes_card_le_ops obsVal (fun _ => false) Fin.elim0 _
      let T : Finset (Fin m) := Finset.univ \ insert a S
      have hTCard : m - (p + 1) ≤ T.card := by
        have hCardDiff : T.card ≥ Finset.univ.card - (insert a S).card :=
          Finset.le_card_sdiff (insert a S) Finset.univ
        have hUniv : (Finset.univ : Finset (Fin m)).card = m := by simp
        have hIns : (insert a S).card ≤ S.card + 1 := Finset.card_insert_le a S
        omega
      have hTNonempty : T.Nonempty := Finset.card_pos.mp (by omega)
      let j : Fin m := T.max' hTNonempty
      have hjMem : j ∈ T := Finset.max'_mem T hTNonempty
      have hjNotIns : j ∉ insert a S := (Finset.mem_sdiff.mp hjMem).2
      have hjNeA : j ≠ a := fun eq => hjNotIns (eq ▸ Finset.mem_insert_self a S)
      have hjNotS : j ∉ S := fun hMem => hjNotIns (Finset.mem_insert_of_mem hMem)
      have hTSub : T ⊆ Finset.univ.filter (fun x : Fin m => x.val ≤ j.val) := by
        intro x hx
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, Finset.le_max' T x hx⟩
      have hFilterCard :
          (Finset.univ.filter (fun x : Fin m => x.val ≤ j.val)).card = j.val + 1 := by
        have hImg : (Finset.range (j.val + 1)).attach.image
            (fun y =>
              (⟨y.val, Nat.lt_of_lt_of_le (Finset.mem_range.mp y.property) j.isLt⟩ : Fin m)) =
            Finset.univ.filter (fun x : Fin m => x.val ≤ j.val) := by
          ext x
          simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
            Finset.mem_range, Finset.mem_filter, Finset.mem_univ]
          constructor
          · rintro ⟨y, hy, rfl⟩
            dsimp only
            omega
          · intro hLe
            exact ⟨x.val, by omega, Fin.ext rfl⟩
        rw [← hImg, Finset.card_image_of_injective]
        · simp
        · intro x y hEq
          exact Subtype.ext (congrArg Fin.val hEq)
      have hJGe : m ≤ p + j.val + 2 := by
        have hLe := Finset.card_le_card hTSub
        rw [hFilterCard] at hLe
        omega
      obtain ⟨hEval, hOps⟩ := allFalse_trace_match read obsVal j (hObs j) Fin.elim0
        (ca.step ca.initial) hjNotS
      have hB := ca.workBounded ca.initial (singletonMaskPercept iface j)
      have hIllegal : ¬ PolyAction.Legal (singletonMaskPercept iface j).available a := by
        unfold PolyAction.Legal
        change (singletonMask iface.maxActions j).allowed[a] ≠ true
        rw [singletonMask_allowed]
        simp [hjNeA.symm]
      have hLeg : legalizeReads (singletonMaskPercept iface j).available a = j.val + 2 := by
        rw [legalizeReads_of_not_legal hIllegal]
        change (singletonMask iface.maxActions j).firstLegal.val + 2 = j.val + 2
        rw [singletonMask_firstLegal]
      rw [hOps, hEval] at hB
      change p + legalizeReads (singletonMaskPercept iface j).available a ≤ ca.maxWorkPerStep at hB
      rw [hLeg] at hB
      omega
    · have hDiffPos : 0 < (Finset.univ \ S).card := by
        have hCardDiff : (Finset.univ \ S).card ≥ Finset.univ.card - S.card :=
          Finset.le_card_sdiff S Finset.univ
        have hUniv : (Finset.univ : Finset (Fin m)).card = m := by simp
        omega
      obtain ⟨j, hjMem⟩ := Finset.card_pos.mp hDiffPos
      have hjNotS : j ∉ S := (Finset.mem_sdiff.mp hjMem).2
      have hOpsGt := hGt j hjNotS
      have hB := ca.workBounded ca.initial (singletonMaskPercept iface j)
      have hLeg := legalizeReads_ge_one (singletonMaskPercept iface j).available
        ((ca.step ca.initial).eval read (singletonMaskPercept iface j) Fin.elim0).1
      omega

theorem circuitWorkAgent_refused_below_maxActions {iface : PolyInterface} {Idx : Type}
    {read : PolyPercept iface → Idx → Bool} (hIndep : MaskIndependentProbe read)
    (ca : CircuitWorkAgent iface Idx read) {bound : Nat}
    (hLt : bound < iface.maxActions.word.toNat) :
    ¬ WorkWithin ca.toCostedPolyAgent bound := by
  intro hWithin
  have hB := (ca.toCostedPolyAgent_workWithin_iff bound).mp hWithin
  let ca' : CircuitWorkAgent iface Idx read :=
    { Memory := ca.Memory
      initial := ca.initial
      step := ca.step
      maxWorkPerStep := bound
      workBounded := hB }
  have hGe := circuitWorkAgent_work_ge_maxActions hIndep ca'
  dsimp only [ca'] at hGe
  omega

def constLastCircuitCode (iface : PolyInterface) (Idx : Type) : CircuitCode iface Idx where
  memStates := 0
  initial := 0
  step _ := .halt (⟨iface.maxActions.word.toNat - 1,
    Nat.sub_lt iface.maxActions.positive Nat.one_pos⟩, (0 : Fin 1))

theorem constLastCircuitCode_workWithin (iface : PolyInterface) (Idx : Type)
    (read : PolyPercept iface → Idx → Bool) :
    WorkWithin ((constLastCircuitCode iface Idx).toCostedPolyAgent read)
      iface.maxActions.word.toNat := by
  refine ((constLastCircuitCode iface Idx).workWithin_iff read _).mpr fun _ percept => ?_
  have hPos := iface.maxActions.positive
  let lastAct : PolyAction iface :=
    ⟨iface.maxActions.word.toNat - 1, Nat.sub_lt hPos Nat.one_pos⟩
  change 0 + legalizeReads percept.available lastAct ≤ iface.maxActions.word.toNat
  rw [Nat.zero_add]
  by_cases hLegal : PolyAction.Legal percept.available lastAct
  · rw [legalizeReads_of_legal hLegal]
    exact hPos
  · rw [legalizeReads_of_not_legal hLegal]
    have hNe : percept.available.firstLegal ≠ lastAct := by
      intro hEq
      have hAllow := percept.available.firstLegal_allowed
      simp only [hEq] at hAllow
      exact hLegal hAllow
    have hValNe : percept.available.firstLegal.val ≠ iface.maxActions.word.toNat - 1 := fun eq =>
      hNe (Fin.ext eq)
    have hLt := percept.available.firstLegal.isLt
    omega

theorem constLastCircuitCode_resourceBounded (iface : PolyInterface) (Idx : Type)
    (read : PolyPercept iface → Idx → Bool)
    {maxBytes maxEnc maxDec maxMem work : Nat}
    (hEnc : 1 ≤ maxEnc) (hDec : 1 ≤ maxDec) (hWork : iface.maxActions.word.toNat ≤ work) :
    WithinCostedPolyClass (circuitWorkClass iface Idx read)
      ⟨maxBytes, maxEnc, maxDec, maxMem, work⟩
      ((constLastCircuitCode iface Idx).toCostedPolyAgent read) :=
  ⟨⟨⟨Unit, finOneExactCodec, Nat.zero_le maxBytes, hEnc, hDec, Nat.zero_le maxMem, Nat.le_refl 0⟩,
      (constLastCircuitCode_workWithin iface Idx read).mono hWork⟩,
    constLastCircuitCode iface Idx, rfl⟩

theorem circuitWork_maxActions_floor_sharp (iface : PolyInterface) (Idx : Type)
    (read : PolyPercept iface → Idx → Bool) (hIndep : MaskIndependentProbe read) :
    (∀ (ca : CircuitWorkAgent iface Idx read), iface.maxActions.word.toNat ≤ ca.maxWorkPerStep) ∧
      WorkWithin ((constLastCircuitCode iface Idx).toCostedPolyAgent read)
        iface.maxActions.word.toNat :=
  ⟨fun ca => circuitWorkAgent_work_ge_maxActions hIndep ca,
    constLastCircuitCode_workWithin iface Idx read⟩

def maskSmuggleIface : PolyInterface where
  maxActions := ⟨2, by decide⟩
  maxTokens := 0
  maxScalars := 0
  signalCount := 0

theorem maskSmuggleIface_two : 2 ≤ maskSmuggleIface.maxActions.word.toNat := by
  decide

def maskSmugglePercept (b : Bool) (r : Binary32) : PolyPercept maskSmuggleIface where
  obs := (defaultPolyPercept maskSmuggleIface).obs
  available := singletonMask maskSmuggleIface.maxActions (workBitAct maskSmuggleIface_two b)
  reward := r
  signals := #v[]

def maskSmuggleWorld (T : Nat) (stream : Fin T → Bool) : PolyWorld maskSmuggleIface where
  State := Nat × Nat × Bool
  step state action :=
    if h : state.1 < T then
      let hit := decide (action.val = (workBitAct maskSmuggleIface_two (stream ⟨state.1, h⟩)).val)
      (state.1 + 1, state.2.1 + (if hit then 1 else 0), hit)
    else
      (state.1 + 1, state.2.1, false)
  percept state :=
    if h : state.1 < T then
      maskSmugglePercept (stream ⟨state.1, h⟩) (if state.2.2 then ⟨0x3f800000⟩ else .zero)
    else
      defaultPolyPercept maskSmuggleIface

def maskSmuggleScore (T : Nat) (agent : PolyAgent maskSmuggleIface) : Nat :=
  ∑ stream : Fin T → Bool,
    (PolyKernel.stateAt (maskSmuggleWorld T stream) agent (0, 0, false) T).2.1

def zeroWorkSmuggleQueryCode : QueryCode maskSmuggleIface Empty Bool where
  memStates := 0
  initial := 0
  step _ := .done (⟨0, by decide⟩, 0)

theorem zeroWorkSmuggleQueryCode_resourceBounded
    {maxBytes maxEnc maxDec maxMem : Nat} (hEnc : 1 ≤ maxEnc) (hDec : 1 ≤ maxDec) :
    ResourceBoundedPolyAgent
      (zeroWorkSmuggleQueryCode.toCostedPolyAgent (fun _ idx => idx.elim))
      ⟨maxBytes, maxEnc, maxDec, maxMem, 0⟩ :=
  ⟨⟨Unit, finOneExactCodec, Nat.zero_le maxBytes, hEnc, hDec, Nat.zero_le maxMem, Nat.le_refl 0⟩,
    (zeroWorkSmuggleQueryCode.workWithin_iff (fun _ idx => idx.elim) 0).mpr fun _ _ => le_rfl⟩

private theorem maskSmuggle_state_fst (T : Nat) (stream : Fin T → Bool)
    (agent : PolyAgent maskSmuggleIface) :
    ∀ t : Nat, (PolyKernel.stateAt (maskSmuggleWorld T stream) agent (0, 0, false) t).1 = t
  | 0 => rfl
  | t + 1 => by
    have ih := maskSmuggle_state_fst T stream agent t
    change ((maskSmuggleWorld T stream).step _ _).1 = t + 1
    dsimp only [maskSmuggleWorld]
    split <;> exact congrArg Nat.succ ih

private theorem maskSmuggleWorld_percept_lt (T : Nat) (stream : Fin T → Bool)
    (state : Nat × Nat × Bool) (hLt : state.1 < T) :
    (maskSmuggleWorld T stream).percept state =
      maskSmugglePercept (stream ⟨state.1, hLt⟩) (if state.2.2 then ⟨0x3f800000⟩ else .zero) := by
  simp only [maskSmuggleWorld, hLt, dite_true]

private theorem maskSmuggleWorld_step_lt (T : Nat) (stream : Fin T → Bool)
    (state : Nat × Nat × Bool) (action : PolyAction maskSmuggleIface) (hLt : state.1 < T) :
    (maskSmuggleWorld T stream).step state action =
      (state.1 + 1,
        state.2.1 +
          (if decide (action.val = (workBitAct maskSmuggleIface_two (stream ⟨state.1, hLt⟩)).val)
            then 1 else 0),
        decide (action.val = (workBitAct maskSmuggleIface_two (stream ⟨state.1, hLt⟩)).val)) := by
  simp only [maskSmuggleWorld, hLt, dite_true]

private theorem maskSmuggle_hits_full (T : Nat) (stream : Fin T → Bool)
    (agent : PolyAgent maskSmuggleIface) :
    ∀ n : Nat, n ≤ T →
      (PolyKernel.stateAt (maskSmuggleWorld T stream) agent (0, 0, false) n).2.1 = n
  | 0, _ => rfl
  | n + 1, hn => by
    have ih := maskSmuggle_hits_full T stream agent n (Nat.le_of_succ_le hn)
    have hFst := maskSmuggle_state_fst T stream agent n
    have hLt : n < T := Nat.lt_of_succ_le hn
    have hStLt : (PolyKernel.stateAt (maskSmuggleWorld T stream) agent (0, 0, false) n).1 < T := by
      rw [hFst]
      exact hLt
    have hFin : (⟨(PolyKernel.stateAt (maskSmuggleWorld T stream) agent (0, 0, false) n).1,
        hStLt⟩ : Fin T) = ⟨n, hLt⟩ := Fin.ext hFst
    have hPercept : PolyKernel.perceptAt (maskSmuggleWorld T stream) agent (0, 0, false) n =
        maskSmugglePercept (stream ⟨n, hLt⟩)
          (if (PolyKernel.stateAt (maskSmuggleWorld T stream) agent (0, 0, false) n).2.2
            then ⟨0x3f800000⟩ else .zero) := by
      unfold PolyKernel.perceptAt
      rw [maskSmuggleWorld_percept_lt T stream _ hStLt, hFin]
    have hLegal : PolyAction.Legal
        (PolyKernel.perceptAt (maskSmuggleWorld T stream) agent (0, 0, false) n).available
        (PolyKernel.actionAt (maskSmuggleWorld T stream) agent (0, 0, false) n) :=
      agent.legal _ _
    rw [hPercept] at hLegal
    unfold PolyAction.Legal at hLegal
    change (singletonMask maskSmuggleIface.maxActions
      (workBitAct maskSmuggleIface_two (stream ⟨n, hLt⟩))).allowed[
        PolyKernel.actionAt (maskSmuggleWorld T stream) agent (0, 0, false) n] = true at hLegal
    rw [singletonMask_allowed] at hLegal
    have hActEq : PolyKernel.actionAt (maskSmuggleWorld T stream) agent (0, 0, false) n =
        workBitAct maskSmuggleIface_two (stream ⟨n, hLt⟩) := decide_eq_true_eq.mp hLegal
    have hHit :
        decide ((PolyKernel.actionAt (maskSmuggleWorld T stream) agent (0, 0, false) n).val =
          (workBitAct maskSmuggleIface_two (stream ⟨n, hLt⟩)).val) = true := by
      rw [hActEq]
      exact decide_eq_true rfl
    have hS := maskSmuggleWorld_step_lt T stream
      (PolyKernel.stateAt (maskSmuggleWorld T stream) agent (0, 0, false) n)
      (PolyKernel.actionAt (maskSmuggleWorld T stream) agent (0, 0, false) n) hStLt
    change ((maskSmuggleWorld T stream).step
      (PolyKernel.stateAt (maskSmuggleWorld T stream) agent (0, 0, false) n)
      (PolyKernel.actionAt (maskSmuggleWorld T stream) agent (0, 0, false) n)).2.1 = n + 1
    rw [hS, hFin, hHit]
    simp [ih]

theorem queryWork_maskSmuggle_zeroWork_fullScore (T : Nat) :
    maskSmuggleScore T
      (zeroWorkSmuggleQueryCode.toCostedPolyAgent (fun _ idx => idx.elim)).agent = T * 2 ^ T := by
  unfold maskSmuggleScore
  have hEach : ∀ stream : Fin T → Bool,
      (PolyKernel.stateAt (maskSmuggleWorld T stream)
        (zeroWorkSmuggleQueryCode.toCostedPolyAgent (fun _ idx => idx.elim)).agent
        (0, 0, false) T).2.1 = T := fun stream =>
    maskSmuggle_hits_full T stream _ T (Nat.le_refl T)
  simp [hEach, Nat.mul_comm]

theorem queryWork_maskSmuggle_no_classResourceGap (T : Nat)
    {maxBytes maxEnc maxDec maxMem looseWork : Nat} (hEnc : 1 ≤ maxEnc) (hDec : 1 ≤ maxDec) :
    ¬ ClassResourceGap (queryWorkClass maskSmuggleIface Empty Bool (fun _ idx => idx.elim))
      (maskSmuggleScore T)
      ⟨maxBytes, maxEnc, maxDec, maxMem, 0⟩
      ⟨maxBytes, maxEnc, maxDec, maxMem, looseWork⟩ := by
  intro gap
  obtain ⟨costed, _, hBetter⟩ := gap.strictlyBetter
  have hLt := hBetter (zeroWorkSmuggleQueryCode.toCostedPolyAgent (fun _ idx => idx.elim))
    ⟨zeroWorkSmuggleQueryCode_resourceBounded hEnc hDec, zeroWorkSmuggleQueryCode, rfl⟩
  rw [queryWork_maskSmuggle_zeroWork_fullScore T] at hLt
  have hEq : maskSmuggleScore T costed.agent = T * 2 ^ T := by
    unfold maskSmuggleScore
    have hEach : ∀ stream : Fin T → Bool,
        (PolyKernel.stateAt (maskSmuggleWorld T stream) costed.agent (0, 0, false) T).2.1 = T :=
      fun stream => maskSmuggle_hits_full T stream costed.agent T (Nat.le_refl T)
    simp [hEach, Nat.mul_comm]
  omega

theorem circuitWork_maskSmuggle_refused_below_two
    (code : CircuitCode maskSmuggleIface Empty) {bound : Nat} (hLt : bound < 2) :
    ¬ WorkWithin (code.toCostedPolyAgent (fun _ idx => idx.elim)) bound := by
  intro hWithin
  have hB := (code.workWithin_iff (fun _ idx => idx.elim) bound).mp hWithin
  have hW : WorkWithin
      (code.toCircuitWorkAgent (fun _ idx => idx.elim) bound hB).toCostedPolyAgent bound := hWithin
  exact circuitWorkAgent_refused_below_maxActions (emptyProbe_maskIndependent maskSmuggleIface)
    (code.toCircuitWorkAgent (fun _ idx => idx.elim) bound hB) hLt hW

structure SourceParityChannelCue {iface : PolyInterface} {Idx : Type}
    (read : PolyPercept iface → Idx → Bool) (k : Nat) where
  two : 2 ≤ iface.maxActions.word.toNat
  coord : Fin k → Idx ⊕ PolyAction iface
  coordInjective : Function.Injective coord
  cue : (Fin k → Bool) → PolyPercept iface
  actFalseLegal : ∀ x, PolyAction.Legal (cue x).available (workBitAct two false)
  actTrueLegal : ∀ x, PolyAction.Legal (cue x).available (workBitAct two true)
  nonLeaking : ∀ (x y : Fin k → Bool) (r : Binary32) (s : Idx ⊕ PolyAction iface),
    (∀ i : Fin k, s = coord i → x i = y i) →
    readSource read (perceptWithReward (cue x) r) s =
      readSource read (perceptWithReward (cue y) r) s
  readsCoord : ∀ (x : Fin k → Bool) (r : Binary32) (i : Fin k),
    readSource read (perceptWithReward (cue x) r) (coord i) = x i

def sourceParityStreamWorld {iface : PolyInterface} {Idx : Type}
    {read : PolyPercept iface → Idx → Bool} {k : Nat}
    (ch : SourceParityChannelCue read k) (T : Nat)
    (stream : Fin T → Fin k → Bool) : PolyWorld iface where
  State := Nat × Nat × Bool
  step state action :=
    if h : state.1 < T then
      let hit := parityStepHit ch.two (stream ⟨state.1, h⟩) action
      (state.1 + 1, state.2.1 + (if hit then 1 else 0), hit)
    else
      (state.1 + 1, state.2.1, false)
  percept state :=
    if h : state.1 < T then
      perceptWithReward (ch.cue (stream ⟨state.1, h⟩))
        (if state.2.2 then ⟨0x3f800000⟩ else .zero)
    else
      defaultPolyPercept iface

def sourceParityStreamWorldClass {iface : PolyInterface} {Idx : Type}
    {read : PolyPercept iface → Idx → Bool} {k : Nat}
    (ch : SourceParityChannelCue read k) (T : Nat) : PolyWorldClass iface where
  Index := Fin T → Fin k → Bool
  world := sourceParityStreamWorld ch T
  start _ := (0, 0, false)

def sourceParityStreamScore {iface : PolyInterface} {Idx : Type}
    {read : PolyPercept iface → Idx → Bool} {k : Nat}
    (ch : SourceParityChannelCue read k) (T : Nat) (agent : PolyAgent iface) : Nat :=
  ∑ stream : Fin T → Fin k → Bool,
    (PolyKernel.stateAt ((sourceParityStreamWorldClass ch T).world stream) agent
      ((sourceParityStreamWorldClass ch T).start stream) T).2.1

theorem sourceParityStream_state_fst {iface : PolyInterface} {Idx : Type}
    {read : PolyPercept iface → Idx → Bool} {k : Nat}
    (ch : SourceParityChannelCue read k) (T : Nat)
    (stream : Fin T → Fin k → Bool) (agent : PolyAgent iface) :
    ∀ t : Nat,
      (PolyKernel.stateAt (sourceParityStreamWorld ch T stream) agent (0, 0, false) t).1 = t
  | 0 => rfl
  | t + 1 => by
    have ih := sourceParityStream_state_fst ch T stream agent t
    change ((sourceParityStreamWorld ch T stream).step _ _).1 = t + 1
    dsimp only [sourceParityStreamWorld]
    split <;> exact congrArg Nat.succ ih

private theorem sourceParityStreamWorld_step_lt {iface : PolyInterface} {Idx : Type}
    {read : PolyPercept iface → Idx → Bool} {k : Nat}
    (ch : SourceParityChannelCue read k) (T : Nat)
    (stream : Fin T → Fin k → Bool) (state : Nat × Nat × Bool) (action : PolyAction iface)
    (hLt : state.1 < T) :
    (sourceParityStreamWorld ch T stream).step state action =
      (state.1 + 1,
        state.2.1 + (if parityStepHit ch.two (stream ⟨state.1, hLt⟩) action then 1 else 0),
        parityStepHit ch.two (stream ⟨state.1, hLt⟩) action) := by
  simp only [sourceParityStreamWorld, hLt, dite_true]

private theorem sourceParityStreamWorld_percept_lt {iface : PolyInterface} {Idx : Type}
    {read : PolyPercept iface → Idx → Bool} {k : Nat}
    (ch : SourceParityChannelCue read k) (T : Nat)
    (stream : Fin T → Fin k → Bool) (state : Nat × Nat × Bool) (hLt : state.1 < T) :
    (sourceParityStreamWorld ch T stream).percept state =
      perceptWithReward (ch.cue (stream ⟨state.1, hLt⟩))
        (if state.2.2 then ⟨0x3f800000⟩ else .zero) := by
  simp only [sourceParityStreamWorld, hLt, dite_true]

theorem sourceParityStream_lastHit_eq {iface : PolyInterface} {Idx : Type}
    {read : PolyPercept iface → Idx → Bool} {k : Nat}
    (ch : SourceParityChannelCue read k) (T : Nat)
    (stream : Fin T → Fin k → Bool) (agent : PolyAgent iface) (t : Fin T) :
    (PolyKernel.stateAt (sourceParityStreamWorld ch T stream) agent (0, 0, false) (t.val + 1)).2.2 =
      parityStepHit ch.two (stream t)
        (PolyKernel.actionAt (sourceParityStreamWorld ch T stream) agent (0, 0, false) t.val) := by
  have hFst := sourceParityStream_state_fst ch T stream agent t.val
  have hLt : (PolyKernel.stateAt (sourceParityStreamWorld ch T stream)
      agent (0, 0, false) t.val).1 < T := by
    rw [hFst]
    exact t.isLt
  have hStep := sourceParityStreamWorld_step_lt ch T stream
    (PolyKernel.stateAt (sourceParityStreamWorld ch T stream) agent (0, 0, false) t.val)
    (PolyKernel.actionAt (sourceParityStreamWorld ch T stream) agent (0, 0, false) t.val) hLt
  change ((sourceParityStreamWorld ch T stream).step
    (PolyKernel.stateAt (sourceParityStreamWorld ch T stream) agent (0, 0, false) t.val)
    (PolyKernel.actionAt (sourceParityStreamWorld ch T stream) agent (0, 0, false) t.val)).2.2 = _
  rw [hStep]
  have hFin : (⟨(PolyKernel.stateAt (sourceParityStreamWorld ch T stream)
      agent (0, 0, false) t.val).1, hLt⟩ : Fin T) = t := Fin.ext hFst
  rw [hFin]

theorem sourceParityStream_reward_eq_hit {iface : PolyInterface} {Idx : Type}
    {read : PolyPercept iface → Idx → Bool} {k : Nat}
    (ch : SourceParityChannelCue read k) (T : Nat)
    (stream : Fin T → Fin k → Bool) (agent : PolyAgent iface) (t : Fin T)
    (hNext : t.val + 1 < T) :
    (PolyKernel.perceptAt (sourceParityStreamWorld ch T stream) agent (0, 0, false)
        (t.val + 1)).reward =
      if parityStepHit ch.two (stream t)
          (PolyKernel.actionAt (sourceParityStreamWorld ch T stream) agent (0, 0, false) t.val)
      then ⟨0x3f800000⟩ else .zero := by
  have hFst := sourceParityStream_state_fst ch T stream agent (t.val + 1)
  have hLt : (PolyKernel.stateAt (sourceParityStreamWorld ch T stream)
      agent (0, 0, false) (t.val + 1)).1 < T := by
    rw [hFst]
    exact hNext
  have hP := sourceParityStreamWorld_percept_lt ch T stream
    (PolyKernel.stateAt (sourceParityStreamWorld ch T stream) agent (0, 0, false) (t.val + 1)) hLt
  have hLast := sourceParityStream_lastHit_eq ch T stream agent t
  unfold PolyKernel.perceptAt
  rw [hP]
  change (if _ then (⟨0x3f800000⟩ : Binary32) else Binary32.zero) = _
  rw [hLast]

theorem sourceParityStream_hits_eq_sum_range {iface : PolyInterface} {Idx : Type}
    {read : PolyPercept iface → Idx → Bool} {k : Nat}
    (ch : SourceParityChannelCue read k) (T : Nat)
    (stream : Fin T → Fin k → Bool) (agent : PolyAgent iface) :
    ∀ n : Nat, n ≤ T →
      (PolyKernel.stateAt (sourceParityStreamWorld ch T stream) agent (0, 0, false) n).2.1 =
        ∑ t : Fin T, if t.val < n then
          if parityStepHit ch.two (stream t)
              (PolyKernel.actionAt (sourceParityStreamWorld ch T stream) agent (0, 0, false) t.val)
          then 1 else 0
        else 0
  | 0, _ => by simp [PolyKernel.stateAt, PolyKernel.loop]
  | n + 1, hn => by
    have ih := sourceParityStream_hits_eq_sum_range ch T stream agent n (Nat.le_of_succ_le hn)
    have hFst := sourceParityStream_state_fst ch T stream agent n
    have hLt : n < T := Nat.lt_of_succ_le hn
    have hStLt : (PolyKernel.stateAt (sourceParityStreamWorld ch T stream)
        agent (0, 0, false) n).1 < T := by
      rw [hFst]
      exact hLt
    have hStep :
        (PolyKernel.stateAt (sourceParityStreamWorld ch T stream) agent (0, 0, false) (n + 1)).2.1 =
          (PolyKernel.stateAt (sourceParityStreamWorld ch T stream) agent (0, 0, false) n).2.1 +
            (if parityStepHit ch.two (stream ⟨n, hLt⟩)
                (PolyKernel.actionAt (sourceParityStreamWorld ch T stream) agent (0, 0, false) n)
              then 1 else 0) := by
      have hS := sourceParityStreamWorld_step_lt ch T stream
        (PolyKernel.stateAt (sourceParityStreamWorld ch T stream) agent (0, 0, false) n)
        (PolyKernel.actionAt (sourceParityStreamWorld ch T stream) agent (0, 0, false) n) hStLt
      change ((sourceParityStreamWorld ch T stream).step
        (PolyKernel.stateAt (sourceParityStreamWorld ch T stream) agent (0, 0, false) n)
        (PolyKernel.actionAt (sourceParityStreamWorld ch T stream) agent (0, 0, false) n)).2.1 = _
      rw [hS]
      have hFin : (⟨(PolyKernel.stateAt (sourceParityStreamWorld ch T stream)
          agent (0, 0, false) n).1, hStLt⟩ : Fin T) = ⟨n, hLt⟩ := Fin.ext hFst
      rw [hFin]
    rw [hStep, ih]
    have hSplit : ∀ t : Fin T,
        (if t.val < n + 1 then
          if parityStepHit ch.two (stream t)
              (PolyKernel.actionAt (sourceParityStreamWorld ch T stream) agent (0, 0, false) t.val)
          then 1 else 0
        else 0) =
        (if t.val < n then
          if parityStepHit ch.two (stream t)
              (PolyKernel.actionAt (sourceParityStreamWorld ch T stream) agent (0, 0, false) t.val)
          then 1 else 0
        else 0) +
        (if t = ⟨n, hLt⟩ then
          if parityStepHit ch.two (stream ⟨n, hLt⟩)
              (PolyKernel.actionAt (sourceParityStreamWorld ch T stream) agent (0, 0, false) n)
          then 1 else 0
        else 0) := by
      intro t
      by_cases hEq : t = ⟨n, hLt⟩
      · subst hEq
        simp
      · have hNe : t.val ≠ n := fun eq => hEq (Fin.ext eq)
        have hIff : t.val < n + 1 ↔ t.val < n := by omega
        simp [hEq, hIff]
    simp_rw [hSplit, Finset.sum_add_distrib]
    congr 1
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem sourceParityStream_score_eq_sum_hits {iface : PolyInterface} {Idx : Type}
    {read : PolyPercept iface → Idx → Bool} {k : Nat}
    (ch : SourceParityChannelCue read k) (T : Nat) (agent : PolyAgent iface) :
    sourceParityStreamScore ch T agent =
      ∑ t : Fin T, ∑ stream : Fin T → Fin k → Bool,
        if parityStepHit ch.two (stream t)
            (PolyKernel.actionAt (sourceParityStreamWorld ch T stream) agent (0, 0, false) t.val)
        then 1 else 0 := by
  unfold sourceParityStreamScore sourceParityStreamWorldClass
  dsimp only
  have hEach : ∀ stream : Fin T → Fin k → Bool,
      (PolyKernel.stateAt (sourceParityStreamWorld ch T stream) agent (0, 0, false) T).2.1 =
        ∑ t : Fin T,
          if parityStepHit ch.two (stream t)
              (PolyKernel.actionAt (sourceParityStreamWorld ch T stream) agent (0, 0, false) t.val)
          then 1 else 0 := by
    intro stream
    rw [sourceParityStream_hits_eq_sum_range ch T stream agent T (Nat.le_refl T)]
    apply Finset.sum_congr rfl
    intro t _
    simp [t.isLt]
  simp_rw [hEach]
  exact Finset.sum_comm

private theorem sourceParityStream_loop_congr {iface : PolyInterface} {Idx : Type}
    {read : PolyPercept iface → Idx → Bool} {k : Nat}
    (ch : SourceParityChannelCue read k) (T : Nat)
    (agent : PolyAgent iface) (s₁ s₂ : Fin T → Fin k → Bool) :
    ∀ n : Nat,
      (∀ i : Fin T, i.val < n → s₁ i = s₂ i) →
      PolyKernel.loop (sourceParityStreamWorld ch T s₁) agent (0, 0, false) n =
        PolyKernel.loop (sourceParityStreamWorld ch T s₂) agent (0, 0, false) n
  | 0, _ => rfl
  | n + 1, hAgree => by
    have ih := sourceParityStream_loop_congr ch T agent s₁ s₂ n
      (fun i hi => hAgree i (Nat.lt_succ_of_lt hi))
    change PolyKernel.interact (sourceParityStreamWorld ch T s₁) agent _ =
      PolyKernel.interact (sourceParityStreamWorld ch T s₂) agent _
    rw [ih]
    have hFst := sourceParityStream_state_fst ch T s₂ agent n
    generalize hL : PolyKernel.loop (sourceParityStreamWorld ch T s₂) agent (0, 0, false) n = pair
    have hFstPair : pair.1.1 = n := by
      unfold PolyKernel.stateAt at hFst
      rw [hL] at hFst
      exact hFst
    simp only [PolyKernel.interact, sourceParityStreamWorld, hFstPair]
    by_cases hLt : n < T
    · simp only [hLt, ↓reduceDIte, hAgree ⟨n, hLt⟩ (Nat.lt_succ_self n)]
    · simp only [hLt, ↓reduceDIte]

private theorem firstLegal_zero_of_allowed_zero {iface : PolyInterface}
    (two : 2 ≤ iface.maxActions.word.toNat) (mask : ActionMask iface.maxActions)
    (hZero : PolyAction.Legal mask (workBitAct two false)) :
    mask.firstLegal.val = 0 := by
  have h0 : mask.allowed[0] = true := by
    simpa [PolyAction.Legal, workBitAct] using hZero
  have hFind : findLegal mask.allowed = some ⟨0, iface.maxActions.positive⟩ := by
    unfold findLegal findLegalFrom
    simp [iface.maxActions.positive, h0]
  simp [ActionMask.firstLegal, hFind]

private theorem exists_not_mem_finset_coord {α : Type} {k : Nat}
    {coord : Fin k → α} (hInj : Function.Injective coord) (S : Finset α) (hLt : S.card < k) :
    ∃ j : Fin k, coord j ∉ S := by
  classical
  by_contra hNone
  have hAll : ∀ j : Fin k, coord j ∈ S := fun j =>
    Classical.byContradiction fun hNot => hNone ⟨j, hNot⟩
  have hSub : Finset.univ.image coord ⊆ S := by
    intro a ha
    rcases Finset.mem_image.mp ha with ⟨j, _, rfl⟩
    exact hAll j
  have hCardImg : (Finset.univ.image coord).card = k := by
    rw [Finset.card_image_of_injective _ hInj, Finset.card_univ, Fintype.card_fin]
  have hCardLe : k ≤ S.card := by
    calc k = (Finset.univ.image coord).card := hCardImg.symm
      _ ≤ S.card := Finset.card_le_card hSub
  omega

theorem circuitWorkAgent_sourceParity_score_le_half {iface : PolyInterface} {Idx : Type}
    {read : PolyPercept iface → Idx → Bool} {k : Nat}
    (ch : SourceParityChannelCue read k) (T : Nat)
    (ca : CircuitWorkAgent iface Idx read) (hLe : ca.maxWorkPerStep ≤ 2 * k) :
    2 * sourceParityStreamScore ch T ca.toCostedPolyAgent.agent ≤ T * 2 ^ (k * T) := by
  classical
  rw [sourceParityStream_score_eq_sum_hits]
  have hPerTime : ∀ t : Fin T,
      2 * (∑ stream : Fin T → Fin k → Bool,
        if parityStepHit ch.two (stream t)
            (PolyKernel.actionAt (sourceParityStreamWorld ch T stream)
              ca.toCostedPolyAgent.agent (0, 0, false) t.val)
        then 1 else 0) ≤ 2 ^ (k * T) := by
    intro t
    let hitPred : (Fin T → Fin k → Bool) → Bool := fun stream =>
      parityStepHit ch.two (stream t)
        (PolyKernel.actionAt (sourceParityStreamWorld ch T stream)
          ca.toCostedPolyAgent.agent (0, 0, false) t.val)
    let rAt : (Fin T → Fin k → Bool) → Binary32 := fun stream =>
      if (PolyKernel.stateAt (sourceParityStreamWorld ch T stream)
            ca.toCostedPolyAgent.agent (0, 0, false) t.val).2.2
      then ⟨0x3f800000⟩ else .zero
    let pAt : (Fin T → Fin k → Bool) → PolyPercept iface := fun stream =>
      perceptWithReward (ch.cue (stream t)) (rAt stream)
    let depsAt : (Fin T → Fin k → Bool) → Finset (Idx ⊕ PolyAction iface) := fun stream =>
      (ca.step (PolyKernel.memoryAt (sourceParityStreamWorld ch T stream)
        ca.toCostedPolyAgent.agent (0, 0, false) t.val)).branchDeps read (pAt stream)
          Fin.elim0 Fin.elim0
    have hDepsLt : ∀ stream, (depsAt stream).card < k := fun stream => by
      have hTwo := (ca.step (PolyKernel.memoryAt (sourceParityStreamWorld ch T stream)
        ca.toCostedPolyAgent.agent (0, 0, false) t.val)).two_mul_branchDeps_card_le_ops
          read (pAt stream)
      have hWork := ca.workBounded (PolyKernel.memoryAt (sourceParityStreamWorld ch T stream)
        ca.toCostedPolyAgent.agent (0, 0, false) t.val) (pAt stream)
      have hLeg := legalizeReads_ge_one (pAt stream).available
        ((ca.step (PolyKernel.memoryAt (sourceParityStreamWorld ch T stream)
          ca.toCostedPolyAgent.agent (0, 0, false) t.val)).eval read (pAt stream) Fin.elim0).1
      dsimp only [depsAt]
      omega
    let chooseFree (S : Finset (Idx ⊕ PolyAction iface)) (hS : S.card < k) : Fin k :=
      Classical.choose (exists_not_mem_finset_coord ch.coordInjective S hS)
    let freeCoord : (Fin T → Fin k → Bool) → Fin k := fun stream =>
      chooseFree (depsAt stream) (hDepsLt stream)
    have hFreeNotDep : ∀ stream, ch.coord (freeCoord stream) ∉ depsAt stream := fun stream =>
      Classical.choose_spec
        (exists_not_mem_finset_coord ch.coordInjective (depsAt stream) (hDepsLt stream))
    let partner : (Fin T → Fin k → Bool) → (Fin T → Fin k → Bool) := fun stream i =>
      if i = t then flipCoord (stream t) (freeCoord stream) else stream i
    have hPrefixEq : ∀ stream,
        PolyKernel.loop (sourceParityStreamWorld ch T (partner stream))
          ca.toCostedPolyAgent.agent (0, 0, false) t.val =
        PolyKernel.loop (sourceParityStreamWorld ch T stream)
          ca.toCostedPolyAgent.agent (0, 0, false) t.val := by
      intro stream
      apply sourceParityStream_loop_congr
      intro i hi
      have hNe : i ≠ t := fun eq => Nat.lt_irrefl t.val (by rwa [eq] at hi)
      simp [partner, hNe]
    have hMemEq : ∀ stream,
        PolyKernel.memoryAt (sourceParityStreamWorld ch T (partner stream))
          ca.toCostedPolyAgent.agent (0, 0, false) t.val =
        PolyKernel.memoryAt (sourceParityStreamWorld ch T stream)
          ca.toCostedPolyAgent.agent (0, 0, false) t.val := fun stream =>
      congrArg Prod.snd (hPrefixEq stream)
    have hRewardEq : ∀ stream, rAt (partner stream) = rAt stream := fun stream =>
      congrArg (fun pair => if pair.1.2.2 then (⟨0x3f800000⟩ : Binary32) else Binary32.zero)
        (hPrefixEq stream)
    have hAgree : ∀ stream s, s ∈ depsAt stream →
        readSource read (pAt stream) s = readSource read (pAt (partner stream)) s := by
      intro stream s hMem
      dsimp only [pAt]
      rw [hRewardEq stream]
      apply ch.nonLeaking
      intro i hS
      have hNe : i ≠ freeCoord stream := by
        intro hEq
        subst hEq
        rw [hS] at hMem
        exact hFreeNotDep stream hMem
      simp [partner, flipCoord_ne (stream t) hNe]
    have hTreeEq : ∀ stream,
        (ca.step (PolyKernel.memoryAt (sourceParityStreamWorld ch T stream)
            ca.toCostedPolyAgent.agent (0, 0, false) t.val)).eval read (pAt stream) Fin.elim0 =
          (ca.step (PolyKernel.memoryAt (sourceParityStreamWorld ch T stream)
            ca.toCostedPolyAgent.agent (0, 0, false) t.val)).eval read (pAt (partner stream))
            Fin.elim0 ∧
        depsAt stream = depsAt (partner stream) := by
      intro stream
      obtain ⟨hEval, hDeps, _⟩ := CircuitTree.eq_of_agree_branchDeps read
        (pAt stream) (pAt (partner stream))
        (ca.step (PolyKernel.memoryAt (sourceParityStreamWorld ch T stream)
          ca.toCostedPolyAgent.agent (0, 0, false) t.val))
        (hAgree stream)
      refine ⟨hEval, ?_⟩
      change _ = (ca.step (PolyKernel.memoryAt (sourceParityStreamWorld ch T (partner stream))
        ca.toCostedPolyAgent.agent (0, 0, false) t.val)).branchDeps read (pAt (partner stream))
          Fin.elim0 Fin.elim0
      rw [hMemEq stream]
      exact hDeps
    have hChooseFreeCongr : ∀ (S₁ S₂ : Finset (Idx ⊕ PolyAction iface))
        (h₁ : S₁.card < k) (h₂ : S₂.card < k), S₁ = S₂ → chooseFree S₁ h₁ = chooseFree S₂ h₂ := by
      rintro S _ h₁ h₂ rfl
      rfl
    have hFreeEq : ∀ stream, freeCoord (partner stream) = freeCoord stream := fun stream =>
      hChooseFreeCongr (depsAt (partner stream)) (depsAt stream)
        (hDepsLt (partner stream)) (hDepsLt stream) (hTreeEq stream).2.symm
    have hInvol : ∀ stream, partner (partner stream) = stream := by
      intro stream
      funext i
      by_cases h : i = t
      · subst h
        simp only [partner, ite_true]
        rw [hFreeEq stream, flipCoord_involutive]
      · dsimp only [partner]
        simp only [h, ite_false]
    have hPerceptAt : ∀ stream,
        PolyKernel.perceptAt (sourceParityStreamWorld ch T stream)
          ca.toCostedPolyAgent.agent (0, 0, false) t.val = pAt stream := by
      intro stream
      have hFst := sourceParityStream_state_fst ch T stream ca.toCostedPolyAgent.agent t.val
      have hStLt : (PolyKernel.stateAt (sourceParityStreamWorld ch T stream)
          ca.toCostedPolyAgent.agent (0, 0, false) t.val).1 < T := by
        rw [hFst]
        exact t.isLt
      have hP := sourceParityStreamWorld_percept_lt ch T stream
        (PolyKernel.stateAt (sourceParityStreamWorld ch T stream)
          ca.toCostedPolyAgent.agent (0, 0, false) t.val) hStLt
      have hFin : (⟨(PolyKernel.stateAt (sourceParityStreamWorld ch T stream)
          ca.toCostedPolyAgent.agent (0, 0, false) t.val).1, hStLt⟩ : Fin T) = t := Fin.ext hFst
      unfold PolyKernel.perceptAt
      rw [hP, hFin]
    have hHitFlip : ∀ stream, hitPred stream = true → hitPred (partner stream) = false := by
      intro stream hTrue
      let rawAct := ((ca.step (PolyKernel.memoryAt (sourceParityStreamWorld ch T stream)
        ca.toCostedPolyAgent.agent (0, 0, false) t.val)).eval read (pAt stream) Fin.elim0).1
      have hActS : PolyKernel.actionAt (sourceParityStreamWorld ch T stream)
          ca.toCostedPolyAgent.agent (0, 0, false) t.val =
          legalizeAction (ch.cue (stream t)).available rawAct := by
        unfold PolyKernel.actionAt
        rw [hPerceptAt stream]
        rfl
      have hActP : PolyKernel.actionAt (sourceParityStreamWorld ch T (partner stream))
          ca.toCostedPolyAgent.agent (0, 0, false) t.val =
          legalizeAction (ch.cue (partner stream t)).available rawAct := by
        unfold PolyKernel.actionAt
        rw [hPerceptAt (partner stream), hMemEq stream]
        change legalizeAction (ch.cue (partner stream t)).available
          (((ca.step (PolyKernel.memoryAt (sourceParityStreamWorld ch T stream)
            ca.toCostedPolyAgent.agent (0, 0, false) t.val)).eval read (pAt (partner stream))
            Fin.elim0).1) = _
        rw [← (hTreeEq stream).1]
      have hFirstS : (ch.cue (stream t)).available.firstLegal.val = 0 :=
        firstLegal_zero_of_allowed_zero ch.two (ch.cue (stream t)).available
          (ch.actFalseLegal (stream t))
      have hFirstP : (ch.cue (partner stream t)).available.firstLegal.val = 0 :=
        firstLegal_zero_of_allowed_zero ch.two (ch.cue (partner stream t)).available
          (ch.actFalseLegal (partner stream t))
      have hMatch : (legalizeAction (ch.cue (stream t)).available rawAct).val =
          (workBitAct ch.two (boolParity k (stream t))).val := by
        have hm := decide_eq_true_eq.mp hTrue
        rwa [hActS] at hm
      have hFlip : boolParity k (partner stream t) = !(boolParity k (stream t)) := by
        simp [partner, boolParity_flipCoord]
      change decide ((PolyKernel.actionAt (sourceParityStreamWorld ch T (partner stream))
          ca.toCostedPolyAgent.agent (0, 0, false) t.val).val =
        (workBitAct ch.two (boolParity k (partner stream t))).val) = false
      rw [hActP, hFlip]
      refine decide_eq_false ?_
      by_cases h0 : rawAct.val = 0
      · have hRawEq : rawAct = workBitAct ch.two false := Fin.ext (by simpa [workBitAct] using h0)
        have hLegS : legalizeAction (ch.cue (stream t)).available rawAct = rawAct := by
          unfold legalizeAction
          rw [hRawEq, ite_eq_left (show (ch.cue (stream t)).available.allowed[
            workBitAct ch.two false] = true from ch.actFalseLegal (stream t))]
        have hLegP : legalizeAction (ch.cue (partner stream t)).available rawAct = rawAct := by
          unfold legalizeAction
          rw [hRawEq, ite_eq_left (show (ch.cue (partner stream t)).available.allowed[
            workBitAct ch.two false] = true from ch.actFalseLegal (partner stream t))]
        rw [hLegS, h0] at hMatch
        rw [hLegP, h0]
        cases hPar : boolParity k (stream t) <;> simp [hPar, workBitAct] at hMatch ⊢
      · by_cases h1 : rawAct.val = 1
        · have hRawEq : rawAct = workBitAct ch.two true := Fin.ext (by simpa [workBitAct] using h1)
          have hLegS : legalizeAction (ch.cue (stream t)).available rawAct = rawAct := by
            unfold legalizeAction
            rw [hRawEq, ite_eq_left (show (ch.cue (stream t)).available.allowed[
              workBitAct ch.two true] = true from ch.actTrueLegal (stream t))]
          have hLegP : legalizeAction (ch.cue (partner stream t)).available rawAct = rawAct := by
            unfold legalizeAction
            rw [hRawEq, ite_eq_left (show (ch.cue (partner stream t)).available.allowed[
              workBitAct ch.two true] = true from ch.actTrueLegal (partner stream t))]
          rw [hLegS, h1] at hMatch
          rw [hLegP, h1]
          cases hPar : boolParity k (stream t) <;> simp [hPar, workBitAct] at hMatch ⊢
        · have hParFalse : boolParity k (stream t) = false := by
            unfold legalizeAction at hMatch
            split at hMatch
            · cases hPar : boolParity k (stream t) <;> simp [hPar, workBitAct] at hMatch <;> omega
            · rw [hFirstS] at hMatch
              cases hPar : boolParity k (stream t) <;> simp [hPar, workBitAct] at hMatch ⊢
          rw [hParFalse]
          unfold legalizeAction
          split
          · simp [workBitAct]
            omega
          · rw [hFirstP]
            simp [workBitAct]
    let S := Finset.univ.filter (fun s : Fin T → Fin k → Bool => hitPred s = true)
    let M := Finset.univ.filter (fun s : Fin T → Fin k → Bool => hitPred s = false)
    have hSCard : (∑ stream : Fin T → Fin k → Bool, if hitPred stream then 1 else 0) = S.card := by
      simp [S, Finset.sum_boole]
    have hSLeM : S.card ≤ M.card := by
      refine Finset.card_le_card_of_injOn partner ?_ ?_
      · intro s hs
        have hTrue : hitPred s = true := (Finset.mem_filter.mp hs).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hHitFlip s hTrue⟩
      · intro s₁ _ s₂ _ hEq
        have := congrArg partner hEq
        rwa [hInvol s₁, hInvol s₂] at this
    have hSumCard : S.card + M.card = 2 ^ (k * T) := by
      have hNeg : M = Finset.univ.filter (fun s : Fin T → Fin k → Bool => ¬ hitPred s = true) := by
        ext s
        simp [M]
      rw [hNeg, Finset.card_filter_add_card_filter_not]
      simp [Nat.pow_mul]
    change 2 * (∑ stream : Fin T → Fin k → Bool, if hitPred stream then 1 else 0) ≤ 2 ^ (k * T)
    rw [hSCard]
    omega
  calc 2 * (∑ t : Fin T, ∑ stream : Fin T → Fin k → Bool,
        if parityStepHit ch.two (stream t)
            (PolyKernel.actionAt (sourceParityStreamWorld ch T stream)
              ca.toCostedPolyAgent.agent (0, 0, false) t.val)
        then 1 else 0)
      = ∑ t : Fin T, 2 * (∑ stream : Fin T → Fin k → Bool,
        if parityStepHit ch.two (stream t)
            (PolyKernel.actionAt (sourceParityStreamWorld ch T stream)
              ca.toCostedPolyAgent.agent (0, 0, false) t.val)
        then 1 else 0) := by rw [Finset.mul_sum]
    _ ≤ ∑ _ : Fin T, 2 ^ (k * T) := Finset.sum_le_sum fun t _ => hPerTime t
    _ = T * 2 ^ (k * T) := by simp

def probeSourceTree {iface : PolyInterface} {Idx Ans : Type} {n : Nat}
    (src : Idx ⊕ PolyAction iface) (next : CircuitTree iface Idx Ans (n + 1)) :
    CircuitTree iface Idx Ans n :=
  match src with
  | .inl idx => .probeObs idx next
  | .inr a => .probeMask a next

private theorem probeSourceTree_eval {iface : PolyInterface} {Idx Ans : Type}
    (read : PolyPercept iface → Idx → Bool) (percept : PolyPercept iface)
    {n : Nat} (env : Fin n → Bool) (src : Idx ⊕ PolyAction iface)
    (next : CircuitTree iface Idx Ans (n + 1)) :
    (probeSourceTree src next).eval read percept env =
      next.eval read percept (snocWire env (readSource read percept src)) := by
  cases src <;> rfl

private theorem probeSourceTree_ops {iface : PolyInterface} {Idx Ans : Type}
    (read : PolyPercept iface → Idx → Bool) (percept : PolyPercept iface)
    {n : Nat} (env : Fin n → Bool) (src : Idx ⊕ PolyAction iface)
    (next : CircuitTree iface Idx Ans (n + 1)) :
    (probeSourceTree src next).ops read percept env =
      next.ops read percept (snocWire env (readSource read percept src)) + 1 := by
  cases src <;> rfl

def parityCircuitAux {iface : PolyInterface} {Idx : Type}
    (two : 2 ≤ iface.maxActions.word.toNat) :
    (m : Nat) → {n : Nat} → Fin n → (Fin m → Idx ⊕ PolyAction iface) →
      CircuitTree iface Idx (PolyAction iface × Fin 1) n
  | 0, _, acc, _ =>
    .branch acc (.halt (workBitAct two false, (0 : Fin 1)))
      (.halt (workBitAct two true, (0 : Fin 1)))
  | m + 1, n, acc, coord =>
    probeSourceTree (coord 0) <|
      .gate2 xor acc.castSucc (Fin.last n) <|
        parityCircuitAux two m (Fin.last (n + 1)) (fun i => coord i.succ)

private theorem parityCircuitAux_eval {iface : PolyInterface} {Idx : Type}
    (two : 2 ≤ iface.maxActions.word.toNat)
    (read : PolyPercept iface → Idx → Bool) (percept : PolyPercept iface) :
    ∀ (m : Nat) {n : Nat} (env : Fin n → Bool) (acc : Fin n)
      (coord : Fin m → Idx ⊕ PolyAction iface),
      (parityCircuitAux two m acc coord).eval read percept env =
        (workBitAct two (xor (env acc) (boolParity m (fun i => readSource read percept (coord i)))),
          (0 : Fin 1))
  | 0, _, env, acc, _ => by
    simp only [parityCircuitAux, CircuitTree.eval, boolParity, Bool.xor_false]
    cases env acc <;> rfl
  | m + 1, n, env, acc, coord => by
    simp only [parityCircuitAux, probeSourceTree_eval, CircuitTree.eval, snocWire_castSucc,
      snocWire_last]
    rw [parityCircuitAux_eval two read percept m]
    simp only [snocWire_last, boolParity]
    have hAssoc : ∀ a b c : Bool, xor (xor a b) c = xor a (xor b c) := by
      intro a b c
      cases a <;> cases b <;> cases c <;> rfl
    rw [hAssoc]

private theorem parityCircuitAux_ops {iface : PolyInterface} {Idx : Type}
    (two : 2 ≤ iface.maxActions.word.toNat)
    (read : PolyPercept iface → Idx → Bool) (percept : PolyPercept iface) :
    ∀ (m : Nat) {n : Nat} (env : Fin n → Bool) (acc : Fin n)
      (coord : Fin m → Idx ⊕ PolyAction iface),
      (parityCircuitAux two m acc coord).ops read percept env = 2 * m + 1
  | 0, _, _, _, _ => by
    simp only [parityCircuitAux, CircuitTree.ops]
    split <;> rfl
  | m + 1, n, env, acc, coord => by
    simp only [parityCircuitAux, probeSourceTree_ops, CircuitTree.ops]
    rw [parityCircuitAux_ops two read percept m]
    omega

def parityCircuitTree {iface : PolyInterface} {Idx : Type}
    {read : PolyPercept iface → Idx → Bool} {k : Nat}
    (ch : SourceParityChannelCue read k) :
    CircuitTree iface Idx (PolyAction iface × Fin 1) 0 :=
  match k, ch.coord with
  | 0, _ => .halt (workBitAct ch.two false, (0 : Fin 1))
  | _ + 1, coord =>
    probeSourceTree (coord 0) <|
      parityCircuitAux ch.two _ ⟨0, Nat.zero_lt_one⟩ (fun i => coord i.succ)

def parityCircuitCode {iface : PolyInterface} {Idx : Type}
    {read : PolyPercept iface → Idx → Bool} {k : Nat}
    (ch : SourceParityChannelCue read k) : CircuitCode iface Idx where
  memStates := 0
  initial := 0
  step _ := parityCircuitTree ch

theorem parityCircuitCode_ops {iface : PolyInterface} {Idx : Type}
    {read : PolyPercept iface → Idx → Bool} {k : Nat} (hk : 1 ≤ k)
    (ch : SourceParityChannelCue read k) (m : Fin 1) (percept : PolyPercept iface) :
    ((parityCircuitCode ch).step m).ops read percept Fin.elim0 = 2 * k := by
  cases k with
  | zero => omega
  | succ j =>
    unfold parityCircuitCode parityCircuitTree
    dsimp only
    rw [probeSourceTree_ops, parityCircuitAux_ops]
    omega

theorem parityCircuitCode_eval {iface : PolyInterface} {Idx : Type}
    {read : PolyPercept iface → Idx → Bool} {k : Nat}
    (ch : SourceParityChannelCue read k) (m : Fin 1) (percept : PolyPercept iface) :
    ((parityCircuitCode ch).step m).eval read percept Fin.elim0 =
      (workBitAct ch.two (boolParity k (fun i => readSource read percept (ch.coord i))),
        (0 : Fin 1)) := by
  cases k with
  | zero => rfl
  | succ j =>
    unfold parityCircuitCode parityCircuitTree
    dsimp only
    rw [probeSourceTree_eval, parityCircuitAux_eval]
    simp only [snocWire, Nat.not_lt_zero, ↓reduceDIte, boolParity]

theorem parityCircuitCode_world_work {iface : PolyInterface} {Idx : Type}
    {read : PolyPercept iface → Idx → Bool} {k : Nat} (hk : 1 ≤ k)
    (ch : SourceParityChannelCue read k) (m : Fin 1) (x : Fin k → Bool) (r : Binary32) :
    ((parityCircuitCode ch).toCostedPolyAgent read).stepCosted m
        (perceptWithReward (ch.cue x) r) |>.work (fun _ => 1) (2 * k + 1) := by
  refine (circuitStepCosted_work_unit_iff read (parityCircuitCode ch).step m
    (perceptWithReward (ch.cue x) r) (2 * k + 1)).mpr ?_
  rw [parityCircuitCode_ops hk ch m, parityCircuitCode_eval ch m]
  have hLegal : PolyAction.Legal (perceptWithReward (ch.cue x) r).available
      (workBitAct ch.two (boolParity k (fun i =>
        readSource read (perceptWithReward (ch.cue x) r) (ch.coord i)))) := by
    cases boolParity k (fun i =>
      readSource read (perceptWithReward (ch.cue x) r) (ch.coord i))
    · exact ch.actFalseLegal x
    · exact ch.actTrueLegal x
  rw [legalizeReads_of_legal hLegal]

theorem parityCircuitCode_resourceBounded {iface : PolyInterface} {Idx : Type}
    {read : PolyPercept iface → Idx → Bool} {k : Nat} (hk : 1 ≤ k)
    (ch : SourceParityChannelCue read k)
    {maxBytes maxEnc maxDec maxMem : Nat} (hEnc : 1 ≤ maxEnc) (hDec : 1 ≤ maxDec) :
    ResourceBoundedPolyAgent ((parityCircuitCode ch).toCostedPolyAgent read)
      ⟨maxBytes, maxEnc, maxDec, maxMem, 2 * k + iface.maxActions.word.toNat + 1⟩ := by
  have hCodec : PolyCodecWithin ((parityCircuitCode ch).toCostedPolyAgent read).agent
      maxBytes maxEnc maxDec maxMem :=
    ⟨Unit, finOneExactCodec, Nat.zero_le maxBytes, hEnc, hDec, Nat.zero_le maxMem, Nat.le_refl 0⟩
  have hWork : WorkWithin ((parityCircuitCode ch).toCostedPolyAgent read)
      (2 * k + iface.maxActions.word.toNat + 1) := by
    refine ((parityCircuitCode ch).workWithin_iff read _).mpr fun m p => ?_
    rw [parityCircuitCode_ops hk ch m p]
    have hLeg := legalizeReads_le_succ p.available
      (((parityCircuitCode ch).step m).eval read p Fin.elim0).1
    omega
  exact ⟨hCodec, hWork⟩

theorem parityCircuitCode_score {iface : PolyInterface} {Idx : Type}
    {read : PolyPercept iface → Idx → Bool} {k : Nat}
    (ch : SourceParityChannelCue read k) (T : Nat) :
    sourceParityStreamScore ch T ((parityCircuitCode ch).toCostedPolyAgent read).agent =
      T * 2 ^ (k * T) := by
  rw [sourceParityStream_score_eq_sum_hits]
  have hHit : ∀ (t : Fin T) (stream : Fin T → Fin k → Bool),
      parityStepHit ch.two (stream t)
        (PolyKernel.actionAt (sourceParityStreamWorld ch T stream)
          ((parityCircuitCode ch).toCostedPolyAgent read).agent (0, 0, false) t.val) = true := by
    intro t stream
    have hFst := sourceParityStream_state_fst ch T stream
      ((parityCircuitCode ch).toCostedPolyAgent read).agent t.val
    have hStLt : (PolyKernel.stateAt (sourceParityStreamWorld ch T stream)
        ((parityCircuitCode ch).toCostedPolyAgent read).agent (0, 0, false) t.val).1 < T := by
      rw [hFst]
      exact t.isLt
    have hP := sourceParityStreamWorld_percept_lt ch T stream
      (PolyKernel.stateAt (sourceParityStreamWorld ch T stream)
        ((parityCircuitCode ch).toCostedPolyAgent read).agent (0, 0, false) t.val) hStLt
    have hFin : (⟨(PolyKernel.stateAt (sourceParityStreamWorld ch T stream)
        ((parityCircuitCode ch).toCostedPolyAgent read).agent (0, 0, false) t.val).1,
        hStLt⟩ : Fin T) = t := Fin.ext hFst
    unfold PolyKernel.actionAt PolyKernel.perceptAt
    rw [hP, hFin]
    let mem := PolyKernel.memoryAt (sourceParityStreamWorld ch T stream)
      ((parityCircuitCode ch).toCostedPolyAgent read).agent (0, 0, false) t.val
    let rew : Binary32 :=
      if (PolyKernel.stateAt (sourceParityStreamWorld ch T stream)
        ((parityCircuitCode ch).toCostedPolyAgent read).agent (0, 0, false) t.val).2.2
      then ⟨0x3f800000⟩ else .zero
    change parityStepHit ch.two (stream t)
      (legalizeAction (ch.cue (stream t)).available
        (((parityCircuitCode ch).step mem).eval read
          (perceptWithReward (ch.cue (stream t)) rew) Fin.elim0).1) = true
    rw [parityCircuitCode_eval ch mem (perceptWithReward (ch.cue (stream t)) rew)]
    have hCoords : (fun i => readSource read
        (perceptWithReward (ch.cue (stream t)) rew) (ch.coord i)) = stream t := by
      funext i
      exact ch.readsCoord (stream t) rew i
    rw [hCoords]
    have hLegal : PolyAction.Legal (ch.cue (stream t)).available
        (workBitAct ch.two (boolParity k (stream t))) := by
      cases boolParity k (stream t)
      · exact ch.actFalseLegal (stream t)
      · exact ch.actTrueLegal (stream t)
    unfold legalizeAction
    rw [ite_eq_left (show (ch.cue (stream t)).available.allowed[
      workBitAct ch.two (boolParity k (stream t))] = true from hLegal)]
    simp [parityStepHit]
  have hCard : Fintype.card (Fin T → Fin k → Bool) = 2 ^ (k * T) := by
    simp [Nat.pow_mul]
  simp [hHit, hCard]

theorem circuitWork_sourceParity_classResourceGap {iface : PolyInterface} {Idx : Type}
    {read : PolyPercept iface → Idx → Bool} {k T : Nat} (hk : 1 ≤ k) (hT : 1 ≤ T)
    (ch : SourceParityChannelCue read k)
    {maxBytes maxEnc maxDec maxMem : Nat} (hEnc : 1 ≤ maxEnc) (hDec : 1 ≤ maxDec) :
    ClassResourceGap (circuitWorkClass iface Idx read) (sourceParityStreamScore ch T)
      ⟨maxBytes, maxEnc, maxDec, maxMem, 2 * k⟩
      ⟨maxBytes, maxEnc, maxDec, maxMem, 2 * k + iface.maxActions.word.toNat + 1⟩ := by
  refine ⟨⟨le_rfl, le_rfl, le_rfl, le_rfl,
      show 2 * k ≤ 2 * k + iface.maxActions.word.toNat + 1 by omega⟩,
    (parityCircuitCode ch).toCostedPolyAgent read,
    ⟨parityCircuitCode_resourceBounded hk ch hEnc hDec, parityCircuitCode ch, rfl⟩, ?_⟩
  intro bounded ⟨hRes, code, hEq⟩
  rw [parityCircuitCode_score ch T]
  rw [← hEq] at hRes ⊢
  have hB := (code.workWithin_iff read (2 * k)).mp hRes.2
  have hHalf := circuitWorkAgent_sourceParity_score_le_half ch T
    (code.toCircuitWorkAgent read (2 * k) hB) (Nat.le_refl _)
  have hPos : 0 < T * 2 ^ (k * T) := Nat.mul_pos hT (Nat.pow_pos (by decide))
  change sourceParityStreamScore ch T (code.toCostedPolyAgent read).agent < T * 2 ^ (k * T)
  have hHalf' :
      2 * sourceParityStreamScore ch T (code.toCostedPolyAgent read).agent ≤ T * 2 ^ (k * T) :=
    hHalf
  omega

theorem circuitWork_sourceParity_workDependent {iface : PolyInterface} {Idx : Type}
    {read : PolyPercept iface → Idx → Bool} {k T : Nat} (hk : 1 ≤ k) (hT : 1 ≤ T)
    (ch : SourceParityChannelCue read k)
    {maxBytes maxEnc maxDec maxMem : Nat} (hEnc : 1 ≤ maxEnc) (hDec : 1 ≤ maxDec) :
    ∃ target : Nat, WorkDependent
      (fun work => ∀ costed : CostedPolyAgent iface,
        WithinCostedPolyClass (circuitWorkClass iface Idx read)
          ⟨maxBytes, maxEnc, maxDec, maxMem, work⟩ costed →
        sourceParityStreamScore ch T costed.agent < target)
      (2 * k) (2 * k + iface.maxActions.word.toNat + 1) :=
  (circuitWork_sourceParity_classResourceGap hk hT ch hEnc hDec).workDependent Nat.lt_irrefl

def nonAvailAllParityIface (k : Nat) : PolyInterface where
  maxActions := ⟨3, by decide⟩
  maxTokens := 0
  maxScalars := k
  signalCount := 0

def nonAvailAllActionMask : ActionMask (⟨3, by decide⟩ : Word.Count) where
  allowed := #v[true, true, false]
  nonempty := ⟨⟨0, by decide⟩, rfl⟩

theorem nonAvailAllActionMask_ne_all :
    nonAvailAllActionMask ≠ ActionMask.all (⟨3, by decide⟩ : Word.Count) := by
  intro hEq
  have h2 : nonAvailAllActionMask.allowed[2] =
      (ActionMask.all (⟨3, by decide⟩ : Word.Count)).allowed[2] := by
    rw [hEq]
  simp [nonAvailAllActionMask, ActionMask.all] at h2

def nonAvailAllScalarMaskCue (k : Nat) :
    SourceParityChannelCue (scalarMaskProbe (nonAvailAllParityIface k)) k where
  two := by dsimp only [nonAvailAllParityIface]; decide
  coord i := .inl i
  coordInjective _ _ hEq := Sum.inl.inj hEq
  cue x :=
    { obs :=
        { tokens := []
          tokensBounded := Nat.zero_le 0
          scalars := Vector.replicate k (Bounded32.project unitSigned .zero)
          scalarMask := Vector.ofFn x }
      available := nonAvailAllActionMask
      reward := .zero
      signals := #v[] }
  actFalseLegal _ := rfl
  actTrueLegal _ := rfl
  nonLeaking x y _ s hAgree := by
    cases s with
    | inl i =>
      change (Vector.ofFn x)[i.val] = (Vector.ofFn y)[i.val]
      rw [Vector.getElem_ofFn, Vector.getElem_ofFn]
      exact hAgree i rfl
    | inr a => rfl
  readsCoord x _ i := by
    change (Vector.ofFn x)[i.val] = x i
    rw [Vector.getElem_ofFn]

theorem circuitWork_nonAvailAll_scalarMask_parity_family (k T : Nat) (hk : 2 ≤ k) (hT : 1 ≤ T)
    (maxBytes maxEnc maxDec maxMem : Nat) (hEnc : 1 ≤ maxEnc) (hDec : 1 ≤ maxDec) :
    (∀ x, ((nonAvailAllScalarMaskCue k).cue x).available ≠
        ActionMask.all (nonAvailAllParityIface k).maxActions) ∧
    (∃ bounded : CostedPolyAgent (nonAvailAllParityIface k),
      WithinCostedPolyClass
        (circuitWorkClass (nonAvailAllParityIface k) (Fin k)
          (scalarMaskProbe (nonAvailAllParityIface k)))
        ⟨maxBytes, maxEnc, maxDec, maxMem, 2 * k⟩ bounded) ∧
    ClassResourceGap
      (circuitWorkClass (nonAvailAllParityIface k) (Fin k)
        (scalarMaskProbe (nonAvailAllParityIface k)))
      (sourceParityStreamScore (nonAvailAllScalarMaskCue k) T)
      ⟨maxBytes, maxEnc, maxDec, maxMem, 2 * k⟩
      ⟨maxBytes, maxEnc, maxDec, maxMem, 2 * k + 4⟩ ∧
    ∃ target : Nat, WorkDependent
      (fun work => ∀ costed : CostedPolyAgent (nonAvailAllParityIface k),
        WithinCostedPolyClass
          (circuitWorkClass (nonAvailAllParityIface k) (Fin k)
            (scalarMaskProbe (nonAvailAllParityIface k)))
          ⟨maxBytes, maxEnc, maxDec, maxMem, work⟩ costed →
        sourceParityStreamScore (nonAvailAllScalarMaskCue k) T costed.agent < target)
      (2 * k) (2 * k + 4) := by
  have hk1 : 1 ≤ k := Nat.le_trans (by decide) hk
  have hGap := circuitWork_sourceParity_classResourceGap hk1 hT (nonAvailAllScalarMaskCue k)
    (maxBytes := maxBytes) (maxMem := maxMem) hEnc hDec
  have hInhab : WithinCostedPolyClass
      (circuitWorkClass (nonAvailAllParityIface k) (Fin k)
        (scalarMaskProbe (nonAvailAllParityIface k)))
      ⟨maxBytes, maxEnc, maxDec, maxMem, 2 * k⟩
      ((constLastCircuitCode (nonAvailAllParityIface k) (Fin k)).toCostedPolyAgent
        (scalarMaskProbe (nonAvailAllParityIface k))) :=
    constLastCircuitCode_resourceBounded (nonAvailAllParityIface k) (Fin k)
      (scalarMaskProbe (nonAvailAllParityIface k)) hEnc hDec (by
        change 3 ≤ 2 * k
        omega)
  exact ⟨fun _ => nonAvailAllActionMask_ne_all, ⟨_, hInhab⟩, hGap, hGap.workDependent Nat.lt_irrefl⟩

def maskParityIface (k : Nat) (hSmall : k + 2 < UInt64.size) : PolyInterface where
  maxActions := ⟨UInt64.ofNat (k + 2), by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hSmall]
    omega⟩
  maxTokens := 0
  maxScalars := 0
  signalCount := 0

private theorem maskParityIface_actions_eq (k : Nat) (hSmall : k + 2 < UInt64.size) :
    (maskParityIface k hSmall).maxActions.word.toNat = k + 2 := by
  change (UInt64.ofNat (k + 2)).toNat = k + 2
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hSmall]

def maskParityCue (k : Nat) (hSmall : k + 2 < UInt64.size) :
    SourceParityChannelCue
      (fun (_ : PolyPercept (maskParityIface k hSmall)) (idx : Empty) => idx.elim) k where
  two := by rw [maskParityIface_actions_eq]; omega
  coord i := .inr ⟨i.val + 2, by rw [maskParityIface_actions_eq]; omega⟩
  coordInjective i j hEq := by
    have hFin := Sum.inr.inj hEq
    have hVal : i.val + 2 = j.val + 2 := congrArg Fin.val hFin
    exact Fin.ext (by omega)
  cue x :=
    { obs := (defaultPolyPercept (maskParityIface k hSmall)).obs
      available :=
        { allowed := Vector.ofFn fun a : Fin (maskParityIface k hSmall).maxActions.word.toNat =>
            if a.val < 2 then true
            else if hK : a.val - 2 < k then x ⟨a.val - 2, hK⟩
            else false
          nonempty := ⟨⟨0, (maskParityIface k hSmall).maxActions.positive⟩, by simp⟩ }
      reward := .zero
      signals := (defaultPolyPercept (maskParityIface k hSmall)).signals }
  actFalseLegal x := by
    unfold PolyAction.Legal workBitAct
    have h0 : 0 < (maskParityIface k hSmall).maxActions.word.toNat :=
      (maskParityIface k hSmall).maxActions.positive
    change (Vector.ofFn (fun a : Fin (maskParityIface k hSmall).maxActions.word.toNat =>
      if a.val < 2 then true
      else if hK : a.val - 2 < k then x ⟨a.val - 2, hK⟩
      else false))[0]'h0 = true
    rw [Vector.getElem_ofFn]
    simp
  actTrueLegal x := by
    unfold PolyAction.Legal workBitAct
    have hAct := maskParityIface_actions_eq k hSmall
    have h1 : 1 < (maskParityIface k hSmall).maxActions.word.toNat := by omega
    change (Vector.ofFn (fun a : Fin (maskParityIface k hSmall).maxActions.word.toNat =>
      if a.val < 2 then true
      else if hK : a.val - 2 < k then x ⟨a.val - 2, hK⟩
      else false))[1]'h1 = true
    rw [Vector.getElem_ofFn]
    simp
  nonLeaking x y _ s hAgree := by
    cases s with
    | inl idx => exact idx.elim
    | inr a =>
      have hAct := maskParityIface_actions_eq k hSmall
      change (Vector.ofFn _)[a.val] = (Vector.ofFn _)[a.val]
      rw [Vector.getElem_ofFn, Vector.getElem_ofFn]
      by_cases h2 : a.val < 2
      · simp [h2]
      · by_cases hK : a.val - 2 < k
        · simp only [h2, ↓reduceIte, hK, ↓reduceDIte]
          have hLt : a.val - 2 + 2 < (maskParityIface k hSmall).maxActions.word.toNat := by omega
          have hEq : a = ⟨a.val - 2 + 2, hLt⟩ := Fin.ext (by dsimp only; omega)
          exact hAgree ⟨a.val - 2, hK⟩ (congrArg Sum.inr hEq)
        · simp [h2, hK]
  readsCoord x _ i := by
    have hAct := maskParityIface_actions_eq k hSmall
    have hi : i.val + 2 < (maskParityIface k hSmall).maxActions.word.toNat := by omega
    change (Vector.ofFn (fun a : Fin (maskParityIface k hSmall).maxActions.word.toNat =>
      if a.val < 2 then true
      else if hK : a.val - 2 < k then x ⟨a.val - 2, hK⟩
      else false))[i.val + 2]'hi = x i
    rw [Vector.getElem_ofFn]
    have hNotLt : ¬ i.val + 2 < 2 := by omega
    have hSub : i.val + 2 - 2 = i.val := by omega
    simp [hNotLt, hSub, i.isLt]

theorem maskParityCue_not_availAll {k : Nat} (hk : 1 ≤ k) (hSmall : k + 2 < UInt64.size) :
    ∃ x : Fin k → Bool,
      ((maskParityCue k hSmall).cue x).available ≠
        ActionMask.all (maskParityIface k hSmall).maxActions := by
  refine ⟨fun _ => false, fun hEq => ?_⟩
  have hAct := maskParityIface_actions_eq k hSmall
  have h2Lt : 2 < (maskParityIface k hSmall).maxActions.word.toNat := by omega
  let a2 : PolyAction (maskParityIface k hSmall) := ⟨2, h2Lt⟩
  have hAt : ((maskParityCue k hSmall).cue (fun _ => false)).available.allowed[a2] =
      (ActionMask.all (maskParityIface k hSmall).maxActions).allowed[a2] := by
    rw [hEq]
  have hRhs : (ActionMask.all (maskParityIface k hSmall).maxActions).allowed[a2] = true :=
    ActionMask.all_legal a2
  have hLhs : ((maskParityCue k hSmall).cue (fun _ => false)).available.allowed[a2] = false := by
    change (Vector.ofFn (fun a : Fin (maskParityIface k hSmall).maxActions.word.toNat =>
      if a.val < 2 then true
      else if hK : a.val - 2 < k then (fun _ : Fin k => false) ⟨a.val - 2, hK⟩
      else false))[2]'h2Lt = false
    rw [Vector.getElem_ofFn]
    simp
  rw [hLhs, hRhs] at hAt
  exact Bool.noConfusion hAt

theorem circuitWork_maskParity_family (k T : Nat) (hk : 2 ≤ k) (hT : 1 ≤ T)
    (hSmall : k + 2 < UInt64.size)
    (maxBytes maxEnc maxDec maxMem : Nat) (hEnc : 1 ≤ maxEnc) (hDec : 1 ≤ maxDec) :
    (∃ bounded : CostedPolyAgent (maskParityIface k hSmall),
      WithinCostedPolyClass
        (circuitWorkClass (maskParityIface k hSmall) Empty (fun _ idx => idx.elim))
        ⟨maxBytes, maxEnc, maxDec, maxMem, 2 * k⟩ bounded) ∧
    ClassResourceGap
      (circuitWorkClass (maskParityIface k hSmall) Empty (fun _ idx => idx.elim))
      (sourceParityStreamScore (maskParityCue k hSmall) T)
      ⟨maxBytes, maxEnc, maxDec, maxMem, 2 * k⟩
      ⟨maxBytes, maxEnc, maxDec, maxMem, 3 * k + 3⟩ ∧
    ∃ target : Nat, WorkDependent
      (fun work => ∀ costed : CostedPolyAgent (maskParityIface k hSmall),
        WithinCostedPolyClass
          (circuitWorkClass (maskParityIface k hSmall) Empty (fun _ idx => idx.elim))
          ⟨maxBytes, maxEnc, maxDec, maxMem, work⟩ costed →
        sourceParityStreamScore (maskParityCue k hSmall) T costed.agent < target)
      (2 * k) (3 * k + 3) := by
  have hk1 : 1 ≤ k := Nat.le_trans (by decide) hk
  have hGap := circuitWork_sourceParity_classResourceGap hk1 hT (maskParityCue k hSmall)
    (maxBytes := maxBytes) (maxMem := maxMem) hEnc hDec
  have hActs : 2 * k + (maskParityIface k hSmall).maxActions.word.toNat + 1 = 3 * k + 3 := by
    rw [maskParityIface_actions_eq]
    omega
  rw [hActs] at hGap
  have hInhab : WithinCostedPolyClass
      (circuitWorkClass (maskParityIface k hSmall) Empty (fun _ idx => idx.elim))
      ⟨maxBytes, maxEnc, maxDec, maxMem, 2 * k⟩
      ((constLastCircuitCode (maskParityIface k hSmall) Empty).toCostedPolyAgent
        (fun _ idx => idx.elim)) :=
    constLastCircuitCode_resourceBounded (maskParityIface k hSmall) Empty (fun _ idx => idx.elim)
      hEnc hDec (by rw [maskParityIface_actions_eq]; omega)
  exact ⟨⟨_, hInhab⟩, hGap, hGap.workDependent Nat.lt_irrefl⟩

def parityChannelToSource {iface : PolyInterface} {Idx : Type}
    {read : PolyPercept iface → Idx → Bool} {k : Nat}
    (two : 2 ≤ iface.maxActions.word.toNat) (ch : ParityChannelCue read k)
    (hId : ch.decodeVal = id) : SourceParityChannelCue read k where
  two := two
  coord i := .inl (ch.coord i)
  coordInjective _ _ hEq := ch.coordInjective (Sum.inl.inj hEq)
  cue := ch.cue
  actFalseLegal x := by rw [ch.availAll x]; exact ActionMask.all_legal _
  actTrueLegal x := by rw [ch.availAll x]; exact ActionMask.all_legal _
  nonLeaking x y r s hAgree := by
    cases s with
    | inl idx =>
      exact ch.nonLeaking x y r idx fun i hIdx => hAgree i (congrArg Sum.inl hIdx)
    | inr a =>
      change (ch.cue x).available.allowed[a] = (ch.cue y).available.allowed[a]
      rw [ch.availAll x, ch.availAll y]
  readsCoord x r i := by
    unfold readSource
    have hR := ch.readsCoord x r i
    simpa [hId] using hR

theorem queryWork_no_classResourceGap_from_k {iface : PolyInterface} {Idx Val : Type}
    {read : PolyPercept iface → Idx → Val} {k T : Nat}
    (two : 2 ≤ iface.maxActions.word.toNat) (ch : ParityChannelCue read k)
    {maxBytes maxEnc maxDec maxMem tightWork looseWork : Nat}
    (hTight : k ≤ tightWork) (hEnc : 1 ≤ maxEnc) (hDec : 1 ≤ maxDec) :
    ¬ ClassResourceGap (queryWorkClass iface Idx Val read) (parityStreamScore two ch T)
      ⟨maxBytes, maxEnc, maxDec, maxMem, tightWork⟩
      ⟨maxBytes, maxEnc, maxDec, maxMem, looseWork⟩ := by
  intro gap
  obtain ⟨costed, _, hBetter⟩ := gap.strictlyBetter
  have hRes : ResourceBoundedPolyAgent ((parityQueryCode two ch).toCostedPolyAgent read)
      ⟨maxBytes, maxEnc, maxDec, maxMem, tightWork⟩ :=
    ResourceBoundedPolyAgent.mono
      (tight := ⟨maxBytes, maxEnc, maxDec, maxMem, k⟩)
      (loose := ⟨maxBytes, maxEnc, maxDec, maxMem, tightWork⟩)
      ⟨le_rfl, le_rfl, le_rfl, le_rfl, hTight⟩
      (parityQueryCode_resourceBounded two ch hEnc hDec)
  have hLt := hBetter ((parityQueryCode two ch).toCostedPolyAgent read)
    ⟨hRes, parityQueryCode two ch, rfl⟩
  rw [parityQueryCode_score two ch T] at hLt
  have hMax := parityStreamScore_le_full two ch T costed.agent
  omega

theorem circuitWork_vs_queryWork_leaf_separation (k T : Nat) (hk : 1 ≤ k) (hT : 1 ≤ T)
    (maxBytes maxEnc maxDec maxMem : Nat) (hEnc : 1 ≤ maxEnc) (hDec : 1 ≤ maxDec) :
    let ch := scalarMaskParityCue (iface := parityIface k) (Nat.le_refl k)
    (∃ bounded : CostedPolyAgent (parityIface k),
      WithinCostedPolyClass
        (circuitWorkClass (parityIface k) (Fin k) (scalarMaskProbe (parityIface k)))
        ⟨maxBytes, maxEnc, maxDec, maxMem, 2 * k⟩ bounded) ∧
    ClassResourceGap
      (circuitWorkClass (parityIface k) (Fin k) (scalarMaskProbe (parityIface k)))
      (parityStreamScore (two := parityIface_two k) ch T)
      ⟨maxBytes, maxEnc, maxDec, maxMem, 2 * k⟩
      ⟨maxBytes, maxEnc, maxDec, maxMem, 2 * k + 3⟩ ∧
    ¬ ClassResourceGap
      (queryWorkClass (parityIface k) (Fin k) Bool (scalarMaskProbe (parityIface k)))
      (parityStreamScore (two := parityIface_two k) ch T)
      ⟨maxBytes, maxEnc, maxDec, maxMem, 2 * k⟩
      ⟨maxBytes, maxEnc, maxDec, maxMem, 2 * k + 3⟩ := by
  let ch := scalarMaskParityCue (iface := parityIface k) (Nat.le_refl k)
  let sch := parityChannelToSource (parityIface_two k) ch rfl
  have hScoreEq : sourceParityStreamScore sch T =
      parityStreamScore (two := parityIface_two k) ch T := by
    funext agent
    rfl
  have hGap := circuitWork_sourceParity_classResourceGap hk hT sch
    (maxBytes := maxBytes) (maxMem := maxMem) hEnc hDec
  rw [hScoreEq] at hGap
  have hNoGap := queryWork_no_classResourceGap_from_k (two := parityIface_two k) ch (T := T)
    (maxBytes := maxBytes) (maxMem := maxMem) (tightWork := 2 * k) (looseWork := 2 * k + 3)
    (by omega) hEnc hDec
  have hInhab : WithinCostedPolyClass
      (circuitWorkClass (parityIface k) (Fin k) (scalarMaskProbe (parityIface k)))
      ⟨maxBytes, maxEnc, maxDec, maxMem, 2 * k⟩
      ((constLastCircuitCode (parityIface k) (Fin k)).toCostedPolyAgent
        (scalarMaskProbe (parityIface k))) :=
    constLastCircuitCode_resourceBounded (parityIface k) (Fin k)
      (scalarMaskProbe (parityIface k)) hEnc hDec (by
        change 2 ≤ 2 * k
        omega)
  exact ⟨⟨_, hInhab⟩, hGap, hNoGap⟩

end AcornVerif.PolyWork
