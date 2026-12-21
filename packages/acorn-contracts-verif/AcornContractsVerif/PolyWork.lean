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

end AcornVerif.PolyWork
