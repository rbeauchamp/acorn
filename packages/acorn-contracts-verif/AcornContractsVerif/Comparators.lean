module

public import AcornContracts.Composition
public import AcornContractsVerif.Capacity
public import AcornContractsVerif.KernelPersistence
public import AcornContractsVerif.Perceiving
public import AcornContractsVerif.PolyKernel

@[expose] public section

namespace AcornVerif.Comparators
open Acorn Acorn.Features Acorn.Poly Acorn.Composition AcornVerif.Kernel AcornVerif.PolyKernel

variable {iface : Interface} {piface : PolyInterface}

abbrev IsExperienceFree (agent : Kernel.Agent iface) : Prop :=
  Kernel.ExperienceFree agent

abbrev IsOpenLoop (agent : Kernel.Agent iface) : Prop :=
  Kernel.OpenLoop agent

abbrev IsReactive (agent : Kernel.Agent iface) : Prop :=
  Kernel.Reactive agent

def IsRewardDriven (agent : Kernel.Agent iface) : Prop :=
  Kernel.FeedbackDriven
    (fun p : Percept iface => (p.reward, p.frame.signals, p.frame.potentials, p.frame.achieved))
    agent

def IsRewardOnly (family : WorldClass iface) (agent : Kernel.Agent iface) : Prop :=
  ∃ shadow : Kernel.Agent iface, IsRewardDriven shadow ∧
    ∀ index time,
      Kernel.stateAt (family.world index) agent (family.start index) time =
        Kernel.stateAt (family.world index) shadow (family.start index) time ∧
      Kernel.actionAt (family.world index) agent (family.start index) time =
        Kernel.actionAt (family.world index) shadow (family.start index) time

theorem IsRewardDriven.isRewardOnly {family : WorldClass iface} {agent : Kernel.Agent iface}
    (driven : IsRewardDriven agent) : IsRewardOnly family agent :=
  ⟨agent, driven, fun _ _ => ⟨rfl, rfl⟩⟩

theorem signalOnly_rewardDriven {agent : Kernel.Agent iface}
    (obsIndep : ∀ memory (p₁ p₂ : Percept iface),
      p₁.reward = p₂.reward → p₁.frame.signals = p₂.frame.signals →
      p₁.frame.potentials = p₂.frame.potentials → p₁.frame.achieved = p₂.frame.achieved →
      agent.act memory p₁ = agent.act memory p₂) :
    IsRewardDriven agent := by
  intro first second time hAgree
  have hMem : ∀ t, t ≤ time →
      Kernel.driven agent first t = Kernel.driven agent second t := by
    intro t ht
    induction t with
    | zero => rfl
    | succ t ih =>
      have hPrev := ih (Nat.le_of_succ_le ht)
      have hStep := hAgree t (Nat.le_of_succ_le ht)
      have hR : (first t).reward = (second t).reward := congrArg Prod.fst hStep
      have hS : (first t).frame.signals = (second t).frame.signals :=
        congrArg (fun x => x.2.1) hStep
      have hP : (first t).frame.potentials = (second t).frame.potentials :=
        congrArg (fun x => x.2.2.1) hStep
      have hA : (first t).frame.achieved = (second t).frame.achieved :=
        congrArg (fun x => x.2.2.2) hStep
      change (agent.act (Kernel.driven agent first t) (first t)).2 =
        (agent.act (Kernel.driven agent second t) (second t)).2
      rw [hPrev]
      exact congrArg Prod.snd (obsIndep _ (first t) (second t) hR hS hP hA)
  have hT := hAgree time le_rfl
  have hR : (first time).reward = (second time).reward := congrArg Prod.fst hT
  have hS : (first time).frame.signals = (second time).frame.signals :=
    congrArg (fun x => x.2.1) hT
  have hP : (first time).frame.potentials = (second time).frame.potentials :=
    congrArg (fun x => x.2.2.1) hT
  have hA : (first time).frame.achieved = (second time).frame.achieved :=
    congrArg (fun x => x.2.2.2) hT
  change (agent.act (Kernel.driven agent first time) (first time)).1 =
    (agent.act (Kernel.driven agent second time) (second time)).1
  rw [hMem time le_rfl]
  exact congrArg Prod.fst (obsIndep _ (first time) (second time) hR hS hP hA)

theorem signalOnly_isRewardOnly {family : WorldClass iface} {agent : Kernel.Agent iface}
    (obsIndep : ∀ memory (p₁ p₂ : Percept iface),
      p₁.reward = p₂.reward → p₁.frame.signals = p₂.frame.signals →
      p₁.frame.potentials = p₂.frame.potentials → p₁.frame.achieved = p₂.frame.achieved →
      agent.act memory p₁ = agent.act memory p₂) :
    IsRewardOnly family agent :=
  (signalOnly_rewardDriven obsIndep).isRewardOnly

def StatePartition.toKeepsOnly {agent : Kernel.Agent iface}
    (part : StatePartition agent.Memory)
    (auxLaw : part.auxiliary.Carrier → part.learned.Carrier → Percept iface →
      part.auxiliary.Carrier)
    (lawful : ∀ memory percept,
      part.auxiliary.project (agent.act memory percept).2 =
        auxLaw (part.auxiliary.project memory) (part.learned.project memory) percept) :
    KeepsOnly agent part.learned.Carrier part.auxiliary.Carrier auxLaw where
  learned := part.learned.project
  named := part.auxiliary.project
  isSealed := by
    intro left right same
    have hl : part.learned.project left = part.learned.project right := congrArg Prod.fst same
    have ha : part.auxiliary.project left = part.auxiliary.project right := congrArg Prod.snd same
    rw [← part.splitReconstruct left, ← part.splitReconstruct right, hl, ha]
  lawful := lawful

def StopsLearningBeforeHorizon {Resource : Type} (family : WorldClass iface)
    (within : Resource → Kernel.Agent iface → Prop) (bound : Resource)
    (cutoff horizon : ℕ) (agent : Kernel.Agent iface) : Prop :=
  cutoff < horizon ∧ within bound agent ∧ FreezesOnClass family agent cutoff

def CounterfactuallyFrozenOnClass (family : WorldClass iface)
    {agent : Kernel.Agent iface} {Learned Named : Type}
    {law : Named → Learned → Percept iface → Named}
    (keeps : KeepsOnly agent Learned Named law) (cutoff : ℕ) : Prop :=
  ∀ index, CounterfactuallyFrozen keeps (Kernel.memoryAt (family.world index) agent
    (family.start index) cutoff)

theorem CounterfactuallyFrozenOnClass.stopsOnClass {family : WorldClass iface}
    {agent : Kernel.Agent iface} {Learned Named : Type}
    {law : Named → Learned → Percept iface → Named}
    {keeps : KeepsOnly agent Learned Named law} {cutoff : ℕ}
    (frozen : CounterfactuallyFrozenOnClass family keeps cutoff) :
    ∀ index, StopsLearningAt keeps (family.world index) (family.start index) cutoff :=
  fun index => (frozen index).stopsLearningAt

theorem perceptAt_add (world : Kernel.World iface) (agent : Kernel.Agent iface)
    (start : world.State) (first second : ℕ) :
    Kernel.perceptAt world agent start (first + second) =
      Kernel.perceptAt world (agent.resume (Kernel.memoryAt world agent start first))
        (Kernel.stateAt world agent start first) second :=
  congrArg world.percept (Kernel.stateAt_add world agent start first second)

theorem actionAt_add (world : Kernel.World iface) (agent : Kernel.Agent iface)
    (start : world.State) (first second : ℕ) :
    Kernel.actionAt world agent start (first + second) =
      Kernel.actionAt world (agent.resume (Kernel.memoryAt world agent start first))
        (Kernel.stateAt world agent start first) second := by
  unfold Kernel.actionAt
  rw [Kernel.memoryAt_add, perceptAt_add]
  rfl

theorem response_spliced (agent : Kernel.Agent iface) (pre suf : ℕ → Percept iface)
    (step later : ℕ) :
    Kernel.response agent (Kernel.spliced pre step suf) (step + later) =
      Kernel.response (agent.resume (Kernel.driven agent pre step)) suf later := by
  have hNotLt : ¬ step + later < step := by omega
  change (agent.act (Kernel.driven agent (Kernel.spliced pre step suf) (step + later))
    (Kernel.spliced pre step suf (step + later))).1 =
    (agent.act (Kernel.driven (agent.resume (Kernel.driven agent pre step)) suf later)
      (suf later)).1
  rw [Kernel.driven_spliced, Kernel.spliced, ite_eq_right hNotLt, Nat.add_sub_cancel_left]

def recentPerceptWindow (percepts : ℕ → Percept iface) (w later : ℕ) :
    Fin w → Option (Percept iface) :=
  fun i => if i.val + 1 ≤ later then some (percepts (later - (i.val + 1))) else none

def canonicalPercepts (w later : ℕ) (win : Fin w → Option (Percept iface))
    (curr : Percept iface) (k : ℕ) : Percept iface :=
  if k = later then curr
  else if h : k < later ∧ later - k - 1 < w then (win ⟨later - k - 1, h.2⟩).getD curr
  else curr

def FreezesWithRecentWindowFrom (agent : Kernel.Agent iface) (frozen : agent.Memory) (w : ℕ) :
    Prop :=
  ∃ policy : ℕ → (Fin w → Option (Percept iface)) → Percept iface → Kernel.Act iface,
    ∀ (percepts : ℕ → Percept iface) (later : ℕ),
      Kernel.response (agent.resume frozen) percepts later =
        policy later (recentPerceptWindow percepts w later) (percepts later)

def FreezesWithRecentWindowAt (agent : Kernel.Agent iface) (world : Kernel.World iface)
    (start : world.State) (time w : ℕ) : Prop :=
  FreezesWithRecentWindowFrom agent (Kernel.memoryAt world agent start time) w

def FreezesWithRecentWindowOnClass (family : WorldClass iface) (agent : Kernel.Agent iface)
    (time w : ℕ) : Prop :=
  ∀ index, FreezesWithRecentWindowAt agent (family.world index) (family.start index) time w

theorem freezesWithRecentWindowFrom_iff_recentAgree {agent : Kernel.Agent iface}
    {frozen : agent.Memory} {w : ℕ} :
    FreezesWithRecentWindowFrom agent frozen w ↔
      ∀ (first second : ℕ → Percept iface) (later : ℕ),
        (∀ k, k ≤ later → later ≤ k + w → first k = second k) →
        Kernel.response (agent.resume frozen) first later =
          Kernel.response (agent.resume frozen) second later := by
  constructor
  · rintro ⟨policy, hPol⟩ first second later hAgree
    rw [hPol first later, hPol second later]
    have hCur : first later = second later := hAgree later le_rfl (Nat.le_add_right later w)
    have hWin : recentPerceptWindow first w later = recentPerceptWindow second w later := by
      funext i
      unfold recentPerceptWindow
      split
      · rename_i hle
        exact congrArg some (hAgree (later - (i.val + 1)) (Nat.sub_le _ _) (by omega))
      · rfl
    rw [hWin, hCur]
  · intro hAgree
    refine ⟨fun later win curr =>
      Kernel.response (agent.resume frozen) (canonicalPercepts w later win curr) later,
      fun percepts later => ?_⟩
    refine hAgree percepts
      (canonicalPercepts w later (recentPerceptWindow percepts w later) (percepts later))
      later fun k hle hwin => ?_
    unfold canonicalPercepts
    by_cases hEq : k = later
    · rw [ite_eq_left hEq, hEq]
    · rw [ite_eq_right hEq]
      have hCond : k < later ∧ later - k - 1 < w := by omega
      rw [dite_eq_left hCond]
      unfold recentPerceptWindow
      have hIn : (later - k - 1) + 1 ≤ later := by omega
      rw [ite_eq_left hIn]
      have hSub : later - ((later - k - 1) + 1) = k := by omega
      rw [hSub]
      rfl

theorem FreezesFrom.freezesWithRecentWindow_zero {agent : Kernel.Agent iface}
    {frozen : agent.Memory} (freezes : FreezesFrom agent frozen) :
    FreezesWithRecentWindowFrom agent frozen 0 := by
  obtain ⟨advance, law⟩ := freezes
  refine ⟨fun later _ curr => (agent.act (Kernel.advanced advance frozen later) curr).1,
    fun percepts later => ?_⟩
  change (agent.act (Kernel.driven (agent.resume frozen) percepts later)
    (percepts later)).1 = _
  rw [FreezesFrom.driven_eq law percepts later]

theorem FreezesAt.freezesWithRecentWindow_zero {agent : Kernel.Agent iface}
    {world : Kernel.World iface} {start : world.State} {time : ℕ}
    (freezes : FreezesAt agent world start time) :
    FreezesWithRecentWindowAt agent world start time 0 :=
  FreezesFrom.freezesWithRecentWindow_zero freezes

theorem FreezesOnClass.freezesWithRecentWindow_zero {family : WorldClass iface}
    {agent : Kernel.Agent iface} {time : ℕ} (freezes : FreezesOnClass family agent time) :
    FreezesWithRecentWindowOnClass family agent time 0 :=
  fun index => FreezesAt.freezesWithRecentWindow_zero (freezes index)

theorem FreezesWithRecentWindowFrom.mono_window {agent : Kernel.Agent iface}
    {frozen : agent.Memory} {w₁ w₂ : ℕ}
    (freezes : FreezesWithRecentWindowFrom agent frozen w₁) (hw : w₁ ≤ w₂) :
    FreezesWithRecentWindowFrom agent frozen w₂ := by
  rw [freezesWithRecentWindowFrom_iff_recentAgree] at freezes ⊢
  intro first second later hAgree
  exact freezes first second later fun k hle hwin => hAgree k hle (by omega)

theorem FreezesWithRecentWindowAt.mono_window {agent : Kernel.Agent iface}
    {world : Kernel.World iface} {start : world.State} {time w₁ w₂ : ℕ}
    (freezes : FreezesWithRecentWindowAt agent world start time w₁) (hw : w₁ ≤ w₂) :
    FreezesWithRecentWindowAt agent world start time w₂ :=
  FreezesWithRecentWindowFrom.mono_window freezes hw

theorem FreezesWithRecentWindowOnClass.mono_window {family : WorldClass iface}
    {agent : Kernel.Agent iface} {time w₁ w₂ : ℕ}
    (freezes : FreezesWithRecentWindowOnClass family agent time w₁) (hw : w₁ ≤ w₂) :
    FreezesWithRecentWindowOnClass family agent time w₂ :=
  fun index => (freezes index).mono_window hw

theorem FreezesWithRecentWindowFrom.later {agent : Kernel.Agent iface} {frozen : agent.Memory}
    {w : ℕ} (freezes : FreezesWithRecentWindowFrom agent frozen w)
    (percepts : ℕ → Percept iface) (step : ℕ) :
    FreezesWithRecentWindowFrom agent (Kernel.driven (agent.resume frozen) percepts step) w := by
  have hFreezes := freezesWithRecentWindowFrom_iff_recentAgree.mp freezes
  refine (freezesWithRecentWindowFrom_iff_recentAgree (agent := agent)
    (frozen := Kernel.driven (agent.resume frozen) percepts step) (w := w)).mpr ?_
  intro first second later hAgree
  have hL := response_spliced (agent.resume frozen) percepts first step later
  have hR := response_spliced (agent.resume frozen) percepts second step later
  have hEq :
      Kernel.response (agent.resume frozen) (Kernel.spliced percepts step first) (step + later) =
        Kernel.response (agent.resume frozen) (Kernel.spliced percepts step second)
          (step + later) := by
    refine hFreezes _ _ (step + later) fun j hle hwin => ?_
    unfold Kernel.spliced
    by_cases hj : j < step
    · rw [ite_eq_left hj, ite_eq_left hj]
    · rw [ite_eq_right hj, ite_eq_right hj]
      exact hAgree (j - step) (by omega) (by omega)
  change Kernel.response ((agent.resume frozen).resume
      (Kernel.driven (agent.resume frozen) percepts step)) first later =
    Kernel.response ((agent.resume frozen).resume
      (Kernel.driven (agent.resume frozen) percepts step)) second later
  rw [← hL, ← hR]
  exact hEq

theorem FreezesWithRecentWindowAt.mono_time {agent : Kernel.Agent iface}
    {world : Kernel.World iface} {start : world.State} {first second w : ℕ}
    (freezes : FreezesWithRecentWindowAt agent world start first w) (order : first ≤ second) :
    FreezesWithRecentWindowAt agent world start second w := by
  have split : second = first + (second - first) := (Nat.add_sub_of_le order).symm
  rw [FreezesWithRecentWindowAt, split, Kernel.memoryAt_add, Kernel.memoryAt_driven]
  exact freezes.later _ (second - first)

theorem FreezesWithRecentWindowOnClass.mono_time {family : WorldClass iface}
    {agent : Kernel.Agent iface} {first second w : ℕ}
    (freezes : FreezesWithRecentWindowOnClass family agent first w) (order : first ≤ second) :
    FreezesWithRecentWindowOnClass family agent second w :=
  fun index => (freezes index).mono_time order

theorem FreezesWithRecentWindowOnClass.mono {family : WorldClass iface}
    {agent : Kernel.Agent iface} {t₁ t₂ w₁ w₂ : ℕ}
    (freezes : FreezesWithRecentWindowOnClass family agent t₁ w₁) (ht : t₁ ≤ t₂) (hw : w₁ ≤ w₂) :
    FreezesWithRecentWindowOnClass family agent t₂ w₂ :=
  (freezes.mono_time ht).mono_window hw

theorem IsExperienceFree.freezesWithRecentWindowOnClass {agent : Kernel.Agent iface}
    (free : IsExperienceFree agent) (family : WorldClass iface) (time w : ℕ) :
    FreezesWithRecentWindowOnClass family agent time w :=
  (FreezesOnClass.freezesWithRecentWindow_zero (free.freezesOnClass family time)).mono_window
    (Nat.zero_le w)

theorem IsReactive.freezesWithRecentWindowOnClass {agent : Kernel.Agent iface}
    (react : IsReactive agent) (family : WorldClass iface) (time w : ℕ) :
    FreezesWithRecentWindowOnClass family agent time w := by
  obtain ⟨rule, hRule⟩ := react
  intro index
  refine ⟨fun _ _ curr => rule curr, fun percepts later => ?_⟩
  exact hRule (Kernel.driven (agent.resume
    (Kernel.memoryAt (family.world index) agent (family.start index) time)) percepts later)
    (percepts later)

theorem FreezesWithRecentWindowAt.actionAt_eq_of_recent_eq
    {agent : Kernel.Agent iface} {w₁ w₂ : Kernel.World iface}
    {s₁ : w₁.State} {s₂ : w₂.State} {cutoff w later : ℕ}
    (frozen : FreezesWithRecentWindowAt agent w₁ s₁ cutoff w)
    (hMem : Kernel.memoryAt w₁ agent s₁ cutoff = Kernel.memoryAt w₂ agent s₂ cutoff)
    (hAgree : ∀ k, k ≤ later → later ≤ k + w →
      Kernel.perceptAt w₁ agent s₁ (cutoff + k) =
        Kernel.perceptAt w₂ agent s₂ (cutoff + k)) :
    Kernel.actionAt w₁ agent s₁ (cutoff + later) =
      Kernel.actionAt w₂ agent s₂ (cutoff + later) := by
  rw [actionAt_add w₁ agent s₁ cutoff later, actionAt_add w₂ agent s₂ cutoff later,
    Kernel.actionAt_response, Kernel.actionAt_response, ← hMem]
  refine (freezesWithRecentWindowFrom_iff_recentAgree.mp frozen) _ _ later fun k hle hwin => ?_
  have h1 := (perceptAt_add w₁ agent s₁ cutoff k).symm
  have h2 := (perceptAt_add w₂ agent s₂ cutoff k).symm
  rw [← hMem] at h2
  rw [h1, h2]
  exact hAgree k hle hwin

structure PublicSolverClass (iface : Interface) (Within : Kernel.Agent iface → Prop) where
  Params : Type
  Admissible : Params → Prop
  nonempty : ∃ p, Admissible p
  solver : Params → Kernel.Agent iface
  within : ∀ p, Admissible p → Within (solver p)

structure UncomposedConstituents (iface : Interface) where
  ConstituentId : Type
  agent : ConstituentId → Kernel.Agent iface

structure SoundNaiveWiring (iface : Interface) (Within : Kernel.Agent iface → Prop)
    (constituents : UncomposedConstituents iface) where
  Params : Type
  Admissible : Params → Prop
  nonempty : ∃ p, Admissible p
  members : Params → List constituents.ConstituentId
  wire : (p : Params) →
    ((c : constituents.ConstituentId) → c ∈ members p → Kernel.Agent iface) →
    Kernel.Agent iface
  within : ∀ p, Admissible p → Within (wire p fun c _ => constituents.agent c)

def SoundNaiveWiring.wired {iface : Interface} {Within : Kernel.Agent iface → Prop}
    {constituents : UncomposedConstituents iface}
    (nw : SoundNaiveWiring iface Within constituents) (p : nw.Params) : Kernel.Agent iface :=
  nw.wire p fun c _ => constituents.agent c

def PolyExperienceFree (agent : PolyAgent piface) : Prop :=
  ∃ advance : agent.Memory → agent.Memory,
    ∀ memory percept, (agent.act memory percept).2 = advance memory

def PolyOpenLoop (agent : PolyAgent piface) : Prop :=
  ∃ (advance : agent.Memory → agent.Memory)
    (choose : agent.Memory → ActionMask piface.maxActions → PolyAction piface),
    ∀ memory percept,
      agent.act memory percept = (choose memory percept.available, advance memory)

def PolyReactive (agent : PolyAgent piface) : Prop :=
  ∃ rule : PolyPercept piface → PolyAction piface,
    ∀ memory percept, (agent.act memory percept).1 = rule percept

theorem PolyOpenLoop.experienceFree {agent : PolyAgent piface} (blind : PolyOpenLoop agent) :
    PolyExperienceFree agent := by
  obtain ⟨advance, choose, law⟩ := blind
  exact ⟨advance, fun memory percept => congrArg Prod.snd (law memory percept)⟩

def PolyRewardDriven (agent : PolyAgent piface) : Prop :=
  ∀ (first second : ℕ → PolyPercept piface) (time : ℕ),
    (∀ earlier, earlier ≤ time →
      (first earlier).reward = (second earlier).reward ∧
        (first earlier).available = (second earlier).available ∧
        (first earlier).signals = (second earlier).signals) →
    PolyKernel.response agent first time = PolyKernel.response agent second time

def PolyRunsAsRewardOnly (family : PolyWorldClass piface) (agent : PolyAgent piface) : Prop :=
  ∃ shadow : PolyAgent piface, PolyRewardDriven shadow ∧
    ∀ index time,
      PolyKernel.stateAt (family.world index) agent (family.start index) time =
        PolyKernel.stateAt (family.world index) shadow (family.start index) time ∧
      PolyKernel.actionAt (family.world index) agent (family.start index) time =
        PolyKernel.actionAt (family.world index) shadow (family.start index) time

theorem PolyRewardDriven.runsAsRewardOnly {family : PolyWorldClass piface}
    {agent : PolyAgent piface} (driven : PolyRewardDriven agent) :
    PolyRunsAsRewardOnly family agent :=
  ⟨agent, driven, fun _ _ => ⟨rfl, rfl⟩⟩

theorem polySignalOnly_rewardDriven {agent : PolyAgent piface}
    (obsIndep : ∀ memory (p₁ p₂ : PolyPercept piface),
      p₁.reward = p₂.reward → p₁.available = p₂.available → p₁.signals = p₂.signals →
      agent.act memory p₁ = agent.act memory p₂) :
    PolyRewardDriven agent := by
  intro first second time hAgree
  have hMem : ∀ t, t ≤ time →
      PolyKernel.driven agent first t = PolyKernel.driven agent second t := by
    intro t ht
    induction t with
    | zero => rfl
    | succ t ih =>
      have hPrev := ih (Nat.le_of_succ_le ht)
      have hStep := hAgree t (Nat.le_of_succ_le ht)
      change (agent.act (PolyKernel.driven agent first t) (first t)).2 =
        (agent.act (PolyKernel.driven agent second t) (second t)).2
      rw [hPrev]
      exact congrArg Prod.snd (obsIndep _ (first t) (second t) hStep.1 hStep.2.1 hStep.2.2)
  have hT := hAgree time le_rfl
  change (agent.act (PolyKernel.driven agent first time) (first time)).1 =
    (agent.act (PolyKernel.driven agent second time) (second time)).1
  rw [hMem time le_rfl]
  exact congrArg Prod.fst (obsIndep _ (first time) (second time) hT.1 hT.2.1 hT.2.2)

theorem polySignalOnly_runsAsRewardOnly {family : PolyWorldClass piface} {agent : PolyAgent piface}
    (obsIndep : ∀ memory (p₁ p₂ : PolyPercept piface),
      p₁.reward = p₂.reward → p₁.available = p₂.available → p₁.signals = p₂.signals →
      agent.act memory p₁ = agent.act memory p₂) :
    PolyRunsAsRewardOnly family agent :=
  (polySignalOnly_rewardDriven obsIndep).runsAsRewardOnly

def polySignalOnlyAgent (Memory : Type) (initial : Memory)
    (step : Memory → Binary32 → ActionMask piface.maxActions →
      Vector Binary32 piface.signalCount → PolyAction piface × Memory)
    (stepLegal : ∀ mem r avail sigs, PolyAction.Legal avail (step mem r avail sigs).1) :
    PolyAgent piface where
  Memory := Memory
  initial := initial
  act mem percept := step mem percept.reward percept.available percept.signals
  legal mem percept := stepLegal mem percept.reward percept.available percept.signals

theorem polySignalOnlyAgent_rewardDriven (Memory : Type) (initial : Memory)
    (step : Memory → Binary32 → ActionMask piface.maxActions →
      Vector Binary32 piface.signalCount → PolyAction piface × Memory)
    (stepLegal : ∀ mem r avail sigs, PolyAction.Legal avail (step mem r avail sigs).1) :
    PolyRewardDriven (polySignalOnlyAgent Memory initial step stepLegal) :=
  polySignalOnly_rewardDriven fun mem p₁ p₂ hR hA hS => by
    change step mem p₁.reward p₁.available p₁.signals = step mem p₂.reward p₂.available p₂.signals
    rw [hR, hA, hS]

theorem polySignalOnlyAgent_runsAsRewardOnly (family : PolyWorldClass piface)
    (Memory : Type) (initial : Memory)
    (step : Memory → Binary32 → ActionMask piface.maxActions →
      Vector Binary32 piface.signalCount → PolyAction piface × Memory)
    (stepLegal : ∀ mem r avail sigs, PolyAction.Legal avail (step mem r avail sigs).1) :
    PolyRunsAsRewardOnly family (polySignalOnlyAgent Memory initial step stepLegal) :=
  (polySignalOnlyAgent_rewardDriven Memory initial step stepLegal).runsAsRewardOnly

def PolyFreezesFrom (agent : PolyAgent piface) (frozen : agent.Memory) : Prop :=
  ∃ advance : agent.Memory → agent.Memory, ∀ (later : ℕ) (percept : PolyPercept piface),
    (agent.act (Kernel.advanced advance frozen later) percept).2 =
      advance (Kernel.advanced advance frozen later)

def PolyFreezesAt (agent : PolyAgent piface) (world : PolyWorld piface)
    (start : world.State) (time : ℕ) : Prop :=
  PolyFreezesFrom agent (PolyKernel.memoryAt world agent start time)

def PolyFreezesOnClass (family : PolyWorldClass piface) (agent : PolyAgent piface)
    (time : ℕ) : Prop :=
  ∀ index, PolyFreezesAt agent (family.world index) (family.start index) time

theorem PolyExperienceFree.freezesFrom {agent : PolyAgent piface}
    (free : PolyExperienceFree agent) (frozen : agent.Memory) :
    PolyFreezesFrom agent frozen := by
  obtain ⟨advance, law⟩ := free
  exact ⟨advance, fun later percept => law (Kernel.advanced advance frozen later) percept⟩

theorem PolyExperienceFree.freezesOnClass {agent : PolyAgent piface}
    (free : PolyExperienceFree agent) (family : PolyWorldClass piface) (time : ℕ) :
    PolyFreezesOnClass family agent time :=
  fun index => free.freezesFrom (PolyKernel.memoryAt (family.world index) agent
    (family.start index) time)

theorem PolyFreezesFrom.driven_eq {agent : PolyAgent piface} {frozen : agent.Memory}
    {advance : agent.Memory → agent.Memory}
    (law : ∀ (later : ℕ) (percept : PolyPercept piface),
      (agent.act (Kernel.advanced advance frozen later) percept).2 =
        advance (Kernel.advanced advance frozen later))
    (percepts : ℕ → PolyPercept piface) (later : ℕ) :
    PolyKernel.driven (agent.resume frozen) percepts later =
      Kernel.advanced advance frozen later := by
  induction later with
  | zero => rfl
  | succ later ih =>
    change (agent.act (PolyKernel.driven (agent.resume frozen) percepts later)
        (percepts later)).2 = advance (Kernel.advanced advance frozen later)
    rw [ih]
    exact law later (percepts later)

theorem PolyFreezesFrom.memoryAt_eq {agent : PolyAgent piface} {frozen : agent.Memory}
    {advance : agent.Memory → agent.Memory}
    (law : ∀ (later : ℕ) (percept : PolyPercept piface),
      (agent.act (Kernel.advanced advance frozen later) percept).2 =
        advance (Kernel.advanced advance frozen later))
    (world : PolyWorld piface) (start : world.State) (later : ℕ) :
    PolyKernel.memoryAt world (agent.resume frozen) start later =
      Kernel.advanced advance frozen later := by
  rw [PolyKernel.memoryAt_driven]
  exact PolyFreezesFrom.driven_eq law _ later

theorem PolyFreezesFrom.later {agent : PolyAgent piface} {frozen : agent.Memory}
    (freezes : PolyFreezesFrom agent frozen) (percepts : ℕ → PolyPercept piface) (step : ℕ) :
    PolyFreezesFrom agent (PolyKernel.driven (agent.resume frozen) percepts step) := by
  obtain ⟨advance, law⟩ := freezes
  rw [PolyFreezesFrom.driven_eq law percepts step]
  refine ⟨advance, fun later percept => ?_⟩
  rw [Kernel.advanced_add]
  exact law (step + later) percept

theorem PolyFreezesAt.mono {agent : PolyAgent piface} {world : PolyWorld piface}
    {start : world.State} {first second : ℕ}
    (freezes : PolyFreezesAt agent world start first) (order : first ≤ second) :
    PolyFreezesAt agent world start second := by
  have split : second = first + (second - first) := (Nat.add_sub_of_le order).symm
  rw [PolyFreezesAt, split, PolyKernel.memoryAt_add, PolyKernel.memoryAt_driven]
  exact freezes.later _ (second - first)

theorem PolyFreezesOnClass.mono {family : PolyWorldClass piface} {agent : PolyAgent piface}
    {first second : ℕ} (freezes : PolyFreezesOnClass family agent first) (order : first ≤ second) :
    PolyFreezesOnClass family agent second :=
  fun index => (freezes index).mono order

theorem polyStateAt_add (world : PolyWorld piface) (agent : PolyAgent piface)
    (start : world.State) (first second : ℕ) :
    PolyKernel.stateAt world agent start (first + second) =
      PolyKernel.stateAt world (agent.resume (PolyKernel.memoryAt world agent start first))
        (PolyKernel.stateAt world agent start first) second :=
  congrArg Prod.fst (PolyKernel.loop_add world agent start first second)

theorem polyPerceptAt_add (world : PolyWorld piface) (agent : PolyAgent piface)
    (start : world.State) (first second : ℕ) :
    PolyKernel.perceptAt world agent start (first + second) =
      PolyKernel.perceptAt world (agent.resume (PolyKernel.memoryAt world agent start first))
        (PolyKernel.stateAt world agent start first) second :=
  congrArg world.percept (polyStateAt_add world agent start first second)

theorem polyActionAt_add (world : PolyWorld piface) (agent : PolyAgent piface)
    (start : world.State) (first second : ℕ) :
    PolyKernel.actionAt world agent start (first + second) =
      PolyKernel.actionAt world (agent.resume (PolyKernel.memoryAt world agent start first))
        (PolyKernel.stateAt world agent start first) second := by
  unfold PolyKernel.actionAt
  rw [PolyKernel.memoryAt_add, polyPerceptAt_add]
  rfl

theorem polyDriven_congr (agent : PolyAgent piface) (first second : ℕ → PolyPercept piface)
    (time : ℕ) (agree : ∀ k, k < time → first k = second k) :
    PolyKernel.driven agent first time = PolyKernel.driven agent second time := by
  induction time with
  | zero => rfl
  | succ time ih =>
    have hPrev := ih fun k hk => agree k (Nat.lt_succ_of_lt hk)
    have hCur := agree time (Nat.lt_succ_self time)
    change (agent.act (PolyKernel.driven agent first time) (first time)).2 =
      (agent.act (PolyKernel.driven agent second time) (second time)).2
    rw [hPrev, hCur]

theorem polyDriven_splice (agent : PolyAgent piface) (pre suf : ℕ → PolyPercept piface)
    (step later : ℕ) :
    PolyKernel.driven agent (fun j => if j < step then pre j else suf (j - step)) (step + later) =
      PolyKernel.driven (agent.resume (PolyKernel.driven agent pre step)) suf later := by
  induction later with
  | zero =>
    rw [Nat.add_zero]
    exact polyDriven_congr agent _ pre step fun k hk => by simp [hk]
  | succ later ih =>
    change (agent.act (PolyKernel.driven agent
        (fun j => if j < step then pre j else suf (j - step)) (step + later))
      (if step + later < step then pre (step + later) else suf (step + later - step))).2 =
      (agent.act (PolyKernel.driven (agent.resume (PolyKernel.driven agent pre step)) suf later)
        (suf later)).2
    have hNotLt : ¬ step + later < step := by omega
    rw [ih, ite_eq_right hNotLt, Nat.add_sub_cancel_left]

theorem polyResponse_splice (agent : PolyAgent piface) (pre suf : ℕ → PolyPercept piface)
    (step later : ℕ) :
    PolyKernel.response agent (fun j => if j < step then pre j else suf (j - step)) (step + later) =
      PolyKernel.response (agent.resume (PolyKernel.driven agent pre step)) suf later := by
  have hNotLt : ¬ step + later < step := by omega
  change (agent.act (PolyKernel.driven agent
      (fun j => if j < step then pre j else suf (j - step)) (step + later))
    (if step + later < step then pre (step + later) else suf (step + later - step))).1 =
    (agent.act (PolyKernel.driven (agent.resume (PolyKernel.driven agent pre step)) suf later)
      (suf later)).1
  rw [polyDriven_splice, ite_eq_right hNotLt, Nat.add_sub_cancel_left]

def recentPolyWindow (percepts : ℕ → PolyPercept piface) (w later : ℕ) :
    Fin w → Option (PolyPercept piface) :=
  fun i => if i.val + 1 ≤ later then some (percepts (later - (i.val + 1))) else none

def canonicalPolyPercepts (w later : ℕ) (win : Fin w → Option (PolyPercept piface))
    (curr : PolyPercept piface) (k : ℕ) : PolyPercept piface :=
  if k = later then curr
  else if h : k < later ∧ later - k - 1 < w then (win ⟨later - k - 1, h.2⟩).getD curr
  else curr

def PolyFreezesWithWindowFrom (agent : PolyAgent piface) (frozen : agent.Memory) (w : ℕ) : Prop :=
  ∃ policy : ℕ → (Fin w → Option (PolyPercept piface)) → PolyPercept piface → PolyAction piface,
    ∀ (percepts : ℕ → PolyPercept piface) (later : ℕ),
      PolyKernel.response (agent.resume frozen) percepts later =
        policy later (recentPolyWindow percepts w later) (percepts later)

def PolyFreezesWithWindowAt (agent : PolyAgent piface) (world : PolyWorld piface)
    (start : world.State) (time w : ℕ) : Prop :=
  PolyFreezesWithWindowFrom agent (PolyKernel.memoryAt world agent start time) w

def PolyFreezesWithWindowOnClass (family : PolyWorldClass piface) (agent : PolyAgent piface)
    (time w : ℕ) : Prop :=
  ∀ index, PolyFreezesWithWindowAt agent (family.world index) (family.start index) time w

theorem polyFreezesWithWindowFrom_iff_recentAgree {agent : PolyAgent piface}
    {frozen : agent.Memory} {w : ℕ} :
    PolyFreezesWithWindowFrom agent frozen w ↔
      ∀ (first second : ℕ → PolyPercept piface) (later : ℕ),
        (∀ k, k ≤ later → later ≤ k + w → first k = second k) →
        PolyKernel.response (agent.resume frozen) first later =
          PolyKernel.response (agent.resume frozen) second later := by
  constructor
  · rintro ⟨policy, hPol⟩ first second later hAgree
    rw [hPol first later, hPol second later]
    have hCur : first later = second later := hAgree later le_rfl (Nat.le_add_right later w)
    have hWin : recentPolyWindow first w later = recentPolyWindow second w later := by
      funext i
      unfold recentPolyWindow
      split
      · rename_i hle
        exact congrArg some (hAgree (later - (i.val + 1)) (Nat.sub_le _ _) (by omega))
      · rfl
    rw [hWin, hCur]
  · intro hAgree
    refine ⟨fun later win curr =>
      PolyKernel.response (agent.resume frozen) (canonicalPolyPercepts w later win curr) later,
      fun percepts later => ?_⟩
    refine hAgree percepts
      (canonicalPolyPercepts w later (recentPolyWindow percepts w later) (percepts later))
      later fun k hle hwin => ?_
    unfold canonicalPolyPercepts
    by_cases hEq : k = later
    · rw [ite_eq_left hEq, hEq]
    · rw [ite_eq_right hEq]
      have hCond : k < later ∧ later - k - 1 < w := by omega
      rw [dite_eq_left hCond]
      unfold recentPolyWindow
      have hIn : (later - k - 1) + 1 ≤ later := by omega
      rw [ite_eq_left hIn]
      have hSub : later - ((later - k - 1) + 1) = k := by omega
      rw [hSub]
      rfl

theorem PolyFreezesFrom.freezesWithWindow_zero {agent : PolyAgent piface} {frozen : agent.Memory}
    (freezes : PolyFreezesFrom agent frozen) :
    PolyFreezesWithWindowFrom agent frozen 0 := by
  obtain ⟨advance, law⟩ := freezes
  refine ⟨fun later _ curr => (agent.act (Kernel.advanced advance frozen later) curr).1,
    fun percepts later => ?_⟩
  change (agent.act (PolyKernel.driven (agent.resume frozen) percepts later)
    (percepts later)).1 = _
  rw [PolyFreezesFrom.driven_eq law percepts later]

theorem PolyFreezesAt.freezesWithWindow_zero {agent : PolyAgent piface} {world : PolyWorld piface}
    {start : world.State} {time : ℕ} (freezes : PolyFreezesAt agent world start time) :
    PolyFreezesWithWindowAt agent world start time 0 :=
  PolyFreezesFrom.freezesWithWindow_zero freezes

theorem PolyFreezesOnClass.freezesWithWindow_zero {family : PolyWorldClass piface}
    {agent : PolyAgent piface} {time : ℕ} (freezes : PolyFreezesOnClass family agent time) :
    PolyFreezesWithWindowOnClass family agent time 0 :=
  fun index => (freezes index).freezesWithWindow_zero

theorem PolyFreezesWithWindowFrom.mono_window {agent : PolyAgent piface} {frozen : agent.Memory}
    {w₁ w₂ : ℕ} (freezes : PolyFreezesWithWindowFrom agent frozen w₁) (hw : w₁ ≤ w₂) :
    PolyFreezesWithWindowFrom agent frozen w₂ := by
  rw [polyFreezesWithWindowFrom_iff_recentAgree] at freezes ⊢
  intro first second later hAgree
  exact freezes first second later fun k hle hwin => hAgree k hle (by omega)

theorem PolyFreezesWithWindowAt.mono_window {agent : PolyAgent piface} {world : PolyWorld piface}
    {start : world.State} {time w₁ w₂ : ℕ}
    (freezes : PolyFreezesWithWindowAt agent world start time w₁) (hw : w₁ ≤ w₂) :
    PolyFreezesWithWindowAt agent world start time w₂ :=
  PolyFreezesWithWindowFrom.mono_window freezes hw

theorem PolyFreezesWithWindowOnClass.mono_window {family : PolyWorldClass piface}
    {agent : PolyAgent piface} {time w₁ w₂ : ℕ}
    (freezes : PolyFreezesWithWindowOnClass family agent time w₁) (hw : w₁ ≤ w₂) :
    PolyFreezesWithWindowOnClass family agent time w₂ :=
  fun index => (freezes index).mono_window hw

theorem PolyFreezesWithWindowFrom.later {agent : PolyAgent piface} {frozen : agent.Memory} {w : ℕ}
    (freezes : PolyFreezesWithWindowFrom agent frozen w) (percepts : ℕ → PolyPercept piface)
    (step : ℕ) :
    PolyFreezesWithWindowFrom agent (PolyKernel.driven (agent.resume frozen) percepts step) w := by
  have hFreezes := polyFreezesWithWindowFrom_iff_recentAgree.mp freezes
  refine (polyFreezesWithWindowFrom_iff_recentAgree (agent := agent)
    (frozen := PolyKernel.driven (agent.resume frozen) percepts step) (w := w)).mpr ?_
  intro first second later hAgree
  have hL := polyResponse_splice (agent.resume frozen) percepts first step later
  have hR := polyResponse_splice (agent.resume frozen) percepts second step later
  have hEq :
      PolyKernel.response (agent.resume frozen)
          (fun j => if j < step then percepts j else first (j - step)) (step + later) =
        PolyKernel.response (agent.resume frozen)
          (fun j => if j < step then percepts j else second (j - step)) (step + later) := by
    refine hFreezes _ _ (step + later) fun j hle hwin => ?_
    by_cases hj : j < step
    · rw [ite_eq_left hj, ite_eq_left hj]
    · rw [ite_eq_right hj, ite_eq_right hj]
      exact hAgree (j - step) (by omega) (by omega)
  change PolyKernel.response ((agent.resume frozen).resume
      (PolyKernel.driven (agent.resume frozen) percepts step)) first later =
    PolyKernel.response ((agent.resume frozen).resume
      (PolyKernel.driven (agent.resume frozen) percepts step)) second later
  rw [← hL, ← hR]
  exact hEq

theorem PolyFreezesWithWindowAt.mono_time {agent : PolyAgent piface} {world : PolyWorld piface}
    {start : world.State} {first second w : ℕ}
    (freezes : PolyFreezesWithWindowAt agent world start first w) (order : first ≤ second) :
    PolyFreezesWithWindowAt agent world start second w := by
  have split : second = first + (second - first) := (Nat.add_sub_of_le order).symm
  rw [PolyFreezesWithWindowAt, split, PolyKernel.memoryAt_add, PolyKernel.memoryAt_driven]
  exact freezes.later _ (second - first)

theorem PolyFreezesWithWindowOnClass.mono_time {family : PolyWorldClass piface}
    {agent : PolyAgent piface} {first second w : ℕ}
    (freezes : PolyFreezesWithWindowOnClass family agent first w) (order : first ≤ second) :
    PolyFreezesWithWindowOnClass family agent second w :=
  fun index => (freezes index).mono_time order

theorem PolyFreezesWithWindowOnClass.mono {family : PolyWorldClass piface}
    {agent : PolyAgent piface} {t₁ t₂ w₁ w₂ : ℕ}
    (freezes : PolyFreezesWithWindowOnClass family agent t₁ w₁) (ht : t₁ ≤ t₂) (hw : w₁ ≤ w₂) :
    PolyFreezesWithWindowOnClass family agent t₂ w₂ :=
  (freezes.mono_time ht).mono_window hw

theorem PolyExperienceFree.freezesWithWindowOnClass {agent : PolyAgent piface}
    (free : PolyExperienceFree agent) (family : PolyWorldClass piface) (time w : ℕ) :
    PolyFreezesWithWindowOnClass family agent time w :=
  ((free.freezesOnClass family time).freezesWithWindow_zero).mono_window (Nat.zero_le w)

theorem PolyReactive.freezesWithWindowOnClass {agent : PolyAgent piface}
    (react : PolyReactive agent) (family : PolyWorldClass piface) (time w : ℕ) :
    PolyFreezesWithWindowOnClass family agent time w := by
  obtain ⟨rule, hRule⟩ := react
  intro index
  refine ⟨fun _ _ curr => rule curr, fun percepts later => ?_⟩
  exact hRule (PolyKernel.driven (agent.resume
    (PolyKernel.memoryAt (family.world index) agent (family.start index) time)) percepts later)
    (percepts later)

theorem PolyFreezesWithWindowAt.actionAt_eq_of_recent_eq
    {agent : PolyAgent piface} {w₁ w₂ : PolyWorld piface}
    {s₁ : w₁.State} {s₂ : w₂.State} {cutoff w later : ℕ}
    (frozen : PolyFreezesWithWindowAt agent w₁ s₁ cutoff w)
    (hMem : PolyKernel.memoryAt w₁ agent s₁ cutoff = PolyKernel.memoryAt w₂ agent s₂ cutoff)
    (hAgree : ∀ k, k ≤ later → later ≤ k + w →
      PolyKernel.perceptAt w₁ agent s₁ (cutoff + k) =
        PolyKernel.perceptAt w₂ agent s₂ (cutoff + k)) :
    PolyKernel.actionAt w₁ agent s₁ (cutoff + later) =
      PolyKernel.actionAt w₂ agent s₂ (cutoff + later) := by
  rw [polyActionAt_add w₁ agent s₁ cutoff later, polyActionAt_add w₂ agent s₂ cutoff later,
    PolyKernel.actionAt_response, PolyKernel.actionAt_response, ← hMem]
  refine (polyFreezesWithWindowFrom_iff_recentAgree.mp frozen) _ _ later fun k hle hwin => ?_
  have h1 := (polyPerceptAt_add w₁ agent s₁ cutoff k).symm
  have h2 := (polyPerceptAt_add w₂ agent s₂ cutoff k).symm
  rw [← hMem] at h2
  rw [h1, h2]
  exact hAgree k hle hwin

def polyOneStepWindowAgent
    (choose : Option (PolyPercept piface) → PolyPercept piface → PolyAction piface)
    (chooseLegal : ∀ prev curr, PolyAction.Legal curr.available (choose prev curr)) :
    PolyAgent piface where
  Memory := Option (PolyPercept piface)
  initial := none
  act prev curr := (choose prev curr, some curr)
  legal prev curr := chooseLegal prev curr

theorem polyOneStepWindowAgent_freezesWithWindow
    (choose : Option (PolyPercept piface) → PolyPercept piface → PolyAction piface)
    (chooseLegal : ∀ prev curr, PolyAction.Legal curr.available (choose prev curr))
    (frozen : Option (PolyPercept piface)) :
    PolyFreezesWithWindowFrom (polyOneStepWindowAgent choose chooseLegal) frozen 1 := by
  refine ⟨fun later win curr =>
    match later with
    | 0 => choose frozen curr
    | _ + 1 => choose (win ⟨0, by decide⟩) curr,
    fun percepts later => ?_⟩
  cases later with
  | zero => rfl
  | succ k =>
    change choose (some (percepts k)) (percepts (k + 1)) =
      choose (recentPolyWindow percepts 1 (k + 1) ⟨0, by decide⟩) (percepts (k + 1))
    simp [recentPolyWindow]

theorem polyOneStepWindowAgent_freezesWithWindowOnClass
    (family : PolyWorldClass piface)
    (choose : Option (PolyPercept piface) → PolyPercept piface → PolyAction piface)
    (chooseLegal : ∀ prev curr, PolyAction.Legal curr.available (choose prev curr))
    (time : ℕ) :
    PolyFreezesWithWindowOnClass family (polyOneStepWindowAgent choose chooseLegal) time 1 :=
  fun index => polyOneStepWindowAgent_freezesWithWindow choose chooseLegal
    (PolyKernel.memoryAt (family.world index) (polyOneStepWindowAgent choose chooseLegal)
      (family.start index) time)

theorem polyOneStepWindowAgent_not_freezesFrom
    (choose : Option (PolyPercept piface) → PolyPercept piface → PolyAction piface)
    (chooseLegal : ∀ prev curr, PolyAction.Legal curr.available (choose prev curr))
    (frozen : Option (PolyPercept piface))
    {p₁ p₂ : PolyPercept piface} (hNe : p₁ ≠ p₂) :
    ¬ PolyFreezesFrom (polyOneStepWindowAgent choose chooseLegal) frozen := by
  rintro ⟨advance, law⟩
  have hSame := (law 0 p₁).trans (law 0 p₂).symm
  change some p₁ = some p₂ at hSame
  exact hNe (Option.some.inj hSame)

structure PolyPublicSolverClass (piface : PolyInterface) (Within : PolyAgent piface → Prop) where
  Params : Type
  Admissible : Params → Prop
  nonempty : ∃ p, Admissible p
  solver : Params → PolyAgent piface
  within : ∀ p, Admissible p → Within (solver p)

structure PolyUncomposedConstituents (piface : PolyInterface) where
  ConstituentId : Type
  agent : ConstituentId → PolyAgent piface

structure PolySoundNaiveWiring (piface : PolyInterface) (Within : PolyAgent piface → Prop)
    (constituents : PolyUncomposedConstituents piface) where
  Params : Type
  Admissible : Params → Prop
  nonempty : ∃ p, Admissible p
  members : Params → List constituents.ConstituentId
  wire : (p : Params) →
    ((c : constituents.ConstituentId) → c ∈ members p → PolyAgent piface) →
    PolyAgent piface
  within : ∀ p, Admissible p → Within (wire p fun c _ => constituents.agent c)

def PolySoundNaiveWiring.wired {piface : PolyInterface} {Within : PolyAgent piface → Prop}
    {constituents : PolyUncomposedConstituents piface}
    (nw : PolySoundNaiveWiring piface Within constituents) (p : nw.Params) : PolyAgent piface :=
  nw.wire p fun c _ => constituents.agent c

def clockedPolicy (policy : ℕ → Percept iface → Act iface) : Kernel.Agent iface where
  Memory := ℕ × Unit
  initial := (0, ())
  act memory percept := (policy memory.1 percept, (memory.1 + 1, ()))

theorem clockedPolicy_experienceFree (policy : ℕ → Percept iface → Act iface) :
    IsExperienceFree (clockedPolicy policy) :=
  ⟨fun pair => (pair.1 + 1, ()), fun _ _ => rfl⟩

theorem clockedPolicy_freezesOnClass (policy : ℕ → Percept iface → Act iface)
    (family : WorldClass iface) (time : ℕ) :
    FreezesOnClass family (clockedPolicy policy) time :=
  (clockedPolicy_experienceFree policy).freezesOnClass family time

theorem twoPhaseSwitch_stopsLearning_separated (two : 2 ≤ iface.actions.word.toNat)
    (quiet hit : Percept iface) (isHit : Percept iface → Bool)
    (quietFalse : isHit quiet = false) (hitTrue : isHit hit = true) :
    ∃ learner : Kernel.Agent iface,
      MemoryWithin learner 2 ∧
      ∀ rival : Kernel.Agent iface,
        StopsLearningBeforeHorizon (twoPhaseSwitchClass quiet hit)
          (fun bits a => MemoryWithin a bits) 2 2 6 rival →
        twoPhaseSwitchScore quiet hit 2 rival < twoPhaseSwitchScore quiet hit 2 learner := by
  obtain ⟨_, learner, fits, beats⟩ :=
    twoPhaseSwitch_neverFinished two quiet hit isHit quietFalse hitTrue
  exact ⟨learner, fits, fun rival ⟨_, rivalFits, frozen⟩ => beats rival rivalFits frozen⟩

def cuedBitWorld (two : 2 ≤ iface.actions.word.toNat) (cue : Bool → Percept iface)
    (target : Bool) : Kernel.World iface where
  State := Option Bool
  step state action :=
    match state with
    | none => some (decide (action = bitAct two target))
    | some won => some won
  percept _ := cue target

def cuedBitClass (two : 2 ≤ iface.actions.word.toNat) (cue : Bool → Percept iface) :
    WorldClass iface where
  Index := Bool
  world target := cuedBitWorld two cue target
  start _ := none

def cuedBitScore (two : 2 ≤ iface.actions.word.toNat) (cue : Bool → Percept iface)
    (agent : Kernel.Agent iface) : ℕ :=
  (match Kernel.stateAt (cuedBitWorld two cue false) agent none 1 with
    | some true => 1
    | _ => 0) +
  (match Kernel.stateAt (cuedBitWorld two cue true) agent none 1 with
    | some true => 1
    | _ => 0)

theorem cuedBit_rewardOnly_le_one (two : 2 ≤ iface.actions.word.toNat)
    (cue : Bool → Percept iface)
    (sameReward : (cue false).reward = (cue true).reward)
    (sameSignals : (cue false).frame.signals = (cue true).frame.signals)
    (samePotentials : (cue false).frame.potentials = (cue true).frame.potentials)
    (sameAchieved : (cue false).frame.achieved = (cue true).frame.achieved)
    (rival : Kernel.Agent iface) (blind : IsRewardOnly (cuedBitClass two cue) rival) :
    cuedBitScore two cue rival ≤ 1 := by
  obtain ⟨shadow, hDriven, hTrace⟩ := blind
  have hActEq : Kernel.actionAt (cuedBitWorld two cue false) shadow none 0 =
      Kernel.actionAt (cuedBitWorld two cue true) shadow none 0 := by
    change Kernel.response shadow (Kernel.perceptAt (cuedBitWorld two cue false) shadow none) 0 =
      Kernel.response shadow (Kernel.perceptAt (cuedBitWorld two cue true) shadow none) 0
    refine hDriven _ _ 0 fun earlier hle => ?_
    cases Nat.le_zero.mp hle
    exact Prod.ext sameReward (Prod.ext sameSignals (Prod.ext samePotentials sameAchieved))
  have hS0 : Kernel.stateAt (cuedBitWorld two cue false) rival none 1 =
      some (decide (Kernel.actionAt (cuedBitWorld two cue false) shadow none 0 =
        bitAct two false)) :=
    (hTrace false 1).1
  have hS1 : Kernel.stateAt (cuedBitWorld two cue true) rival none 1 =
      some (decide (Kernel.actionAt (cuedBitWorld two cue true) shadow none 0 =
        bitAct two true)) :=
    (hTrace true 1).1
  unfold cuedBitScore
  rw [hS0, hS1, ← hActEq]
  have hNe : bitAct two false ≠ bitAct two true := by
    intro same
    have hVal := congrArg Fin.val same
    simp [bitAct] at hVal
  by_cases h0 : Kernel.actionAt (cuedBitWorld two cue false) shadow none 0 = bitAct two false
  · simp [h0, hNe]
  · by_cases h1 : Kernel.actionAt (cuedBitWorld two cue false) shadow none 0 = bitAct two true
    · simp [h1, hNe.symm]
    · simp [h0, h1]

theorem cuedBit_rewardOnly_separated (two : 2 ≤ iface.actions.word.toNat)
    (cue : Bool → Percept iface) (readCue : Percept iface → Bool)
    (reads : ∀ b, readCue (cue b) = b)
    (sameReward : (cue false).reward = (cue true).reward)
    (sameSignals : (cue false).frame.signals = (cue true).frame.signals)
    (samePotentials : (cue false).frame.potentials = (cue true).frame.potentials)
    (sameAchieved : (cue false).frame.achieved = (cue true).frame.achieved) :
    ∃ learner : Kernel.Agent iface,
      ∀ rival : Kernel.Agent iface,
        IsRewardOnly (cuedBitClass two cue) rival →
          cuedBitScore two cue rival < cuedBitScore two cue learner := by
  refine ⟨zeroMutableTableAgent two readCue, fun rival blind => ?_⟩
  have hRival :=
    cuedBit_rewardOnly_le_one two cue sameReward sameSignals samePotentials sameAchieved rival blind
  have hLearner : cuedBitScore two cue (zeroMutableTableAgent two readCue) = 2 := by
    simp [cuedBitScore, Kernel.stateAt, Kernel.loop, Kernel.interact, cuedBitWorld,
      zeroMutableTableAgent, reads]
  omega

def polyBitAct (two : 2 ≤ piface.maxActions.word.toNat) (choice : Bool) : PolyAction piface :=
  if choice then ⟨1, by omega⟩ else ⟨0, by omega⟩

def polyTwoPhaseWorld (quiet hit : PolyPercept piface) (secret : Bool) : PolyWorld piface where
  State := ℕ × Bool
  step state action :=
    if state.1 = 2 ∨ state.1 = 4 then
      (state.1 + 1, decide (action.val = if secret then 1 else 0))
    else
      (state.1 + 1, false)
  percept state := if state.2 then hit else quiet

def polyTwoPhaseClass (quiet hit : PolyPercept piface) : PolyWorldClass piface where
  Index := Bool
  world := polyTwoPhaseWorld quiet hit
  start _ := (0, false)

def polyTwoPhaseScore (quiet hit : PolyPercept piface) (agent : PolyAgent piface) : ℕ :=
  (if (PolyKernel.stateAt (polyTwoPhaseWorld quiet hit false) agent (0, false) 3).2 then 1 else 0) +
  (if (PolyKernel.stateAt (polyTwoPhaseWorld quiet hit false) agent (0, false) 5).2 then 1 else 0) +
  (if (PolyKernel.stateAt (polyTwoPhaseWorld quiet hit true) agent (0, false) 3).2 then 1 else 0) +
  (if (PolyKernel.stateAt (polyTwoPhaseWorld quiet hit true) agent (0, false) 5).2 then 1 else 0)

def polyTwoBitLearner (two : 2 ≤ piface.maxActions.word.toNat)
    (isHit : PolyPercept piface → Bool) : PolyAgent piface where
  Memory := Bool × Bool
  initial := (false, false)
  act memory percept :=
    let desired := polyBitAct two memory.2
    let chosen :=
      if percept.available.allowed[desired] = true then desired
      else percept.available.firstLegal
    (chosen,
      (!memory.1,
        if memory.1 then (if isHit percept then memory.2 else !memory.2) else memory.2))
  legal memory percept := by
    dsimp only
    split
    · rename_i h
      exact h
    · exact percept.available.firstLegal_allowed

theorem polyTwoPhase_state_step (quiet hit : PolyPercept piface) (secret : Bool)
    (agent : PolyAgent piface) :
    ∀ t, (PolyKernel.stateAt (polyTwoPhaseWorld quiet hit secret) agent (0, false) t).1 = t
  | 0 => rfl
  | t + 1 => by
    have ih := polyTwoPhase_state_step quiet hit secret agent t
    set st := PolyKernel.stateAt (polyTwoPhaseWorld quiet hit secret) agent (0, false) t
    set act := PolyKernel.actionAt (polyTwoPhaseWorld quiet hit secret) agent (0, false) t
    change (if st.1 = 2 ∨ st.1 = 4 then (st.1 + 1, decide (act.val = if secret then 1 else 0))
      else (st.1 + 1, false)).1 = t + 1
    by_cases hc : st.1 = 2 ∨ st.1 = 4
    · simp only [hc, ↓reduceIte]
      exact congrArg Nat.succ ih
    · simp only [hc, ↓reduceIte]
      exact congrArg Nat.succ ih

theorem polyTwoPhase_step2_eq (quiet hit : PolyPercept piface) (agent : PolyAgent piface) :
    PolyKernel.loop (polyTwoPhaseWorld quiet hit false) agent (0, false) 2 =
      PolyKernel.loop (polyTwoPhaseWorld quiet hit true) agent (0, false) 2 := rfl

theorem polyTwoPhase_state_even (quiet hit : PolyPercept piface) (secret : Bool)
    (agent : PolyAgent piface) :
    PolyKernel.stateAt (polyTwoPhaseWorld quiet hit secret) agent (0, false) 2 = (2, false) ∧
      PolyKernel.stateAt (polyTwoPhaseWorld quiet hit secret) agent (0, false) 4 = (4, false) := by
  have h1 := polyTwoPhase_state_step quiet hit secret agent 1
  have h3 := polyTwoPhase_state_step quiet hit secret agent 3
  constructor
  · set st := PolyKernel.stateAt (polyTwoPhaseWorld quiet hit secret) agent (0, false) 1
    set act := PolyKernel.actionAt (polyTwoPhaseWorld quiet hit secret) agent (0, false) 1
    change (if st.1 = 2 ∨ st.1 = 4 then (st.1 + 1, decide (act.val = if secret then 1 else 0))
      else (st.1 + 1, false)) = (2, false)
    rw [h1]
    simp
  · set st := PolyKernel.stateAt (polyTwoPhaseWorld quiet hit secret) agent (0, false) 3
    set act := PolyKernel.actionAt (polyTwoPhaseWorld quiet hit secret) agent (0, false) 3
    change (if st.1 = 2 ∨ st.1 = 4 then (st.1 + 1, decide (act.val = if secret then 1 else 0))
      else (st.1 + 1, false)) = (4, false)
    rw [h3]
    simp

theorem polyTwoPhase_freezes_bound (quiet hit : PolyPercept piface) (rival : PolyAgent piface)
    (frozen : PolyFreezesOnClass (polyTwoPhaseClass quiet hit) rival 2) :
    polyTwoPhaseScore quiet hit rival ≤ 2 := by
  obtain ⟨advance, law⟩ := frozen false
  have hEq2 : PolyKernel.memoryAt (polyTwoPhaseWorld quiet hit false) rival (0, false) 2 =
      PolyKernel.memoryAt (polyTwoPhaseWorld quiet hit true) rival (0, false) 2 :=
    congrArg Prod.snd (polyTwoPhase_step2_eq quiet hit rival)
  have lawT : ∀ (later : ℕ) (percept : PolyPercept piface),
      (rival.act (Kernel.advanced advance
          (PolyKernel.memoryAt (polyTwoPhaseWorld quiet hit true) rival (0, false) 2) later)
          percept).2 =
        advance (Kernel.advanced advance
          (PolyKernel.memoryAt (polyTwoPhaseWorld quiet hit true) rival (0, false) 2) later) := by
    rw [← hEq2]
    exact law
  have hm4F : PolyKernel.memoryAt (polyTwoPhaseWorld quiet hit false) rival (0, false) 4 =
      Kernel.advanced advance
        (PolyKernel.memoryAt (polyTwoPhaseWorld quiet hit false) rival (0, false) 2) 2 :=
    (PolyKernel.memoryAt_add (polyTwoPhaseWorld quiet hit false) rival (0, false) 2 2).trans
      (PolyFreezesFrom.memoryAt_eq law _ _ 2)
  have hm4T : PolyKernel.memoryAt (polyTwoPhaseWorld quiet hit true) rival (0, false) 4 =
      Kernel.advanced advance
        (PolyKernel.memoryAt (polyTwoPhaseWorld quiet hit false) rival (0, false) 2) 2 :=
    ((PolyKernel.memoryAt_add (polyTwoPhaseWorld quiet hit true) rival (0, false) 2 2).trans
      (PolyFreezesFrom.memoryAt_eq lawT _ _ 2)).trans (by rw [← hEq2])
  have hS2F := (polyTwoPhase_state_even quiet hit false rival).1
  have hS4F := (polyTwoPhase_state_even quiet hit false rival).2
  have hS2T := (polyTwoPhase_state_even quiet hit true rival).1
  have hS4T := (polyTwoPhase_state_even quiet hit true rival).2
  have hAct2 : PolyKernel.actionAt (polyTwoPhaseWorld quiet hit false) rival (0, false) 2 =
      PolyKernel.actionAt (polyTwoPhaseWorld quiet hit true) rival (0, false) 2 := by
    unfold PolyKernel.actionAt PolyKernel.perceptAt
    rw [hS2F, hS2T, hEq2]
    rfl
  have hAct4 : PolyKernel.actionAt (polyTwoPhaseWorld quiet hit false) rival (0, false) 4 =
      PolyKernel.actionAt (polyTwoPhaseWorld quiet hit true) rival (0, false) 4 := by
    unfold PolyKernel.actionAt PolyKernel.perceptAt
    rw [hS4F, hS4T, hm4F, hm4T]
    rfl
  have hWon : ∀ (secret : Bool) (t : ℕ), (t = 2 ∨ t = 4) →
      (PolyKernel.stateAt (polyTwoPhaseWorld quiet hit secret) rival (0, false) (t + 1)).2 =
        decide ((PolyKernel.actionAt (polyTwoPhaseWorld quiet hit secret) rival (0, false) t).val =
          if secret then 1 else 0) := by
    intro secret t ht
    have hs := polyTwoPhase_state_step quiet hit secret rival t
    set st := PolyKernel.stateAt (polyTwoPhaseWorld quiet hit secret) rival (0, false) t
    set act := PolyKernel.actionAt (polyTwoPhaseWorld quiet hit secret) rival (0, false) t
    change (if st.1 = 2 ∨ st.1 = 4 then (st.1 + 1, decide (act.val = if secret then 1 else 0))
      else (st.1 + 1, false)).2 = _
    rw [hs]
    simp only [ht, ↓reduceIte]
  unfold polyTwoPhaseScore
  rw [hWon false 2 (.inl rfl), hWon false 4 (.inr rfl),
    hWon true 2 (.inl rfl), hWon true 4 (.inr rfl), ← hAct2, ← hAct4]
  have hPair : ∀ n : ℕ,
      (if decide (n = 0) then 1 else 0) + (if decide (n = 1) then 1 else 0) ≤ 1 :=
    fun n => by by_cases h0 : n = 0 <;> by_cases h1 : n = 1 <;> simp [h0, h1]
  have p2 := hPair (PolyKernel.actionAt (polyTwoPhaseWorld quiet hit false) rival (0, false) 2).val
  have p4 := hPair (PolyKernel.actionAt (polyTwoPhaseWorld quiet hit false) rival (0, false) 4).val
  simp only [Bool.false_eq_true, ↓reduceIte]
  omega

theorem poly_twoPhaseSwitch_separated (two : 2 ≤ piface.maxActions.word.toNat)
    (quiet hit : PolyPercept piface)
    (quietAll : quiet.available = ActionMask.all piface.maxActions)
    (hitAll : hit.available = ActionMask.all piface.maxActions)
    (isHit : PolyPercept piface → Bool)
    (quietFalse : isHit quiet = false) (hitTrue : isHit hit = true) :
    ∀ rival : PolyAgent piface,
      PolyFreezesOnClass (polyTwoPhaseClass quiet hit) rival 2 →
      polyTwoPhaseScore quiet hit rival <
        polyTwoPhaseScore quiet hit (polyTwoBitLearner two isHit) := by
  intro rival frozen
  have hBound := polyTwoPhase_freezes_bound quiet hit rival frozen
  have hScore : polyTwoPhaseScore quiet hit (polyTwoBitLearner two isHit) = 3 := by
    simp [polyTwoPhaseScore, PolyKernel.stateAt, PolyKernel.loop, PolyKernel.interact,
      polyTwoPhaseWorld, polyTwoBitLearner, polyBitAct, quietAll, hitAll, ActionMask.all,
      quietFalse, hitTrue]
  omega

theorem actionGraded_unitState_not_polyRunsAsRewardOnly
    (two : 2 ≤ piface.maxActions.word.toNat)
    (cue : Bool → PolyPercept piface)
    (allAllowed : ∀ b, (cue b).available = ActionMask.all piface.maxActions)
    (sameReward : (cue false).reward = (cue true).reward)
    (sameSignals : (cue false).signals = (cue true).signals)
    (readCue : PolyPercept piface → Bool)
    (reads : ∀ b, readCue (cue b) = b) :
    let family : PolyWorldClass piface :=
      { Index := Bool
        world b := { State := Unit, step _ _ := (), percept _ := cue b }
        start _ := () }
    let perceiver : PolyAgent piface :=
      { Memory := Unit
        initial := ()
        act _ p :=
          let desired := polyBitAct two (readCue p)
          (if p.available.allowed[desired] = true then desired else p.available.firstLegal, ())
        legal _ p := by
          dsimp only [PolyAction.Legal]
          split
          · rename_i h
            exact h
          · exact p.available.firstLegal_allowed }
    ¬ PolyRunsAsRewardOnly family perceiver := by
  dsimp only
  rintro ⟨shadow, hDriven, hTrace⟩
  have hActShadow :
      PolyKernel.actionAt { State := Unit, step := fun _ _ => (), percept := fun _ => cue false }
          shadow () 0 =
        PolyKernel.actionAt { State := Unit, step := fun _ _ => (), percept := fun _ => cue true }
          shadow () 0 := by
    rw [PolyKernel.actionAt_response, PolyKernel.actionAt_response]
    refine hDriven _ _ 0 fun k hk => ?_
    cases Nat.le_zero.mp hk
    exact ⟨sameReward, (allAllowed false).trans (allAllowed true).symm, sameSignals⟩
  have hEq0 := (hTrace false 0).2
  have hEq1 := (hTrace true 0).2
  have hPerceiverEq :
      PolyKernel.actionAt { State := Unit, step := fun _ _ => (), percept := fun _ => cue false }
          { Memory := Unit
            initial := ()
            act := fun _ p =>
              let desired := polyBitAct two (readCue p)
              (if p.available.allowed[desired] = true then desired else p.available.firstLegal, ())
            legal := fun _ p => by
              dsimp only [PolyAction.Legal]
              split
              · rename_i h
                exact h
              · exact p.available.firstLegal_allowed } () 0 =
        PolyKernel.actionAt { State := Unit, step := fun _ _ => (), percept := fun _ => cue true }
          { Memory := Unit
            initial := ()
            act := fun _ p =>
              let desired := polyBitAct two (readCue p)
              (if p.available.allowed[desired] = true then desired else p.available.firstLegal, ())
            legal := fun _ p => by
              dsimp only [PolyAction.Legal]
              split
              · rename_i h
                exact h
              · exact p.available.firstLegal_allowed } () 0 :=
    hEq0.trans (hActShadow.trans hEq1.symm)
  have hVal := congrArg Fin.val hPerceiverEq
  simp [PolyKernel.actionAt, PolyKernel.perceptAt, polyBitAct, reads, allAllowed,
    ActionMask.all] at hVal

end AcornVerif.Comparators
