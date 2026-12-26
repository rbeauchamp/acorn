module

public import AcornContractsVerif.OnceOnly

@[expose] public section

namespace AcornVerif.WindowFreezing

open Acorn Acorn.Features Acorn.Poly AcornVerif.Kernel AcornVerif.Comparators
open AcornVerif.PolyKernel AcornVerif.OnceOnly

variable {interface : Interface}

def auxDriven {Learned Named : Type}
    (law : Named → Learned → Percept interface → Named)
    (l : Learned) (n0 : Named) (percepts : ℕ → Percept interface) : ℕ → Named
  | 0 => n0
  | t + 1 => law (auxDriven law l n0 percepts t) l (percepts t)

def AuxWindowBounded {Learned Named : Type}
    (law : Named → Learned → Percept interface → Named) (w : ℕ) : Prop :=
  ∀ (l : Learned) (n0 : Named) (first second : ℕ → Percept interface) (later : ℕ),
    (∀ k, k < later → later ≤ k + w → first k = second k) →
    auxDriven law l n0 first later = auxDriven law l n0 second later

theorem AuxWindowBounded.mono {Learned Named : Type}
    {law : Named → Learned → Percept interface → Named} {w₁ w₂ : ℕ}
    (hBound : AuxWindowBounded law w₁) (hLe : w₁ ≤ w₂) :
    AuxWindowBounded law w₂ :=
  fun l n0 first second later hAgree =>
    hBound l n0 first second later fun k hLt hWin => hAgree k hLt (by omega)

theorem auxWindowBounded_zero_of_perceptIndep {Learned Named : Type}
    {law : Named → Learned → Percept interface → Named}
    (hIndep : ∀ n l p₁ p₂, law n l p₁ = law n l p₂) :
    AuxWindowBounded law 0 := by
  intro l n0 first second later _
  have hAll : ∀ t, auxDriven law l n0 first t = auxDriven law l n0 second t := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      change law (auxDriven law l n0 first t) l (first t) =
        law (auxDriven law l n0 second t) l (second t)
      rw [ih]
      exact hIndep _ l (first t) (second t)
  exact hAll later

def NonVacuousKeepsOnly {agent : Kernel.Agent interface} {Learned Named : Type}
    {law : Named → Learned → Percept interface → Named}
    (keeps : KeepsOnly agent Learned Named law) : Prop :=
  ∃ m₁ m₂ : agent.Memory, keeps.learned m₁ ≠ keeps.learned m₂

theorem declaresNothing_not_nonVacuous (agent : Kernel.Agent interface) :
    ¬ NonVacuousKeepsOnly (declaresNothing agent) := by
  rintro ⟨_, _, hNe⟩
  exact hNe rfl

theorem CounterfactuallyFrozen.driven_named_eq_auxDriven
    {agent : Kernel.Agent interface} {Learned Named : Type}
    {law : Named → Learned → Percept interface → Named}
    {keeps : KeepsOnly agent Learned Named law} {frozen : agent.Memory}
    (hFrozen : CounterfactuallyFrozen keeps frozen)
    (percepts : ℕ → Percept interface) :
    ∀ t : ℕ,
      keeps.named (Kernel.driven (agent.resume frozen) percepts t) =
        auxDriven law (keeps.learned frozen) (keeps.named frozen) percepts t
  | 0 => rfl
  | t + 1 => by
    have ih := CounterfactuallyFrozen.driven_named_eq_auxDriven hFrozen percepts t
    let m : agent.Memory := Kernel.driven (agent.resume frozen) percepts t
    exact (keeps.lawful m (percepts t)).trans (by rw [ih, hFrozen percepts t]; rfl)

theorem CounterfactuallyFrozen.freezesWithRecentWindow
    {agent : Kernel.Agent interface} {Learned Named : Type}
    {law : Named → Learned → Percept interface → Named}
    {keeps : KeepsOnly agent Learned Named law} {frozen : agent.Memory} {w : ℕ}
    (hFrozen : CounterfactuallyFrozen keeps frozen)
    (hAux : AuxWindowBounded law w) :
    FreezesWithRecentWindowFrom agent frozen w := by
  refine freezesWithRecentWindowFrom_iff_recentAgree.mpr ?_
  intro first second later hAgree
  have hNamed :
      keeps.named (Kernel.driven (agent.resume frozen) first later) =
        keeps.named (Kernel.driven (agent.resume frozen) second later) := by
    rw [CounterfactuallyFrozen.driven_named_eq_auxDriven hFrozen first later,
      CounterfactuallyFrozen.driven_named_eq_auxDriven hFrozen second later]
    exact hAux (keeps.learned frozen) (keeps.named frozen) first second later
      fun k hLt hWin => hAgree k (Nat.le_of_lt hLt) hWin
  have hLearned :
      keeps.learned (Kernel.driven (agent.resume frozen) first later) =
        keeps.learned (Kernel.driven (agent.resume frozen) second later) :=
    (hFrozen first later).trans (hFrozen second later).symm
  have hMem :
      Kernel.driven (agent.resume frozen) first later =
        Kernel.driven (agent.resume frozen) second later :=
    keeps.isSealed (Prod.ext hLearned hNamed)
  have hCur : first later = second later :=
    hAgree later le_rfl (Nat.le_add_right later w)
  change (agent.act (Kernel.driven (agent.resume frozen) first later) (first later)).1 =
    (agent.act (Kernel.driven (agent.resume frozen) second later) (second later)).1
  rw [hMem, hCur]

theorem CounterfactuallyFrozenOnClass.freezesWithRecentWindowOnClass
    {family : WorldClass interface} {agent : Kernel.Agent interface}
    {Learned Named : Type} {law : Named → Learned → Percept interface → Named}
    {keeps : KeepsOnly agent Learned Named law} {cutoff w : ℕ}
    (hFrozen : CounterfactuallyFrozenOnClass family keeps cutoff)
    (hAux : AuxWindowBounded law w) :
    FreezesWithRecentWindowOnClass family agent cutoff w :=
  fun index => CounterfactuallyFrozen.freezesWithRecentWindow (hFrozen index) hAux

def DeclaredWindowFrozenOnClass (family : WorldClass interface) (agent : Kernel.Agent interface)
    (cutoff w : ℕ) : Prop :=
  ∃ (Learned Named : Type) (law : Named → Learned → Percept interface → Named)
    (keeps : KeepsOnly agent Learned Named law),
    NonVacuousKeepsOnly keeps ∧
    AuxWindowBounded law w ∧
    CounterfactuallyFrozenOnClass family keeps cutoff

theorem DeclaredWindowFrozenOnClass.mono_window {family : WorldClass interface}
    {agent : Kernel.Agent interface} {cutoff w₁ w₂ : ℕ}
    (hFrozen : DeclaredWindowFrozenOnClass family agent cutoff w₁) (hLe : w₁ ≤ w₂) :
    DeclaredWindowFrozenOnClass family agent cutoff w₂ := by
  obtain ⟨Learned, Named, law, keeps, hNonVac, hAux, hClass⟩ := hFrozen
  exact ⟨Learned, Named, law, keeps, hNonVac, hAux.mono hLe, hClass⟩

theorem DeclaredWindowFrozenOnClass.freezesWithRecentWindowOnClass
    {family : WorldClass interface} {agent : Kernel.Agent interface} {cutoff w : ℕ}
    (hFrozen : DeclaredWindowFrozenOnClass family agent cutoff w) :
    FreezesWithRecentWindowOnClass family agent cutoff w := by
  obtain ⟨_, _, _, _, _, hAux, hClass⟩ := hFrozen
  exact CounterfactuallyFrozenOnClass.freezesWithRecentWindowOnClass hClass hAux

def FreezesWithWindowOnClass (window : PerceptWindow interface)
    (family : WorldClass interface) (agent : Kernel.Agent interface) (cutoff : ℕ) : Prop :=
  ∀ index, FreezesWithWindowAt window agent (family.world index) (family.start index) cutoff

theorem FreezesOnClass.freezesWithWindowOnClass_clock {family : WorldClass interface}
    {agent : Kernel.Agent interface} {cutoff : ℕ}
    (hFrozen : FreezesOnClass family agent cutoff) :
    FreezesWithWindowOnClass (clockWindow interface) family agent cutoff :=
  fun index => (hFrozen index).freezesWithClockWindow

theorem ExperienceFree.freezesWithWindowOnClass_clock {agent : Kernel.Agent interface}
    (hFree : ExperienceFree agent) (family : WorldClass interface) (cutoff : ℕ) :
    FreezesWithWindowOnClass (clockWindow interface) family agent cutoff :=
  FreezesOnClass.freezesWithWindowOnClass_clock (hFree.freezesOnClass family cutoff)

def polyAuxDriven {piface : PolyInterface} {Learned Rest : Type}
    (law : Rest → Learned → PolyPercept piface → Rest)
    (l : Learned) (r0 : Rest) (percepts : ℕ → PolyPercept piface) : ℕ → Rest
  | 0 => r0
  | t + 1 => law (polyAuxDriven law l r0 percepts t) l (percepts t)

def PolyAuxWindowBounded {piface : PolyInterface} {Learned Rest : Type}
    (law : Rest → Learned → PolyPercept piface → Rest) (w : ℕ) : Prop :=
  ∀ (l : Learned) (r0 : Rest) (first second : ℕ → PolyPercept piface) (later : ℕ),
    (∀ k, k < later → later ≤ k + w → first k = second k) →
    polyAuxDriven law l r0 first later = polyAuxDriven law l r0 second later

def PolyPartitionAuxLawful {piface : PolyInterface} (agent : PolyAgent piface)
    (part : MemoryPartition agent.Memory)
    (law : (part.Credit × part.Pending × part.Auxiliary) → part.Learned →
      PolyPercept piface → (part.Credit × part.Pending × part.Auxiliary)) : Prop :=
  ∀ m p,
    let m' := (agent.act m p).2
    (part.credit m', part.pending m', part.auxiliary m') =
      law (part.credit m, part.pending m, part.auxiliary m) (part.learned m) p

theorem PolyCounterfactuallyFrozen.driven_rest_eq_polyAuxDriven
    {piface : PolyInterface} {agent : PolyAgent piface}
    {part : MemoryPartition agent.Memory}
    {law : (part.Credit × part.Pending × part.Auxiliary) → part.Learned →
      PolyPercept piface → (part.Credit × part.Pending × part.Auxiliary)}
    {frozen : agent.Memory}
    (hFrozen : PolyCounterfactuallyFrozen agent part frozen)
    (hLawful : PolyPartitionAuxLawful agent part law)
    (percepts : ℕ → PolyPercept piface) :
    ∀ t : ℕ,
      let m := PolyKernel.driven (agent.resume frozen) percepts t
      (part.credit m, part.pending m, part.auxiliary m) =
        polyAuxDriven law (part.learned frozen)
          (part.credit frozen, part.pending frozen, part.auxiliary frozen) percepts t
  | 0 => rfl
  | t + 1 => by
    have ih := PolyCounterfactuallyFrozen.driven_rest_eq_polyAuxDriven hFrozen hLawful percepts t
    let m : agent.Memory := PolyKernel.driven (agent.resume frozen) percepts t
    exact (hLawful m (percepts t)).trans (by rw [ih, hFrozen percepts t]; rfl)

theorem PolyCounterfactuallyFrozen.freezesWithWindow
    {piface : PolyInterface} {agent : PolyAgent piface}
    {part : MemoryPartition agent.Memory}
    {law : (part.Credit × part.Pending × part.Auxiliary) → part.Learned →
      PolyPercept piface → (part.Credit × part.Pending × part.Auxiliary)}
    {frozen : agent.Memory} {w : ℕ}
    (hFrozen : PolyCounterfactuallyFrozen agent part frozen)
    (hLawful : PolyPartitionAuxLawful agent part law)
    (hAux : PolyAuxWindowBounded law w) :
    PolyFreezesWithWindowFrom agent frozen w := by
  refine polyFreezesWithWindowFrom_iff_recentAgree.mpr ?_
  intro first second later hAgree
  have hRest :
      (part.credit (PolyKernel.driven (agent.resume frozen) first later),
        part.pending (PolyKernel.driven (agent.resume frozen) first later),
        part.auxiliary (PolyKernel.driven (agent.resume frozen) first later)) =
      (part.credit (PolyKernel.driven (agent.resume frozen) second later),
        part.pending (PolyKernel.driven (agent.resume frozen) second later),
        part.auxiliary (PolyKernel.driven (agent.resume frozen) second later)) := by
    rw [PolyCounterfactuallyFrozen.driven_rest_eq_polyAuxDriven hFrozen hLawful first later,
      PolyCounterfactuallyFrozen.driven_rest_eq_polyAuxDriven hFrozen hLawful second later]
    exact hAux (part.learned frozen)
      (part.credit frozen, part.pending frozen, part.auxiliary frozen) first second later
      fun k hLt hWin => hAgree k (Nat.le_of_lt hLt) hWin
  have hLearned :
      part.learned (PolyKernel.driven (agent.resume frozen) first later) =
        part.learned (PolyKernel.driven (agent.resume frozen) second later) :=
    (hFrozen first later).trans (hFrozen second later).symm
  have hMem :
      PolyKernel.driven (agent.resume frozen) first later =
        PolyKernel.driven (agent.resume frozen) second later :=
    part.sealed _ _ hLearned (congrArg Prod.fst hRest)
      (congrArg (fun x => x.2.1) hRest) (congrArg (fun x => x.2.2) hRest)
  have hCur : first later = second later :=
    hAgree later le_rfl (Nat.le_add_right later w)
  change (agent.act (PolyKernel.driven (agent.resume frozen) first later) (first later)).1 =
    (agent.act (PolyKernel.driven (agent.resume frozen) second later) (second later)).1
  rw [hMem, hCur]

def PolyDeclaredWindowFrozenOnClass {piface : PolyInterface}
    (family : PolyWorldClass piface) (agent : PolyAgent piface) (cutoff w : ℕ) : Prop :=
  ∃ (part : MemoryPartition agent.Memory)
    (law : (part.Credit × part.Pending × part.Auxiliary) → part.Learned →
      PolyPercept piface → (part.Credit × part.Pending × part.Auxiliary)),
    NonVacuousLearnedPartition part ∧
    PolyPartitionAuxLawful agent part law ∧
    PolyAuxWindowBounded law w ∧
    ∀ index,
      PolyCounterfactuallyFrozenAt agent part (family.world index) (family.start index) cutoff

theorem PolyDeclaredWindowFrozenOnClass.freezesWithWindowOnClass {piface : PolyInterface}
    {family : PolyWorldClass piface} {agent : PolyAgent piface} {cutoff w : ℕ}
    (hFrozen : PolyDeclaredWindowFrozenOnClass family agent cutoff w) :
    PolyFreezesWithWindowOnClass family agent cutoff w := by
  obtain ⟨_, _, _, hLawful, hAux, hClass⟩ := hFrozen
  exact fun index => PolyCounterfactuallyFrozen.freezesWithWindow (hClass index) hLawful hAux

structure WindowNeverFinished {Resource Score : Type} [LT Score]
    (family : WorldClass interface)
    (within : Resource → Kernel.Agent interface → Prop)
    (scoreAfter : ℕ → Kernel.Agent interface → Score)
    (bound : Resource) (cutoff horizon windowWidth : ℕ) : Prop where
  beforeHorizon : cutoff < horizon
  continuing : ∃ learner : Kernel.Agent interface,
    within bound learner ∧
    ∀ rival : Kernel.Agent interface,
      within bound rival →
      FreezesWithRecentWindowOnClass family rival cutoff windowWidth →
      scoreAfter cutoff rival < scoreAfter cutoff learner

structure DeclaredPartitionNeverFinished {Resource Score : Type} [LT Score]
    (family : WorldClass interface)
    (within : Resource → Kernel.Agent interface → Prop)
    (scoreAfter : ℕ → Kernel.Agent interface → Score)
    (bound : Resource) (cutoff horizon windowWidth : ℕ) : Prop where
  beforeHorizon : cutoff < horizon
  continuing : ∃ learner : Kernel.Agent interface,
    within bound learner ∧
    ∀ (rival : Kernel.Agent interface) (Learned Named : Type)
      (law : Named → Learned → Percept interface → Named)
      (keeps : KeepsOnly rival Learned Named law),
      within bound rival →
      AuxWindowBounded law windowWidth →
      CounterfactuallyFrozenOnClass family keeps cutoff →
      scoreAfter cutoff rival < scoreAfter cutoff learner

structure PerceptWindowNeverFinished {Resource Score : Type} [LT Score]
    (family : WorldClass interface)
    (within : Resource → Kernel.Agent interface → Prop)
    (scoreAfter : ℕ → Kernel.Agent interface → Score)
    (bound : Resource) (cutoff horizon : ℕ) : Prop where
  beforeHorizon : cutoff < horizon
  continuing : ∃ learner : Kernel.Agent interface,
    within bound learner ∧
    ∀ (win : PerceptWindow interface) (rival : Kernel.Agent interface),
      within bound rival →
      FreezesWithWindowOnClass win family rival cutoff →
      scoreAfter cutoff rival < scoreAfter cutoff learner

theorem WindowNeverFinished.mono_window {Resource Score : Type} [LT Score]
    {family : WorldClass interface} {within : Resource → Kernel.Agent interface → Prop}
    {scoreAfter : ℕ → Kernel.Agent interface → Score}
    {bound : Resource} {cutoff horizon w₁ w₂ : ℕ}
    (never : WindowNeverFinished family within scoreAfter bound cutoff horizon w₂)
    (hLe : w₁ ≤ w₂) :
    WindowNeverFinished family within scoreAfter bound cutoff horizon w₁ := by
  obtain ⟨hCut, learner, hFits, hBeats⟩ := never
  exact ⟨hCut, learner, hFits, fun rival hRival hFroz =>
    hBeats rival hRival (hFroz.mono_window hLe)⟩

theorem WindowNeverFinished.toNeverFinished {Resource Score : Type} [LT Score]
    {family : WorldClass interface} {within : Resource → Kernel.Agent interface → Prop}
    {scoreAfter : ℕ → Kernel.Agent interface → Score}
    {bound : Resource} {cutoff horizon windowWidth : ℕ}
    (never : WindowNeverFinished family within scoreAfter bound cutoff horizon windowWidth) :
    NeverFinished family within scoreAfter bound cutoff horizon := by
  obtain ⟨hCut, learner, hFits, hBeats⟩ := never
  exact ⟨hCut, learner, hFits, fun rival hRival hFroz =>
    hBeats rival hRival
      ((FreezesOnClass.freezesWithRecentWindow_zero hFroz).mono_window (Nat.zero_le _))⟩

theorem WindowNeverFinished.toDeclaredPartitionNeverFinished {Resource Score : Type} [LT Score]
    {family : WorldClass interface} {within : Resource → Kernel.Agent interface → Prop}
    {scoreAfter : ℕ → Kernel.Agent interface → Score}
    {bound : Resource} {cutoff horizon windowWidth : ℕ}
    (never : WindowNeverFinished family within scoreAfter bound cutoff horizon windowWidth) :
    DeclaredPartitionNeverFinished family within scoreAfter bound cutoff horizon windowWidth := by
  obtain ⟨hCut, learner, hFits, hBeats⟩ := never
  exact ⟨hCut, learner, hFits, fun rival _ _ _ _ hRival hAux hFroz =>
    hBeats rival hRival (CounterfactuallyFrozenOnClass.freezesWithRecentWindowOnClass hFroz hAux)⟩

theorem DeclaredPartitionNeverFinished.mono_window {Resource Score : Type} [LT Score]
    {family : WorldClass interface} {within : Resource → Kernel.Agent interface → Prop}
    {scoreAfter : ℕ → Kernel.Agent interface → Score}
    {bound : Resource} {cutoff horizon w₁ w₂ : ℕ}
    (never : DeclaredPartitionNeverFinished family within scoreAfter bound cutoff horizon w₂)
    (hLe : w₁ ≤ w₂) :
    DeclaredPartitionNeverFinished family within scoreAfter bound cutoff horizon w₁ := by
  obtain ⟨hCut, learner, hFits, hBeats⟩ := never
  exact ⟨hCut, learner, hFits, fun rival L N law keeps hRival hAux hFroz =>
    hBeats rival L N law keeps hRival (hAux.mono hLe) hFroz⟩

theorem DeclaredPartitionNeverFinished.beats_declaredWindowFrozen {Resource Score : Type}
    [LT Score] {family : WorldClass interface} {within : Resource → Kernel.Agent interface → Prop}
    {scoreAfter : ℕ → Kernel.Agent interface → Score}
    {bound : Resource} {cutoff horizon windowWidth : ℕ}
    (never : DeclaredPartitionNeverFinished family within scoreAfter bound cutoff horizon
      windowWidth) :
    ∃ learner : Kernel.Agent interface,
      within bound learner ∧
      ∀ rival : Kernel.Agent interface,
        within bound rival →
        DeclaredWindowFrozenOnClass family rival cutoff windowWidth →
        scoreAfter cutoff rival < scoreAfter cutoff learner := by
  obtain ⟨_, learner, hFits, hBeats⟩ := never
  refine ⟨learner, hFits, fun rival hRival hDecl => ?_⟩
  obtain ⟨L, N, law, keeps, _, hAux, hFroz⟩ := hDecl
  exact hBeats rival L N law keeps hRival hAux hFroz

theorem DeclaredPartitionNeverFinished.beats_experienceFree {Resource Score : Type} [LT Score]
    {family : WorldClass interface} {within : Resource → Kernel.Agent interface → Prop}
    {scoreAfter : ℕ → Kernel.Agent interface → Score}
    {bound : Resource} {cutoff horizon windowWidth : ℕ}
    (never : DeclaredPartitionNeverFinished family within scoreAfter bound cutoff horizon
      windowWidth) :
    ∃ learner : Kernel.Agent interface,
      within bound learner ∧
      ∀ rival : Kernel.Agent interface,
        within bound rival →
        ExperienceFree rival →
        scoreAfter cutoff rival < scoreAfter cutoff learner := by
  obtain ⟨_, learner, hFits, hBeats⟩ := never
  refine ⟨learner, hFits, fun rival hRival hFree => ?_⟩
  obtain ⟨advance, hLaw⟩ := hFree
  have hAux0 : AuxWindowBounded (fun memory (_ : Unit) percept => (rival.act memory percept).2) 0 :=
    auxWindowBounded_zero_of_perceptIndep fun m _ p₁ p₂ => (hLaw m p₁).trans (hLaw m p₂).symm
  exact hBeats rival Unit rival.Memory (fun memory _ percept => (rival.act memory percept).2)
    (declaresNothing rival) hRival (hAux0.mono (Nat.zero_le windowWidth)) (fun _ _ _ => rfl)

theorem DeclaredPartitionNeverFinished.learner_not_experienceFree {Resource Score : Type}
    [LT Score] (irrefl : ∀ x : Score, ¬ x < x) {family : WorldClass interface}
    {within : Resource → Kernel.Agent interface → Prop}
    {scoreAfter : ℕ → Kernel.Agent interface → Score}
    {bound : Resource} {cutoff horizon windowWidth : ℕ}
    (never : DeclaredPartitionNeverFinished family within scoreAfter bound cutoff horizon
      windowWidth) :
    ∃ learner : Kernel.Agent interface,
      within bound learner ∧ ¬ ExperienceFree learner := by
  obtain ⟨learner, hFits, hBeats⟩ := never.beats_experienceFree
  exact ⟨learner, hFits, fun hFree => irrefl _ (hBeats learner hFits hFree)⟩

theorem not_declaredPartitionNeverFinished_of_cutoff_ge {Resource Score : Type} [LT Score]
    {family : WorldClass interface} {within : Resource → Kernel.Agent interface → Prop}
    {scoreAfter : ℕ → Kernel.Agent interface → Score}
    {bound : Resource} {cutoff horizon windowWidth : ℕ}
    (hLate : horizon ≤ cutoff) :
    ¬ DeclaredPartitionNeverFinished family within scoreAfter bound cutoff horizon windowWidth :=
  fun never => Nat.not_lt.mpr hLate never.beforeHorizon

theorem not_declaredPartitionNeverFinished_of_zero_bits {Score : Type} [LT Score]
    (irrefl : ∀ x : Score, ¬ x < x) (family : WorldClass interface)
    (scoreAfter : ℕ → Kernel.Agent interface → Score) (cutoff horizon windowWidth : ℕ) :
    ¬ DeclaredPartitionNeverFinished family (fun bits agent => MemoryWithin agent bits)
      scoreAfter 0 cutoff horizon windowWidth := by
  intro never
  obtain ⟨learner, hFits, hNotFree⟩ := never.learner_not_experienceFree irrefl
  exact hNotFree (memoryWithin_zero_experienceFree hFits)

theorem WindowNeverFinished.beats_declaredWindowFrozen {Resource Score : Type} [LT Score]
    {family : WorldClass interface} {within : Resource → Kernel.Agent interface → Prop}
    {scoreAfter : ℕ → Kernel.Agent interface → Score}
    {bound : Resource} {cutoff horizon windowWidth : ℕ}
    (never : WindowNeverFinished family within scoreAfter bound cutoff horizon windowWidth) :
    ∃ learner : Kernel.Agent interface,
      within bound learner ∧
      ∀ (rival : Kernel.Agent interface) (Learned Named : Type)
        (law : Named → Learned → Percept interface → Named)
        (keeps : KeepsOnly rival Learned Named law),
        within bound rival →
        AuxWindowBounded law windowWidth →
        CounterfactuallyFrozenOnClass family keeps cutoff →
        scoreAfter cutoff rival < scoreAfter cutoff learner := by
  obtain ⟨_, learner, hFits, hBeats⟩ := never
  exact ⟨learner, hFits, fun rival _ _ _ _ hRival hAux hFroz =>
    hBeats rival hRival (CounterfactuallyFrozenOnClass.freezesWithRecentWindowOnClass hFroz hAux)⟩

theorem WindowNeverFinished.learner_not_freezesWithRecentWindow {Resource Score : Type} [LT Score]
    (irrefl : ∀ x : Score, ¬ x < x) {family : WorldClass interface}
    {within : Resource → Kernel.Agent interface → Prop}
    {scoreAfter : ℕ → Kernel.Agent interface → Score}
    {bound : Resource} {cutoff horizon windowWidth : ℕ}
    (never : WindowNeverFinished family within scoreAfter bound cutoff horizon windowWidth) :
    ∃ learner : Kernel.Agent interface,
      within bound learner ∧
      ¬ FreezesWithRecentWindowOnClass family learner cutoff windowWidth ∧
      ¬ FreezesOnClass family learner cutoff ∧
      ¬ ExperienceFree learner := by
  obtain ⟨_, learner, hFits, hBeats⟩ := never
  refine ⟨learner, hFits, fun hWin => irrefl _ (hBeats learner hFits hWin),
    fun hFroz => irrefl _ (hBeats learner hFits
      ((FreezesOnClass.freezesWithRecentWindow_zero hFroz).mono_window (Nat.zero_le _))),
    fun hFree => irrefl _ (hBeats learner hFits
      (IsExperienceFree.freezesWithRecentWindowOnClass hFree family cutoff windowWidth))⟩

theorem not_windowNeverFinished_of_cutoff_ge {Resource Score : Type} [LT Score]
    {family : WorldClass interface} {within : Resource → Kernel.Agent interface → Prop}
    {scoreAfter : ℕ → Kernel.Agent interface → Score}
    {bound : Resource} {cutoff horizon windowWidth : ℕ}
    (hLate : horizon ≤ cutoff) :
    ¬ WindowNeverFinished family within scoreAfter bound cutoff horizon windowWidth :=
  fun never => Nat.not_lt.mpr hLate never.beforeHorizon

theorem not_windowNeverFinished_of_zero_bits {Score : Type} [LT Score]
    (irrefl : ∀ x : Score, ¬ x < x) (family : WorldClass interface)
    (scoreAfter : ℕ → Kernel.Agent interface → Score) (cutoff horizon windowWidth : ℕ) :
    ¬ WindowNeverFinished family (fun bits agent => MemoryWithin agent bits)
      scoreAfter 0 cutoff horizon windowWidth := by
  intro never
  exact not_neverFinished_of_zero_bits irrefl family scoreAfter cutoff horizon never.toNeverFinished

theorem PerceptWindowNeverFinished.toNeverFinished {Resource Score : Type} [LT Score]
    {family : WorldClass interface} {within : Resource → Kernel.Agent interface → Prop}
    {scoreAfter : ℕ → Kernel.Agent interface → Score}
    {bound : Resource} {cutoff horizon : ℕ}
    (never : PerceptWindowNeverFinished family within scoreAfter bound cutoff horizon) :
    NeverFinished family within scoreAfter bound cutoff horizon := by
  obtain ⟨hCut, learner, hFits, hBeats⟩ := never
  exact ⟨hCut, learner, hFits, fun rival hRival hFroz =>
    hBeats (clockWindow interface) rival hRival
      (FreezesOnClass.freezesWithWindowOnClass_clock hFroz)⟩

theorem PerceptWindowNeverFinished.learner_not_freezesWithWindow {Resource Score : Type} [LT Score]
    (irrefl : ∀ x : Score, ¬ x < x) {family : WorldClass interface}
    {within : Resource → Kernel.Agent interface → Prop}
    {scoreAfter : ℕ → Kernel.Agent interface → Score}
    {bound : Resource} {cutoff horizon : ℕ}
    (never : PerceptWindowNeverFinished family within scoreAfter bound cutoff horizon) :
    ∃ learner : Kernel.Agent interface,
      within bound learner ∧
      (∀ win : PerceptWindow interface, ¬ FreezesWithWindowOnClass win family learner cutoff) ∧
      ¬ FreezesOnClass family learner cutoff ∧
      ¬ ExperienceFree learner := by
  obtain ⟨_, learner, hFits, hBeats⟩ := never
  refine ⟨learner, hFits, fun win hFroz => irrefl _ (hBeats win learner hFits hFroz),
    fun hFroz => irrefl _ (hBeats (clockWindow interface) learner hFits
      (FreezesOnClass.freezesWithWindowOnClass_clock hFroz)),
    fun hFree => irrefl _ (hBeats (clockWindow interface) learner hFits
      (ExperienceFree.freezesWithWindowOnClass_clock hFree family cutoff))⟩

def hitPay (isHit : Percept interface → Bool) (p : Percept interface) : ℚ :=
  if isHit p then 1 else 0

noncomputable def hitAllAssignments (width slots : ℕ) :
    List (Fin (slots + 1) → Fin (2 ^ width)) :=
  (Finset.univ : Finset (Fin (slots + 1) → Fin (2 ^ width))).toList

theorem hitAllAssignments_nodup (width slots : ℕ) : (hitAllAssignments width slots).Nodup :=
  Finset.nodup_toList _

def hitCodeOf (width : ℕ) (state : ℕ × ℕ) : Fin (2 ^ width) :=
  ⟨state.2 % 2 ^ width, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩

def hitSlotCode (quiet hit : Percept interface) (width slots : ℕ)
    (A : Kernel.Agent interface) (assignment : Fin (slots + 1) → Fin (2 ^ width))
    (cycle : ℕ) (slot : Fin (slots + 1)) : Fin (2 ^ width) :=
  hitCodeOf width (Kernel.stateAt (hitCodeWorld quiet hit width (assignment slot))
    (A.resume (Kernel.memoryAt (campaign (hitCodeDoors quiet hit width) width slots assignment) A
      (campaignStart (hitCodeDoors quiet hit width) width slots assignment)
      (campaignTime width slots cycle slot))) (0, 0) width)

def hitSlotHit (quiet hit : Percept interface) (width slots : ℕ)
    (A : Kernel.Agent interface) (assignment : Fin (slots + 1) → Fin (2 ^ width))
    (cycle : ℕ) (slot : Fin (slots + 1)) : Bool :=
  decide (hitSlotCode quiet hit width slots A assignment cycle slot = assignment slot)

private def nextFinPow (width : ℕ) (x : Fin (2 ^ width)) : Fin (2 ^ width) :=
  ⟨(x.val + 1) % 2 ^ width, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩

private theorem nextFinPow_ne (width : ℕ) (hPos : 1 ≤ width) (x : Fin (2 ^ width)) :
    nextFinPow width x ≠ x := by
  intro h
  have hv := congrArg Fin.val h
  dsimp only [nextFinPow] at hv
  have hGe : 2 ≤ 2 ^ width := Nat.pow_le_pow_right (by decide : 0 < 2) hPos
  have hx := x.isLt
  by_cases hLast : x.val + 1 < 2 ^ width
  · rw [Nat.mod_eq_of_lt hLast] at hv
    omega
  · have hEq : x.val + 1 = 2 ^ width := by omega
    rw [hEq, Nat.mod_self] at hv
    omega

def hitSlotSplitEquiv (N slots : ℕ) (s : Fin (slots + 1)) :
    (Fin (slots + 1) → Fin N) ≃ (Fin N × ({j : Fin (slots + 1) // j ≠ s} → Fin N)) where
  toFun f := (f s, fun j => f j.val)
  invFun p j := if h : j = s then p.1 else p.2 ⟨j, h⟩
  left_inv f := by
    funext j
    by_cases h : j = s
    · subst h; exact dite_eq_left rfl
    · exact dite_eq_right h
  right_inv p := by
    rcases p with ⟨x, rest⟩
    refine Prod.ext (dite_eq_left rfl) (funext fun j => dite_eq_right j.property)

private theorem hitSlotSplitEquiv_symm_self (N slots : ℕ) (s : Fin (slots + 1)) (x : Fin N)
    (rest : {j : Fin (slots + 1) // j ≠ s} → Fin N) :
    (hitSlotSplitEquiv N slots s).symm (x, rest) s = x := dite_eq_left rfl

private theorem hitSlotSplitEquiv_symm_ne (N slots : ℕ) (s : Fin (slots + 1)) (x : Fin N)
    (rest : {j : Fin (slots + 1) // j ≠ s} → Fin N) {j : Fin (slots + 1)} (hj : j ≠ s) :
    (hitSlotSplitEquiv N slots s).symm (x, rest) j = rest ⟨j, hj⟩ := dite_eq_right hj

private theorem hit_card_rest (N slots : ℕ) (s : Fin (slots + 1)) :
    Fintype.card ({j : Fin (slots + 1) // j ≠ s} → Fin N) = N ^ slots := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_fin]
  have hOne : Fintype.card {j : Fin (slots + 1) // j = s} = 1 := Fintype.card_unique
  rw [hOne, Nat.add_sub_cancel]

private theorem hit_sum_fin_indicator {N : ℕ} (c : Fin N) :
    (∑ x : Fin N, if decide (c = x) then (1 : ℚ) else 0) = 1 := by
  have hEq : (∑ x : Fin N, if decide (c = x) then (1 : ℚ) else 0) =
      ∑ x : Fin N, if x = c then (1 : ℚ) else 0 :=
    Finset.sum_congr rfl fun x _ => by
      by_cases h : x = c
      · subst h; rw [decide_eq_true rfl, ite_eq_left rfl, ite_eq_left rfl]
      · rw [decide_eq_false (Ne.symm h), ite_eq_right Bool.false_ne_true, ite_eq_right h]
  rw [hEq, Finset.sum_ite_eq' Finset.univ c, ite_eq_left (Finset.mem_univ c)]

private theorem hit_sum_assign_split (N slots : ℕ) (s : Fin (slots + 1))
    (g : (Fin (slots + 1) → Fin N) → ℚ) :
    (∑ f : Fin (slots + 1) → Fin N, g f) =
      ∑ rest : {j : Fin (slots + 1) // j ≠ s} → Fin N,
        ∑ x : Fin N, g ((hitSlotSplitEquiv N slots s).symm (x, rest)) := by
  rw [Fintype.sum_equiv (hitSlotSplitEquiv N slots s) g
    (fun p => g ((hitSlotSplitEquiv N slots s).symm p))
    (fun f => congrArg g ((hitSlotSplitEquiv N slots s).left_inv f).symm),
    Fintype.sum_prod_type_right]

private theorem hit_sum_rest_const (N slots : ℕ) (s : Fin (slots + 1)) (c : ℚ) :
    (∑ _rest : {j : Fin (slots + 1) // j ≠ s} → Fin N, c) = c * ((N : ℚ) ^ slots) := by
  rw [Finset.sum_const, Finset.card_univ, hit_card_rest N slots s, nsmul_eq_mul, mul_comm,
    Nat.cast_pow]

private theorem hit_list_sum_range_mul_add {α : Type} [AddCommMonoid α] (f : ℕ → α) (m n : ℕ) :
    ((List.range (m * n)).map f).sum =
      ((List.range m).map fun q => ((List.range n).map fun r => f (q * n + r)).sum).sum := by
  induction m with
  | zero => rw [Nat.zero_mul]; rfl
  | succ m ih =>
    rw [Nat.add_mul, Nat.one_mul, List.range_add, List.map_append, List.sum_append, ih,
      List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      List.map_map]
    rfl

private theorem hit_list_sum_range_eq_fin_sum {α : Type} [AddCommMonoid α] :
    ∀ (n : ℕ) (f : ℕ → α), ((List.range n).map f).sum = ∑ i : Fin n, f i.val
  | 0, _ => rfl
  | n + 1, f => by
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      hit_list_sum_range_eq_fin_sum n f]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (Fin.last n)), add_comm]
    congr 1
    refine (Finset.sum_bij (fun (i : Fin n) _ => i.castSucc)
      (fun i _ => Finset.mem_erase.mpr ⟨Fin.castSucc_ne_last i, Finset.mem_univ _⟩)
      (fun _ _ _ _ h => Fin.castSucc_injective n h)
      (fun j hj => ?_) (fun _ _ => rfl))
    have hNe : j ≠ Fin.last n := (Finset.mem_erase.mp hj).1
    have hLt : j.val < n := by
      have := j.isLt
      have hVNe : j.val ≠ n := fun h => hNe (Fin.ext h)
      omega
    exact ⟨⟨j.val, hLt⟩, Finset.mem_univ _, Fin.ext rfl⟩

private theorem codeWorld_loop_time (quiet : Percept interface) (A : Kernel.Agent interface)
    (start : ℕ × ℕ) :
    ∀ t : ℕ, (Kernel.loop (codeWorld interface quiet) A start t).1.1 = start.1 + t
  | 0 => rfl
  | t + 1 => by
    have ih := codeWorld_loop_time quiet A start t
    change (Kernel.loop (codeWorld interface quiet) A start t).1.1 + 1 = start.1 + (t + 1)
    omega

theorem hit_member_loop_eq_ref_le (quiet hit : Percept interface) (width : ℕ)
    (target : Fin (2 ^ width)) (A : Kernel.Agent interface) :
    ∀ t, t ≤ width →
      Kernel.loop (hitCodeWorld quiet hit width target) A (0, 0) t =
        Kernel.loop (codeWorld interface quiet) A (0, 0) t
  | 0, _ => rfl
  | t + 1, hLe => by
    have ih := hit_member_loop_eq_ref_le quiet hit width target A t (Nat.le_of_succ_le hLe)
    have hLt : t < width := Nat.lt_of_succ_le hLe
    change Kernel.interact (hitCodeWorld quiet hit width target) A
        (Kernel.loop (hitCodeWorld quiet hit width target) A (0, 0) t) =
      Kernel.interact (codeWorld interface quiet) A
        (Kernel.loop (codeWorld interface quiet) A (0, 0) t)
    rw [ih]
    have hTime : (Kernel.loop (codeWorld interface quiet) A (0, 0) t).1.1 = t := by
      simpa using codeWorld_loop_time quiet A (0, 0) t
    have hPer : (hitCodeWorld quiet hit width target).percept
        (Kernel.loop (codeWorld interface quiet) A (0, 0) t).1 = quiet := by
      change (if (Kernel.loop (codeWorld interface quiet) A (0, 0) t).1.1 = width ∧ _
        then hit else quiet) = quiet
      rw [ite_eq_right (fun ⟨hT, _⟩ => Nat.ne_of_lt hLt (hTime.symm.trans hT))]
    unfold Kernel.interact
    rw [hPer]
    rfl

theorem hitSlotCode_eq_ref (quiet hit : Percept interface) (width slots : ℕ)
    (A : Kernel.Agent interface) (assignment : Fin (slots + 1) → Fin (2 ^ width))
    (cycle : ℕ) (slot : Fin (slots + 1)) :
    hitSlotCode quiet hit width slots A assignment cycle slot =
      hitCodeOf width (Kernel.stateAt (codeWorld interface quiet)
        (A.resume (Kernel.memoryAt
          (campaign (hitCodeDoors quiet hit width) width slots assignment) A
          (campaignStart (hitCodeDoors quiet hit width) width slots assignment)
          (campaignTime width slots cycle slot))) (0, 0) width) := by
  unfold hitSlotCode Kernel.stateAt
  rw [hit_member_loop_eq_ref_le quiet hit width (assignment slot) _ width le_rfl]

theorem hitSlotCode_eq_of_mem_eq (quiet hit : Percept interface) (width slots : ℕ)
    (A : Kernel.Agent interface) (f g : Fin (slots + 1) → Fin (2 ^ width))
    (cycle : ℕ) (slot : Fin (slots + 1))
    (hMem : Kernel.memoryAt (campaign (hitCodeDoors quiet hit width) width slots f) A
        (campaignStart (hitCodeDoors quiet hit width) width slots f)
        (campaignTime width slots cycle slot) =
      Kernel.memoryAt (campaign (hitCodeDoors quiet hit width) width slots g) A
        (campaignStart (hitCodeDoors quiet hit width) width slots g)
        (campaignTime width slots cycle slot)) :
    hitSlotCode quiet hit width slots A f cycle slot =
      hitSlotCode quiet hit width slots A g cycle slot := by
  rw [hitSlotCode_eq_ref, hitSlotCode_eq_ref, hMem]

theorem hit_visitEnd_eq_of_same_hit (quiet hit : Percept interface) (width : ℕ)
    (A : Kernel.Agent interface) (m : A.Memory) (x y : Fin (2 ^ width))
    (hSame : decide (hitCodeOf width
        (Kernel.stateAt (codeWorld interface quiet) (A.resume m) (0, 0) width) = x) =
      decide (hitCodeOf width
        (Kernel.stateAt (codeWorld interface quiet) (A.resume m) (0, 0) width) = y)) :
    visitEnd A (hitCodeDoors quiet hit width) m x width =
      visitEnd A (hitCodeDoors quiet hit width) m y width := by
  unfold visitEnd Kernel.memoryAt Kernel.perceptAt Kernel.stateAt
  rw [hit_member_loop_eq_ref_le quiet hit width x (A.resume m) width le_rfl,
    hit_member_loop_eq_ref_le quiet hit width y (A.resume m) width le_rfl]
  have hTime : (Kernel.loop (codeWorld interface quiet) (A.resume m) (0, 0) width).1.1 = width := by
    simpa using codeWorld_loop_time quiet (A.resume m) (0, 0) width
  have hPer : (hitCodeWorld quiet hit width x).percept
      (Kernel.loop (codeWorld interface quiet) (A.resume m) (0, 0) width).1 =
    (hitCodeWorld quiet hit width y).percept
      (Kernel.loop (codeWorld interface quiet) (A.resume m) (0, 0) width).1 := by
    dsimp only [hitCodeWorld]
    by_cases hx : hitCodeOf width
        (Kernel.loop (codeWorld interface quiet) (A.resume m) (0, 0) width).1 = x
    · have hy : hitCodeOf width
          (Kernel.loop (codeWorld interface quiet) (A.resume m) (0, 0) width).1 = y := by
        change decide (hitCodeOf width
            (Kernel.loop (codeWorld interface quiet) (A.resume m) (0, 0) width).1 = x) =
          decide (hitCodeOf width
            (Kernel.loop (codeWorld interface quiet) (A.resume m) (0, 0) width).1 = y) at hSame
        rw [decide_eq_true hx] at hSame
        exact of_decide_eq_true hSame.symm
      have hxV : (Kernel.loop (codeWorld interface quiet) (A.resume m) (0, 0) width).1.2 %
          2 ^ width = x.val := congrArg Fin.val hx
      have hyV : (Kernel.loop (codeWorld interface quiet) (A.resume m) (0, 0) width).1.2 %
          2 ^ width = y.val := congrArg Fin.val hy
      rw [ite_eq_left ⟨hTime, hxV⟩, ite_eq_left ⟨hTime, hyV⟩]
    · have hy : hitCodeOf width
          (Kernel.loop (codeWorld interface quiet) (A.resume m) (0, 0) width).1 ≠ y := by
        change decide (hitCodeOf width
            (Kernel.loop (codeWorld interface quiet) (A.resume m) (0, 0) width).1 = x) =
          decide (hitCodeOf width
            (Kernel.loop (codeWorld interface quiet) (A.resume m) (0, 0) width).1 = y) at hSame
        rw [decide_eq_false hx] at hSame
        exact of_decide_eq_false hSame.symm
      rw [ite_eq_right (fun ⟨_, h⟩ => hx (Fin.ext h)),
        ite_eq_right (fun ⟨_, h⟩ => hy (Fin.ext h))]
  change (A.act (Kernel.loop (codeWorld interface quiet) (A.resume m) (0, 0) width).2
      ((hitCodeWorld quiet hit width x).percept
        (Kernel.loop (codeWorld interface quiet) (A.resume m) (0, 0) width).1)).2 =
    (A.act (Kernel.loop (codeWorld interface quiet) (A.resume m) (0, 0) width).2
      ((hitCodeWorld quiet hit width y).percept
        (Kernel.loop (codeWorld interface quiet) (A.resume m) (0, 0) width).1)).2
  rw [hPer]

theorem hit_memoryAt_slot_eq_of_prefix (quiet hit : Percept interface) (width slots : ℕ)
    (A : Kernel.Agent interface) (f g : Fin (slots + 1) → Fin (2 ^ width)) (cycle : ℕ)
    (hMem0 : Kernel.memoryAt (campaign (hitCodeDoors quiet hit width) width slots f) A
        (campaignStart (hitCodeDoors quiet hit width) width slots f)
        (campaignTime width slots cycle 0) =
      Kernel.memoryAt (campaign (hitCodeDoors quiet hit width) width slots g) A
        (campaignStart (hitCodeDoors quiet hit width) width slots g)
        (campaignTime width slots cycle 0)) :
    ∀ k (hk : k < slots + 1),
      (∀ j : Fin (slots + 1), j.val < k → f j = g j) →
      Kernel.memoryAt (campaign (hitCodeDoors quiet hit width) width slots f) A
          (campaignStart (hitCodeDoors quiet hit width) width slots f)
          (campaignTime width slots cycle ⟨k, hk⟩) =
        Kernel.memoryAt (campaign (hitCodeDoors quiet hit width) width slots g) A
          (campaignStart (hitCodeDoors quiet hit width) width slots g)
          (campaignTime width slots cycle ⟨k, hk⟩)
  | 0, _, _ => hMem0
  | k + 1, hk, hPre => by
    have hk' : k < slots + 1 := Nat.lt_of_succ_lt hk
    have ih := hit_memoryAt_slot_eq_of_prefix quiet hit width slots A f g cycle hMem0 k hk'
      (fun j hj => hPre j (Nat.lt_succ_of_lt hj))
    rw [campaign_memory_next A cycle ⟨k, hk'⟩ ⟨k + 1, hk⟩ rfl,
      campaign_memory_next A cycle ⟨k, hk'⟩ ⟨k + 1, hk⟩ rfl,
      ih, hPre ⟨k, hk'⟩ (Nat.lt_succ_self k)]

theorem hit_memoryAt_cycle0_slot_eq_of_prefix (quiet hit : Percept interface) (width slots : ℕ)
    (A : Kernel.Agent interface) (f g : Fin (slots + 1) → Fin (2 ^ width))
    (slot : Fin (slots + 1)) (hPre : ∀ j : Fin (slots + 1), j.val < slot.val → f j = g j) :
    Kernel.memoryAt (campaign (hitCodeDoors quiet hit width) width slots f) A
        (campaignStart (hitCodeDoors quiet hit width) width slots f)
        (campaignTime width slots 0 slot) =
      Kernel.memoryAt (campaign (hitCodeDoors quiet hit width) width slots g) A
        (campaignStart (hitCodeDoors quiet hit width) width slots g)
        (campaignTime width slots 0 slot) :=
  hit_memoryAt_slot_eq_of_prefix quiet hit width slots A f g 0
    (by unfold campaignTime; rw [Nat.zero_mul, Fin.val_zero, Nat.add_zero, Nat.zero_mul]; rfl)
    slot.val slot.isLt hPre

private theorem hit_memoryAt_campaign_step (quiet hit : Percept interface) (width slots : ℕ)
    (A : Kernel.Agent interface) (f : Fin (slots + 1) → Fin (2 ^ width))
    {k : ℕ} (hkLt : k < slots + 1) :
    Kernel.memoryAt (campaign (hitCodeDoors quiet hit width) width slots f) A
        (campaignStart (hitCodeDoors quiet hit width) width slots f) ((k + 1) * (width + 1)) =
      visitEnd A (hitCodeDoors quiet hit width)
        (Kernel.memoryAt (campaign (hitCodeDoors quiet hit width) width slots f) A
          (campaignStart (hitCodeDoors quiet hit width) width slots f) (k * (width + 1)))
        (f ⟨k, hkLt⟩) width := by
  rw [Nat.add_mul, Nat.one_mul, Kernel.memoryAt_add, campaign_period]
  have hMod : (⟨k % (slots + 1), Nat.mod_lt _ (Nat.succ_pos slots)⟩ : Fin (slots + 1)) =
      ⟨k, hkLt⟩ := Fin.ext (Nat.mod_eq_of_lt hkLt)
  rw [hMod]
  unfold Kernel.memoryAt
  exact congrArg Prod.snd (campaign_return (family := hitCodeDoors quiet hit width)
    (length := width) (assignment := f) A ⟨k, hkLt⟩
    (Kernel.memoryAt (campaign (hitCodeDoors quiet hit width) width slots f) A
      (campaignStart (hitCodeDoors quiet hit width) width slots f) (k * (width + 1))))

theorem hit_memoryAt_cycle1_start_eq_of_miss (quiet hit : Percept interface) (width slots : ℕ)
    (A : Kernel.Agent interface) (f g : Fin (slots + 1) → Fin (2 ^ width))
    (s : Fin (slots + 1))
    (hOther : ∀ j : Fin (slots + 1), j ≠ s → f j = g j)
    (hMissF : hitSlotCode quiet hit width slots A f 0 s ≠ f s)
    (hMissG : hitSlotCode quiet hit width slots A g 0 s ≠ g s) :
    Kernel.memoryAt (campaign (hitCodeDoors quiet hit width) width slots f) A
        (campaignStart (hitCodeDoors quiet hit width) width slots f)
        (campaignTime width slots 1 0) =
      Kernel.memoryAt (campaign (hitCodeDoors quiet hit width) width slots g) A
        (campaignStart (hitCodeDoors quiet hit width) width slots g)
        (campaignTime width slots 1 0) := by
  have hMemS : Kernel.memoryAt (campaign (hitCodeDoors quiet hit width) width slots f) A
      (campaignStart (hitCodeDoors quiet hit width) width slots f)
      (campaignTime width slots 0 s) =
    Kernel.memoryAt (campaign (hitCodeDoors quiet hit width) width slots g) A
      (campaignStart (hitCodeDoors quiet hit width) width slots g)
      (campaignTime width slots 0 s) :=
    hit_memoryAt_cycle0_slot_eq_of_prefix quiet hit width slots A f g s
      (fun j hj => hOther j (fun he => by rw [he] at hj; exact Nat.lt_irrefl _ hj))
  have hAfterS : ∀ k (hk : s.val < k) (hLe : k ≤ slots + 1),
      Kernel.memoryAt (campaign (hitCodeDoors quiet hit width) width slots f) A
          (campaignStart (hitCodeDoors quiet hit width) width slots f) (k * (width + 1)) =
        Kernel.memoryAt (campaign (hitCodeDoors quiet hit width) width slots g) A
          (campaignStart (hitCodeDoors quiet hit width) width slots g) (k * (width + 1)) := by
    intro k
    induction k with
    | zero => intro hk; exact absurd hk (Nat.not_lt_zero _)
    | succ k ih =>
      intro hk hLe
      have hkLt : k < slots + 1 := Nat.lt_of_succ_le hLe
      rw [hit_memoryAt_campaign_step quiet hit width slots A f hkLt,
        hit_memoryAt_campaign_step quiet hit width slots A g hkLt]
      by_cases hEqS : k = s.val
      · have hFinS : (⟨k, hkLt⟩ : Fin (slots + 1)) = s := Fin.ext hEqS
        rw [hFinS]
        have hTimeEq : s.val * (width + 1) = campaignTime width slots 0 s := by
          unfold campaignTime; rw [Nat.zero_mul, Nat.zero_add]
        rw [hEqS, hTimeEq, hMemS]
        apply hit_visitEnd_eq_of_same_hit
        have hF : hitCodeOf width (Kernel.stateAt (codeWorld interface quiet)
            (A.resume (Kernel.memoryAt (campaign (hitCodeDoors quiet hit width) width slots g) A
              (campaignStart (hitCodeDoors quiet hit width) width slots g)
              (campaignTime width slots 0 s))) (0, 0) width) ≠ f s := by
          rw [← hMemS, ← hitSlotCode_eq_ref]; exact hMissF
        have hG : hitCodeOf width (Kernel.stateAt (codeWorld interface quiet)
            (A.resume (Kernel.memoryAt (campaign (hitCodeDoors quiet hit width) width slots g) A
              (campaignStart (hitCodeDoors quiet hit width) width slots g)
              (campaignTime width slots 0 s))) (0, 0) width) ≠ g s := by
          rw [← hitSlotCode_eq_ref]; exact hMissG
        rw [decide_eq_false hF, decide_eq_false hG]
      · have hPrev := ih
          (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hk) (Ne.symm hEqS)) (Nat.le_of_succ_le hLe)
        have hNeS : (⟨k, hkLt⟩ : Fin (slots + 1)) ≠ s :=
          fun he => hEqS (congrArg Fin.val he)
        rw [hPrev, hOther ⟨k, hkLt⟩ hNeS]
  have hEnd := hAfterS (slots + 1) s.isLt le_rfl
  have hT10 : campaignTime width slots 1 0 = (slots + 1) * (width + 1) := by
    unfold campaignTime; rw [Nat.one_mul, Fin.val_zero, Nat.add_zero]
  rw [hT10]; exact hEnd

theorem hit_campaign_slot_step_state (quiet hit : Percept interface) (width slots : ℕ)
    (assignment : Fin (slots + 1) → Fin (2 ^ width)) (A : Kernel.Agent interface)
    (cycle : ℕ) (slot : Fin (slots + 1)) (step : ℕ) (hLe : step ≤ width) :
    Kernel.stateAt (campaign (hitCodeDoors quiet hit width) width slots assignment) A
      (campaignStart (hitCodeDoors quiet hit width) width slots assignment)
      (campaignTime width slots cycle slot + step) =
      ⟨slot,
        (Kernel.loop (hitCodeWorld quiet hit width (assignment slot))
          (A.resume (Kernel.memoryAt
            (campaign (hitCodeDoors quiet hit width) width slots assignment) A
            (campaignStart (hitCodeDoors quiet hit width) width slots assignment)
            (campaignTime width slots cycle slot)))
          (0, 0) step).1,
        ⟨step, Nat.lt_succ_of_le hLe⟩⟩ := by
  rw [Kernel.stateAt_add, campaign_state_slot]
  exact congrArg Prod.fst (campaign_loop _ slot step hLe)

theorem hit_campaign_slot_percept_lt (quiet hit : Percept interface) (width slots : ℕ)
    (assignment : Fin (slots + 1) → Fin (2 ^ width)) (A : Kernel.Agent interface)
    (cycle : ℕ) (slot : Fin (slots + 1)) (step : ℕ) (hLt : step < width) :
    Kernel.perceptAt (campaign (hitCodeDoors quiet hit width) width slots assignment) A
      (campaignStart (hitCodeDoors quiet hit width) width slots assignment)
      (campaignTime width slots cycle slot + step) = quiet := by
  unfold Kernel.perceptAt
  rw [hit_campaign_slot_step_state quiet hit width slots assignment A cycle slot step
    (Nat.le_of_lt hLt)]
  let mem := Kernel.memoryAt (campaign (hitCodeDoors quiet hit width) width slots assignment) A
    (campaignStart (hitCodeDoors quiet hit width) width slots assignment)
    (campaignTime width slots cycle slot)
  let st := (Kernel.loop (hitCodeWorld quiet hit width (assignment slot))
    (A.resume mem) (0, 0) step).1
  change (if st.1 = width ∧ st.2 % 2 ^ width = (assignment slot).val then hit else quiet) = quiet
  have hTime : st.1 = step := by
    change (Kernel.stateAt (hitCodeWorld quiet hit width (assignment slot))
      (A.resume mem) (0, 0) step).1 = step
    rw [Kernel.stateAt_eq_path, hitCodeWorld_path]
  exact ite_eq_right (fun ⟨hT, _⟩ => Nat.ne_of_lt hLt (hTime.symm.trans hT))

theorem hit_campaign_slot_percept_end (quiet hit : Percept interface) (width slots : ℕ)
    (assignment : Fin (slots + 1) → Fin (2 ^ width)) (A : Kernel.Agent interface)
    (cycle : ℕ) (slot : Fin (slots + 1)) :
    Kernel.perceptAt (campaign (hitCodeDoors quiet hit width) width slots assignment) A
      (campaignStart (hitCodeDoors quiet hit width) width slots assignment)
      (campaignTime width slots cycle slot + width) =
      if hitSlotHit quiet hit width slots A assignment cycle slot then hit else quiet := by
  unfold Kernel.perceptAt
  rw [hit_campaign_slot_step_state quiet hit width slots assignment A cycle slot width le_rfl]
  let mem := Kernel.memoryAt (campaign (hitCodeDoors quiet hit width) width slots assignment) A
    (campaignStart (hitCodeDoors quiet hit width) width slots assignment)
    (campaignTime width slots cycle slot)
  let st := (Kernel.loop (hitCodeWorld quiet hit width (assignment slot))
    (A.resume mem) (0, 0) width).1
  have hTime : st.1 = width := by
    change (Kernel.stateAt (hitCodeWorld quiet hit width (assignment slot))
      (A.resume mem) (0, 0) width).1 = width
    rw [Kernel.stateAt_eq_path, hitCodeWorld_path]
  change (if st.1 = width ∧ st.2 % 2 ^ width = (assignment slot).val then hit else quiet) =
    if decide (hitCodeOf width st = assignment slot) = true then hit else quiet
  by_cases hEq : hitCodeOf width st = assignment slot
  · have hVal : st.2 % 2 ^ width = (assignment slot).val := congrArg Fin.val hEq
    rw [ite_eq_left ⟨hTime, hVal⟩, decide_eq_true hEq, ite_eq_left rfl]
  · rw [ite_eq_right (fun ⟨_, hV⟩ => hEq (Fin.ext hV)), decide_eq_false hEq,
      ite_eq_right Bool.false_ne_true]

theorem hit_worldStreamSum_twoCycles (quiet hit : Percept interface)
    (isHit : Percept interface → Bool) (hQuiet : isHit quiet = false) (hHit : isHit hit = true)
    (width slots : ℕ) (assignment : Fin (slots + 1) → Fin (2 ^ width))
    (A : Kernel.Agent interface) :
    worldStreamSum (campaign (hitCodeDoors quiet hit width) width slots assignment)
        (campaignStart (hitCodeDoors quiet hit width) width slots assignment)
        (hitPay isHit) A 0 (2 * (slots + 1) * (width + 1)) =
      ∑ slot : Fin (slots + 1),
        ((if hitSlotHit quiet hit width slots A assignment 0 slot then (1 : ℚ) else 0) +
          (if hitSlotHit quiet hit width slots A assignment 1 slot then (1 : ℚ) else 0)) := by
  unfold worldStreamSum
  simp only [Nat.sub_zero, Nat.zero_add]
  rw [hit_list_sum_range_mul_add _ (2 * (slots + 1)) (width + 1)]
  have hInner : ∀ q : ℕ,
      ((List.range (width + 1)).map fun r =>
        hitPay isHit (Kernel.perceptAt
          (campaign (hitCodeDoors quiet hit width) width slots assignment) A
          (campaignStart (hitCodeDoors quiet hit width) width slots assignment)
          (q * (width + 1) + r))).sum =
      if hitSlotHit quiet hit width slots A assignment (q / (slots + 1))
          ⟨q % (slots + 1), Nat.mod_lt _ (Nat.succ_pos slots)⟩ then (1 : ℚ) else 0 := by
    intro q
    have hqEq : q = (q / (slots + 1)) * (slots + 1) + q % (slots + 1) := by
      rw [Nat.mul_comm]; exact (Nat.div_add_mod q (slots + 1)).symm
    have hTimeEq : q * (width + 1) =
        campaignTime width slots (q / (slots + 1))
          ⟨q % (slots + 1), Nat.mod_lt _ (Nat.succ_pos slots)⟩ := by
      unfold campaignTime; rw [← hqEq]
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    have hZeros : ((List.range width).map fun r =>
        hitPay isHit (Kernel.perceptAt
          (campaign (hitCodeDoors quiet hit width) width slots assignment) A
          (campaignStart (hitCodeDoors quiet hit width) width slots assignment)
          (q * (width + 1) + r))).sum = 0 := by
      apply List.sum_eq_zero
      intro x hx
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
      rw [hTimeEq, hit_campaign_slot_percept_lt quiet hit width slots assignment A _ _ r
        (List.mem_range.mp hr)]
      unfold hitPay
      rw [hQuiet]
      rfl
    rw [hZeros, zero_add, hTimeEq,
      hit_campaign_slot_percept_end quiet hit width slots assignment A _ _]
    cases hitSlotHit quiet hit width slots A assignment (q / (slots + 1))
        ⟨q % (slots + 1), Nat.mod_lt _ (Nat.succ_pos slots)⟩
    · simp only [Bool.false_eq_true, ↓reduceIte, hitPay, hQuiet]
    · simp only [↓reduceIte, hitPay, hHit]
  have hMapEq : (List.range (2 * (slots + 1))).map (fun q =>
      ((List.range (width + 1)).map fun r =>
        hitPay isHit (Kernel.perceptAt
          (campaign (hitCodeDoors quiet hit width) width slots assignment) A
          (campaignStart (hitCodeDoors quiet hit width) width slots assignment)
          (q * (width + 1) + r))).sum) =
      (List.range (2 * (slots + 1))).map (fun q =>
        if hitSlotHit quiet hit width slots A assignment (q / (slots + 1))
            ⟨q % (slots + 1), Nat.mod_lt _ (Nat.succ_pos slots)⟩ then (1 : ℚ) else 0) :=
    List.map_congr_left fun q _ => hInner q
  rw [hMapEq, Nat.two_mul, List.range_add, List.map_append, List.sum_append, List.map_map]
  have hC0 : ((List.range (slots + 1)).map fun q =>
      if hitSlotHit quiet hit width slots A assignment (q / (slots + 1))
          ⟨q % (slots + 1), Nat.mod_lt _ (Nat.succ_pos slots)⟩ then (1 : ℚ) else 0).sum =
      ∑ slot : Fin (slots + 1),
        if hitSlotHit quiet hit width slots A assignment 0 slot then (1 : ℚ) else 0 := by
    rw [hit_list_sum_range_eq_fin_sum]
    apply Finset.sum_congr rfl
    intro slot _
    have hDiv : slot.val / (slots + 1) = 0 := Nat.div_eq_of_lt slot.isLt
    have hMod :
        (⟨slot.val % (slots + 1), Nat.mod_lt _ (Nat.succ_pos slots)⟩ : Fin (slots + 1)) =
        slot := Fin.ext (Nat.mod_eq_of_lt slot.isLt)
    rw [hDiv, hMod]
  have hC1 : ((List.range (slots + 1)).map ((fun q =>
      if hitSlotHit quiet hit width slots A assignment (q / (slots + 1))
          ⟨q % (slots + 1), Nat.mod_lt _ (Nat.succ_pos slots)⟩ then (1 : ℚ) else 0) ∘
        ((slots + 1) + ·))).sum =
      ∑ slot : Fin (slots + 1),
        if hitSlotHit quiet hit width slots A assignment 1 slot then (1 : ℚ) else 0 := by
    rw [hit_list_sum_range_eq_fin_sum]
    apply Finset.sum_congr rfl
    intro slot _
    dsimp only [Function.comp_apply]
    have hDiv : (slots + 1 + slot.val) / (slots + 1) = 1 := by
      rw [Nat.add_div_left _ (Nat.succ_pos slots), Nat.div_eq_of_lt slot.isLt]
    have hMod : (⟨(slots + 1 + slot.val) % (slots + 1),
        Nat.mod_lt _ (Nat.succ_pos slots)⟩ : Fin (slots + 1)) = slot :=
      Fin.ext (by dsimp only; rw [Nat.add_mod_left, Nat.mod_eq_of_lt slot.isLt])
    rw [hDiv, hMod]
  rw [hC0, hC1, ← Finset.sum_add_distrib]

theorem hit_classStreamSum_all_eq_sum (quiet hit : Percept interface)
    (isHit : Percept interface → Bool) (hQuiet : isHit quiet = false) (hHit : isHit hit = true)
    (width slots : ℕ) (A : Kernel.Agent interface) :
    classStreamSum (campaignClass (hitCodeDoors quiet hit width) width slots)
        (hitAllAssignments width slots) (hitPay isHit) A 0 (2 * (slots + 1) * (width + 1)) =
      ∑ slot : Fin (slots + 1), ∑ f : Fin (slots + 1) → Fin (2 ^ width),
        ((if hitSlotHit quiet hit width slots A f 0 slot then (1 : ℚ) else 0) +
          (if hitSlotHit quiet hit width slots A f 1 slot then (1 : ℚ) else 0)) := by
  unfold classStreamSum hitAllAssignments
  dsimp only [campaignClass]
  have hToList : (List.map (fun f =>
      worldStreamSum (campaign (hitCodeDoors quiet hit width) width slots f)
        (campaignStart (hitCodeDoors quiet hit width) width slots f)
        (hitPay isHit) A 0 (2 * (slots + 1) * (width + 1)))
      (Finset.univ : Finset (Fin (slots + 1) → Fin (2 ^ width))).toList).sum =
      ∑ f : Fin (slots + 1) → Fin (2 ^ width),
        worldStreamSum (campaign (hitCodeDoors quiet hit width) width slots f)
          (campaignStart (hitCodeDoors quiet hit width) width slots f)
          (hitPay isHit) A 0 (2 * (slots + 1) * (width + 1)) := by
    rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
    rfl
  rw [hToList]
  have hEach : (∑ f : Fin (slots + 1) → Fin (2 ^ width),
      worldStreamSum (campaign (hitCodeDoors quiet hit width) width slots f)
        (campaignStart (hitCodeDoors quiet hit width) width slots f)
        (hitPay isHit) A 0 (2 * (slots + 1) * (width + 1))) =
      ∑ f : Fin (slots + 1) → Fin (2 ^ width), ∑ slot : Fin (slots + 1),
        ((if hitSlotHit quiet hit width slots A f 0 slot then (1 : ℚ) else 0) +
          (if hitSlotHit quiet hit width slots A f 1 slot then (1 : ℚ) else 0)) :=
    Finset.sum_congr rfl fun f _ =>
      hit_worldStreamSum_twoCycles quiet hit isHit hQuiet hHit width slots f A
  rw [hEach, Finset.sum_comm]

theorem hit_worldStreamSum_from_slot1_eq (quiet hit : Percept interface)
    (isHit : Percept interface → Bool) (hQuiet : isHit quiet = false) (hHit : isHit hit = true)
    (width slots : ℕ) (assignment : Fin (slots + 1) → Fin (2 ^ width))
    (A : Kernel.Agent interface) :
    worldStreamSum (campaign (hitCodeDoors quiet hit width) width slots assignment)
        (campaignStart (hitCodeDoors quiet hit width) width slots assignment)
        (hitPay isHit) A 0 (2 * (slots + 1) * (width + 1)) =
      (if hitSlotHit quiet hit width slots A assignment 0 0 then (1 : ℚ) else 0) +
        worldStreamSum (campaign (hitCodeDoors quiet hit width) width slots assignment)
          (campaignStart (hitCodeDoors quiet hit width) width slots assignment)
          (hitPay isHit) A (width + 1) (2 * (slots + 1) * (width + 1)) := by
  have hLe : width + 1 ≤ 2 * (slots + 1) * (width + 1) := by
    have h2 : 1 ≤ 2 * (slots + 1) := by omega
    have h1 := Nat.mul_le_mul_right (width + 1) h2
    rwa [Nat.one_mul] at h1
  have hSplit : 2 * (slots + 1) * (width + 1) =
      (width + 1) + (2 * (slots + 1) * (width + 1) - (width + 1)) :=
    (Nat.add_sub_cancel' hLe).symm
  unfold worldStreamSum
  simp only [Nat.sub_zero, Nat.zero_add]
  conv_lhs => rw [hSplit, List.range_add, List.map_append, List.sum_append, List.map_map]
  congr 1
  rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
  have hPrefix0 : ((List.range width).map fun offset =>
      hitPay isHit (Kernel.perceptAt
        (campaign (hitCodeDoors quiet hit width) width slots assignment) A
        (campaignStart (hitCodeDoors quiet hit width) width slots assignment) offset)).sum = 0 := by
    apply List.sum_eq_zero
    intro x hx
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
    have h0 := hit_campaign_slot_percept_lt quiet hit width slots assignment A 0 0 t
      (List.mem_range.mp ht)
    have hT00 : campaignTime width slots 0 0 + t = t := by
      unfold campaignTime; rw [Nat.zero_mul, Fin.val_zero, Nat.add_zero, Nat.zero_mul, Nat.zero_add]
    rw [hT00] at h0
    rw [h0]
    unfold hitPay
    rw [hQuiet]
    rfl
  rw [hPrefix0, zero_add]
  have hEnd := hit_campaign_slot_percept_end quiet hit width slots assignment A 0 0
  have hT00L : campaignTime width slots 0 0 + width = width := by
    unfold campaignTime; rw [Nat.zero_mul, Fin.val_zero, Nat.add_zero, Nat.zero_mul, Nat.zero_add]
  rw [hT00L] at hEnd
  rw [hEnd]
  cases hitSlotHit quiet hit width slots A assignment 0 0
  · simp only [Bool.false_eq_true, ↓reduceIte, hitPay, hQuiet]
  · simp only [↓reduceIte, hitPay, hHit]

theorem hit_classStreamSum_all_from_slot1_eq (quiet hit : Percept interface)
    (isHit : Percept interface → Bool) (hQuiet : isHit quiet = false) (hHit : isHit hit = true)
    (width slots : ℕ) (A : Kernel.Agent interface) :
    classStreamSum (campaignClass (hitCodeDoors quiet hit width) width slots)
        (hitAllAssignments width slots) (hitPay isHit) A (width + 1)
        (2 * (slots + 1) * (width + 1)) =
      classStreamSum (campaignClass (hitCodeDoors quiet hit width) width slots)
          (hitAllAssignments width slots) (hitPay isHit) A 0 (2 * (slots + 1) * (width + 1)) -
        (((2 ^ width : ℕ) : ℚ) ^ slots) := by
  have hToList : ∀ fromStep,
      classStreamSum (campaignClass (hitCodeDoors quiet hit width) width slots)
          (hitAllAssignments width slots) (hitPay isHit) A fromStep
          (2 * (slots + 1) * (width + 1)) =
        ∑ f : Fin (slots + 1) → Fin (2 ^ width),
          worldStreamSum (campaign (hitCodeDoors quiet hit width) width slots f)
            (campaignStart (hitCodeDoors quiet hit width) width slots f)
            (hitPay isHit) A fromStep (2 * (slots + 1) * (width + 1)) := by
    intro fromStep
    unfold classStreamSum hitAllAssignments
    dsimp only [campaignClass]
    rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
    rfl
  rw [hToList (width + 1), hToList 0]
  have hSumSplit : (∑ f : Fin (slots + 1) → Fin (2 ^ width),
      worldStreamSum (campaign (hitCodeDoors quiet hit width) width slots f)
        (campaignStart (hitCodeDoors quiet hit width) width slots f)
        (hitPay isHit) A 0 (2 * (slots + 1) * (width + 1))) =
      (∑ f : Fin (slots + 1) → Fin (2 ^ width),
        if hitSlotHit quiet hit width slots A f 0 0 then (1 : ℚ) else 0) +
      (∑ f : Fin (slots + 1) → Fin (2 ^ width),
        worldStreamSum (campaign (hitCodeDoors quiet hit width) width slots f)
          (campaignStart (hitCodeDoors quiet hit width) width slots f)
          (hitPay isHit) A (width + 1) (2 * (slots + 1) * (width + 1))) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun f _ =>
      hit_worldStreamSum_from_slot1_eq quiet hit isHit hQuiet hHit width slots f A
  have hSlot0 : (∑ f : Fin (slots + 1) → Fin (2 ^ width),
      if hitSlotHit quiet hit width slots A f 0 0 then (1 : ℚ) else 0) =
      (((2 ^ width : ℕ) : ℚ) ^ slots) := by
    let c0 : Fin (2 ^ width) :=
      hitCodeOf width (Kernel.stateAt (codeWorld interface quiet) (A.resume A.initial) (0, 0) width)
    have hCode0 : ∀ f : Fin (slots + 1) → Fin (2 ^ width),
        hitSlotCode quiet hit width slots A f 0 0 = c0 := by
      intro f
      rw [hitSlotCode_eq_ref]
      have hT0 : campaignTime width slots 0 0 = 0 := by
        unfold campaignTime; rw [Nat.zero_mul, Fin.val_zero, Nat.add_zero, Nat.zero_mul]
      rw [hT0]; rfl
    rw [hit_sum_assign_split (2 ^ width) slots 0]
    have hInner : ∀ rest : {j : Fin (slots + 1) // j ≠ 0} → Fin (2 ^ width),
        (∑ x : Fin (2 ^ width),
          if hitSlotHit quiet hit width slots A
              ((hitSlotSplitEquiv (2 ^ width) slots 0).symm (x, rest)) 0 0
            then (1 : ℚ) else 0) = 1 := by
      intro rest
      have hTerm : ∀ x : Fin (2 ^ width),
          (if hitSlotHit quiet hit width slots A
              ((hitSlotSplitEquiv (2 ^ width) slots 0).symm (x, rest)) 0 0
              then (1 : ℚ) else 0) =
            if decide (c0 = x) then (1 : ℚ) else 0 := by
        intro x
        unfold hitSlotHit
        rw [hCode0, hitSlotSplitEquiv_symm_self]
      rw [Finset.sum_congr rfl fun x _ => hTerm x]
      exact hit_sum_fin_indicator c0
    rw [Finset.sum_congr rfl fun rest _ => hInner rest, hit_sum_rest_const (2 ^ width) slots 0,
      one_mul]
  rw [hSumSplit, hSlot0, add_sub_cancel_left]

private theorem hit_experienceFree_memoryAt {agent : Kernel.Agent interface}
    {advance : agent.Memory → agent.Memory}
    (law : ∀ m p, (agent.act m p).2 = advance m)
    (world : Kernel.World interface) (start : world.State) :
    ∀ t, Kernel.memoryAt world agent start t = Kernel.advanced advance agent.initial t
  | 0 => rfl
  | t + 1 => by
    have ih := hit_experienceFree_memoryAt law world start t
    change (agent.act (Kernel.memoryAt world agent start t)
      (Kernel.perceptAt world agent start t)).2 = advance (Kernel.advanced advance agent.initial t)
    rw [ih]
    exact law _ _

theorem hit_experienceFree_classStreamSum_eq (quiet hit : Percept interface)
    (isHit : Percept interface → Bool) (hQuiet : isHit quiet = false) (hHit : isHit hit = true)
    (width slots : ℕ) (rival : Kernel.Agent interface) (hFree : ExperienceFree rival) :
    classStreamSum (campaignClass (hitCodeDoors quiet hit width) width slots)
        (hitAllAssignments width slots) (hitPay isHit) rival 0 (2 * (slots + 1) * (width + 1)) =
      2 * ((slots + 1 : ℕ) : ℚ) * (((2 ^ width : ℕ) : ℚ) ^ slots) := by
  let f0 : Fin (slots + 1) → Fin (2 ^ width) := fun _ => ⟨0, Nat.pow_pos (by decide)⟩
  obtain ⟨adv, law⟩ := hFree
  have hCodeConst : ∀ (f : Fin (slots + 1) → Fin (2 ^ width)) (c : ℕ) (s : Fin (slots + 1)),
      hitSlotCode quiet hit width slots rival f c s =
        hitSlotCode quiet hit width slots rival f0 c s := by
    intro f c s
    apply hitSlotCode_eq_of_mem_eq quiet hit width slots rival f f0 c s
    rw [hit_experienceFree_memoryAt law, hit_experienceFree_memoryAt law]
  rw [hit_classStreamSum_all_eq_sum quiet hit isHit hQuiet hHit width slots rival]
  have hPerSlot : ∀ s : Fin (slots + 1),
      (∑ f : Fin (slots + 1) → Fin (2 ^ width),
        ((if hitSlotHit quiet hit width slots rival f 0 s then (1 : ℚ) else 0) +
          (if hitSlotHit quiet hit width slots rival f 1 s then (1 : ℚ) else 0))) =
        2 * (((2 ^ width : ℕ) : ℚ) ^ slots) := by
    intro s
    rw [hit_sum_assign_split (2 ^ width) slots s]
    have hInner : ∀ rest : {j : Fin (slots + 1) // j ≠ s} → Fin (2 ^ width),
        (∑ x : Fin (2 ^ width),
          ((if hitSlotHit quiet hit width slots rival
              ((hitSlotSplitEquiv (2 ^ width) slots s).symm (x, rest)) 0 s
              then (1 : ℚ) else 0) +
            (if hitSlotHit quiet hit width slots rival
              ((hitSlotSplitEquiv (2 ^ width) slots s).symm (x, rest)) 1 s
              then (1 : ℚ) else 0))) = 2 := by
      intro rest
      have hTerm : ∀ x : Fin (2 ^ width),
          ((if hitSlotHit quiet hit width slots rival
              ((hitSlotSplitEquiv (2 ^ width) slots s).symm (x, rest)) 0 s
              then (1 : ℚ) else 0) +
            (if hitSlotHit quiet hit width slots rival
              ((hitSlotSplitEquiv (2 ^ width) slots s).symm (x, rest)) 1 s
              then (1 : ℚ) else 0)) =
            (if decide (hitSlotCode quiet hit width slots rival f0 0 s = x) then (1 : ℚ) else 0) +
              (if decide (hitSlotCode quiet hit width slots rival f0 1 s = x)
                then (1 : ℚ) else 0) := by
        intro x
        unfold hitSlotHit
        rw [hCodeConst _ 0 s, hCodeConst _ 1 s, hitSlotSplitEquiv_symm_self]
      rw [Finset.sum_congr rfl fun x _ => hTerm x, Finset.sum_add_distrib,
        hit_sum_fin_indicator _, hit_sum_fin_indicator _, one_add_one_eq_two]
    rw [Finset.sum_congr rfl fun rest _ => hInner rest, hit_sum_rest_const (2 ^ width) slots s]
  rw [Finset.sum_congr rfl fun s _ => hPerSlot s, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_left_comm, ← mul_assoc]

theorem hit_experienceFree_classStreamSum_from_slot1_eq (quiet hit : Percept interface)
    (isHit : Percept interface → Bool) (hQuiet : isHit quiet = false) (hHit : isHit hit = true)
    (width slots : ℕ) (rival : Kernel.Agent interface) (hFree : ExperienceFree rival) :
    classStreamSum (campaignClass (hitCodeDoors quiet hit width) width slots)
        (hitAllAssignments width slots) (hitPay isHit) rival (width + 1)
        (2 * (slots + 1) * (width + 1)) =
      (2 * ((slots + 1 : ℕ) : ℚ) - 1) * (((2 ^ width : ℕ) : ℚ) ^ slots) := by
  rw [hit_classStreamSum_all_from_slot1_eq quiet hit isHit hQuiet hHit width slots rival,
    hit_experienceFree_classStreamSum_eq quiet hit isHit hQuiet hHit width slots rival hFree,
    sub_mul, one_mul]

private theorem hit_rat_one_add_two : (1 : ℚ) + 2 = 3 := by
  change ((1 : ℤ) : ℚ) + (2 : ℤ) = (3 : ℤ)
  rw [← Int.cast_add]
  rfl

private theorem hit_indicator_sum3_bounds (p q : Prop) [Decidable p] [Decidable q] :
    (1 : ℚ) + ((if decide p then (1 : ℚ) else 0) + (if q then (0 : ℚ) else 1)) ≤ 3 ∧
      ((1 : ℚ) + ((if decide p then (1 : ℚ) else 0) + (if q then (0 : ℚ) else 1)) = 3 →
        p ∧ ¬ q) := by
  by_cases hp : p <;> by_cases hq : q
  · rw [decide_eq_true hp, ite_eq_left rfl, ite_eq_left hq, add_zero, one_add_one_eq_two]
    exact ⟨by decide, fun h => absurd h (by decide)⟩
  · rw [decide_eq_true hp, ite_eq_left rfl, ite_eq_right hq, one_add_one_eq_two,
      hit_rat_one_add_two]
    exact ⟨le_rfl, fun _ => ⟨hp, hq⟩⟩
  · rw [decide_eq_false hp, ite_eq_right Bool.false_ne_true, ite_eq_left hq, add_zero, add_zero]
    exact ⟨by decide, fun h => absurd h (by decide)⟩
  · rw [decide_eq_false hp, ite_eq_right Bool.false_ne_true, ite_eq_right hq, zero_add,
      one_add_one_eq_two]
    exact ⟨by decide, fun h => absurd h (by decide)⟩

private theorem hit_slice_twoCycle_exact (quiet hit : Percept interface) (width slots : ℕ)
    (hPos : 1 ≤ width) (A : Kernel.Agent interface) (s : Fin (slots + 1))
    (rest : {j : Fin (slots + 1) // j ≠ s} → Fin (2 ^ width)) :
    let fOf : Fin (2 ^ width) → (Fin (slots + 1) → Fin (2 ^ width)) :=
      fun x => (hitSlotSplitEquiv (2 ^ width) slots s).symm (x, rest)
    let a0 := hitSlotCode quiet hit width slots A (fOf ⟨0, Nat.pow_pos (by decide)⟩) 0 s
    let a1 := hitSlotCode quiet hit width slots A (fOf (nextFinPow width a0)) 1 s
    (∑ x : Fin (2 ^ width),
        ((if hitSlotHit quiet hit width slots A (fOf x) 0 s then (1 : ℚ) else 0) +
          (if hitSlotHit quiet hit width slots A (fOf x) 1 s then (1 : ℚ) else 0))) =
      1 + ((if decide (hitSlotCode quiet hit width slots A (fOf a0) 1 s = a0)
              then (1 : ℚ) else 0) +
            (if a1 = a0 then (0 : ℚ) else 1)) := by
  intro fOf a0 a1
  have hOther : ∀ x y : Fin (2 ^ width), ∀ j : Fin (slots + 1), j ≠ s → fOf x j = fOf y j :=
    fun x y j hj =>
      (hitSlotSplitEquiv_symm_ne (2 ^ width) slots s x rest hj).trans
        (hitSlotSplitEquiv_symm_ne (2 ^ width) slots s y rest hj).symm
  have hSelf : ∀ x : Fin (2 ^ width), fOf x s = x :=
    fun x => hitSlotSplitEquiv_symm_self (2 ^ width) slots s x rest
  have hCode0 : ∀ x : Fin (2 ^ width), hitSlotCode quiet hit width slots A (fOf x) 0 s = a0 :=
    fun x =>
      hitSlotCode_eq_of_mem_eq quiet hit width slots A (fOf x)
        (fOf ⟨0, Nat.pow_pos (by decide)⟩) 0 s
        (hit_memoryAt_cycle0_slot_eq_of_prefix quiet hit width slots A _ _ s
          fun j hj => hOther x _ j (fun he => by rw [he] at hj; exact Nat.lt_irrefl _ hj))
  have hCode1Miss : ∀ x : Fin (2 ^ width), x ≠ a0 →
      hitSlotCode quiet hit width slots A (fOf x) 1 s = a1 := by
    intro x hx
    apply hitSlotCode_eq_of_mem_eq quiet hit width slots A (fOf x)
      (fOf (nextFinPow width a0)) 1 s
    apply hit_memoryAt_slot_eq_of_prefix quiet hit width slots A _ _ 1 _ s.val s.isLt
      (fun j hj => hOther x _ j (fun he => by rw [he] at hj; exact Nat.lt_irrefl _ hj))
    exact hit_memoryAt_cycle1_start_eq_of_miss quiet hit width slots A (fOf x)
      (fOf (nextFinPow width a0)) s (hOther x _)
      (by rw [hCode0 x, hSelf x]; exact hx.symm)
      (by rw [hCode0 (nextFinPow width a0), hSelf]; exact (nextFinPow_ne width hPos a0).symm)
  have hSum0 : (∑ x : Fin (2 ^ width),
      if hitSlotHit quiet hit width slots A (fOf x) 0 s then (1 : ℚ) else 0) = 1 := by
    have hR : (∑ x : Fin (2 ^ width),
        if hitSlotHit quiet hit width slots A (fOf x) 0 s then (1 : ℚ) else 0) =
        ∑ x : Fin (2 ^ width), if decide (a0 = x) then (1 : ℚ) else 0 :=
      Finset.sum_congr rfl fun x _ => by unfold hitSlotHit; rw [hCode0 x, hSelf x]
    rw [hR]; exact hit_sum_fin_indicator a0
  have hSum1Split : (∑ x : Fin (2 ^ width),
      if hitSlotHit quiet hit width slots A (fOf x) 1 s then (1 : ℚ) else 0) =
      (if decide (hitSlotCode quiet hit width slots A (fOf a0) 1 s = a0) then (1 : ℚ) else 0) +
      (∑ x ∈ Finset.univ.erase a0, if decide (a1 = x) then (1 : ℚ) else 0) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a0)]
    congr 1
    · unfold hitSlotHit; rw [hSelf a0]
    · exact Finset.sum_congr rfl fun x hx => by
        have hNe : x ≠ a0 := (Finset.mem_erase.mp hx).1
        unfold hitSlotHit; rw [hCode1Miss x hNe, hSelf x]
  have hEraseSum : (∑ x ∈ Finset.univ.erase a0, if decide (a1 = x) then (1 : ℚ) else 0) =
      if a1 = a0 then (0 : ℚ) else 1 := by
    have hAll := hit_sum_fin_indicator a1
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a0)] at hAll
    by_cases hEq : a1 = a0
    · rw [hEq, decide_eq_true rfl, ite_eq_left rfl] at hAll
      rw [ite_eq_left hEq, hEq]
      exact add_left_cancel (hAll.trans (add_zero 1).symm)
    · rw [decide_eq_false hEq, ite_eq_right Bool.false_ne_true, zero_add] at hAll
      rw [ite_eq_right hEq]
      exact hAll
  rw [Finset.sum_add_distrib, hSum0, hSum1Split, hEraseSum]

private theorem hit_slice_twoCycle_le_three (quiet hit : Percept interface) (width slots : ℕ)
    (hPos : 1 ≤ width) (A : Kernel.Agent interface) (s : Fin (slots + 1))
    (rest : {j : Fin (slots + 1) // j ≠ s} → Fin (2 ^ width)) :
    let fOf : Fin (2 ^ width) → (Fin (slots + 1) → Fin (2 ^ width)) :=
      fun x => (hitSlotSplitEquiv (2 ^ width) slots s).symm (x, rest)
    let a0 := hitSlotCode quiet hit width slots A (fOf ⟨0, Nat.pow_pos (by decide)⟩) 0 s
    let a1 := hitSlotCode quiet hit width slots A (fOf (nextFinPow width a0)) 1 s
    (∑ x : Fin (2 ^ width),
        ((if hitSlotHit quiet hit width slots A (fOf x) 0 s then (1 : ℚ) else 0) +
          (if hitSlotHit quiet hit width slots A (fOf x) 1 s then (1 : ℚ) else 0))) ≤ 3 ∧
      ((∑ x : Fin (2 ^ width),
        ((if hitSlotHit quiet hit width slots A (fOf x) 0 s then (1 : ℚ) else 0) +
          (if hitSlotHit quiet hit width slots A (fOf x) 1 s then (1 : ℚ) else 0))) = 3 →
        hitSlotCode quiet hit width slots A (fOf a0) 1 s = a0 ∧ a1 ≠ a0) := by
  intro fOf a0 a1
  rw [hit_slice_twoCycle_exact quiet hit width slots hPos A s rest]
  exact hit_indicator_sum3_bounds (hitSlotCode quiet hit width slots A (fOf a0) 1 s = a0) (a1 = a0)

private theorem hit_slotSum_le_three_mul (quiet hit : Percept interface) (width slots : ℕ)
    (hPos : 1 ≤ width) (A : Kernel.Agent interface) (s : Fin (slots + 1)) :
    (∑ f : Fin (slots + 1) → Fin (2 ^ width),
      ((if hitSlotHit quiet hit width slots A f 0 s then (1 : ℚ) else 0) +
        (if hitSlotHit quiet hit width slots A f 1 s then (1 : ℚ) else 0))) ≤
      3 * (((2 ^ width : ℕ) : ℚ) ^ slots) := by
  rw [hit_sum_assign_split (2 ^ width) slots s]
  refine le_trans (Finset.sum_le_sum fun rest _ =>
    (hit_slice_twoCycle_le_three quiet hit width slots hPos A s rest).1) ?_
  rw [hit_sum_rest_const (2 ^ width) slots s]

theorem hit_classStreamSum_le_three_mul (quiet hit : Percept interface)
    (isHit : Percept interface → Bool) (hQuiet : isHit quiet = false) (hHit : isHit hit = true)
    (width slots : ℕ) (hPos : 1 ≤ width) (A : Kernel.Agent interface) :
    classStreamSum (campaignClass (hitCodeDoors quiet hit width) width slots)
        (hitAllAssignments width slots) (hitPay isHit) A 0 (2 * (slots + 1) * (width + 1)) ≤
      3 * ((slots + 1 : ℕ) : ℚ) * (((2 ^ width : ℕ) : ℚ) ^ slots) := by
  rw [hit_classStreamSum_all_eq_sum quiet hit isHit hQuiet hHit width slots A]
  have hAll := Finset.sum_le_sum fun s (_ : s ∈ (Finset.univ : Finset (Fin (slots + 1)))) =>
    hit_slotSum_le_three_mul quiet hit width slots hPos A s
  refine le_trans hAll ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_left_comm,
    ← mul_assoc]

private theorem hit_classStreamSum_eq_three_imp_slice_eq (quiet hit : Percept interface)
    (isHit : Percept interface → Bool) (hQuiet : isHit quiet = false) (hHit : isHit hit = true)
    (width slots : ℕ) (hPos : 1 ≤ width) (A : Kernel.Agent interface)
    (hEq : classStreamSum (campaignClass (hitCodeDoors quiet hit width) width slots)
        (hitAllAssignments width slots) (hitPay isHit) A 0 (2 * (slots + 1) * (width + 1)) =
      3 * ((slots + 1 : ℕ) : ℚ) * (((2 ^ width : ℕ) : ℚ) ^ slots))
    (f : Fin (slots + 1) → Fin (2 ^ width)) (s : Fin (slots + 1)) :
    (hitSlotCode quiet hit width slots A f 0 s = f s →
      hitSlotCode quiet hit width slots A f 1 s = hitSlotCode quiet hit width slots A f 0 s) ∧
    (hitSlotCode quiet hit width slots A f 0 s ≠ f s →
      hitSlotCode quiet hit width slots A f 1 s ≠ hitSlotCode quiet hit width slots A f 0 s) := by
  let slotSum : Fin (slots + 1) → ℚ := fun s' =>
    ∑ g : Fin (slots + 1) → Fin (2 ^ width),
      ((if hitSlotHit quiet hit width slots A g 0 s' then (1 : ℚ) else 0) +
        (if hitSlotHit quiet hit width slots A g 1 s' then (1 : ℚ) else 0))
  have hSlotLe : ∀ s' : Fin (slots + 1), slotSum s' ≤ 3 * (((2 ^ width : ℕ) : ℚ) ^ slots) :=
    fun s' => hit_slotSum_le_three_mul quiet hit width slots hPos A s'
  have hSumSlots : (∑ s' : Fin (slots + 1), slotSum s') =
      ∑ _s' : Fin (slots + 1), (3 * (((2 ^ width : ℕ) : ℚ) ^ slots)) := by
    rw [← hit_classStreamSum_all_eq_sum quiet hit isHit hQuiet hHit width slots A, hEq,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_left_comm,
      ← mul_assoc]
  have hSlotEq : slotSum s = 3 * (((2 ^ width : ℕ) : ℚ) ^ slots) := by
    by_contra hNe
    have hLt : slotSum s < 3 * (((2 ^ width : ℕ) : ℚ) ^ slots) :=
      lt_of_le_of_ne (hSlotLe s) hNe
    have hStrict := Finset.sum_lt_sum (fun s' _ => hSlotLe s') ⟨s, Finset.mem_univ s, hLt⟩
    exact lt_irrefl _ (hSumSlots ▸ hStrict)
  let rest : {j : Fin (slots + 1) // j ≠ s} → Fin (2 ^ width) := fun j => f j.val
  let sliceVal : ({j : Fin (slots + 1) // j ≠ s} → Fin (2 ^ width)) → ℚ := fun r =>
    ∑ x : Fin (2 ^ width),
      ((if hitSlotHit quiet hit width slots A ((hitSlotSplitEquiv (2 ^ width) slots s).symm (x, r))
          0 s then (1 : ℚ) else 0) +
        (if hitSlotHit quiet hit width slots A ((hitSlotSplitEquiv (2 ^ width) slots s).symm (x, r))
          1 s then (1 : ℚ) else 0))
  have hSliceSum : (∑ r : {j : Fin (slots + 1) // j ≠ s} → Fin (2 ^ width), sliceVal r) =
      ∑ _r : {j : Fin (slots + 1) // j ≠ s} → Fin (2 ^ width), (3 : ℚ) := by
    have hRew : slotSum s = ∑ r : {j : Fin (slots + 1) // j ≠ s} → Fin (2 ^ width), sliceVal r :=
      hit_sum_assign_split (2 ^ width) slots s _
    rw [← hRew, hSlotEq, hit_sum_rest_const (2 ^ width) slots s]
  have hRestEq : sliceVal rest = 3 := by
    by_contra hNe
    have hLt : sliceVal rest < 3 :=
      lt_of_le_of_ne (hit_slice_twoCycle_le_three quiet hit width slots hPos A s rest).1 hNe
    have hStrict := Finset.sum_lt_sum
      (fun r _ => (hit_slice_twoCycle_le_three quiet hit width slots hPos A s r).1)
      ⟨rest, Finset.mem_univ rest, hLt⟩
    exact lt_irrefl _ (hSliceSum ▸ hStrict)
  have hCond := (hit_slice_twoCycle_le_three quiet hit width slots hPos A s rest).2 hRestEq
  have hfEq : (hitSlotSplitEquiv (2 ^ width) slots s).symm (f s, rest) = f :=
    (hitSlotSplitEquiv (2 ^ width) slots s).left_inv f
  let fOf : Fin (2 ^ width) → (Fin (slots + 1) → Fin (2 ^ width)) :=
    fun x => (hitSlotSplitEquiv (2 ^ width) slots s).symm (x, rest)
  let a0 := hitSlotCode quiet hit width slots A (fOf ⟨0, Nat.pow_pos (by decide)⟩) 0 s
  have hOther : ∀ x y : Fin (2 ^ width), ∀ j : Fin (slots + 1), j ≠ s → fOf x j = fOf y j :=
    fun x y j hj =>
      (hitSlotSplitEquiv_symm_ne (2 ^ width) slots s x rest hj).trans
        (hitSlotSplitEquiv_symm_ne (2 ^ width) slots s y rest hj).symm
  have hSelf : ∀ x : Fin (2 ^ width), fOf x s = x :=
    fun x => hitSlotSplitEquiv_symm_self (2 ^ width) slots s x rest
  have hCode0F : hitSlotCode quiet hit width slots A f 0 s = a0 := by
    rw [← hfEq]
    exact hitSlotCode_eq_of_mem_eq quiet hit width slots A (fOf (f s))
      (fOf ⟨0, Nat.pow_pos (by decide)⟩) 0 s
      (hit_memoryAt_cycle0_slot_eq_of_prefix quiet hit width slots A _ _ s
        fun j hj => hOther _ _ j (fun he => by rw [he] at hj; exact Nat.lt_irrefl _ hj))
  constructor
  · intro hHitEq
    rw [hCode0F] at hHitEq ⊢
    have hFIsA0 : f = fOf a0 := by rw [← hfEq, ← hHitEq]
    rw [hFIsA0]; exact hCond.1
  · intro hMiss
    rw [hCode0F] at hMiss ⊢
    have hCode1Same : hitSlotCode quiet hit width slots A f 1 s =
        hitSlotCode quiet hit width slots A (fOf (nextFinPow width a0)) 1 s := by
      rw [← hfEq]
      apply hitSlotCode_eq_of_mem_eq quiet hit width slots A (fOf (f s))
        (fOf (nextFinPow width a0)) 1 s
      apply hit_memoryAt_slot_eq_of_prefix quiet hit width slots A _ _ 1 _ s.val s.isLt
        (fun j hj => hOther _ _ j (fun he => by rw [he] at hj; exact Nat.lt_irrefl _ hj))
      exact hit_memoryAt_cycle1_start_eq_of_miss quiet hit width slots A (fOf (f s))
        (fOf (nextFinPow width a0)) s (hOther _ _)
        (by dsimp only [fOf]; rw [hfEq, hCode0F]; exact hMiss)
        (by
          have hC0 : hitSlotCode quiet hit width slots A (fOf (nextFinPow width a0)) 0 s =
              a0 :=
            hitSlotCode_eq_of_mem_eq quiet hit width slots A _ _ 0 s
              (hit_memoryAt_cycle0_slot_eq_of_prefix quiet hit width slots A _ _ s
                fun j hj => hOther _ _ j (fun he => by rw [he] at hj; exact Nat.lt_irrefl _ hj))
          rw [hC0, hSelf]; exact (nextFinPow_ne width hPos a0).symm)
    rw [hCode1Same]; exact hCond.2

private def hitPrefixAssign (quiet hit : Percept interface) (width slots : ℕ) (hPos : 1 ≤ width)
    (A : Kernel.Agent interface) (v : Fin (slots + 1) → Bool) :
    ℕ → (Fin (slots + 1) → Fin (2 ^ width))
  | 0 => fun _ => ⟨0, Nat.pow_pos (by decide)⟩
  | k + 1 =>
    let prev := hitPrefixAssign quiet hit width slots hPos A v k
    if hk : k < slots + 1 then
      let a0 := hitSlotCode quiet hit width slots A prev 0 ⟨k, hk⟩
      fun j =>
        if j = ⟨k, hk⟩ then (if v ⟨k, hk⟩ then a0 else nextFinPow width a0) else prev j
    else prev

private theorem hitPrefixAssign_stable (quiet hit : Percept interface) (width slots : ℕ)
    (hPos : 1 ≤ width) (A : Kernel.Agent interface) (v : Fin (slots + 1) → Bool) :
    ∀ k m (j : Fin (slots + 1)), j.val < k → k ≤ m →
      hitPrefixAssign quiet hit width slots hPos A v m j =
        hitPrefixAssign quiet hit width slots hPos A v k j := by
  intro k m
  induction m with
  | zero => intro j hj hkm; exact absurd (Nat.lt_of_lt_of_le hj hkm) (Nat.not_lt_zero _)
  | succ m ih =>
    intro j hj hkm
    by_cases hEq : k = m + 1
    · rw [hEq]
    · have hLe : k ≤ m := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne hkm hEq)
      have hStep : hitPrefixAssign quiet hit width slots hPos A v (m + 1) j =
          hitPrefixAssign quiet hit width slots hPos A v m j := by
        simp only [hitPrefixAssign]
        by_cases hm : m < slots + 1
        · rw [dite_eq_left hm]
          have hNe : j ≠ ⟨m, hm⟩ := fun hjm =>
            Nat.ne_of_lt (Nat.lt_of_lt_of_le hj hLe) (congrArg Fin.val hjm)
          exact ite_eq_right hNe
        · rw [dite_eq_right hm]
      exact hStep.trans (ih j hj hLe)

private theorem hitPrefixAssign_agree (quiet hit : Percept interface) (width slots : ℕ)
    (hPos : 1 ≤ width) (A : Kernel.Agent interface) (v w : Fin (slots + 1) → Bool) :
    ∀ k, (∀ j : Fin (slots + 1), j.val < k → v j = w j) →
      hitPrefixAssign quiet hit width slots hPos A v k =
        hitPrefixAssign quiet hit width slots hPos A w k
  | 0, _ => rfl
  | k + 1, hPre => by
    have ih := hitPrefixAssign_agree quiet hit width slots hPos A v w k
      (fun j hj => hPre j (Nat.lt_succ_of_lt hj))
    simp only [hitPrefixAssign]
    rw [ih]
    by_cases hk : k < slots + 1
    · rw [dite_eq_left hk, dite_eq_left hk]
      funext j
      by_cases hj : j = ⟨k, hk⟩
      · subst hj
        rw [ite_eq_left rfl, ite_eq_left rfl, hPre ⟨k, hk⟩ (Nat.lt_succ_self k)]
      · rw [ite_eq_right hj, ite_eq_right hj]
    · rw [dite_eq_right hk, dite_eq_right hk]

private theorem exists_ne_map_eq_of_card_lt {α β : Type} [Fintype α] [Fintype β]
    (f : α → β) (hLt : Fintype.card β < Fintype.card α) :
    ∃ a₁ a₂ : α, a₁ ≠ a₂ ∧ f a₁ = f a₂ := by
  classical
  by_contra hAll
  have hInj : Function.Injective f := by
    intro a₁ a₂ hEq
    by_contra hNe
    exact hAll ⟨a₁, a₂, hNe, hEq⟩
  have hCard := Fintype.card_le_of_injective f hInj
  omega

theorem hit_memoryWithin_classStreamSum_lt (quiet hit : Percept interface)
    (isHit : Percept interface → Bool) (hQuiet : isHit quiet = false) (hHit : isHit hit = true)
    (width slots bits : ℕ) (hPos : 1 ≤ width) (hSmall : bits < slots + 1)
    (B : Kernel.Agent interface) (hMem : MemoryWithin B bits) :
    classStreamSum (campaignClass (hitCodeDoors quiet hit width) width slots)
        (hitAllAssignments width slots) (hitPay isHit) B 0 (2 * (slots + 1) * (width + 1)) <
      3 * ((slots + 1 : ℕ) : ℚ) * (((2 ^ width : ℕ) : ℚ) ^ slots) := by
  apply lt_of_le_of_ne (hit_classStreamSum_le_three_mul quiet hit isHit hQuiet hHit width slots
    hPos B)
  intro hEq
  obtain ⟨embed⟩ := hMem
  let build : (Fin (slots + 1) → Bool) → (Fin (slots + 1) → Fin (2 ^ width)) :=
    fun v => hitPrefixAssign quiet hit width slots hPos B v (slots + 1)
  let mem1 : (Fin (slots + 1) → Bool) → Fin (2 ^ bits) := fun v =>
    embed (Kernel.memoryAt (campaign (hitCodeDoors quiet hit width) width slots (build v)) B
      (campaignStart (hitCodeDoors quiet hit width) width slots (build v))
      (campaignTime width slots 1 0))
  have hCardLt : Fintype.card (Fin (2 ^ bits)) < Fintype.card (Fin (slots + 1) → Bool) := by
    rw [Fintype.card_fin, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
    exact Nat.pow_lt_pow_right (by decide) hSmall
  obtain ⟨v, w, hNe, hMemEq⟩ := exists_ne_map_eq_of_card_lt mem1 hCardLt
  have hDiffExists : ∃ k : ℕ, ∃ hk : k < slots + 1, v ⟨k, hk⟩ ≠ w ⟨k, hk⟩ := by
    by_contra hAll
    apply hNe
    funext s
    by_contra hDiff
    exact hAll ⟨s.val, s.isLt, hDiff⟩
  classical
  let k := Nat.find hDiffExists
  obtain ⟨hk, hDiffK⟩ := Nat.find_spec hDiffExists
  let s : Fin (slots + 1) := ⟨k, hk⟩
  have hPreVW : ∀ j : Fin (slots + 1), j.val < k → v j = w j := by
    intro j hj
    by_contra hNeJ
    exact Nat.find_min hDiffExists hj ⟨j.isLt, hNeJ⟩
  have hPreAssign : hitPrefixAssign quiet hit width slots hPos B v k =
      hitPrefixAssign quiet hit width slots hPos B w k :=
    hitPrefixAssign_agree quiet hit width slots hPos B v w k hPreVW
  have hBuildPre : ∀ j : Fin (slots + 1), j.val < s.val → build v j = build w j :=
    fun j hj => by
      dsimp only [build]
      rw [hitPrefixAssign_stable quiet hit width slots hPos B v k (slots + 1) j hj
            (Nat.le_of_lt hk),
        hitPrefixAssign_stable quiet hit width slots hPos B w k (slots + 1) j hj
          (Nat.le_of_lt hk),
        hPreAssign]
  have hBuildAt : ∀ u : Fin (slots + 1) → Bool,
      let a0 := hitSlotCode quiet hit width slots B
        (hitPrefixAssign quiet hit width slots hPos B u k) 0 s
      build u s = (if u s then a0 else nextFinPow width a0) ∧
        hitSlotCode quiet hit width slots B (build u) 0 s = a0 := by
    intro u
    have hStab : build u s = hitPrefixAssign quiet hit width slots hPos B u (k + 1) s :=
      hitPrefixAssign_stable quiet hit width slots hPos B u (k + 1) (slots + 1) s
        (Nat.lt_succ_self k) hk
    have hCodeEq : hitSlotCode quiet hit width slots B (build u) 0 s =
        hitSlotCode quiet hit width slots B
          (hitPrefixAssign quiet hit width slots hPos B u k) 0 s :=
      hitSlotCode_eq_of_mem_eq quiet hit width slots B (build u)
        (hitPrefixAssign quiet hit width slots hPos B u k) 0 s
        (hit_memoryAt_cycle0_slot_eq_of_prefix quiet hit width slots B _ _ s fun j hj =>
          hitPrefixAssign_stable quiet hit width slots hPos B u k (slots + 1) j hj
            (Nat.le_of_lt hk))
    refine ⟨?_, hCodeEq⟩
    rw [hStab]
    simp only [hitPrefixAssign]
    rw [dite_eq_left hk]
    exact ite_eq_left rfl
  have hVAt := hBuildAt v
  have hWAt := hBuildAt w
  have hA0Eq : hitSlotCode quiet hit width slots B (build v) 0 s =
      hitSlotCode quiet hit width slots B (build w) 0 s := by
    rw [hVAt.2, hWAt.2, hPreAssign]
  have hMem1Eq :
      Kernel.memoryAt (campaign (hitCodeDoors quiet hit width) width slots (build v)) B
        (campaignStart (hitCodeDoors quiet hit width) width slots (build v))
        (campaignTime width slots 1 0) =
      Kernel.memoryAt (campaign (hitCodeDoors quiet hit width) width slots (build w)) B
        (campaignStart (hitCodeDoors quiet hit width) width slots (build w))
        (campaignTime width slots 1 0) :=
    embed.injective hMemEq
  have hCode1Eq : hitSlotCode quiet hit width slots B (build v) 1 s =
      hitSlotCode quiet hit width slots B (build w) 1 s :=
    hitSlotCode_eq_of_mem_eq quiet hit width slots B (build v) (build w) 1 s
      (hit_memoryAt_slot_eq_of_prefix quiet hit width slots B (build v) (build w) 1 hMem1Eq
        s.val s.isLt hBuildPre)
  have hCondV := hit_classStreamSum_eq_three_imp_slice_eq quiet hit isHit hQuiet hHit width slots
    hPos B hEq (build v) s
  have hCondW := hit_classStreamSum_eq_three_imp_slice_eq quiet hit isHit hQuiet hHit width slots
    hPos B hEq (build w) s
  cases hv : v s <;> cases hw : w s
  · exact hDiffK (hv.trans hw.symm)
  · have hMissV : hitSlotCode quiet hit width slots B (build v) 0 s ≠ build v s := by
      rw [hVAt.1, hv, hVAt.2]; exact (nextFinPow_ne width hPos _).symm
    have hHitW : hitSlotCode quiet hit width slots B (build w) 0 s = build w s := by
      rw [hWAt.1, hw, hWAt.2]; rfl
    have h1 := hCondV.2 hMissV
    have h2 := hCondW.1 hHitW
    rw [hCode1Eq, hA0Eq] at h1
    exact h1 h2
  · have hHitV : hitSlotCode quiet hit width slots B (build v) 0 s = build v s := by
      rw [hVAt.1, hv, hVAt.2]; rfl
    have hMissW : hitSlotCode quiet hit width slots B (build w) 0 s ≠ build w s := by
      rw [hWAt.1, hw, hWAt.2]; exact (nextFinPow_ne width hPos _).symm
    have h1 := hCondV.1 hHitV
    have h2 := hCondW.2 hMissW
    rw [← hCode1Eq, ← hA0Eq] at h2
    exact h2 h1
  · exact hDiffK (hv.trans hw.symm)

private def restSplitEquiv (N slots : ℕ) (s : Fin (slots + 1))
    (j : {j : Fin (slots + 1) // j ≠ s}) :
    ({k : Fin (slots + 1) // k ≠ s} → Fin N) ≃
      (Fin N × ({k : {k : Fin (slots + 1) // k ≠ s} // k ≠ j} → Fin N)) where
  toFun r := (r j, fun k => r k.val)
  invFun p k := if h : k = j then p.1 else p.2 ⟨k, h⟩
  left_inv r := by
    funext k
    by_cases h : k = j
    · subst h; exact dite_eq_left rfl
    · exact dite_eq_right h
  right_inv p := by
    rcases p with ⟨y, r'⟩
    refine Prod.ext (dite_eq_left rfl) (funext fun k => dite_eq_right k.property)

private theorem card_rest_sub_eq (N slots : ℕ) (s : Fin (slots + 1))
    (j : {j : Fin (slots + 1) // j ≠ s}) :
    Fintype.card ({k : {k : Fin (slots + 1) // k ≠ s} // k ≠ j} → Fin N) = N ^ (slots - 1) := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_subtype_compl]
  have hSub : Fintype.card {k : Fin (slots + 1) // k ≠ s} = slots := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin]
    have hOne : Fintype.card {k : Fin (slots + 1) // k = s} = 1 := Fintype.card_unique
    rw [hOne, Nat.add_sub_cancel]
  have hOneJ : Fintype.card {k : {k : Fin (slots + 1) // k ≠ s} // k = j} = 1 :=
    Fintype.card_unique
  rw [hSub, hOneJ]

private theorem hit_campaign_step_lt (quiet hit : Percept interface) (width slots : ℕ)
    (f : Fin (slots + 1) → Fin (2 ^ width))
    (st : (campaign (hitCodeDoors quiet hit width) width slots f).State)
    (a : Kernel.Act interface) (hLt : st.2.2.val < width) :
    ((campaign (hitCodeDoors quiet hit width) width slots f).step st a).2.1 =
      (st.2.1.1 + 1, st.2.1.2 + if a.val = 1 then 2 ^ st.2.1.1 else 0) := by
  simp only [campaign, dite_eq_left hLt]

private theorem hit_slot_code_eq_of_actions_eq (quiet hit : Percept interface) (width slots : ℕ)
    (rival : Kernel.Agent interface) (f g : Fin (slots + 1) → Fin (2 ^ width))
    (cycle : ℕ) (s : Fin (slots + 1))
    (hAct : ∀ step, step < width →
      Kernel.actionAt (campaign (hitCodeDoors quiet hit width) width slots f) rival
          (campaignStart (hitCodeDoors quiet hit width) width slots f)
          (campaignTime width slots cycle s + step) =
        Kernel.actionAt (campaign (hitCodeDoors quiet hit width) width slots g) rival
          (campaignStart (hitCodeDoors quiet hit width) width slots g)
          (campaignTime width slots cycle s + step)) :
    hitSlotCode quiet hit width slots rival f cycle s =
      hitSlotCode quiet hit width slots rival g cycle s := by
  have hStateEq : ∀ step, step ≤ width →
      (Kernel.stateAt (campaign (hitCodeDoors quiet hit width) width slots f) rival
        (campaignStart (hitCodeDoors quiet hit width) width slots f)
        (campaignTime width slots cycle s + step)).2.1 =
      (Kernel.stateAt (campaign (hitCodeDoors quiet hit width) width slots g) rival
        (campaignStart (hitCodeDoors quiet hit width) width slots g)
        (campaignTime width slots cycle s + step)).2.1 := by
    intro step
    induction step with
    | zero =>
      intro _
      change (Kernel.stateAt (campaign (hitCodeDoors quiet hit width) width slots f) rival
        (campaignStart (hitCodeDoors quiet hit width) width slots f)
        (campaignTime width slots cycle s)).2.1 =
        (Kernel.stateAt (campaign (hitCodeDoors quiet hit width) width slots g) rival
          (campaignStart (hitCodeDoors quiet hit width) width slots g)
          (campaignTime width slots cycle s)).2.1
      rw [campaign_state_slot, campaign_state_slot]
      rfl
    | succ t ih =>
      intro hLe
      have hLt : t < width := Nat.lt_of_succ_le hLe
      have hPrev := ih (Nat.le_of_succ_le hLe)
      have hStF := hit_campaign_slot_step_state quiet hit width slots f rival cycle s t
        (Nat.le_of_lt hLt)
      have hStG := hit_campaign_slot_step_state quiet hit width slots g rival cycle s t
        (Nat.le_of_lt hLt)
      have hSucc : campaignTime width slots cycle s + (t + 1) =
          (campaignTime width slots cycle s + t) + 1 := (Nat.add_assoc _ _ _).symm
      rw [hSucc]
      have hStepF := hit_campaign_step_lt quiet hit width slots f
        (Kernel.stateAt (campaign (hitCodeDoors quiet hit width) width slots f) rival
          (campaignStart (hitCodeDoors quiet hit width) width slots f)
          (campaignTime width slots cycle s + t))
        (Kernel.actionAt (campaign (hitCodeDoors quiet hit width) width slots f) rival
          (campaignStart (hitCodeDoors quiet hit width) width slots f)
          (campaignTime width slots cycle s + t))
        (by rw [hStF]; exact hLt)
      have hStepG := hit_campaign_step_lt quiet hit width slots g
        (Kernel.stateAt (campaign (hitCodeDoors quiet hit width) width slots g) rival
          (campaignStart (hitCodeDoors quiet hit width) width slots g)
          (campaignTime width slots cycle s + t))
        (Kernel.actionAt (campaign (hitCodeDoors quiet hit width) width slots g) rival
          (campaignStart (hitCodeDoors quiet hit width) width slots g)
          (campaignTime width slots cycle s + t))
        (by rw [hStG]; exact hLt)
      exact hStepF.trans (by rw [hPrev, hAct t hLt]; exact hStepG.symm)
  have hW := hStateEq width le_rfl
  rw [hit_campaign_slot_step_state quiet hit width slots f rival cycle s width le_rfl,
    hit_campaign_slot_step_state quiet hit width slots g rival cycle s width le_rfl] at hW
  exact congrArg (hitCodeOf width) hW

private theorem hit_perceptAt_eq_of_interQuiet (quiet hit : Percept interface) (width slots : ℕ)
    (rival : Kernel.Agent interface) (f : Fin (slots + 1) → Fin (2 ^ width))
    (s : Fin (slots + 1))
    (hInter : ∀ j : Fin (slots + 1), j ≠ s →
      (s.val < j.val → hitSlotHit quiet hit width slots rival f 0 j = false) ∧
      (j.val < s.val → hitSlotHit quiet hit width slots rival f 1 j = false))
    (t : ℕ) (hLo : s.val * (width + 1) + width < t)
    (hHi : t < (slots + 1 + s.val) * (width + 1) + width) :
    Kernel.perceptAt (campaign (hitCodeDoors quiet hit width) width slots f) rival
      (campaignStart (hitCodeDoors quiet hit width) width slots f) t = quiet := by
  let q := t / (width + 1)
  let r := t % (width + 1)
  have hDivMod : q * (width + 1) + r = t := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod t (width + 1)
  have hrLt : r < width + 1 := Nat.mod_lt t (Nat.succ_pos width)
  let c := q / (slots + 1)
  let j : Fin (slots + 1) := ⟨q % (slots + 1), Nat.mod_lt _ (Nat.succ_pos slots)⟩
  have hTime : campaignTime width slots c j + r = t := by
    unfold campaignTime
    have hqEq : c * (slots + 1) + j.val = q := by
      rw [Nat.mul_comm]; exact Nat.div_add_mod q (slots + 1)
    rw [hqEq, hDivMod]
  rw [← hTime]
  by_cases hrW : r < width
  · exact hit_campaign_slot_percept_lt quiet hit width slots f rival c j r hrW
  · have hrEq : r = width := by omega
    rw [hrEq, hit_campaign_slot_percept_end quiet hit width slots f rival c j]
    have hqLo : s.val < q := by
      by_contra hLe
      have hMul : q * (width + 1) ≤ s.val * (width + 1) := Nat.mul_le_mul_right _ (by omega)
      omega
    have hqHi : q < slots + 1 + s.val := by
      by_contra hGe
      have hMul : (slots + 1 + s.val) * (width + 1) ≤ q * (width + 1) :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    by_cases hC0 : q < slots + 1
    · have hc0 : c = 0 := Nat.div_eq_of_lt hC0
      have hjVal : j.val = q := Nat.mod_eq_of_lt hC0
      have hjNe : j ≠ s := fun hEq => by omega
      rw [hc0, (hInter j hjNe).1 (by omega)]
      rfl
    · have hc1 : c = 1 := by
        have hSub : q = (slots + 1) + (q - (slots + 1)) := by omega
        have hRemLt : q - (slots + 1) < slots + 1 := by omega
        change q / (slots + 1) = 1
        rw [hSub, Nat.add_div_left _ (Nat.succ_pos slots), Nat.div_eq_of_lt hRemLt]
      have hjVal : j.val = q - (slots + 1) := by
        have hSub : q = (slots + 1) + (q - (slots + 1)) := by omega
        have hRemLt : q - (slots + 1) < slots + 1 := by omega
        change q % (slots + 1) = q - (slots + 1)
        conv_lhs => rw [hSub]
        rw [Nat.add_mod_left, Nat.mod_eq_of_lt hRemLt]
      have hjNe : j ≠ s := fun hEq => by omega
      rw [hc1, (hInter j hjNe).2 (by omega)]
      rfl

private theorem hit_card_bad_at_slot (quiet hit : Percept interface) (width slots : ℕ)
    (hPos : 1 ≤ width) (rival : Kernel.Agent interface) (s : Fin (slots + 1))
    (j : {j : Fin (slots + 1) // j ≠ s}) :
    let fOf (rest : {k : Fin (slots + 1) // k ≠ s} → Fin (2 ^ width)) (x : Fin (2 ^ width)) :=
      (hitSlotSplitEquiv (2 ^ width) slots s).symm (x, rest)
    let a0 (rest : {k : Fin (slots + 1) // k ≠ s} → Fin (2 ^ width)) :=
      hitSlotCode quiet hit width slots rival (fOf rest ⟨0, Nat.pow_pos (by decide)⟩) 0 s
    let badAt (rest : {k : Fin (slots + 1) // k ≠ s} → Fin (2 ^ width)) : Prop :=
      if s.val < j.val.val then
        hitSlotHit quiet hit width slots rival (fOf rest (a0 rest)) 0 j.val = true ∨
        hitSlotHit quiet hit width slots rival
          (fOf rest (nextFinPow width (a0 rest))) 0 j.val = true
      else
        hitSlotHit quiet hit width slots rival (fOf rest (a0 rest)) 1 j.val = true ∨
        hitSlotHit quiet hit width slots rival
          (fOf rest (nextFinPow width (a0 rest))) 1 j.val = true
    haveI : DecidablePred badAt := Classical.decPred badAt
    (Finset.univ.filter badAt).card ≤ 3 * (2 ^ width) ^ (slots - 1) := by
  intro fOf a0 badAt
  classical
  let eqv := restSplitEquiv (2 ^ width) slots s j
  have hMap : (Finset.univ.filter badAt).card =
      ∑ r' : {k : {k : Fin (slots + 1) // k ≠ s} // k ≠ j} → Fin (2 ^ width),
        (Finset.univ.filter fun y : Fin (2 ^ width) =>
          badAt (eqv.symm (y, r'))).card := by
    rw [Finset.card_filter,
      Fintype.sum_equiv eqv (fun r => if badAt r then 1 else 0)
        (fun p => if badAt (eqv.symm p) then 1 else 0)
        (fun r => by rw [Equiv.symm_apply_apply]),
      Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun r' _ => ?_
    rw [Finset.card_filter]
  have hFiber : ∀ r' : {k : {k : Fin (slots + 1) // k ≠ s} // k ≠ j} → Fin (2 ^ width),
      (Finset.univ.filter fun y : Fin (2 ^ width) => badAt (eqv.symm (y, r'))).card ≤ 3 := by
    intro r'
    let rOf (y : Fin (2 ^ width)) := eqv.symm (y, r')
    let y0 : Fin (2 ^ width) := ⟨0, Nat.pow_pos (by decide)⟩
    have hAgreeOther : ∀ (y₁ y₂ : Fin (2 ^ width)) (k : Fin (slots + 1)) (hk : k ≠ s),
        k ≠ j.val → rOf y₁ ⟨k, hk⟩ = rOf y₂ ⟨k, hk⟩ := by
      intro y₁ y₂ k hk hkj
      have hNeJ : (⟨k, hk⟩ : {k : Fin (slots + 1) // k ≠ s}) ≠ j :=
        fun h => hkj (congrArg Subtype.val h)
      simp only [rOf, eqv, restSplitEquiv, Equiv.coe_fn_symm_mk, dite_eq_right hNeJ]
    have hSelfJ : ∀ (y : Fin (2 ^ width)) (x : Fin (2 ^ width)),
        fOf (rOf y) x j.val = y := by
      intro y x
      dsimp only [fOf]
      rw [hitSlotSplitEquiv_symm_ne (2 ^ width) slots s x (rOf y) j.property]
      simp only [rOf, eqv, restSplitEquiv, Equiv.coe_fn_symm_mk, dite_eq_left rfl]
    by_cases hGt : s.val < j.val.val
    · have hA0Const : ∀ y : Fin (2 ^ width), a0 (rOf y) = a0 (rOf y0) := fun y =>
        hitSlotCode_eq_of_mem_eq quiet hit width slots rival _ _ 0 s
          (hit_memoryAt_cycle0_slot_eq_of_prefix quiet hit width slots rival _ _ s fun k hk => by
            have hkNeS : k ≠ s := fun h => by rw [h] at hk; exact Nat.lt_irrefl _ hk
            have hkNeJ : k ≠ j.val := fun h => by omega
            dsimp only [fOf]
            rw [hitSlotSplitEquiv_symm_ne _ _ _ _ _ hkNeS,
              hitSlotSplitEquiv_symm_ne _ _ _ _ _ hkNeS]
            exact hAgreeOther y y0 k hkNeS hkNeJ)
      have hCodeConst : ∀ (x y : Fin (2 ^ width)),
          hitSlotCode quiet hit width slots rival (fOf (rOf y) x) 0 j.val =
            hitSlotCode quiet hit width slots rival (fOf (rOf y0) x) 0 j.val := fun x y =>
        hitSlotCode_eq_of_mem_eq quiet hit width slots rival _ _ 0 j.val
          (hit_memoryAt_cycle0_slot_eq_of_prefix quiet hit width slots rival _ _ j.val
            fun k hk => by
              by_cases hks : k = s
              · subst hks
                dsimp only [fOf]
                rw [hitSlotSplitEquiv_symm_self, hitSlotSplitEquiv_symm_self]
              · have hkNeJ : k ≠ j.val := fun h => by rw [h] at hk; exact Nat.lt_irrefl _ hk
                dsimp only [fOf]
                rw [hitSlotSplitEquiv_symm_ne _ _ _ _ _ hks,
                  hitSlotSplitEquiv_symm_ne _ _ _ _ _ hks]
                exact hAgreeOther y y0 k hks hkNeJ)
      let cH := hitSlotCode quiet hit width slots rival (fOf (rOf y0) (a0 (rOf y0))) 0 j.val
      let cM := hitSlotCode quiet hit width slots rival
        (fOf (rOf y0) (nextFinPow width (a0 (rOf y0)))) 0 j.val
      have hSub : (Finset.univ.filter fun y : Fin (2 ^ width) =>
          badAt (rOf y)) ⊆ ({cH, cM} : Finset (Fin (2 ^ width))) := by
        intro y hy
        have hBad : badAt (rOf y) := (Finset.mem_filter.mp hy).2
        simp only [badAt, ite_eq_left hGt, hitSlotHit, hA0Const y, hCodeConst, hSelfJ,
          decide_eq_true_eq] at hBad
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases hBad with h1 | h2
        · exact Or.inl h1.symm
        · exact Or.inr h2.symm
      exact (Finset.card_le_card hSub).trans
        ((Finset.card_insert_le cH {cM}).trans (by simp))
    · have hJLtS : j.val.val < s.val := by
        have hNe : j.val.val ≠ s.val := fun h => j.property (Fin.ext h)
        omega
      let aJ := hitSlotCode quiet hit width slots rival (fOf (rOf y0) y0) 0 j.val
      have hCode0J : ∀ (y x : Fin (2 ^ width)),
          hitSlotCode quiet hit width slots rival (fOf (rOf y) x) 0 j.val = aJ := fun y x =>
        hitSlotCode_eq_of_mem_eq quiet hit width slots rival _ _ 0 j.val
          (hit_memoryAt_cycle0_slot_eq_of_prefix quiet hit width slots rival _ _ j.val
            fun k hk => by
              have hkNeS : k ≠ s := fun h => by omega
              have hkNeJ : k ≠ j.val := fun h => by rw [h] at hk; exact Nat.lt_irrefl _ hk
              dsimp only [fOf]
              rw [hitSlotSplitEquiv_symm_ne _ _ _ _ _ hkNeS,
                hitSlotSplitEquiv_symm_ne _ _ _ _ _ hkNeS]
              exact hAgreeOther y y0 k hkNeS hkNeJ)
      let yMiss := nextFinPow width aJ
      have hYMissNe : yMiss ≠ aJ := nextFinPow_ne width hPos aJ
      have hMemAfterJ : ∀ (y : Fin (2 ^ width)) (hy : y ≠ aJ) (x : Fin (2 ^ width)),
          Kernel.memoryAt (campaign (hitCodeDoors quiet hit width) width slots (fOf (rOf y) x))
              rival (campaignStart (hitCodeDoors quiet hit width) width slots (fOf (rOf y) x))
              (campaignTime width slots 0 s) =
            Kernel.memoryAt
              (campaign (hitCodeDoors quiet hit width) width slots (fOf (rOf yMiss) x))
              rival (campaignStart (hitCodeDoors quiet hit width) width slots (fOf (rOf yMiss) x))
              (campaignTime width slots 0 s) := by
        intro y hy x
        have hAtJ : Kernel.memoryAt
            (campaign (hitCodeDoors quiet hit width) width slots (fOf (rOf y) x)) rival
            (campaignStart (hitCodeDoors quiet hit width) width slots (fOf (rOf y) x))
            (campaignTime width slots 0 j.val) =
          Kernel.memoryAt
            (campaign (hitCodeDoors quiet hit width) width slots (fOf (rOf yMiss) x)) rival
            (campaignStart (hitCodeDoors quiet hit width) width slots (fOf (rOf yMiss) x))
            (campaignTime width slots 0 j.val) :=
          hit_memoryAt_cycle0_slot_eq_of_prefix quiet hit width slots rival _ _ j.val fun k hk => by
            have hkNeS : k ≠ s := fun h => by omega
            have hkNeJ : k ≠ j.val := fun h => by rw [h] at hk; exact Nat.lt_irrefl _ hk
            dsimp only [fOf]
            rw [hitSlotSplitEquiv_symm_ne _ _ _ _ _ hkNeS,
              hitSlotSplitEquiv_symm_ne _ _ _ _ _ hkNeS]
            exact hAgreeOther y yMiss k hkNeS hkNeJ
        have hStepK : ∀ k (hkLo : j.val.val < k) (hkHi : k ≤ s.val),
            Kernel.memoryAt
                (campaign (hitCodeDoors quiet hit width) width slots (fOf (rOf y) x)) rival
                (campaignStart (hitCodeDoors quiet hit width) width slots (fOf (rOf y) x))
                (k * (width + 1)) =
              Kernel.memoryAt
                (campaign (hitCodeDoors quiet hit width) width slots (fOf (rOf yMiss) x)) rival
                (campaignStart (hitCodeDoors quiet hit width) width slots (fOf (rOf yMiss) x))
                (k * (width + 1)) := by
          intro k
          induction k with
          | zero => intro hkLo; exact absurd hkLo (Nat.not_lt_zero _)
          | succ k ih =>
            intro hkLo hkHi
            have hkLt : k < slots + 1 := Nat.lt_of_lt_of_le (Nat.lt_of_succ_le hkHi)
              (Nat.le_of_lt s.isLt)
            rw [hit_memoryAt_campaign_step quiet hit width slots rival _ hkLt,
              hit_memoryAt_campaign_step quiet hit width slots rival _ hkLt]
            by_cases hkEq : k = j.val.val
            · have hFinJ : (⟨k, hkLt⟩ : Fin (slots + 1)) = j.val := Fin.ext hkEq
              have hTimeJ : j.val.val * (width + 1) = campaignTime width slots 0 j.val := by
                unfold campaignTime; rw [Nat.zero_mul, Nat.zero_add]
              rw [hFinJ, hkEq, hTimeJ, hAtJ, hSelfJ, hSelfJ]
              apply hit_visitEnd_eq_of_same_hit
              have hC : hitCodeOf width (Kernel.stateAt (codeWorld interface quiet)
                  (rival.resume (Kernel.memoryAt
                    (campaign (hitCodeDoors quiet hit width) width slots (fOf (rOf yMiss) x)) rival
                    (campaignStart (hitCodeDoors quiet hit width) width slots (fOf (rOf yMiss) x))
                    (campaignTime width slots 0 j.val))) (0, 0) width) = aJ := by
                rw [← hitSlotCode_eq_ref, hCode0J]
              rw [hC, decide_eq_false hy.symm, decide_eq_false hYMissNe.symm]
            · have hPrev := ih (by omega) (by omega)
              have hkNeS : (⟨k, hkLt⟩ : Fin (slots + 1)) ≠ s := fun h => by
                have := congrArg Fin.val h; dsimp only at this; omega
              have hkNeJ : (⟨k, hkLt⟩ : Fin (slots + 1)) ≠ j.val := fun h =>
                hkEq (congrArg Fin.val h)
              rw [hPrev]
              dsimp only [fOf]
              rw [hitSlotSplitEquiv_symm_ne _ _ _ _ _ hkNeS,
                hitSlotSplitEquiv_symm_ne _ _ _ _ _ hkNeS,
                hAgreeOther y yMiss ⟨k, hkLt⟩ hkNeS hkNeJ]
        have hEnd := hStepK s.val hJLtS le_rfl
        have hTS : campaignTime width slots 0 s = s.val * (width + 1) := by
          unfold campaignTime; rw [Nat.zero_mul, Nat.zero_add]
        rw [hTS]; exact hEnd
      have hA0Miss : ∀ y : Fin (2 ^ width), y ≠ aJ → a0 (rOf y) = a0 (rOf yMiss) := fun y hy =>
        hitSlotCode_eq_of_mem_eq quiet hit width slots rival _ _ 0 s (hMemAfterJ y hy y0)
      have hCode1Const : ∀ (y : Fin (2 ^ width)) (hy : y ≠ aJ) (x : Fin (2 ^ width)),
          hitSlotCode quiet hit width slots rival (fOf (rOf y) x) 1 j.val =
            hitSlotCode quiet hit width slots rival (fOf (rOf yMiss) x) 1 j.val := by
        intro y hy x
        apply hitSlotCode_eq_of_mem_eq quiet hit width slots rival _ _ 1 j.val
        apply hit_memoryAt_slot_eq_of_prefix quiet hit width slots rival _ _ 1 _
          j.val.val j.val.isLt
          (fun k hk => by
            have hkNeS : k ≠ s := fun h => by omega
            have hkNeJ : k ≠ j.val := fun h => by rw [h] at hk; exact Nat.lt_irrefl _ hk
            dsimp only [fOf]
            rw [hitSlotSplitEquiv_symm_ne _ _ _ _ _ hkNeS,
              hitSlotSplitEquiv_symm_ne _ _ _ _ _ hkNeS]
            exact hAgreeOther y yMiss k hkNeS hkNeJ)
        exact hit_memoryAt_cycle1_start_eq_of_miss quiet hit width slots rival _ _ j.val
          (fun k hkNeJ => by
            by_cases hks : k = s
            · subst hks
              dsimp only [fOf]
              rw [hitSlotSplitEquiv_symm_self, hitSlotSplitEquiv_symm_self]
            · dsimp only [fOf]
              rw [hitSlotSplitEquiv_symm_ne _ _ _ _ _ hks,
                hitSlotSplitEquiv_symm_ne _ _ _ _ _ hks]
              exact hAgreeOther y yMiss k hks hkNeJ)
          (by rw [hCode0J, hSelfJ]; exact hy.symm)
          (by rw [hCode0J, hSelfJ]; exact hYMissNe.symm)
      let cH := hitSlotCode quiet hit width slots rival
        (fOf (rOf yMiss) (a0 (rOf yMiss))) 1 j.val
      let cM := hitSlotCode quiet hit width slots rival
        (fOf (rOf yMiss) (nextFinPow width (a0 (rOf yMiss)))) 1 j.val
      have hSub : (Finset.univ.filter fun y : Fin (2 ^ width) =>
          badAt (rOf y)) ⊆ ({aJ, cH, cM} : Finset (Fin (2 ^ width))) := by
        intro y hy
        by_cases hEqA : y = aJ
        · simp [hEqA]
        · have hBad : badAt (rOf y) := (Finset.mem_filter.mp hy).2
          simp only [badAt, ite_eq_right hGt, hitSlotHit, hA0Miss y hEqA,
            hCode1Const y hEqA, hSelfJ, decide_eq_true_eq] at hBad
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rcases hBad with h1 | h2
          · exact Or.inr (Or.inl h1.symm)
          · exact Or.inr (Or.inr h2.symm)
      exact (Finset.card_le_card hSub).trans
        ((Finset.card_insert_le aJ {cH, cM}).trans
          (Nat.add_le_add_right (Finset.card_insert_le cH {cM}) 1 |>.trans (by simp)))
  have hBound : (∑ r' : {k : {k : Fin (slots + 1) // k ≠ s} // k ≠ j} → Fin (2 ^ width),
        (Finset.univ.filter fun y : Fin (2 ^ width) =>
          badAt (eqv.symm (y, r'))).card) ≤ 3 * (2 ^ width) ^ (slots - 1) :=
    calc ∑ r' : {k : {k : Fin (slots + 1) // k ≠ s} // k ≠ j} → Fin (2 ^ width),
          (Finset.univ.filter fun y : Fin (2 ^ width) =>
            badAt (eqv.symm (y, r'))).card
        ≤ ∑ _r' : {k : {k : Fin (slots + 1) // k ≠ s} // k ≠ j} → Fin (2 ^ width), 3 :=
          Finset.sum_le_sum fun r' _ => hFiber r'
      _ = 3 * (2 ^ width) ^ (slots - 1) := by
          rw [Finset.sum_const, Finset.card_univ, card_rest_sub_eq (2 ^ width) slots s j,
            nsmul_eq_mul, Nat.cast_id, Nat.mul_comm]
  have hCardEq : (@Finset.filter _ badAt (Classical.decPred badAt) Finset.univ).card =
      (Finset.univ.filter badAt).card := by
    congr 1
    ext x
    simp
  exact (le_of_eq hCardEq).trans (hMap.le.trans hBound)

theorem hit_freezesWithRecentWindow_from_slot1_le (quiet hit : Percept interface)
    (isHit : Percept interface → Bool) (hQuiet : isHit quiet = false) (hHit : isHit hit = true)
    (width slots w : ℕ) (hPos : 1 ≤ width) (hSlotsPos : 1 ≤ slots)
    (hWin : w ≤ slots * (width + 1)) (rival : Kernel.Agent interface)
    (hFroz : FreezesWithRecentWindowOnClass
      (campaignClass (hitCodeDoors quiet hit width) width slots) rival (width + 1) w) :
    classStreamSum (campaignClass (hitCodeDoors quiet hit width) width slots)
        (hitAllAssignments width slots) (hitPay isHit) rival (width + 1)
        (2 * (slots + 1) * (width + 1)) ≤
      2 * ((slots + 1 : ℕ) : ℚ) * (((2 ^ width : ℕ) : ℚ) ^ slots) +
        3 * ((slots : ℕ) : ℚ) ^ 2 * (((2 ^ width : ℕ) : ℚ) ^ (slots - 1)) := by
  classical
  rw [hit_classStreamSum_all_from_slot1_eq quiet hit isHit hQuiet hHit width slots rival,
    hit_classStreamSum_all_eq_sum quiet hit isHit hQuiet hHit width slots rival]
  have hPerSlotNz : ∀ s : Fin (slots + 1), s ≠ 0 →
      (∑ f : Fin (slots + 1) → Fin (2 ^ width),
        ((if hitSlotHit quiet hit width slots rival f 0 s then (1 : ℚ) else 0) +
          (if hitSlotHit quiet hit width slots rival f 1 s then (1 : ℚ) else 0))) ≤
        2 * (((2 ^ width : ℕ) : ℚ) ^ slots) +
          3 * ((slots : ℕ) : ℚ) * (((2 ^ width : ℕ) : ℚ) ^ (slots - 1)) := by
    intro s hsNz
    rw [hit_sum_assign_split (2 ^ width) slots s]
    let fOf (rest : {k : Fin (slots + 1) // k ≠ s} → Fin (2 ^ width)) (x : Fin (2 ^ width)) :=
      (hitSlotSplitEquiv (2 ^ width) slots s).symm (x, rest)
    let a0 (rest : {k : Fin (slots + 1) // k ≠ s} → Fin (2 ^ width)) :=
      hitSlotCode quiet hit width slots rival (fOf rest ⟨0, Nat.pow_pos (by decide)⟩) 0 s
    let badAt (j : {k : Fin (slots + 1) // k ≠ s})
        (rest : {k : Fin (slots + 1) // k ≠ s} → Fin (2 ^ width)) : Prop :=
      if s.val < j.val.val then
        hitSlotHit quiet hit width slots rival (fOf rest (a0 rest)) 0 j.val = true ∨
        hitSlotHit quiet hit width slots rival
          (fOf rest (nextFinPow width (a0 rest))) 0 j.val = true
      else
        hitSlotHit quiet hit width slots rival (fOf rest (a0 rest)) 1 j.val = true ∨
        hitSlotHit quiet hit width slots rival
          (fOf rest (nextFinPow width (a0 rest))) 1 j.val = true
    let badSet : Finset ({k : Fin (slots + 1) // k ≠ s} → Fin (2 ^ width)) :=
      Finset.univ.biUnion fun j : {k : Fin (slots + 1) // k ≠ s} =>
        Finset.univ.filter (badAt j)
    have hBadCard : badSet.card ≤ 3 * slots * (2 ^ width) ^ (slots - 1) := by
      calc badSet.card
          ≤ ∑ j : {k : Fin (slots + 1) // k ≠ s},
              (Finset.univ.filter (badAt j)).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _j : {k : Fin (slots + 1) // k ≠ s}, 3 * (2 ^ width) ^ (slots - 1) :=
            Finset.sum_le_sum fun j _ => by
              simpa [fOf, a0, badAt] using
                hit_card_bad_at_slot quiet hit width slots hPos rival s j
        _ = slots * (3 * (2 ^ width) ^ (slots - 1)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_subtype_compl, Fintype.card_fin]
            have hOne : Fintype.card {k : Fin (slots + 1) // k = s} = 1 := Fintype.card_unique
            rw [hOne, Nat.add_sub_cancel, nsmul_eq_mul, Nat.cast_id]
        _ = 3 * slots * (2 ^ width) ^ (slots - 1) := by
            rw [← Nat.mul_assoc, Nat.mul_comm slots 3]
    have hCleanBound : ∀ rest : {k : Fin (slots + 1) // k ≠ s} → Fin (2 ^ width),
        rest ∉ badSet →
        (∑ x : Fin (2 ^ width),
          ((if hitSlotHit quiet hit width slots rival (fOf rest x) 0 s then (1 : ℚ) else 0) +
            (if hitSlotHit quiet hit width slots rival (fOf rest x) 1 s then (1 : ℚ) else 0))) ≤
          2 := by
      intro rest hNotBad
      have hNotAt : ∀ j : {k : Fin (slots + 1) // k ≠ s}, ¬ badAt j rest := by
        intro j hB
        apply hNotBad
        exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j,
          Finset.mem_filter.mpr ⟨Finset.mem_univ rest, hB⟩⟩
      let fH := fOf rest (a0 rest)
      let fM := fOf rest (nextFinPow width (a0 rest))
      have hInterH : ∀ j : Fin (slots + 1), j ≠ s →
          (s.val < j.val → hitSlotHit quiet hit width slots rival fH 0 j = false) ∧
          (j.val < s.val → hitSlotHit quiet hit width slots rival fH 1 j = false) := by
        intro j hj
        have hNB := hNotAt ⟨j, hj⟩
        constructor
        · intro hGt
          simp only [badAt, ite_eq_left hGt, not_or] at hNB
          exact Bool.eq_false_iff.mpr hNB.1
        · intro hLt
          have hNotGt : ¬ s.val < j.val := by omega
          simp only [badAt, ite_eq_right hNotGt, not_or] at hNB
          exact Bool.eq_false_iff.mpr hNB.1
      have hInterM : ∀ j : Fin (slots + 1), j ≠ s →
          (s.val < j.val → hitSlotHit quiet hit width slots rival fM 0 j = false) ∧
          (j.val < s.val → hitSlotHit quiet hit width slots rival fM 1 j = false) := by
        intro j hj
        have hNB := hNotAt ⟨j, hj⟩
        constructor
        · intro hGt
          simp only [badAt, ite_eq_left hGt, not_or] at hNB
          exact Bool.eq_false_iff.mpr hNB.2
        · intro hLt
          have hNotGt : ¬ s.val < j.val := by omega
          simp only [badAt, ite_eq_right hNotGt, not_or] at hNB
          exact Bool.eq_false_iff.mpr hNB.2
      have h0NeS : (0 : Fin (slots + 1)) ≠ s := fun h => hsNz h.symm
      have hMemCut :
          Kernel.memoryAt (campaign (hitCodeDoors quiet hit width) width slots fH) rival
              (campaignStart (hitCodeDoors quiet hit width) width slots fH) (width + 1) =
            Kernel.memoryAt (campaign (hitCodeDoors quiet hit width) width slots fM) rival
              (campaignStart (hitCodeDoors quiet hit width) width slots fM) (width + 1) := by
        have hRetH := congrArg Prod.snd (campaign_return (family := hitCodeDoors quiet hit width)
          (length := width) (assignment := fH) rival 0 rival.initial)
        have hRetM := congrArg Prod.snd (campaign_return (family := hitCodeDoors quiet hit width)
          (length := width) (assignment := fM) rival 0 rival.initial)
        have hF0Eq : fH 0 = fM 0 := by
          dsimp only [fH, fM, fOf]
          rw [hitSlotSplitEquiv_symm_ne _ _ _ _ _ h0NeS,
            hitSlotSplitEquiv_symm_ne _ _ _ _ _ h0NeS]
        exact hRetH.trans (by rw [hF0Eq]; exact hRetM.symm)
      have hActEq : ∀ step, step < width →
          Kernel.actionAt (campaign (hitCodeDoors quiet hit width) width slots fH) rival
              (campaignStart (hitCodeDoors quiet hit width) width slots fH)
              (campaignTime width slots 1 s + step) =
            Kernel.actionAt (campaign (hitCodeDoors quiet hit width) width slots fM) rival
              (campaignStart (hitCodeDoors quiet hit width) width slots fM)
              (campaignTime width slots 1 s + step) := by
        intro step hStepLt
        have hS1Pos : 1 ≤ s.val := Nat.pos_of_ne_zero fun h => hsNz (Fin.ext h)
        have hTimeGe : width + 1 ≤ campaignTime width slots 1 s + step := by
          unfold campaignTime
          have hMul : 1 * (width + 1) ≤ (1 * (slots + 1) + s.val) * (width + 1) :=
            Nat.mul_le_mul_right (width + 1) (by omega)
          rw [Nat.one_mul] at hMul
          omega
        let later := campaignTime width slots 1 s + step - (width + 1)
        have hSplit : campaignTime width slots 1 s + step = (width + 1) + later :=
          (Nat.add_sub_cancel' hTimeGe).symm
        rw [hSplit]
        have hFrozH : FreezesWithRecentWindowAt rival
            (campaign (hitCodeDoors quiet hit width) width slots fH)
            (campaignStart (hitCodeDoors quiet hit width) width slots fH) (width + 1) w := hFroz fH
        refine hFrozH.actionAt_eq_of_recent_eq hMemCut fun k hkle hkwin => ?_
        have hLo : s.val * (width + 1) + width < (width + 1) + k := by
          have hT : (width + 1) + later = (slots + 1 + s.val) * (width + 1) + step := by
            rw [← hSplit]; unfold campaignTime; rw [Nat.one_mul]
          have hDiff : (slots + 1 + s.val) * (width + 1) =
              slots * (width + 1) + (s.val + 1) * (width + 1) := by
            rw [← Nat.add_mul]; congr 1; omega
          have hS1 : (s.val + 1) * (width + 1) = s.val * (width + 1) + width + 1 := by
            rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
          omega
        have hHi : (width + 1) + k < (slots + 1 + s.val) * (width + 1) + width := by
          have hT : (width + 1) + later = (slots + 1 + s.val) * (width + 1) + step := by
            rw [← hSplit]; unfold campaignTime; rw [Nat.one_mul]
          omega
        rw [hit_perceptAt_eq_of_interQuiet quiet hit width slots rival fH s hInterH _ hLo hHi,
          hit_perceptAt_eq_of_interQuiet quiet hit width slots rival fM s hInterM _ hLo hHi]
      have hCode1Eq : hitSlotCode quiet hit width slots rival fH 1 s =
          hitSlotCode quiet hit width slots rival fM 1 s :=
        hit_slot_code_eq_of_actions_eq quiet hit width slots rival fH fM 1 s hActEq
      rw [hit_slice_twoCycle_exact quiet hit width slots hPos rival s rest]
      change 1 + ((if decide (hitSlotCode quiet hit width slots rival fH 1 s = a0 rest)
            then (1 : ℚ) else 0) +
          (if hitSlotCode quiet hit width slots rival fM 1 s = a0 rest then (0 : ℚ) else 1)) ≤ 2
      rw [hCode1Eq]
      by_cases hEq : hitSlotCode quiet hit width slots rival fM 1 s = a0 rest
      · rw [decide_eq_true hEq, ite_eq_left rfl, ite_eq_left hEq, add_zero, one_add_one_eq_two]
      · rw [decide_eq_false hEq, ite_eq_right Bool.false_ne_true, ite_eq_right hEq, zero_add,
          one_add_one_eq_two]
    have hPoint : ∀ rest : {k : Fin (slots + 1) // k ≠ s} → Fin (2 ^ width),
        (∑ x : Fin (2 ^ width),
          ((if hitSlotHit quiet hit width slots rival (fOf rest x) 0 s then (1 : ℚ) else 0) +
            (if hitSlotHit quiet hit width slots rival (fOf rest x) 1 s then (1 : ℚ) else 0))) ≤
          (2 : ℚ) + if rest ∈ badSet then (1 : ℚ) else 0 := by
      intro rest
      by_cases hB : rest ∈ badSet
      · rw [ite_eq_left hB, show (2 : ℚ) + 1 = 3 by rw [add_comm]; exact hit_rat_one_add_two]
        exact (hit_slice_twoCycle_le_three quiet hit width slots hPos rival s rest).1
      · rw [ite_eq_right hB, add_zero]
        exact hCleanBound rest hB
    have hSumLe := Finset.sum_le_sum fun rest (_ : rest ∈ Finset.univ) => hPoint rest
    rw [Finset.sum_add_distrib, hit_sum_rest_const (2 ^ width) slots s 2, Finset.sum_ite_mem,
      Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one] at hSumLe
    have hBadQ : (badSet.card : ℚ) ≤
        3 * ((slots : ℕ) : ℚ) * (((2 ^ width : ℕ) : ℚ) ^ (slots - 1)) := by
      have hCast : (badSet.card : ℚ) ≤ ((3 * slots * (2 ^ width) ^ (slots - 1) : ℕ) : ℚ) :=
        Nat.cast_le.mpr hBadCard
      simpa [Nat.cast_mul, Nat.cast_pow] using hCast
    exact hSumLe.trans (add_le_add le_rfl hBadQ)
  have hAllSum :
      (∑ s : Fin (slots + 1), ∑ f : Fin (slots + 1) → Fin (2 ^ width),
        ((if hitSlotHit quiet hit width slots rival f 0 s then (1 : ℚ) else 0) +
          (if hitSlotHit quiet hit width slots rival f 1 s then (1 : ℚ) else 0))) ≤
      (2 * ((slots + 1 : ℕ) : ℚ) + 1) * (((2 ^ width : ℕ) : ℚ) ^ slots) +
        3 * ((slots : ℕ) : ℚ) ^ 2 * (((2 ^ width : ℕ) : ℚ) ^ (slots - 1)) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin (slots + 1)))]
    have hS0 := hit_slotSum_le_three_mul quiet hit width slots hPos rival 0
    have hRest : (∑ s ∈ Finset.univ.erase (0 : Fin (slots + 1)),
        ∑ f : Fin (slots + 1) → Fin (2 ^ width),
          ((if hitSlotHit quiet hit width slots rival f 0 s then (1 : ℚ) else 0) +
            (if hitSlotHit quiet hit width slots rival f 1 s then (1 : ℚ) else 0))) ≤
        ((slots : ℕ) : ℚ) * (2 * (((2 ^ width : ℕ) : ℚ) ^ slots) +
          3 * ((slots : ℕ) : ℚ) * (((2 ^ width : ℕ) : ℚ) ^ (slots - 1))) := by
      have hS := Finset.sum_le_sum (s := Finset.univ.erase (0 : Fin (slots + 1)))
        fun s hs => hPerSlotNz s (Finset.mem_erase.mp hs).1
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        Fintype.card_fin, Nat.add_sub_cancel, nsmul_eq_mul] at hS
      exact hS
    have hComb := add_le_add hS0 hRest
    refine hComb.trans (le_of_eq ?_)
    have hTwoS : (3 : ℚ) * (((2 ^ width : ℕ) : ℚ) ^ slots) +
        ((slots : ℕ) : ℚ) * (2 * (((2 ^ width : ℕ) : ℚ) ^ slots)) =
        (2 * ((slots + 1 : ℕ) : ℚ) + 1) * (((2 ^ width : ℕ) : ℚ) ^ slots) := by
      rw [← mul_assoc, mul_comm ((slots : ℕ) : ℚ) 2, ← add_mul, Nat.cast_add, Nat.cast_one,
        mul_add, mul_one, add_assoc, add_comm (3 : ℚ)]
      congr 1
      rw [add_comm (2 : ℚ) 1, hit_rat_one_add_two]
    have hSq : ((slots : ℕ) : ℚ) *
        (3 * ((slots : ℕ) : ℚ) * (((2 ^ width : ℕ) : ℚ) ^ (slots - 1))) =
        3 * ((slots : ℕ) : ℚ) ^ 2 * (((2 ^ width : ℕ) : ℚ) ^ (slots - 1)) := by
      rw [sq, ← mul_assoc, ← mul_assoc, ← mul_assoc, mul_comm ((slots : ℕ) : ℚ) 3]
    rw [mul_add, ← add_assoc, hTwoS, hSq]
  have hSub := sub_le_sub_right hAllSum (((2 ^ width : ℕ) : ℚ) ^ slots)
  refine hSub.trans (le_of_eq ?_)
  rw [add_mul, one_mul, add_sub_right_comm, add_sub_cancel_right]

theorem hit_freezesWithWindow_from_slot1_le (quiet hit : Percept interface)
    (isHit : Percept interface → Bool) (hQuiet : isHit quiet = false) (hHit : isHit hit = true)
    (hSameFrame : { quiet.frame with achieved := false } = { hit.frame with achieved := false })
    (width slots : ℕ) (hPos : 1 ≤ width) (win : PerceptWindow interface)
    (rival : Kernel.Agent interface)
    (hFroz : FreezesWithWindowOnClass win
      (campaignClass (hitCodeDoors quiet hit width) width slots) rival (width + 1)) :
    classStreamSum (campaignClass (hitCodeDoors quiet hit width) width slots)
        (hitAllAssignments width slots) (hitPay isHit) rival (width + 1)
        (2 * (slots + 1) * (width + 1)) ≤
      2 * ((slots + 1 : ℕ) : ℚ) * (((2 ^ width : ℕ) : ℚ) ^ slots) := by
  rw [hit_classStreamSum_all_from_slot1_eq quiet hit isHit hQuiet hHit width slots rival,
    hit_classStreamSum_all_eq_sum quiet hit isHit hQuiet hHit width slots rival]
  have hPerFrame : ∀ (f : Fin (slots + 1) → Fin (2 ^ width)) (t : ℕ),
      { (Kernel.perceptAt (campaign (hitCodeDoors quiet hit width) width slots f) rival
          (campaignStart (hitCodeDoors quiet hit width) width slots f) t).frame with
        achieved := false } = { quiet.frame with achieved := false } := by
    intro f t
    let st := Kernel.stateAt (campaign (hitCodeDoors quiet hit width) width slots f) rival
      (campaignStart (hitCodeDoors quiet hit width) width slots f) t
    change { (if st.2.1.1 = width ∧ st.2.1.2 % 2 ^ width = (f st.1).val
      then hit else quiet).frame with achieved := false } = _
    split
    · exact hSameFrame.symm
    · rfl
  have hPerSlotNz : ∀ s : Fin (slots + 1), s ≠ 0 →
      (∑ f : Fin (slots + 1) → Fin (2 ^ width),
        ((if hitSlotHit quiet hit width slots rival f 0 s then (1 : ℚ) else 0) +
          (if hitSlotHit quiet hit width slots rival f 1 s then (1 : ℚ) else 0))) ≤
        2 * (((2 ^ width : ℕ) : ℚ) ^ slots) := by
    intro s hsNz
    rw [hit_sum_assign_split (2 ^ width) slots s]
    refine le_trans (Finset.sum_le_sum fun rest _ => ?_)
      (le_of_eq (hit_sum_rest_const (2 ^ width) slots s 2))
    let fOf (x : Fin (2 ^ width)) := (hitSlotSplitEquiv (2 ^ width) slots s).symm (x, rest)
    let a0 := hitSlotCode quiet hit width slots rival (fOf ⟨0, Nat.pow_pos (by decide)⟩) 0 s
    let fH := fOf a0
    let fM := fOf (nextFinPow width a0)
    have h0NeS : (0 : Fin (slots + 1)) ≠ s := fun h => hsNz h.symm
    have hMemCut :
        Kernel.memoryAt (campaign (hitCodeDoors quiet hit width) width slots fH) rival
            (campaignStart (hitCodeDoors quiet hit width) width slots fH) (width + 1) =
          Kernel.memoryAt (campaign (hitCodeDoors quiet hit width) width slots fM) rival
            (campaignStart (hitCodeDoors quiet hit width) width slots fM) (width + 1) := by
      have hRetH := congrArg Prod.snd (campaign_return (family := hitCodeDoors quiet hit width)
        (length := width) (assignment := fH) rival 0 rival.initial)
      have hRetM := congrArg Prod.snd (campaign_return (family := hitCodeDoors quiet hit width)
        (length := width) (assignment := fM) rival 0 rival.initial)
      have hF0Eq : fH 0 = fM 0 := by
        dsimp only [fH, fM, fOf]
        rw [hitSlotSplitEquiv_symm_ne _ _ _ _ _ h0NeS,
          hitSlotSplitEquiv_symm_ne _ _ _ _ _ h0NeS]
      exact hRetH.trans (by rw [hF0Eq]; exact hRetM.symm)
    have hFrozH : FreezesWithWindowAt win rival
        (campaign (hitCodeDoors quiet hit width) width slots fH)
        (campaignStart (hitCodeDoors quiet hit width) width slots fH) (width + 1) := hFroz fH
    obtain ⟨policy, hPol⟩ := hFrozH
    have hActEq : ∀ step, step < width →
        Kernel.actionAt (campaign (hitCodeDoors quiet hit width) width slots fH) rival
            (campaignStart (hitCodeDoors quiet hit width) width slots fH)
            (campaignTime width slots 1 s + step) =
          Kernel.actionAt (campaign (hitCodeDoors quiet hit width) width slots fM) rival
            (campaignStart (hitCodeDoors quiet hit width) width slots fM)
            (campaignTime width slots 1 s + step) := by
      intro step hStepLt
      have hTimeGe : width + 1 ≤ campaignTime width slots 1 s + step := by
        unfold campaignTime
        have hMul : 1 * (width + 1) ≤ (1 * (slots + 1) + s.val) * (width + 1) :=
          Nat.mul_le_mul_right (width + 1) (by omega)
        rw [Nat.one_mul] at hMul
        omega
      let later := campaignTime width slots 1 s + step - (width + 1)
      have hSplit : campaignTime width slots 1 s + step = (width + 1) + later :=
        (Nat.add_sub_cancel' hTimeGe).symm
      rw [hSplit, actionAt_add, actionAt_add, Kernel.actionAt_response, Kernel.actionAt_response,
        ← hMemCut, hPol, hPol]
      have hWinEq :
          runWindow win
              (Kernel.perceptAt (campaign (hitCodeDoors quiet hit width) width slots fH)
                (rival.resume (Kernel.memoryAt
                  (campaign (hitCodeDoors quiet hit width) width slots fH) rival
                  (campaignStart (hitCodeDoors quiet hit width) width slots fH) (width + 1)))
                (Kernel.stateAt (campaign (hitCodeDoors quiet hit width) width slots fH) rival
                  (campaignStart (hitCodeDoors quiet hit width) width slots fH) (width + 1)))
              later =
            runWindow win
              (Kernel.perceptAt (campaign (hitCodeDoors quiet hit width) width slots fM)
                (rival.resume (Kernel.memoryAt
                  (campaign (hitCodeDoors quiet hit width) width slots fH) rival
                  (campaignStart (hitCodeDoors quiet hit width) width slots fH) (width + 1)))
                (Kernel.stateAt (campaign (hitCodeDoors quiet hit width) width slots fM) rival
                  (campaignStart (hitCodeDoors quiet hit width) width slots fM) (width + 1)))
              later := by
        refine runWindow_reward_achieved_blind win _ _ later fun k _ => ?_
        have h1 := (perceptAt_add (campaign (hitCodeDoors quiet hit width) width slots fH) rival
          (campaignStart (hitCodeDoors quiet hit width) width slots fH) (width + 1) k).symm
        have h2 := (perceptAt_add (campaign (hitCodeDoors quiet hit width) width slots fM) rival
          (campaignStart (hitCodeDoors quiet hit width) width slots fM) (width + 1) k).symm
        rw [← hMemCut] at h2
        rw [h1, h2, hPerFrame fH ((width + 1) + k), hPerFrame fM ((width + 1) + k)]
      have hCurEq :
          Kernel.perceptAt (campaign (hitCodeDoors quiet hit width) width slots fH)
              (rival.resume (Kernel.memoryAt
                (campaign (hitCodeDoors quiet hit width) width slots fH) rival
                (campaignStart (hitCodeDoors quiet hit width) width slots fH) (width + 1)))
              (Kernel.stateAt (campaign (hitCodeDoors quiet hit width) width slots fH) rival
                (campaignStart (hitCodeDoors quiet hit width) width slots fH) (width + 1)) later =
            Kernel.perceptAt (campaign (hitCodeDoors quiet hit width) width slots fM)
              (rival.resume (Kernel.memoryAt
                (campaign (hitCodeDoors quiet hit width) width slots fH) rival
                (campaignStart (hitCodeDoors quiet hit width) width slots fH) (width + 1)))
              (Kernel.stateAt (campaign (hitCodeDoors quiet hit width) width slots fM) rival
                (campaignStart (hitCodeDoors quiet hit width) width slots fM) (width + 1))
              later := by
        have h1 := (perceptAt_add (campaign (hitCodeDoors quiet hit width) width slots fH) rival
          (campaignStart (hitCodeDoors quiet hit width) width slots fH) (width + 1) later).symm
        have h2 := (perceptAt_add (campaign (hitCodeDoors quiet hit width) width slots fM) rival
          (campaignStart (hitCodeDoors quiet hit width) width slots fM) (width + 1) later).symm
        rw [← hMemCut] at h2
        rw [h1, h2, ← hSplit,
          hit_campaign_slot_percept_lt quiet hit width slots fH rival 1 s step hStepLt,
          hit_campaign_slot_percept_lt quiet hit width slots fM rival 1 s step hStepLt]
      rw [hWinEq, hCurEq]
    have hCode1Eq : hitSlotCode quiet hit width slots rival fH 1 s =
        hitSlotCode quiet hit width slots rival fM 1 s :=
      hit_slot_code_eq_of_actions_eq quiet hit width slots rival fH fM 1 s hActEq
    rw [hit_slice_twoCycle_exact quiet hit width slots hPos rival s rest]
    change 1 + ((if decide (hitSlotCode quiet hit width slots rival fH 1 s = a0)
          then (1 : ℚ) else 0) +
        (if hitSlotCode quiet hit width slots rival fM 1 s = a0 then (0 : ℚ) else 1)) ≤ 2
    rw [hCode1Eq]
    by_cases hEq : hitSlotCode quiet hit width slots rival fM 1 s = a0
    · rw [decide_eq_true hEq, ite_eq_left rfl, ite_eq_left hEq, add_zero, one_add_one_eq_two]
    · rw [decide_eq_false hEq, ite_eq_right Bool.false_ne_true, ite_eq_right hEq, zero_add,
        one_add_one_eq_two]
  have hAllSum :
      (∑ s : Fin (slots + 1), ∑ f : Fin (slots + 1) → Fin (2 ^ width),
        ((if hitSlotHit quiet hit width slots rival f 0 s then (1 : ℚ) else 0) +
          (if hitSlotHit quiet hit width slots rival f 1 s then (1 : ℚ) else 0))) ≤
      (2 * ((slots + 1 : ℕ) : ℚ) + 1) * (((2 ^ width : ℕ) : ℚ) ^ slots) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin (slots + 1)))]
    have hS0 := hit_slotSum_le_three_mul quiet hit width slots hPos rival 0
    have hRest : (∑ s ∈ Finset.univ.erase (0 : Fin (slots + 1)),
        ∑ f : Fin (slots + 1) → Fin (2 ^ width),
          ((if hitSlotHit quiet hit width slots rival f 0 s then (1 : ℚ) else 0) +
            (if hitSlotHit quiet hit width slots rival f 1 s then (1 : ℚ) else 0))) ≤
        ((slots : ℕ) : ℚ) * (2 * (((2 ^ width : ℕ) : ℚ) ^ slots)) := by
      have hS := Finset.sum_le_sum (s := Finset.univ.erase (0 : Fin (slots + 1)))
        fun s hs => hPerSlotNz s (Finset.mem_erase.mp hs).1
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        Fintype.card_fin, Nat.add_sub_cancel, nsmul_eq_mul] at hS
      exact hS
    refine (add_le_add hS0 hRest).trans (le_of_eq ?_)
    rw [← mul_assoc, mul_comm ((slots : ℕ) : ℚ) 2, ← add_mul, Nat.cast_add, Nat.cast_one,
      mul_add, mul_one, add_assoc, add_comm (3 : ℚ)]
    congr 1
    rw [add_comm (2 : ℚ) 1, hit_rat_one_add_two]
  have hSub := sub_le_sub_right hAllSum (((2 ^ width : ℕ) : ℚ) ^ slots)
  rwa [add_mul, one_mul, add_sub_cancel_right] at hSub

end AcornVerif.WindowFreezing
