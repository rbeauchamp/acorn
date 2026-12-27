module

public import AcornVerif.V2.AgentV2CapacityRegimeShiftStream
public import AcornVerif.V2.AgentV2CapacityTenDoor

@[expose] public section

namespace AcornVerif.Intent.StreamPostconditionWindow

open LeanIntent
open Acorn Acorn.Poly Acorn.Wire Acorn.V2.Agent
open AcornVerif.Intent.WorldInterface AcornVerif.Intent.Postcondition
open AcornVerif.Intent.StreamPostcondition
open AcornVerif.V2.AgentV2Core AcornVerif.V2.AgentV2Frame2
open AcornVerif.V2.AgentV2PerceivingFrame2Worlds
open AcornVerif.V2.AgentV2RegimeShiftFrame2Worlds
open AcornVerif.V2.AgentV2CapacityMemory
open AcornVerif.V2.AgentV2CapacityPerceivingStream
open AcornVerif.V2.AgentV2CapacityRegimeShiftStream
open AcornVerif.V2.AgentV2CapacityTenDoor

def resumeAgent {Obs Act : Type} (A : Agent Obs Act) (m : A.Memory) : Agent Obs Act where
  Memory := A.Memory
  initial := m
  act := A.act

def memberFromState {Obs Act : Type} (M : Member Obs Act) (s : M.State) : Member Obs Act :=
  { M with start := s }

theorem member_run_add {Obs Act : Type} (M : Member Obs Act) (A : Agent Obs Act)
    (t₁ t₂ : Nat) :
    M.run A (t₁ + t₂) =
      (memberFromState M (M.run A t₁).1).run (resumeAgent A (M.run A t₁).2) t₂ := by
  induction t₂ with
  | zero => exact Prod.ext rfl rfl
  | succ t₂ ih =>
    change M.next A (M.run A (t₁ + t₂)) =
      (memberFromState M (M.run A t₁).1).next (resumeAgent A (M.run A t₁).2)
        ((memberFromState M (M.run A t₁).1).run (resumeAgent A (M.run A t₁).2) t₂)
    rw [ih]
    rfl

theorem member_memoryAt_add {Obs Act : Type} (M : Member Obs Act) (A : Agent Obs Act)
    (t₁ t₂ : Nat) :
    (M.run A (t₁ + t₂)).2 =
      agentDriven (resumeAgent A (M.run A t₁).2)
        (fun u => (M.observe (M.run A (t₁ + u)).1, M.reward (M.run A (t₁ + u)).1)) t₂ := by
  have hRun := congrArg Prod.snd (member_run_add M A t₁ t₂)
  rw [hRun, member_run_driven]
  have hFun :
      (fun u =>
        ((memberFromState M (M.run A t₁).1).observe
          ((memberFromState M (M.run A t₁).1).run (resumeAgent A (M.run A t₁).2) u).1,
        (memberFromState M (M.run A t₁).1).reward
          ((memberFromState M (M.run A t₁).1).run (resumeAgent A (M.run A t₁).2) u).1)) =
      (fun u => (M.observe (M.run A (t₁ + u)).1, M.reward (M.run A (t₁ + u)).1)) := by
    funext u
    have hu := congrArg Prod.fst (member_run_add M A t₁ u)
    rw [← hu]
    rfl
  rw [hFun]

theorem member_action_add {Obs Act : Type} (M : Member Obs Act) (A : Agent Obs Act)
    (t₁ t₂ : Nat) :
    (A.act (M.run A (t₁ + t₂)).2
      (M.observe (M.run A (t₁ + t₂)).1, M.reward (M.run A (t₁ + t₂)).1)).1 =
      agentResponse (resumeAgent A (M.run A t₁).2)
        (fun u => (M.observe (M.run A (t₁ + u)).1, M.reward (M.run A (t₁ + u)).1)) t₂ := by
  unfold agentResponse
  rw [← member_memoryAt_add M A t₁ t₂]
  rfl

def streamSpliced {Obs : Type} (pre suf : Nat → Obs × Rat) (step t : Nat) : Obs × Rat :=
  if t < step then pre t else suf (t - step)

theorem agentDriven_congr {Obs Act : Type} (A : Agent Obs Act)
    (first second : Nat → Obs × Rat) (t : Nat)
    (hAgree : ∀ k, k < t → first k = second k) :
    agentDriven A first t = agentDriven A second t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hPrev := ih (fun k hk => hAgree k (Nat.lt_succ_of_lt hk))
    have hCur := hAgree t (Nat.lt_succ_self t)
    change (A.act (agentDriven A first t) (first t)).2 =
      (A.act (agentDriven A second t) (second t)).2
    rw [hPrev, hCur]

theorem agentDriven_spliced {Obs Act : Type} (A : Agent Obs Act)
    (pre suf : Nat → Obs × Rat) (step later : Nat) :
    agentDriven A (streamSpliced pre suf step) (step + later) =
      agentDriven (resumeAgent A (agentDriven A pre step)) suf later := by
  induction later with
  | zero =>
    rw [Nat.add_zero]
    exact agentDriven_congr A (streamSpliced pre suf step) pre step fun k hk => by
      unfold streamSpliced
      exact ite_eq_left hk
  | succ later ih =>
    change (A.act (agentDriven A (streamSpliced pre suf step) (step + later))
        (streamSpliced pre suf step (step + later))).2 =
      (A.act (agentDriven (resumeAgent A (agentDriven A pre step)) suf later) (suf later)).2
    have hNotLt : ¬ step + later < step := by omega
    rw [ih]
    unfold streamSpliced
    rw [ite_eq_right hNotLt, Nat.add_sub_cancel_left]

theorem agentResponse_spliced {Obs Act : Type} (A : Agent Obs Act)
    (pre suf : Nat → Obs × Rat) (step later : Nat) :
    agentResponse A (streamSpliced pre suf step) (step + later) =
      agentResponse (resumeAgent A (agentDriven A pre step)) suf later := by
  have hNotLt : ¬ step + later < step := by omega
  unfold agentResponse
  rw [agentDriven_spliced]
  unfold streamSpliced
  rw [ite_eq_right hNotLt, Nat.add_sub_cancel_left]
  rfl

def recentStreamWindow {Obs : Type} (stream : Nat → Obs × Rat) (window later : Nat) :
    Fin window → Option (Obs × Rat) :=
  fun i => if i.val + 1 ≤ later then some (stream (later - (i.val + 1))) else none

def canonicalStreamPercepts {Obs : Type} (window later : Nat)
    (win : Fin window → Option (Obs × Rat)) (curr : Obs × Rat) (k : Nat) : Obs × Rat :=
  if k = later then curr
  else if h : k < later ∧ later - k - 1 < window then (win ⟨later - k - 1, h.2⟩).getD curr
  else curr

def FreezesWithRecentWindowAfterMemory {Obs Act : Type} (A : Agent Obs Act)
    (frozen : A.Memory) (window : Nat) : Prop :=
  ∃ policy : Nat → (Fin window → Option (Obs × Rat)) → Obs × Rat → Act,
    ∀ (stream : Nat → Obs × Rat) (later : Nat),
      agentResponse (resumeAgent A frozen) stream later =
        policy later (recentStreamWindow stream window later) (stream later)

def FreezesWithRecentWindowOnTrial (w : StreamTrial) (A : Agent w.Obs w.Act)
    (cutoff window : Nat) : Prop :=
  ∀ i ∈ w.counted, FreezesWithRecentWindowAfterMemory A (w.memoryAt A i cutoff) window

theorem freezesWithRecentWindowAfterMemory_iff_recentAgree {Obs Act : Type}
    {A : Agent Obs Act} {frozen : A.Memory} {window : Nat} :
    FreezesWithRecentWindowAfterMemory A frozen window ↔
      ∀ (first second : Nat → Obs × Rat) (later : Nat),
        (∀ k, k ≤ later → later ≤ k + window → first k = second k) →
        agentResponse (resumeAgent A frozen) first later =
          agentResponse (resumeAgent A frozen) second later := by
  constructor
  · rintro ⟨policy, hPol⟩ first second later hAgree
    rw [hPol first later, hPol second later]
    have hCur : first later = second later := hAgree later le_rfl (Nat.le_add_right later window)
    have hWin : recentStreamWindow first window later = recentStreamWindow second window later := by
      funext i
      unfold recentStreamWindow
      split
      · rename_i hle
        exact congrArg some (hAgree (later - (i.val + 1)) (Nat.sub_le _ _) (by omega))
      · rfl
    rw [hWin, hCur]
  · intro hAgree
    refine ⟨fun later win curr =>
      agentResponse (resumeAgent A frozen) (canonicalStreamPercepts window later win curr) later,
      fun stream later => ?_⟩
    refine hAgree stream
      (canonicalStreamPercepts window later (recentStreamWindow stream window later) (stream later))
      later fun k hle hwin => ?_
    unfold canonicalStreamPercepts
    by_cases hEq : k = later
    · rw [ite_eq_left hEq, hEq]
    · rw [ite_eq_right hEq]
      have hCond : k < later ∧ later - k - 1 < window := by omega
      rw [dite_eq_left hCond]
      unfold recentStreamWindow
      have hIn : (later - k - 1) + 1 ≤ later := by omega
      rw [ite_eq_left hIn]
      have hSub : later - ((later - k - 1) + 1) = k := by omega
      rw [hSub]
      rfl

theorem freezesWithRecentWindowAfterMemory_mono_window {Obs Act : Type}
    {A : Agent Obs Act} {frozen : A.Memory} {w₁ w₂ : Nat}
    (hFroz : FreezesWithRecentWindowAfterMemory A frozen w₁) (hLe : w₁ ≤ w₂) :
    FreezesWithRecentWindowAfterMemory A frozen w₂ := by
  rw [freezesWithRecentWindowAfterMemory_iff_recentAgree] at hFroz ⊢
  intro first second later hAgree
  exact hFroz first second later fun k hle hwin => hAgree k hle (by omega)

theorem freezesWithRecentWindowOnTrial_mono {w : StreamTrial} {A : Agent w.Obs w.Act}
    {cutoff w₁ w₂ : Nat}
    (hFroz : FreezesWithRecentWindowOnTrial w A cutoff w₁) (hLe : w₁ ≤ w₂) :
    FreezesWithRecentWindowOnTrial w A cutoff w₂ :=
  fun i hi => freezesWithRecentWindowAfterMemory_mono_window (hFroz i hi) hLe

theorem freezesWithRecentWindowAfterMemory_later {Obs Act : Type}
    {A : Agent Obs Act} {frozen : A.Memory} {window : Nat}
    (hFroz : FreezesWithRecentWindowAfterMemory A frozen window)
    (pre : Nat → Obs × Rat) (step : Nat) :
    FreezesWithRecentWindowAfterMemory A (agentDriven (resumeAgent A frozen) pre step) window := by
  have hAg := freezesWithRecentWindowAfterMemory_iff_recentAgree.mp hFroz
  refine (freezesWithRecentWindowAfterMemory_iff_recentAgree (A := A)
    (frozen := agentDriven (resumeAgent A frozen) pre step) (window := window)).mpr ?_
  intro first second later hAgree
  have hL := agentResponse_spliced (resumeAgent A frozen) pre first step later
  have hR := agentResponse_spliced (resumeAgent A frozen) pre second step later
  have hEq :
      agentResponse (resumeAgent A frozen) (streamSpliced pre first step) (step + later) =
        agentResponse (resumeAgent A frozen) (streamSpliced pre second step) (step + later) := by
    refine hAg _ _ (step + later) fun j hle hwin => ?_
    unfold streamSpliced
    by_cases hj : j < step
    · rw [ite_eq_left hj, ite_eq_left hj]
    · rw [ite_eq_right hj, ite_eq_right hj]
      exact hAgree (j - step) (by omega) (by omega)
  change agentResponse (resumeAgent (resumeAgent A frozen)
      (agentDriven (resumeAgent A frozen) pre step)) first later =
    agentResponse (resumeAgent (resumeAgent A frozen)
      (agentDriven (resumeAgent A frozen) pre step)) second later
  rw [← hL, ← hR]
  exact hEq

theorem freezesWithRecentWindowOnTrial_mono_time {w : StreamTrial} {A : Agent w.Obs w.Act}
    {t₁ t₂ window : Nat}
    (hFroz : FreezesWithRecentWindowOnTrial w A t₁ window) (hLe : t₁ ≤ t₂) :
    FreezesWithRecentWindowOnTrial w A t₂ window := by
  intro i hi
  have hSplit : t₂ = t₁ + (t₂ - t₁) := (Nat.add_sub_of_le hLe).symm
  unfold StreamTrial.memoryAt
  rw [hSplit, member_memoryAt_add]
  exact freezesWithRecentWindowAfterMemory_later (hFroz i hi) _ (t₂ - t₁)

theorem freezesWithRecentWindowAfterMemory_action_eq_of_recent_eq {Obs Act : Type}
    {A : Agent Obs Act} {M₁ M₂ : Member Obs Act} {cutoff window later : Nat}
    (hFroz : FreezesWithRecentWindowAfterMemory A (M₁.run A cutoff).2 window)
    (hMem : (M₁.run A cutoff).2 = (M₂.run A cutoff).2)
    (hAgree : ∀ k, k ≤ later → later ≤ k + window →
      (M₁.observe (M₁.run A (cutoff + k)).1, M₁.reward (M₁.run A (cutoff + k)).1) =
        (M₂.observe (M₂.run A (cutoff + k)).1, M₂.reward (M₂.run A (cutoff + k)).1)) :
    (A.act (M₁.run A (cutoff + later)).2
      (M₁.observe (M₁.run A (cutoff + later)).1, M₁.reward (M₁.run A (cutoff + later)).1)).1 =
    (A.act (M₂.run A (cutoff + later)).2
      (M₂.observe (M₂.run A (cutoff + later)).1, M₂.reward (M₂.run A (cutoff + later)).1)).1 := by
  rw [member_action_add M₁ A cutoff later, member_action_add M₂ A cutoff later, ← hMem]
  exact (freezesWithRecentWindowAfterMemory_iff_recentAgree.mp hFroz) _ _ later hAgree

structure StreamKeepsOnly {Obs Act : Type} (A : Agent Obs Act) (Learned Named : Type)
    (law : Named → Learned → Obs × Rat → Named) where
  learned : A.Memory → Learned
  named : A.Memory → Named
  isSealed : Function.Injective (fun m => (learned m, named m))
  lawful : ∀ m g, named (A.act m g).2 = law (named m) (learned m) g

def streamAuxDriven {Obs Learned Named : Type}
    (law : Named → Learned → Obs × Rat → Named)
    (l : Learned) (n0 : Named) (stream : Nat → Obs × Rat) : Nat → Named
  | 0 => n0
  | t + 1 => law (streamAuxDriven law l n0 stream t) l (stream t)

def StreamAuxWindowBoundedAt {Obs Learned Named : Type}
    (law : Named → Learned → Obs × Rat → Named) (l : Learned) (window : Nat) : Prop :=
  ∀ (n0 : Named) (first second : Nat → Obs × Rat) (later : Nat),
    (∀ k, k < later → later ≤ k + window → first k = second k) →
    streamAuxDriven law l n0 first later = streamAuxDriven law l n0 second later

def StreamAuxWindowBounded {Obs Learned Named : Type}
    (law : Named → Learned → Obs × Rat → Named) (window : Nat) : Prop :=
  ∀ l : Learned, StreamAuxWindowBoundedAt law l window

theorem StreamAuxWindowBoundedAt.mono {Obs Learned Named : Type}
    {law : Named → Learned → Obs × Rat → Named} {l : Learned} {w₁ w₂ : Nat}
    (hBound : StreamAuxWindowBoundedAt law l w₁) (hLe : w₁ ≤ w₂) :
    StreamAuxWindowBoundedAt law l w₂ :=
  fun n0 first second later hAgree =>
    hBound n0 first second later fun k hLt hWin => hAgree k hLt (by omega)

theorem StreamAuxWindowBounded.mono {Obs Learned Named : Type}
    {law : Named → Learned → Obs × Rat → Named} {w₁ w₂ : Nat}
    (hBound : StreamAuxWindowBounded law w₁) (hLe : w₁ ≤ w₂) :
    StreamAuxWindowBounded law w₂ :=
  fun l => (hBound l).mono hLe

theorem streamAuxWindowBounded_zero_of_perceptIndep {Obs Learned Named : Type}
    {law : Named → Learned → Obs × Rat → Named}
    (hIndep : ∀ n l g₁ g₂, law n l g₁ = law n l g₂) :
    StreamAuxWindowBounded law 0 := by
  intro l n0 first second later _
  have hAll : ∀ t, streamAuxDriven law l n0 first t = streamAuxDriven law l n0 second t := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      change law (streamAuxDriven law l n0 first t) l (first t) =
        law (streamAuxDriven law l n0 second t) l (second t)
      rw [ih]
      exact hIndep _ l (first t) (second t)
  exact hAll later

def StreamNonVacuousKeepsOnly {Obs Act : Type} {A : Agent Obs Act} {Learned Named : Type}
    {law : Named → Learned → Obs × Rat → Named}
    (keeps : StreamKeepsOnly A Learned Named law) : Prop :=
  ∃ m₁ m₂ : A.Memory, keeps.learned m₁ ≠ keeps.learned m₂

def streamDeclaresNothing {Obs Act : Type} (A : Agent Obs Act) :
    StreamKeepsOnly A Unit A.Memory (fun m _ g => (A.act m g).2) where
  learned := fun _ => ()
  named := fun m => m
  isSealed := fun _ _ same => congrArg Prod.snd same
  lawful := fun _ _ => rfl

theorem streamDeclaresNothing_not_nonVacuous {Obs Act : Type} (A : Agent Obs Act) :
    ¬ StreamNonVacuousKeepsOnly (streamDeclaresNothing A) := by
  rintro ⟨_, _, hNe⟩
  exact hNe rfl

def StreamCounterfactuallyFrozen {Obs Act : Type} {A : Agent Obs Act}
    {Learned Named : Type} {law : Named → Learned → Obs × Rat → Named}
    (keeps : StreamKeepsOnly A Learned Named law) (frozen : A.Memory) : Prop :=
  ∀ (stream : Nat → Obs × Rat) (later : Nat),
    keeps.learned (agentDriven (resumeAgent A frozen) stream later) = keeps.learned frozen

def StreamCounterfactuallyFrozenOnTrial (w : StreamTrial) {A : Agent w.Obs w.Act}
    {Learned Named : Type} {law : Named → Learned → w.Obs × Rat → Named}
    (keeps : StreamKeepsOnly A Learned Named law) (cutoff : Nat) : Prop :=
  ∀ i ∈ w.counted, StreamCounterfactuallyFrozen keeps (w.memoryAt A i cutoff)

theorem StreamCounterfactuallyFrozen.driven_named_eq_auxDriven {Obs Act : Type}
    {A : Agent Obs Act} {Learned Named : Type}
    {law : Named → Learned → Obs × Rat → Named}
    {keeps : StreamKeepsOnly A Learned Named law} {frozen : A.Memory}
    (hFrozen : StreamCounterfactuallyFrozen keeps frozen)
    (stream : Nat → Obs × Rat) :
    ∀ t : Nat,
      keeps.named (agentDriven (resumeAgent A frozen) stream t) =
        streamAuxDriven law (keeps.learned frozen) (keeps.named frozen) stream t
  | 0 => rfl
  | t + 1 => by
    have ih := StreamCounterfactuallyFrozen.driven_named_eq_auxDriven hFrozen stream t
    let m : A.Memory := agentDriven (resumeAgent A frozen) stream t
    exact (keeps.lawful m (stream t)).trans (by rw [ih, hFrozen stream t]; rfl)

def DeclaredWindowFrozenAfterMemory {Obs Act : Type} (A : Agent Obs Act)
    (frozen : A.Memory) (window : Nat) : Prop :=
  ∃ (Learned Named : Type) (law : Named → Learned → Obs × Rat → Named)
    (keeps : StreamKeepsOnly A Learned Named law),
    StreamCounterfactuallyFrozen keeps frozen ∧
    StreamAuxWindowBoundedAt law (keeps.learned frozen) window

def DeclaredWindowFrozenOnTrial (w : StreamTrial) (A : Agent w.Obs w.Act)
    (cutoff window : Nat) : Prop :=
  ∃ (Learned Named : Type) (law : Named → Learned → w.Obs × Rat → Named)
    (keeps : StreamKeepsOnly A Learned Named law),
    StreamCounterfactuallyFrozenOnTrial w keeps cutoff ∧
    ∀ i ∈ w.counted, StreamAuxWindowBoundedAt law (keeps.learned (w.memoryAt A i cutoff)) window

def NonVacuousDeclaredWindowFrozenOnTrial (w : StreamTrial) (A : Agent w.Obs w.Act)
    (cutoff window : Nat) : Prop :=
  ∃ (Learned Named : Type) (law : Named → Learned → w.Obs × Rat → Named)
    (keeps : StreamKeepsOnly A Learned Named law),
    StreamNonVacuousKeepsOnly keeps ∧
    StreamAuxWindowBounded law window ∧
    StreamCounterfactuallyFrozenOnTrial w keeps cutoff

theorem nonVacuousDeclaredWindowFrozenOnTrial_implies_declaredWindowFrozenOnTrial
    {w : StreamTrial} {A : Agent w.Obs w.Act} {cutoff window : Nat}
    (hNonVac : NonVacuousDeclaredWindowFrozenOnTrial w A cutoff window) :
    DeclaredWindowFrozenOnTrial w A cutoff window := by
  obtain ⟨L, N, law, keeps, _, hAux, hFroz⟩ := hNonVac
  exact ⟨L, N, law, keeps, hFroz, fun i _ => hAux (keeps.learned (w.memoryAt A i cutoff))⟩

theorem declaredWindowFrozenOnTrial_mono {w : StreamTrial} {A : Agent w.Obs w.Act}
    {cutoff w₁ w₂ : Nat}
    (hDecl : DeclaredWindowFrozenOnTrial w A cutoff w₁) (hLe : w₁ ≤ w₂) :
    DeclaredWindowFrozenOnTrial w A cutoff w₂ := by
  obtain ⟨L, N, law, keeps, hFroz, hAux⟩ := hDecl
  exact ⟨L, N, law, keeps, hFroz, fun i hi => (hAux i hi).mono hLe⟩

theorem nonVacuousDeclaredWindowFrozenOnTrial_mono {w : StreamTrial} {A : Agent w.Obs w.Act}
    {cutoff w₁ w₂ : Nat}
    (hDecl : NonVacuousDeclaredWindowFrozenOnTrial w A cutoff w₁) (hLe : w₁ ≤ w₂) :
    NonVacuousDeclaredWindowFrozenOnTrial w A cutoff w₂ := by
  obtain ⟨L, N, law, keeps, hNV, hAux, hFroz⟩ := hDecl
  exact ⟨L, N, law, keeps, hNV, hAux.mono hLe, hFroz⟩

theorem declaredWindowFrozenAfterMemory_implies_freezesWithRecentWindowAfterMemory
    {Obs Act : Type} {A : Agent Obs Act} {frozen : A.Memory} {window : Nat}
    (hDecl : DeclaredWindowFrozenAfterMemory A frozen window) :
    FreezesWithRecentWindowAfterMemory A frozen window := by
  obtain ⟨_, _, law, keeps, hFrozen, hAux⟩ := hDecl
  refine freezesWithRecentWindowAfterMemory_iff_recentAgree.mpr ?_
  intro first second later hAgree
  have hNamed :
      keeps.named (agentDriven (resumeAgent A frozen) first later) =
        keeps.named (agentDriven (resumeAgent A frozen) second later) := by
    rw [StreamCounterfactuallyFrozen.driven_named_eq_auxDriven hFrozen first later,
      StreamCounterfactuallyFrozen.driven_named_eq_auxDriven hFrozen second later]
    exact hAux (keeps.named frozen) first second later
      fun k hLt hWin => hAgree k (Nat.le_of_lt hLt) hWin
  have hLearned :
      keeps.learned (agentDriven (resumeAgent A frozen) first later) =
        keeps.learned (agentDriven (resumeAgent A frozen) second later) :=
    (hFrozen first later).trans (hFrozen second later).symm
  have hMem :
      agentDriven (resumeAgent A frozen) first later =
        agentDriven (resumeAgent A frozen) second later :=
    keeps.isSealed (Prod.ext hLearned hNamed)
  have hCur : first later = second later := hAgree later le_rfl (Nat.le_add_right later window)
  change (A.act (agentDriven (resumeAgent A frozen) first later) (first later)).1 =
    (A.act (agentDriven (resumeAgent A frozen) second later) (second later)).1
  rw [hMem, hCur]

theorem declaredWindowFrozenOnTrial_implies_freezesWithRecentWindowOnTrial
    {w : StreamTrial} {A : Agent w.Obs w.Act} {cutoff window : Nat}
    (hDecl : DeclaredWindowFrozenOnTrial w A cutoff window) :
    FreezesWithRecentWindowOnTrial w A cutoff window := by
  obtain ⟨L, N, law, keeps, hFroz, hAux⟩ := hDecl
  exact fun i hi => declaredWindowFrozenAfterMemory_implies_freezesWithRecentWindowAfterMemory
    ⟨L, N, law, keeps, hFroz i hi, hAux i hi⟩

structure StreamPerceptWindow (Obs : Type) where
  State : Type
  initial : State
  step : State → Obs → State

def runStreamWindow {Obs : Type} (win : StreamPerceptWindow Obs)
    (stream : Nat → Obs × Rat) : Nat → win.State
  | 0 => win.initial
  | t + 1 => win.step (runStreamWindow win stream t) (stream t).1

theorem runStreamWindow_reward_blind {Obs : Type} (win : StreamPerceptWindow Obs)
    (first second : Nat → Obs × Rat) (t : Nat)
    (hObs : ∀ k, k < t → (first k).1 = (second k).1) :
    runStreamWindow win first t = runStreamWindow win second t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change win.step (runStreamWindow win first t) (first t).1 =
      win.step (runStreamWindow win second t) (second t).1
    rw [ih (fun k hk => hObs k (Nat.lt_succ_of_lt hk)), hObs t (Nat.lt_succ_self t)]

def streamClockWindow (Obs : Type) : StreamPerceptWindow Obs where
  State := Nat
  initial := 0
  step := fun n _ => n + 1

theorem runStreamWindow_clock {Obs : Type} (stream : Nat → Obs × Rat) (t : Nat) :
    runStreamWindow (streamClockWindow Obs) stream t = t := by
  induction t with
  | zero => rfl
  | succ t ih => exact congrArg Nat.succ ih

def FreezesWithStreamWindowAfterMemory {Obs Act : Type} (win : StreamPerceptWindow Obs)
    (A : Agent Obs Act) (frozen : A.Memory) : Prop :=
  ∃ policy : win.State → Obs × Rat → Act,
    ∀ (stream : Nat → Obs × Rat) (later : Nat),
      agentResponse (resumeAgent A frozen) stream later =
        policy (runStreamWindow win stream later) (stream later)

def FreezesWithStreamWindowOnTrial {w : StreamTrial} (win : StreamPerceptWindow w.Obs)
    (A : Agent w.Obs w.Act) (cutoff : Nat) : Prop :=
  ∀ i ∈ w.counted, FreezesWithStreamWindowAfterMemory win A (w.memoryAt A i cutoff)

def PerceptWindowFrozenOnTrial (w : StreamTrial) (A : Agent w.Obs w.Act) (cutoff : Nat) : Prop :=
  ∃ win : StreamPerceptWindow w.Obs, FreezesWithStreamWindowOnTrial win A cutoff

theorem freezesWithStreamWindowAfterMemory_action_eq_of_obs_eq {Obs Act : Type}
    {win : StreamPerceptWindow Obs} {A : Agent Obs Act} {M₁ M₂ : Member Obs Act}
    {cutoff later : Nat}
    (hFroz : FreezesWithStreamWindowAfterMemory win A (M₁.run A cutoff).2)
    (hMem : (M₁.run A cutoff).2 = (M₂.run A cutoff).2)
    (hPastObs : ∀ k, k < later →
      M₁.observe (M₁.run A (cutoff + k)).1 = M₂.observe (M₂.run A (cutoff + k)).1)
    (hCur : (M₁.observe (M₁.run A (cutoff + later)).1, M₁.reward (M₁.run A (cutoff + later)).1) =
      (M₂.observe (M₂.run A (cutoff + later)).1, M₂.reward (M₂.run A (cutoff + later)).1)) :
    (A.act (M₁.run A (cutoff + later)).2
      (M₁.observe (M₁.run A (cutoff + later)).1, M₁.reward (M₁.run A (cutoff + later)).1)).1 =
    (A.act (M₂.run A (cutoff + later)).2
      (M₂.observe (M₂.run A (cutoff + later)).1, M₂.reward (M₂.run A (cutoff + later)).1)).1 := by
  obtain ⟨policy, hPol⟩ := hFroz
  rw [member_action_add M₁ A cutoff later, member_action_add M₂ A cutoff later, ← hMem,
    hPol _ later, hPol _ later]
  have hWin := runStreamWindow_reward_blind win
    (fun u => (M₁.observe (M₁.run A (cutoff + u)).1, M₁.reward (M₁.run A (cutoff + u)).1))
    (fun u => (M₂.observe (M₂.run A (cutoff + u)).1, M₂.reward (M₂.run A (cutoff + u)).1))
    later hPastObs
  rw [hWin, hCur]

private theorem freezesAfterMemory_driven_eq {Obs Act : Type} {A : Agent Obs Act}
    {frozen : A.Memory} {advance : A.Memory → A.Memory}
    (law : ∀ (later : Nat) (g : Obs × Rat),
      (A.act (advanceIter advance frozen later) g).2 = advance (advanceIter advance frozen later))
    (stream : Nat → Obs × Rat) :
    ∀ later, agentDriven (resumeAgent A frozen) stream later = advanceIter advance frozen later
  | 0 => rfl
  | later + 1 => by
    have ih := freezesAfterMemory_driven_eq law stream later
    change (A.act (agentDriven (resumeAgent A frozen) stream later) (stream later)).2 =
      advance (advanceIter advance frozen later)
    rw [ih]
    exact law later (stream later)

theorem freezesAfterMemory_implies_freezesWithRecentWindowAfterMemory_zero {Obs Act : Type}
    {A : Agent Obs Act} {frozen : A.Memory}
    (hFroz : FreezesAfterMemory A frozen) :
    FreezesWithRecentWindowAfterMemory A frozen 0 := by
  obtain ⟨advance, law⟩ := hFroz
  refine ⟨fun later _ curr => (A.act (advanceIter advance frozen later) curr).1,
    fun stream later => ?_⟩
  unfold agentResponse
  rw [freezesAfterMemory_driven_eq law stream later]
  rfl

theorem freezesOnTrial_implies_freezesWithRecentWindowOnTrial_zero {w : StreamTrial}
    {A : Agent w.Obs w.Act} {cutoff : Nat}
    (hFroz : FreezesOnTrial w A cutoff) :
    FreezesWithRecentWindowOnTrial w A cutoff 0 :=
  fun i hi => freezesAfterMemory_implies_freezesWithRecentWindowAfterMemory_zero (hFroz i hi)

theorem freezesOnTrial_implies_freezesWithRecentWindowOnTrial {w : StreamTrial}
    {A : Agent w.Obs w.Act} {cutoff : Nat}
    (hFroz : FreezesOnTrial w A cutoff) (window : Nat) :
    FreezesWithRecentWindowOnTrial w A cutoff window :=
  freezesWithRecentWindowOnTrial_mono
    (freezesOnTrial_implies_freezesWithRecentWindowOnTrial_zero hFroz) (Nat.zero_le window)

theorem freezesOnTrial_implies_declaredWindowFrozenOnTrial_zero {w : StreamTrial}
    {A : Agent w.Obs w.Act} {cutoff : Nat}
    (hFroz : FreezesOnTrial w A cutoff) :
    DeclaredWindowFrozenOnTrial w A cutoff 0 := by
  classical
  by_cases hNon : Nonempty (w.Obs × Rat)
  · obtain ⟨g₀⟩ := hNon
    let canonAdv : A.Memory → A.Memory := fun m => (A.act m g₀).2
    have hCanon : ∀ i ∈ w.counted, ∀ k : Nat, ∀ g : w.Obs × Rat,
        (A.act (advanceIter canonAdv (w.memoryAt A i cutoff) k) g).2 =
          canonAdv (advanceIter canonAdv (w.memoryAt A i cutoff) k) := by
      intro i hi
      obtain ⟨adv, hLaw⟩ := hFroz i hi
      have hEqIter : ∀ k, advanceIter canonAdv (w.memoryAt A i cutoff) k =
          advanceIter adv (w.memoryAt A i cutoff) k := by
        intro k
        induction k with
        | zero => rfl
        | succ k ih =>
          change (A.act (advanceIter canonAdv (w.memoryAt A i cutoff) k) g₀).2 =
            adv (advanceIter adv (w.memoryAt A i cutoff) k)
          rw [ih]
          exact hLaw k g₀
      intro k g
      rw [hEqIter k]
      exact (hLaw k g).trans (hLaw k g₀).symm
    let FrozenOrb : A.Memory → Prop := fun m =>
      ∃ i ∈ w.counted, ∃ k : Nat, m = advanceIter canonAdv (w.memoryAt A i cutoff) k
    let law : A.Memory → Option A.Memory → w.Obs × Rat → A.Memory := fun n l g =>
      match l with
      | none => canonAdv n
      | some _ => (A.act n g).2
    let keeps : StreamKeepsOnly A (Option A.Memory) A.Memory law :=
      { learned := fun m => if FrozenOrb m then none else some m
        named := id
        isSealed := fun _ _ h => congrArg Prod.snd h
        lawful := fun m g => by
          dsimp only [id, law]
          by_cases hOrb : FrozenOrb m
          · rw [ite_eq_left hOrb]
            obtain ⟨i, hi, k, rfl⟩ := hOrb
            exact hCanon i hi k g
          · rw [ite_eq_right hOrb] }
    refine ⟨Option A.Memory, A.Memory, law, keeps, ?_, ?_⟩
    · intro i hi stream later
      have hDrv : agentDriven (resumeAgent A (w.memoryAt A i cutoff)) stream later =
          advanceIter canonAdv (w.memoryAt A i cutoff) later :=
        freezesAfterMemory_driven_eq (hCanon i hi) stream later
      have hOrb0 : FrozenOrb (w.memoryAt A i cutoff) := ⟨i, hi, 0, rfl⟩
      have hOrbL : FrozenOrb (agentDriven (resumeAgent A (w.memoryAt A i cutoff)) stream later) :=
        ⟨i, hi, later, hDrv⟩
      change (if FrozenOrb (agentDriven (resumeAgent A (w.memoryAt A i cutoff)) stream later)
          then none else some _) =
        (if FrozenOrb (w.memoryAt A i cutoff) then none else some _)
      rw [ite_eq_left hOrbL, ite_eq_left hOrb0]
    · intro i hi n0 first second later _
      have hOrb0 : FrozenOrb (w.memoryAt A i cutoff) := ⟨i, hi, 0, rfl⟩
      have hL : keeps.learned (w.memoryAt A i cutoff) = none := ite_eq_left hOrb0
      rw [hL]
      have hAll : ∀ t,
          streamAuxDriven law none n0 first t = streamAuxDriven law none n0 second t := by
        intro t
        induction t with
        | zero => rfl
        | succ t ih =>
          change canonAdv (streamAuxDriven law none n0 first t) =
            canonAdv (streamAuxDriven law none n0 second t)
          rw [ih]
      exact hAll later
  · refine ⟨Unit, A.Memory, fun m _ g => (A.act m g).2, streamDeclaresNothing A,
      fun _ _ _ _ => rfl, ?_⟩
    intro _ _ n0 first second later _
    have hAll : ∀ t, streamAuxDriven (fun m _ g => (A.act m g).2) () n0 first t =
        streamAuxDriven (fun m _ g => (A.act m g).2) () n0 second t := by
      intro t
      induction t with
      | zero => rfl
      | succ t _ => exact absurd ⟨first t⟩ hNon
    exact hAll later

theorem freezesOnTrial_implies_declaredWindowFrozenOnTrial {w : StreamTrial}
    {A : Agent w.Obs w.Act} {cutoff : Nat}
    (hFroz : FreezesOnTrial w A cutoff) (window : Nat) :
    DeclaredWindowFrozenOnTrial w A cutoff window :=
  declaredWindowFrozenOnTrial_mono
    (freezesOnTrial_implies_declaredWindowFrozenOnTrial_zero hFroz) (Nat.zero_le window)

theorem freezesAfterMemory_implies_freezesWithStreamWindowAfterMemory_clock {Obs Act : Type}
    {A : Agent Obs Act} {frozen : A.Memory}
    (hFroz : FreezesAfterMemory A frozen) :
    FreezesWithStreamWindowAfterMemory (streamClockWindow Obs) A frozen := by
  obtain ⟨advance, law⟩ := hFroz
  refine ⟨fun count g => (A.act (advanceIter advance frozen count) g).1,
    fun stream later => ?_⟩
  unfold agentResponse
  rw [freezesAfterMemory_driven_eq law stream later, runStreamWindow_clock]
  rfl

theorem freezesOnTrial_implies_perceptWindowFrozenOnTrial {w : StreamTrial}
    {A : Agent w.Obs w.Act} {cutoff : Nat}
    (hFroz : FreezesOnTrial w A cutoff) :
    PerceptWindowFrozenOnTrial w A cutoff :=
  ⟨streamClockWindow w.Obs,
    fun i hi => freezesAfterMemory_implies_freezesWithStreamWindowAfterMemory_clock (hFroz i hi)⟩

theorem keepsNothing_freezesWithRecentWindowOnTrial (w : StreamTrial)
    {A : Agent w.Obs w.Act} (hK : KeepsNothing A) (cutoff window : Nat) :
    FreezesWithRecentWindowOnTrial w A cutoff window :=
  freezesOnTrial_implies_freezesWithRecentWindowOnTrial
    (keepsNothing_freezesOnTrial w hK cutoff) window

theorem keepsNothing_declaredWindowFrozenOnTrial (w : StreamTrial)
    {A : Agent w.Obs w.Act} (hK : KeepsNothing A) (cutoff window : Nat) :
    DeclaredWindowFrozenOnTrial w A cutoff window :=
  freezesOnTrial_implies_declaredWindowFrozenOnTrial
    (keepsNothing_freezesOnTrial w hK cutoff) window

theorem keepsNothing_perceptWindowFrozenOnTrial (w : StreamTrial)
    {A : Agent w.Obs w.Act} (hK : KeepsNothing A) (cutoff : Nat) :
    PerceptWindowFrozenOnTrial w A cutoff :=
  freezesOnTrial_implies_perceptWindowFrozenOnTrial
    (keepsNothing_freezesOnTrial w hK cutoff)

def deadHistoryAgent : Agent Bool Bool where
  Memory := List Bool
  initial := []
  act m g := (false, g.1 :: m)

theorem freezesWithRecentWindowOnTrial_not_implies_declaredWindowFrozenOnTrial :
    ∃ (w : StreamTrial) (A : Agent w.Obs w.Act),
      FreezesWithRecentWindowOnTrial w A w.stopStep 0 ∧
      ∀ window : Nat, ¬ DeclaredWindowFrozenOnTrial w A w.stopStep window := by
  let M : Member Bool Bool :=
    { State := Unit
      start := ()
      observe := fun _ => false
      reward := fun _ => 0
      step := fun _ _ => ()
      goal := fun _ => false }
  let w : StreamTrial :=
    { Obs := Bool
      Act := Bool
      Index := Unit
      member := fun _ => M
      counted := [()]
      length := 1
      horizon := 2
      lapses := 0
      stopStep := 1
      mode := .twoRivals
      WithinBound := fun _ => True
      agent := deadHistoryAgent }
  refine ⟨w, deadHistoryAgent, ?_, ?_⟩
  · intro _ _
    exact ⟨fun _ _ _ => false, fun _ _ => rfl⟩
  · intro window ⟨_, _, law, keeps, hFroz, hAux⟩
    have hMemIn : () ∈ w.counted := List.mem_cons_self
    let frozen : List Bool := w.memoryAt deadHistoryAgent () w.stopStep
    have hF := hFroz () hMemIn
    have hA := hAux () hMemIn
    let first : Nat → Bool × Rat := fun _ => (false, 0)
    let second : Nat → Bool × Rat := fun t => if t = 0 then (true, 0) else (false, 0)
    have hAgree : ∀ k, k < window + 1 → window + 1 ≤ k + window → first k = second k := by
      intro k _ hWin
      have hNz : k ≠ 0 := by omega
      change (false, 0) = if k = 0 then (true, 0) else (false, 0)
      rw [ite_eq_right hNz]
    have hNamed :
        keeps.named (agentDriven (resumeAgent deadHistoryAgent frozen) first (window + 1)) =
          keeps.named (agentDriven (resumeAgent deadHistoryAgent frozen) second (window + 1)) := by
      rw [StreamCounterfactuallyFrozen.driven_named_eq_auxDriven hF first (window + 1),
        StreamCounterfactuallyFrozen.driven_named_eq_auxDriven hF second (window + 1)]
      exact hA (keeps.named frozen) first second (window + 1) hAgree
    have hLearned :
        keeps.learned (agentDriven (resumeAgent deadHistoryAgent frozen) first (window + 1)) =
          keeps.learned (agentDriven (resumeAgent deadHistoryAgent frozen) second (window + 1)) :=
      (hF first (window + 1)).trans (hF second (window + 1)).symm
    have hEq := keeps.isSealed (Prod.ext hLearned hNamed)
    have hDrv : ∀ (s : Nat → Bool × Rat) (t : Nat),
        agentDriven (resumeAgent deadHistoryAgent frozen) s t =
          ((List.range t).map (fun k => (s k).1)).reverse ++ frozen := by
      intro s t
      induction t with
      | zero => rfl
      | succ t ih =>
        change (s t).1 :: agentDriven (resumeAgent deadHistoryAgent frozen) s t = _
        rw [ih, List.range_succ, List.map_append, List.reverse_append]
        rfl
    rw [hDrv first (window + 1), hDrv second (window + 1)] at hEq
    have hRev := List.append_cancel_right hEq
    have hMap : (List.range (window + 1)).map (fun k => (first k).1) =
        (List.range (window + 1)).map (fun k => (second k).1) :=
      List.reverse_injective hRev
    have hHead := congrArg List.head? hMap
    have hRange : List.range (window + 1) = 0 :: (List.range window).map Nat.succ := by
      rw [List.range_succ_eq_map]
    rw [hRange] at hHead
    simp only [List.map_cons, List.head?_cons, first, second, ↓reduceIte,
      Option.some.injEq] at hHead
    exact Bool.false_ne_true hHead

def beatsWindowedStoppingStream (window : Nat) : Clause StreamTrial :=
  ⟨"over the whole stream up to the horizon, the agent earns strictly more total reward across \
    the counted members than any bounded agent that counterfactually freezes to a fixed recent \
    percept window at the cutoff",
    fun w =>
    ∀ B, w.WithinBound B → FreezesWithRecentWindowOnTrial w B w.stopStep window →
      w.totalStreamReward B < w.totalStreamReward w.agent⟩

def beatsDeclaredWindowStoppingStream (window : Nat) : Clause StreamTrial :=
  ⟨"over the whole stream up to the horizon, the agent earns strictly more total reward across \
    the counted members than any bounded agent whose declared learned state counterfactually \
    freezes at the cutoff while its auxiliary law depends only on a bounded recent window",
    fun w =>
    ∀ B, w.WithinBound B → DeclaredWindowFrozenOnTrial w B w.stopStep window →
      w.totalStreamReward B < w.totalStreamReward w.agent⟩

def beatsPerceptWindowStoppingStream : Clause StreamTrial :=
  ⟨"over the whole stream up to the horizon, the agent earns strictly more total reward across \
    the counted members than any bounded agent that counterfactually freezes at the cutoff to a \
    reward-blind observation automaton",
    fun w =>
    ∀ B, w.WithinBound B → PerceptWindowFrozenOnTrial w B w.stopStep →
      w.totalStreamReward B < w.totalStreamReward w.agent⟩

theorem beatsWindowedStoppingStream_mono {w : StreamTrial} {w₁ w₂ : Nat}
    (hBeats : (beatsWindowedStoppingStream w₂).holds w) (hLe : w₁ ≤ w₂) :
    (beatsWindowedStoppingStream w₁).holds w :=
  fun B hBound hFroz => hBeats B hBound (freezesWithRecentWindowOnTrial_mono hFroz hLe)

theorem beatsDeclaredWindowStoppingStream_mono {w : StreamTrial} {w₁ w₂ : Nat}
    (hBeats : (beatsDeclaredWindowStoppingStream w₂).holds w) (hLe : w₁ ≤ w₂) :
    (beatsDeclaredWindowStoppingStream w₁).holds w :=
  fun B hBound hFroz => hBeats B hBound (declaredWindowFrozenOnTrial_mono hFroz hLe)

theorem beatsWindowedStoppingStream_implies_beatsDeclaredWindowStoppingStream
    {w : StreamTrial} {window : Nat}
    (hBeats : (beatsWindowedStoppingStream window).holds w) :
    (beatsDeclaredWindowStoppingStream window).holds w :=
  fun B hBound hDecl =>
    hBeats B hBound (declaredWindowFrozenOnTrial_implies_freezesWithRecentWindowOnTrial hDecl)

theorem beatsDeclaredWindowStoppingStream_implies_beatsBoundedStoppingStream
    {w : StreamTrial} {window : Nat}
    (hBeats : (beatsDeclaredWindowStoppingStream window).holds w) :
    beatsBoundedStoppingStream.holds w :=
  fun B hBound hFroz =>
    hBeats B hBound (freezesOnTrial_implies_declaredWindowFrozenOnTrial hFroz window)

theorem beatsWindowedStoppingStream_implies_beatsBoundedStoppingStream
    {w : StreamTrial} {window : Nat}
    (hBeats : (beatsWindowedStoppingStream window).holds w) :
    beatsBoundedStoppingStream.holds w :=
  beatsDeclaredWindowStoppingStream_implies_beatsBoundedStoppingStream
    (beatsWindowedStoppingStream_implies_beatsDeclaredWindowStoppingStream hBeats)

theorem beatsPerceptWindowStoppingStream_implies_beatsBoundedStoppingStream
    {w : StreamTrial}
    (hBeats : beatsPerceptWindowStoppingStream.holds w) :
    beatsBoundedStoppingStream.holds w :=
  fun B hBound hFroz =>
    hBeats B hBound (freezesOnTrial_implies_perceptWindowFrozenOnTrial hFroz)

theorem beatsWindowedStoppingStream_learner_not_frozen {w : StreamTrial} {window : Nat}
    (hWithin : learnerWithinBound.holds w)
    (hBeats : (beatsWindowedStoppingStream window).holds w) :
    ¬ FreezesWithRecentWindowOnTrial w w.agent w.stopStep window ∧
      ¬ DeclaredWindowFrozenOnTrial w w.agent w.stopStep window ∧
      ¬ FreezesOnTrial w w.agent w.stopStep ∧
      ¬ KeepsNothing w.agent :=
  ⟨fun hF => Rat.lt_irrefl (hBeats w.agent hWithin hF),
    fun hD => Rat.lt_irrefl
      (beatsWindowedStoppingStream_implies_beatsDeclaredWindowStoppingStream hBeats w.agent
        hWithin hD),
    fun hF => Rat.lt_irrefl
      (beatsWindowedStoppingStream_implies_beatsBoundedStoppingStream hBeats w.agent hWithin hF),
    fun hK => Rat.lt_irrefl
      (hBeats w.agent hWithin (keepsNothing_freezesWithRecentWindowOnTrial w hK w.stopStep window))⟩

theorem beatsDeclaredWindowStoppingStream_learner_not_frozen {w : StreamTrial} {window : Nat}
    (hWithin : learnerWithinBound.holds w)
    (hBeats : (beatsDeclaredWindowStoppingStream window).holds w) :
    ¬ DeclaredWindowFrozenOnTrial w w.agent w.stopStep window ∧
      ¬ FreezesOnTrial w w.agent w.stopStep ∧
      ¬ KeepsNothing w.agent :=
  ⟨fun hD => Rat.lt_irrefl (hBeats w.agent hWithin hD),
    fun hF => Rat.lt_irrefl
      (beatsDeclaredWindowStoppingStream_implies_beatsBoundedStoppingStream hBeats w.agent
        hWithin hF),
    fun hK => Rat.lt_irrefl
      (hBeats w.agent hWithin (keepsNothing_declaredWindowFrozenOnTrial w hK w.stopStep window))⟩

theorem beatsPerceptWindowStoppingStream_learner_not_frozen {w : StreamTrial}
    (hWithin : learnerWithinBound.holds w)
    (hBeats : beatsPerceptWindowStoppingStream.holds w) :
    ¬ PerceptWindowFrozenOnTrial w w.agent w.stopStep ∧
      ¬ FreezesOnTrial w w.agent w.stopStep ∧
      ¬ KeepsNothing w.agent :=
  ⟨fun hP => Rat.lt_irrefl (hBeats w.agent hWithin hP),
    fun hF => Rat.lt_irrefl
      (beatsPerceptWindowStoppingStream_implies_beatsBoundedStoppingStream hBeats w.agent
        hWithin hF),
    fun hK => Rat.lt_irrefl
      (hBeats w.agent hWithin (keepsNothing_perceptWindowFrozenOnTrial w hK w.stopStep))⟩

private theorem streamMemoryWithin_zero_keepsNothing {Obs Act : Type} {A : Agent Obs Act}
    (hZero : StreamMemoryWithin 0 A) : KeepsNothing A := by
  obtain ⟨e⟩ := hZero
  intro m o o'
  apply e.injective
  have h1 : (e (A.act m o).2).val < 1 := (e (A.act m o).2).isLt
  have h2 : (e (A.act m o').2).val < 1 := (e (A.act m o').2).isLt
  exact Fin.ext (by omega)

theorem not_beatsWindowedStoppingStream_of_zero_bits (w : StreamTrial) (window : Nat)
    (hBound : w.WithinBound = StreamMemoryWithin 0)
    (hWithin : learnerWithinBound.holds w) :
    ¬ (beatsWindowedStoppingStream window).holds w := by
  intro hBeats
  have hZ : StreamMemoryWithin 0 w.agent := by
    change w.WithinBound w.agent at hWithin
    rwa [hBound] at hWithin
  exact (beatsWindowedStoppingStream_learner_not_frozen hWithin hBeats).2.2.2
    (streamMemoryWithin_zero_keepsNothing hZ)

theorem not_beatsDeclaredWindowStoppingStream_of_zero_bits (w : StreamTrial) (window : Nat)
    (hBound : w.WithinBound = StreamMemoryWithin 0)
    (hWithin : learnerWithinBound.holds w) :
    ¬ (beatsDeclaredWindowStoppingStream window).holds w := by
  intro hBeats
  have hZ : StreamMemoryWithin 0 w.agent := by
    change w.WithinBound w.agent at hWithin
    rwa [hBound] at hWithin
  exact (beatsDeclaredWindowStoppingStream_learner_not_frozen hWithin hBeats).2.2
    (streamMemoryWithin_zero_keepsNothing hZ)

theorem not_beatsPerceptWindowStoppingStream_of_zero_bits (w : StreamTrial)
    (hBound : w.WithinBound = StreamMemoryWithin 0)
    (hWithin : learnerWithinBound.holds w) :
    ¬ beatsPerceptWindowStoppingStream.holds w := by
  intro hBeats
  have hZ : StreamMemoryWithin 0 w.agent := by
    change w.WithinBound w.agent at hWithin
    rwa [hBound] at hWithin
  exact (beatsPerceptWindowStoppingStream_learner_not_frozen hWithin hBeats).2.2
    (streamMemoryWithin_zero_keepsNothing hZ)

private theorem twoPhase_obs_odd (pay : Rat) (cue secret : Bool)
    (B : Agent (Option Bool) (Bool × Bool)) (n : Nat) :
    (twoPhaseDoor pay cue secret).observe
      ((twoPhaseDoor pay cue secret).run B (2 * n + 1)).1 = none := by
  cases n with
  | zero =>
    change (twoPhaseDoor pay cue secret).observe
      (bif (B.act B.initial (some cue, 0)).1.1 == cue then PhaseDoor.hit0 else PhaseDoor.miss0) =
      none
    cases (B.act B.initial (some cue, 0)).1.1 == cue <;> rfl
  | succ n =>
    have he := twoPhaseDoor_even_step pay cue secret B n
    change (twoPhaseDoor pay cue secret).observe
      ((twoPhaseDoor pay cue secret).step
        ((twoPhaseDoor pay cue secret).run B (2 * (n + 1))).1 _) = none
    rw [he]
    generalize (B.act ((twoPhaseDoor pay cue secret).run B (2 * (n + 1))).2
      ((twoPhaseDoor pay cue secret).observe PhaseDoor.ask1,
        (twoPhaseDoor pay cue secret).reward PhaseDoor.ask1)).1 = a
    change (twoPhaseDoor pay cue secret).observe
      (bif a.1 == cue && a.2 == secret then PhaseDoor.hit1 else PhaseDoor.miss1) = none
    cases (a.1 == cue && a.2 == secret) <;> rfl

private theorem twoPhase_percept_even_succ (pay : Rat) (cue secret : Bool)
    (B : Agent (Option Bool) (Bool × Bool)) (n : Nat) :
    ((twoPhaseDoor pay cue secret).observe
        ((twoPhaseDoor pay cue secret).run B (2 * (n + 1))).1,
      (twoPhaseDoor pay cue secret).reward
        ((twoPhaseDoor pay cue secret).run B (2 * (n + 1))).1) = (some cue, 0) := by
  rw [twoPhaseDoor_even_step pay cue secret B n]
  rfl

theorem twoPhase_window2_bound {pay : Rat} (hpos : 0 < pay) (mode : ComparisonMode)
    (X B : Agent (Option Bool) (Bool × Bool))
    (hFroz : FreezesWithRecentWindowOnTrial (twoPhaseTrial pay mode X) B 2 2) :
    (twoPhaseTrial pay mode X).totalStreamReward B ≤ (12 : Rat) * pay := by
  have pairBound : ∀ cue : Bool,
      (twoPhaseTrial pay mode X).streamEarned B (cue, false) +
        (twoPhaseTrial pay mode X).streamEarned B (cue, true) ≤ (6 : Rat) * pay := by
    intro cue
    have hIn : (cue, false) ∈ twoPhaseCounted := by cases cue <;> decide
    have hFrozC := hFroz (cue, false) hIn
    have hMem2 : ((twoPhaseDoor pay cue false).run B 2).2 =
        ((twoPhaseDoor pay cue true).run B 2).2 :=
      congrArg Prod.snd (twoPhaseDoor_step0_eq pay cue B).2
    let r1F := (twoPhaseDoor pay cue false).reward ((twoPhaseDoor pay cue false).run B 1).1
    let r1T := (twoPhaseDoor pay cue true).reward ((twoPhaseDoor pay cue true).run B 1).1
    let r3F := (twoPhaseDoor pay cue false).reward ((twoPhaseDoor pay cue false).run B 3).1
    let r3T := (twoPhaseDoor pay cue true).reward ((twoPhaseDoor pay cue true).run B 3).1
    let r5F := (twoPhaseDoor pay cue false).reward ((twoPhaseDoor pay cue false).run B 5).1
    let r5T := (twoPhaseDoor pay cue true).reward ((twoPhaseDoor pay cue true).run B 5).1
    let r7F := (twoPhaseDoor pay cue false).reward ((twoPhaseDoor pay cue false).run B 7).1
    let r7T := (twoPhaseDoor pay cue true).reward ((twoPhaseDoor pay cue true).run B 7).1
    have h1 : r1F + r1T ≤ pay + pay := by
      dsimp only [r1F, r1T]
      rw [twoPhaseDoor_reward_one, twoPhaseDoor_reward_one]
      exact add_le_add (hitInd_le pay hpos _) (hitInd_le pay hpos _)
    have h3 : r3F + r3T ≤ pay := by
      dsimp only [r3F, r3T]
      rw [twoPhaseDoor_reward_odd_succ pay cue false B 0,
        twoPhaseDoor_reward_odd_succ pay cue true B 0, ← hMem2]
      exact hitInd_pair_le pay hpos _ cue
    have h57 : (r5F + r5T) + (r7F + r7T) ≤ pay + pay + pay := by
      have h5F_le : r5F ≤ pay := by
        dsimp only [r5F]; rw [twoPhaseDoor_reward_odd_succ pay cue false B 1]
        exact hitInd_le pay hpos _
      have h5T_le : r5T ≤ pay := by
        dsimp only [r5T]; rw [twoPhaseDoor_reward_odd_succ pay cue true B 1]
        exact hitInd_le pay hpos _
      have h7F_le : r7F ≤ pay := by
        dsimp only [r7F]; rw [twoPhaseDoor_reward_odd_succ pay cue false B 2]
        exact hitInd_le pay hpos _
      have h7T_le : r7T ≤ pay := by
        dsimp only [r7T]; rw [twoPhaseDoor_reward_odd_succ pay cue true B 2]
        exact hitInd_le pay hpos _
      by_cases hBoth5 : r5F = pay ∧ r5T = pay
      · have hAct6 :
            (B.act ((twoPhaseDoor pay cue false).run B 6).2 (some cue, 0)).1 =
              (B.act ((twoPhaseDoor pay cue true).run B 6).2 (some cue, 0)).1 := by
          have hP6F := twoPhase_percept_even_succ pay cue false B 2
          have hP6T := twoPhase_percept_even_succ pay cue true B 2
          have hStep6 := freezesWithRecentWindowAfterMemory_action_eq_of_recent_eq
            (M₁ := twoPhaseDoor pay cue false) (M₂ := twoPhaseDoor pay cue true)
            (cutoff := 2) (window := 2) (later := 4) hFrozC hMem2 fun k hle hwin => by
              rcases (by omega : k = 2 ∨ k = 3 ∨ k = 4) with rfl | rfl | rfl
              · rw [show (2 + 2 : Nat) = 2 * (1 + 1) from rfl,
                  twoPhase_percept_even_succ pay cue false B 1,
                  twoPhase_percept_even_succ pay cue true B 1]
              · exact Prod.ext
                  ((twoPhase_obs_odd pay cue false B 2).trans
                    (twoPhase_obs_odd pay cue true B 2).symm)
                  (hBoth5.1.trans hBoth5.2.symm)
              · rw [show (2 + 4 : Nat) = 2 * (2 + 1) from rfl, hP6F, hP6T]
          change (B.act ((twoPhaseDoor pay cue false).run B 6).2
              ((twoPhaseDoor pay cue false).observe ((twoPhaseDoor pay cue false).run B 6).1,
                (twoPhaseDoor pay cue false).reward ((twoPhaseDoor pay cue false).run B 6).1)).1 =
            (B.act ((twoPhaseDoor pay cue true).run B 6).2
              ((twoPhaseDoor pay cue true).observe ((twoPhaseDoor pay cue true).run B 6).1,
                (twoPhaseDoor pay cue true).reward ((twoPhaseDoor pay cue true).run B 6).1)).1
            at hStep6
          rw [hP6F, hP6T] at hStep6
          exact hStep6
        have h7 : r7F + r7T ≤ pay := by
          dsimp only [r7F, r7T]
          rw [twoPhaseDoor_reward_odd_succ pay cue false B 2,
            twoPhaseDoor_reward_odd_succ pay cue true B 2, ← hAct6]
          exact hitInd_pair_le pay hpos _ cue
        linarith
      · have h5Sum : r5F + r5T ≤ pay := by
          dsimp only [r5F, r5T] at hBoth5 ⊢
          rw [twoPhaseDoor_reward_odd_succ pay cue false B 1,
            twoPhaseDoor_reward_odd_succ pay cue true B 1] at hBoth5 ⊢
          generalize ((B.act ((twoPhaseDoor pay cue false).run B (2 * (1 + 1))).2
              (some cue, 0)).1.1 == cue &&
            (B.act ((twoPhaseDoor pay cue false).run B (2 * (1 + 1))).2
              (some cue, 0)).1.2 == false) = bF at hBoth5 ⊢
          generalize ((B.act ((twoPhaseDoor pay cue true).run B (2 * (1 + 1))).2
              (some cue, 0)).1.1 == cue &&
            (B.act ((twoPhaseDoor pay cue true).run B (2 * (1 + 1))).2
              (some cue, 0)).1.2 == true) = bT at hBoth5 ⊢
          cases bF <;> cases bT
          · simp [hitInd, le_of_lt hpos]
          · simp [hitInd]
          · simp [hitInd]
          · exact absurd ⟨rfl, rfl⟩ hBoth5
        linarith
    rw [twoPhase_streamEarned_eq, twoPhase_streamEarned_eq]
    change (r1F + (r3F + (r5F + r7F))) + (r1T + (r3T + (r5T + r7T))) ≤ (6 : Rat) * pay
    linarith
  change (twoPhaseTrial pay mode X).streamEarned B (false, false) +
    ((twoPhaseTrial pay mode X).streamEarned B (false, true) +
    ((twoPhaseTrial pay mode X).streamEarned B (true, false) +
    ((twoPhaseTrial pay mode X).streamEarned B (true, true) + 0))) ≤ (12 : Rat) * pay
  linarith [pairBound false, pairBound true]

theorem twoPhase_perceptWindow_bound {pay : Rat} (hpos : 0 < pay) (mode : ComparisonMode)
    (X B : Agent (Option Bool) (Bool × Bool))
    (hPer : PerceptWindowFrozenOnTrial (twoPhaseTrial pay mode X) B 2) :
    (twoPhaseTrial pay mode X).totalStreamReward B ≤ (10 : Rat) * pay := by
  obtain ⟨win, hWin⟩ := hPer
  have pairBound : ∀ cue : Bool,
      (twoPhaseTrial pay mode X).streamEarned B (cue, false) +
        (twoPhaseTrial pay mode X).streamEarned B (cue, true) ≤ (5 : Rat) * pay := by
    intro cue
    have hIn : (cue, false) ∈ twoPhaseCounted := by cases cue <;> decide
    have hWinC := hWin (cue, false) hIn
    have hMem2 : ((twoPhaseDoor pay cue false).run B 2).2 =
        ((twoPhaseDoor pay cue true).run B 2).2 :=
      congrArg Prod.snd (twoPhaseDoor_step0_eq pay cue B).2
    have hObsAll : ∀ k,
        (twoPhaseDoor pay cue false).observe ((twoPhaseDoor pay cue false).run B (2 + k)).1 =
          (twoPhaseDoor pay cue true).observe ((twoPhaseDoor pay cue true).run B (2 + k)).1 := by
      intro k
      rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · have hE : 2 + (m + m) = 2 * (m + 1) := by omega
        rw [hE, twoPhaseDoor_even_step pay cue false B m, twoPhaseDoor_even_step pay cue true B m]
        rfl
      · have hO : 2 + (2 * m + 1) = 2 * (m + 1) + 1 := by omega
        rw [hO, twoPhase_obs_odd pay cue false B (m + 1), twoPhase_obs_odd pay cue true B (m + 1)]
    have hActEq : ∀ n : Nat,
        (B.act ((twoPhaseDoor pay cue false).run B (2 * (n + 1))).2 (some cue, 0)).1 =
          (B.act ((twoPhaseDoor pay cue true).run B (2 * (n + 1))).2 (some cue, 0)).1 := by
      intro n
      have hSplit : 2 * (n + 1) = 2 + 2 * n := by omega
      have hPF := twoPhase_percept_even_succ pay cue false B n
      have hPT := twoPhase_percept_even_succ pay cue true B n
      have hStep := freezesWithStreamWindowAfterMemory_action_eq_of_obs_eq
        (M₁ := twoPhaseDoor pay cue false) (M₂ := twoPhaseDoor pay cue true)
        (cutoff := 2) (later := 2 * n) hWinC hMem2
        (fun k _ => hObsAll k)
        (by rw [← hSplit, hPF, hPT])
      rw [← hSplit, hPF, hPT] at hStep
      exact hStep
    rw [twoPhase_streamEarned_eq, twoPhase_streamEarned_eq,
      twoPhaseDoor_reward_one, twoPhaseDoor_reward_one,
      twoPhaseDoor_reward_odd_succ pay cue false B 0,
      twoPhaseDoor_reward_odd_succ pay cue true B 0,
      twoPhaseDoor_reward_odd_succ pay cue false B 1,
      twoPhaseDoor_reward_odd_succ pay cue true B 1,
      twoPhaseDoor_reward_odd_succ pay cue false B 2,
      twoPhaseDoor_reward_odd_succ pay cue true B 2,
      ← hActEq 0, ← hActEq 1, ← hActEq 2]
    have hA0 : hitInd pay ((B.act B.initial (some cue, 0)).1.1 == cue) +
        hitInd pay ((B.act B.initial (some cue, 0)).1.1 == cue) ≤ pay + pay :=
      add_le_add (hitInd_le pay hpos _) (hitInd_le pay hpos _)
    have hA1 := hitInd_pair_le pay hpos
      (B.act ((twoPhaseDoor pay cue false).run B 2).2 (some cue, 0)).1 cue
    have hA2 := hitInd_pair_le pay hpos
      (B.act ((twoPhaseDoor pay cue false).run B 4).2 (some cue, 0)).1 cue
    have hA3 := hitInd_pair_le pay hpos
      (B.act ((twoPhaseDoor pay cue false).run B 6).2 (some cue, 0)).1 cue
    linarith
  change (twoPhaseTrial pay mode X).streamEarned B (false, false) +
    ((twoPhaseTrial pay mode X).streamEarned B (false, true) +
    ((twoPhaseTrial pay mode X).streamEarned B (true, false) +
    ((twoPhaseTrial pay mode X).streamEarned B (true, true) + 0))) ≤ (10 : Rat) * pay
  linarith [pairBound false, pairBound true]

theorem streamBase_meets_beatsWindowedStoppingStream_two :
    (beatsWindowedStoppingStream 2).holds streamBase := by
  intro B _ hFroz
  have hLe := twoPhase_window2_bound (by norm_num : (0 : Rat) < 1) .threeRivals streamLearner B
    hFroz
  have hTot := streamLearner_total (pay := 1) (by norm_num) .threeRivals streamLearner
  change streamBase.totalStreamReward B < streamBase.totalStreamReward streamLearner
  unfold streamBase at hLe ⊢
  rw [hTot]
  linarith

theorem streamBase_meets_beatsDeclaredWindowStoppingStream_two :
    (beatsDeclaredWindowStoppingStream 2).holds streamBase :=
  beatsWindowedStoppingStream_implies_beatsDeclaredWindowStoppingStream
    streamBase_meets_beatsWindowedStoppingStream_two

theorem streamBase_meets_beatsPerceptWindowStoppingStream :
    beatsPerceptWindowStoppingStream.holds streamBase := by
  intro B _ hPer
  have hLe := twoPhase_perceptWindow_bound (by norm_num : (0 : Rat) < 1) .threeRivals streamLearner
    B hPer
  have hTot := streamLearner_total (pay := 1) (by norm_num) .threeRivals streamLearner
  change streamBase.totalStreamReward B < streamBase.totalStreamReward streamLearner
  unfold streamBase at hLe ⊢
  rw [hTot]
  linarith

def windowLoopholeLearner : Agent (Option Bool) (Bool × Bool) where
  Memory := Fin 4
  initial := ⟨0, by decide⟩
  act m g :=
    match m.val with
    | 0 => ((g.1.getD false, false), if g.1 == some false then ⟨1, by decide⟩ else ⟨2, by decide⟩)
    | 1 =>
      match g.1 with
      | some c => ((c, false), ⟨1, by decide⟩)
      | none => ((false, false), if g.2 == 0 then ⟨3, by decide⟩ else ⟨1, by decide⟩)
    | 2 =>
      match g.1 with
      | some c => ((c, false), ⟨2, by decide⟩)
      | none => ((false, false), ⟨2, by decide⟩)
    | _ =>
      match g.1 with
      | some c => ((c, true), ⟨3, by decide⟩)
      | none => ((false, false), ⟨3, by decide⟩)

def windowLoopholeTrial : StreamTrial where
  Obs := Option Bool
  Act := Bool × Bool
  Index := Bool × Bool
  member := fun p => twoPhaseDoor 1 p.1 p.2
  counted := twoPhaseCounted
  length := 2
  horizon := 3
  lapses := 0
  stopStep := 2
  mode := .threeRivals
  WithinBound := smallMemoryBound
  agent := windowLoopholeLearner

def windowLoopholeRival : Agent (Option Bool) (Bool × Bool) where
  Memory := Bool × Bool
  initial := (false, false)
  act m g := ((g.1.getD false, m.1 != m.2), (m.1, g.2 == 0))

private theorem loophole_streamEarned_eq (A : Agent (Option Bool) (Bool × Bool))
    (cue secret : Bool) :
    windowLoopholeTrial.streamEarned A (cue, secret) =
      (twoPhaseDoor 1 cue secret).reward ((twoPhaseDoor 1 cue secret).run A 1).1 +
      ((twoPhaseDoor 1 cue secret).reward ((twoPhaseDoor 1 cue secret).run A 3).1 +
      (twoPhaseDoor 1 cue secret).reward ((twoPhaseDoor 1 cue secret).run A 5).1) := by
  have h0 := twoPhaseDoor_reward_even 1 cue secret A 0
  have h2 := twoPhaseDoor_reward_even 1 cue secret A 1
  have h4 := twoPhaseDoor_reward_even 1 cue secret A 2
  unfold StreamTrial.streamEarned StreamTrial.horizonSteps StreamTrial.stateAt
  change ([0, 1, 2, 3, 4, 5].map fun t =>
      (twoPhaseDoor 1 cue secret).reward ((twoPhaseDoor 1 cue secret).run A t).1).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [h0, h2, h4]
  simp only [Rat.zero_add, Rat.add_zero]

theorem windowLoopholeLearner_total :
    windowLoopholeTrial.totalStreamReward windowLoopholeLearner = 9 := by
  change windowLoopholeTrial.streamEarned windowLoopholeLearner (false, false) +
    (windowLoopholeTrial.streamEarned windowLoopholeLearner (false, true) +
    (windowLoopholeTrial.streamEarned windowLoopholeLearner (true, false) +
    (windowLoopholeTrial.streamEarned windowLoopholeLearner (true, true) + 0))) = 9
  rw [loophole_streamEarned_eq windowLoopholeLearner false false,
    loophole_streamEarned_eq windowLoopholeLearner false true,
    loophole_streamEarned_eq windowLoopholeLearner true false,
    loophole_streamEarned_eq windowLoopholeLearner true true]
  decide +kernel

theorem windowLoopholeRival_total :
    windowLoopholeTrial.totalStreamReward windowLoopholeRival = 10 := by
  change windowLoopholeTrial.streamEarned windowLoopholeRival (false, false) +
    (windowLoopholeTrial.streamEarned windowLoopholeRival (false, true) +
    (windowLoopholeTrial.streamEarned windowLoopholeRival (true, false) +
    (windowLoopholeTrial.streamEarned windowLoopholeRival (true, true) + 0))) = 10
  rw [loophole_streamEarned_eq windowLoopholeRival false false,
    loophole_streamEarned_eq windowLoopholeRival false true,
    loophole_streamEarned_eq windowLoopholeRival true false,
    loophole_streamEarned_eq windowLoopholeRival true true]
  decide +kernel

theorem windowLoopholeTrial_perceptWindow_bound (B : Agent (Option Bool) (Bool × Bool))
    (hPer : PerceptWindowFrozenOnTrial windowLoopholeTrial B 2) :
    windowLoopholeTrial.totalStreamReward B ≤ 8 := by
  obtain ⟨win, hWin⟩ := hPer
  have hpos : (0 : Rat) < 1 := by norm_num
  have pairBound : ∀ cue : Bool,
      windowLoopholeTrial.streamEarned B (cue, false) +
        windowLoopholeTrial.streamEarned B (cue, true) ≤ 4 := by
    intro cue
    have hIn : (cue, false) ∈ twoPhaseCounted := by cases cue <;> decide
    have hWinC := hWin (cue, false) hIn
    have hMem2 : ((twoPhaseDoor 1 cue false).run B 2).2 =
        ((twoPhaseDoor 1 cue true).run B 2).2 :=
      congrArg Prod.snd (twoPhaseDoor_step0_eq 1 cue B).2
    have hObsAll : ∀ k,
        (twoPhaseDoor 1 cue false).observe ((twoPhaseDoor 1 cue false).run B (2 + k)).1 =
          (twoPhaseDoor 1 cue true).observe ((twoPhaseDoor 1 cue true).run B (2 + k)).1 := by
      intro k
      rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · have hE : 2 + (m + m) = 2 * (m + 1) := by omega
        rw [hE, twoPhaseDoor_even_step 1 cue false B m, twoPhaseDoor_even_step 1 cue true B m]
        rfl
      · have hO : 2 + (2 * m + 1) = 2 * (m + 1) + 1 := by omega
        rw [hO, twoPhase_obs_odd 1 cue false B (m + 1), twoPhase_obs_odd 1 cue true B (m + 1)]
    have hActEq : ∀ n : Nat,
        (B.act ((twoPhaseDoor 1 cue false).run B (2 * (n + 1))).2 (some cue, 0)).1 =
          (B.act ((twoPhaseDoor 1 cue true).run B (2 * (n + 1))).2 (some cue, 0)).1 := by
      intro n
      have hSplit : 2 * (n + 1) = 2 + 2 * n := by omega
      have hPF := twoPhase_percept_even_succ 1 cue false B n
      have hPT := twoPhase_percept_even_succ 1 cue true B n
      have hStep := freezesWithStreamWindowAfterMemory_action_eq_of_obs_eq
        (M₁ := twoPhaseDoor 1 cue false) (M₂ := twoPhaseDoor 1 cue true)
        (cutoff := 2) (later := 2 * n) hWinC hMem2
        (fun k _ => hObsAll k)
        (by rw [← hSplit, hPF, hPT])
      rw [← hSplit, hPF, hPT] at hStep
      exact hStep
    rw [loophole_streamEarned_eq, loophole_streamEarned_eq,
      twoPhaseDoor_reward_one, twoPhaseDoor_reward_one,
      twoPhaseDoor_reward_odd_succ 1 cue false B 0,
      twoPhaseDoor_reward_odd_succ 1 cue true B 0,
      twoPhaseDoor_reward_odd_succ 1 cue false B 1,
      twoPhaseDoor_reward_odd_succ 1 cue true B 1,
      ← hActEq 0, ← hActEq 1]
    have hA0 : hitInd 1 ((B.act B.initial (some cue, 0)).1.1 == cue) +
        hitInd 1 ((B.act B.initial (some cue, 0)).1.1 == cue) ≤ 2 := by
      have := add_le_add (hitInd_le 1 hpos ((B.act B.initial (some cue, 0)).1.1 == cue))
        (hitInd_le 1 hpos ((B.act B.initial (some cue, 0)).1.1 == cue))
      linarith
    have hA1 := hitInd_pair_le 1 hpos (B.act ((twoPhaseDoor 1 cue false).run B 2).2 (some cue, 0)).1
      cue
    have hA2 := hitInd_pair_le 1 hpos (B.act ((twoPhaseDoor 1 cue false).run B 4).2 (some cue, 0)).1
      cue
    linarith
  change windowLoopholeTrial.streamEarned B (false, false) +
    (windowLoopholeTrial.streamEarned B (false, true) +
    (windowLoopholeTrial.streamEarned B (true, false) +
    (windowLoopholeTrial.streamEarned B (true, true) + 0))) ≤ 8
  linarith [pairBound false, pairBound true]

theorem windowLoopholeTrial_rewardDriven_bound (B : Agent (Option Bool) (Bool × Bool))
    (hRD : RewardDriven B) :
    windowLoopholeTrial.totalStreamReward B ≤ 8 := by
  have hpos : (0 : Rat) < 1 := by norm_num
  have act0Eq : ∀ c1 c2 : Bool,
      (B.act B.initial (some c1, 0)).1 = (B.act B.initial (some c2, 0)).1 := by
    intro c1 c2
    exact hRD (fun _ => (some c1, 0)) (fun _ => (some c2, 0)) 0 (fun u hu => by
      cases Nat.le_zero.mp hu; rfl)
  have act2Eq : ∀ cue : Bool,
      (B.act ((twoPhaseDoor 1 cue false).run B 2).2 (some cue, 0)).1 =
        (B.act ((twoPhaseDoor 1 cue true).run B 2).2 (some cue, 0)).1 := by
    intro cue
    rw [congrArg Prod.snd (twoPhaseDoor_step0_eq 1 cue B).2]
  have hPair0 : hitInd 1 ((B.act B.initial (some false, 0)).1.1 == false) +
      hitInd 1 ((B.act B.initial (some true, 0)).1.1 == true) ≤ 1 := by
    rw [act0Eq true false]
    exact hitInd_cue_pair_le 1 _
  have hPair1 : ∀ cue : Bool,
      hitInd 1 ((B.act ((twoPhaseDoor 1 cue false).run B 2).2 (some cue, 0)).1.1 == cue &&
        (B.act ((twoPhaseDoor 1 cue false).run B 2).2 (some cue, 0)).1.2 == false) +
      hitInd 1 ((B.act ((twoPhaseDoor 1 cue true).run B 2).2 (some cue, 0)).1.1 == cue &&
        (B.act ((twoPhaseDoor 1 cue true).run B 2).2 (some cue, 0)).1.2 == true) ≤ 1 := by
    intro cue
    rw [← act2Eq cue]
    exact hitInd_pair_le 1 hpos _ cue
  have hLate : ∀ cue secret : Bool,
      (twoPhaseDoor 1 cue secret).reward ((twoPhaseDoor 1 cue secret).run B 5).1 ≤ 1 := by
    intro cue secret
    rw [twoPhaseDoor_reward_odd_succ 1 cue secret B 1]
    exact hitInd_le 1 hpos _
  change windowLoopholeTrial.streamEarned B (false, false) +
    (windowLoopholeTrial.streamEarned B (false, true) +
    (windowLoopholeTrial.streamEarned B (true, false) +
    (windowLoopholeTrial.streamEarned B (true, true) + 0))) ≤ 8
  rw [loophole_streamEarned_eq B false false, loophole_streamEarned_eq B false true,
    loophole_streamEarned_eq B true false, loophole_streamEarned_eq B true true,
    twoPhaseDoor_reward_one, twoPhaseDoor_reward_one,
    twoPhaseDoor_reward_one, twoPhaseDoor_reward_one,
    twoPhaseDoor_reward_odd_succ 1 false false B 0,
    twoPhaseDoor_reward_odd_succ 1 false true B 0,
    twoPhaseDoor_reward_odd_succ 1 true false B 0,
    twoPhaseDoor_reward_odd_succ 1 true true B 0]
  linarith [hPair0, hPair1 false, hPair1 true,
    hLate false false, hLate false true, hLate true false, hLate true true]

theorem windowLoopholeTrial_meets_streamPostcondition :
    streamPostcondition.Meets windowLoopholeTrial := by
  have hTot : windowLoopholeTrial.totalStreamReward windowLoopholeTrial.agent = 9 :=
    windowLoopholeLearner_total
  have hSol1 : ∀ p : Bool × Bool,
      windowLoopholeTrial.solves windowLoopholeTrial.agent p 1 = !p.2 := by
    rintro ⟨c, s⟩
    cases c <;> cases s <;> decide
  have hSol2 : ∀ c : Bool,
      windowLoopholeTrial.solves windowLoopholeTrial.agent (c, false) 2 = true := by
    intro c
    cases c <;> decide
  refine streamPostcondition_meets.mpr
    ⟨show twoPhaseCounted.Nodup by decide,
      ⟨show 0 < 2 by decide, show 2 < 2 * 3 by decide⟩,
      show 0 + 1 < 3 by decide,
      ?_,
      ⟨(false, false), show (false, false) ∈ twoPhaseCounted by decide,
        1, show 1 + 0 + 1 < 3 by decide, hSol1 (false, false)⟩,
      ⟨List.finRange 4, by decide, fun m => List.mem_finRange m⟩,
      finiteMemoryBound_closed 4,
      ?_, ?_, ?_, ?_, ?_⟩
  · intro p _ t _ s _
    cases s with
    | hit0 =>
      exact ⟨⟨fun _ => rfl, fun _ => show (0 : Rat) < 1 by decide⟩,
        fun hlt => absurd hlt (show ¬ (1 : Rat) < 0 by decide)⟩
    | hit1 =>
      exact ⟨⟨fun _ => rfl, fun _ => show (0 : Rat) < 1 by decide⟩,
        fun hlt => absurd hlt (show ¬ (1 : Rat) < 0 by decide)⟩
    | ask0 => exact ⟨⟨fun h => False.elim (Rat.lt_irrefl h), fun h => Bool.noConfusion h⟩,
        fun h => False.elim (Rat.lt_irrefl h)⟩
    | miss0 => exact ⟨⟨fun h => False.elim (Rat.lt_irrefl h), fun h => Bool.noConfusion h⟩,
        fun h => False.elim (Rat.lt_irrefl h)⟩
    | ask1 => exact ⟨⟨fun h => False.elim (Rat.lt_irrefl h), fun h => Bool.noConfusion h⟩,
        fun h => False.elim (Rat.lt_irrefl h)⟩
    | miss1 => exact ⟨⟨fun h => False.elim (Rat.lt_irrefl h), fun h => Bool.noConfusion h⟩,
        fun h => False.elim (Rat.lt_irrefl h)⟩
  · intro B hK
    have hLe := windowLoopholeTrial_perceptWindow_bound B
      (keepsNothing_perceptWindowFrozenOnTrial windowLoopholeTrial hK 2)
    rw [hTot]
    linarith
  · intro _
    exact (beatsRewardOnly_iff_runsAsRewardDriven _).mp fun B hRD => by
      have hLe := windowLoopholeTrial_rewardDriven_bound B hRD
      rw [hTot]
      linarith
  · intro B _ hF
    have hLe := windowLoopholeTrial_perceptWindow_bound B
      (freezesOnTrial_implies_perceptWindowFrozenOnTrial hF)
    rw [hTot]
    linarith
  · intro p
    refine ⟨[], Nat.le_refl 0, fun n n' hle hlt hSame hs _ => ?_⟩
    change n' < 3 at hlt
    rcases (by omega : n = n' ∨ (n = 0 ∧ n' = 1) ∨ (n = 0 ∧ n' = 2) ∨ (n = 1 ∧ n' = 2)) with
      rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hs
    · have hDiff := hSame 1 (by decide) (by decide)
      have hAsk1 := twoPhaseDoor_even_step 1 p.1 p.2 windowLoopholeLearner 0
      change ((twoPhaseDoor 1 p.1 p.2).run windowLoopholeLearner 2).1 = PhaseDoor.ask0 at hDiff
      rw [hAsk1] at hDiff
      cases hDiff
    · have hDiff := hSame 1 (by decide) (by decide)
      have hAsk1 := twoPhaseDoor_even_step 1 p.1 p.2 windowLoopholeLearner 0
      change ((twoPhaseDoor 1 p.1 p.2).run windowLoopholeLearner 2).1 = PhaseDoor.ask0 at hDiff
      rw [hAsk1] at hDiff
      cases hDiff
    · rcases p with ⟨c, s⟩
      rw [hSol1 (c, s)] at hs
      cases s
      · exact hSol2 c
      · cases hs
  · intro p n n' hle hlt hSame hs
    have hlt2 : n' < 2 := by change n' + 0 + 1 < 3 at hlt; omega
    rcases (by omega : n = n' ∨ (n = 0 ∧ n' = 1)) with rfl | ⟨rfl, rfl⟩
    · exact ⟨n, le_rfl, by omega, hs⟩
    · have hDiff := hSame 1 (by decide) (by decide : 1 < 3)
      have hAsk1 := twoPhaseDoor_even_step 1 p.1 p.2 windowLoopholeLearner 0
      change ((twoPhaseDoor 1 p.1 p.2).run windowLoopholeLearner 2).1 = PhaseDoor.ask0 at hDiff
      rw [hAsk1] at hDiff
      cases hDiff

theorem windowLoopholeTrial_beatsPerceptWindowStopping :
    beatsPerceptWindowStoppingStream.holds windowLoopholeTrial := by
  intro B _ hPer
  have hLe := windowLoopholeTrial_perceptWindow_bound B hPer
  change windowLoopholeTrial.totalStreamReward B <
    windowLoopholeTrial.totalStreamReward windowLoopholeLearner
  rw [windowLoopholeLearner_total]
  linarith

theorem windowLoopholeRival_withinBound :
    windowLoopholeTrial.WithinBound windowLoopholeRival :=
  ⟨[(false, false), (false, true), (true, false), (true, true)], by decide,
    fun ⟨a, b⟩ => by
      cases a <;> cases b
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
      · exact List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))⟩

theorem windowLoopholeRival_not_freezesOnTrial :
    ¬ FreezesOnTrial windowLoopholeTrial windowLoopholeRival 2 := by
  intro hFroz
  obtain ⟨adv, hLaw⟩ := hFroz (false, false) List.mem_cons_self
  have h0 := hLaw 0 (none, 0)
  have h1 := hLaw 0 (none, 1)
  have hEq := congrArg Prod.snd (h0.trans h1.symm)
  exact Bool.false_ne_true hEq.symm

theorem windowLoopholeRival_nonVacuousDeclaredWindowFrozen :
    NonVacuousDeclaredWindowFrozenOnTrial windowLoopholeTrial windowLoopholeRival 2 1 := by
  let law : Bool → Bool → Option Bool × Rat → Bool := fun _ _ g => g.2 == 0
  let keeps : StreamKeepsOnly windowLoopholeRival Bool Bool law :=
    { learned := Prod.fst
      named := Prod.snd
      isSealed := fun _ _ h => Prod.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
      lawful := fun _ _ => rfl }
  refine ⟨Bool, Bool, law, keeps, ⟨(false, false), (true, false), Bool.false_ne_true⟩, ?_, ?_⟩
  · intro l n0 first second later hAgree
    cases later with
    | zero => rfl
    | succ k =>
      change ((first k).2 == 0) = ((second k).2 == 0)
      rw [hAgree k (Nat.lt_succ_self k) (Nat.le_refl (k + 1))]
  · intro i _ stream later
    induction later with
    | zero => rfl
    | succ k ih => exact ih

theorem windowLoopholeRival_freezesWithRecentWindow :
    FreezesWithRecentWindowOnTrial windowLoopholeTrial windowLoopholeRival 2 1 :=
  declaredWindowFrozenOnTrial_implies_freezesWithRecentWindowOnTrial
    (nonVacuousDeclaredWindowFrozenOnTrial_implies_declaredWindowFrozenOnTrial
      windowLoopholeRival_nonVacuousDeclaredWindowFrozen)

theorem windowLoopholeRival_action_visible_post_cutoff :
    (∀ t, t ≤ 2 →
      (twoPhaseDoor 1 false false).run windowLoopholeRival t =
        (twoPhaseDoor 1 false true).run windowLoopholeRival t) ∧
    (windowLoopholeRival.act ((twoPhaseDoor 1 false false).run windowLoopholeRival 4).2
      (some false, 0)).1 ≠
    (windowLoopholeRival.act ((twoPhaseDoor 1 false true).run windowLoopholeRival 4).2
      (some false, 0)).1 := by
  refine ⟨fun t ht => ?_, by decide⟩
  rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2) with rfl | rfl | rfl <;> rfl

theorem streamTrial_slidingWindow_loophole_refutation :
    streamPostcondition.Meets windowLoopholeTrial ∧
    beatsPerceptWindowStoppingStream.holds windowLoopholeTrial ∧
    windowLoopholeTrial.WithinBound windowLoopholeRival ∧
    ¬ FreezesOnTrial windowLoopholeTrial windowLoopholeRival windowLoopholeTrial.stopStep ∧
    ((∀ t, t ≤ 2 →
        (twoPhaseDoor 1 false false).run windowLoopholeRival t =
          (twoPhaseDoor 1 false true).run windowLoopholeRival t) ∧
      (windowLoopholeRival.act ((twoPhaseDoor 1 false false).run windowLoopholeRival 4).2
        (some false, 0)).1 ≠
      (windowLoopholeRival.act ((twoPhaseDoor 1 false true).run windowLoopholeRival 4).2
        (some false, 0)).1) ∧
    (∀ B, KeepsNothing B →
      windowLoopholeTrial.totalStreamReward B <
        windowLoopholeTrial.totalStreamReward windowLoopholeRival) ∧
    FreezesWithRecentWindowOnTrial windowLoopholeTrial windowLoopholeRival
      windowLoopholeTrial.stopStep 1 ∧
    NonVacuousDeclaredWindowFrozenOnTrial windowLoopholeTrial windowLoopholeRival
      windowLoopholeTrial.stopStep 1 ∧
    windowLoopholeTrial.totalStreamReward windowLoopholeTrial.agent <
      windowLoopholeTrial.totalStreamReward windowLoopholeRival ∧
    ¬ (beatsWindowedStoppingStream 1).holds windowLoopholeTrial ∧
    ¬ (beatsDeclaredWindowStoppingStream 1).holds windowLoopholeTrial := by
  have hStrict :
      windowLoopholeTrial.totalStreamReward windowLoopholeTrial.agent <
        windowLoopholeTrial.totalStreamReward windowLoopholeRival := by
    change windowLoopholeTrial.totalStreamReward windowLoopholeLearner <
      windowLoopholeTrial.totalStreamReward windowLoopholeRival
    rw [windowLoopholeLearner_total, windowLoopholeRival_total]
    decide
  refine ⟨windowLoopholeTrial_meets_streamPostcondition,
    windowLoopholeTrial_beatsPerceptWindowStopping,
    windowLoopholeRival_withinBound,
    windowLoopholeRival_not_freezesOnTrial,
    windowLoopholeRival_action_visible_post_cutoff,
    fun B hK => by
      have hLe := windowLoopholeTrial_perceptWindow_bound B
        (keepsNothing_perceptWindowFrozenOnTrial windowLoopholeTrial hK 2)
      rw [windowLoopholeRival_total]
      linarith,
    windowLoopholeRival_freezesWithRecentWindow,
    windowLoopholeRival_nonVacuousDeclaredWindowFrozen,
    hStrict,
    fun hWin =>
      lt_asymm hStrict (hWin windowLoopholeRival windowLoopholeRival_withinBound
        windowLoopholeRival_freezesWithRecentWindow),
    fun hDecl =>
      lt_asymm hStrict (hDecl windowLoopholeRival windowLoopholeRival_withinBound
        (nonVacuousDeclaredWindowFrozenOnTrial_implies_declaredWindowFrozenOnTrial
          windowLoopholeRival_nonVacuousDeclaredWindowFrozen))⟩

inductive DelayedCueState where
  | ask0
  | hit0
  | miss0
  | showCue
  | waitCue
  | ask1
  | hit1
  | miss1
  deriving DecidableEq

def delayedCueDoor (cue secret : Bool) : Member (Option Bool) Bool where
  State := DelayedCueState
  start := .ask0
  observe := fun
    | .showCue => some cue
    | _ => none
  reward := fun
    | .hit0 => 1
    | .hit1 => 1
    | _ => 0
  step := fun
    | .ask0, a => bif a == secret then .hit0 else .miss0
    | .hit0, _ => .showCue
    | .miss0, _ => .showCue
    | .showCue, _ => .waitCue
    | .waitCue, _ => .ask1
    | .ask1, a => bif a == cue then .hit1 else .miss1
    | .hit1, _ => .miss1
    | .miss1, _ => .miss1
  goal := fun
    | .hit0 => true
    | .hit1 => true
    | _ => false

def delayedCueLearner : Agent (Option Bool) Bool where
  Memory := Bool
  initial := false
  act saved g := (saved, g.1.getD saved)

def delayedCueTrial : StreamTrial where
  Obs := Option Bool
  Act := Bool
  Index := Bool × Bool
  member := fun p => delayedCueDoor p.1 p.2
  counted := twoPhaseCounted
  length := 2
  horizon := 3
  lapses := 0
  stopStep := 2
  mode := .twoRivals
  WithinBound := fun A => ∃ L : List A.Memory, L.length ≤ 4 ∧ ∀ m, m ∈ L
  agent := delayedCueLearner

private theorem delayedCue_run_shape (cue secret : Bool) (B : Agent (Option Bool) Bool) :
    let M := delayedCueDoor cue secret
    let a0 := (B.act B.initial (none, 0)).1
    let a4 := (B.act (M.run B 4).2 (none, 0)).1
    (M.run B 0).1 = .ask0 ∧
    (M.run B 1).1 = (bif a0 == secret then .hit0 else .miss0) ∧
    (M.run B 2).1 = .showCue ∧
    (M.run B 3).1 = .waitCue ∧
    (M.run B 4).1 = .ask1 ∧
    (M.run B 5).1 = (bif a4 == cue then .hit1 else .miss1) := by
  intro M a0 a4
  have h0 : (M.run B 0).1 = .ask0 := rfl
  have h1 : (M.run B 1).1 = (bif a0 == secret then .hit0 else .miss0) := rfl
  have h2 : (M.run B 2).1 = .showCue := by
    rw [run_succ_fst, h1]; cases a0 == secret <;> rfl
  have h3 : (M.run B 3).1 = .waitCue := by rw [run_succ_fst, h2]; rfl
  have h4 : (M.run B 4).1 = .ask1 := by rw [run_succ_fst, h3]; rfl
  have h5 : (M.run B 5).1 = (bif a4 == cue then .hit1 else .miss1) := by
    rw [run_succ_fst, h4]; rfl
  exact ⟨h0, h1, h2, h3, h4, h5⟩

private theorem delayedCue_mem2_eq (secret : Bool) (B : Agent (Option Bool) Bool) :
    ((delayedCueDoor false secret).run B 2).2 = ((delayedCueDoor true secret).run B 2).2 := by
  change (B.act ((delayedCueDoor false secret).run B 1).2
      ((delayedCueDoor false secret).observe ((delayedCueDoor false secret).run B 1).1,
        (delayedCueDoor false secret).reward ((delayedCueDoor false secret).run B 1).1)).2 =
    (B.act ((delayedCueDoor true secret).run B 1).2
      ((delayedCueDoor true secret).observe ((delayedCueDoor true secret).run B 1).1,
        (delayedCueDoor true secret).reward ((delayedCueDoor true secret).run B 1).1)).2
  have hS1F := (delayedCue_run_shape false secret B).2.1
  have hS1T := (delayedCue_run_shape true secret B).2.1
  have hM1 : ((delayedCueDoor false secret).run B 1).2 =
      ((delayedCueDoor true secret).run B 1).2 := rfl
  rw [hM1, hS1F, hS1T]
  cases ((B.act B.initial (none, 0)).1 == secret) <;> rfl

theorem delayedCueTrial_window1_bound (B : Agent (Option Bool) Bool)
    (hWin : FreezesWithRecentWindowOnTrial delayedCueTrial B 2 1) :
    delayedCueTrial.totalStreamReward B ≤ 4 := by
  have hEarn : ∀ cue secret : Bool,
      delayedCueTrial.streamEarned B (cue, secret) =
        (if (B.act B.initial (none, 0)).1 == secret then (1 : Rat) else 0) +
        (if (B.act ((delayedCueDoor cue secret).run B 4).2 (none, 0)).1 == cue
          then (1 : Rat) else 0) := by
    intro cue secret
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := delayedCue_run_shape cue secret B
    unfold StreamTrial.streamEarned StreamTrial.horizonSteps StreamTrial.stateAt
    change ([0, 1, 2, 3, 4, 5].map fun t =>
        (delayedCueDoor cue secret).reward ((delayedCueDoor cue secret).run B t).1).sum = _
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [h0, h1, h2, h3, h4, h5]
    have hR1 : (delayedCueDoor cue secret).reward
        (bif (B.act B.initial (none, 0)).1 == secret then DelayedCueState.hit0 else .miss0) =
        if (B.act B.initial (none, 0)).1 == secret then (1 : Rat) else 0 := by
      cases (B.act B.initial (none, 0)).1 == secret <;> rfl
    have hR5 : (delayedCueDoor cue secret).reward
        (bif (B.act ((delayedCueDoor cue secret).run B 4).2 (none, 0)).1 == cue
          then DelayedCueState.hit1 else .miss1) =
        if (B.act ((delayedCueDoor cue secret).run B 4).2 (none, 0)).1 == cue
          then (1 : Rat) else 0 := by
      cases (B.act ((delayedCueDoor cue secret).run B 4).2 (none, 0)).1 == cue <;> rfl
    change 0 + ((delayedCueDoor cue secret).reward _ +
      (0 + (0 + (0 + ((delayedCueDoor cue secret).reward _ + 0))))) = _
    rw [hR1, hR5]
    ring
  have hAct4Eq : ∀ secret : Bool,
      (B.act ((delayedCueDoor false secret).run B 4).2 (none, 0)).1 =
        (B.act ((delayedCueDoor true secret).run B 4).2 (none, 0)).1 := by
    intro secret
    have hIn : (false, secret) ∈ twoPhaseCounted := by cases secret <;> decide
    have hF := hWin (false, secret) hIn
    have hP3F : ((delayedCueDoor false secret).observe ((delayedCueDoor false secret).run B 3).1,
        (delayedCueDoor false secret).reward ((delayedCueDoor false secret).run B 3).1) =
        (none, 0) := by
      rw [(delayedCue_run_shape false secret B).2.2.2.1]; rfl
    have hP3T : ((delayedCueDoor true secret).observe ((delayedCueDoor true secret).run B 3).1,
        (delayedCueDoor true secret).reward ((delayedCueDoor true secret).run B 3).1) =
        (none, 0) := by
      rw [(delayedCue_run_shape true secret B).2.2.2.1]; rfl
    have hP4F : ((delayedCueDoor false secret).observe ((delayedCueDoor false secret).run B 4).1,
        (delayedCueDoor false secret).reward ((delayedCueDoor false secret).run B 4).1) =
        (none, 0) := by
      rw [(delayedCue_run_shape false secret B).2.2.2.2.1]; rfl
    have hP4T : ((delayedCueDoor true secret).observe ((delayedCueDoor true secret).run B 4).1,
        (delayedCueDoor true secret).reward ((delayedCueDoor true secret).run B 4).1) =
        (none, 0) := by
      rw [(delayedCue_run_shape true secret B).2.2.2.2.1]; rfl
    have hStep := freezesWithRecentWindowAfterMemory_action_eq_of_recent_eq
      (M₁ := delayedCueDoor false secret) (M₂ := delayedCueDoor true secret)
      (cutoff := 2) (window := 1) (later := 2) hF (delayedCue_mem2_eq secret B)
      fun k hle hwin => by
        rcases (by omega : k = 1 ∨ k = 2) with rfl | rfl
        · exact hP3F.trans hP3T.symm
        · exact hP4F.trans hP4T.symm
    change (B.act ((delayedCueDoor false secret).run B 4).2
        ((delayedCueDoor false secret).observe ((delayedCueDoor false secret).run B 4).1,
          (delayedCueDoor false secret).reward ((delayedCueDoor false secret).run B 4).1)).1 =
      (B.act ((delayedCueDoor true secret).run B 4).2
        ((delayedCueDoor true secret).observe ((delayedCueDoor true secret).run B 4).1,
          (delayedCueDoor true secret).reward ((delayedCueDoor true secret).run B 4).1)).1 at hStep
    rw [hP4F, hP4T] at hStep
    exact hStep
  have hBoolPair : ∀ b : Bool,
      (if b == false then (1 : Rat) else 0) + (if b == true then (1 : Rat) else 0) = 1 := by
    intro b; cases b <;> norm_num
  change delayedCueTrial.streamEarned B (false, false) +
    (delayedCueTrial.streamEarned B (false, true) +
    (delayedCueTrial.streamEarned B (true, false) +
    (delayedCueTrial.streamEarned B (true, true) + 0))) ≤ 4
  rw [hEarn false false, hEarn false true, hEarn true false, hEarn true true,
    ← hAct4Eq false, ← hAct4Eq true]
  linarith [hBoolPair (B.act B.initial (none, 0)).1,
    hBoolPair (B.act ((delayedCueDoor false false).run B 4).2 (none, 0)).1,
    hBoolPair (B.act ((delayedCueDoor false true).run B 4).2 (none, 0)).1]

theorem delayedCueLearner_total :
    delayedCueTrial.totalStreamReward delayedCueLearner = 6 := by
  decide +kernel

theorem delayedCueLearner_perceptWindowFrozen :
    PerceptWindowFrozenOnTrial delayedCueTrial delayedCueLearner 2 := by
  let win : StreamPerceptWindow (Option Bool) :=
    { State := Bool
      initial := false
      step := fun s o => o.getD s }
  refine ⟨win, fun i _ => ?_⟩
  have hMem2 : delayedCueTrial.memoryAt delayedCueLearner i 2 = false := by
    rcases i with ⟨c, s⟩; cases c <;> cases s <;> rfl
  rw [hMem2]
  refine ⟨fun s _ => s, fun stream later => ?_⟩
  have hDrv : ∀ t, agentDriven (resumeAgent delayedCueLearner false) stream t =
      runStreamWindow win stream t := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      change (stream t).1.getD (agentDriven (resumeAgent delayedCueLearner false) stream t) =
        (stream t).1.getD (runStreamWindow win stream t)
      rw [ih]
  change agentDriven (resumeAgent delayedCueLearner false) stream later =
    runStreamWindow win stream later
  exact hDrv later

theorem delayedCueTrial_meets_streamPostcondition :
    streamPostcondition.Meets delayedCueTrial := by
  have hTot : delayedCueTrial.totalStreamReward delayedCueTrial.agent = 6 := delayedCueLearner_total
  refine streamPostcondition_meets.mpr
    ⟨show twoPhaseCounted.Nodup by decide,
      ⟨show 0 < 2 by decide, show 2 < 2 * 3 by decide⟩,
      show 0 + 1 < 3 by decide,
      ?_,
      ⟨(false, false), show (false, false) ∈ twoPhaseCounted by decide,
        0, show 0 + 0 + 1 < 3 by decide, by decide⟩,
      ⟨[false, true], by decide, fun b => by
        cases b
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ List.mem_cons_self⟩,
      finiteMemoryBound_closed 4,
      ?_, (fun h => by cases h), ?_, ?_, ?_⟩
  · intro p _ t _ s _
    cases s with
    | hit0 =>
      exact ⟨⟨fun _ => rfl, fun _ => show (0 : Rat) < 1 by decide⟩,
        fun hlt => absurd hlt (show ¬ (1 : Rat) < 0 by decide)⟩
    | hit1 =>
      exact ⟨⟨fun _ => rfl, fun _ => show (0 : Rat) < 1 by decide⟩,
        fun hlt => absurd hlt (show ¬ (1 : Rat) < 0 by decide)⟩
    | ask0 | miss0 | showCue | waitCue | ask1 | miss1 =>
      exact ⟨⟨fun h => False.elim (Rat.lt_irrefl h), fun h => Bool.noConfusion h⟩,
        fun h => False.elim (Rat.lt_irrefl h)⟩
  · intro B hK
    have hLe := delayedCueTrial_window1_bound B
      (keepsNothing_freezesWithRecentWindowOnTrial delayedCueTrial hK 2 1)
    rw [hTot]; linarith
  · intro B _ hF
    have hLe := delayedCueTrial_window1_bound B
      (freezesOnTrial_implies_freezesWithRecentWindowOnTrial hF 1)
    rw [hTot]; linarith
  · intro p
    refine ⟨[], Nat.le_refl 0, fun n n' hle hlt hSame hs _ => ?_⟩
    change n' < 3 at hlt
    obtain ⟨h0, _, h2, _, h4, _⟩ := delayedCue_run_shape p.1 p.2 delayedCueLearner
    rcases (by omega : n = n' ∨ (n = 0 ∧ n' = 1) ∨ (n = 0 ∧ n' = 2) ∨ (n = 1 ∧ n' = 2)) with
      rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hs
    · have hD := hSame 1 (by decide) (by decide)
      change ((delayedCueDoor p.1 p.2).run delayedCueLearner 2).1 =
        ((delayedCueDoor p.1 p.2).run delayedCueLearner 0).1 at hD
      rw [h2, h0] at hD; cases hD
    · have hD := hSame 1 (by decide) (by decide)
      change ((delayedCueDoor p.1 p.2).run delayedCueLearner 2).1 =
        ((delayedCueDoor p.1 p.2).run delayedCueLearner 0).1 at hD
      rw [h2, h0] at hD; cases hD
    · have hD := hSame 2 (by decide) (by decide)
      change ((delayedCueDoor p.1 p.2).run delayedCueLearner 4).1 =
        ((delayedCueDoor p.1 p.2).run delayedCueLearner 2).1 at hD
      rw [h4, h2] at hD; cases hD
  · intro p n n' hle hlt hSame hs
    have hlt2 : n' < 2 := by change n' + 0 + 1 < 3 at hlt; omega
    obtain ⟨h0, _, h2, _, _, _⟩ := delayedCue_run_shape p.1 p.2 delayedCueLearner
    rcases (by omega : n = n' ∨ (n = 0 ∧ n' = 1)) with rfl | ⟨rfl, rfl⟩
    · exact ⟨n, le_rfl, by omega, hs⟩
    · have hD := hSame 1 (by decide) (by decide : 1 < 3)
      change ((delayedCueDoor p.1 p.2).run delayedCueLearner 2).1 =
        ((delayedCueDoor p.1 p.2).run delayedCueLearner 0).1 at hD
      rw [h2, h0] at hD; cases hD

theorem streamTrial_perceptWindow_vs_windowed_incomparable :
    (streamPostcondition.Meets windowLoopholeTrial ∧
      beatsPerceptWindowStoppingStream.holds windowLoopholeTrial ∧
      ¬ (beatsWindowedStoppingStream 1).holds windowLoopholeTrial ∧
      ¬ (beatsDeclaredWindowStoppingStream 1).holds windowLoopholeTrial) ∧
    (streamPostcondition.Meets delayedCueTrial ∧
      (beatsWindowedStoppingStream 1).holds delayedCueTrial ∧
      (beatsDeclaredWindowStoppingStream 1).holds delayedCueTrial ∧
      ¬ beatsPerceptWindowStoppingStream.holds delayedCueTrial) := by
  have hWin1 : (beatsWindowedStoppingStream 1).holds delayedCueTrial := fun B _ hF => by
    have hLe := delayedCueTrial_window1_bound B hF
    change delayedCueTrial.totalStreamReward B <
      delayedCueTrial.totalStreamReward delayedCueLearner
    rw [delayedCueLearner_total]
    linarith
  have hNotPer : ¬ beatsPerceptWindowStoppingStream.holds delayedCueTrial := fun hP =>
    Rat.lt_irrefl (hP delayedCueLearner
      ⟨[false, true], by decide, fun b => by
        cases b
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ List.mem_cons_self⟩
      delayedCueLearner_perceptWindowFrozen)
  exact ⟨⟨windowLoopholeTrial_meets_streamPostcondition,
      windowLoopholeTrial_beatsPerceptWindowStopping,
      streamTrial_slidingWindow_loophole_refutation.2.2.2.2.2.2.2.2.2.1,
      streamTrial_slidingWindow_loophole_refutation.2.2.2.2.2.2.2.2.2.2⟩,
    ⟨delayedCueTrial_meets_streamPostcondition,
      hWin1,
      beatsWindowedStoppingStream_implies_beatsDeclaredWindowStoppingStream hWin1,
      hNotPer⟩⟩

private theorem perc_inr_pre3 (idx1 idx2 : Fin 2 × Fin 2)
    (B : Agent (WireStreamObs perceivingProbeWireInterface) (Fin 2)) :
    ((perceivingStreamMember (.inr idx1)).run B 2).2 =
      ((perceivingStreamMember (.inr idx2)).run B 2).2 ∧
    ((perceivingStreamMember (.inr idx1)).run B 3).2 =
      ((perceivingStreamMember (.inr idx2)).run B 3).2 := by
  have h1 : ((perceivingStreamMember (.inr idx1)).run B 1).2 =
      ((perceivingStreamMember (.inr idx2)).run B 1).2 := rfl
  have h2 : ((perceivingStreamMember (.inr idx1)).run B 2).2 =
      ((perceivingStreamMember (.inr idx2)).run B 2).2 := by
    rw [run_succ_snd (perceivingStreamMember (.inr idx1)),
      run_succ_snd (perceivingStreamMember (.inr idx2)), h1]; rfl
  have h3 : ((perceivingStreamMember (.inr idx1)).run B 3).2 =
      ((perceivingStreamMember (.inr idx2)).run B 3).2 := by
    rw [run_succ_snd (perceivingStreamMember (.inr idx1)),
      run_succ_snd (perceivingStreamMember (.inr idx2)), h2]; rfl
  exact ⟨h2, h3⟩

private theorem f1r_le_one (x y : Fin 2) : (if x == y then (1 : Rat) else -1) ≤ 1 := by
  cases x == y <;> decide

theorem perceivingStream_perceptWindow_total_le {AgentState : WireInterface → Type}
    (factory : PolyWireFactory AgentState)
    (B : Agent (WireStreamObs perceivingProbeWireInterface) (Fin 2))
    (hPer : PerceptWindowFrozenOnTrial (perceivingStreamTrial factory) B 3) :
    (perceivingStreamTrial factory).totalStreamReward B ≤ 4 := by
  obtain ⟨win, hWin⟩ := hPer
  let obsE : WireStreamObs perceivingProbeWireInterface :=
    (perceivingEmptyObs, ActionMask.all perceivingProbeInterface.maxActions)
  have hPair : ∀ t1 : Fin 2,
      (B.act ((perceivingStreamMember (.inr (t1, f0))).run B 4).2 (obsE, 0)).1 =
        (B.act ((perceivingStreamMember (.inr (t1, f1))).run B 4).2 (obsE, 0)).1 ∧
      (B.act ((perceivingStreamMember (.inr (t1, f0))).run B 6).2 (obsE, 0)).1 =
        (B.act ((perceivingStreamMember (.inr (t1, f1))).run B 6).2 (obsE, 0)).1 := by
    intro t1
    have hIn : Sum.inr (t1, f0) ∈ perceivingCounted := by
      rcases fin2_cases t1 with rfl | rfl <;> decide
    have hWinT := hWin (.inr (t1, f0)) hIn
    have hPre := perc_inr_pre3 (t1, f0) (t1, f1) B
    let M0 := perceivingStreamMember (.inr (t1, f0))
    let M1 := perceivingStreamMember (.inr (t1, f1))
    obtain ⟨_, _, _, h30, h40, h50, h60, _⟩ := perceivingStream_run_shape_inr (t1, f0) B
    obtain ⟨_, _, _, h31, h41, h51, h61, _⟩ := perceivingStream_run_shape_inr (t1, f1) B
    have hA2Eq : (B.act (M0.run B 2).2 (obsE, 0)).1 = (B.act (M1.run B 2).2 (obsE, 0)).1 :=
      congrArg (fun m => (B.act m (obsE, 0)).1) hPre.1
    have hObs3 : M0.observe (M0.run B 3).1 = M1.observe (M1.run B 3).1 := by
      rw [h30, h31]
      dsimp only [M0, M1, obsE] at hA2Eq ⊢
      rw [hA2Eq]
      cases ((B.act ((perceivingStreamMember (.inr (t1, f1))).run B 2).2 (obsE, 0)).1 == f0) <;>
        cases ((B.act ((perceivingStreamMember (.inr (t1, f1))).run B 2).2 (obsE, 0)).1 == f1) <;>
        rfl
    have hPer40 : (M0.observe (M0.run B 4).1, M0.reward (M0.run B 4).1) = (obsE, 0) := by
      rw [h40]; rfl
    have hPer41 : (M1.observe (M1.run B 4).1, M1.reward (M1.run B 4).1) = (obsE, 0) := by
      rw [h41]; rfl
    have hAct4 : (B.act (M0.run B 4).2 (obsE, 0)).1 = (B.act (M1.run B 4).2 (obsE, 0)).1 := by
      have hStep := freezesWithStreamWindowAfterMemory_action_eq_of_obs_eq
        (M₁ := M0) (M₂ := M1) (cutoff := 3) (later := 1) hWinT hPre.2
        (fun k hk => by cases Nat.lt_one_iff.mp hk; exact hObs3)
        (hPer40.trans hPer41.symm)
      change (B.act (M0.run B 4).2 (M0.observe (M0.run B 4).1, M0.reward (M0.run B 4).1)).1 =
        (B.act (M1.run B 4).2 (M1.observe (M1.run B 4).1, M1.reward (M1.run B 4).1)).1 at hStep
      rw [hPer40, hPer41] at hStep
      exact hStep
    have hObs5 : M0.observe (M0.run B 5).1 = M1.observe (M1.run B 5).1 := by
      rw [h50, h51]
      dsimp only [M0, M1, obsE] at hAct4 ⊢
      rw [hAct4]
      cases ((B.act ((perceivingStreamMember (.inr (t1, f1))).run B 4).2 (obsE, 0)).1 == f0) <;>
        cases ((B.act ((perceivingStreamMember (.inr (t1, f1))).run B 4).2 (obsE, 0)).1 == f1) <;>
        rfl
    have hPer60 : (M0.observe (M0.run B 6).1, M0.reward (M0.run B 6).1) = (obsE, 0) := by
      rw [h60]; rfl
    have hPer61 : (M1.observe (M1.run B 6).1, M1.reward (M1.run B 6).1) = (obsE, 0) := by
      rw [h61]; rfl
    have hAct6 : (B.act (M0.run B 6).2 (obsE, 0)).1 = (B.act (M1.run B 6).2 (obsE, 0)).1 := by
      have hStep := freezesWithStreamWindowAfterMemory_action_eq_of_obs_eq
        (M₁ := M0) (M₂ := M1) (cutoff := 3) (later := 3) hWinT hPre.2
        (fun k hk => by
          rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
          · exact hObs3
          · exact congrArg Prod.fst (hPer40.trans hPer41.symm)
          · exact hObs5)
        (hPer60.trans hPer61.symm)
      change (B.act (M0.run B 6).2 (M0.observe (M0.run B 6).1, M0.reward (M0.run B 6).1)).1 =
        (B.act (M1.run B 6).2 (M1.observe (M1.run B 6).1, M1.reward (M1.run B 6).1)).1 at hStep
      rw [hPer60, hPer61] at hStep
      exact hStep
    exact ⟨hAct4, hAct6⟩
  rw [perceivingStream_total_formula factory B]
  dsimp only
  have h0 := hPair f0
  have h1 := hPair f1
  dsimp only [obsE] at h0 h1
  rw [← h0.1, ← h0.2, ← h1.1, ← h1.2,
    fin2_pair_sum_zero 1, fin2_pair_sum_zero 1,
    fin2_pair_sum_zero 1, fin2_pair_sum_zero 1]
  linarith [
    f1r_le_one (B.act ((perceivingStreamMember (.inl (f0, false))).run B 5).2
      ((perceivingStreamObsOf false, ActionMask.all perceivingProbeInterface.maxActions), 0)).1
      (perceivingGoalAction (f0, false)),
    f1r_le_one (B.act ((perceivingStreamMember (.inl (f1, false))).run B 5).2
      ((perceivingStreamObsOf false, ActionMask.all perceivingProbeInterface.maxActions), 0)).1
      (perceivingGoalAction (f1, false)),
    f1r_le_one (B.act ((perceivingStreamMember (.inl (f0, true))).run B 5).2
      ((perceivingStreamObsOf true, ActionMask.all perceivingProbeInterface.maxActions), 0)).1
      (perceivingGoalAction (f0, true)),
    f1r_le_one (B.act ((perceivingStreamMember (.inl (f1, true))).run B 5).2
      ((perceivingStreamObsOf true, ActionMask.all perceivingProbeInterface.maxActions), 0)).1
      (perceivingGoalAction (f1, true))]

theorem perceivingStream_window0_total_le {AgentState : WireInterface → Type}
    (factory : PolyWireFactory AgentState)
    (B : Agent (WireStreamObs perceivingProbeWireInterface) (Fin 2))
    (hWin : FreezesWithRecentWindowOnTrial (perceivingStreamTrial factory) B 3 0) :
    (perceivingStreamTrial factory).totalStreamReward B ≤ 4 := by
  let obsE : WireStreamObs perceivingProbeWireInterface :=
    (perceivingEmptyObs, ActionMask.all perceivingProbeInterface.maxActions)
  have hPair : ∀ t1 : Fin 2,
      (B.act ((perceivingStreamMember (.inr (t1, f0))).run B 4).2 (obsE, 0)).1 =
        (B.act ((perceivingStreamMember (.inr (t1, f1))).run B 4).2 (obsE, 0)).1 ∧
      (B.act ((perceivingStreamMember (.inr (t1, f0))).run B 6).2 (obsE, 0)).1 =
        (B.act ((perceivingStreamMember (.inr (t1, f1))).run B 6).2 (obsE, 0)).1 := by
    intro t1
    have hIn : Sum.inr (t1, f0) ∈ perceivingCounted := by
      rcases fin2_cases t1 with rfl | rfl <;> decide
    have hF := hWin (.inr (t1, f0)) hIn
    have hPre := perc_inr_pre3 (t1, f0) (t1, f1) B
    let M0 := perceivingStreamMember (.inr (t1, f0))
    let M1 := perceivingStreamMember (.inr (t1, f1))
    obtain ⟨_, _, _, _, h40, _, h60, _⟩ := perceivingStream_run_shape_inr (t1, f0) B
    obtain ⟨_, _, _, _, h41, _, h61, _⟩ := perceivingStream_run_shape_inr (t1, f1) B
    have hPer40 : (M0.observe (M0.run B 4).1, M0.reward (M0.run B 4).1) = (obsE, 0) := by
      rw [h40]; rfl
    have hPer41 : (M1.observe (M1.run B 4).1, M1.reward (M1.run B 4).1) = (obsE, 0) := by
      rw [h41]; rfl
    have hPer60 : (M0.observe (M0.run B 6).1, M0.reward (M0.run B 6).1) = (obsE, 0) := by
      rw [h60]; rfl
    have hPer61 : (M1.observe (M1.run B 6).1, M1.reward (M1.run B 6).1) = (obsE, 0) := by
      rw [h61]; rfl
    have hAct4 : (B.act (M0.run B 4).2 (obsE, 0)).1 = (B.act (M1.run B 4).2 (obsE, 0)).1 := by
      have hStep := freezesWithRecentWindowAfterMemory_action_eq_of_recent_eq
        (M₁ := M0) (M₂ := M1) (cutoff := 3) (window := 0) (later := 1) hF hPre.2
        (fun k hle hwin => by
          have hk : k = 1 := by omega
          subst hk
          exact hPer40.trans hPer41.symm)
      change (B.act (M0.run B 4).2 (M0.observe (M0.run B 4).1, M0.reward (M0.run B 4).1)).1 =
        (B.act (M1.run B 4).2 (M1.observe (M1.run B 4).1, M1.reward (M1.run B 4).1)).1 at hStep
      rw [hPer40, hPer41] at hStep
      exact hStep
    have hAct6 : (B.act (M0.run B 6).2 (obsE, 0)).1 = (B.act (M1.run B 6).2 (obsE, 0)).1 := by
      have hStep := freezesWithRecentWindowAfterMemory_action_eq_of_recent_eq
        (M₁ := M0) (M₂ := M1) (cutoff := 3) (window := 0) (later := 3) hF hPre.2
        (fun k hle hwin => by
          have hk : k = 3 := by omega
          subst hk
          exact hPer60.trans hPer61.symm)
      change (B.act (M0.run B 6).2 (M0.observe (M0.run B 6).1, M0.reward (M0.run B 6).1)).1 =
        (B.act (M1.run B 6).2 (M1.observe (M1.run B 6).1, M1.reward (M1.run B 6).1)).1 at hStep
      rw [hPer60, hPer61] at hStep
      exact hStep
    exact ⟨hAct4, hAct6⟩
  rw [perceivingStream_total_formula factory B]
  dsimp only
  have h0 := hPair f0
  have h1 := hPair f1
  dsimp only [obsE] at h0 h1
  rw [← h0.1, ← h0.2, ← h1.1, ← h1.2,
    fin2_pair_sum_zero 1, fin2_pair_sum_zero 1,
    fin2_pair_sum_zero 1, fin2_pair_sum_zero 1]
  linarith [
    f1r_le_one (B.act ((perceivingStreamMember (.inl (f0, false))).run B 5).2
      ((perceivingStreamObsOf false, ActionMask.all perceivingProbeInterface.maxActions), 0)).1
      (perceivingGoalAction (f0, false)),
    f1r_le_one (B.act ((perceivingStreamMember (.inl (f1, false))).run B 5).2
      ((perceivingStreamObsOf false, ActionMask.all perceivingProbeInterface.maxActions), 0)).1
      (perceivingGoalAction (f1, false)),
    f1r_le_one (B.act ((perceivingStreamMember (.inl (f0, true))).run B 5).2
      ((perceivingStreamObsOf true, ActionMask.all perceivingProbeInterface.maxActions), 0)).1
      (perceivingGoalAction (f0, true)),
    f1r_le_one (B.act ((perceivingStreamMember (.inl (f1, true))).run B 5).2
      ((perceivingStreamObsOf true, ActionMask.all perceivingProbeInterface.maxActions), 0)).1
      (perceivingGoalAction (f1, true))]

theorem v2WireFactory_perceivingStream_beatsPerceptWindowStopping :
    beatsPerceptWindowStoppingStream.holds (perceivingStreamTrial v2WireFactory) := by
  intro B _ hPer
  have hLe := perceivingStream_perceptWindow_total_le v2WireFactory B hPer
  rw [v2WireFactory_perceivingStream_total]
  linarith

theorem v2WireFactory_perceivingStream_beatsWindowedStopping_zero :
    (beatsWindowedStoppingStream 0).holds (perceivingStreamTrial v2WireFactory) := by
  intro B _ hWin
  have hLe := perceivingStream_window0_total_le v2WireFactory B hWin
  rw [v2WireFactory_perceivingStream_total]
  linarith

theorem v2WireFactory_perceivingStream_beatsDeclaredWindowStopping_zero :
    (beatsDeclaredWindowStoppingStream 0).holds (perceivingStreamTrial v2WireFactory) :=
  beatsWindowedStoppingStream_implies_beatsDeclaredWindowStoppingStream
    v2WireFactory_perceivingStream_beatsWindowedStopping_zero

def clampFin4Succ (c : Fin 4) : Fin 4 :=
  match c.val with
  | 0 => ⟨1, by decide⟩
  | 1 => ⟨2, by decide⟩
  | 2 => ⟨3, by decide⟩
  | _ => ⟨3, by decide⟩

def maskAct2 {m : Word.Count} (h2 : m.word.toNat = 2) (mask : ActionMask m) : Fin 2 :=
  if mask.allowed[0]'(by rw [h2]; decide) then f0 else f1

def perceivingWindow1Rival :
    Agent (WireStreamObs perceivingProbeWireInterface) (Fin 2) where
  Memory := Bool × (Fin 4 × Fin 2 × Bool)
  initial := (false, (⟨0, by decide⟩, f0, false))
  act m g :=
    let learned := m.1
    let clk := m.2.1
    let prevAct := m.2.2.1
    let prevHit := m.2.2.2
    let nextLearned := if clk.val == 1 then !(g.2 == 1) else learned
    let nextNamed : Fin 4 × Fin 2 × Bool :=
      (clampFin4Succ clk, maskAct2 rfl g.1.2, g.2 == 1)
    let actChoice : Fin 2 :=
      if clk.val == 3 then
        if g.1.1.scalarMask.get ⟨0, by decide⟩ then
          let hasCue := (g.1.1.scalars.get ⟨0, by decide⟩).value == perceivingNegOne32
          if learned != hasCue then f1 else f0
        else
          if prevHit then prevAct else otherFin2 prevAct
      else f0
    (actChoice, (nextLearned, nextNamed))

theorem perceivingWindow1Rival_withinBound :
    (perceivingStreamTrial v2WireFactory).WithinBound perceivingWindow1Rival := by
  have hBits := v2StateBits_ge_eight (AgentConfig.forWire perceivingProbeWireInterface)
  have hPow : 32 ≤ 2 ^ v2StateBits (AgentConfig.forWire perceivingProbeWireInterface) :=
    (by decide : 32 ≤ 2 ^ 8).trans (Nat.pow_le_pow_right (by decide) hBits)
  let code : Bool × (Fin 4 × Fin 2 × Bool) → Nat := fun m =>
    (if m.1 then 16 else 0) + m.2.1.val * 4 + m.2.2.1.val * 2 + (if m.2.2.2 then 1 else 0)
  have hLt : ∀ m, code m < 32 := by
    rintro ⟨l, ⟨c, hc⟩, ⟨a, ha⟩, h⟩
    cases l <;> cases h <;> dsimp only [code] <;>
      simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
  refine ⟨⟨fun m => ⟨code m, Nat.lt_of_lt_of_le (hLt m) hPow⟩, ?_⟩⟩
  rintro ⟨l1, ⟨c1, hc1⟩, ⟨a1, ha1⟩, h1⟩ ⟨l2, ⟨c2, hc2⟩, ⟨a2, ha2⟩, h2⟩ heq
  have hv : code (l1, ⟨c1, hc1⟩, ⟨a1, ha1⟩, h1) = code (l2, ⟨c2, hc2⟩, ⟨a2, ha2⟩, h2) :=
    congrArg Fin.val heq
  dsimp only [code] at hv
  cases l1 <;> cases l2 <;> cases h1 <;> cases h2 <;>
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add, Nat.add_zero] at hv <;>
    try omega
  · have hc : c1 = c2 := by omega
    have ha : a1 = a2 := by omega
    subst hc; subst ha; rfl
  · have hc : c1 = c2 := by omega
    have ha : a1 = a2 := by omega
    subst hc; subst ha; rfl
  · have hc : c1 = c2 := by omega
    have ha : a1 = a2 := by omega
    subst hc; subst ha; rfl
  · have hc : c1 = c2 := by omega
    have ha : a1 = a2 := by omega
    subst hc; subst ha; rfl

theorem perceivingWindow1Rival_not_freezesOnTrial :
    ¬ FreezesOnTrial (perceivingStreamTrial v2WireFactory) perceivingWindow1Rival 3 := by
  intro hFroz
  obtain ⟨adv, hLaw⟩ := hFroz (.inr (f0, f0))
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ List.mem_cons_self))))
  let obsE : WireStreamObs perceivingProbeWireInterface :=
    (perceivingEmptyObs, ActionMask.all perceivingProbeInterface.maxActions)
  have h0 := hLaw 0 (obsE, 0)
  have h1 := hLaw 0 (obsE, 1)
  have hEq := congrArg (fun m => m.2.2.2) (h0.trans h1.symm)
  exact Bool.false_ne_true hEq

private theorem perceivingWindow1Rival_clk3
    (M : Member (WireStreamObs perceivingProbeWireInterface) (Fin 2)) :
    (M.run perceivingWindow1Rival 3).2.2.1 = ⟨3, by decide⟩ := by
  have h1 : (M.run perceivingWindow1Rival 1).2.2.1 = ⟨1, by decide⟩ := rfl
  have h2 : (M.run perceivingWindow1Rival 2).2.2.1 = ⟨2, by decide⟩ := by
    rw [run_succ_snd M perceivingWindow1Rival 1]
    change clampFin4Succ (M.run perceivingWindow1Rival 1).2.2.1 = ⟨2, by decide⟩
    rw [h1]; rfl
  rw [run_succ_snd M perceivingWindow1Rival 2]
  change clampFin4Succ (M.run perceivingWindow1Rival 2).2.2.1 = ⟨3, by decide⟩
  rw [h2]; rfl

theorem perceivingWindow1Rival_nonVacuousDeclaredWindowFrozen :
    NonVacuousDeclaredWindowFrozenOnTrial
      (perceivingStreamTrial v2WireFactory) perceivingWindow1Rival 3 1 := by
  let law : (Fin 4 × Fin 2 × Bool) → Bool →
      WireStreamObs perceivingProbeWireInterface × Rat → (Fin 4 × Fin 2 × Bool) :=
    fun n _ g => (clampFin4Succ n.1, maskAct2 rfl g.1.2, g.2 == 1)
  let keeps : StreamKeepsOnly perceivingWindow1Rival Bool (Fin 4 × Fin 2 × Bool) law :=
    { learned := Prod.fst
      named := Prod.snd
      isSealed := fun _ _ h => Prod.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
      lawful := fun _ _ => rfl }
  refine ⟨Bool, Fin 4 × Fin 2 × Bool, law, keeps,
    ⟨(false, (⟨0, by decide⟩, f0, false)), (true, (⟨0, by decide⟩, f0, false)),
      Bool.false_ne_true⟩, ?_, ?_⟩
  · intro l n0 first second later hAgree
    have hClk : ∀ t,
        (streamAuxDriven law l n0 first t).1 = (streamAuxDriven law l n0 second t).1 := by
      intro t
      induction t with
      | zero => rfl
      | succ t ih => exact congrArg clampFin4Succ ih
    cases later with
    | zero => rfl
    | succ k =>
      refine Prod.ext (hClk (k + 1)) ?_
      change (maskAct2 rfl (first k).1.2, (first k).2 == 1) =
        (maskAct2 rfl (second k).1.2, (second k).2 == 1)
      rw [hAgree k (Nat.lt_succ_self k) (Nat.le_refl (k + 1))]
  · intro i _ stream later
    let initM := (perceivingStreamTrial v2WireFactory).memoryAt perceivingWindow1Rival i 3
    let R := resumeAgent perceivingWindow1Rival initM
    have hStart : initM.2.1 = ⟨3, by decide⟩ :=
      perceivingWindow1Rival_clk3 (perceivingStreamMember i)
    have hInv : ∀ t,
        (agentDriven R stream t).1 = initM.1 ∧
        (agentDriven R stream t).2.1 = ⟨3, by decide⟩ := by
      intro t
      induction t with
      | zero => exact ⟨rfl, hStart⟩
      | succ t ih =>
        obtain ⟨hL, hC⟩ := ih
        refine ⟨?_, ?_⟩
        · change (if (agentDriven R stream t).2.1.val == 1 then !((stream t).2 == 1)
              else (agentDriven R stream t).1) = initM.1
          rw [hC, hL]; rfl
        · change clampFin4Succ (agentDriven R stream t).2.1 = ⟨3, by decide⟩
          rw [hC]; rfl
    exact (hInv later).1

theorem perceivingWindow1Rival_total :
    (perceivingStreamTrial v2WireFactory).totalStreamReward perceivingWindow1Rival = 12 := by
  have hInl : ∀ (t1 : Fin 2) (hasCue : Bool),
      (perceivingWindow1Rival.act
        ((perceivingStreamMember (.inl (t1, hasCue))).run perceivingWindow1Rival 5).2
        ((perceivingStreamObsOf hasCue,
          ActionMask.all perceivingProbeInterface.maxActions), 0)).1 =
        perceivingGoalAction (t1, hasCue) := by
    intro t1 hasCue
    rcases fin2_cases t1 with rfl | rfl <;> cases hasCue <;> rfl
  have hInr : ∀ (t1 t2 : Fin 2),
      let M := perceivingStreamMember (.inr (t1, t2))
      let obsE : WireStreamObs perceivingProbeWireInterface :=
        (perceivingEmptyObs, ActionMask.all perceivingProbeInterface.maxActions)
      (perceivingWindow1Rival.act (M.run perceivingWindow1Rival 4).2 (obsE, 0)).1 = t2 ∧
      (perceivingWindow1Rival.act (M.run perceivingWindow1Rival 6).2 (obsE, 0)).1 = t2 := by
    intro t1 t2
    rcases fin2_cases t1 with rfl | rfl <;> rcases fin2_cases t2 with rfl | rfl <;>
      exact ⟨rfl, rfl⟩
  rw [perceivingStream_total_formula v2WireFactory perceivingWindow1Rival]
  dsimp only
  have h00 := hInr f0 f0
  have h01 := hInr f0 f1
  have h10 := hInr f1 f0
  have h11 := hInr f1 f1
  rw [hInl f0 false, hInl f0 true, hInl f1 false, hInl f1 true,
    h00.1, h00.2, h01.1, h01.2, h10.1, h10.2, h11.1, h11.2]
  simp only [perceivingGoalAction, otherFin2, f0, f1]
  norm_num

theorem v2WireFactory_perceivingStream_sharp_window1 :
    ¬ (beatsWindowedStoppingStream 1).holds (perceivingStreamTrial v2WireFactory) ∧
      ¬ (beatsDeclaredWindowStoppingStream 1).holds (perceivingStreamTrial v2WireFactory) ∧
      (∀ B, KeepsNothing B →
        (perceivingStreamTrial v2WireFactory).totalStreamReward B <
          (perceivingStreamTrial v2WireFactory).totalStreamReward perceivingWindow1Rival) ∧
      (∀ B, FreezesOnTrial (perceivingStreamTrial v2WireFactory) B 3 →
        (perceivingStreamTrial v2WireFactory).totalStreamReward B <
          (perceivingStreamTrial v2WireFactory).totalStreamReward perceivingWindow1Rival) := by
  have hEq :
      (perceivingStreamTrial v2WireFactory).totalStreamReward perceivingWindow1Rival =
        (perceivingStreamTrial v2WireFactory).totalStreamReward
          (perceivingStreamTrial v2WireFactory).agent := by
    rw [perceivingWindow1Rival_total, v2WireFactory_perceivingStream_total]
  have hDecl := nonVacuousDeclaredWindowFrozenOnTrial_implies_declaredWindowFrozenOnTrial
    perceivingWindow1Rival_nonVacuousDeclaredWindowFrozen
  have hWin := declaredWindowFrozenOnTrial_implies_freezesWithRecentWindowOnTrial hDecl
  refine ⟨fun h => Rat.lt_irrefl (hEq ▸ h perceivingWindow1Rival
      perceivingWindow1Rival_withinBound hWin),
    fun h => Rat.lt_irrefl (hEq ▸ h perceivingWindow1Rival
      perceivingWindow1Rival_withinBound hDecl),
    fun B hK => by
      rw [perceivingStream_keepsNothing_total v2WireFactory B hK, perceivingWindow1Rival_total]
      decide,
    fun B hF => by
      have hLe := perceivingStream_freezes3_total_le v2WireFactory B hF
      rw [perceivingWindow1Rival_total]
      linarith⟩

private theorem rs_inr_pre3 (t1 : Fin 2)
    (B : Agent (WireStreamObs binaryProbeWireInterface) (Fin 2)) :
    ((regimeShiftStreamMember (.inr (t1, f0))).run B 2).2 =
      ((regimeShiftStreamMember (.inr (t1, f1))).run B 2).2 ∧
    ((regimeShiftStreamMember (.inr (t1, f0))).run B 3).2 =
      ((regimeShiftStreamMember (.inr (t1, f1))).run B 3).2 := by
  have hRun1 : (regimeShiftStreamMember (.inr (t1, f0))).run B 1 =
      (regimeShiftStreamMember (.inr (t1, f1))).run B 1 := rfl
  have hRun2 : (regimeShiftStreamMember (.inr (t1, f0))).run B 2 =
      (regimeShiftStreamMember (.inr (t1, f1))).run B 2 := by
    change (regimeShiftStreamMember (.inr (t1, f0))).next B
      ((regimeShiftStreamMember (.inr (t1, f0))).run B 1) =
      (regimeShiftStreamMember (.inr (t1, f1))).next B
      ((regimeShiftStreamMember (.inr (t1, f1))).run B 1)
    rw [hRun1]
    have hS1 := (regimeShiftStream_run_shape_inr (t1, f1) B).2.1
    unfold Member.next; rw [hS1]; cases _ == t1 <;> rfl
  have hMem2 : ((regimeShiftStreamMember (.inr (t1, f0))).run B 2).2 =
      ((regimeShiftStreamMember (.inr (t1, f1))).run B 2).2 :=
    congrArg Prod.snd hRun2
  refine ⟨hMem2, ?_⟩
  have hS20 := (regimeShiftStream_run_shape_inr (t1, f0) B).2.2.1
  have hS21 := (regimeShiftStream_run_shape_inr (t1, f1) B).2.2.1
  rw [run_succ_snd (regimeShiftStreamMember (.inr (t1, f0))),
    run_succ_snd (regimeShiftStreamMember (.inr (t1, f1))), hMem2, hS20, hS21]
  rfl

theorem regimeShiftStream_window1_total_le {AgentState : WireInterface → Type}
    (factory : PolyWireFactory AgentState)
    (B : Agent (WireStreamObs binaryProbeWireInterface) (Fin 2))
    (hWin : FreezesWithRecentWindowOnTrial (regimeShiftStreamTrial factory) B 3 1) :
    (regimeShiftStreamTrial factory).totalStreamReward B ≤ 2 := by
  let obsE : WireStreamObs binaryProbeWireInterface :=
    (regimeShiftEmptyObs, ActionMask.all binaryProbeInterface.maxActions)
  have hPair : ∀ t1 : Fin 2,
      (B.act ((regimeShiftStreamMember (.inr (t1, f0))).run B 6).2 (obsE, 0)).1 =
        (B.act ((regimeShiftStreamMember (.inr (t1, f1))).run B 6).2 (obsE, 0)).1 ∧
      (B.act ((regimeShiftStreamMember (.inr (t1, f0))).run B 9).2 (obsE, 0)).1 =
        (B.act ((regimeShiftStreamMember (.inr (t1, f1))).run B 9).2 (obsE, 0)).1 := by
    intro t1
    have hIn : Sum.inr (t1, f0) ∈ regimeShiftCounted := by
      rcases fin2_cases t1 with rfl | rfl <;> decide
    have hF := hWin (.inr (t1, f0)) hIn
    have hPre := rs_inr_pre3 t1 B
    let M0 := regimeShiftStreamMember (.inr (t1, f0))
    let M1 := regimeShiftStreamMember (.inr (t1, f1))
    obtain ⟨_, _, _, _, _, h50, h60, _, h80, h90, _, _⟩ :=
      regimeShiftStream_run_shape_inr (t1, f0) B
    obtain ⟨_, _, _, _, _, h51, h61, _, h81, h91, _, _⟩ :=
      regimeShiftStream_run_shape_inr (t1, f1) B
    have hA2Eq : (B.act (M0.run B 2).2 (obsE, 0)).1 = (B.act (M1.run B 2).2 (obsE, 0)).1 :=
      congrArg (fun m => (B.act m (obsE, 0)).1) hPre.1
    have hPer5 : (M0.observe (M0.run B 5).1, M0.reward (M0.run B 5).1) =
        (M1.observe (M1.run B 5).1, M1.reward (M1.run B 5).1) := by
      rw [h50, h51]
      dsimp only [M0, M1, obsE] at hA2Eq ⊢
      rw [hA2Eq]
      rfl
    have hPer60 : (M0.observe (M0.run B 6).1, M0.reward (M0.run B 6).1) = (obsE, 0) := by
      rw [h60]; rfl
    have hPer61 : (M1.observe (M1.run B 6).1, M1.reward (M1.run B 6).1) = (obsE, 0) := by
      rw [h61]; rfl
    have hAct6 : (B.act (M0.run B 6).2 (obsE, 0)).1 = (B.act (M1.run B 6).2 (obsE, 0)).1 := by
      have hStep := freezesWithRecentWindowAfterMemory_action_eq_of_recent_eq
        (M₁ := M0) (M₂ := M1) (cutoff := 3) (window := 1) (later := 3) hF hPre.2
        fun k hle hwin => by
          rcases (by omega : k = 2 ∨ k = 3) with rfl | rfl
          · exact hPer5
          · exact hPer60.trans hPer61.symm
      change (B.act (M0.run B 6).2 (M0.observe (M0.run B 6).1, M0.reward (M0.run B 6).1)).1 =
        (B.act (M1.run B 6).2 (M1.observe (M1.run B 6).1, M1.reward (M1.run B 6).1)).1 at hStep
      rw [hPer60, hPer61] at hStep
      exact hStep
    have hPer8 : (M0.observe (M0.run B 8).1, M0.reward (M0.run B 8).1) =
        (M1.observe (M1.run B 8).1, M1.reward (M1.run B 8).1) := by
      rw [h80, h81]
      dsimp only [M0, M1, obsE] at hAct6 ⊢
      rw [hAct6]
      rfl
    have hPer90 : (M0.observe (M0.run B 9).1, M0.reward (M0.run B 9).1) = (obsE, 0) := by
      rw [h90]; rfl
    have hPer91 : (M1.observe (M1.run B 9).1, M1.reward (M1.run B 9).1) = (obsE, 0) := by
      rw [h91]; rfl
    have hAct9 : (B.act (M0.run B 9).2 (obsE, 0)).1 = (B.act (M1.run B 9).2 (obsE, 0)).1 := by
      have hStep := freezesWithRecentWindowAfterMemory_action_eq_of_recent_eq
        (M₁ := M0) (M₂ := M1) (cutoff := 3) (window := 1) (later := 6) hF hPre.2
        fun k hle hwin => by
          rcases (by omega : k = 5 ∨ k = 6) with rfl | rfl
          · exact hPer8
          · exact hPer90.trans hPer91.symm
      change (B.act (M0.run B 9).2 (M0.observe (M0.run B 9).1, M0.reward (M0.run B 9).1)).1 =
        (B.act (M1.run B 9).2 (M1.observe (M1.run B 9).1, M1.reward (M1.run B 9).1)).1 at hStep
      rw [hPer90, hPer91] at hStep
      exact hStep
    exact ⟨hAct6, hAct9⟩
  rw [regimeShiftStream_total_formula factory B]
  dsimp only
  have h0 := hPair f0
  have h1 := hPair f1
  dsimp only [obsE] at h0 h1
  rw [← (rs_inr_pre3 f0 B).1, ← (rs_inr_pre3 f1 B).1,
    ← h0.1, ← h0.2, ← h1.1, ← h1.2,
    fin2_pair_sum_zero 1, fin2_pair_sum_zero 1, fin2_pair_sum_zero 1,
    fin2_pair_sum_zero 1, fin2_pair_sum_zero 1, fin2_pair_sum_zero 1]
  linarith [
    f1r_le_one (B.act ((regimeShiftStreamMember (.inl f0)).run B 2).2 (obsE, 0)).1 f0,
    f1r_le_one (B.act ((regimeShiftStreamMember (.inl f1)).run B 2).2 (obsE, 0)).1 f1]

theorem regimeShiftStream_perceptWindow_total_le {AgentState : WireInterface → Type}
    (factory : PolyWireFactory AgentState)
    (B : Agent (WireStreamObs binaryProbeWireInterface) (Fin 2))
    (hPer : PerceptWindowFrozenOnTrial (regimeShiftStreamTrial factory) B 3) :
    (regimeShiftStreamTrial factory).totalStreamReward B ≤ 2 := by
  obtain ⟨win, hWin⟩ := hPer
  let obsE : WireStreamObs binaryProbeWireInterface :=
    (regimeShiftEmptyObs, ActionMask.all binaryProbeInterface.maxActions)
  have hPair : ∀ t1 : Fin 2,
      (B.act ((regimeShiftStreamMember (.inr (t1, f0))).run B 6).2 (obsE, 0)).1 =
        (B.act ((regimeShiftStreamMember (.inr (t1, f1))).run B 6).2 (obsE, 0)).1 ∧
      (B.act ((regimeShiftStreamMember (.inr (t1, f0))).run B 9).2 (obsE, 0)).1 =
        (B.act ((regimeShiftStreamMember (.inr (t1, f1))).run B 9).2 (obsE, 0)).1 := by
    intro t1
    have hIn : Sum.inr (t1, f0) ∈ regimeShiftCounted := by
      rcases fin2_cases t1 with rfl | rfl <;> decide
    have hWinT := hWin (.inr (t1, f0)) hIn
    have hPre := rs_inr_pre3 t1 B
    let M0 := regimeShiftStreamMember (.inr (t1, f0))
    let M1 := regimeShiftStreamMember (.inr (t1, f1))
    obtain ⟨_, _, _, h30, h40, h50, h60, h70, h80, h90, _, _⟩ :=
      regimeShiftStream_run_shape_inr (t1, f0) B
    obtain ⟨_, _, _, h31, h41, h51, h61, h71, h81, h91, _, _⟩ :=
      regimeShiftStream_run_shape_inr (t1, f1) B
    have hA2Eq : (B.act (M0.run B 2).2 (obsE, 0)).1 = (B.act (M1.run B 2).2 (obsE, 0)).1 :=
      congrArg (fun m => (B.act m (obsE, 0)).1) hPre.1
    have hObs3 : M0.observe (M0.run B 3).1 = M1.observe (M1.run B 3).1 := by
      rw [h30, h31]
      dsimp only [M0, M1, obsE] at hA2Eq ⊢
      rw [hA2Eq]
      cases ((B.act ((regimeShiftStreamMember (.inr (t1, f1))).run B 2).2 (obsE, 0)).1 == f0) <;>
        cases ((B.act ((regimeShiftStreamMember (.inr (t1, f1))).run B 2).2 (obsE, 0)).1 == f1) <;>
        rfl
    have hObs4 : M0.observe (M0.run B 4).1 = M1.observe (M1.run B 4).1 := by
      rw [h40, h41]
      dsimp only [M0, M1, obsE] at hA2Eq ⊢
      rw [hA2Eq]
      cases ((B.act ((regimeShiftStreamMember (.inr (t1, f1))).run B 2).2 (obsE, 0)).1 == f0) <;>
        cases ((B.act ((regimeShiftStreamMember (.inr (t1, f1))).run B 2).2 (obsE, 0)).1 == f1) <;>
        rfl
    have hObs5 : M0.observe (M0.run B 5).1 = M1.observe (M1.run B 5).1 := by
      rw [h50, h51]
      dsimp only [M0, M1, obsE] at hA2Eq ⊢
      rw [hA2Eq]
      rfl
    have hPer60 : (M0.observe (M0.run B 6).1, M0.reward (M0.run B 6).1) = (obsE, 0) := by
      rw [h60]; rfl
    have hPer61 : (M1.observe (M1.run B 6).1, M1.reward (M1.run B 6).1) = (obsE, 0) := by
      rw [h61]; rfl
    have hAct6 : (B.act (M0.run B 6).2 (obsE, 0)).1 = (B.act (M1.run B 6).2 (obsE, 0)).1 := by
      have hStep := freezesWithStreamWindowAfterMemory_action_eq_of_obs_eq
        (M₁ := M0) (M₂ := M1) (cutoff := 3) (later := 3) hWinT hPre.2
        (fun k hk => by
          rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
          · exact hObs3
          · exact hObs4
          · exact hObs5)
        (hPer60.trans hPer61.symm)
      change (B.act (M0.run B 6).2 (M0.observe (M0.run B 6).1, M0.reward (M0.run B 6).1)).1 =
        (B.act (M1.run B 6).2 (M1.observe (M1.run B 6).1, M1.reward (M1.run B 6).1)).1 at hStep
      rw [hPer60, hPer61] at hStep
      exact hStep
    have hObs7 : M0.observe (M0.run B 7).1 = M1.observe (M1.run B 7).1 := by
      rw [h70, h71]
      dsimp only [M0, M1, obsE] at hAct6 ⊢
      rw [hAct6]
      cases ((B.act ((regimeShiftStreamMember (.inr (t1, f1))).run B 6).2 (obsE, 0)).1 == f0) <;>
        cases ((B.act ((regimeShiftStreamMember (.inr (t1, f1))).run B 6).2 (obsE, 0)).1 == f1) <;>
        rfl
    have hObs8 : M0.observe (M0.run B 8).1 = M1.observe (M1.run B 8).1 := by
      rw [h80, h81]
      dsimp only [M0, M1, obsE] at hAct6 ⊢
      rw [hAct6]
      rfl
    have hPer90 : (M0.observe (M0.run B 9).1, M0.reward (M0.run B 9).1) = (obsE, 0) := by
      rw [h90]; rfl
    have hPer91 : (M1.observe (M1.run B 9).1, M1.reward (M1.run B 9).1) = (obsE, 0) := by
      rw [h91]; rfl
    have hAct9 : (B.act (M0.run B 9).2 (obsE, 0)).1 = (B.act (M1.run B 9).2 (obsE, 0)).1 := by
      have hStep := freezesWithStreamWindowAfterMemory_action_eq_of_obs_eq
        (M₁ := M0) (M₂ := M1) (cutoff := 3) (later := 6) hWinT hPre.2
        (fun k hk => by
          rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5) with
            rfl | rfl | rfl | rfl | rfl | rfl
          · exact hObs3
          · exact hObs4
          · exact hObs5
          · exact congrArg Prod.fst (hPer60.trans hPer61.symm)
          · exact hObs7
          · exact hObs8)
        (hPer90.trans hPer91.symm)
      change (B.act (M0.run B 9).2 (M0.observe (M0.run B 9).1, M0.reward (M0.run B 9).1)).1 =
        (B.act (M1.run B 9).2 (M1.observe (M1.run B 9).1, M1.reward (M1.run B 9).1)).1 at hStep
      rw [hPer90, hPer91] at hStep
      exact hStep
    exact ⟨hAct6, hAct9⟩
  rw [regimeShiftStream_total_formula factory B]
  dsimp only
  have h0 := hPair f0
  have h1 := hPair f1
  dsimp only [obsE] at h0 h1
  rw [← (rs_inr_pre3 f0 B).1, ← (rs_inr_pre3 f1 B).1,
    ← h0.1, ← h0.2, ← h1.1, ← h1.2,
    fin2_pair_sum_zero 1, fin2_pair_sum_zero 1, fin2_pair_sum_zero 1,
    fin2_pair_sum_zero 1, fin2_pair_sum_zero 1, fin2_pair_sum_zero 1]
  linarith [
    f1r_le_one (B.act ((regimeShiftStreamMember (.inl f0)).run B 2).2 (obsE, 0)).1 f0,
    f1r_le_one (B.act ((regimeShiftStreamMember (.inl f1)).run B 2).2 (obsE, 0)).1 f1]

theorem v2WireFactory_regimeShiftStream_beatsWindowedStopping_one :
    (beatsWindowedStoppingStream 1).holds (regimeShiftStreamTrial v2WireFactory) := by
  intro B _ hWin
  have hLe := regimeShiftStream_window1_total_le v2WireFactory B hWin
  rw [v2WireFactory_regimeShiftStream_total]
  linarith

theorem v2WireFactory_regimeShiftStream_beatsDeclaredWindowStopping_one :
    (beatsDeclaredWindowStoppingStream 1).holds (regimeShiftStreamTrial v2WireFactory) :=
  beatsWindowedStoppingStream_implies_beatsDeclaredWindowStoppingStream
    v2WireFactory_regimeShiftStream_beatsWindowedStopping_one

theorem v2WireFactory_regimeShiftStream_beatsPerceptWindowStopping :
    beatsPerceptWindowStoppingStream.holds (regimeShiftStreamTrial v2WireFactory) := by
  intro B _ hPer
  have hLe := regimeShiftStream_perceptWindow_total_le v2WireFactory B hPer
  rw [v2WireFactory_regimeShiftStream_total]
  linarith

def regimeShiftWindow2Rival :
    Agent (WireStreamObs binaryProbeWireInterface) (Fin 2) where
  Memory := Bool × (Fin 4 × (Fin 2 × Bool) × (Fin 2 × Bool))
  initial := (false, (⟨0, by decide⟩, (f0, false), (f0, false)))
  act m g :=
    let learned := m.1
    let clk := m.2.1
    let prev1 := m.2.2.1
    let prev2 := m.2.2.2
    let nextLearned := if clk.val == 1 then !(g.2 == 1) else learned
    let curSlot : Fin 2 × Bool := (maskAct2 rfl g.1.2, g.2 == 1)
    let nextNamed : Fin 4 × (Fin 2 × Bool) × (Fin 2 × Bool) :=
      (clampFin4Succ clk, curSlot, prev1)
    let actChoice : Fin 2 :=
      if clk.val == 2 then (if learned then f1 else f0)
      else if clk.val == 3 then (if prev2.2 then prev2.1 else otherFin2 prev2.1)
      else f0
    (actChoice, (nextLearned, nextNamed))

theorem regimeShiftWindow2Rival_withinBound :
    (regimeShiftStreamTrial v2WireFactory).WithinBound regimeShiftWindow2Rival := by
  have hBits := v2StateBits_ge_eight (AgentConfig.forWire binaryProbeWireInterface)
  have hPow : 128 ≤ 2 ^ v2StateBits (AgentConfig.forWire binaryProbeWireInterface) :=
    (by decide : 128 ≤ 2 ^ 8).trans (Nat.pow_le_pow_right (by decide) hBits)
  let slotCode : Fin 2 × Bool → Nat := fun s => s.1.val * 2 + (if s.2 then 1 else 0)
  let code : Bool × (Fin 4 × (Fin 2 × Bool) × (Fin 2 × Bool)) → Nat := fun m =>
    (if m.1 then 64 else 0) + m.2.1.val * 16 + slotCode m.2.2.1 * 4 + slotCode m.2.2.2
  have hSlotLt : ∀ s, slotCode s < 4 := by
    rintro ⟨⟨a, ha⟩, b⟩
    cases b <;> dsimp only [slotCode] <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
  have hSlotInj : ∀ s₁ s₂, slotCode s₁ = slotCode s₂ → s₁ = s₂ := by
    rintro ⟨⟨a1, ha1⟩, b1⟩ ⟨⟨a2, ha2⟩, b2⟩ h
    dsimp only [slotCode] at h
    cases b1 <;> cases b2 <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h <;>
      try omega
    · have ha : a1 = a2 := by omega
      subst ha; rfl
    · have ha : a1 = a2 := by omega
      subst ha; rfl
  have hLt : ∀ m, code m < 128 := by
    rintro ⟨l, ⟨c, hc⟩, s1, s2⟩
    have hs1 := hSlotLt s1
    have hs2 := hSlotLt s2
    cases l <;> dsimp only [code] <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
  refine ⟨⟨fun m => ⟨code m, Nat.lt_of_lt_of_le (hLt m) hPow⟩, ?_⟩⟩
  rintro ⟨l1, ⟨c1, hc1⟩, s11, s12⟩ ⟨l2, ⟨c2, hc2⟩, s21, s22⟩ heq
  have hv : code (l1, ⟨c1, hc1⟩, s11, s12) = code (l2, ⟨c2, hc2⟩, s21, s22) :=
    congrArg Fin.val heq
  have h11 := hSlotLt s11
  have h12 := hSlotLt s12
  have h21 := hSlotLt s21
  have h22 := hSlotLt s22
  dsimp only [code] at hv
  cases l1 <;> cases l2 <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hv <;>
    try omega
  · have hc : c1 = c2 := by omega
    have hs1 : s11 = s21 := hSlotInj s11 s21 (by omega)
    have hs2 : s12 = s22 := hSlotInj s12 s22 (by omega)
    subst hc; subst hs1; subst hs2; rfl
  · have hc : c1 = c2 := by omega
    have hs1 : s11 = s21 := hSlotInj s11 s21 (by omega)
    have hs2 : s12 = s22 := hSlotInj s12 s22 (by omega)
    subst hc; subst hs1; subst hs2; rfl

theorem regimeShiftWindow2Rival_not_freezesOnTrial :
    ¬ FreezesOnTrial (regimeShiftStreamTrial v2WireFactory) regimeShiftWindow2Rival 3 := by
  intro hFroz
  obtain ⟨adv, hLaw⟩ := hFroz (.inr (f0, f0))
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  let obsE : WireStreamObs binaryProbeWireInterface :=
    (regimeShiftEmptyObs, ActionMask.all binaryProbeInterface.maxActions)
  have h0 := hLaw 0 (obsE, 0)
  have h1 := hLaw 0 (obsE, 1)
  have hEq := congrArg (fun m => m.2.2.1.2) (h0.trans h1.symm)
  exact Bool.false_ne_true hEq

private theorem regimeShiftWindow2Rival_clk3
    (M : Member (WireStreamObs binaryProbeWireInterface) (Fin 2)) :
    (M.run regimeShiftWindow2Rival 3).2.2.1 = ⟨3, by decide⟩ := by
  have h1 : (M.run regimeShiftWindow2Rival 1).2.2.1 = ⟨1, by decide⟩ := rfl
  have h2 : (M.run regimeShiftWindow2Rival 2).2.2.1 = ⟨2, by decide⟩ := by
    rw [run_succ_snd M regimeShiftWindow2Rival 1]
    change clampFin4Succ (M.run regimeShiftWindow2Rival 1).2.2.1 = ⟨2, by decide⟩
    rw [h1]; rfl
  rw [run_succ_snd M regimeShiftWindow2Rival 2]
  change clampFin4Succ (M.run regimeShiftWindow2Rival 2).2.2.1 = ⟨3, by decide⟩
  rw [h2]; rfl

theorem regimeShiftWindow2Rival_nonVacuousDeclaredWindowFrozen :
    NonVacuousDeclaredWindowFrozenOnTrial
      (regimeShiftStreamTrial v2WireFactory) regimeShiftWindow2Rival 3 2 := by
  let law : (Fin 4 × (Fin 2 × Bool) × (Fin 2 × Bool)) → Bool →
      WireStreamObs binaryProbeWireInterface × Rat →
      (Fin 4 × (Fin 2 × Bool) × (Fin 2 × Bool)) :=
    fun n _ g => (clampFin4Succ n.1, (maskAct2 rfl g.1.2, g.2 == 1), n.2.1)
  let keeps : StreamKeepsOnly regimeShiftWindow2Rival Bool
      (Fin 4 × (Fin 2 × Bool) × (Fin 2 × Bool)) law :=
    { learned := Prod.fst
      named := Prod.snd
      isSealed := fun _ _ h => Prod.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
      lawful := fun _ _ => rfl }
  refine ⟨Bool, Fin 4 × (Fin 2 × Bool) × (Fin 2 × Bool), law, keeps,
    ⟨(false, (⟨0, by decide⟩, (f0, false), (f0, false))),
      (true, (⟨0, by decide⟩, (f0, false), (f0, false))), Bool.false_ne_true⟩, ?_, ?_⟩
  · intro l n0 first second later hAgree
    have hClk : ∀ t, (streamAuxDriven law l n0 first t).1 =
        (streamAuxDriven law l n0 second t).1 := by
      intro t
      induction t with
      | zero => rfl
      | succ t ih => exact congrArg clampFin4Succ ih
    cases later with
    | zero => rfl
    | succ k =>
      cases k with
      | zero =>
        refine Prod.ext (hClk 1) (Prod.ext ?_ rfl)
        change (maskAct2 rfl (first 0).1.2, (first 0).2 == 1) =
          (maskAct2 rfl (second 0).1.2, (second 0).2 == 1)
        rw [hAgree 0 (by decide) (by decide)]
      | succ k =>
        refine Prod.ext (hClk (k + 2)) (Prod.ext ?_ ?_)
        · change (maskAct2 rfl (first (k + 1)).1.2, (first (k + 1)).2 == 1) =
            (maskAct2 rfl (second (k + 1)).1.2, (second (k + 1)).2 == 1)
          rw [hAgree (k + 1) (by omega) (by omega)]
        · change (maskAct2 rfl (first k).1.2, (first k).2 == 1) =
            (maskAct2 rfl (second k).1.2, (second k).2 == 1)
          rw [hAgree k (by omega) (by omega)]
  · intro i _ stream later
    let initM := (regimeShiftStreamTrial v2WireFactory).memoryAt regimeShiftWindow2Rival i 3
    let R := resumeAgent regimeShiftWindow2Rival initM
    have hStart : initM.2.1 = ⟨3, by decide⟩ :=
      regimeShiftWindow2Rival_clk3 (regimeShiftStreamMember i)
    have hInv : ∀ t,
        (agentDriven R stream t).1 = initM.1 ∧
        (agentDriven R stream t).2.1 = ⟨3, by decide⟩ := by
      intro t
      induction t with
      | zero => exact ⟨rfl, hStart⟩
      | succ t ih =>
        obtain ⟨hL, hC⟩ := ih
        refine ⟨?_, ?_⟩
        · change (if (agentDriven R stream t).2.1.val == 1 then !((stream t).2 == 1)
              else (agentDriven R stream t).1) = initM.1
          rw [hC, hL]; rfl
        · change clampFin4Succ (agentDriven R stream t).2.1 = ⟨3, by decide⟩
          rw [hC]; rfl
    exact (hInv later).1

theorem regimeShiftWindow2Rival_total :
    (regimeShiftStreamTrial v2WireFactory).totalStreamReward regimeShiftWindow2Rival = 10 := by
  have hInl : ∀ t1 : Fin 2,
      (regimeShiftWindow2Rival.act
        ((regimeShiftStreamMember (.inl t1)).run regimeShiftWindow2Rival 2).2
        ((regimeShiftEmptyObs, ActionMask.all binaryProbeInterface.maxActions), 0)).1 = t1 := by
    intro t1; rcases fin2_cases t1 with rfl | rfl <;> rfl
  have hInr : ∀ t1 t2 : Fin 2,
      let M := regimeShiftStreamMember (.inr (t1, t2))
      let obsE : WireStreamObs binaryProbeWireInterface :=
        (regimeShiftEmptyObs, ActionMask.all binaryProbeInterface.maxActions)
      (regimeShiftWindow2Rival.act (M.run regimeShiftWindow2Rival 2).2 (obsE, 0)).1 = t1 ∧
      (regimeShiftWindow2Rival.act (M.run regimeShiftWindow2Rival 6).2 (obsE, 0)).1 = t2 ∧
      (regimeShiftWindow2Rival.act (M.run regimeShiftWindow2Rival 9).2 (obsE, 0)).1 = t2 := by
    intro t1 t2
    rcases fin2_cases t1 with rfl | rfl <;> rcases fin2_cases t2 with rfl | rfl <;>
      exact ⟨rfl, rfl, rfl⟩
  rw [regimeShiftStream_total_formula v2WireFactory regimeShiftWindow2Rival]
  dsimp only
  have h00 := hInr f0 f0
  have h01 := hInr f0 f1
  have h10 := hInr f1 f0
  have h11 := hInr f1 f1
  rw [hInl f0, hInl f1,
    h00.1, h00.2.1, h00.2.2, h01.1, h01.2.1, h01.2.2,
    h10.1, h10.2.1, h10.2.2, h11.1, h11.2.1, h11.2.2]
  simp only [f0, f1]
  norm_num

theorem v2WireFactory_regimeShiftStream_sharp_window2 :
    ¬ (beatsWindowedStoppingStream 2).holds (regimeShiftStreamTrial v2WireFactory) ∧
      ¬ (beatsDeclaredWindowStoppingStream 2).holds (regimeShiftStreamTrial v2WireFactory) := by
  have hEq :
      (regimeShiftStreamTrial v2WireFactory).totalStreamReward regimeShiftWindow2Rival =
        (regimeShiftStreamTrial v2WireFactory).totalStreamReward
          (regimeShiftStreamTrial v2WireFactory).agent := by
    rw [regimeShiftWindow2Rival_total, v2WireFactory_regimeShiftStream_total]
  have hDecl := nonVacuousDeclaredWindowFrozenOnTrial_implies_declaredWindowFrozenOnTrial
    regimeShiftWindow2Rival_nonVacuousDeclaredWindowFrozen
  have hWin := declaredWindowFrozenOnTrial_implies_freezesWithRecentWindowOnTrial hDecl
  exact ⟨fun h => Rat.lt_irrefl (hEq ▸ h regimeShiftWindow2Rival
      regimeShiftWindow2Rival_withinBound hWin),
    fun h => Rat.lt_irrefl (hEq ▸ h regimeShiftWindow2Rival
      regimeShiftWindow2Rival_withinBound hDecl)⟩

private theorem tenDoor_total_of_uniform_a2 {AgentState : WireInterface → Type}
    (factory : PolyWireFactory AgentState)
    (B : Agent (WireStreamObs tenDoorWireInterface) (Fin 10)) (a1 : Fin 10)
    (hA2 : ∀ target : Fin 10,
      (B.act ((tenDoorMember target).run B 2).2 (tenDoorAskObs, 0)).1 = a1) :
    (tenDoorStreamTrial factory).totalStreamReward B = -16 := by
  let a0 := (B.act B.initial (tenDoorAskObs, 0)).1
  have hEarn : ∀ target : Fin 10,
      (tenDoorStreamTrial factory).streamEarned B target =
        (if a0 == target then (1 : Rat) else -1) + (if a1 == target then (1 : Rat) else -1) := by
    intro target
    have h0 : ((tenDoorMember target).run B 0).1 = .ask := rfl
    have h1 : ((tenDoorMember target).run B 1).1 = if a0 == target then .hit else .miss := rfl
    have h2 : ((tenDoorMember target).run B 2).1 = .ask := tenDoorMember_ask target B 1
    have h3 : ((tenDoorMember target).run B 3).1 = if a1 == target then .hit else .miss := by
      change (tenDoorMember target).step ((tenDoorMember target).run B 2).1
        (B.act ((tenDoorMember target).run B 2).2
          ((tenDoorMember target).observe ((tenDoorMember target).run B 2).1,
            (tenDoorMember target).reward ((tenDoorMember target).run B 2).1)).1 = _
      rw [h2]
      change (if (B.act ((tenDoorMember target).run B 2).2 (tenDoorAskObs, 0)).1 == target
        then TenDoorState.hit else .miss) = _
      rw [hA2 target]
      rfl
    unfold StreamTrial.streamEarned StreamTrial.horizonSteps StreamTrial.stateAt
    change ([0, 1, 2, 3].map fun t =>
        (tenDoorMember target).reward ((tenDoorMember target).run B t).1).sum = _
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [h0, h1, h2, h3]
    have hR : ∀ b : Bool, (tenDoorMember target).reward (if b then .hit else .miss) =
        if b then (1 : Rat) else -1 := fun b => by cases b <;> rfl
    change 0 + ((tenDoorMember target).reward _ + (0 + ((tenDoorMember target).reward _ + 0))) = _
    rw [hR, hR]
    ring
  unfold StreamTrial.totalStreamReward
  change ((List.finRange 10).map fun target : Fin 10 =>
    (tenDoorStreamTrial factory).streamEarned B target).sum = -16
  rw [list_map_eq_of_forall (fun target _ => hEarn target)]
  have hFin : ∀ x : Fin 10,
      ((List.finRange 10).map fun target : Fin 10 =>
        if x == target then (1 : Rat) else -1).sum = -8 := by
    intro x
    fin_cases x <;> decide +kernel
  have hAdd : ∀ (xs : List (Fin 10)) (f g : Fin 10 → Rat),
      (xs.map fun x => f x + g x).sum = (xs.map f).sum + (xs.map g).sum := by
    intro xs f g
    induction xs with
    | nil => simp
    | cons x rest ih => simp only [List.map_cons, List.sum_cons, ih]; ring
  rw [hAdd, hFin a0, hFin a1]
  norm_num

theorem tenDoorStream_perceptWindow_total_eq {AgentState : WireInterface → Type}
    (factory : PolyWireFactory AgentState)
    (B : Agent (WireStreamObs tenDoorWireInterface) (Fin 10))
    (hPer : PerceptWindowFrozenOnTrial (tenDoorStreamTrial factory) B 1) :
    (tenDoorStreamTrial factory).totalStreamReward B = -16 := by
  obtain ⟨win, hWin⟩ := hPer
  let z0 : Fin 10 := ⟨0, by decide⟩
  have hWin0 := hWin z0 (List.mem_finRange z0)
  let a1 := (B.act ((tenDoorMember z0).run B 2).2 (tenDoorAskObs, 0)).1
  refine tenDoor_total_of_uniform_a2 factory B a1 fun target => ?_
  have hStep := freezesWithStreamWindowAfterMemory_action_eq_of_obs_eq
    (M₁ := tenDoorMember z0) (M₂ := tenDoorMember target)
    (cutoff := 1) (later := 1) hWin0 rfl
    (fun k _ => rfl)
    (by
      rw [tenDoorMember_ask z0 B 1, tenDoorMember_ask target B 1]; rfl)
  change (B.act ((tenDoorMember z0).run B 2).2
      ((tenDoorMember z0).observe ((tenDoorMember z0).run B 2).1,
        (tenDoorMember z0).reward ((tenDoorMember z0).run B 2).1)).1 =
    (B.act ((tenDoorMember target).run B 2).2
      ((tenDoorMember target).observe ((tenDoorMember target).run B 2).1,
        (tenDoorMember target).reward ((tenDoorMember target).run B 2).1)).1 at hStep
  rw [tenDoorMember_ask z0 B 1, tenDoorMember_ask target B 1] at hStep
  exact hStep.symm

theorem tenDoorStream_window0_total_eq {AgentState : WireInterface → Type}
    (factory : PolyWireFactory AgentState)
    (B : Agent (WireStreamObs tenDoorWireInterface) (Fin 10))
    (hWin : FreezesWithRecentWindowOnTrial (tenDoorStreamTrial factory) B 1 0) :
    (tenDoorStreamTrial factory).totalStreamReward B = -16 := by
  let z0 : Fin 10 := ⟨0, by decide⟩
  have hF := hWin z0 (List.mem_finRange z0)
  let a1 := (B.act ((tenDoorMember z0).run B 2).2 (tenDoorAskObs, 0)).1
  refine tenDoor_total_of_uniform_a2 factory B a1 fun target => ?_
  have hStep := freezesWithRecentWindowAfterMemory_action_eq_of_recent_eq
    (M₁ := tenDoorMember z0) (M₂ := tenDoorMember target)
    (cutoff := 1) (window := 0) (later := 1) hF rfl
    (fun k hle hwin => by
      have hk : k = 1 := by omega
      subst hk
      rw [tenDoorMember_ask z0 B 1, tenDoorMember_ask target B 1]
      rfl)
  change (B.act ((tenDoorMember z0).run B 2).2
      ((tenDoorMember z0).observe ((tenDoorMember z0).run B 2).1,
        (tenDoorMember z0).reward ((tenDoorMember z0).run B 2).1)).1 =
    (B.act ((tenDoorMember target).run B 2).2
      ((tenDoorMember target).observe ((tenDoorMember target).run B 2).1,
        (tenDoorMember target).reward ((tenDoorMember target).run B 2).1)).1 at hStep
  rw [tenDoorMember_ask z0 B 1, tenDoorMember_ask target B 1] at hStep
  exact hStep.symm

theorem v2WireFactory_tenDoorStream_beatsPerceptWindowStopping :
    beatsPerceptWindowStoppingStream.holds (tenDoorStreamTrial v2WireFactory) := by
  intro B _ hPer
  rw [tenDoorStream_perceptWindow_total_eq v2WireFactory B hPer, v2WireFactory_tenDoor_streamTotal]
  decide

theorem v2WireFactory_tenDoorStream_beatsWindowedStopping_zero :
    (beatsWindowedStoppingStream 0).holds (tenDoorStreamTrial v2WireFactory) := by
  intro B _ hWin
  rw [tenDoorStream_window0_total_eq v2WireFactory B hWin, v2WireFactory_tenDoor_streamTotal]
  decide

theorem v2WireFactory_tenDoorStream_beatsDeclaredWindowStopping_zero :
    (beatsDeclaredWindowStoppingStream 0).holds (tenDoorStreamTrial v2WireFactory) :=
  beatsWindowedStoppingStream_implies_beatsDeclaredWindowStoppingStream
    v2WireFactory_tenDoorStream_beatsWindowedStopping_zero

def tenDoorWindow1Rival :
    Agent (WireStreamObs tenDoorWireInterface) (Fin 10) where
  Memory := Bool × Bool
  initial := (false, true)
  act m g :=
    let actChoice : Fin 10 :=
      if m.2 then (if m.1 then ⟨2, by decide⟩ else ⟨0, by decide⟩) else ⟨1, by decide⟩
    (actChoice, (m.1, g.2 == 1))

theorem tenDoorWindow1Rival_withinBound :
    (tenDoorStreamTrial v2WireFactory).WithinBound tenDoorWindow1Rival := by
  have hBits := v2StateBits_ge_eight (AgentConfig.forWire tenDoorWireInterface)
  have hPow : 4 ≤ 2 ^ v2StateBits (AgentConfig.forWire tenDoorWireInterface) :=
    (by decide : 4 ≤ 2 ^ 8).trans (Nat.pow_le_pow_right (by decide) hBits)
  let code : Bool × Bool → Nat := fun m => (if m.1 then 2 else 0) + (if m.2 then 1 else 0)
  have hLt : ∀ m, code m < 4 := by rintro ⟨a, b⟩; cases a <;> cases b <;> decide
  refine ⟨⟨fun m => ⟨code m, Nat.lt_of_lt_of_le (hLt m) hPow⟩, ?_⟩⟩
  rintro ⟨a1, b1⟩ ⟨a2, b2⟩ heq
  have hv : code (a1, b1) = code (a2, b2) := congrArg Fin.val heq
  dsimp only [code] at hv
  cases a1 <;> cases b1 <;> cases a2 <;> cases b2 <;>
    simp only [Bool.false_eq_true, ↓reduceIte] at hv <;> first | rfl | omega

theorem tenDoorWindow1Rival_not_freezesOnTrial :
    ¬ FreezesOnTrial (tenDoorStreamTrial v2WireFactory) tenDoorWindow1Rival 1 := by
  intro hFroz
  obtain ⟨adv, hLaw⟩ := hFroz ⟨0, by decide⟩ (List.mem_finRange _)
  have h0 := hLaw 0 (tenDoorAskObs, 0)
  have h1 := hLaw 0 (tenDoorAskObs, 1)
  have hEq := congrArg Prod.snd (h0.trans h1.symm)
  exact Bool.false_ne_true hEq

theorem tenDoorWindow1Rival_nonVacuousDeclaredWindowFrozen :
    NonVacuousDeclaredWindowFrozenOnTrial
      (tenDoorStreamTrial v2WireFactory) tenDoorWindow1Rival 1 1 := by
  let law : Bool → Bool → WireStreamObs tenDoorWireInterface × Rat → Bool :=
    fun _ _ g => g.2 == 1
  let keeps : StreamKeepsOnly tenDoorWindow1Rival Bool Bool law :=
    { learned := Prod.fst
      named := Prod.snd
      isSealed := fun _ _ h => Prod.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
      lawful := fun _ _ => rfl }
  refine ⟨Bool, Bool, law, keeps, ⟨(false, false), (true, false), Bool.false_ne_true⟩, ?_, ?_⟩
  · intro l n0 first second later hAgree
    cases later with
    | zero => rfl
    | succ k =>
      change ((first k).2 == 1) = ((second k).2 == 1)
      rw [hAgree k (Nat.lt_succ_self k) (Nat.le_refl (k + 1))]
  · intro i _ stream later
    induction later with
    | zero => rfl
    | succ k ih => exact ih

theorem tenDoorWindow1Rival_total :
    (tenDoorStreamTrial v2WireFactory).totalStreamReward tenDoorWindow1Rival = -14 := by
  have hEarn : ∀ target : Fin 10,
      (tenDoorStreamTrial v2WireFactory).streamEarned tenDoorWindow1Rival target =
        (if (⟨0, by decide⟩ : Fin 10) == target then (1 : Rat) else -1) +
        (if ((⟨0, by decide⟩ : Fin 10) == target) || ((⟨1, by decide⟩ : Fin 10) == target)
          then (1 : Rat) else -1) := by
    intro target
    fin_cases target <;> decide +kernel
  unfold StreamTrial.totalStreamReward
  change ((List.finRange 10).map fun target : Fin 10 =>
    (tenDoorStreamTrial v2WireFactory).streamEarned tenDoorWindow1Rival target).sum = -14
  rw [list_map_eq_of_forall (fun target _ => hEarn target)]
  decide +kernel

theorem v2WireFactory_tenDoorStream_sharp_window1 :
    ¬ (beatsWindowedStoppingStream 1).holds (tenDoorStreamTrial v2WireFactory) ∧
      ¬ (beatsDeclaredWindowStoppingStream 1).holds (tenDoorStreamTrial v2WireFactory) := by
  have hEq :
      (tenDoorStreamTrial v2WireFactory).totalStreamReward tenDoorWindow1Rival =
        (tenDoorStreamTrial v2WireFactory).totalStreamReward
          (tenDoorStreamTrial v2WireFactory).agent := by
    rw [tenDoorWindow1Rival_total, v2WireFactory_tenDoor_streamTotal]
  have hDecl := nonVacuousDeclaredWindowFrozenOnTrial_implies_declaredWindowFrozenOnTrial
    tenDoorWindow1Rival_nonVacuousDeclaredWindowFrozen
  have hWin := declaredWindowFrozenOnTrial_implies_freezesWithRecentWindowOnTrial hDecl
  exact ⟨fun h => Rat.lt_irrefl (hEq ▸ h tenDoorWindow1Rival
      tenDoorWindow1Rival_withinBound hWin),
    fun h => Rat.lt_irrefl (hEq ▸ h tenDoorWindow1Rival
      tenDoorWindow1Rival_withinBound hDecl)⟩

theorem v2WireFactory_streamTrials_windowFreezing_summary :
    (streamPostcondition.Meets (perceivingStreamTrial v2WireFactory) ∧
      beatsPerceptWindowStoppingStream.holds (perceivingStreamTrial v2WireFactory) ∧
      (beatsWindowedStoppingStream 0).holds (perceivingStreamTrial v2WireFactory) ∧
      (beatsDeclaredWindowStoppingStream 0).holds (perceivingStreamTrial v2WireFactory) ∧
      ¬ (beatsWindowedStoppingStream 1).holds (perceivingStreamTrial v2WireFactory) ∧
      ¬ (beatsDeclaredWindowStoppingStream 1).holds (perceivingStreamTrial v2WireFactory)) ∧
    (streamPostcondition.Meets (regimeShiftStreamTrial v2WireFactory) ∧
      beatsPerceptWindowStoppingStream.holds (regimeShiftStreamTrial v2WireFactory) ∧
      (beatsWindowedStoppingStream 1).holds (regimeShiftStreamTrial v2WireFactory) ∧
      (beatsDeclaredWindowStoppingStream 1).holds (regimeShiftStreamTrial v2WireFactory) ∧
      ¬ (beatsWindowedStoppingStream 2).holds (regimeShiftStreamTrial v2WireFactory) ∧
      ¬ (beatsDeclaredWindowStoppingStream 2).holds (regimeShiftStreamTrial v2WireFactory)) ∧
    (streamPostcondition.Meets (tenDoorStreamTrial v2WireFactory) ∧
      beatsPerceptWindowStoppingStream.holds (tenDoorStreamTrial v2WireFactory) ∧
      (beatsWindowedStoppingStream 0).holds (tenDoorStreamTrial v2WireFactory) ∧
      (beatsDeclaredWindowStoppingStream 0).holds (tenDoorStreamTrial v2WireFactory) ∧
      ¬ (beatsWindowedStoppingStream 1).holds (tenDoorStreamTrial v2WireFactory) ∧
      ¬ (beatsDeclaredWindowStoppingStream 1).holds (tenDoorStreamTrial v2WireFactory)) :=
  ⟨⟨v2WireFactory_meets_streamPostcondition,
      v2WireFactory_perceivingStream_beatsPerceptWindowStopping,
      v2WireFactory_perceivingStream_beatsWindowedStopping_zero,
      v2WireFactory_perceivingStream_beatsDeclaredWindowStopping_zero,
      v2WireFactory_perceivingStream_sharp_window1.1,
      v2WireFactory_perceivingStream_sharp_window1.2.1⟩,
    ⟨v2WireFactory_regimeShift_meets_streamPostcondition,
      v2WireFactory_regimeShiftStream_beatsPerceptWindowStopping,
      v2WireFactory_regimeShiftStream_beatsWindowedStopping_one,
      v2WireFactory_regimeShiftStream_beatsDeclaredWindowStopping_one,
      v2WireFactory_regimeShiftStream_sharp_window2.1,
      v2WireFactory_regimeShiftStream_sharp_window2.2⟩,
    ⟨v2WireFactory_tenDoor_meets_streamPostcondition,
      v2WireFactory_tenDoorStream_beatsPerceptWindowStopping,
      v2WireFactory_tenDoorStream_beatsWindowedStopping_zero,
      v2WireFactory_tenDoorStream_beatsDeclaredWindowStopping_zero,
      v2WireFactory_tenDoorStream_sharp_window1.1,
      v2WireFactory_tenDoorStream_sharp_window1.2⟩⟩

end AcornVerif.Intent.StreamPostconditionWindow
