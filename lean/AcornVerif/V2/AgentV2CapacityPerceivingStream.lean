module

public import AcornVerif.Intent.StreamPostcondition
public import AcornVerif.V2.AgentV2CapacityMemory
public import AcornVerif.V2.AgentV2PerceivingFrame2
public import AcornVerif.V2.AgentV2RegimeShiftFrame2

@[expose] public section

namespace AcornVerif.V2.AgentV2CapacityPerceivingStream

open LeanIntent
open Acorn Acorn.Poly Acorn.Wire Acorn.V2.Agent
open AcornVerif.PolyKernel AcornVerif.NonInterference
open AcornVerif.Intent.Postcondition
open AcornVerif.Intent.StreamPostcondition
open AcornVerif.Intent.Frame2Implementation
open AcornVerif.V2.AgentV2Core AcornVerif.V2.AgentV2Frame2
open AcornVerif.V2.AgentV2PerceivingFrame2Select
open AcornVerif.V2.AgentV2PerceivingFrame2Worlds
open AcornVerif.V2.AgentV2PerceivingFrame2
open AcornVerif.V2.AgentV2RegimeShiftFrame2Worlds
open AcornVerif.V2.AgentV2RegimeShiftFrame2
open AcornVerif.V2.AgentV2CapacityMemory

def ratToReward32 (r : Rat) : Binary32 :=
  if r == 30 then b32_30
  else if r == -30 then b32_neg30
  else if r == 16 then b32_16
  else if r == -16 then b32_neg16
  else if r == 1 then Binary32.one
  else if r == -1 then Binary32.one.negate
  else Binary32.zero

theorem ratToReward32_zero : ratToReward32 0 = Binary32.zero := by decide
theorem ratToReward32_30 : ratToReward32 30 = b32_30 := by decide
theorem ratToReward32_neg30 : ratToReward32 (-30) = b32_neg30 := by decide
theorem ratToReward32_16 : ratToReward32 16 = b32_16 := by decide
theorem ratToReward32_neg16 : ratToReward32 (-16) = b32_neg16 := by decide
theorem ratToReward32_one : ratToReward32 1 = Binary32.one := by decide
theorem ratToReward32_negOne : ratToReward32 (-1) = Binary32.one.negate := by decide

abbrev WireStreamObs (w : WireInterface) : Type :=
  StructuredObs w.iface.maxTokens w.iface.maxScalars × ActionMask w.iface.maxActions

def wireFactoryStreamAgent {AgentState : WireInterface → Type}
    (factory : PolyWireFactory AgentState) (w : WireInterface)
    (hSig : w.iface.signalCount = 0) (seed : UInt64) :
    AcornVerif.Intent.WorldInterface.Agent (WireStreamObs w)
      (Fin w.iface.maxActions.word.toNat) where
  Memory := AgentState w
  initial := factory.init w seed
  act m g :=
    let p : PolyPercept w.iface :=
      ⟨g.1.1, g.1.2, ratToReward32 g.2, hSig ▸ Vector.replicate 0 Binary32.zero⟩
    let out := factory.step w m p
    (if p.available.allowed[out.1] = true then out.1 else p.available.firstLegal, out.2)

theorem wireFactoryStreamAgent_act_eq_poly {AgentState : WireInterface → Type}
    (factory : PolyWireFactory AgentState) (w : WireInterface)
    (hSig : w.iface.signalCount = 0) (seed : UInt64)
    (m : AgentState w) (g : WireStreamObs w × Rat) :
    (wireFactoryStreamAgent factory w hSig seed).act m g =
      (wireFactoryPolyAgent factory w seed).act m
        ⟨g.1.1, g.1.2, ratToReward32 g.2, hSig ▸ Vector.replicate 0 Binary32.zero⟩ := rfl

theorem constWireFactory_streamAgent_keepsNothing {AgentState : WireInterface → Type}
    (init : (w : WireInterface) → UInt64 → AgentState w)
    (wireEnv : WireInterface → Acorn.Wire.ResourceEnvelope)
    (w : WireInterface) (hSig : w.iface.signalCount = 0) (seed : UInt64) :
    KeepsNothing
      (wireFactoryStreamAgent (constWireFactory AgentState init wireEnv) w hSig seed) :=
  fun _ _ _ => rfl

theorem v2WireFactory_streamAgent_memoryWithin (w : WireInterface)
    (hSig : w.iface.signalCount = 0) (seed : UInt64) :
    StreamMemoryWithin (v2StateBits (AgentConfig.forWire w))
      (wireFactoryStreamAgent v2WireFactory w hSig seed) :=
  v2State_streamMemoryWithin (AgentConfig.forWire w)
    (wireFactoryStreamAgent v2WireFactory w hSig seed) rfl

theorem fin2_cases (x : Fin 2) : x = ⟨0, by decide⟩ ∨ x = ⟨1, by decide⟩ := by
  rcases x with ⟨v, hv⟩
  rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem fin2_pair_sum_zero (c : Rat) (x : Fin 2) :
    (if x == (⟨0, by decide⟩ : Fin 2) then c else -c) +
      (if x == (⟨1, by decide⟩ : Fin 2) then c else -c) = 0 := by
  rcases fin2_cases x with rfl | rfl <;> simp

theorem fin2_other_pair_sum_zero (c : Rat) (x t : Fin 2) :
    (if x == t then c else -c) +
      (if x == otherFin2 t then c else -c) = 0 := by
  rcases fin2_cases x with rfl | rfl <;> rcases fin2_cases t with rfl | rfl <;>
    simp [otherFin2]

inductive PerceivingStreamState where
  | ask
  | initCue
  | probeHit (a : Fin 2)
  | probeMiss (a : Fin 2)
  | cue0
  | cue1
  | cueAsk
  | finalHit
  | finalMiss
  deriving DecidableEq

def perceivingStreamObsOf (hasCue : Bool) : StructuredObs 1 0 :=
  if hasCue then perceivingCueObs perceivingCueToken else perceivingEmptyObs

def perceivingStreamMember (idx : Fin 2 × Bool) :
    Member (WireStreamObs perceivingProbeWireInterface) (Fin 2) where
  State := PerceivingStreamState
  start := if idx.2 then .initCue else .ask
  observe := fun
    | .ask => (perceivingEmptyObs, ActionMask.all perceivingProbeInterface.maxActions)
    | .initCue => (perceivingEmptyObs, ActionMask.all perceivingProbeInterface.maxActions)
    | .probeHit a => (perceivingEmptyObs, singletonMask2 (otherFin2 a))
    | .probeMiss a => (perceivingEmptyObs, singletonMask2 (otherFin2 a))
    | .cue0 => (perceivingStreamObsOf idx.2, ActionMask.all perceivingProbeInterface.maxActions)
    | .cue1 => (perceivingStreamObsOf idx.2, ActionMask.all perceivingProbeInterface.maxActions)
    | .cueAsk => (perceivingStreamObsOf idx.2, ActionMask.all perceivingProbeInterface.maxActions)
    | .finalHit =>
        (perceivingStreamObsOf idx.2, ActionMask.all perceivingProbeInterface.maxActions)
    | .finalMiss =>
        (perceivingStreamObsOf idx.2, ActionMask.all perceivingProbeInterface.maxActions)
  reward := fun
    | .probeHit _ => 30
    | .probeMiss _ => -30
    | .cue1 => -16
    | .finalHit => 30
    | .finalMiss => -30
    | _ => 0
  step := fun
    | .ask, a => if a == idx.1 then .probeHit a else .probeMiss a
    | .initCue, a => if a == idx.1 then .probeHit a else .probeMiss a
    | .probeHit _, _ => .cue0
    | .probeMiss _, _ => .cue0
    | .cue0, _ => .cue1
    | .cue1, _ => if idx.2 then .cueAsk else .ask
    | .cueAsk, a => if a == perceivingGoalAction idx then .finalHit else .finalMiss
    | .finalHit, _ => .cueAsk
    | .finalMiss, _ => .cueAsk
  goal := fun
    | .probeHit _ => true
    | .finalHit => true
    | _ => false

def perceivingCounted : List (Fin 2 × Bool) :=
  [(⟨0, by decide⟩, false), (⟨0, by decide⟩, true),
   (⟨1, by decide⟩, false), (⟨1, by decide⟩, true)]

theorem perceivingCounted_nodup : perceivingCounted.Nodup := by decide

def perceivingStreamTrial {AgentState : WireInterface → Type}
    (factory : PolyWireFactory AgentState) : StreamTrial where
  Obs := WireStreamObs perceivingProbeWireInterface
  Act := Fin 2
  Index := Fin 2 × Bool
  member := perceivingStreamMember
  counted := perceivingCounted
  length := 2
  horizon := 3
  lapses := 0
  stopStep := 1
  mode := .threeRivals
  WithinBound := StreamMemoryWithin (v2StateBits (AgentConfig.forWire perceivingProbeWireInterface))
  agent := wireFactoryStreamAgent factory perceivingProbeWireInterface rfl 0

theorem perceivingStreamMember_rewardMatchesGoal (idx : Fin 2 × Bool)
    (s : PerceivingStreamState) :
    0 < (perceivingStreamMember idx).reward s ↔ (perceivingStreamMember idx).goal s = true := by
  cases s <;> simp [perceivingStreamMember]

theorem perceivingStream_run_shape (idx : Fin 2 × Bool)
    (B : AcornVerif.Intent.WorldInterface.Agent
      (WireStreamObs perceivingProbeWireInterface) (Fin 2)) :
    let M := perceivingStreamMember idx
    let a0 := (B.act B.initial
      ((perceivingEmptyObs, ActionMask.all perceivingProbeInterface.maxActions), 0)).1
    let a4 := (B.act (M.run B 4).2
      ((perceivingStreamObsOf idx.2, ActionMask.all perceivingProbeInterface.maxActions), 0)).1
    (M.run B 0).1 = (if idx.2 then .initCue else .ask) ∧
    (M.run B 1).1 = (if a0 == idx.1 then .probeHit a0 else .probeMiss a0) ∧
    (M.run B 2).1 = .cue0 ∧
    (M.run B 3).1 = .cue1 ∧
    (M.run B 4).1 = (if idx.2 then .cueAsk else .ask) ∧
    (M.run B 5).1 =
      (if idx.2 then
        (if a4 == perceivingGoalAction idx then .finalHit else .finalMiss)
       else
        (if a4 == idx.1 then .probeHit a4 else .probeMiss a4)) := by
  rcases idx with ⟨t1, hasCue⟩
  intro M a0 a4
  have h0 : (M.run B 0).1 = if hasCue then .initCue else .ask := rfl
  have hObs0 : (M.observe (M.run B 0).1, M.reward (M.run B 0).1) =
      ((perceivingEmptyObs, ActionMask.all perceivingProbeInterface.maxActions), 0) := by
    rw [h0]; cases hasCue <;> rfl
  have h1 : (M.run B 1).1 = if a0 == t1 then .probeHit a0 else .probeMiss a0 := by
    change M.step (M.run B 0).1
      (B.act B.initial (M.observe (M.run B 0).1, M.reward (M.run B 0).1)).1 = _
    rw [hObs0, h0]
    cases hasCue <;> rfl
  have h2 : (M.run B 2).1 = .cue0 := by
    change M.step (M.run B 1).1 _ = .cue0
    rw [h1]
    cases a0 == t1 <;> rfl
  have h3 : (M.run B 3).1 = .cue1 := by
    change M.step (M.run B 2).1 _ = .cue1
    rw [h2]; rfl
  have h4 : (M.run B 4).1 = if hasCue then .cueAsk else .ask := by
    change M.step (M.run B 3).1 _ = _
    rw [h3]; rfl
  have hObs4 : (M.observe (M.run B 4).1, M.reward (M.run B 4).1) =
      ((perceivingStreamObsOf hasCue, ActionMask.all perceivingProbeInterface.maxActions), 0) := by
    rw [h4]; cases hasCue <;> rfl
  have h5 : (M.run B 5).1 =
      if hasCue then (if a4 == perceivingGoalAction (t1, hasCue) then .finalHit else .finalMiss)
      else (if a4 == t1 then .probeHit a4 else .probeMiss a4) := by
    change M.step (M.run B 4).1
      (B.act (M.run B 4).2 (M.observe (M.run B 4).1, M.reward (M.run B 4).1)).1 = _
    rw [hObs4, h4]
    cases hasCue <;> rfl
  exact ⟨h0, h1, h2, h3, h4, h5⟩

theorem perceivingStream_earned_eq (idx : Fin 2 × Bool)
    (B : AcornVerif.Intent.WorldInterface.Agent
      (WireStreamObs perceivingProbeWireInterface) (Fin 2)) :
    let M := perceivingStreamMember idx
    let a0 := (B.act B.initial
      ((perceivingEmptyObs, ActionMask.all perceivingProbeInterface.maxActions), 0)).1
    let a4 := (B.act (M.run B 4).2
      ((perceivingStreamObsOf idx.2, ActionMask.all perceivingProbeInterface.maxActions), 0)).1
    ((List.range 6).map fun t => M.reward (M.run B t).1).sum =
      (if a0 == idx.1 then (30 : Rat) else -30) + (-16) +
        (if a4 == perceivingGoalAction idx then (30 : Rat) else -30) := by
  intro M a0 a4
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := perceivingStream_run_shape idx B
  change M.reward (M.run B 0).1 + (M.reward (M.run B 1).1 + (M.reward (M.run B 2).1 +
    (M.reward (M.run B 3).1 + (M.reward (M.run B 4).1 + (M.reward (M.run B 5).1 + 0))))) = _
  rw [h0, h1, h2, h3, h4, h5]
  have hR0 : M.reward (if idx.2 then .initCue else .ask) = 0 := by cases idx.2 <;> rfl
  have hR1 : M.reward (if a0 == idx.1 then .probeHit a0 else .probeMiss a0) =
      if a0 == idx.1 then (30 : Rat) else -30 := by cases a0 == idx.1 <;> rfl
  have hR2 : M.reward .cue0 = 0 := rfl
  have hR3 : M.reward .cue1 = -16 := rfl
  have hR4 : M.reward (if idx.2 then .cueAsk else .ask) = 0 := by cases idx.2 <;> rfl
  have hR5 : M.reward (if idx.2 then
        (if a4 == perceivingGoalAction idx then .finalHit else .finalMiss)
       else
        (if a4 == idx.1 then .probeHit a4 else .probeMiss a4)) =
      if a4 == perceivingGoalAction idx then (30 : Rat) else -30 := by
    cases hc : idx.2
    · simp only [Bool.false_eq_true, ↓reduceIte, perceivingGoalAction, hc]
      cases a4 == idx.1 <;> rfl
    · simp only [↓reduceIte]
      cases a4 == perceivingGoalAction idx <;> rfl
  rw [hR0, hR1, hR2, hR3, hR4, hR5]
  ring

theorem perceivingStream_freezes1_total {AgentState : WireInterface → Type}
    (factory : PolyWireFactory AgentState)
    (B : AcornVerif.Intent.WorldInterface.Agent
      (WireStreamObs perceivingProbeWireInterface) (Fin 2))
    (hFroz : FreezesOnTrial (perceivingStreamTrial factory) B 1) :
    (perceivingStreamTrial factory).totalStreamReward B = -64 := by
  have hMem1 : ∀ idx₁ idx₂ : Fin 2 × Bool,
      ((perceivingStreamMember idx₁).run B 1).2 =
        ((perceivingStreamMember idx₂).run B 1).2 := by
    rintro ⟨t₁, c₁⟩ ⟨t₂, c₂⟩
    have hO₁ :
        ((perceivingStreamMember (t₁, c₁)).observe
            (perceivingStreamMember (t₁, c₁)).start,
          (perceivingStreamMember (t₁, c₁)).reward
            (perceivingStreamMember (t₁, c₁)).start) =
        ((perceivingEmptyObs, ActionMask.all perceivingProbeInterface.maxActions), 0) := by
      cases c₁ <;> rfl
    have hO₂ :
        ((perceivingStreamMember (t₂, c₂)).observe
            (perceivingStreamMember (t₂, c₂)).start,
          (perceivingStreamMember (t₂, c₂)).reward
            (perceivingStreamMember (t₂, c₂)).start) =
        ((perceivingEmptyObs, ActionMask.all perceivingProbeInterface.maxActions), 0) := by
      cases c₂ <;> rfl
    change (B.act B.initial _).2 = (B.act B.initial _).2
    exact congrArg (fun g => (B.act B.initial g).2) (hO₁.trans hO₂.symm)
  have hMem4Eq : ∀ hasCue : Bool,
      ((perceivingStreamMember (⟨0, by decide⟩, hasCue)).run B 4).2 =
        ((perceivingStreamMember (⟨1, by decide⟩, hasCue)).run B 4).2 := by
    intro hasCue
    have hIn : ((⟨0, by decide⟩ : Fin 2), hasCue) ∈ perceivingCounted := by
      cases hasCue <;> decide
    obtain ⟨adv, law⟩ := hFroz (⟨0, by decide⟩, hasCue) hIn
    have h1 := freezesAfterMemory_memoryAt (perceivingStreamMember (⟨0, by decide⟩, hasCue))
      B 1 law 3
    have hLaw1 : ∀ (later : Nat) (g : WireStreamObs perceivingProbeWireInterface × Rat),
        (B.act (advanceIter adv ((perceivingStreamMember (⟨1, by decide⟩, hasCue)).run B 1).2
            later) g).2 =
          adv (advanceIter adv ((perceivingStreamMember (⟨1, by decide⟩, hasCue)).run B 1).2
            later) := by
      rw [← hMem1 (⟨0, by decide⟩, hasCue) (⟨1, by decide⟩, hasCue)]
      exact law
    have h2 := freezesAfterMemory_memoryAt (perceivingStreamMember (⟨1, by decide⟩, hasCue))
      B 1 hLaw1 3
    rw [h1, h2, hMem1 (⟨0, by decide⟩, hasCue) (⟨1, by decide⟩, hasCue)]
  unfold StreamTrial.totalStreamReward StreamTrial.streamEarned StreamTrial.horizonSteps
    StreamTrial.stateAt
  simp only [perceivingStreamTrial, perceivingCounted, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero]
  change ((List.range 6).map fun t => (perceivingStreamMember (⟨0, by decide⟩, false)).reward
      ((perceivingStreamMember (⟨0, by decide⟩, false)).run B t).1).sum +
    (((List.range 6).map fun t => (perceivingStreamMember (⟨0, by decide⟩, true)).reward
      ((perceivingStreamMember (⟨0, by decide⟩, true)).run B t).1).sum +
    (((List.range 6).map fun t => (perceivingStreamMember (⟨1, by decide⟩, false)).reward
      ((perceivingStreamMember (⟨1, by decide⟩, false)).run B t).1).sum +
    ((List.range 6).map fun t => (perceivingStreamMember (⟨1, by decide⟩, true)).reward
      ((perceivingStreamMember (⟨1, by decide⟩, true)).run B t).1).sum)) = -64
  rw [perceivingStream_earned_eq (⟨0, by decide⟩, false) B,
    perceivingStream_earned_eq (⟨0, by decide⟩, true) B,
    perceivingStream_earned_eq (⟨1, by decide⟩, false) B,
    perceivingStream_earned_eq (⟨1, by decide⟩, true) B,
    ← hMem4Eq false, ← hMem4Eq true]
  let a0 := (B.act B.initial
    ((perceivingEmptyObs, ActionMask.all perceivingProbeInterface.maxActions), 0)).1
  let a4F := (B.act ((perceivingStreamMember (⟨0, by decide⟩, false)).run B 4).2
    ((perceivingStreamObsOf false, ActionMask.all perceivingProbeInterface.maxActions), 0)).1
  let a4T := (B.act ((perceivingStreamMember (⟨0, by decide⟩, true)).run B 4).2
    ((perceivingStreamObsOf true, ActionMask.all perceivingProbeInterface.maxActions), 0)).1
  have hS0 := fin2_pair_sum_zero 30 a0
  have hSF := fin2_pair_sum_zero 30 a4F
  have hST := fin2_pair_sum_zero 30 a4T
  have hG0F : perceivingGoalAction (⟨0, by decide⟩, false) = ⟨0, by decide⟩ := rfl
  have hG1F : perceivingGoalAction (⟨1, by decide⟩, false) = ⟨1, by decide⟩ := rfl
  have hG0T : perceivingGoalAction (⟨0, by decide⟩, true) = ⟨1, by decide⟩ := rfl
  have hG1T : perceivingGoalAction (⟨1, by decide⟩, true) = ⟨0, by decide⟩ := rfl
  rw [hG0F, hG1F, hG0T, hG1T]
  change ((if a0 == ⟨0, by decide⟩ then (30 : Rat) else -30) + -16 +
      (if a4F == ⟨0, by decide⟩ then (30 : Rat) else -30)) +
    (((if a0 == ⟨0, by decide⟩ then (30 : Rat) else -30) + -16 +
      (if a4T == ⟨1, by decide⟩ then (30 : Rat) else -30)) +
    (((if a0 == ⟨1, by decide⟩ then (30 : Rat) else -30) + -16 +
      (if a4F == ⟨1, by decide⟩ then (30 : Rat) else -30)) +
    ((if a0 == ⟨1, by decide⟩ then (30 : Rat) else -30) + -16 +
      (if a4T == ⟨0, by decide⟩ then (30 : Rat) else -30)))) = -64
  linarith

theorem perceivingStream_rewardDriven_total {AgentState : WireInterface → Type}
    (factory : PolyWireFactory AgentState)
    (B : AcornVerif.Intent.WorldInterface.Agent
      (WireStreamObs perceivingProbeWireInterface) (Fin 2))
    (hRD : RewardDriven B) :
    (perceivingStreamTrial factory).totalStreamReward B = -64 := by
  have hRewEq : ∀ (t1 : Fin 2) (u : Nat), u ≤ 4 →
      (perceivingStreamMember (t1, false)).reward
          ((perceivingStreamMember (t1, false)).run B u).1 =
        (perceivingStreamMember (t1, true)).reward
          ((perceivingStreamMember (t1, true)).run B u).1 := by
    intro t1 u hu
    obtain ⟨h0F, h1F, h2F, h3F, h4F, _⟩ := perceivingStream_run_shape (t1, false) B
    obtain ⟨h0T, h1T, h2T, h3T, h4T, _⟩ := perceivingStream_run_shape (t1, true) B
    rcases (by omega : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4)
      with rfl | rfl | rfl | rfl | rfl
    · rw [h0F, h0T]; rfl
    · rw [h1F, h1T]; rfl
    · rw [h2F, h2T]; rfl
    · rw [h3F, h3T]; rfl
    · rw [h4F, h4T]; rfl
  have hAct4Eq : ∀ t1 : Fin 2,
      (B.act ((perceivingStreamMember (t1, false)).run B 4).2
        ((perceivingStreamObsOf false, ActionMask.all perceivingProbeInterface.maxActions), 0)).1 =
      (B.act ((perceivingStreamMember (t1, true)).run B 4).2
        ((perceivingStreamObsOf true,
          ActionMask.all perceivingProbeInterface.maxActions), 0)).1 := by
    intro t1
    have hO4F : ((perceivingStreamMember (t1, false)).observe
        ((perceivingStreamMember (t1, false)).run B 4).1,
        (perceivingStreamMember (t1, false)).reward
        ((perceivingStreamMember (t1, false)).run B 4).1) =
        ((perceivingStreamObsOf false,
          ActionMask.all perceivingProbeInterface.maxActions), 0) := by
      rw [(perceivingStream_run_shape (t1, false) B).2.2.2.2.1]; rfl
    have hO4T : ((perceivingStreamMember (t1, true)).observe
        ((perceivingStreamMember (t1, true)).run B 4).1,
        (perceivingStreamMember (t1, true)).reward
        ((perceivingStreamMember (t1, true)).run B 4).1) =
        ((perceivingStreamObsOf true,
          ActionMask.all perceivingProbeInterface.maxActions), 0) := by
      rw [(perceivingStream_run_shape (t1, true) B).2.2.2.2.1]; rfl
    have hEqF : (B.act ((perceivingStreamMember (t1, false)).run B 4).2
        ((perceivingStreamObsOf false, ActionMask.all perceivingProbeInterface.maxActions), 0)).1 =
        (B.act ((perceivingStreamMember (t1, false)).run B 4).2
          ((perceivingStreamMember (t1, false)).observe
            ((perceivingStreamMember (t1, false)).run B 4).1,
          (perceivingStreamMember (t1, false)).reward
            ((perceivingStreamMember (t1, false)).run B 4).1)).1 :=
      congrArg (fun g => (B.act ((perceivingStreamMember (t1, false)).run B 4).2 g).1) hO4F.symm
    have hEqT : (B.act ((perceivingStreamMember (t1, true)).run B 4).2
        ((perceivingStreamObsOf true, ActionMask.all perceivingProbeInterface.maxActions), 0)).1 =
        (B.act ((perceivingStreamMember (t1, true)).run B 4).2
          ((perceivingStreamMember (t1, true)).observe
            ((perceivingStreamMember (t1, true)).run B 4).1,
          (perceivingStreamMember (t1, true)).reward
            ((perceivingStreamMember (t1, true)).run B 4).1)).1 :=
      congrArg (fun g => (B.act ((perceivingStreamMember (t1, true)).run B 4).2 g).1) hO4T.symm
    rw [hEqF, hEqT, member_action_eq_response, member_action_eq_response]
    exact hRD _ _ 4 (fun u hu => hRewEq t1 u hu)
  unfold StreamTrial.totalStreamReward StreamTrial.streamEarned StreamTrial.horizonSteps
    StreamTrial.stateAt
  simp only [perceivingStreamTrial, perceivingCounted, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero]
  change ((List.range 6).map fun t => (perceivingStreamMember (⟨0, by decide⟩, false)).reward
      ((perceivingStreamMember (⟨0, by decide⟩, false)).run B t).1).sum +
    (((List.range 6).map fun t => (perceivingStreamMember (⟨0, by decide⟩, true)).reward
      ((perceivingStreamMember (⟨0, by decide⟩, true)).run B t).1).sum +
    (((List.range 6).map fun t => (perceivingStreamMember (⟨1, by decide⟩, false)).reward
      ((perceivingStreamMember (⟨1, by decide⟩, false)).run B t).1).sum +
    ((List.range 6).map fun t => (perceivingStreamMember (⟨1, by decide⟩, true)).reward
      ((perceivingStreamMember (⟨1, by decide⟩, true)).run B t).1).sum)) = -64
  rw [perceivingStream_earned_eq (⟨0, by decide⟩, false) B,
    perceivingStream_earned_eq (⟨0, by decide⟩, true) B,
    perceivingStream_earned_eq (⟨1, by decide⟩, false) B,
    perceivingStream_earned_eq (⟨1, by decide⟩, true) B,
    ← hAct4Eq ⟨0, by decide⟩, ← hAct4Eq ⟨1, by decide⟩]
  let a0 := (B.act B.initial
    ((perceivingEmptyObs, ActionMask.all perceivingProbeInterface.maxActions), 0)).1
  let a40 := (B.act ((perceivingStreamMember (⟨0, by decide⟩, false)).run B 4).2
    ((perceivingStreamObsOf false, ActionMask.all perceivingProbeInterface.maxActions), 0)).1
  let a41 := (B.act ((perceivingStreamMember (⟨1, by decide⟩, false)).run B 4).2
    ((perceivingStreamObsOf false, ActionMask.all perceivingProbeInterface.maxActions), 0)).1
  have hS0 := fin2_pair_sum_zero 30 a0
  have hS40 := fin2_other_pair_sum_zero 30 a40 ⟨0, by decide⟩
  have hS41 := fin2_other_pair_sum_zero 30 a41 ⟨1, by decide⟩
  have hG0F : perceivingGoalAction (⟨0, by decide⟩, false) = ⟨0, by decide⟩ := rfl
  have hG0T : perceivingGoalAction (⟨0, by decide⟩, true) = otherFin2 ⟨0, by decide⟩ := rfl
  have hG1F : perceivingGoalAction (⟨1, by decide⟩, false) = ⟨1, by decide⟩ := rfl
  have hG1T : perceivingGoalAction (⟨1, by decide⟩, true) = otherFin2 ⟨1, by decide⟩ := rfl
  rw [hG0F, hG0T, hG1F, hG1T]
  change ((if a0 == ⟨0, by decide⟩ then (30 : Rat) else -30) + -16 +
      (if a40 == ⟨0, by decide⟩ then (30 : Rat) else -30)) +
    (((if a0 == ⟨0, by decide⟩ then (30 : Rat) else -30) + -16 +
      (if a40 == otherFin2 ⟨0, by decide⟩ then (30 : Rat) else -30)) +
    (((if a0 == ⟨1, by decide⟩ then (30 : Rat) else -30) + -16 +
      (if a41 == ⟨1, by decide⟩ then (30 : Rat) else -30)) +
    ((if a0 == ⟨1, by decide⟩ then (30 : Rat) else -30) + -16 +
      (if a41 == otherFin2 ⟨1, by decide⟩ then (30 : Rat) else -30)))) = -64
  linarith

theorem perceivingStream_sync_poly {AgentState : WireInterface → Type}
    (factory : PolyWireFactory AgentState) (seed : UInt64) (idx : Fin 2 × Bool) :
    let M := perceivingStreamMember idx
    let A : AcornVerif.Intent.WorldInterface.Agent
      (WireStreamObs perceivingProbeWireInterface) (Fin 2) :=
      wireFactoryStreamAgent factory perceivingProbeWireInterface rfl seed
    let W := perceivingProbeWorld idx
    let P : PolyAgent perceivingProbeInterface :=
      wireFactoryPolyAgent factory perceivingProbeWireInterface seed
    (A.act (M.run A 4).2
      ((perceivingStreamObsOf idx.2, ActionMask.all perceivingProbeInterface.maxActions), 0)).1 =
      PolyKernel.actionAt W P perceivingProbeStart 4 := by
  rcases idx with ⟨t1, hasCue⟩
  intro M A W P
  have hActEq : ∀ (m : A.Memory)
      (g : WireStreamObs perceivingProbeWireInterface × Rat),
      A.act m g = P.act m
        ⟨g.1.1, g.1.2, ratToReward32 g.2, Vector.replicate 0 Binary32.zero⟩ := fun _ _ => rfl
  obtain ⟨hS0, hS1, hS2, hS3, hS4, _⟩ := perceivingStream_run_shape (t1, hasCue) A
  let a0 : Fin 2 := (A.act A.initial
    ((perceivingEmptyObs, ActionMask.all perceivingProbeInterface.maxActions), 0)).1
  have hPer0 : (⟨(M.observe (M.run A 0).1).1, (M.observe (M.run A 0).1).2,
      ratToReward32 (M.reward (M.run A 0).1), Vector.replicate 0 Binary32.zero⟩ :
      PolyPercept perceivingProbeInterface) = W.percept perceivingProbeStart := by
    rw [hS0]
    cases hasCue <;>
      simp [M, W, perceivingStreamMember, perceivingProbeWorld, perceivingProbeStart,
        perceivingProbePercept, ratToReward32_zero]
  have hAct0 : A.act A.initial (M.observe (M.run A 0).1, M.reward (M.run A 0).1) =
      P.act P.initial (W.percept perceivingProbeStart) := by
    rw [hActEq, hPer0]; rfl
  have hA0Poly : (P.act P.initial (W.percept perceivingProbeStart)).1 = a0 := by
    rw [← hAct0]
    have hO0 : (M.observe (M.run A 0).1, M.reward (M.run A 0).1) =
        ((perceivingEmptyObs, ActionMask.all perceivingProbeInterface.maxActions), 0) := by
      rw [hS0]; cases hasCue <;> rfl
    exact congrArg (fun g => (A.act A.initial g).1) hO0
  have hL1 : PolyKernel.loop W P perceivingProbeStart 1 = ((1, a0), (M.run A 1).2) := by
    change (W.step perceivingProbeStart (P.act P.initial (W.percept perceivingProbeStart)).1,
      (P.act P.initial (W.percept perceivingProbeStart)).2) = _
    rw [hA0Poly, ← hAct0]
    rfl
  have hPer1 : (⟨(M.observe (M.run A 1).1).1, (M.observe (M.run A 1).1).2,
      ratToReward32 (M.reward (M.run A 1).1), Vector.replicate 0 Binary32.zero⟩ :
      PolyPercept perceivingProbeInterface) = W.percept (1, a0) := by
    rw [hS1]
    by_cases hEq : a0 = t1
    · have hBeq : (a0 == t1) = true := beq_iff_eq.mpr hEq
      dsimp only [M, W, perceivingStreamMember, perceivingProbeWorld, perceivingProbePercept]
      rw [ite_eq_left hBeq, ite_eq_left hEq]
      change (⟨perceivingEmptyObs, singletonMask2 (otherFin2 a0), ratToReward32 30,
        Vector.replicate 0 Binary32.zero⟩ : PolyPercept perceivingProbeInterface) =
        ⟨perceivingEmptyObs, singletonMask2 (otherFin2 a0), b32_30,
        Vector.replicate 0 Binary32.zero⟩
      rw [ratToReward32_30]
    · have hBeq : ¬ (a0 == t1) = true := fun h => hEq (beq_iff_eq.mp h)
      dsimp only [M, W, perceivingStreamMember, perceivingProbeWorld, perceivingProbePercept]
      rw [ite_eq_right hBeq, ite_eq_right hEq]
      change (⟨perceivingEmptyObs, singletonMask2 (otherFin2 a0), ratToReward32 (-30),
        Vector.replicate 0 Binary32.zero⟩ : PolyPercept perceivingProbeInterface) =
        ⟨perceivingEmptyObs, singletonMask2 (otherFin2 a0), b32_neg30,
        Vector.replicate 0 Binary32.zero⟩
      rw [ratToReward32_neg30]
  have hL2 : PolyKernel.loop W P perceivingProbeStart 2 = ((2, a0), (M.run A 2).2) := by
    change PolyKernel.interact W P (PolyKernel.loop W P perceivingProbeStart 1) = _
    rw [hL1]
    unfold PolyKernel.interact
    rw [← hPer1]
    rfl
  have hPer2 : (⟨(M.observe (M.run A 2).1).1, (M.observe (M.run A 2).1).2,
      ratToReward32 (M.reward (M.run A 2).1), Vector.replicate 0 Binary32.zero⟩ :
      PolyPercept perceivingProbeInterface) = W.percept (2, a0) := by
    rw [hS2]
    cases hasCue <;>
      simp [M, W, perceivingStreamMember, perceivingStreamObsOf, perceivingProbeWorld,
        perceivingProbePercept, ratToReward32_zero]
  have hL3 : PolyKernel.loop W P perceivingProbeStart 3 = ((3, a0), (M.run A 3).2) := by
    change PolyKernel.interact W P (PolyKernel.loop W P perceivingProbeStart 2) = _
    rw [hL2]
    unfold PolyKernel.interact
    rw [← hPer2]
    rfl
  have hPer3 : (⟨(M.observe (M.run A 3).1).1, (M.observe (M.run A 3).1).2,
      ratToReward32 (M.reward (M.run A 3).1), Vector.replicate 0 Binary32.zero⟩ :
      PolyPercept perceivingProbeInterface) = W.percept (3, a0) := by
    rw [hS3]
    cases hasCue <;>
      simp [M, W, perceivingStreamMember, perceivingStreamObsOf, perceivingProbeWorld,
        perceivingProbePercept, ratToReward32_neg16]
  have hL4 : PolyKernel.loop W P perceivingProbeStart 4 = ((4, a0), (M.run A 4).2) := by
    change PolyKernel.interact W P (PolyKernel.loop W P perceivingProbeStart 3) = _
    rw [hL3]
    unfold PolyKernel.interact
    rw [← hPer3]
    rfl
  have hPer4 : (⟨perceivingStreamObsOf hasCue,
      ActionMask.all perceivingProbeInterface.maxActions,
      ratToReward32 0, Vector.replicate 0 Binary32.zero⟩ :
      PolyPercept perceivingProbeInterface) = W.percept (4, a0) := by
    cases hasCue <;>
      simp [W, perceivingStreamObsOf, perceivingProbeWorld, perceivingProbePercept,
        ratToReward32_zero]
  unfold PolyKernel.actionAt PolyKernel.memoryAt PolyKernel.perceptAt PolyKernel.stateAt
  rw [hL4, ← hPer4]
  rfl

theorem v2WireFactory_perceivingStream_a4 (idx : Fin 2 × Bool) :
    let A := wireFactoryStreamAgent v2WireFactory perceivingProbeWireInterface rfl 0
    (A.act ((perceivingStreamMember idx).run A 4).2
      ((perceivingStreamObsOf idx.2, ActionMask.all perceivingProbeInterface.maxActions), 0)).1 =
      perceivingGoalAction idx := by
  intro A
  rw [perceivingStream_sync_poly v2WireFactory 0 idx]
  have hJoint := v2WireFactory_perceiving_joint_solves 0 v2Seed0_noExplore24 idx
    (ActionPerm.id perceivingProbeInterface.maxActions.word.toNat)
    (PolyObsRelabel.id perceivingProbeInterface)
  have hId :=
    (actionAt_permutePolyWorld_id
      (relabelPolyWorld (PolyObsRelabel.id perceivingProbeInterface) (perceivingProbeWorld idx))
      (wireFactoryPolyAgent v2WireFactory perceivingProbeWireInterface 0)
      perceivingProbeStart 4).trans
    (actionAt_relabelPolyWorld_id (perceivingProbeWorld idx)
      (wireFactoryPolyAgent v2WireFactory perceivingProbeWireInterface 0)
      perceivingProbeStart 4)
  change ((ActionPerm.id perceivingProbeInterface.maxActions.word.toNat).invFun
    (PolyKernel.actionAt
      (permutePolyWorld (ActionPerm.id perceivingProbeInterface.maxActions.word.toNat)
        (relabelPolyWorld (PolyObsRelabel.id perceivingProbeInterface)
          (perceivingProbeWorld idx)))
      (wireFactoryPolyAgent v2WireFactory perceivingProbeWireInterface 0)
      perceivingProbeStart 4)).val = (perceivingGoalAction idx).val at hJoint
  rw [show (ActionPerm.id perceivingProbeInterface.maxActions.word.toNat).invFun _ = _ from rfl,
    hId] at hJoint
  exact Fin.ext hJoint

theorem v2WireFactory_perceivingStream_total :
    (perceivingStreamTrial v2WireFactory).totalStreamReward
      (perceivingStreamTrial v2WireFactory).agent = 56 := by
  let A := wireFactoryStreamAgent v2WireFactory perceivingProbeWireInterface rfl 0
  unfold StreamTrial.totalStreamReward StreamTrial.streamEarned StreamTrial.horizonSteps
    StreamTrial.stateAt
  simp only [perceivingStreamTrial, perceivingCounted, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero]
  change ((List.range 6).map fun t => (perceivingStreamMember (⟨0, by decide⟩, false)).reward
      ((perceivingStreamMember (⟨0, by decide⟩, false)).run A t).1).sum +
    (((List.range 6).map fun t => (perceivingStreamMember (⟨0, by decide⟩, true)).reward
      ((perceivingStreamMember (⟨0, by decide⟩, true)).run A t).1).sum +
    (((List.range 6).map fun t => (perceivingStreamMember (⟨1, by decide⟩, false)).reward
      ((perceivingStreamMember (⟨1, by decide⟩, false)).run A t).1).sum +
    ((List.range 6).map fun t => (perceivingStreamMember (⟨1, by decide⟩, true)).reward
      ((perceivingStreamMember (⟨1, by decide⟩, true)).run A t).1).sum)) = 56
  rw [perceivingStream_earned_eq (⟨0, by decide⟩, false) A,
    perceivingStream_earned_eq (⟨0, by decide⟩, true) A,
    perceivingStream_earned_eq (⟨1, by decide⟩, false) A,
    perceivingStream_earned_eq (⟨1, by decide⟩, true) A,
    v2WireFactory_perceivingStream_a4 (⟨0, by decide⟩, false),
    v2WireFactory_perceivingStream_a4 (⟨0, by decide⟩, true),
    v2WireFactory_perceivingStream_a4 (⟨1, by decide⟩, false),
    v2WireFactory_perceivingStream_a4 (⟨1, by decide⟩, true)]
  simp only [beq_self_eq_true, ↓reduceIte]
  let a0 : Fin 2 := (A.act A.initial
    ((perceivingEmptyObs, ActionMask.all perceivingProbeInterface.maxActions), 0)).1
  change ((if a0 == ⟨0, by decide⟩ then (30 : Rat) else -30) + -16 + 30) +
    (((if a0 == ⟨0, by decide⟩ then (30 : Rat) else -30) + -16 + 30) +
    (((if a0 == ⟨1, by decide⟩ then (30 : Rat) else -30) + -16 + 30) +
    ((if a0 == ⟨1, by decide⟩ then (30 : Rat) else -30) + -16 + 30))) = 56
  rcases fin2_cases a0 with h | h <;> (rw [h]; simp; norm_num)

theorem v2WireFactory_perceivingStream_solves2 (idx : Fin 2 × Bool) :
    (perceivingStreamTrial v2WireFactory).solves
      (perceivingStreamTrial v2WireFactory).agent idx 2 = true := by
  let A := wireFactoryStreamAgent v2WireFactory perceivingProbeWireInterface rfl 0
  unfold StreamTrial.solves StreamTrial.attemptTimes StreamTrial.stateAt
  simp only [perceivingStreamTrial, List.range_succ, List.range_zero, List.map_append,
    List.map_cons, List.map_nil, List.any_append, List.any_cons, List.any_nil, Bool.or_false]
  have h5 := (perceivingStream_run_shape idx A).2.2.2.2.2
  have hA4 := v2WireFactory_perceivingStream_a4 idx
  have hGoal5 : (perceivingStreamMember idx).goal
      ((perceivingStreamMember idx).run A 5).1 = true := by
    rw [h5, hA4]
    cases hc : idx.2
    · simp only [Bool.false_eq_true, ↓reduceIte, perceivingGoalAction, hc, beq_self_eq_true]
      rfl
    · simp only [↓reduceIte, beq_self_eq_true]
      rfl
  change ((perceivingStreamMember idx).goal ((perceivingStreamMember idx).run A 4).1 ||
    (perceivingStreamMember idx).goal ((perceivingStreamMember idx).run A 5).1) = true
  rw [hGoal5, Bool.or_true]

theorem v2WireFactory_perceivingStream_solves0_self :
    let A := wireFactoryStreamAgent v2WireFactory perceivingProbeWireInterface rfl 0
    let a0 : Fin 2 := (A.act A.initial
      ((perceivingEmptyObs, ActionMask.all perceivingProbeInterface.maxActions), 0)).1
    (a0, false) ∈ perceivingCounted ∧
      (perceivingStreamTrial v2WireFactory).solves
        (perceivingStreamTrial v2WireFactory).agent (a0, false) 0 = true := by
  intro A a0
  refine ⟨?_, ?_⟩
  · rcases fin2_cases a0 with h | h <;> rw [h] <;> decide
  · unfold StreamTrial.solves StreamTrial.attemptTimes StreamTrial.stateAt
    simp only [perceivingStreamTrial, List.range_succ, List.range_zero, List.map_append,
      List.map_cons, List.map_nil, List.any_append, List.any_cons, List.any_nil, Bool.or_false]
    have h1 := (perceivingStream_run_shape (a0, false) A).2.1
    have hGoal1 : (perceivingStreamMember (a0, false)).goal
        ((perceivingStreamMember (a0, false)).run A 1).1 = true := by
      rw [h1]
      dsimp only [perceivingStreamMember]
      rw [ite_eq_left (beq_self_eq_true a0)]
    change ((perceivingStreamMember (a0, false)).goal
        ((perceivingStreamMember (a0, false)).run A 0).1 ||
      (perceivingStreamMember (a0, false)).goal
        ((perceivingStreamMember (a0, false)).run A 1).1) = true
    rw [hGoal1, Bool.or_true]

theorem v2WireFactory_meets_streamPostcondition :
    streamPostcondition.Meets (perceivingStreamTrial v2WireFactory) := by
  have hTot := v2WireFactory_perceivingStream_total
  obtain ⟨hMem0, hSol0⟩ := v2WireFactory_perceivingStream_solves0_self
  refine streamPostcondition_meets.mpr
    ⟨perceivingCounted_nodup,
      show 1 < 2 * 3 by decide,
      show 0 + 1 < 3 by decide,
      fun idx _ t _ => perceivingStreamMember_rewardMatchesGoal idx _,
      ⟨_, hMem0, 0, show 0 + 0 + 1 < 3 by decide, hSol0⟩,
      v2WireFactory_streamAgent_memoryWithin perceivingProbeWireInterface rfl 0,
      ?_, ?_, ?_, ?_, ?_⟩
  · intro B hB
    have hEq := perceivingStream_freezes1_total v2WireFactory B
      (keepsNothing_freezesOnTrial _ hB 1)
    change (perceivingStreamTrial v2WireFactory).totalStreamReward B <
      (perceivingStreamTrial v2WireFactory).totalStreamReward
        (perceivingStreamTrial v2WireFactory).agent
    rw [hEq, hTot]
    decide
  · intro _
    exact (beatsRewardOnly_iff_runsAsRewardDriven _).mp fun B hB => by
      have hEq := perceivingStream_rewardDriven_total v2WireFactory B hB
      change (perceivingStreamTrial v2WireFactory).totalStreamReward B <
        (perceivingStreamTrial v2WireFactory).totalStreamReward
          (perceivingStreamTrial v2WireFactory).agent
      rw [hEq, hTot]
      decide
  · intro B _ hF
    have hEq := perceivingStream_freezes1_total v2WireFactory B hF
    change (perceivingStreamTrial v2WireFactory).totalStreamReward B <
      (perceivingStreamTrial v2WireFactory).totalStreamReward
        (perceivingStreamTrial v2WireFactory).agent
    rw [hEq, hTot]
    decide
  · rintro ⟨t1, hasCue⟩
    refine ⟨[], Nat.le_refl 0, fun n n' hle hlt hSame hs _ => ?_⟩
    change n' < 3 at hlt
    rcases (by omega : n' = n ∨ n' = 2 ∨ (n = 0 ∧ n' = 1)) with rfl | rfl | ⟨rfl, rfl⟩
    · exact hs
    · exact v2WireFactory_perceivingStream_solves2 (t1, hasCue)
    · have hDiff := hSame 1 (by decide) (by decide)
      obtain ⟨h0, _, h2, _, _, _⟩ := perceivingStream_run_shape (t1, hasCue)
        (perceivingStreamTrial v2WireFactory).agent
      change ((perceivingStreamMember (t1, hasCue)).run _ 2).1 =
        ((perceivingStreamMember (t1, hasCue)).run _ 0).1 at hDiff
      rw [h2, h0] at hDiff
      cases hasCue <;> cases hDiff
  · rintro ⟨t1, hasCue⟩ n n' hle hlt hSame hs
    change n' + 0 < 3 at hlt
    rcases (by omega : n' = n ∨ n' = 2 ∨ (n = 0 ∧ n' = 1)) with rfl | rfl | ⟨rfl, rfl⟩
    · exact ⟨n', le_rfl, Nat.le_add_right _ _, hs⟩
    · exact ⟨2, le_rfl, Nat.le_add_right _ _,
        v2WireFactory_perceivingStream_solves2 (t1, hasCue)⟩
    · have hDiff := hSame 1 (by decide) (show 1 < 3 by decide)
      obtain ⟨h0, _, h2, _, _, _⟩ := perceivingStream_run_shape (t1, hasCue)
        (perceivingStreamTrial v2WireFactory).agent
      change ((perceivingStreamMember (t1, hasCue)).run _ 2).1 =
        ((perceivingStreamMember (t1, hasCue)).run _ 0).1 at hDiff
      rw [h2, h0] at hDiff
      cases hasCue <;> cases hDiff

theorem perceivingStreamTrial_refutes_const {AgentState : WireInterface → Type}
    (init : (w : WireInterface) → UInt64 → AgentState w)
    (wireEnv : WireInterface → Acorn.Wire.ResourceEnvelope) :
    ¬ streamPostcondition.Meets
      (perceivingStreamTrial (constWireFactory AgentState init wireEnv)) := by
  intro hMeets
  have hBeats := (streamPostcondition_meets.mp hMeets).2.2.2.2.2.2.1
  have hKeeps := constWireFactory_streamAgent_keepsNothing init wireEnv
    perceivingProbeWireInterface rfl 0
  exact Rat.lt_irrefl (hBeats _ hKeeps)

theorem v2WireFactory_perceivingStream_nonVacuous_learnsAgain :
    let w := perceivingStreamTrial v2WireFactory
    let a0 := (w.agent.act w.agent.initial
      ((perceivingEmptyObs, ActionMask.all perceivingProbeInterface.maxActions), 0)).1
    w.SameProblem (a0, false) 0 2 ∧
      w.solves w.agent (a0, false) 0 = true ∧
      w.solves w.agent (a0, false) 2 = true := by
  intro w a0
  obtain ⟨h0, _, _, _, h4, _⟩ := perceivingStream_run_shape (a0, false) w.agent
  refine ⟨?_, v2WireFactory_perceivingStream_solves0_self.2,
    v2WireFactory_perceivingStream_solves2 (a0, false)⟩
  change ((perceivingStreamMember (a0, false)).run w.agent 4).1 =
    ((perceivingStreamMember (a0, false)).run w.agent 0).1
  rw [h4, h0]
  rfl

inductive RegimeShiftStreamState where
  | ask0
  | probeHit1 (a : Fin 2)
  | probeMiss1 (a : Fin 2)
  | ask1
  | probeHit2
  | probeMiss2
  | wait0
  | wait1
  deriving DecidableEq

def regimeShiftStreamMember (idx : Fin 2 × Fin 2) :
    Member (WireStreamObs binaryProbeWireInterface) (Fin 2) where
  State := RegimeShiftStreamState
  start := .ask0
  observe := fun
    | .probeHit1 a => (regimeShiftEmptyObs, singletonMask2 (otherFin2 a))
    | .probeMiss1 a => (regimeShiftEmptyObs, singletonMask2 (otherFin2 a))
    | _ => (regimeShiftEmptyObs, ActionMask.all binaryProbeInterface.maxActions)
  reward := fun
    | .probeHit1 _ => 1
    | .probeMiss1 _ => -1
    | .probeHit2 => 16
    | .probeMiss2 => -16
    | _ => 0
  step := fun
    | .ask0, a => if a == idx.1 then .probeHit1 a else .probeMiss1 a
    | .probeHit1 _, _ => .ask1
    | .probeMiss1 _, _ => .ask1
    | .ask1, a => if a == idx.2 then .probeHit2 else .probeMiss2
    | .probeHit2, _ => .wait0
    | .probeMiss2, _ => .wait0
    | .wait0, _ => .wait1
    | .wait1, _ => .ask1
  goal := fun
    | .probeHit1 _ => true
    | .probeHit2 => true
    | _ => false

def regimeShiftCounted : List (Fin 2 × Fin 2) :=
  [(⟨0, by decide⟩, ⟨0, by decide⟩), (⟨0, by decide⟩, ⟨1, by decide⟩),
   (⟨1, by decide⟩, ⟨0, by decide⟩), (⟨1, by decide⟩, ⟨1, by decide⟩)]

theorem regimeShiftCounted_nodup : regimeShiftCounted.Nodup := by decide

def regimeShiftStreamTrial {AgentState : WireInterface → Type}
    (factory : PolyWireFactory AgentState) : StreamTrial where
  Obs := WireStreamObs binaryProbeWireInterface
  Act := Fin 2
  Index := Fin 2 × Fin 2
  member := regimeShiftStreamMember
  counted := regimeShiftCounted
  length := 2
  horizon := 4
  lapses := 0
  stopStep := 3
  mode := .twoRivals
  WithinBound := StreamMemoryWithin (v2StateBits (AgentConfig.forWire binaryProbeWireInterface))
  agent := wireFactoryStreamAgent factory binaryProbeWireInterface rfl 0

theorem regimeShiftStreamMember_rewardMatchesGoal (idx : Fin 2 × Fin 2)
    (s : RegimeShiftStreamState) :
    0 < (regimeShiftStreamMember idx).reward s ↔ (regimeShiftStreamMember idx).goal s = true := by
  cases s <;> simp [regimeShiftStreamMember]

theorem regimeShiftStream_run_shape (idx : Fin 2 × Fin 2)
    (B : AcornVerif.Intent.WorldInterface.Agent
      (WireStreamObs binaryProbeWireInterface) (Fin 2)) :
    let M := regimeShiftStreamMember idx
    let a0 := (B.act B.initial
      ((regimeShiftEmptyObs, ActionMask.all binaryProbeInterface.maxActions), 0)).1
    let a2 := (B.act (M.run B 2).2
      ((regimeShiftEmptyObs, ActionMask.all binaryProbeInterface.maxActions), 0)).1
    let a6 := (B.act (M.run B 6).2
      ((regimeShiftEmptyObs, ActionMask.all binaryProbeInterface.maxActions), 0)).1
    (M.run B 0).1 = .ask0 ∧
    (M.run B 1).1 = (if a0 == idx.1 then .probeHit1 a0 else .probeMiss1 a0) ∧
    (M.run B 2).1 = .ask1 ∧
    (M.run B 3).1 = (if a2 == idx.2 then .probeHit2 else .probeMiss2) ∧
    (M.run B 4).1 = .wait0 ∧
    (M.run B 5).1 = .wait1 ∧
    (M.run B 6).1 = .ask1 ∧
    (M.run B 7).1 = (if a6 == idx.2 then .probeHit2 else .probeMiss2) := by
  intro M a0 a2 a6
  have h0 : (M.run B 0).1 = .ask0 := rfl
  have h1 : (M.run B 1).1 = if a0 == idx.1 then .probeHit1 a0 else .probeMiss1 a0 := rfl
  have h2 : (M.run B 2).1 = .ask1 := by
    change M.step (M.run B 1).1 _ = .ask1
    rw [h1]; cases a0 == idx.1 <;> rfl
  have h3 : (M.run B 3).1 = if a2 == idx.2 then .probeHit2 else .probeMiss2 := by
    change M.step (M.run B 2).1
      (B.act (M.run B 2).2 (M.observe (M.run B 2).1, M.reward (M.run B 2).1)).1 = _
    rw [h2]; rfl
  have h4 : (M.run B 4).1 = .wait0 := by
    change M.step (M.run B 3).1 _ = .wait0
    rw [h3]; cases a2 == idx.2 <;> rfl
  have h5 : (M.run B 5).1 = .wait1 := by
    change M.step (M.run B 4).1 _ = .wait1
    rw [h4]; rfl
  have h6 : (M.run B 6).1 = .ask1 := by
    change M.step (M.run B 5).1 _ = .ask1
    rw [h5]; rfl
  have h7 : (M.run B 7).1 = if a6 == idx.2 then .probeHit2 else .probeMiss2 := by
    change M.step (M.run B 6).1
      (B.act (M.run B 6).2 (M.observe (M.run B 6).1, M.reward (M.run B 6).1)).1 = _
    rw [h6]; rfl
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩

theorem regimeShiftStream_earned_eq (idx : Fin 2 × Fin 2)
    (B : AcornVerif.Intent.WorldInterface.Agent
      (WireStreamObs binaryProbeWireInterface) (Fin 2)) :
    let M := regimeShiftStreamMember idx
    let a0 := (B.act B.initial
      ((regimeShiftEmptyObs, ActionMask.all binaryProbeInterface.maxActions), 0)).1
    let a2 := (B.act (M.run B 2).2
      ((regimeShiftEmptyObs, ActionMask.all binaryProbeInterface.maxActions), 0)).1
    let a6 := (B.act (M.run B 6).2
      ((regimeShiftEmptyObs, ActionMask.all binaryProbeInterface.maxActions), 0)).1
    ((List.range 8).map fun t => M.reward (M.run B t).1).sum =
      (if a0 == idx.1 then (1 : Rat) else -1) +
        (if a2 == idx.2 then (16 : Rat) else -16) +
        (if a6 == idx.2 then (16 : Rat) else -16) := by
  intro M a0 a2 a6
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := regimeShiftStream_run_shape idx B
  change M.reward (M.run B 0).1 + (M.reward (M.run B 1).1 + (M.reward (M.run B 2).1 +
    (M.reward (M.run B 3).1 + (M.reward (M.run B 4).1 + (M.reward (M.run B 5).1 +
    (M.reward (M.run B 6).1 + (M.reward (M.run B 7).1 + 0))))))) = _
  rw [h0, h1, h2, h3, h4, h5, h6, h7]
  have hR1 : M.reward (if a0 == idx.1 then .probeHit1 a0 else .probeMiss1 a0) =
      if a0 == idx.1 then (1 : Rat) else -1 := by cases a0 == idx.1 <;> rfl
  have hR3 : M.reward (if a2 == idx.2 then .probeHit2 else .probeMiss2) =
      if a2 == idx.2 then (16 : Rat) else -16 := by cases a2 == idx.2 <;> rfl
  have hR7 : M.reward (if a6 == idx.2 then .probeHit2 else .probeMiss2) =
      if a6 == idx.2 then (16 : Rat) else -16 := by cases a6 == idx.2 <;> rfl
  rw [hR1, hR3, hR7]
  change 0 + ((if a0 == idx.1 then (1 : Rat) else -1) + (0 +
    ((if a2 == idx.2 then (16 : Rat) else -16) + (0 + (0 +
    (0 + ((if a6 == idx.2 then (16 : Rat) else -16) + 0))))))) = _
  ring

theorem regimeShiftStream_freezes3_total {AgentState : WireInterface → Type}
    (factory : PolyWireFactory AgentState)
    (B : AcornVerif.Intent.WorldInterface.Agent
      (WireStreamObs binaryProbeWireInterface) (Fin 2))
    (hFroz : FreezesOnTrial (regimeShiftStreamTrial factory) B 3) :
    (regimeShiftStreamTrial factory).totalStreamReward B = 0 := by
  have hPre : ∀ t1 : Fin 2,
      ((regimeShiftStreamMember (t1, ⟨0, by decide⟩)).run B 2).2 =
        ((regimeShiftStreamMember (t1, ⟨1, by decide⟩)).run B 2).2 ∧
      ((regimeShiftStreamMember (t1, ⟨0, by decide⟩)).run B 3).2 =
        ((regimeShiftStreamMember (t1, ⟨1, by decide⟩)).run B 3).2 := by
    intro t1
    have hRun1 : (regimeShiftStreamMember (t1, ⟨0, by decide⟩)).run B 1 =
        (regimeShiftStreamMember (t1, ⟨1, by decide⟩)).run B 1 := rfl
    have hRun2 : (regimeShiftStreamMember (t1, ⟨0, by decide⟩)).run B 2 =
        (regimeShiftStreamMember (t1, ⟨1, by decide⟩)).run B 2 := by
      change (regimeShiftStreamMember (t1, ⟨0, by decide⟩)).next B
        ((regimeShiftStreamMember (t1, ⟨0, by decide⟩)).run B 1) =
        (regimeShiftStreamMember (t1, ⟨1, by decide⟩)).next B
        ((regimeShiftStreamMember (t1, ⟨1, by decide⟩)).run B 1)
      rw [hRun1]
      have hS1 := (regimeShiftStream_run_shape (t1, ⟨1, by decide⟩) B).2.1
      unfold Member.next
      rw [hS1]
      cases _ == t1 <;> rfl
    have hMem2 : ((regimeShiftStreamMember (t1, ⟨0, by decide⟩)).run B 2).2 =
        ((regimeShiftStreamMember (t1, ⟨1, by decide⟩)).run B 2).2 :=
      congrArg Prod.snd hRun2
    refine ⟨hMem2, ?_⟩
    have hS20 := (regimeShiftStream_run_shape (t1, ⟨0, by decide⟩) B).2.2.1
    have hS21 := (regimeShiftStream_run_shape (t1, ⟨1, by decide⟩) B).2.2.1
    change (B.act ((regimeShiftStreamMember (t1, ⟨0, by decide⟩)).run B 2).2
      ((regimeShiftStreamMember (t1, ⟨0, by decide⟩)).observe
        ((regimeShiftStreamMember (t1, ⟨0, by decide⟩)).run B 2).1,
      (regimeShiftStreamMember (t1, ⟨0, by decide⟩)).reward
        ((regimeShiftStreamMember (t1, ⟨0, by decide⟩)).run B 2).1)).2 =
      (B.act ((regimeShiftStreamMember (t1, ⟨1, by decide⟩)).run B 2).2
      ((regimeShiftStreamMember (t1, ⟨1, by decide⟩)).observe
        ((regimeShiftStreamMember (t1, ⟨1, by decide⟩)).run B 2).1,
      (regimeShiftStreamMember (t1, ⟨1, by decide⟩)).reward
        ((regimeShiftStreamMember (t1, ⟨1, by decide⟩)).run B 2).1)).2
    rw [hMem2, hS20, hS21]
    rfl
  have hMem6Eq : ∀ t1 : Fin 2,
      ((regimeShiftStreamMember (t1, ⟨0, by decide⟩)).run B 6).2 =
        ((regimeShiftStreamMember (t1, ⟨1, by decide⟩)).run B 6).2 := by
    intro t1
    have hIn : (t1, (⟨0, by decide⟩ : Fin 2)) ∈ regimeShiftCounted := by
      rcases fin2_cases t1 with rfl | rfl <;> decide
    obtain ⟨adv, law⟩ := hFroz (t1, ⟨0, by decide⟩) hIn
    have hMem3 := (hPre t1).2
    have h1 := freezesAfterMemory_memoryAt (regimeShiftStreamMember (t1, ⟨0, by decide⟩))
      B 3 law 3
    have hLaw1 : ∀ (later : Nat) (g : WireStreamObs binaryProbeWireInterface × Rat),
        (B.act (advanceIter adv ((regimeShiftStreamMember (t1, ⟨1, by decide⟩)).run B 3).2
            later) g).2 =
          adv (advanceIter adv ((regimeShiftStreamMember (t1, ⟨1, by decide⟩)).run B 3).2
            later) := by
      rw [← hMem3]; exact law
    have h2 := freezesAfterMemory_memoryAt (regimeShiftStreamMember (t1, ⟨1, by decide⟩))
      B 3 hLaw1 3
    rw [h1, h2, hMem3]
  unfold StreamTrial.totalStreamReward StreamTrial.streamEarned StreamTrial.horizonSteps
    StreamTrial.stateAt
  simp only [regimeShiftStreamTrial, regimeShiftCounted, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero]
  change ((List.range 8).map fun t =>
      (regimeShiftStreamMember (⟨0, by decide⟩, ⟨0, by decide⟩)).reward
      ((regimeShiftStreamMember (⟨0, by decide⟩, ⟨0, by decide⟩)).run B t).1).sum +
    (((List.range 8).map fun t =>
      (regimeShiftStreamMember (⟨0, by decide⟩, ⟨1, by decide⟩)).reward
      ((regimeShiftStreamMember (⟨0, by decide⟩, ⟨1, by decide⟩)).run B t).1).sum +
    (((List.range 8).map fun t =>
      (regimeShiftStreamMember (⟨1, by decide⟩, ⟨0, by decide⟩)).reward
      ((regimeShiftStreamMember (⟨1, by decide⟩, ⟨0, by decide⟩)).run B t).1).sum +
    ((List.range 8).map fun t =>
      (regimeShiftStreamMember (⟨1, by decide⟩, ⟨1, by decide⟩)).reward
      ((regimeShiftStreamMember (⟨1, by decide⟩, ⟨1, by decide⟩)).run B t).1).sum)) = 0
  rw [regimeShiftStream_earned_eq (⟨0, by decide⟩, ⟨0, by decide⟩) B,
    regimeShiftStream_earned_eq (⟨0, by decide⟩, ⟨1, by decide⟩) B,
    regimeShiftStream_earned_eq (⟨1, by decide⟩, ⟨0, by decide⟩) B,
    regimeShiftStream_earned_eq (⟨1, by decide⟩, ⟨1, by decide⟩) B,
    ← (hPre ⟨0, by decide⟩).1, ← (hPre ⟨1, by decide⟩).1,
    ← hMem6Eq ⟨0, by decide⟩, ← hMem6Eq ⟨1, by decide⟩]
  let a0 := (B.act B.initial
    ((regimeShiftEmptyObs, ActionMask.all binaryProbeInterface.maxActions), 0)).1
  let a20 := (B.act ((regimeShiftStreamMember (⟨0, by decide⟩, ⟨0, by decide⟩)).run B 2).2
    ((regimeShiftEmptyObs, ActionMask.all binaryProbeInterface.maxActions), 0)).1
  let a21 := (B.act ((regimeShiftStreamMember (⟨1, by decide⟩, ⟨0, by decide⟩)).run B 2).2
    ((regimeShiftEmptyObs, ActionMask.all binaryProbeInterface.maxActions), 0)).1
  let a60 := (B.act ((regimeShiftStreamMember (⟨0, by decide⟩, ⟨0, by decide⟩)).run B 6).2
    ((regimeShiftEmptyObs, ActionMask.all binaryProbeInterface.maxActions), 0)).1
  let a61 := (B.act ((regimeShiftStreamMember (⟨1, by decide⟩, ⟨0, by decide⟩)).run B 6).2
    ((regimeShiftEmptyObs, ActionMask.all binaryProbeInterface.maxActions), 0)).1
  have hS0 := fin2_pair_sum_zero 1 a0
  have hS20 := fin2_pair_sum_zero 16 a20
  have hS21 := fin2_pair_sum_zero 16 a21
  have hS60 := fin2_pair_sum_zero 16 a60
  have hS61 := fin2_pair_sum_zero 16 a61
  change ((if a0 == ⟨0, by decide⟩ then (1 : Rat) else -1) +
      (if a20 == ⟨0, by decide⟩ then (16 : Rat) else -16) +
      (if a60 == ⟨0, by decide⟩ then (16 : Rat) else -16)) +
    (((if a0 == ⟨0, by decide⟩ then (1 : Rat) else -1) +
      (if a20 == ⟨1, by decide⟩ then (16 : Rat) else -16) +
      (if a60 == ⟨1, by decide⟩ then (16 : Rat) else -16)) +
    (((if a0 == ⟨1, by decide⟩ then (1 : Rat) else -1) +
      (if a21 == ⟨0, by decide⟩ then (16 : Rat) else -16) +
      (if a61 == ⟨0, by decide⟩ then (16 : Rat) else -16)) +
    ((if a0 == ⟨1, by decide⟩ then (1 : Rat) else -1) +
      (if a21 == ⟨1, by decide⟩ then (16 : Rat) else -16) +
      (if a61 == ⟨1, by decide⟩ then (16 : Rat) else -16)))) = 0
  linarith

theorem regimeShiftStream_sync_poly {AgentState : WireInterface → Type}
    (factory : PolyWireFactory AgentState) (seed : UInt64) (idx : Fin 2 × Fin 2) :
    let M := regimeShiftStreamMember idx
    let A : AcornVerif.Intent.WorldInterface.Agent
      (WireStreamObs binaryProbeWireInterface) (Fin 2) :=
      wireFactoryStreamAgent factory binaryProbeWireInterface rfl seed
    let W := regimeShiftProbeWorld idx
    let P : PolyAgent binaryProbeInterface :=
      wireFactoryPolyAgent factory binaryProbeWireInterface seed
    (A.act (M.run A 2).2
      ((regimeShiftEmptyObs, ActionMask.all binaryProbeInterface.maxActions), 0)).1 =
      PolyKernel.actionAt W P regimeShiftStart 2 ∧
    (A.act (M.run A 6).2
      ((regimeShiftEmptyObs, ActionMask.all binaryProbeInterface.maxActions), 0)).1 =
      PolyKernel.actionAt W P regimeShiftStart 6 := by
  intro M A W P
  have hActEq : ∀ (m : A.Memory)
      (g : WireStreamObs binaryProbeWireInterface × Rat),
      A.act m g = P.act m
        ⟨g.1.1, g.1.2, ratToReward32 g.2, Vector.replicate 0 Binary32.zero⟩ := fun _ _ => rfl
  obtain ⟨hS0, hS1, hS2, hS3, hS4, hS5, hS6, _⟩ := regimeShiftStream_run_shape idx A
  let a0 : Fin 2 := (A.act A.initial
    ((regimeShiftEmptyObs, ActionMask.all binaryProbeInterface.maxActions), 0)).1
  let a2 : Fin 2 := (A.act (M.run A 2).2
    ((regimeShiftEmptyObs, ActionMask.all binaryProbeInterface.maxActions), 0)).1
  have hPer0 : (⟨(M.observe (M.run A 0).1).1, (M.observe (M.run A 0).1).2,
      ratToReward32 (M.reward (M.run A 0).1), Vector.replicate 0 Binary32.zero⟩ :
      PolyPercept binaryProbeInterface) = W.percept regimeShiftStart := by
    change (⟨regimeShiftEmptyObs, ActionMask.all binaryProbeInterface.maxActions,
      ratToReward32 0, Vector.replicate 0 Binary32.zero⟩ : PolyPercept binaryProbeInterface) =
      ⟨regimeShiftEmptyObs, ActionMask.all binaryProbeInterface.maxActions,
      Binary32.zero, Vector.replicate 0 Binary32.zero⟩
    rw [ratToReward32_zero]
  have hAct0 : A.act A.initial (M.observe (M.run A 0).1, M.reward (M.run A 0).1) =
      P.act P.initial (W.percept regimeShiftStart) := by
    rw [hActEq, hPer0]; rfl
  have hL1 : PolyKernel.loop W P regimeShiftStart 1 =
      ((1, a0, ⟨0, by decide⟩), (M.run A 1).2) := by
    change (W.step regimeShiftStart (P.act P.initial (W.percept regimeShiftStart)).1,
      (P.act P.initial (W.percept regimeShiftStart)).2) = _
    rw [← hAct0]
    rfl
  have hPer1 : (⟨(M.observe (M.run A 1).1).1, (M.observe (M.run A 1).1).2,
      ratToReward32 (M.reward (M.run A 1).1), Vector.replicate 0 Binary32.zero⟩ :
      PolyPercept binaryProbeInterface) = W.percept (1, a0, ⟨0, by decide⟩) := by
    rw [hS1]
    by_cases hEq : a0 = idx.1
    · have hBeq : (a0 == idx.1) = true := beq_iff_eq.mpr hEq
      dsimp only [M, W, regimeShiftStreamMember, regimeShiftProbeWorld, regimeShiftPercept]
      rw [ite_eq_left hBeq, ite_eq_left hEq]
      change (⟨regimeShiftEmptyObs, singletonMask2 (otherFin2 a0), ratToReward32 1,
        Vector.replicate 0 Binary32.zero⟩ : PolyPercept binaryProbeInterface) =
        ⟨regimeShiftEmptyObs, singletonMask2 (otherFin2 a0), Binary32.one,
        Vector.replicate 0 Binary32.zero⟩
      rw [ratToReward32_one]
    · have hBeq : ¬ (a0 == idx.1) = true := fun h => hEq (beq_iff_eq.mp h)
      dsimp only [M, W, regimeShiftStreamMember, regimeShiftProbeWorld, regimeShiftPercept]
      rw [ite_eq_right hBeq, ite_eq_right hEq]
      change (⟨regimeShiftEmptyObs, singletonMask2 (otherFin2 a0), ratToReward32 (-1),
        Vector.replicate 0 Binary32.zero⟩ : PolyPercept binaryProbeInterface) =
        ⟨regimeShiftEmptyObs, singletonMask2 (otherFin2 a0), Binary32.one.negate,
        Vector.replicate 0 Binary32.zero⟩
      rw [ratToReward32_negOne]
  have hL2 : PolyKernel.loop W P regimeShiftStart 2 =
      ((2, a0, ⟨0, by decide⟩), (M.run A 2).2) := by
    change PolyKernel.interact W P (PolyKernel.loop W P regimeShiftStart 1) = _
    rw [hL1]; unfold PolyKernel.interact; rw [← hPer1]; rfl
  have hPer2 : (⟨regimeShiftEmptyObs, ActionMask.all binaryProbeInterface.maxActions,
      ratToReward32 0, Vector.replicate 0 Binary32.zero⟩ :
      PolyPercept binaryProbeInterface) = W.percept (2, a0, ⟨0, by decide⟩) := by
    simp [W, regimeShiftProbeWorld, regimeShiftPercept, ratToReward32_zero]
  have hA2 : a2 = PolyKernel.actionAt W P regimeShiftStart 2 := by
    unfold PolyKernel.actionAt PolyKernel.memoryAt PolyKernel.perceptAt PolyKernel.stateAt
    rw [hL2, ← hPer2]; rfl
  have hPer2M : (⟨(M.observe (M.run A 2).1).1, (M.observe (M.run A 2).1).2,
      ratToReward32 (M.reward (M.run A 2).1), Vector.replicate 0 Binary32.zero⟩ :
      PolyPercept binaryProbeInterface) = W.percept (2, a0, ⟨0, by decide⟩) := by
    rw [hS2]; exact hPer2
  have hAct2 : A.act (M.run A 2).2 (M.observe (M.run A 2).1, M.reward (M.run A 2).1) =
      P.act (M.run A 2).2 (W.percept (2, a0, ⟨0, by decide⟩)) := by
    rw [hActEq, hPer2M]
  have hAct2Fst : (P.act (M.run A 2).2 (W.percept (2, a0, ⟨0, by decide⟩))).1 = a2 := by
    rw [← hAct2, hS2]; rfl
  have hL3 : PolyKernel.loop W P regimeShiftStart 3 = ((3, a0, a2), (M.run A 3).2) := by
    change PolyKernel.interact W P (PolyKernel.loop W P regimeShiftStart 2) = _
    rw [hL2]; unfold PolyKernel.interact
    refine Prod.ext ?_ ?_
    · change W.step (2, a0, ⟨0, by decide⟩) _ = (3, a0, a2)
      rw [hAct2Fst]; rfl
    · rw [← hAct2]; rfl
  have hPer3 : (⟨(M.observe (M.run A 3).1).1, (M.observe (M.run A 3).1).2,
      ratToReward32 (M.reward (M.run A 3).1), Vector.replicate 0 Binary32.zero⟩ :
      PolyPercept binaryProbeInterface) = W.percept (3, a0, a2) := by
    by_cases hEq : a2 = idx.2
    · have hS3' : (M.run A 3).1 = .probeHit2 := by
        rw [hS3]; exact ite_eq_left (beq_iff_eq.mpr hEq)
      rw [hS3']
      change (⟨regimeShiftEmptyObs, ActionMask.all binaryProbeInterface.maxActions,
        ratToReward32 16, Vector.replicate 0 Binary32.zero⟩ : PolyPercept binaryProbeInterface) =
        regimeShiftPercept (ActionMask.all binaryProbeInterface.maxActions)
          (if a2 = idx.2 then b32_16 else b32_neg16)
      rw [ite_eq_left hEq, ratToReward32_16]; rfl
    · have hBeq : ¬ (a2 == idx.2) = true := fun h => hEq (beq_iff_eq.mp h)
      have hS3' : (M.run A 3).1 = .probeMiss2 := by
        rw [hS3]; exact ite_eq_right hBeq
      rw [hS3']
      change (⟨regimeShiftEmptyObs, ActionMask.all binaryProbeInterface.maxActions,
        ratToReward32 (-16),
        Vector.replicate 0 Binary32.zero⟩ : PolyPercept binaryProbeInterface) =
        regimeShiftPercept (ActionMask.all binaryProbeInterface.maxActions)
          (if a2 = idx.2 then b32_16 else b32_neg16)
      rw [ite_eq_right hEq, ratToReward32_neg16]; rfl
  have hL4 : PolyKernel.loop W P regimeShiftStart 4 = ((4, a0, a2), (M.run A 4).2) := by
    change PolyKernel.interact W P (PolyKernel.loop W P regimeShiftStart 3) = _
    rw [hL3]; unfold PolyKernel.interact; rw [← hPer3]; rfl
  have hPer4 : (⟨(M.observe (M.run A 4).1).1, (M.observe (M.run A 4).1).2,
      ratToReward32 (M.reward (M.run A 4).1), Vector.replicate 0 Binary32.zero⟩ :
      PolyPercept binaryProbeInterface) = W.percept (4, a0, a2) := by
    rw [hS4]
    simp [M, W, regimeShiftStreamMember, regimeShiftProbeWorld, regimeShiftPercept,
      ratToReward32_zero]
  have hL5 : PolyKernel.loop W P regimeShiftStart 5 = ((5, a0, a2), (M.run A 5).2) := by
    change PolyKernel.interact W P (PolyKernel.loop W P regimeShiftStart 4) = _
    rw [hL4]; unfold PolyKernel.interact; rw [← hPer4]; rfl
  have hPer5 : (⟨(M.observe (M.run A 5).1).1, (M.observe (M.run A 5).1).2,
      ratToReward32 (M.reward (M.run A 5).1), Vector.replicate 0 Binary32.zero⟩ :
      PolyPercept binaryProbeInterface) = W.percept (5, a0, a2) := by
    rw [hS5]
    simp [M, W, regimeShiftStreamMember, regimeShiftProbeWorld, regimeShiftPercept,
      ratToReward32_zero]
  have hL6 : PolyKernel.loop W P regimeShiftStart 6 = ((6, a0, a2), (M.run A 6).2) := by
    change PolyKernel.interact W P (PolyKernel.loop W P regimeShiftStart 5) = _
    rw [hL5]; unfold PolyKernel.interact; rw [← hPer5]; rfl
  have hPer6 : (⟨regimeShiftEmptyObs, ActionMask.all binaryProbeInterface.maxActions,
      ratToReward32 0, Vector.replicate 0 Binary32.zero⟩ :
      PolyPercept binaryProbeInterface) = W.percept (6, a0, a2) := by
    simp [W, regimeShiftProbeWorld, regimeShiftPercept, ratToReward32_zero]
  have hA6 : (A.act (M.run A 6).2
      ((regimeShiftEmptyObs, ActionMask.all binaryProbeInterface.maxActions), 0)).1 =
      PolyKernel.actionAt W P regimeShiftStart 6 := by
    unfold PolyKernel.actionAt PolyKernel.memoryAt PolyKernel.perceptAt PolyKernel.stateAt
    rw [hL6, ← hPer6]; rfl
  exact ⟨hA2, hA6⟩

theorem v2WireFactory_regimeShiftStream_a2_a6 (idx : Fin 2 × Fin 2) :
    let A := wireFactoryStreamAgent v2WireFactory binaryProbeWireInterface rfl 0
    (A.act ((regimeShiftStreamMember idx).run A 2).2
      ((regimeShiftEmptyObs, ActionMask.all binaryProbeInterface.maxActions), 0)).1 = idx.1 ∧
    (A.act ((regimeShiftStreamMember idx).run A 6).2
      ((regimeShiftEmptyObs, ActionMask.all binaryProbeInterface.maxActions), 0)).1 = idx.2 := by
  intro A
  obtain ⟨hS2, hS6⟩ := regimeShiftStream_sync_poly v2WireFactory 0 idx
  rw [hS2, hS6]
  have hJoint := v2WireFactory_regimeShift_joint_solves 0 v2Seed0_noExplore26 idx
    (ActionPerm.id binaryProbeInterface.maxActions.word.toNat)
    (PolyObsRelabel.id binaryProbeInterface)
  have hId2 :=
    (actionAt_permutePolyWorld_id
      (relabelPolyWorld (PolyObsRelabel.id binaryProbeInterface) (regimeShiftProbeWorld idx))
      (wireFactoryPolyAgent v2WireFactory binaryProbeWireInterface 0)
      regimeShiftStart 2).trans
    (actionAt_relabelPolyWorld_id (regimeShiftProbeWorld idx)
      (wireFactoryPolyAgent v2WireFactory binaryProbeWireInterface 0)
      regimeShiftStart 2)
  have hId6 :=
    (actionAt_permutePolyWorld_id
      (relabelPolyWorld (PolyObsRelabel.id binaryProbeInterface) (regimeShiftProbeWorld idx))
      (wireFactoryPolyAgent v2WireFactory binaryProbeWireInterface 0)
      regimeShiftStart 6).trans
    (actionAt_relabelPolyWorld_id (regimeShiftProbeWorld idx)
      (wireFactoryPolyAgent v2WireFactory binaryProbeWireInterface 0)
      regimeShiftStart 6)
  rcases hJoint with ⟨h2, h6⟩
  change ((ActionPerm.id binaryProbeInterface.maxActions.word.toNat).invFun _).val = _ at h2 h6
  rw [show (ActionPerm.id binaryProbeInterface.maxActions.word.toNat).invFun _ = _ from rfl,
    hId2] at h2
  rw [show (ActionPerm.id binaryProbeInterface.maxActions.word.toNat).invFun _ = _ from rfl,
    hId6] at h6
  exact ⟨Fin.ext h2, Fin.ext h6⟩

theorem v2WireFactory_regimeShiftStream_total :
    (regimeShiftStreamTrial v2WireFactory).totalStreamReward
      (regimeShiftStreamTrial v2WireFactory).agent = 64 := by
  let A := wireFactoryStreamAgent v2WireFactory binaryProbeWireInterface rfl 0
  unfold StreamTrial.totalStreamReward StreamTrial.streamEarned StreamTrial.horizonSteps
    StreamTrial.stateAt
  simp only [regimeShiftStreamTrial, regimeShiftCounted, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero]
  change ((List.range 8).map fun t =>
      (regimeShiftStreamMember (⟨0, by decide⟩, ⟨0, by decide⟩)).reward
      ((regimeShiftStreamMember (⟨0, by decide⟩, ⟨0, by decide⟩)).run A t).1).sum +
    (((List.range 8).map fun t =>
      (regimeShiftStreamMember (⟨0, by decide⟩, ⟨1, by decide⟩)).reward
      ((regimeShiftStreamMember (⟨0, by decide⟩, ⟨1, by decide⟩)).run A t).1).sum +
    (((List.range 8).map fun t =>
      (regimeShiftStreamMember (⟨1, by decide⟩, ⟨0, by decide⟩)).reward
      ((regimeShiftStreamMember (⟨1, by decide⟩, ⟨0, by decide⟩)).run A t).1).sum +
    ((List.range 8).map fun t =>
      (regimeShiftStreamMember (⟨1, by decide⟩, ⟨1, by decide⟩)).reward
      ((regimeShiftStreamMember (⟨1, by decide⟩, ⟨1, by decide⟩)).run A t).1).sum)) = 64
  rw [regimeShiftStream_earned_eq (⟨0, by decide⟩, ⟨0, by decide⟩) A,
    regimeShiftStream_earned_eq (⟨0, by decide⟩, ⟨1, by decide⟩) A,
    regimeShiftStream_earned_eq (⟨1, by decide⟩, ⟨0, by decide⟩) A,
    regimeShiftStream_earned_eq (⟨1, by decide⟩, ⟨1, by decide⟩) A,
    (v2WireFactory_regimeShiftStream_a2_a6 (⟨0, by decide⟩, ⟨0, by decide⟩)).1,
    (v2WireFactory_regimeShiftStream_a2_a6 (⟨0, by decide⟩, ⟨0, by decide⟩)).2,
    (v2WireFactory_regimeShiftStream_a2_a6 (⟨0, by decide⟩, ⟨1, by decide⟩)).1,
    (v2WireFactory_regimeShiftStream_a2_a6 (⟨0, by decide⟩, ⟨1, by decide⟩)).2,
    (v2WireFactory_regimeShiftStream_a2_a6 (⟨1, by decide⟩, ⟨0, by decide⟩)).1,
    (v2WireFactory_regimeShiftStream_a2_a6 (⟨1, by decide⟩, ⟨0, by decide⟩)).2,
    (v2WireFactory_regimeShiftStream_a2_a6 (⟨1, by decide⟩, ⟨1, by decide⟩)).1,
    (v2WireFactory_regimeShiftStream_a2_a6 (⟨1, by decide⟩, ⟨1, by decide⟩)).2]
  simp only [beq_self_eq_true, ↓reduceIte]
  let a0 : Fin 2 := (A.act A.initial
    ((regimeShiftEmptyObs, ActionMask.all binaryProbeInterface.maxActions), 0)).1
  have h01 : ((⟨0, by decide⟩ : Fin 2) == ⟨1, by decide⟩) = false := by decide
  have h10 : ((⟨1, by decide⟩ : Fin 2) == ⟨0, by decide⟩) = false := by decide
  change ((if a0 == ⟨0, by decide⟩ then (1 : Rat) else -1) + 16 + 16) +
    (((if a0 == ⟨0, by decide⟩ then (1 : Rat) else -1) +
      (if (⟨0, by decide⟩ : Fin 2) == ⟨1, by decide⟩ then (16 : Rat) else -16) + 16) +
    (((if a0 == ⟨1, by decide⟩ then (1 : Rat) else -1) +
      (if (⟨1, by decide⟩ : Fin 2) == ⟨0, by decide⟩ then (16 : Rat) else -16) + 16) +
    ((if a0 == ⟨1, by decide⟩ then (1 : Rat) else -1) + 16 + 16))) = 64
  rw [h01, h10]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rcases fin2_cases a0 with h | h <;> (rw [h]; simp; norm_num)

theorem v2WireFactory_regimeShiftStream_solves3 (idx : Fin 2 × Fin 2) :
    (regimeShiftStreamTrial v2WireFactory).solves
      (regimeShiftStreamTrial v2WireFactory).agent idx 3 = true := by
  let A := wireFactoryStreamAgent v2WireFactory binaryProbeWireInterface rfl 0
  unfold StreamTrial.solves StreamTrial.attemptTimes StreamTrial.stateAt
  simp only [regimeShiftStreamTrial, List.range_succ, List.range_zero, List.map_append,
    List.map_cons, List.map_nil, List.any_append, List.any_cons, List.any_nil, Bool.or_false]
  have h7 := (regimeShiftStream_run_shape idx A).2.2.2.2.2.2.2
  have hA6 := (v2WireFactory_regimeShiftStream_a2_a6 idx).2
  have hGoal7 : (regimeShiftStreamMember idx).goal
      ((regimeShiftStreamMember idx).run A 7).1 = true := by
    rw [h7, hA6]
    simp only [beq_self_eq_true, ↓reduceIte]
    rfl
  change ((regimeShiftStreamMember idx).goal ((regimeShiftStreamMember idx).run A 6).1 ||
    (regimeShiftStreamMember idx).goal ((regimeShiftStreamMember idx).run A 7).1) = true
  rw [hGoal7, Bool.or_true]

theorem v2WireFactory_regimeShiftStream_solves1_same (t1 : Fin 2) :
    (regimeShiftStreamTrial v2WireFactory).solves
      (regimeShiftStreamTrial v2WireFactory).agent (t1, t1) 1 = true := by
  let A := wireFactoryStreamAgent v2WireFactory binaryProbeWireInterface rfl 0
  unfold StreamTrial.solves StreamTrial.attemptTimes StreamTrial.stateAt
  simp only [regimeShiftStreamTrial, List.range_succ, List.range_zero, List.map_append,
    List.map_cons, List.map_nil, List.any_append, List.any_cons, List.any_nil, Bool.or_false]
  have h3 := (regimeShiftStream_run_shape (t1, t1) A).2.2.2.1
  have hA2 := (v2WireFactory_regimeShiftStream_a2_a6 (t1, t1)).1
  have hGoal3 : (regimeShiftStreamMember (t1, t1)).goal
      ((regimeShiftStreamMember (t1, t1)).run A 3).1 = true := by
    rw [h3, hA2]
    simp only [beq_self_eq_true, ↓reduceIte]
    rfl
  change ((regimeShiftStreamMember (t1, t1)).goal
      ((regimeShiftStreamMember (t1, t1)).run A 2).1 ||
    (regimeShiftStreamMember (t1, t1)).goal
      ((regimeShiftStreamMember (t1, t1)).run A 3).1) = true
  rw [hGoal3, Bool.or_true]

theorem v2WireFactory_regimeShift_meets_streamPostcondition :
    streamPostcondition.Meets (regimeShiftStreamTrial v2WireFactory) := by
  have hTot := v2WireFactory_regimeShiftStream_total
  refine streamPostcondition_meets.mpr
    ⟨regimeShiftCounted_nodup,
      show 3 < 2 * 4 by decide,
      show 0 + 1 < 4 by decide,
      fun idx _ t _ => regimeShiftStreamMember_rewardMatchesGoal idx _,
      ⟨(⟨0, by decide⟩, ⟨0, by decide⟩),
        show (⟨0, by decide⟩, ⟨0, by decide⟩) ∈ regimeShiftCounted by decide,
        1, show 1 + 0 + 1 < 4 by decide,
        v2WireFactory_regimeShiftStream_solves1_same ⟨0, by decide⟩⟩,
      v2WireFactory_streamAgent_memoryWithin binaryProbeWireInterface rfl 0,
      ?_, (fun hMode => by cases hMode), ?_, ?_, ?_⟩
  · intro B hB
    have hEq := regimeShiftStream_freezes3_total v2WireFactory B
      (keepsNothing_freezesOnTrial _ hB 3)
    change (regimeShiftStreamTrial v2WireFactory).totalStreamReward B <
      (regimeShiftStreamTrial v2WireFactory).totalStreamReward
        (regimeShiftStreamTrial v2WireFactory).agent
    rw [hEq, hTot]
    decide
  · intro B _ hF
    have hEq := regimeShiftStream_freezes3_total v2WireFactory B hF
    change (regimeShiftStreamTrial v2WireFactory).totalStreamReward B <
      (regimeShiftStreamTrial v2WireFactory).totalStreamReward
        (regimeShiftStreamTrial v2WireFactory).agent
    rw [hEq, hTot]
    decide
  · intro idx
    refine ⟨[], Nat.le_refl 0, fun n n' hle hlt hSame hs _ => ?_⟩
    change n' < 4 at hlt
    obtain ⟨h0, _, h2, _, h4, _, _, _⟩ := regimeShiftStream_run_shape idx
      (regimeShiftStreamTrial v2WireFactory).agent
    rcases (by omega :
        n' = n ∨ n' = 3 ∨ (n = 0 ∧ n' = 1) ∨ (n = 0 ∧ n' = 2) ∨ (n = 1 ∧ n' = 2))
      with rfl | rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hs
    · exact v2WireFactory_regimeShiftStream_solves3 idx
    · have hDiff := hSame 1 (by decide) (by decide)
      change ((regimeShiftStreamMember idx).run _ 2).1 =
        ((regimeShiftStreamMember idx).run _ 0).1 at hDiff
      rw [h2, h0] at hDiff; cases hDiff
    · have hDiff := hSame 1 (by decide) (by decide)
      change ((regimeShiftStreamMember idx).run _ 2).1 =
        ((regimeShiftStreamMember idx).run _ 0).1 at hDiff
      rw [h2, h0] at hDiff; cases hDiff
    · have hDiff := hSame 2 (by decide) (by decide)
      change ((regimeShiftStreamMember idx).run _ 4).1 =
        ((regimeShiftStreamMember idx).run _ 2).1 at hDiff
      rw [h4, h2] at hDiff; cases hDiff
  · intro idx n n' hle hlt hSame hs
    change n' + 0 < 4 at hlt
    obtain ⟨h0, _, h2, _, h4, _, _, _⟩ := regimeShiftStream_run_shape idx
      (regimeShiftStreamTrial v2WireFactory).agent
    rcases (by omega :
        n' = n ∨ n' = 3 ∨ (n = 0 ∧ n' = 1) ∨ (n = 0 ∧ n' = 2) ∨ (n = 1 ∧ n' = 2))
      with rfl | rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨n', le_rfl, Nat.le_add_right _ _, hs⟩
    · exact ⟨3, le_rfl, Nat.le_add_right _ _, v2WireFactory_regimeShiftStream_solves3 idx⟩
    · have hDiff := hSame 1 (by decide) (show 1 < 4 by decide)
      change ((regimeShiftStreamMember idx).run _ 2).1 =
        ((regimeShiftStreamMember idx).run _ 0).1 at hDiff
      rw [h2, h0] at hDiff; cases hDiff
    · have hDiff := hSame 2 (by decide) (show 2 < 4 by decide)
      change ((regimeShiftStreamMember idx).run _ 4).1 =
        ((regimeShiftStreamMember idx).run _ 0).1 at hDiff
      rw [h4, h0] at hDiff; cases hDiff
    · have hDiff := hSame 2 (by decide) (show 2 < 4 by decide)
      change ((regimeShiftStreamMember idx).run _ 4).1 =
        ((regimeShiftStreamMember idx).run _ 2).1 at hDiff
      rw [h4, h2] at hDiff; cases hDiff

theorem regimeShiftStreamTrial_refutes_const {AgentState : WireInterface → Type}
    (init : (w : WireInterface) → UInt64 → AgentState w)
    (wireEnv : WireInterface → Acorn.Wire.ResourceEnvelope) :
    ¬ streamPostcondition.Meets
      (regimeShiftStreamTrial (constWireFactory AgentState init wireEnv)) := by
  intro hMeets
  have hBeats := (streamPostcondition_meets.mp hMeets).2.2.2.2.2.2.1
  have hKeeps := constWireFactory_streamAgent_keepsNothing init wireEnv
    binaryProbeWireInterface rfl 0
  exact Rat.lt_irrefl (hBeats _ hKeeps)

theorem v2WireFactory_regimeShiftStream_nonVacuous_relearns :
    let w := regimeShiftStreamTrial v2WireFactory
    w.SameProblem (⟨0, by decide⟩, ⟨0, by decide⟩) 1 3 ∧
      w.solves w.agent (⟨0, by decide⟩, ⟨0, by decide⟩) 1 = true ∧
      w.solves w.agent (⟨0, by decide⟩, ⟨0, by decide⟩) 3 = true ∧
      w.solves w.agent (⟨0, by decide⟩, ⟨1, by decide⟩) 3 = true := by
  intro w
  obtain ⟨_, _, h2, _, _, _, h6, _⟩ := regimeShiftStream_run_shape
    (⟨0, by decide⟩, ⟨0, by decide⟩) w.agent
  refine ⟨?_, v2WireFactory_regimeShiftStream_solves1_same ⟨0, by decide⟩,
    v2WireFactory_regimeShiftStream_solves3 (⟨0, by decide⟩, ⟨0, by decide⟩),
    v2WireFactory_regimeShiftStream_solves3 (⟨0, by decide⟩, ⟨1, by decide⟩)⟩
  change ((regimeShiftStreamMember (⟨0, by decide⟩, ⟨0, by decide⟩)).run w.agent 6).1 =
    ((regimeShiftStreamMember (⟨0, by decide⟩, ⟨0, by decide⟩)).run w.agent 2).1
  rw [h6, h2]

end AcornVerif.V2.AgentV2CapacityPerceivingStream
