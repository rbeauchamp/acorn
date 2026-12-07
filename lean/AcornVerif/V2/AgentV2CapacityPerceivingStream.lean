module

public import AcornVerif.Intent.StreamPostcondition
public import AcornVerif.V2.AgentV2CapacityMemory
public import AcornVerif.V2.AgentV2CapacityRegimeShiftHold
public import AcornVerif.V2.AgentV2PerceivingFrame2

@[expose] public section

namespace AcornVerif.V2.AgentV2CapacityPerceivingStream

open LeanIntent
open Acorn Acorn.Poly Acorn.Wire Acorn.V2.Agent
open AcornVerif.PolyKernel AcornVerif.NonInterference
open AcornVerif.Intent.Postcondition
open AcornVerif.Intent.StreamPostcondition
open AcornVerif.Intent.Frame2Implementation
open AcornVerif.V2.AgentV2Core AcornVerif.V2.AgentV2Frame2 AcornVerif.V2.AgentV2Frame2Float
open AcornVerif.V2.AgentV2PerceivingFrame2Select
open AcornVerif.V2.AgentV2PerceivingFrame2Worlds
open AcornVerif.V2.AgentV2PerceivingFrame2
open AcornVerif.V2.AgentV2CapacityMemory
open AcornVerif.V2.AgentV2CapacityRegimeShiftPlan
open AcornVerif.V2.AgentV2CapacityRegimeShiftHold

def ratToReward32 (r : Rat) : Binary32 :=
  if r == 30 then b32_30
  else if r == -30 then b32_neg30
  else if r == 16 then b32_16
  else if r == -16 then b32_neg16
  else if r == 1 then Binary32.one
  else if r == -1 then Binary32.one.negate
  else if r == (1 / 128 : Rat) then b32_inv128
  else if r == -(1 / 128 : Rat) then b32_negInv128
  else Binary32.zero

theorem ratToReward32_zero : ratToReward32 0 = Binary32.zero := by
  simp only [ratToReward32, beq_iff_eq]; norm_num
theorem ratToReward32_30 : ratToReward32 30 = b32_30 := by decide
theorem ratToReward32_neg30 : ratToReward32 (-30) = b32_neg30 := by decide
theorem ratToReward32_16 : ratToReward32 16 = b32_16 := by decide
theorem ratToReward32_neg16 : ratToReward32 (-16) = b32_neg16 := by decide
theorem ratToReward32_one : ratToReward32 1 = Binary32.one := by decide
theorem ratToReward32_negOne : ratToReward32 (-1) = Binary32.one.negate := by decide
theorem ratToReward32_inv128 : ratToReward32 (1 / 128) = b32_inv128 := by
  simp only [ratToReward32, beq_iff_eq]; norm_num
theorem ratToReward32_negInv128 : ratToReward32 (-(1 / 128)) = b32_negInv128 := by
  simp only [ratToReward32, beq_iff_eq]; norm_num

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

theorem keepsNothing_memory_eq {Obs Act : Type}
    (M₁ M₂ : Member Obs Act) (B : AcornVerif.Intent.WorldInterface.Agent Obs Act)
    (hK : KeepsNothing B) : ∀ t : Nat, (M₁.run B t).2 = (M₂.run B t).2
  | 0 => rfl
  | t + 1 => by
      change (B.act (M₁.run B t).2 _).2 = (B.act (M₂.run B t).2 _).2
      rw [keepsNothing_memory_eq M₁ M₂ B hK t]
      exact hK _ _ _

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

theorem ite_rat_le_pos (b : Bool) (c : Rat) (hc : 0 ≤ c) :
    (if b then c else -c) ≤ c := by
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]; linarith
  · simp only [↓reduceIte]; exact le_rfl

inductive PerceivingStreamState where
  | pAsk
  | pInitCue
  | pProbeHit (a : Fin 2)
  | pProbeMiss (a : Fin 2)
  | pCue0
  | pCue1
  | pCueAsk
  | pFinalHit
  | pFinalMiss
  | pDone0
  | pDone1
  | rsAsk0
  | rsProbeHit1 (a : Fin 2)
  | rsProbeMiss1 (a : Fin 2)
  | rsAsk1
  | rsProbeHit2
  | rsProbeMiss2
  | rsAsk2
  | rsHoldHit2
  | rsHoldMiss2
  deriving DecidableEq

abbrev PerceivingStreamIdx : Type := (Fin 2 × Bool) ⊕ (Fin 2 × Fin 2)

def perceivingStreamObsOf (hasCue : Bool) : StructuredObs 1 0 :=
  if hasCue then perceivingCueObs perceivingCueToken else perceivingEmptyObs

def perceivingStreamMember (idx : PerceivingStreamIdx) :
    Member (WireStreamObs perceivingProbeWireInterface) (Fin 2) where
  State := PerceivingStreamState
  start :=
    match idx with
    | .inl (_, hasCue) => if hasCue then .pInitCue else .pAsk
    | .inr _ => .rsAsk0
  observe :=
    match idx with
    | .inl (_, hasCue) => fun
        | .pProbeHit a => (perceivingEmptyObs, singletonMask2 (otherFin2 a))
        | .pProbeMiss a => (perceivingEmptyObs, singletonMask2 (otherFin2 a))
        | .pCue0 =>
            (perceivingStreamObsOf hasCue, ActionMask.all perceivingProbeInterface.maxActions)
        | .pCue1 =>
            (perceivingStreamObsOf hasCue, ActionMask.all perceivingProbeInterface.maxActions)
        | .pCueAsk =>
            (perceivingStreamObsOf hasCue, ActionMask.all perceivingProbeInterface.maxActions)
        | .pFinalHit =>
            (perceivingStreamObsOf hasCue, ActionMask.all perceivingProbeInterface.maxActions)
        | .pFinalMiss =>
            (perceivingStreamObsOf hasCue, ActionMask.all perceivingProbeInterface.maxActions)
        | _ => (perceivingEmptyObs, ActionMask.all perceivingProbeInterface.maxActions)
    | .inr _ => fun
        | .rsProbeHit1 a => (perceivingEmptyObs, singletonMask2 (otherFin2 a))
        | .rsProbeMiss1 a => (perceivingEmptyObs, singletonMask2 (otherFin2 a))
        | _ => (perceivingEmptyObs, ActionMask.all perceivingProbeInterface.maxActions)
  reward := fun
    | .pProbeHit _ => 30
    | .pProbeMiss _ => -30
    | .pCue1 => -16
    | .pFinalHit => 30
    | .pFinalMiss => -30
    | .rsProbeHit1 _ => 1
    | .rsProbeMiss1 _ => -1
    | .rsProbeHit2 => 16
    | .rsProbeMiss2 => -16
    | .rsHoldHit2 => 1 / 128
    | .rsHoldMiss2 => -(1 / 128)
    | _ => 0
  step :=
    match idx with
    | .inl (t1, hasCue) => fun
        | .pAsk, a => if a == t1 then .pProbeHit a else .pProbeMiss a
        | .pInitCue, a => if a == t1 then .pProbeHit a else .pProbeMiss a
        | .pProbeHit _, _ => .pCue0
        | .pProbeMiss _, _ => .pCue0
        | .pCue0, _ => .pCue1
        | .pCue1, _ => if hasCue then .pCueAsk else .pAsk
        | .pCueAsk, a =>
            if a == perceivingGoalAction (t1, hasCue) then .pFinalHit else .pFinalMiss
        | .pFinalHit, _ => .pDone0
        | .pFinalMiss, _ => .pDone0
        | .pDone0, _ => .pDone1
        | .pDone1, _ => .pDone1
        | s, _ => s
    | .inr (t1, t2) => fun
        | .rsAsk0, a => if a == t1 then .rsProbeHit1 a else .rsProbeMiss1 a
        | .rsProbeHit1 _, _ => .rsAsk1
        | .rsProbeMiss1 _, _ => .rsAsk1
        | .rsAsk1, a => if a == t2 then .rsProbeHit2 else .rsProbeMiss2
        | .rsProbeHit2, _ => .rsAsk2
        | .rsProbeMiss2, _ => .rsAsk2
        | .rsAsk2, a => if a == t2 then .rsHoldHit2 else .rsHoldMiss2
        | .rsHoldHit2, _ => .rsAsk2
        | .rsHoldMiss2, _ => .rsAsk2
        | s, _ => s
  goal := fun
    | .pProbeHit _ => true
    | .pFinalHit => true
    | .rsProbeHit1 _ => true
    | .rsProbeHit2 => true
    | .rsHoldHit2 => true
    | _ => false

def perceivingCounted : List PerceivingStreamIdx :=
  [.inl (⟨0, by decide⟩, false), .inl (⟨0, by decide⟩, true),
   .inl (⟨1, by decide⟩, false), .inl (⟨1, by decide⟩, true),
   .inr (⟨0, by decide⟩, ⟨0, by decide⟩), .inr (⟨0, by decide⟩, ⟨1, by decide⟩),
   .inr (⟨1, by decide⟩, ⟨0, by decide⟩), .inr (⟨1, by decide⟩, ⟨1, by decide⟩)]

theorem perceivingCounted_nodup : perceivingCounted.Nodup := by decide

def perceivingStreamTrial {AgentState : WireInterface → Type}
    (factory : PolyWireFactory AgentState) : StreamTrial where
  Obs := WireStreamObs perceivingProbeWireInterface
  Act := Fin 2
  Index := PerceivingStreamIdx
  member := perceivingStreamMember
  counted := perceivingCounted
  length := 2
  horizon := 4
  lapses := 0
  stopStep := 3
  mode := .threeRivals
  WithinBound := StreamMemoryWithin (v2StateBits (AgentConfig.forWire perceivingProbeWireInterface))
  agent := wireFactoryStreamAgent factory perceivingProbeWireInterface rfl 0

theorem perceivingStreamMember_rewardMatchesGoal (idx : PerceivingStreamIdx)
    (s : PerceivingStreamState) :
    0 < (perceivingStreamMember idx).reward s ↔ (perceivingStreamMember idx).goal s = true := by
  cases s <;> simp [perceivingStreamMember]

theorem perceivingStream_run_shape_inl (idx : Fin 2 × Bool)
    (B : AcornVerif.Intent.WorldInterface.Agent
      (WireStreamObs perceivingProbeWireInterface) (Fin 2)) :
    let M := perceivingStreamMember (.inl idx)
    let a0 := (B.act B.initial
      ((perceivingEmptyObs, ActionMask.all perceivingProbeInterface.maxActions), 0)).1
    let a4 := (B.act (M.run B 4).2
      ((perceivingStreamObsOf idx.2, ActionMask.all perceivingProbeInterface.maxActions), 0)).1
    (M.run B 0).1 = (if idx.2 then .pInitCue else .pAsk) ∧
    (M.run B 1).1 = (if a0 == idx.1 then .pProbeHit a0 else .pProbeMiss a0) ∧
    (M.run B 2).1 = .pCue0 ∧
    (M.run B 3).1 = .pCue1 ∧
    (M.run B 4).1 = (if idx.2 then .pCueAsk else .pAsk) ∧
    (M.run B 5).1 =
      (if idx.2 then
        (if a4 == perceivingGoalAction idx then .pFinalHit else .pFinalMiss)
       else
        (if a4 == idx.1 then .pProbeHit a4 else .pProbeMiss a4)) ∧
    (M.run B 6).1 = (if idx.2 then .pDone0 else .pCue0) ∧
    (M.run B 7).1 = (if idx.2 then .pDone1 else .pCue1) := by
  rcases idx with ⟨t1, hasCue⟩
  intro M a0 a4
  have h0 : (M.run B 0).1 = if hasCue then .pInitCue else .pAsk := rfl
  have hObs0 : (M.observe (M.run B 0).1, M.reward (M.run B 0).1) =
      ((perceivingEmptyObs, ActionMask.all perceivingProbeInterface.maxActions), 0) := by
    rw [h0]; cases hasCue <;> rfl
  have h1 : (M.run B 1).1 = if a0 == t1 then .pProbeHit a0 else .pProbeMiss a0 := by
    change M.step (M.run B 0).1
      (B.act B.initial (M.observe (M.run B 0).1, M.reward (M.run B 0).1)).1 = _
    rw [hObs0, h0]; cases hasCue <;> rfl
  have h2 : (M.run B 2).1 = .pCue0 := by
    change M.step (M.run B 1).1 _ = .pCue0
    rw [h1]; cases a0 == t1 <;> rfl
  have h3 : (M.run B 3).1 = .pCue1 := by
    change M.step (M.run B 2).1 _ = .pCue1; rw [h2]; rfl
  have h4 : (M.run B 4).1 = if hasCue then .pCueAsk else .pAsk := by
    change M.step (M.run B 3).1 _ = _; rw [h3]; rfl
  have hObs4 : (M.observe (M.run B 4).1, M.reward (M.run B 4).1) =
      ((perceivingStreamObsOf hasCue, ActionMask.all perceivingProbeInterface.maxActions), 0) := by
    rw [h4]; cases hasCue <;> rfl
  have h5 : (M.run B 5).1 =
      if hasCue then (if a4 == perceivingGoalAction (t1, hasCue) then .pFinalHit else .pFinalMiss)
      else (if a4 == t1 then .pProbeHit a4 else .pProbeMiss a4) := by
    change M.step (M.run B 4).1
      (B.act (M.run B 4).2 (M.observe (M.run B 4).1, M.reward (M.run B 4).1)).1 = _
    rw [hObs4, h4]; cases hasCue <;> rfl
  have h6 : (M.run B 6).1 = if hasCue then .pDone0 else .pCue0 := by
    change M.step (M.run B 5).1 _ = _
    rw [h5]
    cases hasCue
    · simp only [Bool.false_eq_true, ↓reduceIte]; cases a4 == t1 <;> rfl
    · simp only [↓reduceIte]; cases a4 == perceivingGoalAction (t1, true) <;> rfl
  have h7 : (M.run B 7).1 = if hasCue then .pDone1 else .pCue1 := by
    change M.step (M.run B 6).1 _ = _
    rw [h6]; cases hasCue <;> rfl
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩

theorem perceivingStream_run_shape_inr (idx : Fin 2 × Fin 2)
    (B : AcornVerif.Intent.WorldInterface.Agent
      (WireStreamObs perceivingProbeWireInterface) (Fin 2)) :
    let M := perceivingStreamMember (.inr idx)
    let a0 := (B.act B.initial
      ((perceivingEmptyObs, ActionMask.all perceivingProbeInterface.maxActions), 0)).1
    let a2 := (B.act (M.run B 2).2
      ((perceivingEmptyObs, ActionMask.all perceivingProbeInterface.maxActions), 0)).1
    let a4 := (B.act (M.run B 4).2
      ((perceivingEmptyObs, ActionMask.all perceivingProbeInterface.maxActions), 0)).1
    let a6 := (B.act (M.run B 6).2
      ((perceivingEmptyObs, ActionMask.all perceivingProbeInterface.maxActions), 0)).1
    (M.run B 0).1 = .rsAsk0 ∧
    (M.run B 1).1 = (if a0 == idx.1 then .rsProbeHit1 a0 else .rsProbeMiss1 a0) ∧
    (M.run B 2).1 = .rsAsk1 ∧
    (M.run B 3).1 = (if a2 == idx.2 then .rsProbeHit2 else .rsProbeMiss2) ∧
    (M.run B 4).1 = .rsAsk2 ∧
    (M.run B 5).1 = (if a4 == idx.2 then .rsHoldHit2 else .rsHoldMiss2) ∧
    (M.run B 6).1 = .rsAsk2 ∧
    (M.run B 7).1 = (if a6 == idx.2 then .rsHoldHit2 else .rsHoldMiss2) := by
  intro M a0 a2 a4 a6
  have h0 : (M.run B 0).1 = .rsAsk0 := rfl
  have h1 : (M.run B 1).1 = if a0 == idx.1 then .rsProbeHit1 a0 else .rsProbeMiss1 a0 := rfl
  have h2 : (M.run B 2).1 = .rsAsk1 := by
    change M.step (M.run B 1).1 _ = .rsAsk1; rw [h1]; cases a0 == idx.1 <;> rfl
  have h3 : (M.run B 3).1 = if a2 == idx.2 then .rsProbeHit2 else .rsProbeMiss2 := by
    change M.step (M.run B 2).1
      (B.act (M.run B 2).2 (M.observe (M.run B 2).1, M.reward (M.run B 2).1)).1 = _
    rw [h2]; rfl
  have h4 : (M.run B 4).1 = .rsAsk2 := by
    change M.step (M.run B 3).1 _ = .rsAsk2; rw [h3]; cases a2 == idx.2 <;> rfl
  have h5 : (M.run B 5).1 = if a4 == idx.2 then .rsHoldHit2 else .rsHoldMiss2 := by
    change M.step (M.run B 4).1
      (B.act (M.run B 4).2 (M.observe (M.run B 4).1, M.reward (M.run B 4).1)).1 = _
    rw [h4]; rfl
  have h6 : (M.run B 6).1 = .rsAsk2 := by
    change M.step (M.run B 5).1 _ = .rsAsk2; rw [h5]; cases a4 == idx.2 <;> rfl
  have h7 : (M.run B 7).1 = if a6 == idx.2 then .rsHoldHit2 else .rsHoldMiss2 := by
    change M.step (M.run B 6).1
      (B.act (M.run B 6).2 (M.observe (M.run B 6).1, M.reward (M.run B 6).1)).1 = _
    rw [h6]; rfl
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩

theorem perceivingStream_earned_inl (idx : Fin 2 × Bool)
    (B : AcornVerif.Intent.WorldInterface.Agent
      (WireStreamObs perceivingProbeWireInterface) (Fin 2)) :
    let M := perceivingStreamMember (.inl idx)
    let a0 := (B.act B.initial
      ((perceivingEmptyObs, ActionMask.all perceivingProbeInterface.maxActions), 0)).1
    let a4 := (B.act (M.run B 4).2
      ((perceivingStreamObsOf idx.2, ActionMask.all perceivingProbeInterface.maxActions), 0)).1
    ((List.range 8).map fun t => M.reward (M.run B t).1).sum =
      (if a0 == idx.1 then (30 : Rat) else -30) + (-16) +
        (if a4 == perceivingGoalAction idx then (30 : Rat) else -30) +
        (if idx.2 then (0 : Rat) else -16) := by
  intro M a0 a4
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := perceivingStream_run_shape_inl idx B
  change M.reward (M.run B 0).1 + (M.reward (M.run B 1).1 + (M.reward (M.run B 2).1 +
    (M.reward (M.run B 3).1 + (M.reward (M.run B 4).1 + (M.reward (M.run B 5).1 +
    (M.reward (M.run B 6).1 + (M.reward (M.run B 7).1 + 0))))))) = _
  rw [h0, h1, h2, h3, h4, h5, h6, h7]
  have hR0 : M.reward (if idx.2 then .pInitCue else .pAsk) = 0 := by cases idx.2 <;> rfl
  have hR1 : M.reward (if a0 == idx.1 then .pProbeHit a0 else .pProbeMiss a0) =
      if a0 == idx.1 then (30 : Rat) else -30 := by cases a0 == idx.1 <;> rfl
  have hR2 : M.reward .pCue0 = 0 := rfl
  have hR3 : M.reward .pCue1 = -16 := rfl
  have hR4 : M.reward (if idx.2 then .pCueAsk else .pAsk) = 0 := by cases idx.2 <;> rfl
  have hR5 : M.reward (if idx.2 then
        (if a4 == perceivingGoalAction idx then .pFinalHit else .pFinalMiss)
       else
        (if a4 == idx.1 then .pProbeHit a4 else .pProbeMiss a4)) =
      if a4 == perceivingGoalAction idx then (30 : Rat) else -30 := by
    cases hc : idx.2
    · simp only [Bool.false_eq_true, ↓reduceIte, perceivingGoalAction, hc]
      cases a4 == idx.1 <;> rfl
    · simp only [↓reduceIte]
      cases a4 == perceivingGoalAction idx <;> rfl
  have hR6 : M.reward (if idx.2 then .pDone0 else .pCue0) = 0 := by cases idx.2 <;> rfl
  have hR7 : M.reward (if idx.2 then .pDone1 else .pCue1) =
      if idx.2 then (0 : Rat) else -16 := by cases idx.2 <;> rfl
  rw [hR0, hR1, hR2, hR3, hR4, hR5, hR6, hR7]
  ring

theorem perceivingStream_earned_inr (idx : Fin 2 × Fin 2)
    (B : AcornVerif.Intent.WorldInterface.Agent
      (WireStreamObs perceivingProbeWireInterface) (Fin 2)) :
    let M := perceivingStreamMember (.inr idx)
    let a0 := (B.act B.initial
      ((perceivingEmptyObs, ActionMask.all perceivingProbeInterface.maxActions), 0)).1
    let a2 := (B.act (M.run B 2).2
      ((perceivingEmptyObs, ActionMask.all perceivingProbeInterface.maxActions), 0)).1
    let a4 := (B.act (M.run B 4).2
      ((perceivingEmptyObs, ActionMask.all perceivingProbeInterface.maxActions), 0)).1
    let a6 := (B.act (M.run B 6).2
      ((perceivingEmptyObs, ActionMask.all perceivingProbeInterface.maxActions), 0)).1
    ((List.range 8).map fun t => M.reward (M.run B t).1).sum =
      (if a0 == idx.1 then (1 : Rat) else -1) +
        (if a2 == idx.2 then (16 : Rat) else -16) +
        (if a4 == idx.2 then (1 / 128 : Rat) else -(1 / 128)) +
        (if a6 == idx.2 then (1 / 128 : Rat) else -(1 / 128)) := by
  intro M a0 a2 a4 a6
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := perceivingStream_run_shape_inr idx B
  change M.reward (M.run B 0).1 + (M.reward (M.run B 1).1 + (M.reward (M.run B 2).1 +
    (M.reward (M.run B 3).1 + (M.reward (M.run B 4).1 + (M.reward (M.run B 5).1 +
    (M.reward (M.run B 6).1 + (M.reward (M.run B 7).1 + 0))))))) = _
  rw [h0, h1, h2, h3, h4, h5, h6, h7]
  have hR1 : M.reward (if a0 == idx.1 then .rsProbeHit1 a0 else .rsProbeMiss1 a0) =
      if a0 == idx.1 then (1 : Rat) else -1 := by cases a0 == idx.1 <;> rfl
  have hR3 : M.reward (if a2 == idx.2 then .rsProbeHit2 else .rsProbeMiss2) =
      if a2 == idx.2 then (16 : Rat) else -16 := by cases a2 == idx.2 <;> rfl
  have hR5 : M.reward (if a4 == idx.2 then .rsHoldHit2 else .rsHoldMiss2) =
      if a4 == idx.2 then (1 / 128 : Rat) else -(1 / 128) := by cases a4 == idx.2 <;> rfl
  have hR7 : M.reward (if a6 == idx.2 then .rsHoldHit2 else .rsHoldMiss2) =
      if a6 == idx.2 then (1 / 128 : Rat) else -(1 / 128) := by cases a6 == idx.2 <;> rfl
  rw [hR1, hR3, hR5, hR7]
  change 0 + ((if a0 == idx.1 then (1 : Rat) else -1) + (0 +
    ((if a2 == idx.2 then (16 : Rat) else -16) + (0 +
    ((if a4 == idx.2 then (1 / 128 : Rat) else -(1 / 128)) + (0 +
    ((if a6 == idx.2 then (1 / 128 : Rat) else -(1 / 128)) + 0))))))) = _
  ring

private theorem perceivingStream_total_expand {AgentState : WireInterface → Type}
    (factory : PolyWireFactory AgentState)
    (B : AcornVerif.Intent.WorldInterface.Agent
      (WireStreamObs perceivingProbeWireInterface) (Fin 2)) :
    (perceivingStreamTrial factory).totalStreamReward B =
      (((List.range 8).map fun t => (perceivingStreamMember (.inl (⟨0, by decide⟩, false))).reward
          ((perceivingStreamMember (.inl (⟨0, by decide⟩, false))).run B t).1).sum +
        (((List.range 8).map fun t => (perceivingStreamMember (.inl (⟨0, by decide⟩, true))).reward
          ((perceivingStreamMember (.inl (⟨0, by decide⟩, true))).run B t).1).sum +
        (((List.range 8).map fun t => (perceivingStreamMember (.inl (⟨1, by decide⟩, false))).reward
          ((perceivingStreamMember (.inl (⟨1, by decide⟩, false))).run B t).1).sum +
        ((List.range 8).map fun t => (perceivingStreamMember (.inl (⟨1, by decide⟩, true))).reward
          ((perceivingStreamMember (.inl (⟨1, by decide⟩, true))).run B t).1).sum))) +
      (((List.range 8).map fun t =>
          (perceivingStreamMember (.inr (⟨0, by decide⟩, ⟨0, by decide⟩))).reward
          ((perceivingStreamMember (.inr (⟨0, by decide⟩, ⟨0, by decide⟩))).run B t).1).sum +
        (((List.range 8).map fun t =>
          (perceivingStreamMember (.inr (⟨0, by decide⟩, ⟨1, by decide⟩))).reward
          ((perceivingStreamMember (.inr (⟨0, by decide⟩, ⟨1, by decide⟩))).run B t).1).sum +
        (((List.range 8).map fun t =>
          (perceivingStreamMember (.inr (⟨1, by decide⟩, ⟨0, by decide⟩))).reward
          ((perceivingStreamMember (.inr (⟨1, by decide⟩, ⟨0, by decide⟩))).run B t).1).sum +
        ((List.range 8).map fun t =>
          (perceivingStreamMember (.inr (⟨1, by decide⟩, ⟨1, by decide⟩))).reward
          ((perceivingStreamMember (.inr (⟨1, by decide⟩, ⟨1, by decide⟩))).run B t).1).sum))) := by
  unfold StreamTrial.totalStreamReward StreamTrial.streamEarned StreamTrial.horizonSteps
    StreamTrial.stateAt
  simp only [perceivingStreamTrial, perceivingCounted, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero]
  ring

private theorem perceivingStream_inr_pre (t1 : Fin 2)
    (B : AcornVerif.Intent.WorldInterface.Agent
      (WireStreamObs perceivingProbeWireInterface) (Fin 2)) :
    ((perceivingStreamMember (.inr (t1, ⟨0, by decide⟩))).run B 2).2 =
      ((perceivingStreamMember (.inr (t1, ⟨1, by decide⟩))).run B 2).2 ∧
    ((perceivingStreamMember (.inr (t1, ⟨0, by decide⟩))).run B 3).2 =
      ((perceivingStreamMember (.inr (t1, ⟨1, by decide⟩))).run B 3).2 := by
  have hRun1 : (perceivingStreamMember (.inr (t1, ⟨0, by decide⟩))).run B 1 =
      (perceivingStreamMember (.inr (t1, ⟨1, by decide⟩))).run B 1 := rfl
  have hRun2 : (perceivingStreamMember (.inr (t1, ⟨0, by decide⟩))).run B 2 =
      (perceivingStreamMember (.inr (t1, ⟨1, by decide⟩))).run B 2 := by
    change (perceivingStreamMember (.inr (t1, ⟨0, by decide⟩))).next B
      ((perceivingStreamMember (.inr (t1, ⟨0, by decide⟩))).run B 1) =
      (perceivingStreamMember (.inr (t1, ⟨1, by decide⟩))).next B
      ((perceivingStreamMember (.inr (t1, ⟨1, by decide⟩))).run B 1)
    rw [hRun1]
    have hS1 := (perceivingStream_run_shape_inr (t1, ⟨1, by decide⟩) B).2.1
    unfold Member.next; rw [hS1]; cases _ == t1 <;> rfl
  have hMem2 : ((perceivingStreamMember (.inr (t1, ⟨0, by decide⟩))).run B 2).2 =
      ((perceivingStreamMember (.inr (t1, ⟨1, by decide⟩))).run B 2).2 :=
    congrArg Prod.snd hRun2
  refine ⟨hMem2, ?_⟩
  have hS20 := (perceivingStream_run_shape_inr (t1, ⟨0, by decide⟩) B).2.2.1
  have hS21 := (perceivingStream_run_shape_inr (t1, ⟨1, by decide⟩) B).2.2.1
  change (B.act ((perceivingStreamMember (.inr (t1, ⟨0, by decide⟩))).run B 2).2
    ((perceivingStreamMember (.inr (t1, ⟨0, by decide⟩))).observe
      ((perceivingStreamMember (.inr (t1, ⟨0, by decide⟩))).run B 2).1,
    (perceivingStreamMember (.inr (t1, ⟨0, by decide⟩))).reward
      ((perceivingStreamMember (.inr (t1, ⟨0, by decide⟩))).run B 2).1)).2 =
    (B.act ((perceivingStreamMember (.inr (t1, ⟨1, by decide⟩))).run B 2).2
    ((perceivingStreamMember (.inr (t1, ⟨1, by decide⟩))).observe
      ((perceivingStreamMember (.inr (t1, ⟨1, by decide⟩))).run B 2).1,
    (perceivingStreamMember (.inr (t1, ⟨1, by decide⟩))).reward
      ((perceivingStreamMember (.inr (t1, ⟨1, by decide⟩))).run B 2).1)).2
  rw [hMem2, hS20, hS21]; rfl

theorem perceivingStream_keepsNothing_total {AgentState : WireInterface → Type}
    (factory : PolyWireFactory AgentState)
    (B : AcornVerif.Intent.WorldInterface.Agent
      (WireStreamObs perceivingProbeWireInterface) (Fin 2))
    (hK : KeepsNothing B) :
    (perceivingStreamTrial factory).totalStreamReward B = -96 := by
  rw [perceivingStream_total_expand]
  rw [perceivingStream_earned_inl (⟨0, by decide⟩, false) B,
    perceivingStream_earned_inl (⟨0, by decide⟩, true) B,
    perceivingStream_earned_inl (⟨1, by decide⟩, false) B,
    perceivingStream_earned_inl (⟨1, by decide⟩, true) B,
    perceivingStream_earned_inr (⟨0, by decide⟩, ⟨0, by decide⟩) B,
    perceivingStream_earned_inr (⟨0, by decide⟩, ⟨1, by decide⟩) B,
    perceivingStream_earned_inr (⟨1, by decide⟩, ⟨0, by decide⟩) B,
    perceivingStream_earned_inr (⟨1, by decide⟩, ⟨1, by decide⟩) B]
  have hInl4F := keepsNothing_memory_eq
    (perceivingStreamMember (.inl (⟨0, by decide⟩, false)))
    (perceivingStreamMember (.inl (⟨1, by decide⟩, false))) B hK 4
  have hInl4T := keepsNothing_memory_eq
    (perceivingStreamMember (.inl (⟨0, by decide⟩, true)))
    (perceivingStreamMember (.inl (⟨1, by decide⟩, true))) B hK 4
  have hInr20 := keepsNothing_memory_eq
    (perceivingStreamMember (.inr (⟨0, by decide⟩, ⟨0, by decide⟩)))
    (perceivingStreamMember (.inr (⟨0, by decide⟩, ⟨1, by decide⟩))) B hK 2
  have hInr21 := keepsNothing_memory_eq
    (perceivingStreamMember (.inr (⟨1, by decide⟩, ⟨0, by decide⟩)))
    (perceivingStreamMember (.inr (⟨1, by decide⟩, ⟨1, by decide⟩))) B hK 2
  have hInr40 := keepsNothing_memory_eq
    (perceivingStreamMember (.inr (⟨0, by decide⟩, ⟨0, by decide⟩)))
    (perceivingStreamMember (.inr (⟨0, by decide⟩, ⟨1, by decide⟩))) B hK 4
  have hInr41 := keepsNothing_memory_eq
    (perceivingStreamMember (.inr (⟨1, by decide⟩, ⟨0, by decide⟩)))
    (perceivingStreamMember (.inr (⟨1, by decide⟩, ⟨1, by decide⟩))) B hK 4
  have hInr60 := keepsNothing_memory_eq
    (perceivingStreamMember (.inr (⟨0, by decide⟩, ⟨0, by decide⟩)))
    (perceivingStreamMember (.inr (⟨0, by decide⟩, ⟨1, by decide⟩))) B hK 6
  have hInr61 := keepsNothing_memory_eq
    (perceivingStreamMember (.inr (⟨1, by decide⟩, ⟨0, by decide⟩)))
    (perceivingStreamMember (.inr (⟨1, by decide⟩, ⟨1, by decide⟩))) B hK 6
  rw [← hInl4F, ← hInl4T, ← hInr20, ← hInr21, ← hInr40, ← hInr41, ← hInr60, ← hInr61]
  have hG0F : perceivingGoalAction (⟨0, by decide⟩, false) = ⟨0, by decide⟩ := rfl
  have hG1F : perceivingGoalAction (⟨1, by decide⟩, false) = ⟨1, by decide⟩ := rfl
  have hG0T : perceivingGoalAction (⟨0, by decide⟩, true) = ⟨1, by decide⟩ := rfl
  have hG1T : perceivingGoalAction (⟨1, by decide⟩, true) = ⟨0, by decide⟩ := rfl
  rw [hG0F, hG1F, hG0T, hG1T]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have h0 := fin2_pair_sum_zero 30 (B.act B.initial
    ((perceivingEmptyObs, ActionMask.all perceivingProbeInterface.maxActions), 0)).1
  have h1 := fin2_pair_sum_zero 1 (B.act B.initial
    ((perceivingEmptyObs, ActionMask.all perceivingProbeInterface.maxActions), 0)).1
  have hSF := fin2_pair_sum_zero 30 (B.act
    ((perceivingStreamMember (.inl (⟨0, by decide⟩, false))).run B 4).2
    ((perceivingStreamObsOf false, ActionMask.all perceivingProbeInterface.maxActions), 0)).1
  have hST := fin2_pair_sum_zero 30 (B.act
    ((perceivingStreamMember (.inl (⟨0, by decide⟩, true))).run B 4).2
    ((perceivingStreamObsOf true, ActionMask.all perceivingProbeInterface.maxActions), 0)).1
  have hR20 := fin2_pair_sum_zero 16 (B.act
    ((perceivingStreamMember (.inr (⟨0, by decide⟩, ⟨0, by decide⟩))).run B 2).2
    ((perceivingEmptyObs, ActionMask.all perceivingProbeInterface.maxActions), 0)).1
  have hR21 := fin2_pair_sum_zero 16 (B.act
    ((perceivingStreamMember (.inr (⟨1, by decide⟩, ⟨0, by decide⟩))).run B 2).2
    ((perceivingEmptyObs, ActionMask.all perceivingProbeInterface.maxActions), 0)).1
  have hR40 := fin2_pair_sum_zero (1 / 128) (B.act
    ((perceivingStreamMember (.inr (⟨0, by decide⟩, ⟨0, by decide⟩))).run B 4).2
    ((perceivingEmptyObs, ActionMask.all perceivingProbeInterface.maxActions), 0)).1
  have hR41 := fin2_pair_sum_zero (1 / 128) (B.act
    ((perceivingStreamMember (.inr (⟨1, by decide⟩, ⟨0, by decide⟩))).run B 4).2
    ((perceivingEmptyObs, ActionMask.all perceivingProbeInterface.maxActions), 0)).1
  have hR60 := fin2_pair_sum_zero (1 / 128) (B.act
    ((perceivingStreamMember (.inr (⟨0, by decide⟩, ⟨0, by decide⟩))).run B 6).2
    ((perceivingEmptyObs, ActionMask.all perceivingProbeInterface.maxActions), 0)).1
  have hR61 := fin2_pair_sum_zero (1 / 128) (B.act
    ((perceivingStreamMember (.inr (⟨1, by decide⟩, ⟨0, by decide⟩))).run B 6).2
    ((perceivingEmptyObs, ActionMask.all perceivingProbeInterface.maxActions), 0)).1
  linarith

theorem perceivingStream_freezes3_total_le {AgentState : WireInterface → Type}
    (factory : PolyWireFactory AgentState)
    (B : AcornVerif.Intent.WorldInterface.Agent
      (WireStreamObs perceivingProbeWireInterface) (Fin 2))
    (hFroz : FreezesOnTrial (perceivingStreamTrial factory) B 3) :
    (perceivingStreamTrial factory).totalStreamReward B ≤ 24 := by
  have hMemEq : ∀ (t1 : Fin 2) (later : Nat),
      ((perceivingStreamMember (.inr (t1, ⟨0, by decide⟩))).run B (3 + later)).2 =
        ((perceivingStreamMember (.inr (t1, ⟨1, by decide⟩))).run B (3 + later)).2 := by
    intro t1 later
    have hIn : Sum.inr (t1, ⟨0, by decide⟩) ∈ perceivingCounted := by
      rcases fin2_cases t1 with rfl | rfl <;> decide
    obtain ⟨adv, law⟩ := hFroz (.inr (t1, ⟨0, by decide⟩)) hIn
    have hMem3 := (perceivingStream_inr_pre t1 B).2
    have h1 := freezesAfterMemory_memoryAt
      (perceivingStreamMember (.inr (t1, ⟨0, by decide⟩))) B 3 law later
    have hLaw1 : ∀ (k : Nat) (g : WireStreamObs perceivingProbeWireInterface × Rat),
        (B.act (advanceIter adv
          ((perceivingStreamMember (.inr (t1, ⟨1, by decide⟩))).run B 3).2 k) g).2 =
          adv (advanceIter adv
            ((perceivingStreamMember (.inr (t1, ⟨1, by decide⟩))).run B 3).2 k) := by
      rw [← hMem3]; exact law
    have h2 := freezesAfterMemory_memoryAt
      (perceivingStreamMember (.inr (t1, ⟨1, by decide⟩))) B 3 hLaw1 later
    rw [h1, h2, hMem3]
  rw [perceivingStream_total_expand]
  rw [perceivingStream_earned_inl (⟨0, by decide⟩, false) B,
    perceivingStream_earned_inl (⟨0, by decide⟩, true) B,
    perceivingStream_earned_inl (⟨1, by decide⟩, false) B,
    perceivingStream_earned_inl (⟨1, by decide⟩, true) B,
    perceivingStream_earned_inr (⟨0, by decide⟩, ⟨0, by decide⟩) B,
    perceivingStream_earned_inr (⟨0, by decide⟩, ⟨1, by decide⟩) B,
    perceivingStream_earned_inr (⟨1, by decide⟩, ⟨0, by decide⟩) B,
    perceivingStream_earned_inr (⟨1, by decide⟩, ⟨1, by decide⟩) B,
    ← (perceivingStream_inr_pre ⟨0, by decide⟩ B).1,
    ← (perceivingStream_inr_pre ⟨1, by decide⟩ B).1,
    ← hMemEq ⟨0, by decide⟩ 1, ← hMemEq ⟨1, by decide⟩ 1,
    ← hMemEq ⟨0, by decide⟩ 3, ← hMemEq ⟨1, by decide⟩ 3]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have h0 := fin2_pair_sum_zero 30 (B.act B.initial
    ((perceivingEmptyObs, ActionMask.all perceivingProbeInterface.maxActions), 0)).1
  have h1 := fin2_pair_sum_zero 1 (B.act B.initial
    ((perceivingEmptyObs, ActionMask.all perceivingProbeInterface.maxActions), 0)).1
  have hR20 := fin2_pair_sum_zero 16 (B.act
    ((perceivingStreamMember (.inr (⟨0, by decide⟩, ⟨0, by decide⟩))).run B 2).2
    ((perceivingEmptyObs, ActionMask.all perceivingProbeInterface.maxActions), 0)).1
  have hR21 := fin2_pair_sum_zero 16 (B.act
    ((perceivingStreamMember (.inr (⟨1, by decide⟩, ⟨0, by decide⟩))).run B 2).2
    ((perceivingEmptyObs, ActionMask.all perceivingProbeInterface.maxActions), 0)).1
  have hR40 := fin2_pair_sum_zero (1 / 128) (B.act
    ((perceivingStreamMember (.inr (⟨0, by decide⟩, ⟨0, by decide⟩))).run B 4).2
    ((perceivingEmptyObs, ActionMask.all perceivingProbeInterface.maxActions), 0)).1
  have hR41 := fin2_pair_sum_zero (1 / 128) (B.act
    ((perceivingStreamMember (.inr (⟨1, by decide⟩, ⟨0, by decide⟩))).run B 4).2
    ((perceivingEmptyObs, ActionMask.all perceivingProbeInterface.maxActions), 0)).1
  have hR60 := fin2_pair_sum_zero (1 / 128) (B.act
    ((perceivingStreamMember (.inr (⟨0, by decide⟩, ⟨0, by decide⟩))).run B 6).2
    ((perceivingEmptyObs, ActionMask.all perceivingProbeInterface.maxActions), 0)).1
  have hR61 := fin2_pair_sum_zero (1 / 128) (B.act
    ((perceivingStreamMember (.inr (⟨1, by decide⟩, ⟨0, by decide⟩))).run B 6).2
    ((perceivingEmptyObs, ActionMask.all perceivingProbeInterface.maxActions), 0)).1
  have hB0F := ite_rat_le_pos ((B.act
    ((perceivingStreamMember (.inl (⟨0, by decide⟩, false))).run B 4).2
    ((perceivingStreamObsOf false, ActionMask.all perceivingProbeInterface.maxActions), 0)).1 ==
      perceivingGoalAction (⟨0, by decide⟩, false)) 30 (by decide)
  have hB0T := ite_rat_le_pos ((B.act
    ((perceivingStreamMember (.inl (⟨0, by decide⟩, true))).run B 4).2
    ((perceivingStreamObsOf true, ActionMask.all perceivingProbeInterface.maxActions), 0)).1 ==
      perceivingGoalAction (⟨0, by decide⟩, true)) 30 (by decide)
  have hB1F := ite_rat_le_pos ((B.act
    ((perceivingStreamMember (.inl (⟨1, by decide⟩, false))).run B 4).2
    ((perceivingStreamObsOf false, ActionMask.all perceivingProbeInterface.maxActions), 0)).1 ==
      perceivingGoalAction (⟨1, by decide⟩, false)) 30 (by decide)
  have hB1T := ite_rat_le_pos ((B.act
    ((perceivingStreamMember (.inl (⟨1, by decide⟩, true))).run B 4).2
    ((perceivingStreamObsOf true, ActionMask.all perceivingProbeInterface.maxActions), 0)).1 ==
      perceivingGoalAction (⟨1, by decide⟩, true)) 30 (by decide)
  linarith

theorem perceivingStream_rewardDriven_total_le {AgentState : WireInterface → Type}
    (factory : PolyWireFactory AgentState)
    (B : AcornVerif.Intent.WorldInterface.Agent
      (WireStreamObs perceivingProbeWireInterface) (Fin 2))
    (hRD : RewardDriven B) :
    (perceivingStreamTrial factory).totalStreamReward B ≤ -96 + 1 / 16 := by
  have hRewEq : ∀ (t1 : Fin 2) (u : Nat), u ≤ 4 →
      (perceivingStreamMember (.inl (t1, false))).reward
          ((perceivingStreamMember (.inl (t1, false))).run B u).1 =
        (perceivingStreamMember (.inl (t1, true))).reward
          ((perceivingStreamMember (.inl (t1, true))).run B u).1 := by
    intro t1 u hu
    obtain ⟨h0F, h1F, h2F, h3F, h4F, _, _, _⟩ := perceivingStream_run_shape_inl (t1, false) B
    obtain ⟨h0T, h1T, h2T, h3T, h4T, _, _, _⟩ := perceivingStream_run_shape_inl (t1, true) B
    rcases (by omega : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4)
      with rfl | rfl | rfl | rfl | rfl
    · rw [h0F, h0T]; rfl
    · rw [h1F, h1T]; rfl
    · rw [h2F, h2T]; rfl
    · rw [h3F, h3T]; rfl
    · rw [h4F, h4T]; rfl
  have hAct4Eq : ∀ t1 : Fin 2,
      (B.act ((perceivingStreamMember (.inl (t1, false))).run B 4).2
        ((perceivingStreamObsOf false,
          ActionMask.all perceivingProbeInterface.maxActions), 0)).1 =
      (B.act ((perceivingStreamMember (.inl (t1, true))).run B 4).2
        ((perceivingStreamObsOf true,
          ActionMask.all perceivingProbeInterface.maxActions), 0)).1 := by
    intro t1
    have hO4F : ((perceivingStreamMember (.inl (t1, false))).observe
        ((perceivingStreamMember (.inl (t1, false))).run B 4).1,
        (perceivingStreamMember (.inl (t1, false))).reward
        ((perceivingStreamMember (.inl (t1, false))).run B 4).1) =
        ((perceivingStreamObsOf false,
          ActionMask.all perceivingProbeInterface.maxActions), 0) := by
      rw [(perceivingStream_run_shape_inl (t1, false) B).2.2.2.2.1]; rfl
    have hO4T : ((perceivingStreamMember (.inl (t1, true))).observe
        ((perceivingStreamMember (.inl (t1, true))).run B 4).1,
        (perceivingStreamMember (.inl (t1, true))).reward
        ((perceivingStreamMember (.inl (t1, true))).run B 4).1) =
        ((perceivingStreamObsOf true,
          ActionMask.all perceivingProbeInterface.maxActions), 0) := by
      rw [(perceivingStream_run_shape_inl (t1, true) B).2.2.2.2.1]; rfl
    have hEqF : (B.act ((perceivingStreamMember (.inl (t1, false))).run B 4).2
        ((perceivingStreamObsOf false,
          ActionMask.all perceivingProbeInterface.maxActions), 0)).1 =
        (B.act ((perceivingStreamMember (.inl (t1, false))).run B 4).2
          ((perceivingStreamMember (.inl (t1, false))).observe
            ((perceivingStreamMember (.inl (t1, false))).run B 4).1,
          (perceivingStreamMember (.inl (t1, false))).reward
            ((perceivingStreamMember (.inl (t1, false))).run B 4).1)).1 :=
      congrArg (fun g =>
        (B.act ((perceivingStreamMember (.inl (t1, false))).run B 4).2 g).1) hO4F.symm
    have hEqT : (B.act ((perceivingStreamMember (.inl (t1, true))).run B 4).2
        ((perceivingStreamObsOf true,
          ActionMask.all perceivingProbeInterface.maxActions), 0)).1 =
        (B.act ((perceivingStreamMember (.inl (t1, true))).run B 4).2
          ((perceivingStreamMember (.inl (t1, true))).observe
            ((perceivingStreamMember (.inl (t1, true))).run B 4).1,
          (perceivingStreamMember (.inl (t1, true))).reward
            ((perceivingStreamMember (.inl (t1, true))).run B 4).1)).1 :=
      congrArg (fun g =>
        (B.act ((perceivingStreamMember (.inl (t1, true))).run B 4).2 g).1) hO4T.symm
    rw [hEqF, hEqT, member_action_eq_response, member_action_eq_response]
    exact hRD _ _ 4 (fun u hu => hRewEq t1 u hu)
  rw [perceivingStream_total_expand]
  rw [perceivingStream_earned_inl (⟨0, by decide⟩, false) B,
    perceivingStream_earned_inl (⟨0, by decide⟩, true) B,
    perceivingStream_earned_inl (⟨1, by decide⟩, false) B,
    perceivingStream_earned_inl (⟨1, by decide⟩, true) B,
    perceivingStream_earned_inr (⟨0, by decide⟩, ⟨0, by decide⟩) B,
    perceivingStream_earned_inr (⟨0, by decide⟩, ⟨1, by decide⟩) B,
    perceivingStream_earned_inr (⟨1, by decide⟩, ⟨0, by decide⟩) B,
    perceivingStream_earned_inr (⟨1, by decide⟩, ⟨1, by decide⟩) B,
    ← hAct4Eq ⟨0, by decide⟩, ← hAct4Eq ⟨1, by decide⟩,
    ← (perceivingStream_inr_pre ⟨0, by decide⟩ B).1,
    ← (perceivingStream_inr_pre ⟨1, by decide⟩ B).1]
  have hG0F : perceivingGoalAction (⟨0, by decide⟩, false) = ⟨0, by decide⟩ := rfl
  have hG0T : perceivingGoalAction (⟨0, by decide⟩, true) = otherFin2 ⟨0, by decide⟩ := rfl
  have hG1F : perceivingGoalAction (⟨1, by decide⟩, false) = ⟨1, by decide⟩ := rfl
  have hG1T : perceivingGoalAction (⟨1, by decide⟩, true) = otherFin2 ⟨1, by decide⟩ := rfl
  rw [hG0F, hG0T, hG1F, hG1T]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have h0 := fin2_pair_sum_zero 30 (B.act B.initial
    ((perceivingEmptyObs, ActionMask.all perceivingProbeInterface.maxActions), 0)).1
  have h1 := fin2_pair_sum_zero 1 (B.act B.initial
    ((perceivingEmptyObs, ActionMask.all perceivingProbeInterface.maxActions), 0)).1
  have hS40 := fin2_other_pair_sum_zero 30 (B.act
    ((perceivingStreamMember (.inl (⟨0, by decide⟩, false))).run B 4).2
    ((perceivingStreamObsOf false, ActionMask.all perceivingProbeInterface.maxActions), 0)).1
    ⟨0, by decide⟩
  have hS41 := fin2_other_pair_sum_zero 30 (B.act
    ((perceivingStreamMember (.inl (⟨1, by decide⟩, false))).run B 4).2
    ((perceivingStreamObsOf false, ActionMask.all perceivingProbeInterface.maxActions), 0)).1
    ⟨1, by decide⟩
  have hR20 := fin2_pair_sum_zero 16 (B.act
    ((perceivingStreamMember (.inr (⟨0, by decide⟩, ⟨0, by decide⟩))).run B 2).2
    ((perceivingEmptyObs, ActionMask.all perceivingProbeInterface.maxActions), 0)).1
  have hR21 := fin2_pair_sum_zero 16 (B.act
    ((perceivingStreamMember (.inr (⟨1, by decide⟩, ⟨0, by decide⟩))).run B 2).2
    ((perceivingEmptyObs, ActionMask.all perceivingProbeInterface.maxActions), 0)).1
  have hC : (0 : Rat) ≤ 1 / 128 := by norm_num
  have hB1 := ite_rat_le_pos ((B.act
    ((perceivingStreamMember (.inr (⟨0, by decide⟩, ⟨0, by decide⟩))).run B 4).2
    ((perceivingEmptyObs, ActionMask.all perceivingProbeInterface.maxActions), 0)).1 ==
      ⟨0, by decide⟩) (1 / 128) hC
  have hB2 := ite_rat_le_pos ((B.act
    ((perceivingStreamMember (.inr (⟨0, by decide⟩, ⟨0, by decide⟩))).run B 6).2
    ((perceivingEmptyObs, ActionMask.all perceivingProbeInterface.maxActions), 0)).1 ==
      ⟨0, by decide⟩) (1 / 128) hC
  have hB3 := ite_rat_le_pos ((B.act
    ((perceivingStreamMember (.inr (⟨0, by decide⟩, ⟨1, by decide⟩))).run B 4).2
    ((perceivingEmptyObs, ActionMask.all perceivingProbeInterface.maxActions), 0)).1 ==
      ⟨1, by decide⟩) (1 / 128) hC
  have hB4 := ite_rat_le_pos ((B.act
    ((perceivingStreamMember (.inr (⟨0, by decide⟩, ⟨1, by decide⟩))).run B 6).2
    ((perceivingEmptyObs, ActionMask.all perceivingProbeInterface.maxActions), 0)).1 ==
      ⟨1, by decide⟩) (1 / 128) hC
  have hB5 := ite_rat_le_pos ((B.act
    ((perceivingStreamMember (.inr (⟨1, by decide⟩, ⟨0, by decide⟩))).run B 4).2
    ((perceivingEmptyObs, ActionMask.all perceivingProbeInterface.maxActions), 0)).1 ==
      ⟨0, by decide⟩) (1 / 128) hC
  have hB6 := ite_rat_le_pos ((B.act
    ((perceivingStreamMember (.inr (⟨1, by decide⟩, ⟨0, by decide⟩))).run B 6).2
    ((perceivingEmptyObs, ActionMask.all perceivingProbeInterface.maxActions), 0)).1 ==
      ⟨0, by decide⟩) (1 / 128) hC
  have hB7 := ite_rat_le_pos ((B.act
    ((perceivingStreamMember (.inr (⟨1, by decide⟩, ⟨1, by decide⟩))).run B 4).2
    ((perceivingEmptyObs, ActionMask.all perceivingProbeInterface.maxActions), 0)).1 ==
      ⟨1, by decide⟩) (1 / 128) hC
  have hB8 := ite_rat_le_pos ((B.act
    ((perceivingStreamMember (.inr (⟨1, by decide⟩, ⟨1, by decide⟩))).run B 6).2
    ((perceivingEmptyObs, ActionMask.all perceivingProbeInterface.maxActions), 0)).1 ==
      ⟨1, by decide⟩) (1 / 128) hC
  linarith

theorem perceivingStream_sync_poly_inl {AgentState : WireInterface → Type}
    (factory : PolyWireFactory AgentState) (seed : UInt64) (idx : Fin 2 × Bool) :
    let M := perceivingStreamMember (.inl idx)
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
  obtain ⟨hS0, hS1, hS2, hS3, hS4, _, _, _⟩ := perceivingStream_run_shape_inl (t1, hasCue) A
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
    rw [hA0Poly, ← hAct0]; rfl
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
    rw [hL1]; unfold PolyKernel.interact; rw [← hPer1]; rfl
  have hPer2 : (⟨(M.observe (M.run A 2).1).1, (M.observe (M.run A 2).1).2,
      ratToReward32 (M.reward (M.run A 2).1), Vector.replicate 0 Binary32.zero⟩ :
      PolyPercept perceivingProbeInterface) = W.percept (2, a0) := by
    rw [hS2]
    cases hasCue <;>
      simp [M, W, perceivingStreamMember, perceivingStreamObsOf, perceivingProbeWorld,
        perceivingProbePercept, ratToReward32_zero]
  have hL3 : PolyKernel.loop W P perceivingProbeStart 3 = ((3, a0), (M.run A 3).2) := by
    change PolyKernel.interact W P (PolyKernel.loop W P perceivingProbeStart 2) = _
    rw [hL2]; unfold PolyKernel.interact; rw [← hPer2]; rfl
  have hPer3 : (⟨(M.observe (M.run A 3).1).1, (M.observe (M.run A 3).1).2,
      ratToReward32 (M.reward (M.run A 3).1), Vector.replicate 0 Binary32.zero⟩ :
      PolyPercept perceivingProbeInterface) = W.percept (3, a0) := by
    rw [hS3]
    cases hasCue <;>
      simp [M, W, perceivingStreamMember, perceivingStreamObsOf, perceivingProbeWorld,
        perceivingProbePercept, ratToReward32_neg16]
  have hL4 : PolyKernel.loop W P perceivingProbeStart 4 = ((4, a0), (M.run A 4).2) := by
    change PolyKernel.interact W P (PolyKernel.loop W P perceivingProbeStart 3) = _
    rw [hL3]; unfold PolyKernel.interact; rw [← hPer3]; rfl
  have hPer4 : (⟨perceivingStreamObsOf hasCue,
      ActionMask.all perceivingProbeInterface.maxActions,
      ratToReward32 0, Vector.replicate 0 Binary32.zero⟩ :
      PolyPercept perceivingProbeInterface) = W.percept (4, a0) := by
    cases hasCue <;>
      simp [W, perceivingStreamObsOf, perceivingProbeWorld, perceivingProbePercept,
        ratToReward32_zero]
  unfold PolyKernel.actionAt PolyKernel.memoryAt PolyKernel.perceptAt PolyKernel.stateAt
  rw [hL4, ← hPer4]; rfl

theorem v2WireFactory_perceivingStream_inl_a4 (idx : Fin 2 × Bool) :
    let A := wireFactoryStreamAgent v2WireFactory perceivingProbeWireInterface rfl 0
    (A.act ((perceivingStreamMember (.inl idx)).run A 4).2
      ((perceivingStreamObsOf idx.2, ActionMask.all perceivingProbeInterface.maxActions), 0)).1 =
      perceivingGoalAction idx := by
  intro A
  rw [perceivingStream_sync_poly_inl v2WireFactory 0 idx]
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

theorem wireFactoryStreamAgent_v2_perceiving_act
    (hSig : perceivingProbeWireInterface.iface.signalCount = 0)
    (m : WireState perceivingProbeWireInterface)
    (g : WireStreamObs perceivingProbeWireInterface × Rat) :
    (wireFactoryStreamAgent v2WireFactory perceivingProbeWireInterface hSig 0).act m g =
      ((step probeCfg m g.1.1 (ratToReward32 g.2) g.1.2 (Vector.replicate 0 Binary32.zero)).1,
       (step probeCfg m g.1.1 (ratToReward32 g.2) g.1.2
         (Vector.replicate 0 Binary32.zero)).2.1) := by
  have h0 :=
    wireFactoryStreamAgent_act_eq_poly v2WireFactory perceivingProbeWireInterface hSig 0 m g
  have h1 := wireFactoryPolyAgent_act_eq v2WireFactory perceivingProbeWireInterface 0
    (v2WireFactory_legal perceivingProbeWireInterface) m
    ⟨g.1.1, g.1.2, ratToReward32 g.2, Vector.replicate 0 Binary32.zero⟩
  exact h0.trans (h1.trans ((v2WireFactory_step_eq perceivingProbeWireInterface m _).trans
    (v2WireStep_eq_step perceivingProbeWireInterface m _)))

private theorem perceivingStream_inr_a2_a4_a6_of
    (init : State probeCfg)
    (act : State probeCfg → WireStreamObs perceivingProbeWireInterface × Rat →
      Fin 2 × State probeCfg)
    (hInit : init = State.initial probeCfg 0)
    (hActStep : ∀ (m : State probeCfg) (obs : StructuredObs 1 0)
      (mask : ActionMask probeCfg.maxActions) (r : Rat),
      act m ((obs, mask), r) =
        ((step probeCfg m obs (ratToReward32 r) mask (Vector.replicate 0 Binary32.zero)).1,
         (step probeCfg m obs (ratToReward32 r) mask (Vector.replicate 0 Binary32.zero)).2.1))
    (t1 t2 : Fin 2) :
    let A : AcornVerif.Intent.WorldInterface.Agent
        (WireStreamObs perceivingProbeWireInterface) (Fin 2) := ⟨State probeCfg, init, act⟩
    let M := perceivingStreamMember (.inr (t1, t2))
    (A.act (M.run A 2).2
      ((perceivingEmptyObs, ActionMask.all perceivingProbeInterface.maxActions), 0)).1 = t1 ∧
    (A.act (M.run A 4).2
      ((perceivingEmptyObs, ActionMask.all perceivingProbeInterface.maxActions), 0)).1 = t2 ∧
    (A.act (M.run A 6).2
      ((perceivingEmptyObs, ActionMask.all perceivingProbeInterface.maxActions), 0)).1 = t2 := by
  intro A M
  let sigs : Vector Binary32 0 := Vector.replicate 0 Binary32.zero
  let allM : ActionMask probeCfg.maxActions := ActionMask.all probeCfg.maxActions
  obtain ⟨_, hS1, hS2, hS3, hS4, hS5, _, _⟩ := perceivingStream_run_shape_inr (t1, t2) A
  dsimp only at hS1 hS3 hS5
  have hAct0 : A.act init ((perceivingEmptyObs, allM), 0) =
      ((step probeCfg init perceivingEmptyObs Binary32.zero allM sigs).1,
       (step probeCfg init perceivingEmptyObs Binary32.zero allM sigs).2.1) := by
    change act init ((perceivingEmptyObs, allM), 0) = _
    rw [hActStep, ratToReward32_zero]
  let a0 : Fin 2 := (A.act A.initial
    ((perceivingEmptyObs, ActionMask.all perceivingProbeInterface.maxActions), 0)).1
  have hA0 : a0 = (step probeCfg init perceivingEmptyObs Binary32.zero allM sigs).1 :=
    congrArg Prod.fst hAct0
  have hM1 : (M.run A 1).2 = (step probeCfg init perceivingEmptyObs Binary32.zero allM sigs).2.1 :=
    congrArg Prod.snd hAct0
  have hAct1 : A.act (M.run A 1).2 (M.observe (M.run A 1).1, M.reward (M.run A 1).1) =
      ((step probeCfg (M.run A 1).2 perceivingEmptyObs
          (if a0 = t1 then Binary32.one else Binary32.one.negate)
          (singletonMask2 (otherFin2 a0)) sigs).1,
       (step probeCfg (M.run A 1).2 perceivingEmptyObs
          (if a0 = t1 then Binary32.one else Binary32.one.negate)
          (singletonMask2 (otherFin2 a0)) sigs).2.1) := by
    rw [hS1]
    by_cases hEq : a0 = t1
    · rw [beq_iff_eq.mpr hEq]; simp only [↓reduceIte]
      change act (M.run A 1).2 ((perceivingEmptyObs, singletonMask2 (otherFin2 a0)), 1) = _
      rw [hActStep, ratToReward32_one, ite_eq_left hEq]
    · rw [beq_false_of_ne hEq]; simp only [Bool.false_eq_true, ↓reduceIte]
      change act (M.run A 1).2 ((perceivingEmptyObs, singletonMask2 (otherFin2 a0)), -1) = _
      rw [hActStep, ratToReward32_negOne, ite_eq_right hEq]
  have hM2 : (M.run A 2).2 = (step probeCfg (M.run A 1).2 perceivingEmptyObs
      (if a0 = t1 then Binary32.one else Binary32.one.negate)
      (singletonMask2 (otherFin2 a0)) sigs).2.1 := congrArg Prod.snd hAct1
  have hAct2 : A.act (M.run A 2).2 ((perceivingEmptyObs, allM), 0) =
      ((step probeCfg (M.run A 2).2 perceivingEmptyObs Binary32.zero allM sigs).1,
       (step probeCfg (M.run A 2).2 perceivingEmptyObs Binary32.zero allM sigs).2.1) := by
    change act (M.run A 2).2 ((perceivingEmptyObs, allM), 0) = _
    rw [hActStep, ratToReward32_zero]
  let a2 : Fin 2 := (A.act (M.run A 2).2
    ((perceivingEmptyObs, ActionMask.all perceivingProbeInterface.maxActions), 0)).1
  have hA2 : a2 = (step probeCfg (M.run A 2).2 perceivingEmptyObs Binary32.zero allM sigs).1 :=
    congrArg Prod.fst hAct2
  have hM3 : (M.run A 3).2 =
      (step probeCfg (M.run A 2).2 perceivingEmptyObs Binary32.zero allM sigs).2.1 := by
    change (A.act (M.run A 2).2 (M.observe (M.run A 2).1, M.reward (M.run A 2).1)).2 = _
    rw [hS2]; exact congrArg Prod.snd hAct2
  have hAct3 : A.act (M.run A 3).2 (M.observe (M.run A 3).1, M.reward (M.run A 3).1) =
      ((step probeCfg (M.run A 3).2 perceivingEmptyObs
          (if a2 = t2 then b32_16 else b32_neg16) allM sigs).1,
       (step probeCfg (M.run A 3).2 perceivingEmptyObs
          (if a2 = t2 then b32_16 else b32_neg16) allM sigs).2.1) := by
    rw [hS3]
    by_cases hEq : a2 = t2
    · rw [beq_iff_eq.mpr hEq]; simp only [↓reduceIte]
      change act (M.run A 3).2 ((perceivingEmptyObs, allM), 16) = _
      rw [hActStep, ratToReward32_16, ite_eq_left hEq]
    · rw [beq_false_of_ne hEq]; simp only [Bool.false_eq_true, ↓reduceIte]
      change act (M.run A 3).2 ((perceivingEmptyObs, allM), -16) = _
      rw [hActStep, ratToReward32_neg16, ite_eq_right hEq]
  have hA3 : (A.act (M.run A 3).2 (M.observe (M.run A 3).1, M.reward (M.run A 3).1)).1 =
      (step probeCfg (M.run A 3).2 perceivingEmptyObs
        (if a2 = t2 then b32_16 else b32_neg16) allM sigs).1 := congrArg Prod.fst hAct3
  have hM4 : (M.run A 4).2 = (step probeCfg (M.run A 3).2 perceivingEmptyObs
      (if a2 = t2 then b32_16 else b32_neg16) allM sigs).2.1 := congrArg Prod.snd hAct3
  have hAct4 : A.act (M.run A 4).2 ((perceivingEmptyObs, allM), 0) =
      ((step probeCfg (M.run A 4).2 perceivingEmptyObs Binary32.zero allM sigs).1,
       (step probeCfg (M.run A 4).2 perceivingEmptyObs Binary32.zero allM sigs).2.1) := by
    change act (M.run A 4).2 ((perceivingEmptyObs, allM), 0) = _
    rw [hActStep, ratToReward32_zero]
  let a4 : Fin 2 := (A.act (M.run A 4).2
    ((perceivingEmptyObs, ActionMask.all perceivingProbeInterface.maxActions), 0)).1
  have hA4 : a4 = (step probeCfg (M.run A 4).2 perceivingEmptyObs Binary32.zero allM sigs).1 :=
    congrArg Prod.fst hAct4
  have hM5 : (M.run A 5).2 =
      (step probeCfg (M.run A 4).2 perceivingEmptyObs Binary32.zero allM sigs).2.1 := by
    change (A.act (M.run A 4).2 (M.observe (M.run A 4).1, M.reward (M.run A 4).1)).2 = _
    rw [hS4]; exact congrArg Prod.snd hAct4
  have hAct5 : A.act (M.run A 5).2 (M.observe (M.run A 5).1, M.reward (M.run A 5).1) =
      ((step probeCfg (M.run A 5).2 perceivingEmptyObs
          (if a4 = t2 then b32_inv128 else b32_negInv128) allM sigs).1,
       (step probeCfg (M.run A 5).2 perceivingEmptyObs
          (if a4 = t2 then b32_inv128 else b32_negInv128) allM sigs).2.1) := by
    rw [hS5]
    by_cases hEq : a4 = t2
    · rw [beq_iff_eq.mpr hEq]; simp only [↓reduceIte]
      change act (M.run A 5).2 ((perceivingEmptyObs, allM), 1 / 128) = _
      rw [hActStep, ratToReward32_inv128, ite_eq_left hEq]
    · rw [beq_false_of_ne hEq]; simp only [Bool.false_eq_true, ↓reduceIte]
      change act (M.run A 5).2 ((perceivingEmptyObs, allM), -(1 / 128)) = _
      rw [hActStep, ratToReward32_negInv128, ite_eq_right hEq]
  have hA5 : (A.act (M.run A 5).2 (M.observe (M.run A 5).1, M.reward (M.run A 5).1)).1 =
      (step probeCfg (M.run A 5).2 perceivingEmptyObs
        (if a4 = t2 then b32_inv128 else b32_negInv128) allM sigs).1 := congrArg Prod.fst hAct5
  have hM6 : (M.run A 6).2 = (step probeCfg (M.run A 5).2 perceivingEmptyObs
      (if a4 = t2 then b32_inv128 else b32_negInv128) allM sigs).2.1 := congrArg Prod.snd hAct5
  have hAct6 : A.act (M.run A 6).2 ((perceivingEmptyObs, allM), 0) =
      ((step probeCfg (M.run A 6).2 perceivingEmptyObs Binary32.zero allM sigs).1,
       (step probeCfg (M.run A 6).2 perceivingEmptyObs Binary32.zero allM sigs).2.1) := by
    change act (M.run A 6).2 ((perceivingEmptyObs, allM), 0) = _
    rw [hActStep, ratToReward32_zero]
  have hA6 : (A.act (M.run A 6).2 ((perceivingEmptyObs, allM), 0)).1 =
      (step probeCfg (M.run A 6).2 perceivingEmptyObs Binary32.zero allM sigs).1 :=
    congrArg Prod.fst hAct6
  exact v2_step_regimeShiftHold_a2_a4_a6_of perceivingEmptyObs rfl 0
    v2Seed0_noExplore2 v2Seed0_noExplore4 v2Seed0_noExplore6 t1 t2
    init hInit a0 (M.run A 1).2 hA0 hM1 (M.run A 2).2 hM2
    a2 (M.run A 3).2 hA2 hM3 _ (M.run A 4).2 hA3 hM4
    a4 (M.run A 5).2 hA4 hM5 _ (M.run A 6).2 hA5 hM6 _ hA6

theorem v2WireFactory_perceivingStream_inr_a2_a4_a6 (idx : Fin 2 × Fin 2) :
    let A := wireFactoryStreamAgent v2WireFactory perceivingProbeWireInterface rfl 0
    let M := perceivingStreamMember (.inr idx)
    (A.act (M.run A 2).2
      ((perceivingEmptyObs, ActionMask.all perceivingProbeInterface.maxActions), 0)).1 = idx.1 ∧
    (A.act (M.run A 4).2
      ((perceivingEmptyObs, ActionMask.all perceivingProbeInterface.maxActions), 0)).1 = idx.2 ∧
    (A.act (M.run A 6).2
      ((perceivingEmptyObs, ActionMask.all perceivingProbeInterface.maxActions), 0)).1 = idx.2 := by
  rcases idx with ⟨t1, t2⟩
  exact perceivingStream_inr_a2_a4_a6_of
    (wireFactoryStreamAgent v2WireFactory perceivingProbeWireInterface rfl 0).initial
    (wireFactoryStreamAgent v2WireFactory perceivingProbeWireInterface rfl 0).act
    (v2WireFactory_init_eq perceivingProbeWireInterface 0)
    (fun m obs mask r => wireFactoryStreamAgent_v2_perceiving_act rfl m ((obs, mask), r))
    t1 t2

theorem v2WireFactory_perceivingStream_total :
    (perceivingStreamTrial v2WireFactory).totalStreamReward
      (perceivingStreamTrial v2WireFactory).agent = 24 + 1 / 16 := by
  let A : AcornVerif.Intent.WorldInterface.Agent
      (WireStreamObs perceivingProbeWireInterface) (Fin 2) :=
    wireFactoryStreamAgent v2WireFactory perceivingProbeWireInterface rfl 0
  change (perceivingStreamTrial v2WireFactory).totalStreamReward A = 24 + 1 / 16
  rw [perceivingStream_total_expand]
  rw [perceivingStream_earned_inl (⟨0, by decide⟩, false) A,
    perceivingStream_earned_inl (⟨0, by decide⟩, true) A,
    perceivingStream_earned_inl (⟨1, by decide⟩, false) A,
    perceivingStream_earned_inl (⟨1, by decide⟩, true) A,
    perceivingStream_earned_inr (⟨0, by decide⟩, ⟨0, by decide⟩) A,
    perceivingStream_earned_inr (⟨0, by decide⟩, ⟨1, by decide⟩) A,
    perceivingStream_earned_inr (⟨1, by decide⟩, ⟨0, by decide⟩) A,
    perceivingStream_earned_inr (⟨1, by decide⟩, ⟨1, by decide⟩) A,
    v2WireFactory_perceivingStream_inl_a4 (⟨0, by decide⟩, false),
    v2WireFactory_perceivingStream_inl_a4 (⟨0, by decide⟩, true),
    v2WireFactory_perceivingStream_inl_a4 (⟨1, by decide⟩, false),
    v2WireFactory_perceivingStream_inl_a4 (⟨1, by decide⟩, true),
    (v2WireFactory_perceivingStream_inr_a2_a4_a6 (⟨0, by decide⟩, ⟨0, by decide⟩)).1,
    (v2WireFactory_perceivingStream_inr_a2_a4_a6 (⟨0, by decide⟩, ⟨0, by decide⟩)).2.1,
    (v2WireFactory_perceivingStream_inr_a2_a4_a6 (⟨0, by decide⟩, ⟨0, by decide⟩)).2.2,
    (v2WireFactory_perceivingStream_inr_a2_a4_a6 (⟨0, by decide⟩, ⟨1, by decide⟩)).1,
    (v2WireFactory_perceivingStream_inr_a2_a4_a6 (⟨0, by decide⟩, ⟨1, by decide⟩)).2.1,
    (v2WireFactory_perceivingStream_inr_a2_a4_a6 (⟨0, by decide⟩, ⟨1, by decide⟩)).2.2,
    (v2WireFactory_perceivingStream_inr_a2_a4_a6 (⟨1, by decide⟩, ⟨0, by decide⟩)).1,
    (v2WireFactory_perceivingStream_inr_a2_a4_a6 (⟨1, by decide⟩, ⟨0, by decide⟩)).2.1,
    (v2WireFactory_perceivingStream_inr_a2_a4_a6 (⟨1, by decide⟩, ⟨0, by decide⟩)).2.2,
    (v2WireFactory_perceivingStream_inr_a2_a4_a6 (⟨1, by decide⟩, ⟨1, by decide⟩)).1,
    (v2WireFactory_perceivingStream_inr_a2_a4_a6 (⟨1, by decide⟩, ⟨1, by decide⟩)).2.1,
    (v2WireFactory_perceivingStream_inr_a2_a4_a6 (⟨1, by decide⟩, ⟨1, by decide⟩)).2.2]
  have h01 : ((⟨0, by decide⟩ : Fin 2) == ⟨1, by decide⟩) = false := by decide
  have h10 : ((⟨1, by decide⟩ : Fin 2) == ⟨0, by decide⟩) = false := by decide
  rw [h01, h10]
  simp only [beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
  have hS30 := fin2_pair_sum_zero 30 (A.act A.initial
    ((perceivingEmptyObs, ActionMask.all perceivingProbeInterface.maxActions), 0)).1
  have hS1 := fin2_pair_sum_zero 1 (A.act A.initial
    ((perceivingEmptyObs, ActionMask.all perceivingProbeInterface.maxActions), 0)).1
  linarith

private theorem perceivingStream_solves2_inl_of {AgentState : WireInterface → Type}
    (factory : PolyWireFactory AgentState) (idx : Fin 2 × Bool)
    (hA4 : let A := wireFactoryStreamAgent factory perceivingProbeWireInterface rfl 0
      (A.act ((perceivingStreamMember (.inl idx)).run A 4).2
        ((perceivingStreamObsOf idx.2, ActionMask.all perceivingProbeInterface.maxActions), 0)).1 =
        perceivingGoalAction idx) :
    (perceivingStreamTrial factory).solves
      (perceivingStreamTrial factory).agent (.inl idx) 2 = true := by
  let A := wireFactoryStreamAgent factory perceivingProbeWireInterface rfl 0
  unfold StreamTrial.solves StreamTrial.attemptTimes StreamTrial.stateAt
  simp only [perceivingStreamTrial, List.range_succ, List.range_zero, List.map_append,
    List.map_cons, List.map_nil, List.any_append, List.any_cons, List.any_nil, Bool.or_false]
  have h5 := (perceivingStream_run_shape_inl idx A).2.2.2.2.2.1
  have hGoal5 : (perceivingStreamMember (.inl idx)).goal
      ((perceivingStreamMember (.inl idx)).run A 5).1 = true := by
    rw [h5, hA4]
    cases hc : idx.2
    · simp only [Bool.false_eq_true, ↓reduceIte, perceivingGoalAction, hc, beq_self_eq_true]
      rfl
    · simp only [↓reduceIte, beq_self_eq_true]; rfl
  change ((perceivingStreamMember (.inl idx)).goal
      ((perceivingStreamMember (.inl idx)).run A 4).1 ||
    (perceivingStreamMember (.inl idx)).goal
      ((perceivingStreamMember (.inl idx)).run A 5).1) = true
  rw [hGoal5, Bool.or_true]

theorem v2WireFactory_perceivingStream_solves2_inl (idx : Fin 2 × Bool) :
    (perceivingStreamTrial v2WireFactory).solves
      (perceivingStreamTrial v2WireFactory).agent (.inl idx) 2 = true :=
  perceivingStream_solves2_inl_of v2WireFactory idx (v2WireFactory_perceivingStream_inl_a4 idx)

private theorem perceivingStream_solves2_inr_of {AgentState : WireInterface → Type}
    (factory : PolyWireFactory AgentState) (idx : Fin 2 × Fin 2)
    (hA4 : let A := wireFactoryStreamAgent factory perceivingProbeWireInterface rfl 0
      (A.act ((perceivingStreamMember (.inr idx)).run A 4).2
        ((perceivingEmptyObs, ActionMask.all perceivingProbeInterface.maxActions), 0)).1 = idx.2) :
    (perceivingStreamTrial factory).solves
      (perceivingStreamTrial factory).agent (.inr idx) 2 = true := by
  let A := wireFactoryStreamAgent factory perceivingProbeWireInterface rfl 0
  unfold StreamTrial.solves StreamTrial.attemptTimes StreamTrial.stateAt
  simp only [perceivingStreamTrial, List.range_succ, List.range_zero, List.map_append,
    List.map_cons, List.map_nil, List.any_append, List.any_cons, List.any_nil, Bool.or_false]
  have h5 := (perceivingStream_run_shape_inr idx A).2.2.2.2.2.1
  have hGoal5 : (perceivingStreamMember (.inr idx)).goal
      ((perceivingStreamMember (.inr idx)).run A 5).1 = true := by
    rw [h5, hA4]; simp only [beq_self_eq_true, ↓reduceIte]; rfl
  change ((perceivingStreamMember (.inr idx)).goal
      ((perceivingStreamMember (.inr idx)).run A 4).1 ||
    (perceivingStreamMember (.inr idx)).goal
      ((perceivingStreamMember (.inr idx)).run A 5).1) = true
  rw [hGoal5, Bool.or_true]

theorem v2WireFactory_perceivingStream_solves2_inr (idx : Fin 2 × Fin 2) :
    (perceivingStreamTrial v2WireFactory).solves
      (perceivingStreamTrial v2WireFactory).agent (.inr idx) 2 = true :=
  perceivingStream_solves2_inr_of v2WireFactory idx
    (v2WireFactory_perceivingStream_inr_a2_a4_a6 idx).2.1

private theorem perceivingStream_solves3_inr_of {AgentState : WireInterface → Type}
    (factory : PolyWireFactory AgentState) (idx : Fin 2 × Fin 2)
    (hA6 : let A := wireFactoryStreamAgent factory perceivingProbeWireInterface rfl 0
      (A.act ((perceivingStreamMember (.inr idx)).run A 6).2
        ((perceivingEmptyObs, ActionMask.all perceivingProbeInterface.maxActions), 0)).1 = idx.2) :
    (perceivingStreamTrial factory).solves
      (perceivingStreamTrial factory).agent (.inr idx) 3 = true := by
  let A := wireFactoryStreamAgent factory perceivingProbeWireInterface rfl 0
  unfold StreamTrial.solves StreamTrial.attemptTimes StreamTrial.stateAt
  simp only [perceivingStreamTrial, List.range_succ, List.range_zero, List.map_append,
    List.map_cons, List.map_nil, List.any_append, List.any_cons, List.any_nil, Bool.or_false]
  have h7 := (perceivingStream_run_shape_inr idx A).2.2.2.2.2.2.2
  have hGoal7 : (perceivingStreamMember (.inr idx)).goal
      ((perceivingStreamMember (.inr idx)).run A 7).1 = true := by
    rw [h7, hA6]; simp only [beq_self_eq_true, ↓reduceIte]; rfl
  change ((perceivingStreamMember (.inr idx)).goal
      ((perceivingStreamMember (.inr idx)).run A 6).1 ||
    (perceivingStreamMember (.inr idx)).goal
      ((perceivingStreamMember (.inr idx)).run A 7).1) = true
  rw [hGoal7, Bool.or_true]

theorem v2WireFactory_perceivingStream_solves3_inr (idx : Fin 2 × Fin 2) :
    (perceivingStreamTrial v2WireFactory).solves
      (perceivingStreamTrial v2WireFactory).agent (.inr idx) 3 = true :=
  perceivingStream_solves3_inr_of v2WireFactory idx
    (v2WireFactory_perceivingStream_inr_a2_a4_a6 idx).2.2

private theorem perceivingStream_solves0_self_of {AgentState : WireInterface → Type}
    (factory : PolyWireFactory AgentState) :
    let A := wireFactoryStreamAgent factory perceivingProbeWireInterface rfl 0
    let a0 : Fin 2 := (A.act A.initial
      ((perceivingEmptyObs, ActionMask.all perceivingProbeInterface.maxActions), 0)).1
    Sum.inl (a0, false) ∈ perceivingCounted ∧
      (perceivingStreamTrial factory).solves
        (perceivingStreamTrial factory).agent (.inl (a0, false)) 0 = true := by
  intro A a0
  refine ⟨?_, ?_⟩
  · rcases fin2_cases a0 with h | h <;> rw [h] <;> decide
  · unfold StreamTrial.solves StreamTrial.attemptTimes StreamTrial.stateAt
    simp only [perceivingStreamTrial, List.range_succ, List.range_zero, List.map_append,
      List.map_cons, List.map_nil, List.any_append, List.any_cons, List.any_nil, Bool.or_false]
    have h1 := (perceivingStream_run_shape_inl (a0, false) A).2.1
    have hGoal1 : (perceivingStreamMember (.inl (a0, false))).goal
        ((perceivingStreamMember (.inl (a0, false))).run A 1).1 = true := by
      rw [h1]; dsimp only [perceivingStreamMember]
      rw [ite_eq_left (beq_self_eq_true a0)]
    change ((perceivingStreamMember (.inl (a0, false))).goal
        ((perceivingStreamMember (.inl (a0, false))).run A 0).1 ||
      (perceivingStreamMember (.inl (a0, false))).goal
        ((perceivingStreamMember (.inl (a0, false))).run A 1).1) = true
    rw [hGoal1, Bool.or_true]

theorem v2WireFactory_perceivingStream_solves0_self :
    let A := wireFactoryStreamAgent v2WireFactory perceivingProbeWireInterface rfl 0
    let a0 : Fin 2 := (A.act A.initial
      ((perceivingEmptyObs, ActionMask.all perceivingProbeInterface.maxActions), 0)).1
    Sum.inl (a0, false) ∈ perceivingCounted ∧
      (perceivingStreamTrial v2WireFactory).solves
        (perceivingStreamTrial v2WireFactory).agent (.inl (a0, false)) 0 = true :=
  perceivingStream_solves0_self_of v2WireFactory

private theorem perceivingStream_meets_of {AgentState : WireInterface → Type}
    (factory : PolyWireFactory AgentState)
    (hTot : (perceivingStreamTrial factory).totalStreamReward
      (perceivingStreamTrial factory).agent = 24 + 1 / 16)
    (hWithin : (perceivingStreamTrial factory).WithinBound
      (perceivingStreamTrial factory).agent)
    (hSol2Inl : ∀ idx, (perceivingStreamTrial factory).solves
      (perceivingStreamTrial factory).agent (.inl idx) 2 = true)
    (hSol2Inr : ∀ idx, (perceivingStreamTrial factory).solves
      (perceivingStreamTrial factory).agent (.inr idx) 2 = true)
    (hSol3Inr : ∀ idx, (perceivingStreamTrial factory).solves
      (perceivingStreamTrial factory).agent (.inr idx) 3 = true) :
    streamPostcondition.Meets (perceivingStreamTrial factory) := by
  obtain ⟨hMem0, hSol0⟩ := perceivingStream_solves0_self_of factory
  refine streamPostcondition_meets.mpr
    ⟨perceivingCounted_nodup,
      show 3 < 2 * 4 by decide,
      show 0 + 1 < 4 by decide,
      fun idx _ t _ => perceivingStreamMember_rewardMatchesGoal idx _,
      ⟨_, hMem0, 0, show 0 + 0 + 1 < 4 by decide, hSol0⟩,
      hWithin,
      ?_, ?_, ?_, ?_, ?_⟩
  · intro B hB
    have hEq := perceivingStream_keepsNothing_total factory B hB
    change (perceivingStreamTrial factory).totalStreamReward B <
      (perceivingStreamTrial factory).totalStreamReward
        (perceivingStreamTrial factory).agent
    rw [hEq, hTot]; norm_num
  · intro _
    exact (beatsRewardOnly_iff_runsAsRewardDriven _).mp fun B hB => by
      have hLe := perceivingStream_rewardDriven_total_le factory B hB
      change (perceivingStreamTrial factory).totalStreamReward B <
        (perceivingStreamTrial factory).totalStreamReward
          (perceivingStreamTrial factory).agent
      rw [hTot]; linarith
  · intro B _ hF
    have hLe := perceivingStream_freezes3_total_le factory B hF
    change (perceivingStreamTrial factory).totalStreamReward B <
      (perceivingStreamTrial factory).totalStreamReward
        (perceivingStreamTrial factory).agent
    rw [hTot]; linarith
  · rintro (⟨t1, hasCue⟩ | ⟨t1, t2⟩)
    · refine ⟨[], Nat.le_refl 0, fun n n' hle hlt hSame hs _ => ?_⟩
      change n' < 4 at hlt
      obtain ⟨h0, _, h2, _, h4, _, h6, _⟩ := perceivingStream_run_shape_inl (t1, hasCue)
        (perceivingStreamTrial factory).agent
      rcases (by omega : n' = n ∨ n' = 2 ∨ (n = 0 ∧ n' = 1) ∨ (n = 0 ∧ n' = 3) ∨
          (n = 1 ∧ n' = 3) ∨ (n = 2 ∧ n' = 3))
        with rfl | rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hs
      · exact hSol2Inl (t1, hasCue)
      · have hDiff := hSame 1 (by decide) (by decide)
        change ((perceivingStreamMember (.inl (t1, hasCue))).run _ 2).1 =
          ((perceivingStreamMember (.inl (t1, hasCue))).run _ 0).1 at hDiff
        rw [h2, h0] at hDiff; cases hasCue <;> cases hDiff
      · have hDiff := hSame 1 (by decide) (by decide)
        change ((perceivingStreamMember (.inl (t1, hasCue))).run _ 2).1 =
          ((perceivingStreamMember (.inl (t1, hasCue))).run _ 0).1 at hDiff
        rw [h2, h0] at hDiff; cases hasCue <;> cases hDiff
      · have hDiff := hSame 2 (by decide) (by decide)
        change ((perceivingStreamMember (.inl (t1, hasCue))).run _ 4).1 =
          ((perceivingStreamMember (.inl (t1, hasCue))).run _ 2).1 at hDiff
        rw [h4, h2] at hDiff; cases hasCue <;> cases hDiff
      · have hDiff := hSame 3 (by decide) (by decide)
        change ((perceivingStreamMember (.inl (t1, hasCue))).run _ 6).1 =
          ((perceivingStreamMember (.inl (t1, hasCue))).run _ 4).1 at hDiff
        rw [h6, h4] at hDiff; cases hasCue <;> cases hDiff
    · refine ⟨[], Nat.le_refl 0, fun n n' hle hlt hSame hs _ => ?_⟩
      change n' < 4 at hlt
      obtain ⟨h0, _, h2, _, h4, _, _, _⟩ := perceivingStream_run_shape_inr (t1, t2)
        (perceivingStreamTrial factory).agent
      rcases (by omega : n' = n ∨ n' = 2 ∨ n' = 3 ∨ (n = 0 ∧ n' = 1))
        with rfl | rfl | rfl | ⟨rfl, rfl⟩
      · exact hs
      · exact hSol2Inr (t1, t2)
      · exact hSol3Inr (t1, t2)
      · have hDiff := hSame 1 (by decide) (by decide)
        change ((perceivingStreamMember (.inr (t1, t2))).run _ 2).1 =
          ((perceivingStreamMember (.inr (t1, t2))).run _ 0).1 at hDiff
        rw [h2, h0] at hDiff; cases hDiff
  · rintro (⟨t1, hasCue⟩ | ⟨t1, t2⟩) n n' hle hlt hSame hs
    · change n' + 0 < 4 at hlt
      obtain ⟨h0, _, h2, _, h4, _, h6, _⟩ := perceivingStream_run_shape_inl (t1, hasCue)
        (perceivingStreamTrial factory).agent
      rcases (by omega : n' = n ∨ n' = 2 ∨ (n = 0 ∧ n' = 1) ∨ (n = 0 ∧ n' = 3) ∨
          (n = 1 ∧ n' = 3) ∨ (n = 2 ∧ n' = 3))
        with rfl | rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨n', le_rfl, Nat.le_add_right _ _, hs⟩
      · exact ⟨2, le_rfl, Nat.le_add_right _ _, hSol2Inl (t1, hasCue)⟩
      · have hDiff := hSame 1 (by decide) (show 1 < 4 by decide)
        change ((perceivingStreamMember (.inl (t1, hasCue))).run _ 2).1 =
          ((perceivingStreamMember (.inl (t1, hasCue))).run _ 0).1 at hDiff
        rw [h2, h0] at hDiff; cases hasCue <;> cases hDiff
      · have hDiff := hSame 3 (by decide) (show 3 < 4 by decide)
        change ((perceivingStreamMember (.inl (t1, hasCue))).run _ 6).1 =
          ((perceivingStreamMember (.inl (t1, hasCue))).run _ 0).1 at hDiff
        rw [h6, h0] at hDiff; cases hasCue <;> cases hDiff
      · have hDiff := hSame 3 (by decide) (show 3 < 4 by decide)
        change ((perceivingStreamMember (.inl (t1, hasCue))).run _ 6).1 =
          ((perceivingStreamMember (.inl (t1, hasCue))).run _ 2).1 at hDiff
        rw [h6, h2] at hDiff
        cases hc : hasCue
        · have hS1 := hs
          let A := wireFactoryStreamAgent factory perceivingProbeWireInterface rfl 0
          unfold StreamTrial.solves StreamTrial.attemptTimes StreamTrial.stateAt at hS1
          simp only [perceivingStreamTrial, List.range_succ, List.range_zero, List.map_append,
            List.map_cons, List.map_nil, List.any_append, List.any_cons, List.any_nil,
            Bool.or_false] at hS1
          obtain ⟨_, _, h2', h3', _, _, _, _⟩ := perceivingStream_run_shape_inl (t1, false) A
          rw [hc] at hS1
          change ((perceivingStreamMember (.inl (t1, false))).goal
              ((perceivingStreamMember (.inl (t1, false))).run A 2).1 ||
            (perceivingStreamMember (.inl (t1, false))).goal
              ((perceivingStreamMember (.inl (t1, false))).run A 3).1) = true at hS1
          rw [h2', h3'] at hS1; cases hS1
        · rw [hc] at hDiff; simp only [↓reduceIte] at hDiff; cases hDiff
      · have hDiff := hSame 3 (by decide) (show 3 < 4 by decide)
        change ((perceivingStreamMember (.inl (t1, hasCue))).run _ 6).1 =
          ((perceivingStreamMember (.inl (t1, hasCue))).run _ 4).1 at hDiff
        rw [h6, h4] at hDiff; cases hasCue <;> cases hDiff
    · change n' + 0 < 4 at hlt
      obtain ⟨h0, _, h2, _, _, _, _, _⟩ := perceivingStream_run_shape_inr (t1, t2)
        (perceivingStreamTrial factory).agent
      rcases (by omega : n' = n ∨ n' = 2 ∨ n' = 3 ∨ (n = 0 ∧ n' = 1))
        with rfl | rfl | rfl | ⟨rfl, rfl⟩
      · exact ⟨n', le_rfl, Nat.le_add_right _ _, hs⟩
      · exact ⟨2, le_rfl, Nat.le_add_right _ _, hSol2Inr (t1, t2)⟩
      · exact ⟨3, le_rfl, Nat.le_add_right _ _, hSol3Inr (t1, t2)⟩
      · have hDiff := hSame 1 (by decide) (show 1 < 4 by decide)
        change ((perceivingStreamMember (.inr (t1, t2))).run _ 2).1 =
          ((perceivingStreamMember (.inr (t1, t2))).run _ 0).1 at hDiff
        rw [h2, h0] at hDiff; cases hDiff

theorem v2WireFactory_meets_streamPostcondition :
    streamPostcondition.Meets (perceivingStreamTrial v2WireFactory) :=
  perceivingStream_meets_of v2WireFactory
    v2WireFactory_perceivingStream_total
    (v2WireFactory_streamAgent_memoryWithin perceivingProbeWireInterface rfl 0)
    v2WireFactory_perceivingStream_solves2_inl
    v2WireFactory_perceivingStream_solves2_inr
    v2WireFactory_perceivingStream_solves3_inr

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

def perceivingFrozenWitness :
    AcornVerif.Intent.WorldInterface.Agent
      (WireStreamObs perceivingProbeWireInterface) (Fin 2) where
  Memory := Fin 4 × Bool × Bool
  initial := (⟨0, by decide⟩, false, false)
  act m g :=
    match m.1.val with
    | 0 => (⟨0, by decide⟩, (⟨1, by decide⟩, false, false))
    | 1 => (⟨0, by decide⟩, (⟨2, by decide⟩, !(g.2 == 30), false))
    | 2 => (⟨0, by decide⟩, (⟨3, by decide⟩, m.2.1, !g.1.1.tokens.isEmpty))
    | _ => (if m.2.1 != m.2.2 then ⟨1, by decide⟩ else ⟨0, by decide⟩, m)

theorem perceivingFrozenWitness_withinBound :
    (perceivingStreamTrial v2WireFactory).WithinBound perceivingFrozenWitness := by
  have hBits := v2StateBits_ge_eight (AgentConfig.forWire perceivingProbeWireInterface)
  have hPow : 16 ≤ 2 ^ v2StateBits (AgentConfig.forWire perceivingProbeWireInterface) :=
    (by decide : 16 ≤ 2 ^ 8).trans (Nat.pow_le_pow_right (by decide) hBits)
  refine ⟨⟨fun m =>
      ⟨m.1.val * 4 + (if m.2.1 then 2 else 0) + (if m.2.2 then 1 else 0), by
        have h1 := m.1.isLt
        cases m.2.1 <;> cases m.2.2 <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega⟩,
    ?_⟩⟩
  rintro ⟨a1, b1, c1⟩ ⟨a2, b2, c2⟩ h
  have hv : a1.val * 4 + (if b1 then 2 else 0) + (if c1 then 1 else 0) =
      a2.val * 4 + (if b2 then 2 else 0) + (if c2 then 1 else 0) := congrArg Fin.val h
  cases b1 <;> cases b2 <;> cases c1 <;> cases c2 <;>
    simp only [Bool.false_eq_true, ↓reduceIte] at hv <;>
    first | omega | (have hA : a1 = a2 := Fin.ext (by omega); subst hA; rfl)

theorem perceivingFrozenWitness_freezes3 :
    FreezesOnTrial (perceivingStreamTrial v2WireFactory) perceivingFrozenWitness 3 := by
  intro idx _
  have hAct1 : ∀ (m : Fin 4 × Bool × Bool) g, m.1.val = 1 →
      (perceivingFrozenWitness.act m g).2.1.val = 2 := by
    intro m g hm; dsimp only [perceivingFrozenWitness]; rw [hm]; rfl
  have hAct2 : ∀ (m : Fin 4 × Bool × Bool) g, m.1.val = 2 →
      (perceivingFrozenWitness.act m g).2.1.val = 3 := by
    intro m g hm; dsimp only [perceivingFrozenWitness]; rw [hm]; rfl
  have hAct3 : ∀ (m : Fin 4 × Bool × Bool) g, m.1.val = 3 →
      (perceivingFrozenWitness.act m g).2 = m := by
    intro m g hm; dsimp only [perceivingFrozenWitness]; rw [hm]; rfl
  have h1 : ((perceivingStreamMember idx).run perceivingFrozenWitness 1).2.1.val = 1 := rfl
  have h2 : ((perceivingStreamMember idx).run perceivingFrozenWitness 2).2.1.val = 2 :=
    hAct1 _ _ h1
  have hStep3 : ((perceivingStreamMember idx).run perceivingFrozenWitness 3).2.1.val = 3 :=
    hAct2 _ _ h2
  refine ⟨id, fun later g => ?_⟩
  have hIter : ∀ k (m : perceivingFrozenWitness.Memory), advanceIter id m k = m := by
    intro k; induction k with
    | zero => intro _; rfl
    | succ k ih => intro m; exact ih m
  rw [hIter]
  exact hAct3 _ g hStep3

private theorem perceivingFrozenWitness_inl_a4 (t1 : Fin 2) (hasCue : Bool) :
    (perceivingFrozenWitness.act
      ((perceivingStreamMember (.inl (t1, hasCue))).run perceivingFrozenWitness 4).2
      ((perceivingStreamObsOf hasCue,
        ActionMask.all perceivingProbeInterface.maxActions), 0)).1 =
      perceivingGoalAction (t1, hasCue) := by
  rcases fin2_cases t1 with rfl | rfl <;> cases hasCue <;> rfl

private theorem perceivingFrozenWitness_inr_acts (t1 t2 : Fin 2) :
    let M := perceivingStreamMember (.inr (t1, t2))
    (perceivingFrozenWitness.act (M.run perceivingFrozenWitness 2).2
      ((perceivingEmptyObs, ActionMask.all perceivingProbeInterface.maxActions), 0)).1 =
        ⟨0, by decide⟩ ∧
    (perceivingFrozenWitness.act (M.run perceivingFrozenWitness 4).2
      ((perceivingEmptyObs, ActionMask.all perceivingProbeInterface.maxActions), 0)).1 =
        ⟨1, by decide⟩ ∧
    (perceivingFrozenWitness.act (M.run perceivingFrozenWitness 6).2
      ((perceivingEmptyObs, ActionMask.all perceivingProbeInterface.maxActions), 0)).1 =
        ⟨1, by decide⟩ := by
  rcases fin2_cases t1 with rfl | rfl <;> rcases fin2_cases t2 with rfl | rfl <;>
    exact ⟨rfl, rfl, rfl⟩

theorem perceivingFrozenWitness_total :
    (perceivingStreamTrial v2WireFactory).totalStreamReward perceivingFrozenWitness = 24 := by
  rw [perceivingStream_total_expand]
  rw [perceivingStream_earned_inl (⟨0, by decide⟩, false) perceivingFrozenWitness,
    perceivingStream_earned_inl (⟨0, by decide⟩, true) perceivingFrozenWitness,
    perceivingStream_earned_inl (⟨1, by decide⟩, false) perceivingFrozenWitness,
    perceivingStream_earned_inl (⟨1, by decide⟩, true) perceivingFrozenWitness,
    perceivingStream_earned_inr (⟨0, by decide⟩, ⟨0, by decide⟩) perceivingFrozenWitness,
    perceivingStream_earned_inr (⟨0, by decide⟩, ⟨1, by decide⟩) perceivingFrozenWitness,
    perceivingStream_earned_inr (⟨1, by decide⟩, ⟨0, by decide⟩) perceivingFrozenWitness,
    perceivingStream_earned_inr (⟨1, by decide⟩, ⟨1, by decide⟩) perceivingFrozenWitness,
    perceivingFrozenWitness_inl_a4 ⟨0, by decide⟩ false,
    perceivingFrozenWitness_inl_a4 ⟨0, by decide⟩ true,
    perceivingFrozenWitness_inl_a4 ⟨1, by decide⟩ false,
    perceivingFrozenWitness_inl_a4 ⟨1, by decide⟩ true,
    (perceivingFrozenWitness_inr_acts ⟨0, by decide⟩ ⟨0, by decide⟩).1,
    (perceivingFrozenWitness_inr_acts ⟨0, by decide⟩ ⟨0, by decide⟩).2.1,
    (perceivingFrozenWitness_inr_acts ⟨0, by decide⟩ ⟨0, by decide⟩).2.2,
    (perceivingFrozenWitness_inr_acts ⟨0, by decide⟩ ⟨1, by decide⟩).1,
    (perceivingFrozenWitness_inr_acts ⟨0, by decide⟩ ⟨1, by decide⟩).2.1,
    (perceivingFrozenWitness_inr_acts ⟨0, by decide⟩ ⟨1, by decide⟩).2.2,
    (perceivingFrozenWitness_inr_acts ⟨1, by decide⟩ ⟨0, by decide⟩).1,
    (perceivingFrozenWitness_inr_acts ⟨1, by decide⟩ ⟨0, by decide⟩).2.1,
    (perceivingFrozenWitness_inr_acts ⟨1, by decide⟩ ⟨0, by decide⟩).2.2,
    (perceivingFrozenWitness_inr_acts ⟨1, by decide⟩ ⟨1, by decide⟩).1,
    (perceivingFrozenWitness_inr_acts ⟨1, by decide⟩ ⟨1, by decide⟩).2.1,
    (perceivingFrozenWitness_inr_acts ⟨1, by decide⟩ ⟨1, by decide⟩).2.2]
  have hA0 : (perceivingFrozenWitness.act perceivingFrozenWitness.initial
      ((perceivingEmptyObs, ActionMask.all perceivingProbeInterface.maxActions), 0)).1 =
      ⟨0, by decide⟩ := rfl
  have h01 : ((⟨0, by decide⟩ : Fin 2) == ⟨1, by decide⟩) = false := by decide
  have h10 : ((⟨1, by decide⟩ : Fin 2) == ⟨0, by decide⟩) = false := by decide
  rw [hA0, h01, h10]
  simp only [beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
  norm_num

theorem perceivingStreamTrial_frozen_beats_keepsNothing :
    let w := perceivingStreamTrial v2WireFactory
    w.WithinBound perceivingFrozenWitness ∧
      FreezesOnTrial w perceivingFrozenWitness w.stopStep ∧
      (∀ B, KeepsNothing B →
        w.totalStreamReward B < w.totalStreamReward perceivingFrozenWitness) ∧
      w.totalStreamReward perceivingFrozenWitness < w.totalStreamReward w.agent := by
  intro w
  refine ⟨perceivingFrozenWitness_withinBound, perceivingFrozenWitness_freezes3, ?_, ?_⟩
  · intro B hB
    rw [perceivingStream_keepsNothing_total v2WireFactory B hB, perceivingFrozenWitness_total]
    norm_num
  · rw [perceivingFrozenWitness_total, v2WireFactory_perceivingStream_total]
    norm_num

private theorem perceivingStream_sameProblem_inr_2_3_of {AgentState : WireInterface → Type}
    (factory : PolyWireFactory AgentState) (idx : Fin 2 × Fin 2) :
    (perceivingStreamTrial factory).SameProblem (.inr idx) 2 3 := by
  obtain ⟨_, _, _, _, h4, _, h6, _⟩ := perceivingStream_run_shape_inr idx
    (perceivingStreamTrial factory).agent
  change ((perceivingStreamMember (.inr idx)).run (perceivingStreamTrial factory).agent 6).1 =
    ((perceivingStreamMember (.inr idx)).run (perceivingStreamTrial factory).agent 4).1
  rw [h6, h4]

private theorem perceivingStream_sameProblem_inl_0_2_of {AgentState : WireInterface → Type}
    (factory : PolyWireFactory AgentState) (a : Fin 2) :
    (perceivingStreamTrial factory).SameProblem (.inl (a, false)) 0 2 := by
  let A := (perceivingStreamTrial factory).agent
  obtain ⟨h0, _, _, _, h4, _, _, _⟩ := perceivingStream_run_shape_inl (a, false) A
  change ((perceivingStreamMember (.inl (a, false))).run A 4).1 =
    ((perceivingStreamMember (.inl (a, false))).run A 0).1
  rw [h4, h0]; rfl

theorem v2WireFactory_perceivingStream_nonVacuous_keepsSolving :
    let w := perceivingStreamTrial v2WireFactory
    ∃ i ∈ w.counted, ∃ n n', n < n' ∧ n' < w.horizon ∧
      (∀ k, n ≤ k → k ≤ n' → w.SameProblem i n k) ∧
      w.solves w.agent i n = true ∧ w.solves w.agent i n' = true := by
  intro w
  refine ⟨.inr (⟨0, by decide⟩, ⟨1, by decide⟩),
    show Sum.inr (⟨0, by decide⟩, ⟨1, by decide⟩) ∈ perceivingCounted by decide,
    2, 3, by decide, by decide, ?_,
    v2WireFactory_perceivingStream_solves2_inr (⟨0, by decide⟩, ⟨1, by decide⟩),
    v2WireFactory_perceivingStream_solves3_inr (⟨0, by decide⟩, ⟨1, by decide⟩)⟩
  intro k h1 h2
  rcases (by omega : k = 2 ∨ k = 3) with rfl | rfl
  · rfl
  · exact perceivingStream_sameProblem_inr_2_3_of v2WireFactory (⟨0, by decide⟩, ⟨1, by decide⟩)

theorem v2WireFactory_perceivingStream_nonVacuous_learnsAgain :
    let w := perceivingStreamTrial v2WireFactory
    let a0 := (w.agent.act w.agent.initial
      ((perceivingEmptyObs, ActionMask.all perceivingProbeInterface.maxActions), 0)).1
    w.SameProblem (.inl (a0, false)) 0 2 ∧
      w.solves w.agent (.inl (a0, false)) 0 = true ∧
      w.solves w.agent (.inl (a0, false)) 2 = true := by
  intro w a0
  exact ⟨perceivingStream_sameProblem_inl_0_2_of v2WireFactory a0,
    v2WireFactory_perceivingStream_solves0_self.2,
    v2WireFactory_perceivingStream_solves2_inl (a0, false)⟩

end AcornVerif.V2.AgentV2CapacityPerceivingStream
