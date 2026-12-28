module

public import AcornVerif.V2.AgentV2CapacityMemory
public import AcornVerif.V2.AgentV2PerceivingFrame2
public import AcornVerif.V2.CsluStreamPerceiving

@[expose] public section

namespace AcornVerif.V2.AgentV2CapacityPerceivingStream

open LeanIntent
open Acorn Acorn.Poly Acorn.Wire Acorn.R2A2Cap Acorn.V2.Agent
open AcornVerif.PolyKernel AcornVerif.NonInterference
open AcornVerif.Intent.Postcondition
open AcornVerif.Intent.StreamPostcondition
open AcornVerif.Intent.Frame2Implementation
open AcornVerif.V2.AgentV2Core AcornVerif.V2.AgentV2Frame2 AcornVerif.V2.AgentV2Frame2Bridge
open AcornVerif.V2.CsluBridge AcornVerif.V2.CsluZeroObs
open AcornVerif.V2.AgentV2PerceivingFrame2Worlds
open AcornVerif.V2.CsluPerceivingSteps
open AcornVerif.V2.CsluPerceivingStep4
open AcornVerif.V2.CsluPerceivingStep5
open AcornVerif.V2.CsluPerceiving
open AcornVerif.V2.CsluStreamPerceiving
open AcornVerif.V2.AgentV2PerceivingFrame2
open AcornVerif.V2.AgentV2CapacityMemory

def ratToReward32 (r : Rat) : Binary32 :=
  if r == 1 then Binary32.one
  else if r == -1 then Binary32.one.negate
  else Binary32.zero

theorem ratToReward32_zero : ratToReward32 0 = Binary32.zero := by decide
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

theorem streamMemoryWithin_closed {Obs Act : Type} (bits : Nat) :
    ∀ (A B : AcornVerif.Intent.WorldInterface.Agent Obs Act),
      StreamMemoryWithin bits A →
      (∃ f : B.Memory → A.Memory, ∀ m₁ m₂, f m₁ = f m₂ → m₁ = m₂) →
      StreamMemoryWithin bits B := by
  intro A B ⟨e⟩ ⟨f, hf⟩
  exact ⟨⟨fun m => e (f m), fun _ _ h => hf _ _ (e.inj' h)⟩⟩

theorem keepsNothing_memory_eq {Obs Act : Type}
    (M₁ M₂ : Member Obs Act) (B : AcornVerif.Intent.WorldInterface.Agent Obs Act)
    (hK : KeepsNothing B) : ∀ t : Nat, (M₁.run B t).2 = (M₂.run B t).2
  | 0 => rfl
  | t + 1 => by
      change (B.act (M₁.run B t).2 _).2 = (B.act (M₂.run B t).2 _).2
      rw [keepsNothing_memory_eq M₁ M₂ B hK t]
      exact hK _ _ _

abbrev f0 : Fin 2 := ⟨0, Nat.zero_lt_two⟩
abbrev f1 : Fin 2 := ⟨1, Nat.one_lt_two⟩

theorem fin2_cases (x : Fin 2) : x = ⟨0, by decide⟩ ∨ x = ⟨1, by decide⟩ := by
  rcases x with ⟨v, hv⟩
  match v, hv with
  | 0, _ => exact Or.inl rfl
  | 1, _ => exact Or.inr rfl

theorem fin2_pair_sum_zero (c : Rat) (x : Fin 2) :
    (if x == (⟨0, by decide⟩ : Fin 2) then c else -c) +
      (if x == (⟨1, by decide⟩ : Fin 2) then c else -c) = 0 := by
  rcases fin2_cases x with rfl | rfl
  · exact add_neg_cancel c
  · exact neg_add_cancel c

theorem fin2_other_pair_sum_zero (c : Rat) (x t : Fin 2) :
    (if x == t then c else -c) +
      (if x == otherFin2 t then c else -c) = 0 := by
  rcases fin2_cases t with rfl | rfl
  · exact fin2_pair_sum_zero c x
  · rw [add_comm]; exact fin2_pair_sum_zero c x


theorem run_succ_fst {Obs Act : Type} (M : Member Obs Act)
    (B : AcornVerif.Intent.WorldInterface.Agent Obs Act) (t : Nat) :
    (M.run B (t + 1)).1 =
      M.step (M.run B t).1
        (B.act (M.run B t).2 (M.observe (M.run B t).1, M.reward (M.run B t).1)).1 := rfl

theorem run_succ_snd {Obs Act : Type} (M : Member Obs Act)
    (B : AcornVerif.Intent.WorldInterface.Agent Obs Act) (t : Nat) :
    (M.run B (t + 1)).2 =
      (B.act (M.run B t).2 (M.observe (M.run B t).1, M.reward (M.run B t).1)).2 := rfl

inductive PerceivingStreamState where
  | pAsk0
  | pHit1 (a : Fin 2)
  | pMiss1 (a : Fin 2)
  | pHit2 (a : Fin 2)
  | pMiss2 (a : Fin 2)
  | pWait3 (a : Fin 2)
  | pWait4 (a : Fin 2)
  | pAsk5
  | pFinalHit
  | pFinalMiss
  | pDone
  | rWait0
  | rWait1
  | rAsk0
  | rProbeHit (a : Fin 2)
  | rProbeMiss (a : Fin 2)
  | rAsk
  | rHoldHit (a : Fin 2)
  | rHoldMiss (a : Fin 2)
  deriving DecidableEq

abbrev PerceivingStreamIdx : Type := (Fin 2 × Bool) ⊕ (Fin 2 × Fin 2)

def perceivingStreamObsOf (hasCue : Bool) : StructuredObs 0 4 :=
  if hasCue then perceivingMinusObs else perceivingPlusObs

def perceivingStreamMember (idx : PerceivingStreamIdx) :
    Member (WireStreamObs perceivingProbeWireInterface) (Fin 2) where
  State := PerceivingStreamState
  start :=
    match idx with
    | .inl _ => .pAsk0
    | .inr _ => .rWait0
  observe := fun s =>
    match s with
    | .pAsk0 => (perceivingPlusObs, ActionMask.all perceivingProbeInterface.maxActions)
    | .pHit1 a | .pMiss1 a => (perceivingMinusObs, singletonMask2 (otherFin2 a))
    | .pHit2 a | .pMiss2 a => (perceivingEmptyObs, singletonMask2 (otherFin2 a))
    | .pWait3 a => (perceivingEmptyObs, singletonMask2 a)
    | .pWait4 a => (perceivingEmptyObs, singletonMask2 (otherFin2 a))
    | .pAsk5 =>
        match idx with
        | .inl (_, hasCue) =>
          (perceivingStreamObsOf hasCue, ActionMask.all perceivingProbeInterface.maxActions)
        | .inr _ => (perceivingEmptyObs, ActionMask.all perceivingProbeInterface.maxActions)
    | .rProbeHit a | .rProbeMiss a | .rHoldHit a | .rHoldMiss a =>
        (perceivingEmptyObs, singletonMask2 a)
    | _ => (perceivingEmptyObs, ActionMask.all perceivingProbeInterface.maxActions)
  reward := fun
    | .pHit1 _ | .pHit2 _ | .pFinalHit | .rProbeHit _ | .rHoldHit _ => 1
    | .pMiss1 _ | .pMiss2 _ | .pFinalMiss | .rProbeMiss _ | .rHoldMiss _ => -1
    | _ => 0
  step :=
    match idx with
    | .inl (t1, hasCue) => fun
        | .pAsk0, a => if a == t1 then .pHit1 a else .pMiss1 a
        | .pHit1 a, _ => .pHit2 a
        | .pMiss1 a, _ => .pMiss2 a
        | .pHit2 a, _ | .pMiss2 a, _ => .pWait3 a
        | .pWait3 a, _ => .pWait4 a
        | .pWait4 _, _ => .pAsk5
        | .pAsk5, a =>
            if a == perceivingGoalAction (t1, hasCue) then .pFinalHit else .pFinalMiss
        | .pFinalHit, _ | .pFinalMiss, _ => .pDone
        | s, _ => s
    | .inr (_, t2) => fun
        | .rWait0, _ => .rWait1
        | .rWait1, _ => .rAsk0
        | .rAsk0, a => if a == t2 then .rProbeHit a else .rProbeMiss a
        | .rProbeHit _, _ | .rProbeMiss _, _ => .rAsk
        | .rAsk, a => if a == t2 then .rHoldHit a else .rHoldMiss a
        | .rHoldHit _, _ | .rHoldMiss _, _ => .rAsk
        | s, _ => s
  goal := fun
    | .pHit1 _ | .pHit2 _ | .pFinalHit | .rProbeHit _ | .rHoldHit _ => true
    | _ => false

def perceivingCounted : List PerceivingStreamIdx :=
  [.inl (f0, false), .inl (f0, true), .inl (f1, false), .inl (f1, true),
   .inr (f0, f0), .inr (f0, f1), .inr (f1, f0), .inr (f1, f1)]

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


private theorem sum_range8 (f : Nat → Rat) :
    ((List.range 8).map f).sum =
      f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + 0))))))) := rfl

theorem p_solves_eq {AgentState : WireInterface → Type}
    (factory : PolyWireFactory AgentState) (idx : PerceivingStreamIdx) (n : Nat) :
    (perceivingStreamTrial factory).solves (perceivingStreamTrial factory).agent idx n =
      ((perceivingStreamMember idx).goal
          ((perceivingStreamMember idx).run (perceivingStreamTrial factory).agent (2 * n)).1 ||
        (perceivingStreamMember idx).goal
          ((perceivingStreamMember idx).run
            (perceivingStreamTrial factory).agent (2 * n + 1)).1) := by
  change (((List.range 2).map (2 * n + ·)).any fun t =>
    (perceivingStreamMember idx).goal
      ((perceivingStreamMember idx).run (perceivingStreamTrial factory).agent t).1) = _
  rw [List.any_map]
  change ((perceivingStreamMember idx).goal
        ((perceivingStreamMember idx).run (perceivingStreamTrial factory).agent (2 * n + 0)).1 ||
      ((perceivingStreamMember idx).goal
        ((perceivingStreamMember idx).run (perceivingStreamTrial factory).agent (2 * n + 1)).1 ||
        false)) = _
  rw [Nat.add_zero, Bool.or_false]

theorem perceivingStreamMember_rewardMatchesGoal (idx : PerceivingStreamIdx)
    (s : PerceivingStreamState) :
    0 < (perceivingStreamMember idx).reward s ↔ (perceivingStreamMember idx).goal s = true := by
  cases s <;> dsimp only [perceivingStreamMember] <;> decide

theorem perceivingStreamMember_reward_ge_neg1 (idx : PerceivingStreamIdx)
    (s : PerceivingStreamState) :
    -(1 : Rat) ≤ (perceivingStreamMember idx).reward s := by
  cases s <;> dsimp only [perceivingStreamMember] <;> decide

theorem perceivingStream_run_shape_inl (idx : Fin 2 × Bool)
    (B : AcornVerif.Intent.WorldInterface.Agent
      (WireStreamObs perceivingProbeWireInterface) (Fin 2)) :
    let M := perceivingStreamMember (.inl idx)
    let a0 := (B.act B.initial
      ((perceivingPlusObs, ActionMask.all perceivingProbeInterface.maxActions), 0)).1
    let a5 := (B.act (M.run B 5).2
      ((perceivingStreamObsOf idx.2, ActionMask.all perceivingProbeInterface.maxActions), 0)).1
    (M.run B 0).1 = .pAsk0 ∧
    (M.run B 1).1 = (if a0 == idx.1 then .pHit1 a0 else .pMiss1 a0) ∧
    (M.run B 2).1 = (if a0 == idx.1 then .pHit2 a0 else .pMiss2 a0) ∧
    (M.run B 3).1 = .pWait3 a0 ∧
    (M.run B 4).1 = .pWait4 a0 ∧
    (M.run B 5).1 = .pAsk5 ∧
    (M.run B 6).1 = (if a5 == perceivingGoalAction idx then .pFinalHit else .pFinalMiss) ∧
    (M.run B 7).1 = .pDone := by
  rcases idx with ⟨t1, hasCue⟩
  intro M a0 a5
  have h0 : (M.run B 0).1 = .pAsk0 := rfl
  have h1 : (M.run B 1).1 = if a0 == t1 then .pHit1 a0 else .pMiss1 a0 := rfl
  have h2 : (M.run B 2).1 = if a0 == t1 then .pHit2 a0 else .pMiss2 a0 := by
    rw [run_succ_fst, h1]; cases a0 == t1 <;> rfl
  have h3 : (M.run B 3).1 = .pWait3 a0 := by
    rw [run_succ_fst, h2]; cases a0 == t1 <;> rfl
  have h4 : (M.run B 4).1 = .pWait4 a0 := by rw [run_succ_fst, h3]; rfl
  have h5 : (M.run B 5).1 = .pAsk5 := by rw [run_succ_fst, h4]; rfl
  have h6 : (M.run B 6).1 =
      if a5 == perceivingGoalAction (t1, hasCue) then .pFinalHit else .pFinalMiss := by
    rw [run_succ_fst, h5]; rfl
  have h7 : (M.run B 7).1 = .pDone := by
    rw [run_succ_fst, h6]; cases a5 == perceivingGoalAction (t1, hasCue) <;> rfl
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩

theorem perceivingStream_run_shape_inr (idx : Fin 2 × Fin 2)
    (B : AcornVerif.Intent.WorldInterface.Agent
      (WireStreamObs perceivingProbeWireInterface) (Fin 2)) :
    let M := perceivingStreamMember (.inr idx)
    let obsE : WireStreamObs perceivingProbeWireInterface :=
      (perceivingEmptyObs, ActionMask.all perceivingProbeInterface.maxActions)
    let a2 := (B.act (M.run B 2).2 (obsE, 0)).1
    let a4 := (B.act (M.run B 4).2 (obsE, 0)).1
    let a6 := (B.act (M.run B 6).2 (obsE, 0)).1
    (M.run B 0).1 = .rWait0 ∧
    (M.run B 1).1 = .rWait1 ∧
    (M.run B 2).1 = .rAsk0 ∧
    (M.run B 3).1 = (if a2 == idx.2 then .rProbeHit a2 else .rProbeMiss a2) ∧
    (M.run B 4).1 = .rAsk ∧
    (M.run B 5).1 = (if a4 == idx.2 then .rHoldHit a4 else .rHoldMiss a4) ∧
    (M.run B 6).1 = .rAsk ∧
    (M.run B 7).1 = (if a6 == idx.2 then .rHoldHit a6 else .rHoldMiss a6) := by
  rcases idx with ⟨t1, t2⟩
  intro M obsE a2 a4 a6
  have h0 : (M.run B 0).1 = .rWait0 := rfl
  have h1 : (M.run B 1).1 = .rWait1 := rfl
  have h2 : (M.run B 2).1 = .rAsk0 := rfl
  have h3 : (M.run B 3).1 = if a2 == t2 then .rProbeHit a2 else .rProbeMiss a2 := by
    rw [run_succ_fst, h2]; rfl
  have h4 : (M.run B 4).1 = .rAsk := by
    rw [run_succ_fst, h3]; cases a2 == t2 <;> rfl
  have h5 : (M.run B 5).1 = if a4 == t2 then .rHoldHit a4 else .rHoldMiss a4 := by
    rw [run_succ_fst, h4]; rfl
  have h6 : (M.run B 6).1 = .rAsk := by
    rw [run_succ_fst, h5]; cases a4 == t2 <;> rfl
  have h7 : (M.run B 7).1 = if a6 == t2 then .rHoldHit a6 else .rHoldMiss a6 := by
    rw [run_succ_fst, h6]; rfl
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩

private theorem perceivingStream_earned_inl (idx : Fin 2 × Bool)
    (B : AcornVerif.Intent.WorldInterface.Agent
      (WireStreamObs perceivingProbeWireInterface) (Fin 2)) :
    let M := perceivingStreamMember (.inl idx)
    let a0 := (B.act B.initial
      ((perceivingPlusObs, ActionMask.all perceivingProbeInterface.maxActions), 0)).1
    let a5 := (B.act (M.run B 5).2
      ((perceivingStreamObsOf idx.2, ActionMask.all perceivingProbeInterface.maxActions), 0)).1
    ((List.range 8).map fun t => M.reward (M.run B t).1).sum =
      (if a0 == idx.1 then (1 : Rat) else -1) + (if a0 == idx.1 then (1 : Rat) else -1) +
        (if a5 == perceivingGoalAction idx then (1 : Rat) else -1) := by
  intro M a0 a5
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := perceivingStream_run_shape_inl idx B
  rw [sum_range8, h0, h1, h2, h3, h4, h5, h6, h7]
  have hR1 : M.reward (if a0 == idx.1 then .pHit1 a0 else .pMiss1 a0) =
      if a0 == idx.1 then (1 : Rat) else -1 := by cases a0 == idx.1 <;> rfl
  have hR2 : M.reward (if a0 == idx.1 then .pHit2 a0 else .pMiss2 a0) =
      if a0 == idx.1 then (1 : Rat) else -1 := by cases a0 == idx.1 <;> rfl
  have hR6 : M.reward (if a5 == perceivingGoalAction idx then .pFinalHit else .pFinalMiss) =
      if a5 == perceivingGoalAction idx then (1 : Rat) else -1 := by
    cases a5 == perceivingGoalAction idx <;> rfl
  change 0 + (M.reward (if a0 == idx.1 then .pHit1 a0 else .pMiss1 a0) +
    (M.reward (if a0 == idx.1 then .pHit2 a0 else .pMiss2 a0) +
      (0 + (0 + (0 +
        (M.reward (if a5 == perceivingGoalAction idx then .pFinalHit else .pFinalMiss) +
        (0 + 0))))))) = _
  rw [hR1, hR2, hR6]; ring

private theorem perceivingStream_earned_inr (idx : Fin 2 × Fin 2)
    (B : AcornVerif.Intent.WorldInterface.Agent
      (WireStreamObs perceivingProbeWireInterface) (Fin 2)) :
    let M := perceivingStreamMember (.inr idx)
    let obsE : WireStreamObs perceivingProbeWireInterface :=
      (perceivingEmptyObs, ActionMask.all perceivingProbeInterface.maxActions)
    let a2 := (B.act (M.run B 2).2 (obsE, 0)).1
    let a4 := (B.act (M.run B 4).2 (obsE, 0)).1
    let a6 := (B.act (M.run B 6).2 (obsE, 0)).1
    ((List.range 8).map fun t => M.reward (M.run B t).1).sum =
      (if a2 == idx.2 then (1 : Rat) else -1) +
        (if a4 == idx.2 then (1 : Rat) else -1) +
        (if a6 == idx.2 then (1 : Rat) else -1) := by
  intro M obsE a2 a4 a6
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := perceivingStream_run_shape_inr idx B
  rw [sum_range8, h0, h1, h2, h3, h4, h5, h6, h7]
  have hR3 : M.reward (if a2 == idx.2 then .rProbeHit a2 else .rProbeMiss a2) =
      if a2 == idx.2 then (1 : Rat) else -1 := by cases a2 == idx.2 <;> rfl
  have hR5 : M.reward (if a4 == idx.2 then .rHoldHit a4 else .rHoldMiss a4) =
      if a4 == idx.2 then (1 : Rat) else -1 := by cases a4 == idx.2 <;> rfl
  have hR7 : M.reward (if a6 == idx.2 then .rHoldHit a6 else .rHoldMiss a6) =
      if a6 == idx.2 then (1 : Rat) else -1 := by cases a6 == idx.2 <;> rfl
  change 0 + (0 + (0 + (M.reward (if a2 == idx.2 then .rProbeHit a2 else .rProbeMiss a2) +
    (0 + (M.reward (if a4 == idx.2 then .rHoldHit a4 else .rHoldMiss a4) +
      (0 + (M.reward (if a6 == idx.2 then .rHoldHit a6 else .rHoldMiss a6) + 0))))))) = _
  rw [hR3, hR5, hR7]; ring

private theorem perceivingStream_inr_pre3 (idx1 idx2 : Fin 2 × Fin 2)
    (B : AcornVerif.Intent.WorldInterface.Agent
      (WireStreamObs perceivingProbeWireInterface) (Fin 2)) :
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

theorem perceivingStream_total_formula {AgentState : WireInterface → Type}
    (factory : PolyWireFactory AgentState)
    (B : AcornVerif.Intent.WorldInterface.Agent
      (WireStreamObs perceivingProbeWireInterface) (Fin 2)) :
    let obsE : WireStreamObs perceivingProbeWireInterface :=
      (perceivingEmptyObs, ActionMask.all perceivingProbeInterface.maxActions)
    let actL (t1 : Fin 2) (hc : Bool) :=
      (B.act ((perceivingStreamMember (.inl (t1, hc))).run B 5).2
        ((perceivingStreamObsOf hc, ActionMask.all perceivingProbeInterface.maxActions), 0)).1
    let actR (i : Fin 2 × Fin 2) (t : Nat) :=
      (B.act ((perceivingStreamMember (.inr i)).run B t).2 (obsE, 0)).1
    let f1r (x y : Fin 2) : Rat := if x == y then 1 else -1
    (perceivingStreamTrial factory).totalStreamReward B =
      ((f1r (actL f0 false) (perceivingGoalAction (f0, false)) +
        f1r (actL f1 false) (perceivingGoalAction (f1, false))) +
       (f1r (actL f0 true) (perceivingGoalAction (f0, true)) +
        f1r (actL f1 true) (perceivingGoalAction (f1, true)))) +
      (((f1r (actR (f0, f0) 4) f0 + f1r (actR (f0, f1) 4) f1) +
        (f1r (actR (f1, f0) 4) f0 + f1r (actR (f1, f1) 4) f1)) +
       ((f1r (actR (f0, f0) 6) f0 + f1r (actR (f0, f1) 6) f1) +
        (f1r (actR (f1, f0) 6) f0 + f1r (actR (f1, f1) 6) f1))) := by
  intro obsE actL actR f1r
  unfold StreamTrial.totalStreamReward StreamTrial.streamEarned StreamTrial.horizonSteps
    StreamTrial.stateAt
  simp only [perceivingStreamTrial, perceivingCounted, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero]
  rw [perceivingStream_earned_inl (f0, false) B, perceivingStream_earned_inl (f0, true) B,
    perceivingStream_earned_inl (f1, false) B, perceivingStream_earned_inl (f1, true) B,
    perceivingStream_earned_inr (f0, f0) B, perceivingStream_earned_inr (f0, f1) B,
    perceivingStream_earned_inr (f1, f0) B, perceivingStream_earned_inr (f1, f1) B]
  let a0 := (B.act B.initial
    ((perceivingPlusObs, ActionMask.all perceivingProbeInterface.maxActions), 0)).1
  have hA0Zero : f1r a0 f0 + f1r a0 f1 = 0 := fin2_pair_sum_zero 1 a0
  have hPre01 := (perceivingStream_inr_pre3 (f0, f0) (f0, f1) B).1
  have hPre10 := (perceivingStream_inr_pre3 (f0, f0) (f1, f0) B).1
  have hPre11 := (perceivingStream_inr_pre3 (f0, f0) (f1, f1) B).1
  have hR2Eq01 : actR (f0, f1) 2 = actR (f0, f0) 2 := congrArg (fun m => (B.act m (obsE, 0)).1)
    hPre01.symm
  have hR2Eq10 : actR (f1, f0) 2 = actR (f0, f0) 2 := congrArg (fun m => (B.act m (obsE, 0)).1)
    hPre10.symm
  have hR2Eq11 : actR (f1, f1) 2 = actR (f0, f0) 2 := congrArg (fun m => (B.act m (obsE, 0)).1)
    hPre11.symm
  have hA2Zero : f1r (actR (f0, f0) 2) f0 + f1r (actR (f0, f0) 2) f1 = 0 :=
    fin2_pair_sum_zero 1 (actR (f0, f0) 2)
  change ((f1r a0 f0 + f1r a0 f0 + f1r (actL f0 false) (perceivingGoalAction (f0, false))) +
    ((f1r a0 f0 + f1r a0 f0 + f1r (actL f0 true) (perceivingGoalAction (f0, true))) +
    ((f1r a0 f1 + f1r a0 f1 + f1r (actL f1 false) (perceivingGoalAction (f1, false))) +
    ((f1r a0 f1 + f1r a0 f1 + f1r (actL f1 true) (perceivingGoalAction (f1, true))) +
    ((f1r (actR (f0, f0) 2) f0 + f1r (actR (f0, f0) 4) f0 + f1r (actR (f0, f0) 6) f0) +
    ((f1r (actR (f0, f1) 2) f1 + f1r (actR (f0, f1) 4) f1 + f1r (actR (f0, f1) 6) f1) +
    ((f1r (actR (f1, f0) 2) f0 + f1r (actR (f1, f0) 4) f0 + f1r (actR (f1, f0) 6) f0) +
     (f1r (actR (f1, f1) 2) f1 + f1r (actR (f1, f1) 4) f1 + f1r (actR (f1, f1) 6) f1)))))))) = _
  rw [hR2Eq01, hR2Eq10, hR2Eq11]
  linarith [hA0Zero, hA2Zero]

private theorem f1r_le_one (x y : Fin 2) : (if x == y then (1 : Rat) else -1) ≤ 1 := by
  cases x == y <;> decide

theorem perceivingStream_keepsNothing_total {AgentState : WireInterface → Type}
    (factory : PolyWireFactory AgentState)
    (B : AcornVerif.Intent.WorldInterface.Agent
      (WireStreamObs perceivingProbeWireInterface) (Fin 2))
    (hB : KeepsNothing B) :
    (perceivingStreamTrial factory).totalStreamReward B = 0 := by
  rw [perceivingStream_total_formula factory B]
  dsimp only
  have hLF : ((perceivingStreamMember (.inl (f0, false))).run B 5).2 =
      ((perceivingStreamMember (.inl (f1, false))).run B 5).2 :=
    keepsNothing_memory_eq _ _ B hB 5
  have hLT : ((perceivingStreamMember (.inl (f0, true))).run B 5).2 =
      ((perceivingStreamMember (.inl (f1, true))).run B 5).2 :=
    keepsNothing_memory_eq _ _ B hB 5
  have hR4_0 : ((perceivingStreamMember (.inr (f0, f0))).run B 4).2 =
      ((perceivingStreamMember (.inr (f0, f1))).run B 4).2 :=
    keepsNothing_memory_eq _ _ B hB 4
  have hR4_1 : ((perceivingStreamMember (.inr (f1, f0))).run B 4).2 =
      ((perceivingStreamMember (.inr (f1, f1))).run B 4).2 :=
    keepsNothing_memory_eq _ _ B hB 4
  have hR6_0 : ((perceivingStreamMember (.inr (f0, f0))).run B 6).2 =
      ((perceivingStreamMember (.inr (f0, f1))).run B 6).2 :=
    keepsNothing_memory_eq _ _ B hB 6
  have hR6_1 : ((perceivingStreamMember (.inr (f1, f0))).run B 6).2 =
      ((perceivingStreamMember (.inr (f1, f1))).run B 6).2 :=
    keepsNothing_memory_eq _ _ B hB 6
  rw [← hLF, ← hLT, ← hR4_0, ← hR4_1, ← hR6_0, ← hR6_1]
  have hGF0 : perceivingGoalAction (f0, false) = f0 := rfl
  have hGF1 : perceivingGoalAction (f1, false) = f1 := rfl
  have hGT0 : perceivingGoalAction (f0, true) = f1 := rfl
  have hGT1 : perceivingGoalAction (f1, true) = f0 := rfl
  rw [hGF0, hGF1, hGT0, hGT1,
    fin2_pair_sum_zero 1, fin2_pair_sum_zero 1,
    fin2_pair_sum_zero 1, fin2_pair_sum_zero 1, fin2_pair_sum_zero 1]
  have hSwap : ∀ x : Fin 2,
      (if x == f1 then (1 : Rat) else -1) + (if x == f0 then (1 : Rat) else -1) = 0 := fun x => by
    rw [add_comm]; exact fin2_pair_sum_zero 1 x
  rw [hSwap]
  ring

theorem perceivingStream_rewardDriven_total_le {AgentState : WireInterface → Type}
    (factory : PolyWireFactory AgentState)
    (B : AcornVerif.Intent.WorldInterface.Agent
      (WireStreamObs perceivingProbeWireInterface) (Fin 2))
    (hRD : RewardDriven B) :
    (perceivingStreamTrial factory).totalStreamReward B ≤ 8 := by
  have hRewEq : ∀ (t1 : Fin 2) (u : Nat), u ≤ 5 →
      (perceivingStreamMember (.inl (t1, false))).reward
          ((perceivingStreamMember (.inl (t1, false))).run B u).1 =
        (perceivingStreamMember (.inl (t1, true))).reward
          ((perceivingStreamMember (.inl (t1, true))).run B u).1 := by
    intro t1 u hu
    obtain ⟨h0F, h1F, h2F, h3F, h4F, h5F, _, _⟩ := perceivingStream_run_shape_inl (t1, false) B
    obtain ⟨h0T, h1T, h2T, h3T, h4T, h5T, _, _⟩ := perceivingStream_run_shape_inl (t1, true) B
    match u, hu with
    | 0, _ => rw [h0F, h0T]; rfl
    | 1, _ => rw [h1F, h1T]; rfl
    | 2, _ => rw [h2F, h2T]; rfl
    | 3, _ => rw [h3F, h3T]; rfl
    | 4, _ => rw [h4F, h4T]; rfl
    | 5, _ => rw [h5F, h5T]; rfl
  have hAct5Eq : ∀ t1 : Fin 2,
      (B.act ((perceivingStreamMember (.inl (t1, false))).run B 5).2
        ((perceivingStreamObsOf false,
          ActionMask.all perceivingProbeInterface.maxActions), 0)).1 =
      (B.act ((perceivingStreamMember (.inl (t1, true))).run B 5).2
        ((perceivingStreamObsOf true,
          ActionMask.all perceivingProbeInterface.maxActions), 0)).1 := by
    intro t1
    have hO5F : ((perceivingStreamMember (.inl (t1, false))).observe
        ((perceivingStreamMember (.inl (t1, false))).run B 5).1,
        (perceivingStreamMember (.inl (t1, false))).reward
        ((perceivingStreamMember (.inl (t1, false))).run B 5).1) =
        ((perceivingStreamObsOf false,
          ActionMask.all perceivingProbeInterface.maxActions), 0) := by
      rw [(perceivingStream_run_shape_inl (t1, false) B).2.2.2.2.2.1]; rfl
    have hO5T : ((perceivingStreamMember (.inl (t1, true))).observe
        ((perceivingStreamMember (.inl (t1, true))).run B 5).1,
        (perceivingStreamMember (.inl (t1, true))).reward
        ((perceivingStreamMember (.inl (t1, true))).run B 5).1) =
        ((perceivingStreamObsOf true,
          ActionMask.all perceivingProbeInterface.maxActions), 0) := by
      rw [(perceivingStream_run_shape_inl (t1, true) B).2.2.2.2.2.1]; rfl
    have hEqF := congrArg (fun g =>
      (B.act ((perceivingStreamMember (.inl (t1, false))).run B 5).2 g).1) hO5F.symm
    have hEqT := congrArg (fun g =>
      (B.act ((perceivingStreamMember (.inl (t1, true))).run B 5).2 g).1) hO5T.symm
    have hResp : (B.act ((perceivingStreamMember (.inl (t1, false))).run B 5).2
        ((perceivingStreamMember (.inl (t1, false))).observe
          ((perceivingStreamMember (.inl (t1, false))).run B 5).1,
        (perceivingStreamMember (.inl (t1, false))).reward
          ((perceivingStreamMember (.inl (t1, false))).run B 5).1)).1 =
      (B.act ((perceivingStreamMember (.inl (t1, true))).run B 5).2
        ((perceivingStreamMember (.inl (t1, true))).observe
          ((perceivingStreamMember (.inl (t1, true))).run B 5).1,
        (perceivingStreamMember (.inl (t1, true))).reward
          ((perceivingStreamMember (.inl (t1, true))).run B 5).1)).1 := by
      rw [member_action_eq_response, member_action_eq_response]
      exact hRD _ _ 5 (fun u hu => hRewEq t1 u hu)
    exact hEqF.trans (hResp.trans hEqT.symm)
  rw [perceivingStream_total_formula factory B]
  dsimp only
  rw [← hAct5Eq f0, ← hAct5Eq f1]
  have hG0 : (if (B.act ((perceivingStreamMember (.inl (f0, false))).run B 5).2
        ((perceivingStreamObsOf false, ActionMask.all perceivingProbeInterface.maxActions), 0)).1 ==
        perceivingGoalAction (f0, false) then (1 : Rat) else -1) +
      (if (B.act ((perceivingStreamMember (.inl (f0, false))).run B 5).2
        ((perceivingStreamObsOf false, ActionMask.all perceivingProbeInterface.maxActions), 0)).1 ==
        perceivingGoalAction (f0, true) then (1 : Rat) else -1) = 0 :=
    fin2_pair_sum_zero 1 _
  have hG1 : (if (B.act ((perceivingStreamMember (.inl (f1, false))).run B 5).2
        ((perceivingStreamObsOf false, ActionMask.all perceivingProbeInterface.maxActions), 0)).1 ==
        perceivingGoalAction (f1, false) then (1 : Rat) else -1) +
      (if (B.act ((perceivingStreamMember (.inl (f1, false))).run B 5).2
        ((perceivingStreamObsOf false, ActionMask.all perceivingProbeInterface.maxActions), 0)).1 ==
        perceivingGoalAction (f1, true) then (1 : Rat) else -1) = 0 := by
    rw [add_comm]; exact fin2_pair_sum_zero 1 _
  linarith [hG0, hG1,
    f1r_le_one (B.act ((perceivingStreamMember (.inr (f0, f0))).run B 4).2
      ((perceivingEmptyObs, ActionMask.all perceivingProbeInterface.maxActions), 0)).1 f0,
    f1r_le_one (B.act ((perceivingStreamMember (.inr (f0, f1))).run B 4).2
      ((perceivingEmptyObs, ActionMask.all perceivingProbeInterface.maxActions), 0)).1 f1,
    f1r_le_one (B.act ((perceivingStreamMember (.inr (f1, f0))).run B 4).2
      ((perceivingEmptyObs, ActionMask.all perceivingProbeInterface.maxActions), 0)).1 f0,
    f1r_le_one (B.act ((perceivingStreamMember (.inr (f1, f1))).run B 4).2
      ((perceivingEmptyObs, ActionMask.all perceivingProbeInterface.maxActions), 0)).1 f1,
    f1r_le_one (B.act ((perceivingStreamMember (.inr (f0, f0))).run B 6).2
      ((perceivingEmptyObs, ActionMask.all perceivingProbeInterface.maxActions), 0)).1 f0,
    f1r_le_one (B.act ((perceivingStreamMember (.inr (f0, f1))).run B 6).2
      ((perceivingEmptyObs, ActionMask.all perceivingProbeInterface.maxActions), 0)).1 f1,
    f1r_le_one (B.act ((perceivingStreamMember (.inr (f1, f0))).run B 6).2
      ((perceivingEmptyObs, ActionMask.all perceivingProbeInterface.maxActions), 0)).1 f0,
    f1r_le_one (B.act ((perceivingStreamMember (.inr (f1, f1))).run B 6).2
      ((perceivingEmptyObs, ActionMask.all perceivingProbeInterface.maxActions), 0)).1 f1]

private theorem freezes3_inr_mem_eq {AgentState : WireInterface → Type}
    (factory : PolyWireFactory AgentState)
    (B : AcornVerif.Intent.WorldInterface.Agent
      (WireStreamObs perceivingProbeWireInterface) (Fin 2))
    (hF : FreezesOnTrial (perceivingStreamTrial factory) B 3) (t1 : Fin 2) :
    ((perceivingStreamMember (.inr (t1, f0))).run B 4).2 =
      ((perceivingStreamMember (.inr (t1, f1))).run B 4).2 ∧
    ((perceivingStreamMember (.inr (t1, f0))).run B 6).2 =
      ((perceivingStreamMember (.inr (t1, f1))).run B 6).2 := by
  have hIn : Sum.inr (t1, f0) ∈ perceivingCounted := by
    rcases fin2_cases t1 with rfl | rfl <;> decide
  obtain ⟨adv, hAdv⟩ := hF (.inr (t1, f0)) hIn
  have hM3 : ((perceivingStreamMember (.inr (t1, f1))).run B 3).2 =
      ((perceivingStreamMember (.inr (t1, f0))).run B 3).2 :=
    (perceivingStream_inr_pre3 (t1, f0) (t1, f1) B).2.symm
  have hStep : ∀ (M : Member (WireStreamObs perceivingProbeWireInterface) (Fin 2)),
      (M.run B 3).2 = ((perceivingStreamMember (.inr (t1, f0))).run B 3).2 →
      (M.run B 4).2 = adv ((perceivingStreamMember (.inr (t1, f0))).run B 3).2 ∧
      (M.run B 6).2 =
        adv (adv (adv ((perceivingStreamMember (.inr (t1, f0))).run B 3).2)) := by
    intro M hEq3
    have h4 : (M.run B 4).2 = adv ((perceivingStreamMember (.inr (t1, f0))).run B 3).2 := by
      rw [run_succ_snd, hEq3]; exact hAdv 0 _
    have h5 : (M.run B 5).2 = adv (adv ((perceivingStreamMember (.inr (t1, f0))).run B 3).2) := by
      rw [run_succ_snd, h4]; exact hAdv 1 _
    have h6 : (M.run B 6).2 =
        adv (adv (adv ((perceivingStreamMember (.inr (t1, f0))).run B 3).2)) := by
      rw [run_succ_snd, h5]; exact hAdv 2 _
    exact ⟨h4, h6⟩
  have hA := hStep (perceivingStreamMember (.inr (t1, f0))) rfl
  have hB := hStep (perceivingStreamMember (.inr (t1, f1))) hM3
  exact ⟨hA.1.trans hB.1.symm, hA.2.trans hB.2.symm⟩

theorem perceivingStream_freezes3_total_le {AgentState : WireInterface → Type}
    (factory : PolyWireFactory AgentState)
    (B : AcornVerif.Intent.WorldInterface.Agent
      (WireStreamObs perceivingProbeWireInterface) (Fin 2))
    (hF : FreezesOnTrial (perceivingStreamTrial factory) B 3) :
    (perceivingStreamTrial factory).totalStreamReward B ≤ 4 := by
  rw [perceivingStream_total_formula factory B]
  dsimp only
  have h0 := freezes3_inr_mem_eq factory B hF f0
  have h1 := freezes3_inr_mem_eq factory B hF f1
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

private theorem v2_perc_stream_cslu_equiv (idx : PerceivingStreamIdx) :
    ∀ t : Nat, t ≤ Acorn.Or3.or3MinEvalSeen →
      let M := perceivingStreamMember idx
      let av : AcornVerif.Intent.WorldInterface.Agent
          (WireStreamObs perceivingProbeWireInterface) (Fin 2) :=
        wireFactoryStreamAgent v2WireFactory perceivingProbeWireInterface rfl 0
      let ar : AcornVerif.Intent.WorldInterface.Agent
          (WireStreamObs perceivingProbeWireInterface) (Fin 2) :=
        wireFactoryStreamAgent Acorn.Cslu.csluWireFactory perceivingProbeWireInterface rfl 0
      (M.run av t).1 = (M.run ar t).1 ∧
      Acorn.Cslu.CsluStateEquiv perceivingProbeWireInterface
        ((M.run av t).2.cslu.toState perceivingProbeWireInterface) (M.run ar t).2 ∧
      (M.run av t).2.or2.val.base.stepIdx.toNat = t ∧
      (M.run av t).2.or3.val.fifo.stepIdx.toNat = t
  | 0, _ =>
    ⟨rfl, v2WireInit_cslu_equiv perceivingProbeWireInterface 0,
      congrArg UInt64.toNat (v2WireInit_or2_stepIdx perceivingProbeWireInterface 0),
      congrArg UInt64.toNat (v2WireInit_or3_stepIdx perceivingProbeWireInterface 0)⟩
  | t + 1, hLe => by
    have ih := v2_perc_stream_cslu_equiv idx t (Nat.le_of_succ_le hLe)
    dsimp only at ih ⊢
    let M := perceivingStreamMember idx
    let av : AcornVerif.Intent.WorldInterface.Agent
        (WireStreamObs perceivingProbeWireInterface) (Fin 2) :=
      wireFactoryStreamAgent v2WireFactory perceivingProbeWireInterface rfl 0
    let ar : AcornVerif.Intent.WorldInterface.Agent
        (WireStreamObs perceivingProbeWireInterface) (Fin 2) :=
      wireFactoryStreamAgent Acorn.Cslu.csluWireFactory perceivingProbeWireInterface rfl 0
    let st := (M.run ar t).1
    let g := (M.observe st, M.reward st)
    let p : PolyPercept perceivingProbeWireInterface.iface :=
      ⟨g.1.1, g.1.2, ratToReward32 g.2, Vector.replicate 0 Binary32.zero⟩
    have hActV : av.act (M.run av t).2 g =
        v2WireFactory.step perceivingProbeWireInterface (M.run av t).2 p :=
      wireFactoryPolyAgent_act_eq v2WireFactory perceivingProbeWireInterface 0
        (v2WireFactory_legal perceivingProbeWireInterface) (M.run av t).2 p
    have hActR : ar.act (M.run ar t).2 g =
        Acorn.Cslu.csluWireFactory.step perceivingProbeWireInterface (M.run ar t).2 p :=
      wireFactoryPolyAgent_act_eq Acorn.Cslu.csluWireFactory perceivingProbeWireInterface 0
        (Acorn.Cslu.csluWireFactory_legal perceivingProbeWireInterface) (M.run ar t).2 p
    have h2Lt : (M.run av t).2.or2.val.base.stepIdx.toNat < Acorn.Or2.minEvalSeen := by
      rw [ih.2.2.1]; change t < Acorn.Or3.or3MinEvalSeen; omega
    have h3Lt : (M.run av t).2.or3.val.fifo.stepIdx.toNat < Acorn.Or3.or3MinEvalSeen := by
      rw [ih.2.2.2]; omega
    have hStep := v2WireStep_cslu_equiv_lt16 perceivingProbeWireInterface
      (M.run av t).2 (M.run ar t).2 p ih.2.1 h2Lt h3Lt
    have hSndV : (M.run av (t + 1)).2 =
        (v2WireFactory.step perceivingProbeWireInterface (M.run av t).2 p).2 := by
      rw [run_succ_snd M av t, ih.1]
      change (av.act (M.run av t).2 g).2 = _
      rw [hActV]
    have hSndR : (M.run ar (t + 1)).2 =
        (Acorn.Cslu.csluWireFactory.step perceivingProbeWireInterface (M.run ar t).2 p).2 := by
      rw [run_succ_snd M ar t]
      change (ar.act (M.run ar t).2 g).2 = _
      rw [hActR]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [run_succ_fst M av t, run_succ_fst M ar t, ih.1]
      change M.step st (av.act (M.run av t).2 g).1 = M.step st (ar.act (M.run ar t).2 g).1
      rw [hActV, hActR, hStep.1]
    · rw [hSndV, hSndR]; exact hStep.2.1
    · rw [hSndV, hStep.2.2.1, ih.2.2.1]
    · rw [hSndV, hStep.2.2.2, ih.2.2.2]

theorem v2_perc_stream_act_eq_cslu (idx : PerceivingStreamIdx) (t : Nat)
    (ht : t < Acorn.Or3.or3MinEvalSeen)
    (g : WireStreamObs perceivingProbeWireInterface × Rat) :
    let M := perceivingStreamMember idx
    let av : AcornVerif.Intent.WorldInterface.Agent
        (WireStreamObs perceivingProbeWireInterface) (Fin 2) :=
      wireFactoryStreamAgent v2WireFactory perceivingProbeWireInterface rfl 0
    let ar : AcornVerif.Intent.WorldInterface.Agent
        (WireStreamObs perceivingProbeWireInterface) (Fin 2) :=
      wireFactoryStreamAgent Acorn.Cslu.csluWireFactory perceivingProbeWireInterface rfl 0
    (av.act (M.run av t).2 g).1 = (ar.act (M.run ar t).2 g).1 := by
  dsimp only
  let M := perceivingStreamMember idx
  let av : AcornVerif.Intent.WorldInterface.Agent
      (WireStreamObs perceivingProbeWireInterface) (Fin 2) :=
    wireFactoryStreamAgent v2WireFactory perceivingProbeWireInterface rfl 0
  let ar : AcornVerif.Intent.WorldInterface.Agent
      (WireStreamObs perceivingProbeWireInterface) (Fin 2) :=
    wireFactoryStreamAgent Acorn.Cslu.csluWireFactory perceivingProbeWireInterface rfl 0
  let p : PolyPercept perceivingProbeWireInterface.iface :=
    ⟨g.1.1, g.1.2, ratToReward32 g.2, Vector.replicate 0 Binary32.zero⟩
  have hActV : av.act (M.run av t).2 g =
      v2WireFactory.step perceivingProbeWireInterface (M.run av t).2 p :=
    wireFactoryPolyAgent_act_eq v2WireFactory perceivingProbeWireInterface 0
      (v2WireFactory_legal perceivingProbeWireInterface) (M.run av t).2 p
  have hActR : ar.act (M.run ar t).2 g =
      Acorn.Cslu.csluWireFactory.step perceivingProbeWireInterface (M.run ar t).2 p :=
    wireFactoryPolyAgent_act_eq Acorn.Cslu.csluWireFactory perceivingProbeWireInterface 0
      (Acorn.Cslu.csluWireFactory_legal perceivingProbeWireInterface) (M.run ar t).2 p
  have hEq := v2_perc_stream_cslu_equiv idx t (Nat.le_of_lt ht)
  rw [hActV, hActR]
  exact (v2WireStep_cslu_equiv_lt16 perceivingProbeWireInterface
    (M.run av t).2 (M.run ar t).2 p hEq.2.1
    (by rw [hEq.2.2.1]; exact ht) (by rw [hEq.2.2.2]; exact ht)).1

abbrev percCsluAgent :
    AcornVerif.Intent.WorldInterface.Agent (WireStreamObs perceivingProbeWireInterface) (Fin 2) :=
  wireFactoryStreamAgent Acorn.Cslu.csluWireFactory perceivingProbeWireInterface rfl 0

theorem cslu_perc_stream_act_eq (m : Acorn.Cslu.CsluState percW)
    (obs : StructuredObs 0 4) (mask : ActionMask perceivingProbeInterface.maxActions) (r : Rat) :
    percCsluAgent.act m ((obs, mask), r) =
      Acorn.Cslu.csluWireFactory.step percW m (percPercept obs mask (ratToReward32 r)) :=
  wireFactoryPolyAgent_act_eq Acorn.Cslu.csluWireFactory percW 0
    (Acorn.Cslu.csluWireFactory_legal percW) m (percPercept obs mask (ratToReward32 r))

theorem cslu_perc_stream_act_snd_eq (m : Acorn.Cslu.CsluState percW)
    (obs : StructuredObs 0 4) (mask : ActionMask perceivingProbeInterface.maxActions)
    (r : Rat) (r32 : Binary32) (a : Fin 2) (m' : Acorn.Cslu.CsluState percW)
    (hR : ratToReward32 r = r32)
    (hStep : Acorn.Cslu.csluWireFactory.step percW m (percPercept obs mask r32) = (a, m')) :
    (percCsluAgent.act m ((obs, mask), r)).2 = m' := by
  have h := congrArg Prod.snd (cslu_perc_stream_act_eq m obs mask r)
  rw [hR, hStep] at h; exact h

theorem cslu_perc_stream_act_fst_eq (m : Acorn.Cslu.CsluState percW)
    (obs : StructuredObs 0 4) (mask : ActionMask perceivingProbeInterface.maxActions)
    (r : Rat) (r32 : Binary32) (a : Fin 2) (m' : Acorn.Cslu.CsluState percW)
    (hR : ratToReward32 r = r32)
    (hStep : Acorn.Cslu.csluWireFactory.step percW m (percPercept obs mask r32) = (a, m')) :
    (percCsluAgent.act m ((obs, mask), r)).1 = a := by
  have h := congrArg Prod.fst (cslu_perc_stream_act_eq m obs mask r)
  rw [hR, hStep] at h; exact h

theorem v2WireFactory_perceivingStream_inr_a4_a6 (t1 t2 : Fin 2) :
    let A : AcornVerif.Intent.WorldInterface.Agent
        (WireStreamObs perceivingProbeWireInterface) (Fin 2) :=
      wireFactoryStreamAgent v2WireFactory perceivingProbeWireInterface rfl 0
    let obsE : WireStreamObs perceivingProbeWireInterface :=
      (perceivingEmptyObs, ActionMask.all perceivingProbeInterface.maxActions)
    (A.act ((perceivingStreamMember (.inr (t1, t2))).run A 4).2 (obsE, 0)).1 = t2 ∧
    (A.act ((perceivingStreamMember (.inr (t1, t2))).run A 6).2 (obsE, 0)).1 = t2 := by
  dsimp only
  rw [v2_perc_stream_act_eq_cslu (.inr (t1, t2)) 4 (by decide),
    v2_perc_stream_act_eq_cslu (.inr (t1, t2)) 6 (by decide)]
  let M := perceivingStreamMember (.inr (t1, t2))
  let maskAll := ActionMask.all perceivingProbeInterface.maxActions
  let pE : PolyPercept percW.iface := percPercept perceivingEmptyObs maskAll Binary32.zero
  have hC := csluWireFactory_percStream_inr_steps t2
  dsimp only at hC
  obtain ⟨r0, hR0⟩ : ∃ r : Acorn.Cslu.CsluState percW,
      Acorn.Cslu.csluWireFactory.init percW 0 = r := ⟨_, rfl⟩
  obtain ⟨a0, r1, hOut0⟩ : ∃ (a : Fin 2) (r : Acorn.Cslu.CsluState percW),
      Acorn.Cslu.csluWireFactory.step percW r0 pE = (a, r) := ⟨_, _, rfl⟩
  obtain ⟨a1, r2, hOut1⟩ : ∃ (a : Fin 2) (r : Acorn.Cslu.CsluState percW),
      Acorn.Cslu.csluWireFactory.step percW r1 pE = (a, r) := ⟨_, _, rfl⟩
  obtain ⟨a2, r3, hOut2⟩ : ∃ (a : Fin 2) (r : Acorn.Cslu.CsluState percW),
      Acorn.Cslu.csluWireFactory.step percW r2 pE = (a, r) := ⟨_, _, rfl⟩
  let rew3 : Binary32 := if (a2 == t2) then Binary32.one else Binary32.one.negate
  let p3 : PolyPercept percW.iface := percPercept perceivingEmptyObs (singletonMask2 a2) rew3
  obtain ⟨a3, r4, hOut3⟩ : ∃ (a : Fin 2) (r : Acorn.Cslu.CsluState percW),
      Acorn.Cslu.csluWireFactory.step percW r3 p3 = (a, r) := ⟨_, _, rfl⟩
  obtain ⟨a4, r5, hOut4⟩ : ∃ (a : Fin 2) (r : Acorn.Cslu.CsluState percW),
      Acorn.Cslu.csluWireFactory.step percW r4 pE = (a, r) := ⟨_, _, rfl⟩
  let p5 : PolyPercept percW.iface :=
    percPercept perceivingEmptyObs (singletonMask2 t2) Binary32.one
  obtain ⟨a5, r6, hOut5⟩ : ∃ (a : Fin 2) (r : Acorn.Cslu.CsluState percW),
      Acorn.Cslu.csluWireFactory.step percW r5 p5 = (a, r) := ⟨_, _, rfl⟩
  rw [hR0, hOut0, hOut1, hOut2] at hC
  dsimp only at hC
  change (Acorn.Cslu.csluWireFactory.step percW
      (Acorn.Cslu.csluWireFactory.step percW r3 p3).2 pE).1 = t2 ∧
    (Acorn.Cslu.csluWireFactory.step percW
      (Acorn.Cslu.csluWireFactory.step percW
        (Acorn.Cslu.csluWireFactory.step percW
          (Acorn.Cslu.csluWireFactory.step percW r3 p3).2 pE).2 p5).2 pE).1 = t2 at hC
  rw [hOut3, hOut4, hOut5] at hC
  dsimp only at hC
  have hM1 : (M.run percCsluAgent 1).2 = r1 := by
    have hInit : percCsluAgent.initial = r0 := hR0
    rw [run_succ_snd M percCsluAgent 0]
    change (percCsluAgent.act percCsluAgent.initial ((perceivingEmptyObs, maskAll), 0)).2 = r1
    rw [hInit]
    exact cslu_perc_stream_act_snd_eq r0 perceivingEmptyObs maskAll 0 _ a0 r1
      ratToReward32_zero hOut0
  have hM2 : (M.run percCsluAgent 2).2 = r2 := by
    rw [run_succ_snd M percCsluAgent 1, hM1]
    change (percCsluAgent.act r1 ((perceivingEmptyObs, maskAll), 0)).2 = r2
    rw [cslu_perc_stream_act_eq, ratToReward32_zero, hOut1]
  have hRun3 : M.run percCsluAgent 3 =
      (if a2 == t2 then .rProbeHit a2 else .rProbeMiss a2, r3) := by
    refine Prod.ext ?_ ?_
    · rw [run_succ_fst M percCsluAgent 2]
      have hSt2 : (M.run percCsluAgent 2).1 = .rAsk0 := rfl
      rw [hSt2, hM2]
      change M.step .rAsk0 (percCsluAgent.act r2 ((perceivingEmptyObs, maskAll), 0)).1 = _
      rw [cslu_perc_stream_act_eq, ratToReward32_zero, hOut2]; rfl
    · rw [run_succ_snd M percCsluAgent 2]
      have hSt2 : (M.run percCsluAgent 2).1 = .rAsk0 := rfl
      rw [hSt2, hM2]
      change (percCsluAgent.act r2 ((perceivingEmptyObs, maskAll), 0)).2 = r3
      rw [cslu_perc_stream_act_eq, ratToReward32_zero, hOut2]
  have hRew3 : ratToReward32 (M.reward (M.run percCsluAgent 3).1) = rew3 := by
    rw [hRun3]; dsimp only [rew3]
    by_cases hH : (a2 == t2) = true
    · simp only [hH]; exact ratToReward32_one
    · simp only [hH]; exact ratToReward32_negOne
  have hObs3 : M.observe (M.run percCsluAgent 3).1 = (perceivingEmptyObs, singletonMask2 a2) := by
    rw [hRun3]; by_cases hH : (a2 == t2) = true <;> (simp only [hH]; rfl)
  have hRun4 : M.run percCsluAgent 4 = (.rAsk, r4) := by
    refine Prod.ext ?_ ?_
    · rw [run_succ_fst M percCsluAgent 3, hRun3]
      by_cases hH : (a2 == t2) = true <;> (simp only [hH]; rfl)
    · rw [run_succ_snd M percCsluAgent 3, hObs3, congrArg Prod.snd hRun3]
      exact cslu_perc_stream_act_snd_eq r3 perceivingEmptyObs (singletonMask2 a2)
        (M.reward (M.run percCsluAgent 3).1) rew3 a3 r4 hRew3 hOut3
  have hAct4Res : (percCsluAgent.act (M.run percCsluAgent 4).2
      ((perceivingEmptyObs, maskAll), 0)).1 = t2 := by
    rw [congrArg Prod.snd hRun4]
    exact (cslu_perc_stream_act_fst_eq r4 perceivingEmptyObs maskAll 0 _ a4 r5
      ratToReward32_zero hOut4).trans hC.1
  have hRun5 : M.run percCsluAgent 5 = (.rHoldHit t2, r5) := by
    refine Prod.ext ?_ ?_
    · rw [run_succ_fst M percCsluAgent 4, hRun4]
      change M.step .rAsk (percCsluAgent.act r4 ((perceivingEmptyObs, maskAll), 0)).1 = _
      rw [cslu_perc_stream_act_fst_eq r4 perceivingEmptyObs maskAll 0 _ a4 r5
        ratToReward32_zero hOut4, hC.1]
      simp [M, perceivingStreamMember]
    · rw [run_succ_snd M percCsluAgent 4, hRun4]
      exact cslu_perc_stream_act_snd_eq r4 perceivingEmptyObs maskAll 0 _ a4 r5
        ratToReward32_zero hOut4
  have hM6 : (M.run percCsluAgent 6).2 = r6 := by
    rw [run_succ_snd M percCsluAgent 5, hRun5]
    exact cslu_perc_stream_act_snd_eq r5 perceivingEmptyObs (singletonMask2 t2) 1 _ a5 r6
      ratToReward32_one hOut5
  have hAct6Res : (percCsluAgent.act (M.run percCsluAgent 6).2
      ((perceivingEmptyObs, maskAll), 0)).1 = t2 := by
    rw [hM6, cslu_perc_stream_act_eq, ratToReward32_zero]; exact hC.2
  exact ⟨hAct4Res, hAct6Res⟩


private theorem perc_goal_action_eq (a0 t1 : Fin 2) (hasCue : Bool) :
    (if ((a0 == t1) == (!hasCue)) then a0 else otherFin2 a0) =
      perceivingGoalAction (t1, hasCue) := by
  unfold perceivingGoalAction
  rcases fin2_cases a0 with rfl | rfl <;> rcases fin2_cases t1 with rfl | rfl <;>
    cases hasCue <;> rfl

private theorem perc_cslu_5step_inl (seed : UInt64)
    (hNoEx : seedExploresAt 5 csluSeedToRng seed = false)
    (t1 : Fin 2) (hasCue : Bool) :
    let A := wireFactoryStreamAgent Acorn.Cslu.csluWireFactory perceivingProbeWireInterface rfl seed
    (A.act ((perceivingStreamMember (.inl (t1, hasCue))).run A 5).2
      ((perceivingStreamObsOf hasCue, ActionMask.all perceivingProbeInterface.maxActions), 0)).1 =
      perceivingGoalAction (t1, hasCue) := by
  dsimp only
  let A := wireFactoryStreamAgent Acorn.Cslu.csluWireFactory perceivingProbeWireInterface rfl seed
  let M := perceivingStreamMember (.inl (t1, hasCue))
  have hAAct : ∀ (m : Acorn.Cslu.CsluState perceivingProbeWireInterface)
      (obs : StructuredObs 0 4) (mask : ActionMask perceivingProbeInterface.maxActions) (r : Rat),
      A.act m ((obs, mask), r) =
        Acorn.Cslu.csluWireFactory.step perceivingProbeWireInterface m
          (perceivingProbePercept obs mask (ratToReward32 r)) :=
    fun m obs mask r => wireFactoryPolyAgent_act_eq Acorn.Cslu.csluWireFactory
      perceivingProbeWireInterface seed (Acorn.Cslu.csluWireFactory_legal _) m
      (perceivingProbePercept obs mask (ratToReward32 r))
  have hAFst : ∀ (m : Acorn.Cslu.CsluState perceivingProbeWireInterface)
      (obs : StructuredObs 0 4) (mask : ActionMask perceivingProbeInterface.maxActions) (r : Rat)
      (rb : Binary32) (a : Fin 2) (m' : Acorn.Cslu.CsluState perceivingProbeWireInterface),
      ratToReward32 r = rb →
      Acorn.Cslu.csluWireFactory.step perceivingProbeWireInterface m
        (perceivingProbePercept obs mask rb) = (a, m') →
      (A.act m ((obs, mask), r)).1 = a := fun m obs mask r rb a m' hR hStep => by
    have h := congrArg Prod.fst (hAAct m obs mask r)
    rw [hR, hStep] at h; exact h
  have hASnd : ∀ (m : Acorn.Cslu.CsluState perceivingProbeWireInterface)
      (obs : StructuredObs 0 4) (mask : ActionMask perceivingProbeInterface.maxActions) (r : Rat)
      (rb : Binary32) (a : Fin 2) (m' : Acorn.Cslu.CsluState perceivingProbeWireInterface),
      ratToReward32 r = rb →
      Acorn.Cslu.csluWireFactory.step perceivingProbeWireInterface m
        (perceivingProbePercept obs mask rb) = (a, m') →
      (A.act m ((obs, mask), r)).2 = m' := fun m obs mask r rb a m' hR hStep => by
    have h := congrArg Prod.snd (hAAct m obs mask r)
    rw [hR, hStep] at h; exact h
  obtain ⟨r0, hR0⟩ : ∃ r : Acorn.Cslu.CsluState perceivingProbeWireInterface,
      percInit seed = r := ⟨_, rfl⟩
  let p0 := perceivingProbePercept perceivingPlusObs
    (ActionMask.all perceivingProbeInterface.maxActions) Binary32.zero
  obtain ⟨a0, r1, hOut0⟩ :
      ∃ (a0 : Fin 2) (r1 : Acorn.Cslu.CsluState perceivingProbeWireInterface),
        Acorn.Cslu.csluWireFactory.step perceivingProbeWireInterface r0 p0 = (a0, r1) :=
    ⟨_, _, rfl⟩
  have hInv1 : PercInv1 seed a0 r1 := by
    have h := perc_step0 seed; dsimp (config := { zetaHave := true }) only at h
    have hEq : Acorn.Cslu.csluWireFactory.step perceivingProbeWireInterface
        (percInit seed) p0 = (a0, r1) := by
      rw [hR0]; exact hOut0
    dsimp only [p0] at hEq
    rw [hEq] at h; exact h
  have hRun1 : M.run A 1 = (if a0 == t1 then .pHit1 a0 else .pMiss1 a0, r1) := by
    have hInit : A.initial = r0 := hR0
    refine Prod.ext ?_ ?_
    · rw [run_succ_fst M A 0]
      change M.step .pAsk0 (A.act A.initial
        ((perceivingPlusObs, ActionMask.all perceivingProbeInterface.maxActions), 0)).1 = _
      rw [hInit, hAFst r0 perceivingPlusObs
        (ActionMask.all perceivingProbeInterface.maxActions) 0 _ a0 r1 ratToReward32_zero hOut0]
      rfl
    · rw [run_succ_snd M A 0]
      change (A.act A.initial
        ((perceivingPlusObs, ActionMask.all perceivingProbeInterface.maxActions), 0)).2 = r1
      rw [hInit]
      exact hASnd r0 perceivingPlusObs
        (ActionMask.all perceivingProbeInterface.maxActions) 0 _ a0 r1 ratToReward32_zero hOut0
  let rPos : Bool := a0 == t1
  have hRew1 : M.reward (M.run A 1).1 = if rPos then 1 else -1 := by
    rw [hRun1]; dsimp only [rPos]
    by_cases hC : (a0 == t1) = true
    · simp only [hC]; rfl
    · simp only [hC]; rfl
  have hObs1 : M.observe (M.run A 1).1 =
      (perceivingMinusObs, singletonMask2 (otherFin2 a0)) := by
    rw [hRun1]
    by_cases hC : (a0 == t1) = true
    · simp only [hC]; rfl
    · simp only [hC]; rfl
  have hRatRPos : ratToReward32 (if rPos then (1 : Rat) else -1) =
      if rPos then Binary32.one else perceivingNegOne32 := by
    cases rPos
    · simp only [Bool.false_eq_true, ↓reduceIte, ratToReward32_negOne, perceivingNegOne32_eq]
    · simp only [↓reduceIte, ratToReward32_one]
  let p1 := perceivingProbePercept perceivingMinusObs (singletonMask2 (otherFin2 a0))
    (if rPos then Binary32.one else perceivingNegOne32)
  obtain ⟨a1, r2, hOut1⟩ :
      ∃ (a1 : Fin 2) (r2 : Acorn.Cslu.CsluState perceivingProbeWireInterface),
        Acorn.Cslu.csluWireFactory.step perceivingProbeWireInterface r1 p1 = (a1, r2) :=
    ⟨_, _, rfl⟩
  have hS1 := perc_step1 seed a0 rPos r1 hInv1
  dsimp (config := { zetaHave := true }) only at hS1
  dsimp only [p1] at hOut1
  rw [hOut1] at hS1
  have hRun2 : M.run A 2 = (if rPos then .pHit2 a0 else .pMiss2 a0, r2) := by
    refine Prod.ext ?_ ?_
    · rw [run_succ_fst M A 1, hRun1]; dsimp only [rPos]
      by_cases hC : (a0 == t1) = true
      · simp only [hC]; rfl
      · simp only [hC]; rfl
    · rw [run_succ_snd M A 1, hObs1, hRew1, congrArg Prod.snd hRun1]
      exact hASnd r1 perceivingMinusObs (singletonMask2 (otherFin2 a0))
        (if rPos then 1 else -1) _ a1 r2 hRatRPos hOut1
  have hRew2 : M.reward (M.run A 2).1 = if rPos then 1 else -1 := by
    rw [hRun2]; cases rPos <;> rfl
  have hObs2 : M.observe (M.run A 2).1 =
      (perceivingEmptyObs, singletonMask2 (otherFin2 a0)) := by
    rw [hRun2]; cases rPos <;> rfl
  let p2 := perceivingProbePercept perceivingEmptyObs (singletonMask2 (otherFin2 a0))
    (if rPos then Binary32.one else perceivingNegOne32)
  obtain ⟨a2, r3, hOut2⟩ :
      ∃ (a2 : Fin 2) (r3 : Acorn.Cslu.CsluState perceivingProbeWireInterface),
        Acorn.Cslu.csluWireFactory.step perceivingProbeWireInterface r2 p2 = (a2, r3) :=
    ⟨_, _, rfl⟩
  have hS2 := perc_step2 seed a0 rPos r2 hS1.2
  dsimp (config := { zetaHave := true }) only at hS2
  dsimp only [p2] at hOut2
  rw [hOut2] at hS2
  have hRun3 : M.run A 3 = (.pWait3 a0, r3) := by
    refine Prod.ext ?_ ?_
    · rw [run_succ_fst M A 2, hRun2]; cases rPos <;> rfl
    · rw [run_succ_snd M A 2, hObs2, hRew2, congrArg Prod.snd hRun2]
      exact hASnd r2 perceivingEmptyObs (singletonMask2 (otherFin2 a0))
        (if rPos then 1 else -1) _ a2 r3 hRatRPos hOut2
  let p3 := perceivingProbePercept perceivingEmptyObs (singletonMask2 a0) Binary32.zero
  obtain ⟨a3, r4, hOut3⟩ :
      ∃ (a3 : Fin 2) (r4 : Acorn.Cslu.CsluState perceivingProbeWireInterface),
        Acorn.Cslu.csluWireFactory.step perceivingProbeWireInterface r3 p3 = (a3, r4) :=
    ⟨_, _, rfl⟩
  have hS3 := perc_step3 seed a0 rPos r3 hS2.2
  dsimp (config := { zetaHave := true }) only at hS3
  dsimp only [p3] at hOut3
  rw [hOut3] at hS3
  have hRun4 : M.run A 4 = (.pWait4 a0, r4) := by
    refine Prod.ext ?_ ?_
    · rw [run_succ_fst M A 3, hRun3]; rfl
    · rw [run_succ_snd M A 3, hRun3]
      exact hASnd r3 perceivingEmptyObs (singletonMask2 a0)
        0 _ a3 r4 ratToReward32_zero hOut3
  let p4 := perceivingProbePercept perceivingEmptyObs (singletonMask2 (otherFin2 a0)) Binary32.zero
  obtain ⟨a4, r5, hOut4⟩ :
      ∃ (a4 : Fin 2) (r5 : Acorn.Cslu.CsluState perceivingProbeWireInterface),
        Acorn.Cslu.csluWireFactory.step perceivingProbeWireInterface r4 p4 = (a4, r5) :=
    ⟨_, _, rfl⟩
  have hS4 := perc_step4 seed a0 rPos r4 hS3.2
  dsimp (config := { zetaHave := true }) only at hS4
  dsimp only [p4] at hOut4
  rw [hOut4] at hS4
  have hM5 : (M.run A 5).2 = r5 := by
    rw [run_succ_snd M A 4, hRun4]
    exact hASnd r4 perceivingEmptyObs (singletonMask2 (otherFin2 a0))
      0 _ a4 r5 ratToReward32_zero hOut4
  change (A.act (M.run A 5).2
    ((perceivingStreamObsOf hasCue, ActionMask.all perceivingProbeInterface.maxActions), 0)).1 = _
  rw [hM5, hAAct, ratToReward32_zero]
  unfold perceivingStreamObsOf
  have hPick := perc_step5_picks seed a0 rPos hasCue hNoEx r5 hS4.2
  dsimp (config := { zetaHave := true }) only at hPick
  exact hPick.trans (perc_goal_action_eq a0 t1 hasCue)

theorem v2WireFactory_perceivingStream_inl_a5 (t1 : Fin 2) (hasCue : Bool) :
    let A : AcornVerif.Intent.WorldInterface.Agent
        (WireStreamObs perceivingProbeWireInterface) (Fin 2) :=
      wireFactoryStreamAgent v2WireFactory perceivingProbeWireInterface rfl 0
    (A.act ((perceivingStreamMember (.inl (t1, hasCue))).run A 5).2
      ((perceivingStreamObsOf hasCue, ActionMask.all perceivingProbeInterface.maxActions), 0)).1 =
      perceivingGoalAction (t1, hasCue) := by
  dsimp only
  rw [v2_perc_stream_act_eq_cslu (.inl (t1, hasCue)) 5 (by decide)]
  exact perc_cslu_5step_inl 0 v2Seed0_noExplore5 t1 hasCue


theorem v2WireFactory_perceivingStream_total :
    (perceivingStreamTrial v2WireFactory).totalStreamReward
      (perceivingStreamTrial v2WireFactory).agent = 12 := by
  rw [perceivingStream_total_formula v2WireFactory (perceivingStreamTrial v2WireFactory).agent]
  dsimp only [perceivingStreamTrial]
  have h00 := v2WireFactory_perceivingStream_inr_a4_a6 f0 f0
  have h01 := v2WireFactory_perceivingStream_inr_a4_a6 f0 f1
  have h10 := v2WireFactory_perceivingStream_inr_a4_a6 f1 f0
  have h11 := v2WireFactory_perceivingStream_inr_a4_a6 f1 f1
  rw [v2WireFactory_perceivingStream_inl_a5 f0 false,
    v2WireFactory_perceivingStream_inl_a5 f1 false,
    v2WireFactory_perceivingStream_inl_a5 f0 true,
    v2WireFactory_perceivingStream_inl_a5 f1 true,
    h00.1, h00.2, h01.1, h01.2, h10.1, h10.2, h11.1, h11.2]
  simp only [perceivingGoalAction, otherFin2, f0, f1]
  norm_num

private theorem perceivingStream_solves2_inr_of {AgentState : WireInterface → Type}
    (factory : PolyWireFactory AgentState) (t1 t2 : Fin 2)
    (hA4 : let A := wireFactoryStreamAgent factory perceivingProbeWireInterface rfl 0
      (A.act ((perceivingStreamMember (.inr (t1, t2))).run A 4).2
        ((perceivingEmptyObs, ActionMask.all perceivingProbeInterface.maxActions), 0)).1 = t2) :
    (perceivingStreamTrial factory).solves
      (perceivingStreamTrial factory).agent (.inr (t1, t2)) 2 = true := by
  let A := wireFactoryStreamAgent factory perceivingProbeWireInterface rfl 0
  rw [p_solves_eq]
  have h5 := (perceivingStream_run_shape_inr (t1, t2) A).2.2.2.2.2.1
  have hGoal5 : (perceivingStreamMember (.inr (t1, t2))).goal
      ((perceivingStreamMember (.inr (t1, t2))).run A 5).1 = true := by
    rw [h5]; dsimp only; rw [hA4, beq_self_eq_true]; rfl
  exact (congrArg _ hGoal5).trans (Bool.or_true _)

private theorem perceivingStream_solves2_inr (idx : Fin 2 × Fin 2) :
    (perceivingStreamTrial v2WireFactory).solves
      (perceivingStreamTrial v2WireFactory).agent (.inr idx) 2 = true :=
  perceivingStream_solves2_inr_of v2WireFactory idx.1 idx.2
    (v2WireFactory_perceivingStream_inr_a4_a6 idx.1 idx.2).1

private theorem perceivingStream_solves3_inr_of {AgentState : WireInterface → Type}
    (factory : PolyWireFactory AgentState) (t1 t2 : Fin 2)
    (hA6 : let A := wireFactoryStreamAgent factory perceivingProbeWireInterface rfl 0
      (A.act ((perceivingStreamMember (.inr (t1, t2))).run A 6).2
        ((perceivingEmptyObs, ActionMask.all perceivingProbeInterface.maxActions), 0)).1 = t2) :
    (perceivingStreamTrial factory).solves
      (perceivingStreamTrial factory).agent (.inr (t1, t2)) 3 = true := by
  let A := wireFactoryStreamAgent factory perceivingProbeWireInterface rfl 0
  rw [p_solves_eq]
  have h7 := (perceivingStream_run_shape_inr (t1, t2) A).2.2.2.2.2.2.2
  have hGoal7 : (perceivingStreamMember (.inr (t1, t2))).goal
      ((perceivingStreamMember (.inr (t1, t2))).run A 7).1 = true := by
    rw [h7]; dsimp only; rw [hA6, beq_self_eq_true]; rfl
  exact (congrArg _ hGoal7).trans (Bool.or_true _)

private theorem perceivingStream_solves3_inr (idx : Fin 2 × Fin 2) :
    (perceivingStreamTrial v2WireFactory).solves
      (perceivingStreamTrial v2WireFactory).agent (.inr idx) 3 = true :=
  perceivingStream_solves3_inr_of v2WireFactory idx.1 idx.2
    (v2WireFactory_perceivingStream_inr_a4_a6 idx.1 idx.2).2

private theorem nat_lt4_le_cases : ∀ {n n' : Nat}, n ≤ n' → n' < 4 →
    n = n' ∨ (n = 0 ∧ n' = 1) ∨ (n = 0 ∧ n' = 2) ∨ (n = 0 ∧ n' = 3) ∨
      (n = 1 ∧ n' = 2) ∨ (n = 1 ∧ n' = 3) ∨ (n = 2 ∧ n' = 3)
  | 0, 0, _, _ | 1, 1, _, _ | 2, 2, _, _ | 3, 3, _, _ => .inl rfl
  | 0, 1, _, _ => .inr (.inl ⟨rfl, rfl⟩)
  | 0, 2, _, _ => .inr (.inr (.inl ⟨rfl, rfl⟩))
  | 0, 3, _, _ => .inr (.inr (.inr (.inl ⟨rfl, rfl⟩)))
  | 1, 2, _, _ => .inr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩))))
  | 1, 3, _, _ => .inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩)))))
  | 2, 3, _, _ => .inr (.inr (.inr (.inr (.inr (.inr ⟨rfl, rfl⟩)))))
  | n + 1, 0, hle, _ => absurd hle (Nat.not_le_of_gt (Nat.succ_pos n))
  | n + 2, 1, hle, _ => absurd hle (Nat.not_le_of_gt (Nat.succ_lt_succ (Nat.succ_pos n)))
  | n + 3, 2, hle, _ =>
    absurd hle (Nat.not_le_of_gt (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_pos n))))
  | n + 4, 3, hle, _ =>
    absurd hle (Nat.not_le_of_gt
      (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_pos n)))))
  | _, _ + 4, _, hlt => absurd hlt (Nat.not_lt.mpr (Nat.le_add_left 4 _))

private theorem perceivingStream_inl_reach_hit (t1 : Fin 2) (hasCue : Bool) :
    ReachableIn (perceivingStreamMember (.inl (t1, hasCue))) 1 (.pHit1 t1) := by
  have h1 : (perceivingStreamMember (.inl (t1, hasCue))).step
      (perceivingStreamMember (.inl (t1, hasCue))).start t1 = .pHit1 t1 := by
    simp [perceivingStreamMember]
  exact h1 ▸ .succ t1 .zero

private theorem perceivingStream_inr_reach_hit (t1 t2 : Fin 2) :
    ReachableIn (perceivingStreamMember (.inr (t1, t2))) 3 (.rProbeHit t2) := by
  have h1 : (perceivingStreamMember (.inr (t1, t2))).step .rWait0 f0 = .rWait1 := rfl
  have h2 : (perceivingStreamMember (.inr (t1, t2))).step .rWait1 f0 = .rAsk0 := rfl
  have h3 : (perceivingStreamMember (.inr (t1, t2))).step .rAsk0 t2 = .rProbeHit t2 := by
    simp [perceivingStreamMember]
  exact h3 ▸ .succ t2 (h2 ▸ .succ f0 (h1 ▸ .succ f0 .zero))

private theorem ite_ne_const {α : Type} {c : Bool} {a b x : α} (ha : a ≠ x) (hb : b ≠ x) :
    (if c then a else b) ≠ x := by
  cases c <;> assumption

private theorem ite_ne_ite {α : Type} {c1 c2 : Bool} {a1 b1 a2 b2 : α}
    (h1 : a1 ≠ a2) (h2 : a1 ≠ b2) (h3 : b1 ≠ a2) (h4 : b1 ≠ b2) :
    (if c1 then a1 else b1) ≠ (if c2 then a2 else b2) := by
  cases c1 <;> cases c2 <;> assumption

private theorem perceivingStream_hit5_reward_of {AgentState : WireInterface → Type}
    (factory : PolyWireFactory AgentState)
    (hA4 : let A := wireFactoryStreamAgent factory perceivingProbeWireInterface rfl 0
      (A.act ((perceivingStreamMember (.inr (f0, f1))).run A 4).2
        ((perceivingEmptyObs, ActionMask.all perceivingProbeInterface.maxActions), 0)).1 = f1) :
    (perceivingStreamMember (.inr (f0, f1))).reward
      ((perceivingStreamTrial factory).stateAt
        (perceivingStreamTrial factory).agent (.inr (f0, f1)) 5) = 1 := by
  let A := wireFactoryStreamAgent factory perceivingProbeWireInterface rfl 0
  have h5 := (perceivingStream_run_shape_inr (f0, f1) A).2.2.2.2.2.1
  change (perceivingStreamMember (.inr (f0, f1))).reward
    ((perceivingStreamMember (.inr (f0, f1))).run A 5).1 = 1
  rw [h5]; dsimp only; rw [hA4, beq_self_eq_true]; rfl

private theorem perceivingStream_meets_of {AgentState : WireInterface → Type}
    (factory : PolyWireFactory AgentState)
    (hTot : (perceivingStreamTrial factory).totalStreamReward
      (perceivingStreamTrial factory).agent = 12)
    (hWithin : (perceivingStreamTrial factory).WithinBound
      (perceivingStreamTrial factory).agent)
    (hAgentHit5 : (perceivingStreamMember (.inr (f0, f1))).reward
      ((perceivingStreamTrial factory).stateAt
        (perceivingStreamTrial factory).agent (.inr (f0, f1)) 5) = 1)
    (hSol2Inr : ∀ idx, (perceivingStreamTrial factory).solves
      (perceivingStreamTrial factory).agent (.inr idx) 2 = true)
    (hSol3Inr : ∀ idx, (perceivingStreamTrial factory).solves
      (perceivingStreamTrial factory).agent (.inr idx) 3 = true) :
    streamPostcondition.Meets (perceivingStreamTrial factory) := by
  refine streamPostcondition_meets.mpr
    ⟨perceivingCounted_nodup,
      ⟨show 0 < 3 by decide, show 3 < 2 * 4 by decide⟩,
      show 0 + 1 < 4 by decide,
      ?_,
      ⟨.inr (f0, f1), show Sum.inr (f0, f1) ∈ perceivingCounted by decide,
        2, show 2 + 0 + 1 < 4 by decide, hSol2Inr (f0, f1)⟩,
      hWithin, streamMemoryWithin_closed _,
      ?_, ?_, ?_, ?_, ?_⟩
  · intro idx _ t _ s _
    refine ⟨perceivingStreamMember_rewardMatchesGoal idx s, fun _ => ⟨?_, ?_⟩⟩
    · cases idx with
      | inl p =>
        exact ⟨1, show 1 < 2 * 4 by decide, .pHit1 p.1,
          perceivingStream_inl_reach_hit p.1 p.2, rfl,
          perceivingStreamMember_reward_ge_neg1 (.inl p) s⟩
      | inr p =>
        exact ⟨3, show 3 < 2 * 4 by decide, .rProbeHit p.2,
          perceivingStream_inr_reach_hit p.1 p.2, rfl,
          perceivingStreamMember_reward_ge_neg1 (.inr p) s⟩
    · refine ⟨.inr (f0, f1), show Sum.inr (f0, f1) ∈ perceivingCounted by decide,
        5, show 5 < 2 * 4 by decide, ?_⟩
      change -((perceivingStreamMember (.inr (f0, f1))).reward
          ((perceivingStreamTrial factory).stateAt
            (perceivingStreamTrial factory).agent (.inr (f0, f1)) 5)) ≤
        (perceivingStreamMember idx).reward s
      rw [hAgentHit5]
      exact perceivingStreamMember_reward_ge_neg1 idx s
  · intro B hB
    rw [perceivingStream_keepsNothing_total factory B hB, hTot]
    decide
  · intro _
    exact (beatsRewardOnly_iff_runsAsRewardDriven _).mp fun B hB => by
      have hLe := perceivingStream_rewardDriven_total_le factory B hB
      rw [hTot]
      linarith
  · intro B _ hF
    have hLe := perceivingStream_freezes3_total_le factory B hF
    rw [hTot]
    linarith
  · rintro (⟨t1, hasCue⟩ | ⟨t1, t2⟩)
    · refine ⟨[], Nat.le_refl 0, fun n n' hle hlt hSame hs _ => ?_⟩
      change n' < 4 at hlt
      obtain ⟨h0, _, h2, _, h4, _, h6, _⟩ := perceivingStream_run_shape_inl (t1, hasCue)
        (perceivingStreamTrial factory).agent
      rcases nat_lt4_le_cases hle hlt with
        rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hs
      · have hDiff := hSame 1 (Nat.zero_le 1) (Nat.le_refl 1)
        change ((perceivingStreamMember (.inl (t1, hasCue))).run _ 2).1 =
          ((perceivingStreamMember (.inl (t1, hasCue))).run _ 0).1 at hDiff
        rw [h2, h0] at hDiff
        exact absurd hDiff (ite_ne_const (by intro h; cases h) (by intro h; cases h))
      · have hDiff := hSame 2 (Nat.zero_le 2) (Nat.le_refl 2)
        change ((perceivingStreamMember (.inl (t1, hasCue))).run _ 4).1 =
          ((perceivingStreamMember (.inl (t1, hasCue))).run _ 0).1 at hDiff
        rw [h4, h0] at hDiff; cases hDiff
      · have hDiff := hSame 2 (Nat.zero_le 2) (Nat.le_succ 2)
        change ((perceivingStreamMember (.inl (t1, hasCue))).run _ 4).1 =
          ((perceivingStreamMember (.inl (t1, hasCue))).run _ 0).1 at hDiff
        rw [h4, h0] at hDiff; cases hDiff
      · have hDiff := hSame 2 (Nat.le_succ 1) (Nat.le_refl 2)
        change ((perceivingStreamMember (.inl (t1, hasCue))).run _ 4).1 =
          ((perceivingStreamMember (.inl (t1, hasCue))).run _ 2).1 at hDiff
        rw [h4, h2] at hDiff
        exact absurd hDiff.symm (ite_ne_const (by intro h; cases h) (by intro h; cases h))
      · have hDiff := hSame 2 (Nat.le_succ 1) (Nat.le_succ 2)
        change ((perceivingStreamMember (.inl (t1, hasCue))).run _ 4).1 =
          ((perceivingStreamMember (.inl (t1, hasCue))).run _ 2).1 at hDiff
        rw [h4, h2] at hDiff
        exact absurd hDiff.symm (ite_ne_const (by intro h; cases h) (by intro h; cases h))
      · have hDiff := hSame 3 (Nat.le_succ 2) (Nat.le_refl 3)
        change ((perceivingStreamMember (.inl (t1, hasCue))).run _ 6).1 =
          ((perceivingStreamMember (.inl (t1, hasCue))).run _ 4).1 at hDiff
        rw [h6, h4] at hDiff
        exact absurd hDiff (ite_ne_const (by intro h; cases h) (by intro h; cases h))
    · refine ⟨[], Nat.le_refl 0, fun n n' hle hlt hSame hs _ => ?_⟩
      change n' < 4 at hlt
      obtain ⟨h0, _, h2, _, h4, _, _, _⟩ := perceivingStream_run_shape_inr (t1, t2)
        (perceivingStreamTrial factory).agent
      rcases nat_lt4_le_cases hle hlt with
        rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hs
      · have hDiff := hSame 1 (Nat.zero_le 1) (Nat.le_refl 1)
        change ((perceivingStreamMember (.inr (t1, t2))).run _ 2).1 =
          ((perceivingStreamMember (.inr (t1, t2))).run _ 0).1 at hDiff
        rw [h2, h0] at hDiff; cases hDiff
      · exact hSol2Inr (t1, t2)
      · exact hSol3Inr (t1, t2)
      · exact hSol2Inr (t1, t2)
      · exact hSol3Inr (t1, t2)
      · exact hSol3Inr (t1, t2)
  · rintro (⟨t1, hasCue⟩ | ⟨t1, t2⟩) n n' hle hlt hSame hs
    · have hlt4 : n' < 4 := by change n' + 0 + 1 < 4 at hlt; omega
      obtain ⟨h0, _, h2, _, h4, _, h6, _⟩ := perceivingStream_run_shape_inl (t1, hasCue)
        (perceivingStreamTrial factory).agent
      rcases nat_lt4_le_cases hle hlt4 with
        rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨_, le_rfl, by omega, hs⟩
      · have hDiff := hSame 2 (Nat.le_succ 1) (by decide : 2 < 4)
        change ((perceivingStreamMember (.inl (t1, hasCue))).run _ 4).1 =
          ((perceivingStreamMember (.inl (t1, hasCue))).run _ 0).1 at hDiff
        rw [h4, h0] at hDiff; cases hDiff
      · have hDiff := hSame 2 le_rfl (by decide : 2 < 4)
        change ((perceivingStreamMember (.inl (t1, hasCue))).run _ 4).1 =
          ((perceivingStreamMember (.inl (t1, hasCue))).run _ 0).1 at hDiff
        rw [h4, h0] at hDiff; cases hDiff
      · have hDiff := hSame 3 le_rfl (Nat.lt_succ_self 3)
        change ((perceivingStreamMember (.inl (t1, hasCue))).run _ 6).1 =
          ((perceivingStreamMember (.inl (t1, hasCue))).run _ 0).1 at hDiff
        rw [h6, h0] at hDiff
        exact absurd hDiff (ite_ne_const (by intro h; cases h) (by intro h; cases h))
      · have hDiff := hSame 2 le_rfl (by decide : 2 < 4)
        change ((perceivingStreamMember (.inl (t1, hasCue))).run _ 4).1 =
          ((perceivingStreamMember (.inl (t1, hasCue))).run _ 2).1 at hDiff
        rw [h4, h2] at hDiff
        exact absurd hDiff.symm (ite_ne_const (by intro h; cases h) (by intro h; cases h))
      · have hDiff := hSame 3 le_rfl (Nat.lt_succ_self 3)
        change ((perceivingStreamMember (.inl (t1, hasCue))).run _ 6).1 =
          ((perceivingStreamMember (.inl (t1, hasCue))).run _ 2).1 at hDiff
        rw [h6, h2] at hDiff
        exact absurd hDiff (ite_ne_ite (by intro h; cases h) (by intro h; cases h)
          (by intro h; cases h) (by intro h; cases h))
      · have hDiff := hSame 3 le_rfl (Nat.lt_succ_self 3)
        change ((perceivingStreamMember (.inl (t1, hasCue))).run _ 6).1 =
          ((perceivingStreamMember (.inl (t1, hasCue))).run _ 4).1 at hDiff
        rw [h6, h4] at hDiff
        exact absurd hDiff (ite_ne_const (by intro h; cases h) (by intro h; cases h))
    · have hlt4 : n' < 4 := by change n' + 0 + 1 < 4 at hlt; omega
      obtain ⟨h0, _, h2, _, h4, _, _, _⟩ := perceivingStream_run_shape_inr (t1, t2)
        (perceivingStreamTrial factory).agent
      rcases nat_lt4_le_cases hle hlt4 with
        rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨_, le_rfl, by omega, hs⟩
      · have hDiff := hSame 1 le_rfl (by decide : 1 < 4)
        change ((perceivingStreamMember (.inr (t1, t2))).run _ 2).1 =
          ((perceivingStreamMember (.inr (t1, t2))).run _ 0).1 at hDiff
        rw [h2, h0] at hDiff; cases hDiff
      · exact ⟨2, le_rfl, by omega, hSol2Inr (t1, t2)⟩
      · exact ⟨3, le_rfl, by omega, hSol3Inr (t1, t2)⟩
      · exact ⟨2, le_rfl, by omega, hSol2Inr (t1, t2)⟩
      · exact ⟨3, le_rfl, by omega, hSol3Inr (t1, t2)⟩
      · exact ⟨3, le_rfl, by omega, hSol3Inr (t1, t2)⟩

theorem v2WireFactory_meets_streamPostcondition :
    streamPostcondition.Meets (perceivingStreamTrial v2WireFactory) :=
  perceivingStream_meets_of v2WireFactory
    v2WireFactory_perceivingStream_total
    (v2WireFactory_streamAgent_memoryWithin perceivingProbeWireInterface rfl 0)
    (perceivingStream_hit5_reward_of v2WireFactory
      (v2WireFactory_perceivingStream_inr_a4_a6 f0 f1).1)
    perceivingStream_solves2_inr
    perceivingStream_solves3_inr

theorem perceivingStreamTrial_refutes_const {AgentState : WireInterface → Type}
    (init : (w : WireInterface) → UInt64 → AgentState w)
    (wireEnv : WireInterface → Acorn.Wire.ResourceEnvelope) :
    ¬ streamPostcondition.Meets
      (perceivingStreamTrial (constWireFactory AgentState init wireEnv)) := by
  intro hMeets
  have hBeats := (streamPostcondition_meets.mp hMeets).2.2.2.2.2.2.2.1
  have hKeeps := constWireFactory_streamAgent_keepsNothing init wireEnv
    perceivingProbeWireInterface rfl 0
  exact Rat.lt_irrefl (hBeats _ hKeeps)

def perceivingFrozenWitness :
    AcornVerif.Intent.WorldInterface.Agent
      (WireStreamObs perceivingProbeWireInterface) (Fin 2) where
  Memory := Fin 4 × Bool
  initial := (⟨0, by decide⟩, false)
  act m g :=
    match m.1.val with
    | 0 => (⟨0, by decide⟩, (⟨1, by decide⟩, false))
    | 1 => (⟨0, by decide⟩, (⟨2, by decide⟩, !(g.2 == 1)))
    | 2 => (⟨0, by decide⟩, (⟨3, by decide⟩, m.2))
    | _ =>
      let hasCue := (g.1.1.scalars.get ⟨0, by decide⟩).value == perceivingNegOne32
      let a : Fin 2 := if m.2 != hasCue then ⟨1, by decide⟩ else ⟨0, by decide⟩
      (a, m)

theorem perceivingFrozenWitness_withinBound :
    (perceivingStreamTrial v2WireFactory).WithinBound perceivingFrozenWitness := by
  let code : Fin 4 × Bool → Nat := fun m => m.1.val * 2 + (if m.2 then 1 else 0)
  have hLt : ∀ m, code m < 8 := fun ⟨a, b⟩ => by
    have ha : a.val * 2 ≤ 6 := Nat.mul_le_mul_right 2 (Nat.le_of_lt_succ a.isLt)
    have hb : (if b then 1 else 0) < 2 := by cases b <;> decide
    dsimp only [code]
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hb _) (Nat.add_le_add_right ha 2)
  refine streamMemoryWithin_of_le_pow_eight
    (AgentConfig.forWire perceivingProbeWireInterface) perceivingFrozenWitness 8 (by decide)
    ⟨fun m => ⟨code m, hLt m⟩, ?_⟩
  rintro ⟨a1, b1⟩ ⟨a2, b2⟩ h
  have hv : code (a1, b1) = code (a2, b2) := congrArg Fin.val h
  have hb1 : (if b1 then 1 else 0) < 2 := by cases b1 <;> decide
  have hb2 : (if b2 then 1 else 0) < 2 := by cases b2 <;> decide
  have hA : a1 = a2 := Fin.ext (by
    have hDiv := congrArg (· / 2) hv
    dsimp only [code] at hDiv
    rw [Nat.mul_comm a1.val 2, Nat.mul_comm a2.val 2,
      Nat.mul_add_div (by decide), Nat.mul_add_div (by decide),
      Nat.div_eq_of_lt hb1, Nat.div_eq_of_lt hb2] at hDiv
    exact hDiv)
  subst hA
  have hRem : (if b1 then 1 else 0) = (if b2 then 1 else 0) :=
    Nat.add_left_cancel (by simpa only [code] using hv)
  cases b1 <;> cases b2 <;> first | rfl | exact absurd hRem (by decide)

private theorem perceivingFrozenWitness_freezes3_of
    (M : Member (WireStreamObs perceivingProbeWireInterface) (Fin 2)) :
    FreezesAfterMemory perceivingFrozenWitness (M.run perceivingFrozenWitness 3).2 := by
  have hAct0 : ∀ g, (perceivingFrozenWitness.act perceivingFrozenWitness.initial g).2.1.val = 1 :=
    fun _ => rfl
  have hAct1 : ∀ (m : Fin 4 × Bool) g, m.1.val = 1 →
      (perceivingFrozenWitness.act m g).2.1.val = 2 := by
    intro m g hm; dsimp only [perceivingFrozenWitness]; rw [hm]; rfl
  have hAct2 : ∀ (m : Fin 4 × Bool) g, m.1.val = 2 →
      (perceivingFrozenWitness.act m g).2.1.val = 3 := by
    intro m g hm; dsimp only [perceivingFrozenWitness]; rw [hm]; rfl
  have hAct3 : ∀ (m : Fin 4 × Bool) g, m.1.val = 3 →
      (perceivingFrozenWitness.act m g).2 = m := by
    intro m g hm; dsimp only [perceivingFrozenWitness]; rw [hm]; rfl
  have h1 : (M.run perceivingFrozenWitness 1).2.1.val = 1 := by
    rw [run_succ_snd M perceivingFrozenWitness 0]; exact hAct0 _
  have h2 : (M.run perceivingFrozenWitness 2).2.1.val = 2 := by
    rw [run_succ_snd M perceivingFrozenWitness 1]; exact hAct1 _ _ h1
  have h3 : (M.run perceivingFrozenWitness 3).2.1.val = 3 := by
    rw [run_succ_snd M perceivingFrozenWitness 2]; exact hAct2 _ _ h2
  have hIter : ∀ k (m : perceivingFrozenWitness.Memory), advanceIter id m k = m := by
    intro k; induction k with
    | zero => intro _; rfl
    | succ k ih => intro m; exact ih m
  refine ⟨id, fun later g => ?_⟩
  rw [hIter]
  exact hAct3 _ g h3

theorem perceivingFrozenWitness_freezes3 :
    FreezesOnTrial (perceivingStreamTrial v2WireFactory) perceivingFrozenWitness 3 :=
  fun idx _ => perceivingFrozenWitness_freezes3_of (perceivingStreamMember idx)

private theorem perceivingFrozenWitness_inl_a5 (t1 : Fin 2) (hasCue : Bool) :
    (perceivingFrozenWitness.act
      ((perceivingStreamMember (.inl (t1, hasCue))).run perceivingFrozenWitness 5).2
      ((perceivingStreamObsOf hasCue,
        ActionMask.all perceivingProbeInterface.maxActions), 0)).1 =
      perceivingGoalAction (t1, hasCue) := by
  rcases fin2_cases t1 with rfl | rfl <;> cases hasCue <;> rfl

private theorem perceivingFrozenWitness_inr_acts (t1 t2 : Fin 2) :
    let M := perceivingStreamMember (.inr (t1, t2))
    (perceivingFrozenWitness.act (M.run perceivingFrozenWitness 4).2
      ((perceivingEmptyObs, ActionMask.all perceivingProbeInterface.maxActions), 0)).1 = f1 ∧
    (perceivingFrozenWitness.act (M.run perceivingFrozenWitness 6).2
      ((perceivingEmptyObs, ActionMask.all perceivingProbeInterface.maxActions), 0)).1 = f1 := by
  rcases fin2_cases t1 with rfl | rfl <;> rcases fin2_cases t2 with rfl | rfl <;>
    exact ⟨rfl, rfl⟩

theorem perceivingFrozenWitness_total :
    (perceivingStreamTrial v2WireFactory).totalStreamReward perceivingFrozenWitness = 4 := by
  rw [perceivingStream_total_formula v2WireFactory perceivingFrozenWitness]
  dsimp only
  have h00 := perceivingFrozenWitness_inr_acts f0 f0
  have h01 := perceivingFrozenWitness_inr_acts f0 f1
  have h10 := perceivingFrozenWitness_inr_acts f1 f0
  have h11 := perceivingFrozenWitness_inr_acts f1 f1
  rw [perceivingFrozenWitness_inl_a5 f0 false, perceivingFrozenWitness_inl_a5 f0 true,
    perceivingFrozenWitness_inl_a5 f1 false, perceivingFrozenWitness_inl_a5 f1 true,
    h00.1, h00.2, h01.1, h01.2, h10.1, h10.2, h11.1, h11.2]
  simp only [perceivingGoalAction, otherFin2, f0, f1]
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
    decide
  · rw [perceivingFrozenWitness_total, v2WireFactory_perceivingStream_total]
    decide

private theorem perceivingStream_sameProblem_inr_2_3_of {AgentState : WireInterface → Type}
    (factory : PolyWireFactory AgentState) (idx : Fin 2 × Fin 2) :
    (perceivingStreamTrial factory).SameProblem (.inr idx) 2 3 := by
  obtain ⟨_, _, _, _, h4, _, h6, _⟩ := perceivingStream_run_shape_inr idx
    (perceivingStreamTrial factory).agent
  change ((perceivingStreamMember (.inr idx)).run (perceivingStreamTrial factory).agent 6).1 =
    ((perceivingStreamMember (.inr idx)).run (perceivingStreamTrial factory).agent 4).1
  rw [h6, h4]

private theorem perceivingStream_sameProblem_inr_2_3 (idx : Fin 2 × Fin 2) :
    (perceivingStreamTrial v2WireFactory).SameProblem (.inr idx) 2 3 :=
  perceivingStream_sameProblem_inr_2_3_of v2WireFactory idx

theorem v2WireFactory_perceivingStream_nonVacuous_keepsSolving :
    let w := perceivingStreamTrial v2WireFactory
    ∃ i ∈ w.counted, ∃ n n', n < n' ∧ n' < w.horizon ∧
      (∀ k, n ≤ k → k ≤ n' → w.SameProblem i n k) ∧
      w.solves w.agent i n = true ∧ w.solves w.agent i n' = true := by
  intro w
  refine ⟨.inr (f0, f1),
    show Sum.inr (f0, f1) ∈ perceivingCounted by decide,
    2, 3, by decide, by decide, ?_,
    perceivingStream_solves2_inr (f0, f1),
    perceivingStream_solves3_inr (f0, f1)⟩
  intro k h1 h2
  rcases Nat.eq_or_lt_of_le h1 with rfl | h1'
  · rfl
  · have hk : k = 3 := Nat.le_antisymm h2 h1'
    subst hk
    exact perceivingStream_sameProblem_inr_2_3 (f0, f1)

theorem v2WireFactory_perceivingStream_nonVacuous_learnsAgain :
    let w := perceivingStreamTrial v2WireFactory
    w.SameProblem (.inr (f0, f1)) 2 3 ∧
      w.solves w.agent (.inr (f0, f1)) 2 = true ∧
      w.solves w.agent (.inr (f0, f1)) 3 = true :=
  ⟨perceivingStream_sameProblem_inr_2_3 (f0, f1),
    perceivingStream_solves2_inr (f0, f1),
    perceivingStream_solves3_inr (f0, f1)⟩

end AcornVerif.V2.AgentV2CapacityPerceivingStream
