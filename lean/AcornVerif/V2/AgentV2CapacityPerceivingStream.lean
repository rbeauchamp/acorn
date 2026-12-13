module

public import AcornVerif.Intent.StreamPostcondition
public import AcornVerif.V2.AgentV2CapacityMemory
public import AcornVerif.V2.AgentV2PerceivingFrame2

@[expose] public section

namespace AcornVerif.V2.AgentV2CapacityPerceivingStream

open LeanIntent
open Acorn Acorn.Poly Acorn.Wire Acorn.R2A2Cap Acorn.V2.Agent
open AcornVerif.PolyKernel AcornVerif.NonInterference
open AcornVerif.Intent.Postcondition
open AcornVerif.Intent.StreamPostcondition
open AcornVerif.Intent.Frame2Implementation
open AcornVerif.V2.AgentV2Core AcornVerif.V2.AgentV2Frame2 AcornVerif.V2.AgentV2Frame2Bridge
open AcornVerif.V2.AgentV2PerceivingFrame2Worlds
open AcornVerif.V2.AgentV2PerceivingFrame2Dyn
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

structure StreamArmState where
  w : Binary32
  beta : Binary32
  h : Binary32
  v : Binary32
  deriving DecidableEq

def streamInitArm : StreamArmState := ⟨.zero, r2a2BetaBiasInitConst, .zero, .zero⟩

def streamStepArm (sig : Binary32) (a : StreamArmState) (r qCur qPrev : Binary32) :
    Binary32 × StreamArmState :=
  let res := r2a2BiasScalarStep sig a.w a.beta a.h a.v r qCur qPrev
  (res.1, ⟨res.2.1, res.2.2.1, res.2.2.2.1, res.2.2.2.2⟩)

def streamTie32 (x y : Binary32) : Bool :=
  if !isFiniteBits32 x.bits || !isFiniteBits32 y.bits then false
  else
    let rawDiff := y.sub x
    if !isFiniteBits32 rawDiff.bits then false
    else !rawDiff.less defaultTieWindow.negate && !defaultTieWindow.less rawDiff

theorem selectTie32_eq_streamTie32 (w : WireInterface) (x y : Binary32) :
    selectTie32 (Config.forWire w) x y = streamTie32 x y := by
  unfold selectTie32 streamTie32
  rw [cfgForWire_tieWindow]

def streamCheckSep (lo hi : Binary32) : Bool :=
  lo.less hi && !hi.less lo && !hi.less hi && streamTie32 hi hi && !streamTie32 lo hi

theorem streamCheckSep_parts (w : WireInterface) {lo hi : Binary32}
    (h : streamCheckSep lo hi = true) :
    lo.less hi = true ∧ hi.less lo = false ∧ hi.less hi = false ∧
    selectTie32 (Config.forWire w) hi hi = true ∧
    selectTie32 (Config.forWire w) lo hi = false := by
  unfold streamCheckSep at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  rw [selectTie32_eq_streamTie32 w, selectTie32_eq_streamTie32 w]
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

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

private theorem run_succ_fst {Obs Act : Type} (M : Member Obs Act)
    (B : AcornVerif.Intent.WorldInterface.Agent Obs Act) (t : Nat) :
    (M.run B (t + 1)).1 =
      M.step (M.run B t).1
        (B.act (M.run B t).2 (M.observe (M.run B t).1, M.reward (M.run B t).1)).1 := rfl

private theorem run_succ_snd {Obs Act : Type} (M : Member Obs Act)
    (B : AcornVerif.Intent.WorldInterface.Agent Obs Act) (t : Nat) :
    (M.run B (t + 1)).2 =
      (B.act (M.run B t).2 (M.observe (M.run B t).1, M.reward (M.run B t).1)).2 := rfl

private theorem sum_range8 (f : Nat → Rat) :
    ((List.range 8).map f).sum =
      f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + 0))))))) := rfl

private theorem p_solves_eq {AgentState : WireInterface → Type}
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

private theorem perceivingStreamMember_reward_ge_neg1 (idx : PerceivingStreamIdx)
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

private theorem perceivingStream_total_formula {AgentState : WireInterface → Type}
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

private theorem v2_perc_stream_r2a2_equiv (idx : PerceivingStreamIdx) :
    ∀ t : Nat,
      let M := perceivingStreamMember idx
      let av : AcornVerif.Intent.WorldInterface.Agent
          (WireStreamObs perceivingProbeWireInterface) (Fin 2) :=
        wireFactoryStreamAgent v2WireFactory perceivingProbeWireInterface rfl 0
      let ar : AcornVerif.Intent.WorldInterface.Agent
          (WireStreamObs perceivingProbeWireInterface) (Fin 2) :=
        wireFactoryStreamAgent r2a2CapWireFactory perceivingProbeWireInterface rfl 0
      (M.run av t).1 = (M.run ar t).1 ∧
      Acorn.R2A2Cap.StateEquiv perceivingProbeWireInterface
        ((M.run av t).2.r2a2.toState perceivingProbeWireInterface) (M.run ar t).2
  | 0 => ⟨rfl, v2WireInit_r2a2_equiv perceivingProbeWireInterface 0⟩
  | t + 1 => by
    have ih := v2_perc_stream_r2a2_equiv idx t
    dsimp only at ih ⊢
    let M := perceivingStreamMember idx
    let av : AcornVerif.Intent.WorldInterface.Agent
        (WireStreamObs perceivingProbeWireInterface) (Fin 2) :=
      wireFactoryStreamAgent v2WireFactory perceivingProbeWireInterface rfl 0
    let ar : AcornVerif.Intent.WorldInterface.Agent
        (WireStreamObs perceivingProbeWireInterface) (Fin 2) :=
      wireFactoryStreamAgent r2a2CapWireFactory perceivingProbeWireInterface rfl 0
    let st := (M.run ar t).1
    let g := (M.observe st, M.reward st)
    let p : PolyPercept perceivingProbeWireInterface.iface :=
      ⟨g.1.1, g.1.2, ratToReward32 g.2, Vector.replicate 0 Binary32.zero⟩
    have hActV : av.act (M.run av t).2 g =
        v2WireFactory.step perceivingProbeWireInterface (M.run av t).2 p :=
      wireFactoryPolyAgent_act_eq v2WireFactory perceivingProbeWireInterface 0
        (v2WireFactory_legal perceivingProbeWireInterface) (M.run av t).2 p
    have hActR : ar.act (M.run ar t).2 g =
        r2a2CapWireFactory.step perceivingProbeWireInterface (M.run ar t).2 p :=
      wireFactoryPolyAgent_act_eq r2a2CapWireFactory perceivingProbeWireInterface 0
        (r2a2CapWireFactory_legal perceivingProbeWireInterface) (M.run ar t).2 p
    have hStep := v2WireStep_r2a2_equiv perceivingProbeWireInterface
      (M.run av t).2 (M.run ar t).2 p ih.2
    refine ⟨?_, ?_⟩
    · rw [run_succ_fst M av t, run_succ_fst M ar t, ih.1]
      change M.step st (av.act (M.run av t).2 g).1 = M.step st (ar.act (M.run ar t).2 g).1
      rw [hActV, hActR, hStep.1]
    · rw [run_succ_snd M av t, run_succ_snd M ar t, ih.1]
      change Acorn.R2A2Cap.StateEquiv perceivingProbeWireInterface
        ((av.act (M.run av t).2 g).2.r2a2.toState perceivingProbeWireInterface)
        (ar.act (M.run ar t).2 g).2
      rw [hActV, hActR]
      exact hStep.2

private theorem v2_perc_stream_act_eq_r2a2 (idx : PerceivingStreamIdx) (t : Nat)
    (g : WireStreamObs perceivingProbeWireInterface × Rat) :
    let M := perceivingStreamMember idx
    let av : AcornVerif.Intent.WorldInterface.Agent
        (WireStreamObs perceivingProbeWireInterface) (Fin 2) :=
      wireFactoryStreamAgent v2WireFactory perceivingProbeWireInterface rfl 0
    let ar : AcornVerif.Intent.WorldInterface.Agent
        (WireStreamObs perceivingProbeWireInterface) (Fin 2) :=
      wireFactoryStreamAgent r2a2CapWireFactory perceivingProbeWireInterface rfl 0
    (av.act (M.run av t).2 g).1 = (ar.act (M.run ar t).2 g).1 := by
  dsimp only
  let M := perceivingStreamMember idx
  let av : AcornVerif.Intent.WorldInterface.Agent
      (WireStreamObs perceivingProbeWireInterface) (Fin 2) :=
    wireFactoryStreamAgent v2WireFactory perceivingProbeWireInterface rfl 0
  let ar : AcornVerif.Intent.WorldInterface.Agent
      (WireStreamObs perceivingProbeWireInterface) (Fin 2) :=
    wireFactoryStreamAgent r2a2CapWireFactory perceivingProbeWireInterface rfl 0
  let p : PolyPercept perceivingProbeWireInterface.iface :=
    ⟨g.1.1, g.1.2, ratToReward32 g.2, Vector.replicate 0 Binary32.zero⟩
  have hActV : av.act (M.run av t).2 g =
      v2WireFactory.step perceivingProbeWireInterface (M.run av t).2 p :=
    wireFactoryPolyAgent_act_eq v2WireFactory perceivingProbeWireInterface 0
      (v2WireFactory_legal perceivingProbeWireInterface) (M.run av t).2 p
  have hActR : ar.act (M.run ar t).2 g =
      r2a2CapWireFactory.step perceivingProbeWireInterface (M.run ar t).2 p :=
    wireFactoryPolyAgent_act_eq r2a2CapWireFactory perceivingProbeWireInterface 0
      (r2a2CapWireFactory_legal perceivingProbeWireInterface) (M.run ar t).2 p
  rw [hActV, hActR]
  exact (v2WireStep_r2a2_equiv perceivingProbeWireInterface
    (M.run av t).2 (M.run ar t).2 p (v2_perc_stream_r2a2_equiv idx t).2).1

private abbrev percW : WireInterface := perceivingProbeWireInterface

private def percPercept (obs : StructuredObs 0 4)
    (mask : ActionMask perceivingProbeInterface.maxActions) (r : Binary32) :
    PolyPercept percW.iface :=
  perceivingProbePercept obs mask r

private abbrev percR2A2Agent :
    AcornVerif.Intent.WorldInterface.Agent (WireStreamObs perceivingProbeWireInterface) (Fin 2) :=
  wireFactoryStreamAgent r2a2CapWireFactory perceivingProbeWireInterface rfl 0

private theorem r2a2_perc_stream_act_eq (m : Acorn.R2A2Cap.WireState percW)
    (obs : StructuredObs 0 4) (mask : ActionMask perceivingProbeInterface.maxActions) (r : Rat) :
    percR2A2Agent.act m ((obs, mask), r) =
      r2a2CapWireFactory.step percW m (percPercept obs mask (ratToReward32 r)) :=
  wireFactoryPolyAgent_act_eq r2a2CapWireFactory percW 0
    (r2a2CapWireFactory_legal percW) m (percPercept obs mask (ratToReward32 r))

private theorem r2a2_perc_stream_act_snd_eq (m : Acorn.R2A2Cap.WireState percW)
    (obs : StructuredObs 0 4) (mask : ActionMask perceivingProbeInterface.maxActions)
    (r : Rat) (r32 : Binary32) (a : Fin 2) (m' : Acorn.R2A2Cap.WireState percW)
    (hR : ratToReward32 r = r32)
    (hStep : r2a2CapWireFactory.step percW m (percPercept obs mask r32) = (a, m')) :
    (percR2A2Agent.act m ((obs, mask), r)).2 = m' := by
  have h := congrArg Prod.snd (r2a2_perc_stream_act_eq m obs mask r)
  rw [hR, hStep] at h; exact h

private theorem r2a2_perc_stream_act_fst_eq (m : Acorn.R2A2Cap.WireState percW)
    (obs : StructuredObs 0 4) (mask : ActionMask perceivingProbeInterface.maxActions)
    (r : Rat) (r32 : Binary32) (a : Fin 2) (m' : Acorn.R2A2Cap.WireState percW)
    (hR : ratToReward32 r = r32)
    (hStep : r2a2CapWireFactory.step percW m (percPercept obs mask r32) = (a, m')) :
    (percR2A2Agent.act m ((obs, mask), r)).1 = a := by
  have h := congrArg Prod.fst (r2a2_perc_stream_act_eq m obs mask r)
  rw [hR, hStep] at h; exact h

private theorem v2WireFactory_perceivingStream_inl_a5 (t1 : Fin 2) (hasCue : Bool) :
    let A : AcornVerif.Intent.WorldInterface.Agent
        (WireStreamObs perceivingProbeWireInterface) (Fin 2) :=
      wireFactoryStreamAgent v2WireFactory perceivingProbeWireInterface rfl 0
    (A.act ((perceivingStreamMember (.inl (t1, hasCue))).run A 5).2
      ((perceivingStreamObsOf hasCue, ActionMask.all perceivingProbeInterface.maxActions), 0)).1 =
      perceivingGoalAction (t1, hasCue) := by
  dsimp only
  rw [v2_perc_stream_act_eq_r2a2 (.inl (t1, hasCue)) 5]
  let M := perceivingStreamMember (.inl (t1, hasCue))
  obtain ⟨r0, hR0⟩ : ∃ r : Acorn.R2A2Cap.WireState percW,
      r2a2CapWireFactory.init percW 0 = r := ⟨_, rfl⟩
  let p0 : PolyPercept percW.iface :=
    percPercept perceivingPlusObs (ActionMask.all perceivingProbeInterface.maxActions)
      Binary32.zero
  obtain ⟨a0, r1, hOut0⟩ :
      ∃ (a0 : Fin 2) (r1 : Acorn.R2A2Cap.WireState percW),
        r2a2CapWireFactory.step percW r0 p0 = (a0, r1) :=
    ⟨_, _, rfl⟩
  have hInv1 : PercInv1 0 a0 r1 := by
    have h := perc_step0 0; dsimp (config := { zetaHave := true }) only at h
    have hEq : r2a2CapWireFactory.step perceivingProbeWireInterface
        (r2a2CapWireFactory.init perceivingProbeWireInterface 0)
        (perceivingProbePercept perceivingPlusObs
          (ActionMask.all perceivingProbeInterface.maxActions) Binary32.zero) = (a0, r1) := by
      rw [hR0]; exact hOut0
    rw [hEq] at h; exact h
  have hRun1 : M.run percR2A2Agent 1 = (if a0 == t1 then .pHit1 a0 else .pMiss1 a0, r1) := by
    have hInit : percR2A2Agent.initial = r0 := hR0
    refine Prod.ext ?_ ?_
    · rw [run_succ_fst M percR2A2Agent 0]
      change M.step .pAsk0 (percR2A2Agent.act percR2A2Agent.initial
        ((perceivingPlusObs, ActionMask.all perceivingProbeInterface.maxActions), 0)).1 = _
      rw [hInit, r2a2_perc_stream_act_fst_eq r0 perceivingPlusObs
        (ActionMask.all perceivingProbeInterface.maxActions) 0 _ a0 r1 ratToReward32_zero hOut0]
      rfl
    · rw [run_succ_snd M percR2A2Agent 0]
      change (percR2A2Agent.act percR2A2Agent.initial
        ((perceivingPlusObs, ActionMask.all perceivingProbeInterface.maxActions), 0)).2 = r1
      rw [hInit]
      exact r2a2_perc_stream_act_snd_eq r0 perceivingPlusObs
        (ActionMask.all perceivingProbeInterface.maxActions) 0 _ a0 r1 ratToReward32_zero hOut0
  let rPos : Bool := a0 == t1
  have hRew1 : M.reward (M.run percR2A2Agent 1).1 = if rPos then 1 else -1 := by
    rw [hRun1]; dsimp only [rPos]
    by_cases hC : (a0 == t1) = true
    · simp only [hC]; rfl
    · simp only [hC]; rfl
  have hObs1 : M.observe (M.run percR2A2Agent 1).1 =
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
  let p1 : PolyPercept percW.iface :=
    percPercept perceivingMinusObs (singletonMask2 (otherFin2 a0))
      (if rPos then Binary32.one else perceivingNegOne32)
  obtain ⟨a1, r2, hOut1⟩ :
      ∃ (a1 : Fin 2) (r2 : Acorn.R2A2Cap.WireState percW),
        r2a2CapWireFactory.step percW r1 p1 = (a1, r2) :=
    ⟨_, _, rfl⟩
  have hS1 := perc_step1 0 a0 rPos r1 hInv1
  dsimp (config := { zetaHave := true }) only at hS1
  have hOut1' : r2a2CapWireFactory.step perceivingProbeWireInterface r1
      (perceivingProbePercept perceivingMinusObs (singletonMask2 (otherFin2 a0))
        (if rPos then Binary32.one else perceivingNegOne32)) = (a1, r2) := hOut1
  rw [hOut1'] at hS1
  have hRun2 : M.run percR2A2Agent 2 = (if rPos then .pHit2 a0 else .pMiss2 a0, r2) := by
    refine Prod.ext ?_ ?_
    · rw [run_succ_fst M percR2A2Agent 1, hRun1]; dsimp only [rPos]
      by_cases hC : (a0 == t1) = true
      · simp only [hC]; rfl
      · simp only [hC]; rfl
    · rw [run_succ_snd M percR2A2Agent 1, hObs1, hRew1, congrArg Prod.snd hRun1]
      exact r2a2_perc_stream_act_snd_eq r1 perceivingMinusObs (singletonMask2 (otherFin2 a0))
        (if rPos then 1 else -1) _ a1 r2 hRatRPos hOut1
  have hRew2 : M.reward (M.run percR2A2Agent 2).1 = if rPos then 1 else -1 := by
    rw [hRun2]; cases rPos <;> rfl
  have hObs2 : M.observe (M.run percR2A2Agent 2).1 =
      (perceivingEmptyObs, singletonMask2 (otherFin2 a0)) := by
    rw [hRun2]; cases rPos <;> rfl
  let p2 : PolyPercept percW.iface :=
    percPercept perceivingEmptyObs (singletonMask2 (otherFin2 a0))
      (if rPos then Binary32.one else perceivingNegOne32)
  obtain ⟨a2, r3, hOut2⟩ :
      ∃ (a2 : Fin 2) (r3 : Acorn.R2A2Cap.WireState percW),
        r2a2CapWireFactory.step percW r2 p2 = (a2, r3) :=
    ⟨_, _, rfl⟩
  have hS2 := perc_step2 0 a0 rPos r2 hS1.2
  dsimp (config := { zetaHave := true }) only at hS2
  have hOut2' : r2a2CapWireFactory.step perceivingProbeWireInterface r2
      (perceivingProbePercept perceivingEmptyObs (singletonMask2 (otherFin2 a0))
        (if rPos then Binary32.one else perceivingNegOne32)) = (a2, r3) := hOut2
  rw [hOut2'] at hS2
  have hRun3 : M.run percR2A2Agent 3 = (.pWait3 a0, r3) := by
    refine Prod.ext ?_ ?_
    · rw [run_succ_fst M percR2A2Agent 2, hRun2]; cases rPos <;> rfl
    · rw [run_succ_snd M percR2A2Agent 2, hObs2, hRew2, congrArg Prod.snd hRun2]
      exact r2a2_perc_stream_act_snd_eq r2 perceivingEmptyObs (singletonMask2 (otherFin2 a0))
        (if rPos then 1 else -1) _ a2 r3 hRatRPos hOut2
  let p3 : PolyPercept percW.iface :=
    percPercept perceivingEmptyObs (singletonMask2 a0) Binary32.zero
  obtain ⟨a3, r4, hOut3⟩ :
      ∃ (a3 : Fin 2) (r4 : Acorn.R2A2Cap.WireState percW),
        r2a2CapWireFactory.step percW r3 p3 = (a3, r4) :=
    ⟨_, _, rfl⟩
  have hS3 := perc_step3 0 a0 rPos r3 hS2.2
  dsimp (config := { zetaHave := true }) only at hS3
  have hOut3' : r2a2CapWireFactory.step perceivingProbeWireInterface r3
      (perceivingProbePercept perceivingEmptyObs (singletonMask2 a0) Binary32.zero) =
      (a3, r4) := hOut3
  rw [hOut3'] at hS3
  have hRun4 : M.run percR2A2Agent 4 = (.pWait4 a0, r4) := by
    refine Prod.ext ?_ ?_
    · rw [run_succ_fst M percR2A2Agent 3, hRun3]; rfl
    · rw [run_succ_snd M percR2A2Agent 3, hRun3]
      exact r2a2_perc_stream_act_snd_eq r3 perceivingEmptyObs (singletonMask2 a0)
        0 _ a3 r4 ratToReward32_zero hOut3
  let p4 : PolyPercept percW.iface :=
    percPercept perceivingEmptyObs (singletonMask2 (otherFin2 a0)) Binary32.zero
  obtain ⟨a4, r5, hOut4⟩ :
      ∃ (a4 : Fin 2) (r5 : Acorn.R2A2Cap.WireState percW),
        r2a2CapWireFactory.step percW r4 p4 = (a4, r5) :=
    ⟨_, _, rfl⟩
  have hS4 := perc_step4 0 a0 rPos r4 hS3.2
  dsimp (config := { zetaHave := true }) only at hS4
  have hOut4' : r2a2CapWireFactory.step perceivingProbeWireInterface r4
      (perceivingProbePercept perceivingEmptyObs (singletonMask2 (otherFin2 a0)) Binary32.zero) =
      (a4, r5) := hOut4
  rw [hOut4'] at hS4
  have hM5 : (M.run percR2A2Agent 5).2 = r5 := by
    rw [run_succ_snd M percR2A2Agent 4, hRun4]
    exact r2a2_perc_stream_act_snd_eq r4 perceivingEmptyObs (singletonMask2 (otherFin2 a0))
      0 _ a4 r5 ratToReward32_zero hOut4
  change (percR2A2Agent.act (M.run percR2A2Agent 5).2
    ((perceivingStreamObsOf hasCue, ActionMask.all perceivingProbeInterface.maxActions), 0)).1 = _
  rw [hM5, r2a2_perc_stream_act_eq, ratToReward32_zero]
  have hPick := perc_step5_picks 0 a0 rPos hasCue v2Seed0_noExplore5 r5 hS4.2
  dsimp (config := { zetaHave := true }) only at hPick
  refine hPick.trans ?_
  dsimp only [rPos, perceivingGoalAction]
  rcases fin2_cases a0 with rfl | rfl <;> rcases fin2_cases t1 with rfl | rfl <;>
    cases hasCue <;> rfl

private structure PercInrBiasState (a2 : Fin 2)
    (st : Acorn.R2A2Cap.AgentState perceivingProbeWireInterface)
    (sig : Binary32) (armA armB : StreamArmState) : Prop where
  sigEq : st.sigmaR = sig
  wA : getB32 st.head.wBias a2.val = armA.w
  betaA : getB32 st.head.betaBias a2.val = armA.beta
  hA : getB32 st.head.hBias a2.val = armA.h
  vA : getB32 st.head.vBias a2.val = armA.v
  wB : getB32 st.head.wBias (otherFin2 a2).val = armB.w
  betaB : getB32 st.head.betaBias (otherFin2 a2).val = armB.beta
  hB : getB32 st.head.hBias (otherFin2 a2).val = armB.h
  vB : getB32 st.head.vBias (otherFin2 a2).val = armB.v

private theorem percEmptyObs_empty (mask : ActionMask perceivingProbeInterface.maxActions)
    (rew : Binary32) :
    (perceivingProbePercept perceivingEmptyObs mask rew).obs.tokens = [] ∧
      ∀ j : Fin perceivingProbeWireInterface.iface.maxScalars,
        (perceivingProbePercept perceivingEmptyObs mask rew).obs.scalarMask.get j = false :=
  ⟨rfl, fun j => by
    change (Vector.replicate 4 false)[j.val]'j.isLt = false
    exact Vector.getElem_replicate j.isLt⟩

private theorem percInrBias_step (a2 : Fin 2)
    (st : Acorn.R2A2Cap.AgentState percW)
    (mask : ActionMask perceivingProbeInterface.maxActions) (rew : Binary32)
    (sig : Binary32) (armA armB : StreamArmState)
    (hInv : ZeroObsInv percW st)
    (hBias : PercInrBiasState a2 st sig armA armB)
    (hCnt : st.stepCount < 399)
    (pr : PrevRecord percW.iface.maxActions.word.toNat)
    (hPr : st.prev = some pr) :
    let p : PolyPercept percW.iface := percPercept perceivingEmptyObs mask rew
    let res := r2a2CapWireFactory.step percW st p
    let act := (selectActionRawCosted (w := percW) defaultR2A2CapOps
      st.cfg st.head.wBias mask st.rng).val.1
    let qAct := getB32 st.head.wBias act.val
    let updA := streamStepArm sig armA rew qAct pr.qVal
    let updB := streamStepArm sig armB rew qAct pr.qVal
    res.1 = act ∧
    ZeroObsInv percW res.2 ∧
    res.2.rng = Rng.advance 2 st.rng ∧
    res.2.stepCount = st.stepCount + 1 ∧
    (∃ pr', res.2.prev = some pr' ∧ pr'.action = act ∧ pr'.qVal = qAct) ∧
    (pr.action = a2 → PercInrBiasState a2 res.2 updA.1 updA.2 armB) ∧
    (pr.action = otherFin2 a2 → PercInrBiasState a2 res.2 updB.1 armA updB.2) := by
  dsimp only
  let p : PolyPercept percW.iface := percPercept perceivingEmptyObs mask rew
  have hEmpty := percEmptyObs_empty mask rew
  have hStep := r2a2CapStep_zeroObs_inv percW st p hInv hCnt hEmpty.1 hEmpty.2
  have hEq : r2a2CapWireFactory.step percW st p = r2a2CapStep percW st p :=
    r2a2CapWireFactory_step_eq percW st p
  have hUpd := hStep.2.2.2.2.2.2 pr hPr
  dsimp only at hUpd
  refine ⟨by rw [hEq]; exact hStep.1, by rw [hEq]; exact hStep.2.1,
    by rw [hEq]; exact hStep.2.2.1, by rw [hEq]; exact hStep.2.2.2.1,
    by rw [hEq]; exact hStep.2.2.2.2.1, ?_, ?_⟩
  · intro hPrA
    have hNe : otherFin2 a2 ≠ pr.action := by rw [hPrA]; exact otherFin2_ne a2
    have hOth := hUpd.2.2.2.2.2 (otherFin2 a2) hNe
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hEq, hUpd.1, hBias.sigEq, hPrA, hBias.wA, hBias.betaA, hBias.hA, hBias.vA]; rfl
    · rw [hEq, ← hPrA, hUpd.2.1, hBias.sigEq, hPrA, hBias.wA, hBias.betaA, hBias.hA, hBias.vA]; rfl
    · rw [hEq, ← hPrA, hUpd.2.2.1, hBias.sigEq, hPrA, hBias.wA, hBias.betaA, hBias.hA, hBias.vA]
      rfl
    · rw [hEq, ← hPrA, hUpd.2.2.2.1, hBias.sigEq, hPrA, hBias.wA, hBias.betaA, hBias.hA, hBias.vA]
      rfl
    · rw [hEq, ← hPrA, hUpd.2.2.2.2.1, hBias.sigEq, hPrA, hBias.wA, hBias.betaA, hBias.hA,
        hBias.vA]
      rfl
    · rw [hEq, hOth.1, hBias.wB]
    · rw [hEq, hOth.2.1, hBias.betaB]
    · rw [hEq, hOth.2.2.1, hBias.hB]
    · rw [hEq, hOth.2.2.2, hBias.vB]
  · intro hPrB
    have hNe : a2 ≠ pr.action := by rw [hPrB]; exact (otherFin2_ne a2).symm
    have hOth := hUpd.2.2.2.2.2 a2 hNe
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hEq, hUpd.1, hBias.sigEq, hPrB, hBias.wB, hBias.betaB, hBias.hB, hBias.vB]; rfl
    · rw [hEq, hOth.1, hBias.wA]
    · rw [hEq, hOth.2.1, hBias.betaA]
    · rw [hEq, hOth.2.2.1, hBias.hA]
    · rw [hEq, hOth.2.2.2, hBias.vA]
    · rw [hEq, ← hPrB, hUpd.2.1, hBias.sigEq, hPrB, hBias.wB, hBias.betaB, hBias.hB, hBias.vB]; rfl
    · rw [hEq, ← hPrB, hUpd.2.2.1, hBias.sigEq, hPrB, hBias.wB, hBias.betaB, hBias.hB, hBias.vB]
      rfl
    · rw [hEq, ← hPrB, hUpd.2.2.2.1, hBias.sigEq, hPrB, hBias.wB, hBias.betaB, hBias.hB, hBias.vB]
      rfl
    · rw [hEq, ← hPrB, hUpd.2.2.2.2.1, hBias.sigEq, hPrB, hBias.wB, hBias.betaB, hBias.hB,
        hBias.vB]
      rfl

private theorem streamStepArm_zero_init :
    streamStepArm .zero streamInitArm .zero .zero .zero = (.zero, streamInitArm) := by
  decide +kernel

private theorem percInr_hit3_sep :
    let s3 := streamStepArm .zero streamInitArm Binary32.one .zero .zero
    streamCheckSep Binary32.zero s3.2.w = true := by decide +kernel

private theorem percInr_miss3_sep :
    let s3 := streamStepArm .zero streamInitArm Binary32.one.negate .zero .zero
    streamCheckSep s3.2.w Binary32.zero = true := by decide +kernel

private theorem percInr_hit5_sep :
    let s3 := streamStepArm .zero streamInitArm Binary32.one .zero .zero
    let s4 := streamStepArm s3.1 s3.2 .zero s3.2.w .zero
    let s5 := streamStepArm s4.1 s4.2 Binary32.one s4.2.w s3.2.w
    streamCheckSep Binary32.zero s5.2.w = true := by decide +kernel

private theorem percInr_miss5_sep :
    let s3 := streamStepArm .zero streamInitArm Binary32.one.negate .zero .zero
    let s4 := streamStepArm s3.1 s3.2 .zero .zero .zero
    let s5 := streamStepArm s4.1 streamInitArm Binary32.one .zero .zero
    streamCheckSep s4.2.w s5.2.w = true := by decide +kernel

private theorem v2Seed0_noExplore4 : seedExploresAt 4 v2SeedToRng 0 = false := by decide +kernel
private theorem v2Seed0_noExplore6 : seedExploresAt 6 v2SeedToRng 0 = false := by decide +kernel

private theorem percInr_select_of_sep (st : Acorn.R2A2Cap.AgentState perceivingProbeWireInterface)
    (win : Fin 2) (lo hi : Binary32) (k : Nat)
    (hCfg : st.cfg = Config.forWire perceivingProbeWireInterface)
    (hRng : st.rng = Rng.advance (2 * k) (v2SeedToRng 0))
    (hNoExp : seedExploresAt k v2SeedToRng 0 = false)
    (hWin : getB32 st.head.wBias win.val = hi)
    (hLose : getB32 st.head.wBias (otherFin2 win).val = lo)
    (hSep : streamCheckSep lo hi = true) :
    (selectActionRawCosted (w := perceivingProbeWireInterface) defaultR2A2CapOps st.cfg
      st.head.wBias (ActionMask.all perceivingProbeInterface.maxActions) st.rng).val.1 = win := by
  have hParts := streamCheckSep_parts perceivingProbeWireInterface hSep
  have hNoExp' : st.rng.nextF64.1.less
      (Conversion.widen (admitOp defaultR2A2CapOps st.cfg.epsilon)) = false := by
    rw [hRng, hCfg, cfgForWire_epsilon]
    have hAd : admitOp defaultR2A2CapOps defaultEpsilon = defaultInitialEpsilon32 := by
      unfold admitOp defaultR2A2CapOps defaultInitialEpsilon32; decide
    rw [hAd]; exact hNoExp
  refine selectActionRaw_picks_unique_argmax perceivingProbeWireInterface st.cfg st.head.wBias
    (ActionMask.all perceivingProbeInterface.maxActions) win st.rng hNoExp'
    (ActionMask.all_legal (iface := perceivingProbeInterface) win) ?_ ?_ ?_
  · rw [hWin, hCfg]; exact hParts.2.2.2.1
  · rw [hWin]; exact hParts.2.2.1
  · intro a _ hNe
    have hOth : a = otherFin2 win := (fin2_eq_or_eq_other win a).resolve_left hNe
    rw [hOth, hLose, hWin, hCfg]
    exact ⟨hParts.1, hParts.2.1, hParts.2.2.2.2⟩

private theorem v2WireFactory_perceivingStream_inr_a4_a6 (t1 t2 : Fin 2) :
    let A : AcornVerif.Intent.WorldInterface.Agent
        (WireStreamObs perceivingProbeWireInterface) (Fin 2) :=
      wireFactoryStreamAgent v2WireFactory perceivingProbeWireInterface rfl 0
    let obsE : WireStreamObs perceivingProbeWireInterface :=
      (perceivingEmptyObs, ActionMask.all perceivingProbeInterface.maxActions)
    (A.act ((perceivingStreamMember (.inr (t1, t2))).run A 4).2 (obsE, 0)).1 = t2 ∧
    (A.act ((perceivingStreamMember (.inr (t1, t2))).run A 6).2 (obsE, 0)).1 = t2 := by
  dsimp only
  rw [v2_perc_stream_act_eq_r2a2 (.inr (t1, t2)) 4, v2_perc_stream_act_eq_r2a2 (.inr (t1, t2)) 6]
  let M := perceivingStreamMember (.inr (t1, t2))
  let maskAll := ActionMask.all perceivingProbeInterface.maxActions
  let pE : PolyPercept percW.iface := percPercept perceivingEmptyObs maskAll Binary32.zero
  obtain ⟨r0, hR0⟩ : ∃ r : Acorn.R2A2Cap.WireState percW,
      r2a2CapWireFactory.init percW 0 = r := ⟨_, rfl⟩
  have hInv0 : ZeroObsInv percW r0 := hR0 ▸ r2a2CapInit_zeroObsInv percW 0
  have hF0 := r2a2CapInit_fields percW 0
  rw [hR0] at hF0
  have hStep0 := r2a2CapStep_zeroObs_inv percW r0 pE hInv0 (by rw [hF0.2.1]; decide)
    (percEmptyObs_empty maskAll Binary32.zero).1 (percEmptyObs_empty maskAll Binary32.zero).2
  obtain ⟨a0, r1, hOut0⟩ :
      ∃ (a : Fin 2) (r : Acorn.R2A2Cap.WireState percW),
        r2a2CapWireFactory.step percW r0 pE = (a, r) :=
    ⟨_, _, rfl⟩
  have hEq0 : r2a2CapStep percW r0 pE = (a0, r1) :=
    (r2a2CapWireFactory_step_eq percW r0 pE).symm.trans hOut0
  rw [hEq0] at hStep0
  have hSigHead1 := hStep0.2.2.2.2.2.1 hF0.2.2.2.2.1
  obtain ⟨pr1, hPr1, hPr1A, hPr1Q⟩ := hStep0.2.2.2.2.1
  have hPr1Q0 : pr1.qVal = .zero := by rw [hPr1Q]; exact hF0.2.2.2.2.2.2.2.2.1 _
  have hBias1 : PercInrBiasState a0 r1 .zero streamInitArm streamInitArm :=
    { sigEq := hSigHead1.1.trans hF0.2.2.2.1
      wA := by rw [hSigHead1.2]; exact hF0.2.2.2.2.2.2.2.2.1 _
      betaA := by rw [hSigHead1.2]; exact hF0.2.2.2.2.2.2.2.2.2.2.2.1 _ a0.isLt
      hA := by rw [hSigHead1.2]; exact hF0.2.2.2.2.2.2.2.2.2.1 _
      vA := by rw [hSigHead1.2]; exact hF0.2.2.2.2.2.2.2.2.2.2.1 _
      wB := by rw [hSigHead1.2]; exact hF0.2.2.2.2.2.2.2.2.1 _
      betaB := by rw [hSigHead1.2]; exact hF0.2.2.2.2.2.2.2.2.2.2.2.1 _ (otherFin2 a0).isLt
      hB := by rw [hSigHead1.2]; exact hF0.2.2.2.2.2.2.2.2.2.1 _
      vB := by rw [hSigHead1.2]; exact hF0.2.2.2.2.2.2.2.2.2.2.1 _ }
  have hM1 : (M.run percR2A2Agent 1).2 = r1 := by
    have hInit : percR2A2Agent.initial = r0 := hR0
    rw [run_succ_snd M percR2A2Agent 0]
    change (percR2A2Agent.act percR2A2Agent.initial ((perceivingEmptyObs, maskAll), 0)).2 = r1
    rw [hInit]
    exact r2a2_perc_stream_act_snd_eq r0 perceivingEmptyObs maskAll 0 _ a0 r1
      ratToReward32_zero hOut0
  have hCnt1 : r1.stepCount = 1 := by rw [hStep0.2.2.2.1, hF0.2.1]
  have hRng1 : r1.rng = Rng.advance 2 (v2SeedToRng 0) := by
    rw [hStep0.2.2.1, ← hR0, r2a2CapInit_rng]; rfl
  obtain ⟨a1, r2, hOut1⟩ :
      ∃ (a : Fin 2) (r : Acorn.R2A2Cap.WireState percW),
        r2a2CapWireFactory.step percW r1 pE = (a, r) :=
    ⟨_, _, rfl⟩
  have hStep1 := percInrBias_step a0 r1 maskAll Binary32.zero .zero streamInitArm streamInitArm
    hStep0.2.1 hBias1 (by rw [hCnt1]; decide) pr1 hPr1
  dsimp (config := { zetaHave := true }) only at hStep1
  rw [hOut1] at hStep1
  have hQ1 : getB32 r1.head.wBias (selectActionRawCosted (w := percW) defaultR2A2CapOps r1.cfg
      r1.head.wBias maskAll r1.rng).val.1.val = .zero := by
    rw [hSigHead1.2]; exact hF0.2.2.2.2.2.2.2.2.1 _
  have hBias2 : PercInrBiasState a0 r2 .zero streamInitArm streamInitArm := by
    have h := hStep1.2.2.2.2.2.1 (hPr1A.trans hStep0.1.symm)
    rw [hQ1, hPr1Q0, streamStepArm_zero_init] at h; exact h
  obtain ⟨pr2, hPr2, hPr2A, hPr2Q⟩ := hStep1.2.2.2.2.1
  have hPr2Q0 : pr2.qVal = .zero := hPr2Q.trans hQ1
  have hCnt2 : r2.stepCount = 2 := by rw [hStep1.2.2.2.1, hCnt1]
  have hRng2 : r2.rng = Rng.advance 4 (v2SeedToRng 0) := by
    rw [hStep1.2.2.1, hRng1, ← Rng.advance_add]
  have hM2 : (M.run percR2A2Agent 2).2 = r2 := by
    rw [run_succ_snd M percR2A2Agent 1, hM1]
    change (percR2A2Agent.act r1 ((perceivingEmptyObs, maskAll), 0)).2 = r2
    rw [r2a2_perc_stream_act_eq, ratToReward32_zero, hOut1]
  obtain ⟨a2, r3, hOut2⟩ :
      ∃ (a : Fin 2) (r : Acorn.R2A2Cap.WireState percW),
        r2a2CapWireFactory.step percW r2 pE = (a, r) :=
    ⟨_, _, rfl⟩
  have hBias2' : PercInrBiasState a2 r2 .zero streamInitArm streamInitArm := by
    rcases fin2_eq_or_eq_other a0 a2 with rfl | rfl
    · exact hBias2
    · exact ⟨hBias2.sigEq, hBias2.wB, hBias2.betaB, hBias2.hB, hBias2.vB,
        by rw [otherFin2_other]; exact hBias2.wA, by rw [otherFin2_other]; exact hBias2.betaA,
        by rw [otherFin2_other]; exact hBias2.hA, by rw [otherFin2_other]; exact hBias2.vA⟩
  have hStep2 := percInrBias_step a2 r2 maskAll Binary32.zero .zero streamInitArm streamInitArm
    hStep1.2.1 hBias2' (by rw [hCnt2]; decide) pr2 hPr2
  dsimp (config := { zetaHave := true }) only at hStep2
  rw [hOut2] at hStep2
  have hQ2 : getB32 r2.head.wBias (selectActionRawCosted (w := percW) defaultR2A2CapOps r2.cfg
      r2.head.wBias maskAll r2.rng).val.1.val = .zero := by
    rcases fin2_eq_or_eq_other a2 (selectActionRawCosted (w := percW) defaultR2A2CapOps r2.cfg
        r2.head.wBias maskAll r2.rng).val.1 with hE | hE
    · rw [hE]; exact hBias2'.wA
    · rw [hE]; exact hBias2'.wB
  have hBias3 : PercInrBiasState a2 r3 .zero streamInitArm streamInitArm := by
    rcases fin2_eq_or_eq_other a2 pr2.action with hE | hE
    · have h := hStep2.2.2.2.2.2.1 hE; rw [hQ2, hPr2Q0, streamStepArm_zero_init] at h; exact h
    · have h := hStep2.2.2.2.2.2.2 hE; rw [hQ2, hPr2Q0, streamStepArm_zero_init] at h; exact h
  obtain ⟨pr3, hPr3, hPr3A, hPr3Q⟩ := hStep2.2.2.2.2.1
  have hPr3A' : pr3.action = a2 := hPr3A.trans hStep2.1.symm
  have hPr3Q0 : pr3.qVal = .zero := hPr3Q.trans hQ2
  have hCnt3 : r3.stepCount = 3 := by rw [hStep2.2.2.2.1, hCnt2]
  have hRng3 : r3.rng = Rng.advance 6 (v2SeedToRng 0) := by
    rw [hStep2.2.2.1, hRng2, ← Rng.advance_add]
  have hRun3 : M.run percR2A2Agent 3 =
      (if a2 == t2 then .rProbeHit a2 else .rProbeMiss a2, r3) := by
    refine Prod.ext ?_ ?_
    · rw [run_succ_fst M percR2A2Agent 2]
      have hSt2 : (M.run percR2A2Agent 2).1 = .rAsk0 := rfl
      rw [hSt2, hM2]
      change M.step .rAsk0 (percR2A2Agent.act r2 ((perceivingEmptyObs, maskAll), 0)).1 = _
      rw [r2a2_perc_stream_act_eq, ratToReward32_zero, hOut2]; rfl
    · rw [run_succ_snd M percR2A2Agent 2]
      have hSt2 : (M.run percR2A2Agent 2).1 = .rAsk0 := rfl
      rw [hSt2, hM2]
      change (percR2A2Agent.act r2 ((perceivingEmptyObs, maskAll), 0)).2 = r3
      rw [r2a2_perc_stream_act_eq, ratToReward32_zero, hOut2]
  let hit : Bool := a2 == t2
  let rew3 : Binary32 := if hit then Binary32.one else Binary32.one.negate
  have hRew3 : ratToReward32 (M.reward (M.run percR2A2Agent 3).1) = rew3 := by
    rw [hRun3]; dsimp only [rew3, hit]
    by_cases hH : (a2 == t2) = true
    · simp only [hH]; exact ratToReward32_one
    · simp only [hH]; exact ratToReward32_negOne
  have hObs3 : M.observe (M.run percR2A2Agent 3).1 = (perceivingEmptyObs, singletonMask2 a2) := by
    rw [hRun3]
    by_cases hH : (a2 == t2) = true
    · simp only [hH]; rfl
    · simp only [hH]; rfl
  let p3 : PolyPercept percW.iface :=
    percPercept perceivingEmptyObs (singletonMask2 a2) rew3
  obtain ⟨a3, r4, hOut3⟩ :
      ∃ (a : Fin 2) (r : Acorn.R2A2Cap.WireState percW),
        r2a2CapWireFactory.step percW r3 p3 = (a, r) :=
    ⟨_, _, rfl⟩
  have hStep3 := percInrBias_step a2 r3 (singletonMask2 a2) rew3 .zero streamInitArm streamInitArm
    hStep2.2.1 hBias3 (by rw [hCnt3]; decide) pr3 hPr3
  dsimp (config := { zetaHave := true }) only at hStep3
  rw [hOut3] at hStep3
  have hSel3 : (selectActionRawCosted (w := percW) defaultR2A2CapOps r3.cfg r3.head.wBias
      (singletonMask2 a2) r3.rng).val.1 = a2 :=
    selectActionRaw_singleton percW r3.cfg r3.head.wBias (singletonMask2 a2) a2
      (fun x => perc_singleton_allowed a2 x) r3.rng
  have hQ3 : getB32 r3.head.wBias (selectActionRawCosted (w := percW) defaultR2A2CapOps r3.cfg
      r3.head.wBias (singletonMask2 a2) r3.rng).val.1.val = .zero := by
    rw [hSel3]; exact hBias3.wA
  let s3 := streamStepArm .zero streamInitArm rew3 .zero .zero
  have hBias4 : PercInrBiasState a2 r4 s3.1 s3.2 streamInitArm := by
    have h := hStep3.2.2.2.2.2.1 hPr3A'
    rw [hQ3, hPr3Q0] at h; exact h
  obtain ⟨pr4, hPr4, hPr4A, hPr4Q⟩ := hStep3.2.2.2.2.1
  have hPr4A' : pr4.action = a2 := hPr4A.trans hSel3
  have hPr4Q0 : pr4.qVal = .zero := hPr4Q.trans hQ3
  have hCnt4 : r4.stepCount = 4 := by rw [hStep3.2.2.2.1, hCnt3]
  have hRng4 : r4.rng = Rng.advance 8 (v2SeedToRng 0) := by
    rw [hStep3.2.2.1, hRng3, ← Rng.advance_add]
  have hRun4 : M.run percR2A2Agent 4 = (.rAsk, r4) := by
    refine Prod.ext ?_ ?_
    · rw [run_succ_fst M percR2A2Agent 3, hRun3]
      by_cases hH : (a2 == t2) = true
      · simp only [hH]; rfl
      · simp only [hH]; rfl
    · rw [run_succ_snd M percR2A2Agent 3, hObs3, congrArg Prod.snd hRun3]
      exact r2a2_perc_stream_act_snd_eq r3 perceivingEmptyObs (singletonMask2 a2)
        (M.reward (M.run percR2A2Agent 3).1) rew3 a3 r4 hRew3 hOut3
  have hM4 : (M.run percR2A2Agent 4).2 = r4 := congrArg Prod.snd hRun4
  obtain ⟨a4, r5, hOut4⟩ :
      ∃ (a : Fin 2) (r : Acorn.R2A2Cap.WireState percW),
        r2a2CapWireFactory.step percW r4 pE = (a, r) :=
    ⟨_, _, rfl⟩
  have hStep4 := percInrBias_step a2 r4 maskAll Binary32.zero s3.1 s3.2 streamInitArm
    hStep3.2.1 hBias4 (by rw [hCnt4]; decide) pr4 hPr4
  dsimp (config := { zetaHave := true }) only at hStep4
  rw [hOut4] at hStep4
  cases hHit : hit
  · have hT2 : otherFin2 a2 = t2 := by
      have hNe : a2 ≠ t2 := fun h => by
        have hT : hit = true := beq_iff_eq.mpr h
        rw [hHit] at hT; exact Bool.noConfusion hT
      exact (fin2_eq_or_eq_other a2 t2).resolve_left hNe.symm |>.symm
    have hRew3Eq : rew3 = Binary32.one.negate := by dsimp only [rew3]; rw [hHit]; rfl
    have hSel4 : (selectActionRawCosted (w := percW) defaultR2A2CapOps r4.cfg r4.head.wBias
        maskAll r4.rng).val.1 = otherFin2 a2 := by
      refine percInr_select_of_sep r4 (otherFin2 a2) s3.2.w Binary32.zero 4 hStep3.2.1.cfg_eq
        hRng4 v2Seed0_noExplore4 hBias4.wB (by rw [otherFin2_other]; exact hBias4.wA) ?_
      dsimp only [s3]; rw [hRew3Eq]; exact percInr_miss3_sep
    have hA4Eq : a4 = t2 := hStep4.1.trans (hSel4.trans hT2)
    have hAct4Res : (percR2A2Agent.act (M.run percR2A2Agent 4).2
        ((perceivingEmptyObs, maskAll), 0)).1 = t2 := by
      rw [hM4]
      exact (r2a2_perc_stream_act_fst_eq r4 perceivingEmptyObs maskAll 0 _ a4 r5
        ratToReward32_zero hOut4).trans hA4Eq
    have hQ4 : getB32 r4.head.wBias (selectActionRawCosted (w := percW) defaultR2A2CapOps r4.cfg
        r4.head.wBias maskAll r4.rng).val.1.val = .zero := by
      rw [hSel4]; exact hBias4.wB
    let s4 := streamStepArm s3.1 s3.2 .zero .zero .zero
    have hBias5 : PercInrBiasState a2 r5 s4.1 s4.2 streamInitArm := by
      have h := hStep4.2.2.2.2.2.1 hPr4A'
      rw [hQ4, hPr4Q0] at h; exact h
    obtain ⟨pr5, hPr5, hPr5A, hPr5Q⟩ := hStep4.2.2.2.2.1
    have hPr5A' : pr5.action = otherFin2 a2 := hPr5A.trans hSel4
    have hPr5Q0 : pr5.qVal = .zero := hPr5Q.trans hQ4
    have hCnt5 : r5.stepCount = 5 := by rw [hStep4.2.2.2.1, hCnt4]
    have hRng5 : r5.rng = Rng.advance 10 (v2SeedToRng 0) := by
      rw [hStep4.2.2.1, hRng4, ← Rng.advance_add]
    have hRun5 : M.run percR2A2Agent 5 = (.rHoldHit t2, r5) := by
      refine Prod.ext ?_ ?_
      · rw [run_succ_fst M percR2A2Agent 4, hRun4]
        change M.step .rAsk (percR2A2Agent.act r4 ((perceivingEmptyObs, maskAll), 0)).1 = _
        rw [r2a2_perc_stream_act_fst_eq r4 perceivingEmptyObs maskAll 0 _ a4 r5
          ratToReward32_zero hOut4, hA4Eq]
        simp [M, perceivingStreamMember]
      · rw [run_succ_snd M percR2A2Agent 4, hRun4]
        exact r2a2_perc_stream_act_snd_eq r4 perceivingEmptyObs maskAll 0 _ a4 r5
          ratToReward32_zero hOut4
    let p5 : PolyPercept percW.iface :=
      percPercept perceivingEmptyObs (singletonMask2 t2) Binary32.one
    obtain ⟨a5, r6, hOut5⟩ :
        ∃ (a : Fin 2) (r : Acorn.R2A2Cap.WireState percW),
          r2a2CapWireFactory.step percW r5 p5 = (a, r) :=
      ⟨_, _, rfl⟩
    have hStep5 := percInrBias_step a2 r5 (singletonMask2 t2) Binary32.one s4.1 s4.2 streamInitArm
      hStep4.2.1 hBias5 (by rw [hCnt5]; decide) pr5 hPr5
    dsimp (config := { zetaHave := true }) only at hStep5
    rw [hOut5] at hStep5
    have hSel5 : (selectActionRawCosted (w := percW) defaultR2A2CapOps r5.cfg r5.head.wBias
        (singletonMask2 t2) r5.rng).val.1 = otherFin2 a2 :=
      (selectActionRaw_singleton percW r5.cfg r5.head.wBias (singletonMask2 t2) t2
        (fun x => perc_singleton_allowed t2 x) r5.rng).trans hT2.symm
    have hQ5 : getB32 r5.head.wBias (selectActionRawCosted (w := percW) defaultR2A2CapOps r5.cfg
        r5.head.wBias (singletonMask2 t2) r5.rng).val.1.val = .zero := by
      rw [hSel5]; exact hBias5.wB
    let s5 := streamStepArm s4.1 streamInitArm Binary32.one .zero .zero
    have hBias6 : PercInrBiasState a2 r6 s5.1 s4.2 s5.2 := by
      have h := hStep5.2.2.2.2.2.2 hPr5A'
      rw [hQ5, hPr5Q0] at h; exact h
    have hRng6 : r6.rng = Rng.advance 12 (v2SeedToRng 0) := by
      rw [hStep5.2.2.1, hRng5, ← Rng.advance_add]
    have hM6 : (M.run percR2A2Agent 6).2 = r6 := by
      rw [run_succ_snd M percR2A2Agent 5, hRun5]
      exact r2a2_perc_stream_act_snd_eq r5 perceivingEmptyObs (singletonMask2 t2) 1 _ a5 r6
        ratToReward32_one hOut5
    have hStep6 := r2a2CapStep_zeroObs_inv percW r6 pE hStep5.2.1
      (by rw [hStep5.2.2.2.1, hCnt5]; decide)
      (percEmptyObs_empty maskAll Binary32.zero).1 (percEmptyObs_empty maskAll Binary32.zero).2
    have hSel6 : (selectActionRawCosted (w := percW) defaultR2A2CapOps r6.cfg r6.head.wBias
        maskAll r6.rng).val.1 = otherFin2 a2 := by
      refine percInr_select_of_sep r6 (otherFin2 a2) s4.2.w s5.2.w 6 hStep5.2.1.cfg_eq
        hRng6 v2Seed0_noExplore6 hBias6.wB (by rw [otherFin2_other]; exact hBias6.wA) ?_
      dsimp only [s5, s4, s3]; rw [hRew3Eq]; exact percInr_miss5_sep
    have hAct6Res : (percR2A2Agent.act (M.run percR2A2Agent 6).2
        ((perceivingEmptyObs, maskAll), 0)).1 = t2 := by
      rw [hM6, r2a2_perc_stream_act_eq, ratToReward32_zero, r2a2CapWireFactory_step_eq]
      exact hStep6.1.trans (hSel6.trans hT2)
    exact ⟨hAct4Res, hAct6Res⟩
  · have hT2 : a2 = t2 := beq_iff_eq.mp hHit
    have hRew3Eq : rew3 = Binary32.one := by dsimp only [rew3]; rw [hHit]; rfl
    have hSel4 : (selectActionRawCosted (w := percW) defaultR2A2CapOps r4.cfg r4.head.wBias
        maskAll r4.rng).val.1 = a2 := by
      refine percInr_select_of_sep r4 a2 Binary32.zero s3.2.w 4 hStep3.2.1.cfg_eq
        hRng4 v2Seed0_noExplore4 hBias4.wA hBias4.wB ?_
      dsimp only [s3]; rw [hRew3Eq]; exact percInr_hit3_sep
    have hA4Eq : a4 = t2 := hStep4.1.trans (hSel4.trans hT2)
    have hAct4Res : (percR2A2Agent.act (M.run percR2A2Agent 4).2
        ((perceivingEmptyObs, maskAll), 0)).1 = t2 := by
      rw [hM4]
      exact (r2a2_perc_stream_act_fst_eq r4 perceivingEmptyObs maskAll 0 _ a4 r5
        ratToReward32_zero hOut4).trans hA4Eq
    have hQ4 : getB32 r4.head.wBias (selectActionRawCosted (w := percW) defaultR2A2CapOps r4.cfg
        r4.head.wBias maskAll r4.rng).val.1.val = s3.2.w := by
      rw [hSel4]; exact hBias4.wA
    let s4 := streamStepArm s3.1 s3.2 .zero s3.2.w .zero
    have hBias5 : PercInrBiasState a2 r5 s4.1 s4.2 streamInitArm := by
      have h := hStep4.2.2.2.2.2.1 hPr4A'
      rw [hQ4, hPr4Q0] at h; exact h
    obtain ⟨pr5, hPr5, hPr5A, hPr5Q⟩ := hStep4.2.2.2.2.1
    have hPr5A' : pr5.action = a2 := hPr5A.trans hSel4
    have hPr5Q' : pr5.qVal = s3.2.w := hPr5Q.trans hQ4
    have hCnt5 : r5.stepCount = 5 := by rw [hStep4.2.2.2.1, hCnt4]
    have hRng5 : r5.rng = Rng.advance 10 (v2SeedToRng 0) := by
      rw [hStep4.2.2.1, hRng4, ← Rng.advance_add]
    have hRun5 : M.run percR2A2Agent 5 = (.rHoldHit t2, r5) := by
      refine Prod.ext ?_ ?_
      · rw [run_succ_fst M percR2A2Agent 4, hRun4]
        change M.step .rAsk (percR2A2Agent.act r4 ((perceivingEmptyObs, maskAll), 0)).1 = _
        rw [r2a2_perc_stream_act_fst_eq r4 perceivingEmptyObs maskAll 0 _ a4 r5
          ratToReward32_zero hOut4, hA4Eq]
        simp [M, perceivingStreamMember]
      · rw [run_succ_snd M percR2A2Agent 4, hRun4]
        exact r2a2_perc_stream_act_snd_eq r4 perceivingEmptyObs maskAll 0 _ a4 r5
          ratToReward32_zero hOut4
    let p5 : PolyPercept percW.iface :=
      percPercept perceivingEmptyObs (singletonMask2 t2) Binary32.one
    obtain ⟨a5, r6, hOut5⟩ :
        ∃ (a : Fin 2) (r : Acorn.R2A2Cap.WireState percW),
          r2a2CapWireFactory.step percW r5 p5 = (a, r) :=
      ⟨_, _, rfl⟩
    have hStep5 := percInrBias_step a2 r5 (singletonMask2 t2) Binary32.one s4.1 s4.2 streamInitArm
      hStep4.2.1 hBias5 (by rw [hCnt5]; decide) pr5 hPr5
    dsimp (config := { zetaHave := true }) only at hStep5
    rw [hOut5] at hStep5
    have hSel5 : (selectActionRawCosted (w := percW) defaultR2A2CapOps r5.cfg r5.head.wBias
        (singletonMask2 t2) r5.rng).val.1 = a2 :=
      (selectActionRaw_singleton percW r5.cfg r5.head.wBias (singletonMask2 t2) t2
        (fun x => perc_singleton_allowed t2 x) r5.rng).trans hT2.symm
    have hQ5 : getB32 r5.head.wBias (selectActionRawCosted (w := percW) defaultR2A2CapOps r5.cfg
        r5.head.wBias (singletonMask2 t2) r5.rng).val.1.val = s4.2.w := by
      rw [hSel5]; exact hBias5.wA
    let s5 := streamStepArm s4.1 s4.2 Binary32.one s4.2.w s3.2.w
    have hBias6 : PercInrBiasState a2 r6 s5.1 s5.2 streamInitArm := by
      have h := hStep5.2.2.2.2.2.1 hPr5A'
      rw [hQ5, hPr5Q'] at h; exact h
    have hRng6 : r6.rng = Rng.advance 12 (v2SeedToRng 0) := by
      rw [hStep5.2.2.1, hRng5, ← Rng.advance_add]
    have hM6 : (M.run percR2A2Agent 6).2 = r6 := by
      rw [run_succ_snd M percR2A2Agent 5, hRun5]
      exact r2a2_perc_stream_act_snd_eq r5 perceivingEmptyObs (singletonMask2 t2) 1 _ a5 r6
        ratToReward32_one hOut5
    have hStep6 := r2a2CapStep_zeroObs_inv percW r6 pE hStep5.2.1
      (by rw [hStep5.2.2.2.1, hCnt5]; decide)
      (percEmptyObs_empty maskAll Binary32.zero).1 (percEmptyObs_empty maskAll Binary32.zero).2
    have hSel6 : (selectActionRawCosted (w := percW) defaultR2A2CapOps r6.cfg r6.head.wBias
        maskAll r6.rng).val.1 = a2 := by
      refine percInr_select_of_sep r6 a2 Binary32.zero s5.2.w 6 hStep5.2.1.cfg_eq
        hRng6 v2Seed0_noExplore6 hBias6.wA hBias6.wB ?_
      dsimp only [s5, s4, s3]; rw [hRew3Eq]; exact percInr_hit5_sep
    have hAct6Res : (percR2A2Agent.act (M.run percR2A2Agent 6).2
        ((perceivingEmptyObs, maskAll), 0)).1 = t2 := by
      rw [hM6, r2a2_perc_stream_act_eq, ratToReward32_zero, r2a2CapWireFactory_step_eq]
      exact hStep6.1.trans (hSel6.trans hT2)
    exact ⟨hAct4Res, hAct6Res⟩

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
  have hBits := v2StateBits_ge_eight (AgentConfig.forWire perceivingProbeWireInterface)
  have hPow : 8 ≤ 2 ^ v2StateBits (AgentConfig.forWire perceivingProbeWireInterface) :=
    (by decide : 8 ≤ 2 ^ 8).trans (Nat.pow_le_pow_right (by decide) hBits)
  let code : Fin 4 × Bool → Nat := fun m => m.1.val * 2 + (if m.2 then 1 else 0)
  have hLt : ∀ m, code m < 8 := fun ⟨a, b⟩ => by
    have ha : a.val * 2 ≤ 6 := Nat.mul_le_mul_right 2 (Nat.le_of_lt_succ a.isLt)
    have hb : (if b then 1 else 0) < 2 := by cases b <;> decide
    dsimp only [code]
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hb _) (Nat.add_le_add_right ha 2)
  refine ⟨⟨fun m => ⟨code m, Nat.lt_of_lt_of_le (hLt m) hPow⟩, ?_⟩⟩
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
