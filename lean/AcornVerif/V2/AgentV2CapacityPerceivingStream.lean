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

private theorem rat_pos_30 : (0 : Rat) < 30 := by decide
private theorem rat_pos_1 : (0 : Rat) < 1 := by decide
private theorem rat_pos_16 : (0 : Rat) < 16 := by decide
private theorem rat_pos_inv128 : (0 : Rat) < 1 / 128 :=
  div_pos zero_lt_one (by decide : (0 : Rat) < 128)
private theorem rat_pos_inv16 : (0 : Rat) < 1 / 16 :=
  div_pos zero_lt_one (by decide : (0 : Rat) < 16)
private theorem rat_not_pos_zero : ¬ (0 : Rat) < 0 := lt_irrefl 0
private theorem rat_not_pos_neg30 : ¬ (0 : Rat) < -30 := by decide
private theorem rat_not_pos_neg16 : ¬ (0 : Rat) < -16 := by decide
private theorem rat_not_pos_neg1 : ¬ (0 : Rat) < -1 := by decide
private theorem rat_not_pos_negInv128 : ¬ (0 : Rat) < -(1 / 128) :=
  not_lt_of_ge (neg_nonpos.mpr (le_of_lt rat_pos_inv128))

private theorem rat_inv128_ne_int (n : Int) : (1 / 128 : Rat) ≠ (n : Rat) := by
  intro h
  have h2 : (1 : Rat) = (n : Rat) * 128 := by
    have := congrArg (· * (128 : Rat)) h
    rw [one_div_mul_cancel (by decide : (128 : Rat) ≠ 0)] at this
    exact this
  rw [← Int.cast_ofNat 128, ← Int.cast_mul, ← Int.cast_one] at h2
  have h3 : (1 : Int) = n * 128 := Int.cast_injective h2
  have hMod := congrArg (· % 128) h3
  rw [Int.mul_emod_left] at hMod
  exact absurd hMod (by decide)

private theorem rat_negInv128_ne_int (n : Int) : -(1 / 128 : Rat) ≠ (n : Rat) := fun h =>
  rat_inv128_ne_int (-n) (by rw [Int.cast_neg, ← h, neg_neg])

private theorem rat_inv128_ne_neg : (1 / 128 : Rat) ≠ -(1 / 128 : Rat) := fun h =>
  ne_of_gt rat_pos_inv128 (eq_zero_of_neg_eq h.symm)

private theorem rat_double_inv {a b : Nat} (ha : (a : Rat) ≠ 0) (hb : (b : Rat) ≠ 0)
    (heq : 2 * b = a) : (1 : Rat) / a + 1 / a = 1 / b := by
  rw [← add_div, div_eq_div_iff ha hb, one_mul, ← heq, Nat.cast_mul, Nat.cast_ofNat,
    one_add_one_eq_two]

private theorem rat_eight_inv128 :
    ((((1 / 128 : Rat) + 1 / 128) + (1 / 128 + 1 / 128)) +
     (((1 / 128 : Rat) + 1 / 128) + (1 / 128 + 1 / 128))) = 1 / 16 := by
  have h1 : (1 : Rat) / 128 + 1 / 128 = 1 / 64 :=
    rat_double_inv (a := 128) (b := 64) (by decide) (by decide) rfl
  have h2 : (1 : Rat) / 64 + 1 / 64 = 1 / 32 :=
    rat_double_inv (a := 64) (b := 32) (by decide) (by decide) rfl
  have h3 : (1 : Rat) / 32 + 1 / 32 = 1 / 16 :=
    rat_double_inv (a := 32) (b := 16) (by decide) (by decide) rfl
  rw [h1, h2, h3]

private theorem beq_false_iff {α : Type} [DecidableEq α] {a b : α} (h : a ≠ b) :
    (a == b) = false := beq_eq_false_iff_ne.mpr h

private theorem rat_inv128_ne (r : Rat) (n : Int) (hr : r = (n : Rat)) : (1 / 128 : Rat) ≠ r :=
  hr ▸ rat_inv128_ne_int n

private theorem rat_negInv128_ne (r : Rat) (n : Int) (hr : r = (n : Rat)) :
    -(1 / 128 : Rat) ≠ r := hr ▸ rat_negInv128_ne_int n

theorem ratToReward32_zero : ratToReward32 0 = Binary32.zero := by
  unfold ratToReward32
  rw [beq_false_iff (by decide : (0 : Rat) ≠ 30), beq_false_iff (by decide : (0 : Rat) ≠ -30),
    beq_false_iff (by decide : (0 : Rat) ≠ 16), beq_false_iff (by decide : (0 : Rat) ≠ -16),
    beq_false_iff (by decide : (0 : Rat) ≠ 1), beq_false_iff (by decide : (0 : Rat) ≠ -1),
    beq_false_iff (Ne.symm (rat_inv128_ne 0 0 rfl)),
    beq_false_iff (Ne.symm (rat_negInv128_ne 0 0 rfl))]
  rfl
theorem ratToReward32_30 : ratToReward32 30 = b32_30 := by decide
theorem ratToReward32_neg30 : ratToReward32 (-30) = b32_neg30 := by decide
theorem ratToReward32_16 : ratToReward32 16 = b32_16 := by decide
theorem ratToReward32_neg16 : ratToReward32 (-16) = b32_neg16 := by decide
theorem ratToReward32_one : ratToReward32 1 = Binary32.one := by decide
theorem ratToReward32_negOne : ratToReward32 (-1) = Binary32.one.negate := by decide
theorem ratToReward32_inv128 : ratToReward32 (1 / 128) = b32_inv128 := by
  unfold ratToReward32
  rw [beq_false_iff (rat_inv128_ne 30 30 rfl), beq_false_iff (rat_inv128_ne (-30) (-30) rfl),
    beq_false_iff (rat_inv128_ne 16 16 rfl), beq_false_iff (rat_inv128_ne (-16) (-16) rfl),
    beq_false_iff (rat_inv128_ne 1 1 rfl), beq_false_iff (rat_inv128_ne (-1) (-1) rfl),
    beq_self_eq_true]
  rfl
theorem ratToReward32_negInv128 : ratToReward32 (-(1 / 128)) = b32_negInv128 := by
  unfold ratToReward32
  rw [beq_false_iff (rat_negInv128_ne 30 30 rfl),
    beq_false_iff (rat_negInv128_ne (-30) (-30) rfl),
    beq_false_iff (rat_negInv128_ne 16 16 rfl),
    beq_false_iff (rat_negInv128_ne (-16) (-16) rfl),
    beq_false_iff (rat_negInv128_ne 1 1 rfl),
    beq_false_iff (rat_negInv128_ne (-1) (-1) rfl),
    beq_false_iff rat_inv128_ne_neg.symm, beq_self_eq_true]
  rfl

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

private abbrev f0 : Fin 2 := ⟨0, Nat.zero_lt_two⟩
private abbrev f1 : Fin 2 := ⟨1, Nat.one_lt_two⟩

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
  rcases fin2_cases x with rfl | rfl <;> rcases fin2_cases t with rfl | rfl
  · exact add_neg_cancel c
  · exact neg_add_cancel c
  · exact neg_add_cancel c
  · exact add_neg_cancel c

theorem ite_rat_le_pos (b : Bool) (c : Rat) (hc : 0 ≤ c) :
    (if b then c else -c) ≤ c := by
  cases b
  · exact neg_le_self hc
  · exact le_rfl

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

theorem perceivingStreamMember_rewardMatchesGoal (idx : PerceivingStreamIdx)
    (s : PerceivingStreamState) :
    0 < (perceivingStreamMember idx).reward s ↔ (perceivingStreamMember idx).goal s = true := by
  cases s with
  | pProbeHit _ | pFinalHit => exact ⟨fun _ => rfl, fun _ => rat_pos_30⟩
  | rsProbeHit1 _ => exact ⟨fun _ => rfl, fun _ => rat_pos_1⟩
  | rsProbeHit2 => exact ⟨fun _ => rfl, fun _ => rat_pos_16⟩
  | rsHoldHit2 => exact ⟨fun _ => rfl, fun _ => rat_pos_inv128⟩
  | pProbeMiss _ | pFinalMiss =>
    exact ⟨fun h => absurd h rat_not_pos_neg30, fun h => nomatch h⟩
  | pCue1 | rsProbeMiss2 =>
    exact ⟨fun h => absurd h rat_not_pos_neg16, fun h => nomatch h⟩
  | rsProbeMiss1 _ =>
    exact ⟨fun h => absurd h rat_not_pos_neg1, fun h => nomatch h⟩
  | rsHoldMiss2 =>
    exact ⟨fun h => absurd h rat_not_pos_negInv128, fun h => nomatch h⟩
  | pAsk | pInitCue | pCue0 | pCueAsk | pDone0 | pDone1 | rsAsk0 | rsAsk1 | rsAsk2 =>
    exact ⟨fun h => absurd h rat_not_pos_zero, fun h => nomatch h⟩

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
    rw [run_succ_fst, hObs0, h0]; cases hasCue <;> rfl
  have h2 : (M.run B 2).1 = .pCue0 := by
    rw [run_succ_fst, h1]; cases a0 == t1 <;> rfl
  have h3 : (M.run B 3).1 = .pCue1 := by
    rw [run_succ_fst, h2]; rfl
  have h4 : (M.run B 4).1 = if hasCue then .pCueAsk else .pAsk := by
    rw [run_succ_fst, h3]; rfl
  have hObs4 : (M.observe (M.run B 4).1, M.reward (M.run B 4).1) =
      ((perceivingStreamObsOf hasCue, ActionMask.all perceivingProbeInterface.maxActions), 0) := by
    rw [h4]; cases hasCue <;> rfl
  have h5 : (M.run B 5).1 =
      if hasCue then (if a4 == perceivingGoalAction (t1, hasCue) then .pFinalHit else .pFinalMiss)
      else (if a4 == t1 then .pProbeHit a4 else .pProbeMiss a4) := by
    rw [run_succ_fst, hObs4, h4]; cases hasCue <;> rfl
  have h6 : (M.run B 6).1 = if hasCue then .pDone0 else .pCue0 := by
    rw [run_succ_fst, h5]
    cases hasCue
    · rw [ite_eq_right Bool.false_ne_true]; cases a4 == t1 <;> rfl
    · rw [ite_eq_left rfl]; cases a4 == perceivingGoalAction (t1, true) <;> rfl
  have h7 : (M.run B 7).1 = if hasCue then .pDone1 else .pCue1 := by
    rw [run_succ_fst, h6]; cases hasCue <;> rfl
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
    rw [run_succ_fst, h1]; cases a0 == idx.1 <;> rfl
  have h3 : (M.run B 3).1 = if a2 == idx.2 then .rsProbeHit2 else .rsProbeMiss2 := by
    rw [run_succ_fst, h2]; rfl
  have h4 : (M.run B 4).1 = .rsAsk2 := by
    rw [run_succ_fst, h3]; cases a2 == idx.2 <;> rfl
  have h5 : (M.run B 5).1 = if a4 == idx.2 then .rsHoldHit2 else .rsHoldMiss2 := by
    rw [run_succ_fst, h4]; rfl
  have h6 : (M.run B 6).1 = .rsAsk2 := by
    rw [run_succ_fst, h5]; cases a4 == idx.2 <;> rfl
  have h7 : (M.run B 7).1 = if a6 == idx.2 then .rsHoldHit2 else .rsHoldMiss2 := by
    rw [run_succ_fst, h6]; rfl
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
  rw [sum_range8]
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
    · rw [ite_eq_right Bool.false_ne_true]; unfold perceivingGoalAction
      rw [hc, ite_eq_right Bool.false_ne_true]; cases a4 == idx.1 <;> rfl
    · rw [ite_eq_left rfl]; cases a4 == perceivingGoalAction idx <;> rfl
  have hR6 : M.reward (if idx.2 then .pDone0 else .pCue0) = 0 := by cases idx.2 <;> rfl
  have hR7 : M.reward (if idx.2 then .pDone1 else .pCue1) =
      if idx.2 then (0 : Rat) else -16 := by cases idx.2 <;> rfl
  rw [hR0, hR1, hR2, hR3, hR4, hR5, hR6, hR7, zero_add, zero_add, zero_add, zero_add, add_zero,
    ← add_assoc, ← add_assoc]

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
  rw [sum_range8]
  rw [h0, h1, h2, h3, h4, h5, h6, h7]
  have hR0 : M.reward .rsAsk0 = 0 := rfl
  have hR1 : M.reward (if a0 == idx.1 then .rsProbeHit1 a0 else .rsProbeMiss1 a0) =
      if a0 == idx.1 then (1 : Rat) else -1 := by cases a0 == idx.1 <;> rfl
  have hR2 : M.reward .rsAsk1 = 0 := rfl
  have hR3 : M.reward (if a2 == idx.2 then .rsProbeHit2 else .rsProbeMiss2) =
      if a2 == idx.2 then (16 : Rat) else -16 := by cases a2 == idx.2 <;> rfl
  have hR4 : M.reward .rsAsk2 = 0 := rfl
  have hR5 : M.reward (if a4 == idx.2 then .rsHoldHit2 else .rsHoldMiss2) =
      if a4 == idx.2 then (1 / 128 : Rat) else -(1 / 128) := by cases a4 == idx.2 <;> rfl
  have hR7 : M.reward (if a6 == idx.2 then .rsHoldHit2 else .rsHoldMiss2) =
      if a6 == idx.2 then (1 / 128 : Rat) else -(1 / 128) := by cases a6 == idx.2 <;> rfl
  rw [hR0, hR1, hR2, hR3, hR4, hR5, hR7, zero_add, zero_add, zero_add, zero_add, add_zero,
    ← add_assoc, ← add_assoc]

private theorem add_pair_swap (x1 y1 x2 y2 : Rat) :
    (x1 + y1) + (x2 + y2) = (x1 + x2) + (y1 + y2) := by
  rw [add_assoc, add_left_comm y1 x2, ← add_assoc]

private theorem perceiving_total_regroup
    (x0 x1 y0 y1 p0 p1 q0 q1 r0 r1 r2 r3 s0 s1 s2 s3 t0 t1 t2 t3 : Rat) :
    ((x0 + (-16) + p0 + (-16)) +
      ((x0 + (-16) + q0 + 0) +
      ((x1 + (-16) + p1 + (-16)) +
      (x1 + (-16) + q1 + 0)))) +
    ((y0 + r0 + s0 + t0) +
      ((y0 + r1 + s1 + t1) +
      ((y1 + r2 + s2 + t2) +
      (y1 + r3 + s3 + t3)))) =
    ((x0 + x1) + (x0 + x1)) + ((y0 + y1) + (y0 + y1)) + (-96 : Rat) +
    ((p0 + p1) + (q0 + q1)) + ((r0 + r1) + (r2 + r3)) +
    (((s0 + s1) + (s2 + s3)) + ((t0 + t1) + (t2 + t3))) := by
  have hL : ∀ a b c d : Rat, (a + (-16) + b + c) + (d + (-16) + 0) = _ := fun _ _ _ _ => rfl
  clear hL
  have hInl : (x0 + (-16) + p0 + (-16)) +
      ((x0 + (-16) + q0 + 0) + ((x1 + (-16) + p1 + (-16)) + (x1 + (-16) + q1 + 0))) =
      (((x0 + x1) + (x0 + x1)) + (-96 : Rat)) + ((p0 + p1) + (q0 + q1)) := by
    have h16 : (-16 : Rat) + (-16) = -32 := by
      change ((-16 : Int) : Rat) + (-16 : Int) = (-32 : Int); rw [← Int.cast_add]; rfl
    have h96 : ((-32 : Rat) + (-32)) + ((-16) + (-16)) = -96 := by
      change (((-32 : Int) : Rat) + (-32 : Int)) + (((-16 : Int) : Rat) + (-16 : Int)) = (-96 : Int)
      rw [← Int.cast_add, ← Int.cast_add, ← Int.cast_add]; rfl
    have hF : ∀ a b : Rat, a + (-16) + b + (-16) = (a + (-32)) + b := fun a b => by
      rw [add_assoc a (-16) b, add_comm (-16) b, ← add_assoc a b (-16), add_assoc (a + b),
        h16, add_right_comm]
    have hT : ∀ a b : Rat, a + (-16) + b + 0 = (a + (-16)) + b := fun a b => by
      rw [add_zero, add_right_comm]
    rw [hF, hT, hF, hT, add_left_comm (x0 + (-16) + q0), ← add_assoc (x0 + (-32) + p0),
      add_pair_swap (x0 + (-32)), add_pair_swap (x0 + (-16)), add_pair_swap,
      add_pair_swap x0 (-32), add_pair_swap x0 (-16), add_pair_swap (x0 + x1), h96]
  have hInr : (y0 + r0 + s0 + t0) +
      ((y0 + r1 + s1 + t1) + ((y1 + r2 + s2 + t2) + (y1 + r3 + s3 + t3))) =
      ((y0 + y1) + (y0 + y1)) + (((r0 + r1) + (r2 + r3)) +
        (((s0 + s1) + (s2 + s3)) + ((t0 + t1) + (t2 + t3)))) := by
    have h2 : ∀ a1 b1 c1 d1 a2 b2 c2 d2 : Rat,
        (a1 + b1 + c1 + d1) + (a2 + b2 + c2 + d2) =
          ((a1 + a2) + (b1 + b2)) + ((c1 + c2) + (d1 + d2)) := fun a1 b1 c1 d1 a2 b2 c2 d2 => by
      rw [add_assoc (a1 + b1), add_assoc (a2 + b2), add_pair_swap (a1 + b1),
        add_pair_swap a1, add_pair_swap c1]
    rw [← add_assoc (y0 + r0 + s0 + t0), h2 y0 r0 s0 t0 y0 r1 s1 t1, h2 y1 r2 s2 t2 y1 r3 s3 t3,
      add_pair_swap, add_pair_swap (y0 + y0), add_pair_swap (s0 + s1), add_pair_swap y0 y0 y1 y1,
      add_assoc ((y0 + y1) + (y0 + y1))]
  rw [hInl, hInr, add_pair_swap, add_right_comm ((x0 + x1) + (x0 + x1)) (-96),
    ← add_assoc, ← add_assoc, ← add_assoc, ← add_assoc]

private theorem rat_m96_add_120 : (-96 : Rat) + ((30 + 30) + (30 + 30)) = 24 := by
  change ((-96 : Int) : Rat) + (((30 : Int) + (30 : Int)) + ((30 : Int) + (30 : Int))) = (24 : Int)
  rw [← Int.cast_add, ← Int.cast_add, ← Int.cast_add]; rfl

private theorem add8_reassoc (a b c d e f g h : Rat) :
    a + (b + (c + (d + (e + (f + (g + h)))))) = (a + (b + (c + d))) + (e + (f + (g + h))) := by
  simp only [add_assoc]

private theorem perceivingStream_total_expand {AgentState : WireInterface → Type}
    (factory : PolyWireFactory AgentState)
    (B : AcornVerif.Intent.WorldInterface.Agent
      (WireStreamObs perceivingProbeWireInterface) (Fin 2)) :
    (perceivingStreamTrial factory).totalStreamReward B =
      (((List.range 8).map fun t => (perceivingStreamMember (.inl (f0, false))).reward
          ((perceivingStreamMember (.inl (f0, false))).run B t).1).sum +
        (((List.range 8).map fun t => (perceivingStreamMember (.inl (f0, true))).reward
          ((perceivingStreamMember (.inl (f0, true))).run B t).1).sum +
        (((List.range 8).map fun t => (perceivingStreamMember (.inl (f1, false))).reward
          ((perceivingStreamMember (.inl (f1, false))).run B t).1).sum +
        ((List.range 8).map fun t => (perceivingStreamMember (.inl (f1, true))).reward
          ((perceivingStreamMember (.inl (f1, true))).run B t).1).sum))) +
      (((List.range 8).map fun t =>
          (perceivingStreamMember (.inr (f0, f0))).reward
          ((perceivingStreamMember (.inr (f0, f0))).run B t).1).sum +
        (((List.range 8).map fun t =>
          (perceivingStreamMember (.inr (f0, f1))).reward
          ((perceivingStreamMember (.inr (f0, f1))).run B t).1).sum +
        (((List.range 8).map fun t =>
          (perceivingStreamMember (.inr (f1, f0))).reward
          ((perceivingStreamMember (.inr (f1, f0))).run B t).1).sum +
        ((List.range 8).map fun t =>
          (perceivingStreamMember (.inr (f1, f1))).reward
          ((perceivingStreamMember (.inr (f1, f1))).run B t).1).sum))) := by
  unfold StreamTrial.totalStreamReward StreamTrial.streamEarned StreamTrial.horizonSteps
    StreamTrial.stateAt
  simp only [perceivingStreamTrial, perceivingCounted, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero]
  exact add8_reassoc _ _ _ _ _ _ _ _

private theorem perceivingStream_total_formula {AgentState : WireInterface → Type}
    (factory : PolyWireFactory AgentState)
    (B : AcornVerif.Intent.WorldInterface.Agent
      (WireStreamObs perceivingProbeWireInterface) (Fin 2)) :
    let obsE : WireStreamObs perceivingProbeWireInterface :=
      (perceivingEmptyObs, ActionMask.all perceivingProbeInterface.maxActions)
    let obsOf (b : Bool) : WireStreamObs perceivingProbeWireInterface :=
      (perceivingStreamObsOf b, ActionMask.all perceivingProbeInterface.maxActions)
    let a0 := (B.act B.initial (obsE, 0)).1
    let act4 (i : Fin 2 × Bool) :=
      (B.act ((perceivingStreamMember (.inl i)).run B 4).2 (obsOf i.2, 0)).1
    let actR (i : Fin 2 × Fin 2) (t : Nat) :=
      (B.act ((perceivingStreamMember (.inr i)).run B t).2 (obsE, 0)).1
    let f30 (x y : Fin 2) : Rat := if x == y then 30 else -30
    let f1r (x y : Fin 2) : Rat := if x == y then 1 else -1
    let f16 (x y : Fin 2) : Rat := if x == y then 16 else -16
    let fH (x y : Fin 2) : Rat := if x == y then 1 / 128 else -(1 / 128)
    (perceivingStreamTrial factory).totalStreamReward B =
      ((f30 a0 f0 + f30 a0 f1) + (f30 a0 f0 + f30 a0 f1)) +
      ((f1r a0 f0 + f1r a0 f1) + (f1r a0 f0 + f1r a0 f1)) +
      (-96 : Rat) +
      ((f30 (act4 (f0, false)) f0 + f30 (act4 (f1, false)) f1) +
       (f30 (act4 (f0, true)) f1 + f30 (act4 (f1, true)) f0)) +
      ((f16 (actR (f0, f0) 2) f0 + f16 (actR (f0, f1) 2) f1) +
       (f16 (actR (f1, f0) 2) f0 + f16 (actR (f1, f1) 2) f1)) +
      (((fH (actR (f0, f0) 4) f0 + fH (actR (f0, f1) 4) f1) +
        (fH (actR (f1, f0) 4) f0 + fH (actR (f1, f1) 4) f1)) +
       ((fH (actR (f0, f0) 6) f0 + fH (actR (f0, f1) 6) f1) +
        (fH (actR (f1, f0) 6) f0 + fH (actR (f1, f1) 6) f1))) := by
  intro obsE obsOf a0 act4 actR f30 f1r f16 fH
  rw [perceivingStream_total_expand,
    perceivingStream_earned_inl (f0, false) B, perceivingStream_earned_inl (f0, true) B,
    perceivingStream_earned_inl (f1, false) B, perceivingStream_earned_inl (f1, true) B,
    perceivingStream_earned_inr (f0, f0) B, perceivingStream_earned_inr (f0, f1) B,
    perceivingStream_earned_inr (f1, f0) B, perceivingStream_earned_inr (f1, f1) B]
  exact perceiving_total_regroup
    (f30 a0 f0) (f30 a0 f1) (f1r a0 f0) (f1r a0 f1)
    (f30 (act4 (f0, false)) f0) (f30 (act4 (f1, false)) f1)
    (f30 (act4 (f0, true)) f1) (f30 (act4 (f1, true)) f0)
    (f16 (actR (f0, f0) 2) f0) (f16 (actR (f0, f1) 2) f1)
    (f16 (actR (f1, f0) 2) f0) (f16 (actR (f1, f1) 2) f1)
    (fH (actR (f0, f0) 4) f0) (fH (actR (f0, f1) 4) f1)
    (fH (actR (f1, f0) 4) f0) (fH (actR (f1, f1) 4) f1)
    (fH (actR (f0, f0) 6) f0) (fH (actR (f0, f1) 6) f1)
    (fH (actR (f1, f0) 6) f0) (fH (actR (f1, f1) 6) f1)

private theorem perceivingStream_inr_pre (t1 : Fin 2)
    (B : AcornVerif.Intent.WorldInterface.Agent
      (WireStreamObs perceivingProbeWireInterface) (Fin 2)) :
    ((perceivingStreamMember (.inr (t1, f0))).run B 2).2 =
      ((perceivingStreamMember (.inr (t1, f1))).run B 2).2 ∧
    ((perceivingStreamMember (.inr (t1, f0))).run B 3).2 =
      ((perceivingStreamMember (.inr (t1, f1))).run B 3).2 := by
  have hRun1 : (perceivingStreamMember (.inr (t1, f0))).run B 1 =
      (perceivingStreamMember (.inr (t1, f1))).run B 1 := rfl
  have hRun2 : (perceivingStreamMember (.inr (t1, f0))).run B 2 =
      (perceivingStreamMember (.inr (t1, f1))).run B 2 := by
    change (perceivingStreamMember (.inr (t1, f0))).next B
      ((perceivingStreamMember (.inr (t1, f0))).run B 1) =
      (perceivingStreamMember (.inr (t1, f1))).next B
      ((perceivingStreamMember (.inr (t1, f1))).run B 1)
    rw [hRun1]
    have hS1 := (perceivingStream_run_shape_inr (t1, f1) B).2.1
    unfold Member.next; rw [hS1]; cases _ == t1 <;> rfl
  have hMem2 : ((perceivingStreamMember (.inr (t1, f0))).run B 2).2 =
      ((perceivingStreamMember (.inr (t1, f1))).run B 2).2 :=
    congrArg Prod.snd hRun2
  refine ⟨hMem2, ?_⟩
  have hS20 := (perceivingStream_run_shape_inr (t1, f0) B).2.2.1
  have hS21 := (perceivingStream_run_shape_inr (t1, f1) B).2.2.1
  change (B.act ((perceivingStreamMember (.inr (t1, f0))).run B 2).2
    ((perceivingStreamMember (.inr (t1, f0))).observe
      ((perceivingStreamMember (.inr (t1, f0))).run B 2).1,
    (perceivingStreamMember (.inr (t1, f0))).reward
      ((perceivingStreamMember (.inr (t1, f0))).run B 2).1)).2 =
    (B.act ((perceivingStreamMember (.inr (t1, f1))).run B 2).2
    ((perceivingStreamMember (.inr (t1, f1))).observe
      ((perceivingStreamMember (.inr (t1, f1))).run B 2).1,
    (perceivingStreamMember (.inr (t1, f1))).reward
      ((perceivingStreamMember (.inr (t1, f1))).run B 2).1)).2
  rw [hMem2, hS20, hS21]; rfl

theorem perceivingStream_keepsNothing_total {AgentState : WireInterface → Type}
    (factory : PolyWireFactory AgentState)
    (B : AcornVerif.Intent.WorldInterface.Agent
      (WireStreamObs perceivingProbeWireInterface) (Fin 2))
    (hK : KeepsNothing B) :
    (perceivingStreamTrial factory).totalStreamReward B = -96 := by
  rw [perceivingStream_total_formula factory B]
  dsimp only
  have hInl4F := keepsNothing_memory_eq (perceivingStreamMember (.inl (f0, false)))
    (perceivingStreamMember (.inl (f1, false))) B hK 4
  have hInl4T := keepsNothing_memory_eq (perceivingStreamMember (.inl (f0, true)))
    (perceivingStreamMember (.inl (f1, true))) B hK 4
  have hInr20 := keepsNothing_memory_eq (perceivingStreamMember (.inr (f0, f0)))
    (perceivingStreamMember (.inr (f0, f1))) B hK 2
  have hInr21 := keepsNothing_memory_eq (perceivingStreamMember (.inr (f1, f0)))
    (perceivingStreamMember (.inr (f1, f1))) B hK 2
  have hInr40 := keepsNothing_memory_eq (perceivingStreamMember (.inr (f0, f0)))
    (perceivingStreamMember (.inr (f0, f1))) B hK 4
  have hInr41 := keepsNothing_memory_eq (perceivingStreamMember (.inr (f1, f0)))
    (perceivingStreamMember (.inr (f1, f1))) B hK 4
  have hInr60 := keepsNothing_memory_eq (perceivingStreamMember (.inr (f0, f0)))
    (perceivingStreamMember (.inr (f0, f1))) B hK 6
  have hInr61 := keepsNothing_memory_eq (perceivingStreamMember (.inr (f1, f0)))
    (perceivingStreamMember (.inr (f1, f1))) B hK 6
  rw [← hInl4F, ← hInl4T, ← hInr20, ← hInr21, ← hInr40, ← hInr41, ← hInr60, ← hInr61]
  rw [add_comm (if (B.act ((perceivingStreamMember (.inl (f0, true))).run B 4).2 _).1 == f1
      then (30 : Rat) else -30)]
  rw [fin2_pair_sum_zero 30, fin2_pair_sum_zero 1, fin2_pair_sum_zero 30, fin2_pair_sum_zero 30,
    fin2_pair_sum_zero 16, fin2_pair_sum_zero 16, fin2_pair_sum_zero (1 / 128),
    fin2_pair_sum_zero (1 / 128), fin2_pair_sum_zero (1 / 128), fin2_pair_sum_zero (1 / 128)]
  simp only [add_zero, zero_add]

theorem perceivingStream_freezes3_total_le {AgentState : WireInterface → Type}
    (factory : PolyWireFactory AgentState)
    (B : AcornVerif.Intent.WorldInterface.Agent
      (WireStreamObs perceivingProbeWireInterface) (Fin 2))
    (hFroz : FreezesOnTrial (perceivingStreamTrial factory) B 3) :
    (perceivingStreamTrial factory).totalStreamReward B ≤ 24 := by
  have hMemEq : ∀ (t1 : Fin 2) (later : Nat),
      ((perceivingStreamMember (.inr (t1, f0))).run B (3 + later)).2 =
        ((perceivingStreamMember (.inr (t1, f1))).run B (3 + later)).2 := by
    intro t1 later
    have hIn : Sum.inr (t1, f0) ∈ perceivingCounted := by
      rcases fin2_cases t1 with rfl | rfl <;> decide
    obtain ⟨adv, law⟩ := hFroz (.inr (t1, f0)) hIn
    have hMem3 := (perceivingStream_inr_pre t1 B).2
    have h1 := freezesAfterMemory_memoryAt (perceivingStreamMember (.inr (t1, f0))) B 3 law later
    have hLaw1 : ∀ (k : Nat) (g : WireStreamObs perceivingProbeWireInterface × Rat),
        (B.act (advanceIter adv
          ((perceivingStreamMember (.inr (t1, f1))).run B 3).2 k) g).2 =
          adv (advanceIter adv
            ((perceivingStreamMember (.inr (t1, f1))).run B 3).2 k) := by
      rw [← hMem3]; exact law
    have h2 := freezesAfterMemory_memoryAt (perceivingStreamMember (.inr (t1, f1))) B 3 hLaw1 later
    rw [h1, h2, hMem3]
  rw [perceivingStream_total_formula factory B]
  dsimp only
  rw [← (perceivingStream_inr_pre f0 B).1, ← (perceivingStream_inr_pre f1 B).1,
    ← hMemEq f0 1, ← hMemEq f1 1, ← hMemEq f0 3, ← hMemEq f1 3]
  rw [fin2_pair_sum_zero 30, fin2_pair_sum_zero 1, fin2_pair_sum_zero 16, fin2_pair_sum_zero 16,
    fin2_pair_sum_zero (1 / 128), fin2_pair_sum_zero (1 / 128),
    fin2_pair_sum_zero (1 / 128), fin2_pair_sum_zero (1 / 128)]
  simp only [add_zero, zero_add]
  have h30 : (0 : Rat) ≤ 30 := by decide
  refine (add_le_add le_rfl (add_le_add
    (add_le_add (ite_rat_le_pos _ 30 h30) (ite_rat_le_pos _ 30 h30))
    (add_le_add (ite_rat_le_pos _ 30 h30) (ite_rat_le_pos _ 30 h30)))).trans
    (le_of_eq rat_m96_add_120)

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
    match u, hu with
    | 0, _ => rw [h0F, h0T]; rfl
    | 1, _ => rw [h1F, h1T]; rfl
    | 2, _ => rw [h2F, h2T]; rfl
    | 3, _ => rw [h3F, h3T]; rfl
    | 4, _ => rw [h4F, h4T]; rfl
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
  rw [perceivingStream_total_formula factory B]
  dsimp only
  rw [← hAct4Eq f0, ← hAct4Eq f1,
    ← (perceivingStream_inr_pre f0 B).1, ← (perceivingStream_inr_pre f1 B).1]
  have hSwap : ∀ a b c d : Rat, (a + b) + (c + d) = (a + c) + (d + b) := fun a b c d => by
    rw [add_assoc a, add_left_comm b c, add_comm b d, ← add_assoc a]
  rw [hSwap (if (B.act ((perceivingStreamMember (.inl (f0, false))).run B 4).2 _).1 == f0
      then (30 : Rat) else -30)]
  rw [fin2_pair_sum_zero 30, fin2_pair_sum_zero 1, fin2_pair_sum_zero 30, fin2_pair_sum_zero 30,
    fin2_pair_sum_zero 16, fin2_pair_sum_zero 16]
  simp only [add_zero, zero_add]
  have hC : (0 : Rat) ≤ 1 / 128 := le_of_lt rat_pos_inv128
  refine (add_le_add le_rfl (add_le_add
    (add_le_add (add_le_add (ite_rat_le_pos _ (1 / 128) hC) (ite_rat_le_pos _ (1 / 128) hC))
      (add_le_add (ite_rat_le_pos _ (1 / 128) hC) (ite_rat_le_pos _ (1 / 128) hC)))
    (add_le_add (add_le_add (ite_rat_le_pos _ (1 / 128) hC) (ite_rat_le_pos _ (1 / 128) hC))
      (add_le_add (ite_rat_le_pos _ (1 / 128) hC) (ite_rat_le_pos _ (1 / 128) hC))))).trans
    (le_of_eq (by rw [rat_eight_inv128]))

private theorem poly_loop_succ {I : PolyInterface} (W : PolyWorld I) (P : PolyAgent I)
    (s₀ : W.State) (t : Nat) :
    PolyKernel.loop W P s₀ (t + 1) =
      (W.step (PolyKernel.loop W P s₀ t).1 (P.act (PolyKernel.loop W P s₀ t).2
        (W.percept (PolyKernel.loop W P s₀ t).1)).1,
       (P.act (PolyKernel.loop W P s₀ t).2
        (W.percept (PolyKernel.loop W P s₀ t).1)).2) := rfl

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
  obtain ⟨hS0, hS1, hS2, hS3, _, _, _, _⟩ := perceivingStream_run_shape_inl (t1, hasCue) A
  let a0 : Fin 2 := (A.act A.initial
    ((perceivingEmptyObs, ActionMask.all perceivingProbeInterface.maxActions), 0)).1
  have hO0 : (M.observe (M.run A 0).1, M.reward (M.run A 0).1) =
      ((perceivingEmptyObs, ActionMask.all perceivingProbeInterface.maxActions), 0) := by
    rw [hS0]; cases hasCue <;> rfl
  have hPer0 : (⟨(M.observe (M.run A 0).1).1, (M.observe (M.run A 0).1).2,
      ratToReward32 (M.reward (M.run A 0).1), Vector.replicate 0 Binary32.zero⟩ :
      PolyPercept perceivingProbeInterface) = W.percept perceivingProbeStart := by
    rw [hS0]
    cases hasCue <;>
      exact congrArg (perceivingProbePercept perceivingEmptyObs
        (ActionMask.all perceivingProbeInterface.maxActions)) ratToReward32_zero
  have hAct0 : A.act A.initial (M.observe (M.run A 0).1, M.reward (M.run A 0).1) =
      P.act P.initial (W.percept perceivingProbeStart) := by
    rw [hActEq, hPer0]; rfl
  have hA0Poly : (P.act P.initial (W.percept perceivingProbeStart)).1 = a0 :=
    (congrArg Prod.fst hAct0.symm).trans (congrArg (fun g => (A.act A.initial g).1) hO0)
  have hL1 : PolyKernel.loop W P perceivingProbeStart 1 = ((1, a0), (M.run A 1).2) := by
    rw [poly_loop_succ W P perceivingProbeStart 0, run_succ_snd M A 0]
    change (W.step perceivingProbeStart
      (P.act P.initial (W.percept perceivingProbeStart)).1,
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
      exact congrArg (perceivingProbePercept perceivingEmptyObs (singletonMask2 (otherFin2 a0)))
        ratToReward32_30
    · have hBeq : ¬ (a0 == t1) = true := fun h => hEq (beq_iff_eq.mp h)
      dsimp only [M, W, perceivingStreamMember, perceivingProbeWorld, perceivingProbePercept]
      rw [ite_eq_right hBeq, ite_eq_right hEq]
      exact congrArg (perceivingProbePercept perceivingEmptyObs (singletonMask2 (otherFin2 a0)))
        ratToReward32_neg30
  have hL2 : PolyKernel.loop W P perceivingProbeStart 2 = ((2, a0), (M.run A 2).2) := by
    rw [poly_loop_succ W P perceivingProbeStart 1, run_succ_snd M A 1, hL1]
    dsimp only; rw [← hPer1, hActEq]; rfl
  have hPer2 : (⟨(M.observe (M.run A 2).1).1, (M.observe (M.run A 2).1).2,
      ratToReward32 (M.reward (M.run A 2).1), Vector.replicate 0 Binary32.zero⟩ :
      PolyPercept perceivingProbeInterface) = W.percept (2, a0) := by
    rw [hS2]
    cases hasCue <;>
      exact congrArg (perceivingProbePercept _
        (ActionMask.all perceivingProbeInterface.maxActions)) ratToReward32_zero
  have hL3 : PolyKernel.loop W P perceivingProbeStart 3 = ((3, a0), (M.run A 3).2) := by
    rw [poly_loop_succ W P perceivingProbeStart 2, run_succ_snd M A 2, hL2]
    dsimp only; rw [← hPer2, hActEq]; rfl
  have hPer3 : (⟨(M.observe (M.run A 3).1).1, (M.observe (M.run A 3).1).2,
      ratToReward32 (M.reward (M.run A 3).1), Vector.replicate 0 Binary32.zero⟩ :
      PolyPercept perceivingProbeInterface) = W.percept (3, a0) := by
    rw [hS3]
    cases hasCue <;>
      exact congrArg (perceivingProbePercept _
        (ActionMask.all perceivingProbeInterface.maxActions)) ratToReward32_neg16
  have hL4 : PolyKernel.loop W P perceivingProbeStart 4 = ((4, a0), (M.run A 4).2) := by
    rw [poly_loop_succ W P perceivingProbeStart 3, run_succ_snd M A 3, hL3]
    dsimp only; rw [← hPer3, hActEq]; rfl
  have hPer4 : (⟨perceivingStreamObsOf hasCue,
      ActionMask.all perceivingProbeInterface.maxActions,
      ratToReward32 0, Vector.replicate 0 Binary32.zero⟩ :
      PolyPercept perceivingProbeInterface) = W.percept (4, a0) := by
    cases hasCue <;>
      exact congrArg (perceivingProbePercept _
        (ActionMask.all perceivingProbeInterface.maxActions)) ratToReward32_zero
  unfold PolyKernel.actionAt PolyKernel.memoryAt PolyKernel.perceptAt PolyKernel.stateAt
  rw [hL4, ← hPer4, hActEq]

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
  have hM1 : (M.run A 1).2 =
      (step probeCfg init perceivingEmptyObs Binary32.zero allM sigs).2.1 := by
    rw [run_succ_snd M A 0]; exact congrArg Prod.snd hAct0
  have hAct1 : A.act (M.run A 1).2 (M.observe (M.run A 1).1, M.reward (M.run A 1).1) =
      ((step probeCfg (M.run A 1).2 perceivingEmptyObs
          (if a0 = t1 then Binary32.one else Binary32.one.negate)
          (singletonMask2 (otherFin2 a0)) sigs).1,
       (step probeCfg (M.run A 1).2 perceivingEmptyObs
          (if a0 = t1 then Binary32.one else Binary32.one.negate)
          (singletonMask2 (otherFin2 a0)) sigs).2.1) := by
    by_cases hEq : a0 = t1
    · rw [show (M.run A 1).1 = .rsProbeHit1 a0 by rw [hS1, beq_iff_eq.mpr hEq]; rfl]
      exact (hActStep _ _ _ 1).trans (by rw [ratToReward32_one, ite_eq_left hEq])
    · rw [show (M.run A 1).1 = .rsProbeMiss1 a0 by rw [hS1, beq_false_of_ne hEq]; rfl]
      exact (hActStep _ _ _ (-1)).trans (by rw [ratToReward32_negOne, ite_eq_right hEq])
  have hM2 : (M.run A 2).2 = (step probeCfg (M.run A 1).2 perceivingEmptyObs
      (if a0 = t1 then Binary32.one else Binary32.one.negate)
      (singletonMask2 (otherFin2 a0)) sigs).2.1 := by
    rw [run_succ_snd M A 1]; exact congrArg Prod.snd hAct1
  have hAct2 : A.act (M.run A 2).2 ((perceivingEmptyObs, allM), 0) =
      ((step probeCfg (M.run A 2).2 perceivingEmptyObs Binary32.zero allM sigs).1,
       (step probeCfg (M.run A 2).2 perceivingEmptyObs Binary32.zero allM sigs).2.1) := by
    exact (hActStep _ _ _ 0).trans (by rw [ratToReward32_zero])
  let a2 : Fin 2 := (A.act (M.run A 2).2
    ((perceivingEmptyObs, ActionMask.all perceivingProbeInterface.maxActions), 0)).1
  have hA2 : a2 = (step probeCfg (M.run A 2).2 perceivingEmptyObs Binary32.zero allM sigs).1 :=
    congrArg Prod.fst hAct2
  have hM3 : (M.run A 3).2 =
      (step probeCfg (M.run A 2).2 perceivingEmptyObs Binary32.zero allM sigs).2.1 := by
    rw [run_succ_snd M A 2, hS2]; exact congrArg Prod.snd hAct2
  have hAct3 : A.act (M.run A 3).2 (M.observe (M.run A 3).1, M.reward (M.run A 3).1) =
      ((step probeCfg (M.run A 3).2 perceivingEmptyObs
          (if a2 = t2 then b32_16 else b32_neg16) allM sigs).1,
       (step probeCfg (M.run A 3).2 perceivingEmptyObs
          (if a2 = t2 then b32_16 else b32_neg16) allM sigs).2.1) := by
    by_cases hEq : a2 = t2
    · rw [show (M.run A 3).1 = .rsProbeHit2 by rw [hS3, beq_iff_eq.mpr hEq]; rfl]
      exact (hActStep (M.run A 3).2 perceivingEmptyObs allM 16).trans
        (by rw [ratToReward32_16, ite_eq_left hEq])
    · rw [show (M.run A 3).1 = .rsProbeMiss2 by rw [hS3, beq_false_of_ne hEq]; rfl]
      exact (hActStep (M.run A 3).2 perceivingEmptyObs allM (-16)).trans
        (by rw [ratToReward32_neg16, ite_eq_right hEq])
  have hA3 : (A.act (M.run A 3).2 (M.observe (M.run A 3).1, M.reward (M.run A 3).1)).1 =
      (step probeCfg (M.run A 3).2 perceivingEmptyObs
        (if a2 = t2 then b32_16 else b32_neg16) allM sigs).1 := congrArg Prod.fst hAct3
  have hM4 : (M.run A 4).2 = (step probeCfg (M.run A 3).2 perceivingEmptyObs
      (if a2 = t2 then b32_16 else b32_neg16) allM sigs).2.1 := by
    rw [run_succ_snd M A 3]; exact congrArg Prod.snd hAct3
  have hAct4 : A.act (M.run A 4).2 ((perceivingEmptyObs, allM), 0) =
      ((step probeCfg (M.run A 4).2 perceivingEmptyObs Binary32.zero allM sigs).1,
       (step probeCfg (M.run A 4).2 perceivingEmptyObs Binary32.zero allM sigs).2.1) := by
    exact (hActStep _ _ _ 0).trans (by rw [ratToReward32_zero])
  let a4 : Fin 2 := (A.act (M.run A 4).2
    ((perceivingEmptyObs, ActionMask.all perceivingProbeInterface.maxActions), 0)).1
  have hA4 : a4 = (step probeCfg (M.run A 4).2 perceivingEmptyObs Binary32.zero allM sigs).1 :=
    congrArg Prod.fst hAct4
  have hM5 : (M.run A 5).2 =
      (step probeCfg (M.run A 4).2 perceivingEmptyObs Binary32.zero allM sigs).2.1 := by
    rw [run_succ_snd M A 4, hS4]; exact congrArg Prod.snd hAct4
  have hAct5 : A.act (M.run A 5).2 (M.observe (M.run A 5).1, M.reward (M.run A 5).1) =
      ((step probeCfg (M.run A 5).2 perceivingEmptyObs
          (if a4 = t2 then b32_inv128 else b32_negInv128) allM sigs).1,
       (step probeCfg (M.run A 5).2 perceivingEmptyObs
          (if a4 = t2 then b32_inv128 else b32_negInv128) allM sigs).2.1) := by
    by_cases hEq : a4 = t2
    · rw [show (M.run A 5).1 = .rsHoldHit2 by rw [hS5, beq_iff_eq.mpr hEq]; rfl]
      exact (hActStep (M.run A 5).2 perceivingEmptyObs allM (1 / 128)).trans
        (by rw [ratToReward32_inv128, ite_eq_left hEq])
    · rw [show (M.run A 5).1 = .rsHoldMiss2 by rw [hS5, beq_false_of_ne hEq]; rfl]
      exact (hActStep (M.run A 5).2 perceivingEmptyObs allM (-(1 / 128))).trans
        (by rw [ratToReward32_negInv128, ite_eq_right hEq])
  have hA5 : (A.act (M.run A 5).2 (M.observe (M.run A 5).1, M.reward (M.run A 5).1)).1 =
      (step probeCfg (M.run A 5).2 perceivingEmptyObs
        (if a4 = t2 then b32_inv128 else b32_negInv128) allM sigs).1 := congrArg Prod.fst hAct5
  have hM6 : (M.run A 6).2 = (step probeCfg (M.run A 5).2 perceivingEmptyObs
      (if a4 = t2 then b32_inv128 else b32_negInv128) allM sigs).2.1 := by
    rw [run_succ_snd M A 5]; exact congrArg Prod.snd hAct5
  have hAct6 : A.act (M.run A 6).2 ((perceivingEmptyObs, allM), 0) =
      ((step probeCfg (M.run A 6).2 perceivingEmptyObs Binary32.zero allM sigs).1,
       (step probeCfg (M.run A 6).2 perceivingEmptyObs Binary32.zero allM sigs).2.1) := by
    exact (hActStep _ _ _ 0).trans (by rw [ratToReward32_zero])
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
  change (perceivingStreamTrial v2WireFactory).totalStreamReward
    (wireFactoryStreamAgent v2WireFactory perceivingProbeWireInterface rfl 0) = 24 + 1 / 16
  rw [perceivingStream_total_formula v2WireFactory
    (wireFactoryStreamAgent v2WireFactory perceivingProbeWireInterface rfl 0)]
  dsimp only
  have h00 := v2WireFactory_perceivingStream_inr_a2_a4_a6 (f0, f0)
  have h01 := v2WireFactory_perceivingStream_inr_a2_a4_a6 (f0, f1)
  have h10 := v2WireFactory_perceivingStream_inr_a2_a4_a6 (f1, f0)
  have h11 := v2WireFactory_perceivingStream_inr_a2_a4_a6 (f1, f1)
  rw [v2WireFactory_perceivingStream_inl_a4 (f0, false),
    v2WireFactory_perceivingStream_inl_a4 (f0, true),
    v2WireFactory_perceivingStream_inl_a4 (f1, false),
    v2WireFactory_perceivingStream_inl_a4 (f1, true),
    h00.1, h00.2.1, h00.2.2, h01.1, h01.2.1, h01.2.2,
    h10.1, h10.2.1, h10.2.2, h11.1, h11.2.1, h11.2.2]
  rw [fin2_pair_sum_zero 30, fin2_pair_sum_zero 1]
  change (0 + 0) + (0 + 0) + (-96 : Rat) + ((30 + 30) + (30 + 30)) +
    ((16 + (-16)) + ((-16) + 16)) +
    ((((1 / 128) + (1 / 128)) + ((1 / 128) + (1 / 128))) +
     (((1 / 128) + (1 / 128)) + ((1 / 128) + (1 / 128)))) = 24 + 1 / 16
  rw [rat_eight_inv128, add_neg_cancel, neg_add_cancel, zero_add, zero_add, zero_add, add_zero,
    rat_m96_add_120]

private theorem p_solves_eq {AgentState : WireInterface → Type}
    (factory : PolyWireFactory AgentState)
    (i : PerceivingStreamIdx) (n : Nat) :
    (perceivingStreamTrial factory).solves (perceivingStreamTrial factory).agent i n =
      ((perceivingStreamMember i).goal
          ((perceivingStreamMember i).run (perceivingStreamTrial factory).agent (2 * n)).1 ||
       (perceivingStreamMember i).goal
          ((perceivingStreamMember i).run
            (perceivingStreamTrial factory).agent (2 * n + 1)).1) := by
  unfold StreamTrial.solves StreamTrial.attemptTimes StreamTrial.stateAt
  simp only [perceivingStreamTrial, List.range_succ, List.range_zero, List.map_append,
    List.map_cons, List.map_nil, List.any_append, List.any_cons, List.any_nil, Bool.or_false,
    Bool.false_or, Nat.add_zero]

private theorem perceivingStream_solves2_inl_of {AgentState : WireInterface → Type}
    (factory : PolyWireFactory AgentState) (idx : Fin 2 × Bool)
    (hA4 : let A := wireFactoryStreamAgent factory perceivingProbeWireInterface rfl 0
      (A.act ((perceivingStreamMember (.inl idx)).run A 4).2
        ((perceivingStreamObsOf idx.2, ActionMask.all perceivingProbeInterface.maxActions), 0)).1 =
        perceivingGoalAction idx) :
    (perceivingStreamTrial factory).solves
      (perceivingStreamTrial factory).agent (.inl idx) 2 = true := by
  let A := wireFactoryStreamAgent factory perceivingProbeWireInterface rfl 0
  rw [p_solves_eq]
  have h5 := (perceivingStream_run_shape_inl idx A).2.2.2.2.2.1
  have hGoal5 : (perceivingStreamMember (.inl idx)).goal
      ((perceivingStreamMember (.inl idx)).run A 5).1 = true := by
    rw [h5, hA4]
    cases hc : idx.2
    · rw [ite_eq_right Bool.false_ne_true]; unfold perceivingGoalAction
      rw [hc, ite_eq_right Bool.false_ne_true, beq_self_eq_true]; rfl
    · rw [ite_eq_left rfl, beq_self_eq_true]; rfl
  exact (congrArg _ hGoal5).trans (Bool.or_true _)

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
  rw [p_solves_eq]
  have h5 := (perceivingStream_run_shape_inr idx A).2.2.2.2.2.1
  have hGoal5 : (perceivingStreamMember (.inr idx)).goal
      ((perceivingStreamMember (.inr idx)).run A 5).1 = true := by
    rw [h5, hA4, beq_self_eq_true]; rfl
  exact (congrArg _ hGoal5).trans (Bool.or_true _)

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
  rw [p_solves_eq]
  have h7 := (perceivingStream_run_shape_inr idx A).2.2.2.2.2.2.2
  have hGoal7 : (perceivingStreamMember (.inr idx)).goal
      ((perceivingStreamMember (.inr idx)).run A 7).1 = true := by
    rw [h7, hA6, beq_self_eq_true]; rfl
  exact (congrArg _ hGoal7).trans (Bool.or_true _)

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
  · rw [p_solves_eq]
    have h1 := (perceivingStream_run_shape_inl (a0, false) A).2.1
    have hGoal1 : (perceivingStreamMember (.inl (a0, false))).goal
        ((perceivingStreamMember (.inl (a0, false))).run A 1).1 = true := by
      rw [h1, beq_self_eq_true]; rfl
    exact (congrArg _ hGoal1).trans (Bool.or_true _)

theorem v2WireFactory_perceivingStream_solves0_self :
    let A := wireFactoryStreamAgent v2WireFactory perceivingProbeWireInterface rfl 0
    let a0 : Fin 2 := (A.act A.initial
      ((perceivingEmptyObs, ActionMask.all perceivingProbeInterface.maxActions), 0)).1
    Sum.inl (a0, false) ∈ perceivingCounted ∧
      (perceivingStreamTrial v2WireFactory).solves
        (perceivingStreamTrial v2WireFactory).agent (.inl (a0, false)) 0 = true :=
  perceivingStream_solves0_self_of v2WireFactory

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

private def isInrPerceivingState : PerceivingStreamState → Prop
  | .rsAsk0 | .rsProbeHit1 _ | .rsProbeMiss1 _ | .rsAsk1 | .rsProbeHit2
  | .rsProbeMiss2 | .rsAsk2 | .rsHoldHit2 | .rsHoldMiss2 => True
  | _ => False

private theorem perceivingStream_inr_reachable_state (t1 t2 : Fin 2) :
    ∀ {t : Nat} {s : PerceivingStreamState},
      ReachableIn (perceivingStreamMember (.inr (t1, t2))) t s → isInrPerceivingState s
  | _, _, .zero => trivial
  | _, _, .succ a h => by
    have ih := perceivingStream_inr_reachable_state t1 t2 h
    cases ‹PerceivingStreamState› with
    | rsAsk0 => dsimp only [perceivingStreamMember]; split <;> trivial
    | rsProbeHit1 _ | rsProbeMiss1 _ | rsProbeHit2 | rsProbeMiss2
    | rsHoldHit2 | rsHoldMiss2 => trivial
    | rsAsk1 => dsimp only [perceivingStreamMember]; split <;> trivial
    | rsAsk2 => dsimp only [perceivingStreamMember]; split <;> trivial
    | _ => exact ih

private theorem perceivingStream_reward_ge_neg30 (idx : PerceivingStreamIdx)
    (s : PerceivingStreamState) :
    -(30 : Rat) ≤ (perceivingStreamMember idx).reward s := by
  have hInv : -(30 : Rat) ≤ -(1 / 128) :=
    neg_le_neg (le_trans (le_of_lt (div_lt_one (by decide : (0 : Rat) < 128) |>.mpr (by decide)))
      (by decide : (1 : Rat) ≤ 30))
  cases s with
  | pProbeHit _ | pFinalHit => dsimp only [perceivingStreamMember]; decide
  | pProbeMiss _ | pFinalMiss => dsimp only [perceivingStreamMember]; decide
  | pCue1 | rsProbeMiss2 => dsimp only [perceivingStreamMember]; decide
  | rsProbeHit1 _ | rsProbeMiss1 _ | rsProbeHit2 => dsimp only [perceivingStreamMember]; decide
  | rsHoldHit2 =>
    dsimp only [perceivingStreamMember]
    exact le_trans (by decide : -(30 : Rat) ≤ 0) (le_of_lt rat_pos_inv128)
  | rsHoldMiss2 => dsimp only [perceivingStreamMember]; exact hInv
  | pAsk | pInitCue | pCue0 | pCueAsk | pDone0 | pDone1 | rsAsk0 | rsAsk1 | rsAsk2 =>
    dsimp only [perceivingStreamMember]; decide

private theorem perceivingStream_inr_reward_ge_neg16 (idx : PerceivingStreamIdx)
    (s : PerceivingStreamState) (hInr : isInrPerceivingState s) :
    -(16 : Rat) ≤ (perceivingStreamMember idx).reward s := by
  have hInv : -(16 : Rat) ≤ -(1 / 128) :=
    neg_le_neg (le_trans (le_of_lt (div_lt_one (by decide : (0 : Rat) < 128) |>.mpr (by decide)))
      (by decide : (1 : Rat) ≤ 16))
  cases s with
  | rsAsk0 | rsAsk1 | rsAsk2 => dsimp only [perceivingStreamMember]; decide
  | rsProbeHit1 _ | rsProbeMiss1 _ | rsProbeHit2 | rsProbeMiss2 =>
    dsimp only [perceivingStreamMember]; decide
  | rsHoldHit2 =>
    dsimp only [perceivingStreamMember]
    exact le_trans (by decide : -(16 : Rat) ≤ 0) (le_of_lt rat_pos_inv128)
  | rsHoldMiss2 => dsimp only [perceivingStreamMember]; exact hInv
  | pAsk | pInitCue | pProbeHit _ | pProbeMiss _ | pCue0 | pCue1 | pCueAsk
  | pFinalHit | pFinalMiss | pDone0 | pDone1 => exact False.elim hInr

private theorem perceivingStream_inl_reach_hit (t1 : Fin 2) (hasCue : Bool) :
    ReachableIn (perceivingStreamMember (.inl (t1, hasCue))) 1 (.pProbeHit t1) := by
  have hStep : (perceivingStreamMember (.inl (t1, hasCue))).step
      (perceivingStreamMember (.inl (t1, hasCue))).start t1 = .pProbeHit t1 := by
    cases hasCue <;> simp [perceivingStreamMember]
  rw [← hStep]
  exact .succ t1 .zero

private theorem perceivingStream_inr_reach_hit2 (t1 t2 : Fin 2) :
    ReachableIn (perceivingStreamMember (.inr (t1, t2))) 3 .rsProbeHit2 := by
  have h1 : (perceivingStreamMember (.inr (t1, t2))).step
      (perceivingStreamMember (.inr (t1, t2))).start t1 = .rsProbeHit1 t1 := by
    simp [perceivingStreamMember]
  have h2 : (perceivingStreamMember (.inr (t1, t2))).step (.rsProbeHit1 t1) f0 = .rsAsk1 := rfl
  have h3 : (perceivingStreamMember (.inr (t1, t2))).step .rsAsk1 t2 = .rsProbeHit2 := by
    simp [perceivingStreamMember]
  have hr1 : ReachableIn (perceivingStreamMember (.inr (t1, t2))) 1 (.rsProbeHit1 t1) :=
    h1 ▸ .succ t1 .zero
  have hr2 : ReachableIn (perceivingStreamMember (.inr (t1, t2))) 2 .rsAsk1 :=
    h2 ▸ .succ f0 hr1
  exact h3 ▸ .succ t2 hr2

private theorem perceivingStream_sol2_inl_reward5 {AgentState : WireInterface → Type}
    (factory : PolyWireFactory AgentState)
    (hSol2 : (perceivingStreamTrial factory).solves
      (perceivingStreamTrial factory).agent (.inl (f0, false)) 2 = true) :
    (perceivingStreamMember (.inl (f0, false))).reward
      ((perceivingStreamTrial factory).stateAt
        (perceivingStreamTrial factory).agent (.inl (f0, false)) 5) = 30 := by
  rw [p_solves_eq] at hSol2
  obtain ⟨_, _, _, _, h4, h5, _, _⟩ :=
    perceivingStream_run_shape_inl (f0, false) (perceivingStreamTrial factory).agent
  dsimp only at h4 h5
  simp only [Bool.false_eq_true, ↓reduceIte] at h4 h5
  have hGoal5 : (perceivingStreamMember (.inl (f0, false))).goal
      ((perceivingStreamMember (.inl (f0, false))).run
        (perceivingStreamTrial factory).agent 5).1 = true := by
    change (perceivingStreamMember (.inl (f0, false))).goal
          ((perceivingStreamMember (.inl (f0, false))).run
            (perceivingStreamTrial factory).agent 4).1 ||
        (perceivingStreamMember (.inl (f0, false))).goal
          ((perceivingStreamMember (.inl (f0, false))).run
            (perceivingStreamTrial factory).agent 5).1 = true at hSol2
    rw [h4] at hSol2
    exact hSol2
  have hStep : ∀ {c : Bool} {a : Fin 2} {x : PerceivingStreamState},
      x = (if c = true then .pProbeHit a else .pProbeMiss a) →
      (perceivingStreamMember (.inl (f0, false))).goal x = true →
      (perceivingStreamMember (.inl (f0, false))).reward x = 30 := by
    intro c a x hx hg
    cases c
    · simp only [Bool.false_eq_true, ↓reduceIte] at hx
      rw [hx] at hg; exact Bool.noConfusion hg
    · simp only [↓reduceIte] at hx
      rw [hx]; rfl
  exact hStep h5 hGoal5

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
  have hAgentRew30 := perceivingStream_sol2_inl_reward5 factory (hSol2Inl (f0, false))
  refine streamPostcondition_meets.mpr
    ⟨perceivingCounted_nodup,
      ⟨show 0 < 3 by decide, show 3 < 2 * 4 by decide⟩,
      show 0 + 1 < 4 by decide,
      ?_,
      ⟨_, hMem0, 0, show 0 + 0 + 1 < 4 by decide, hSol0⟩,
      hWithin, streamMemoryWithin_closed _,
      ?_, ?_, ?_, ?_, ?_⟩
  · intro idx _ t _ s hReach
    refine ⟨perceivingStreamMember_rewardMatchesGoal idx s, fun _ => ⟨?_, ?_⟩⟩
    · cases idx with
      | inl p =>
        exact ⟨1, show 1 < 2 * 4 by decide, .pProbeHit p.1,
          perceivingStream_inl_reach_hit p.1 p.2, rfl,
          perceivingStream_reward_ge_neg30 (.inl p) s⟩
      | inr p =>
        exact ⟨3, show 3 < 2 * 4 by decide, .rsProbeHit2,
          perceivingStream_inr_reach_hit2 p.1 p.2, rfl,
          perceivingStream_inr_reward_ge_neg16 (.inr p) s
            (perceivingStream_inr_reachable_state p.1 p.2 hReach)⟩
    · refine ⟨.inl (f0, false), show Sum.inl (f0, false) ∈ perceivingCounted by decide,
        5, show 5 < 2 * 4 by decide, ?_⟩
      change -((perceivingStreamMember (.inl (f0, false))).reward
          ((perceivingStreamTrial factory).stateAt
            (perceivingStreamTrial factory).agent (.inl (f0, false)) 5)) ≤
        (perceivingStreamMember idx).reward s
      rw [hAgentRew30]
      exact perceivingStream_reward_ge_neg30 idx s
  · intro B hB
    have hEq := perceivingStream_keepsNothing_total factory B hB
    change (perceivingStreamTrial factory).totalStreamReward B <
      (perceivingStreamTrial factory).totalStreamReward
        (perceivingStreamTrial factory).agent
    rw [hEq, hTot]
    exact (by decide : (-96 : Rat) < 24).trans (lt_add_of_pos_right 24 rat_pos_inv16)
  · intro _
    exact (beatsRewardOnly_iff_runsAsRewardDriven _).mp fun B hB => by
      have hLe := perceivingStream_rewardDriven_total_le factory B hB
      change (perceivingStreamTrial factory).totalStreamReward B <
        (perceivingStreamTrial factory).totalStreamReward
          (perceivingStreamTrial factory).agent
      rw [hTot]
      exact lt_of_le_of_lt hLe (add_lt_add_of_lt_of_le (by decide : (-96 : Rat) < 24) le_rfl)
  · intro B _ hF
    have hLe := perceivingStream_freezes3_total_le factory B hF
    change (perceivingStreamTrial factory).totalStreamReward B <
      (perceivingStreamTrial factory).totalStreamReward
        (perceivingStreamTrial factory).agent
    rw [hTot]; exact lt_of_le_of_lt hLe (lt_add_of_pos_right 24 rat_pos_inv16)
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
        rw [h2, h0] at hDiff; cases hasCue <;> cases hDiff
      · exact hSol2Inl (t1, hasCue)
      · have hDiff := hSame 1 (Nat.zero_le 1) (Nat.le_succ_of_le (Nat.le_succ 1))
        change ((perceivingStreamMember (.inl (t1, hasCue))).run _ 2).1 =
          ((perceivingStreamMember (.inl (t1, hasCue))).run _ 0).1 at hDiff
        rw [h2, h0] at hDiff; cases hasCue <;> cases hDiff
      · exact hSol2Inl (t1, hasCue)
      · have hDiff := hSame 2 (Nat.le_succ 1) (Nat.le_succ 2)
        change ((perceivingStreamMember (.inl (t1, hasCue))).run _ 4).1 =
          ((perceivingStreamMember (.inl (t1, hasCue))).run _ 2).1 at hDiff
        rw [h4, h2] at hDiff; cases hasCue <;> cases hDiff
      · have hDiff := hSame 3 (Nat.le_succ 2) (Nat.le_refl 3)
        change ((perceivingStreamMember (.inl (t1, hasCue))).run _ 6).1 =
          ((perceivingStreamMember (.inl (t1, hasCue))).run _ 4).1 at hDiff
        rw [h6, h4] at hDiff; cases hasCue <;> cases hDiff
    · refine ⟨[], Nat.le_refl 0, fun n n' hle hlt hSame hs _ => ?_⟩
      change n' < 4 at hlt
      obtain ⟨h0, _, h2, _, _, _, _, _⟩ := perceivingStream_run_shape_inr (t1, t2)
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
      obtain ⟨h0, _, h2, h3, h4, _, h6, _⟩ := perceivingStream_run_shape_inl (t1, hasCue)
        (perceivingStreamTrial factory).agent
      rcases nat_lt4_le_cases hle hlt4 with
        rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨_, le_rfl, by omega, hs⟩
      · have hDiff := hSame 1 le_rfl (by decide : 1 < 4)
        change ((perceivingStreamMember (.inl (t1, hasCue))).run _ 2).1 =
          ((perceivingStreamMember (.inl (t1, hasCue))).run _ 0).1 at hDiff
        rw [h2, h0] at hDiff; cases hasCue <;> cases hDiff
      · exact ⟨2, le_rfl, by omega, hSol2Inl (t1, hasCue)⟩
      · have hDiff := hSame 3 le_rfl (Nat.lt_succ_self 3)
        change ((perceivingStreamMember (.inl (t1, hasCue))).run _ 6).1 =
          ((perceivingStreamMember (.inl (t1, hasCue))).run _ 0).1 at hDiff
        rw [h6, h0] at hDiff; cases hasCue <;> cases hDiff
      · exact ⟨2, le_rfl, by omega, hSol2Inl (t1, hasCue)⟩
      · have hDiff := hSame 3 le_rfl (Nat.lt_succ_self 3)
        change ((perceivingStreamMember (.inl (t1, hasCue))).run _ 6).1 =
          ((perceivingStreamMember (.inl (t1, hasCue))).run _ 2).1 at hDiff
        rw [h6, h2] at hDiff
        cases hc : hasCue
        · rw [p_solves_eq] at hs
          rw [hc] at hs h2 h3
          rw [h2, h3] at hs; cases hs
        · rw [hc] at hDiff; cases hDiff
      · have hDiff := hSame 3 le_rfl (Nat.lt_succ_self 3)
        change ((perceivingStreamMember (.inl (t1, hasCue))).run _ 6).1 =
          ((perceivingStreamMember (.inl (t1, hasCue))).run _ 4).1 at hDiff
        rw [h6, h4] at hDiff; cases hasCue <;> cases hDiff
    · have hlt4 : n' < 4 := by change n' + 0 + 1 < 4 at hlt; omega
      obtain ⟨h0, _, h2, _, _, _, _, _⟩ := perceivingStream_run_shape_inr (t1, t2)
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
    v2WireFactory_perceivingStream_solves2_inl
    v2WireFactory_perceivingStream_solves2_inr
    v2WireFactory_perceivingStream_solves3_inr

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
  let code : Fin 4 × Bool × Bool → Nat :=
    fun m => m.1.val * 4 + (if m.2.1 then 2 else 0) + (if m.2.2 then 1 else 0)
  have hLt : ∀ m, code m < 16 := fun ⟨a, b, c⟩ => by
    have ha : a.val * 4 ≤ 12 := Nat.mul_le_mul_right 4 (Nat.le_of_lt_succ a.isLt)
    have hbc : (if b then 2 else 0) + (if c then 1 else 0) < 4 := by
      cases b <;> cases c <;> decide
    dsimp only [code]; rw [Nat.add_assoc]
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hbc _) (Nat.add_le_add_right ha 4)
  refine ⟨⟨fun m => ⟨code m, Nat.lt_of_lt_of_le (hLt m) hPow⟩, ?_⟩⟩
  rintro ⟨a1, b1, c1⟩ ⟨a2, b2, c2⟩ h
  have hv : code (a1, b1, c1) = code (a2, b2, c2) := congrArg Fin.val h
  have hb1 : (if b1 then 2 else 0) + (if c1 then 1 else 0) < 4 := by
    cases b1 <;> cases c1 <;> decide
  have hb2 : (if b2 then 2 else 0) + (if c2 then 1 else 0) < 4 := by
    cases b2 <;> cases c2 <;> decide
  have hA : a1 = a2 := Fin.ext (by
    have hDiv := congrArg (· / 4) hv
    dsimp only [code] at hDiv
    rw [Nat.add_assoc, Nat.add_assoc, Nat.mul_comm a1.val 4, Nat.mul_comm a2.val 4,
      Nat.mul_add_div (by decide), Nat.mul_add_div (by decide),
      Nat.div_eq_of_lt hb1, Nat.div_eq_of_lt hb2] at hDiv
    exact hDiv)
  subst hA
  have hRem : (if b1 then 2 else 0) + (if c1 then 1 else 0) =
      (if b2 then 2 else 0) + (if c2 then 1 else 0) :=
    Nat.add_left_cancel (by simpa only [code, Nat.add_assoc] using hv)
  have hB : b1 = b2 := by
    have hD := congrArg (· / 2) hRem
    cases b1 <;> cases b2 <;> cases c1 <;> cases c2 <;> first | rfl | cases hD
  subst hB
  have hC : c1 = c2 := by
    cases c1 <;> cases c2 <;> first | rfl | exact absurd (Nat.add_left_cancel hRem) (by decide)
  subst hC; rfl

private theorem perceivingFrozenWitness_freezes3_of
    (M : Member (WireStreamObs perceivingProbeWireInterface) (Fin 2)) :
    FreezesAfterMemory perceivingFrozenWitness (M.run perceivingFrozenWitness 3).2 := by
  have hAct0 : ∀ g, (perceivingFrozenWitness.act perceivingFrozenWitness.initial g).2.1.val = 1 :=
    fun _ => rfl
  have hAct1 : ∀ (m : Fin 4 × Bool × Bool) g, m.1.val = 1 →
      (perceivingFrozenWitness.act m g).2.1.val = 2 := by
    intro m g hm; dsimp only [perceivingFrozenWitness]; rw [hm]; rfl
  have hAct2 : ∀ (m : Fin 4 × Bool × Bool) g, m.1.val = 2 →
      (perceivingFrozenWitness.act m g).2.1.val = 3 := by
    intro m g hm; dsimp only [perceivingFrozenWitness]; rw [hm]; rfl
  have hAct3 : ∀ (m : Fin 4 × Bool × Bool) g, m.1.val = 3 →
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
        f0 ∧
    (perceivingFrozenWitness.act (M.run perceivingFrozenWitness 4).2
      ((perceivingEmptyObs, ActionMask.all perceivingProbeInterface.maxActions), 0)).1 =
        f1 ∧
    (perceivingFrozenWitness.act (M.run perceivingFrozenWitness 6).2
      ((perceivingEmptyObs, ActionMask.all perceivingProbeInterface.maxActions), 0)).1 =
        f1 := by
  rcases fin2_cases t1 with rfl | rfl <;> rcases fin2_cases t2 with rfl | rfl <;>
    exact ⟨rfl, rfl, rfl⟩

theorem perceivingFrozenWitness_total :
    (perceivingStreamTrial v2WireFactory).totalStreamReward perceivingFrozenWitness = 24 := by
  rw [perceivingStream_total_formula v2WireFactory perceivingFrozenWitness]
  dsimp only
  have h00 := perceivingFrozenWitness_inr_acts f0 f0
  have h01 := perceivingFrozenWitness_inr_acts f0 f1
  have h10 := perceivingFrozenWitness_inr_acts f1 f0
  have h11 := perceivingFrozenWitness_inr_acts f1 f1
  rw [perceivingFrozenWitness_inl_a4 f0 false, perceivingFrozenWitness_inl_a4 f0 true,
    perceivingFrozenWitness_inl_a4 f1 false, perceivingFrozenWitness_inl_a4 f1 true,
    h00.1, h00.2.1, h00.2.2, h01.1, h01.2.1, h01.2.2,
    h10.1, h10.2.1, h10.2.2, h11.1, h11.2.1, h11.2.2]
  have hA0 : (perceivingFrozenWitness.act perceivingFrozenWitness.initial
      ((perceivingEmptyObs, ActionMask.all perceivingProbeInterface.maxActions), 0)).1 = f0 := rfl
  rw [hA0]
  rw [fin2_pair_sum_zero 30, fin2_pair_sum_zero 1, fin2_pair_sum_zero 16,
    fin2_pair_sum_zero (1 / 128)]
  change (0 + 0) + (0 + 0) + (-96 : Rat) + ((30 + 30) + (30 + 30)) + (0 + 0) + ((0 + 0) + (0 + 0)) =
    24
  rw [zero_add, zero_add, zero_add, add_zero, add_zero, rat_m96_add_120]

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
    exact lt_add_of_pos_right 24 rat_pos_inv16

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
  rcases Nat.eq_or_lt_of_le h1 with rfl | h1'
  · rfl
  · have hk : k = 3 := Nat.le_antisymm h2 h1'
    subst hk
    exact perceivingStream_sameProblem_inr_2_3_of v2WireFactory (⟨0, by decide⟩, ⟨1, by decide⟩)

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
