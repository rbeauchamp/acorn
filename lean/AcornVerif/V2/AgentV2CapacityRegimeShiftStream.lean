module

public import AcornVerif.V2.AgentV2CapacityPerceivingStream
public import AcornVerif.V2.AgentV2RegimeShiftFrame2Worlds

@[expose] public section

namespace AcornVerif.V2.AgentV2CapacityRegimeShiftStream

open LeanIntent
open Acorn Acorn.Poly Acorn.Wire Acorn.V2.Agent
open AcornVerif.Intent.Postcondition
open AcornVerif.Intent.StreamPostcondition
open AcornVerif.Intent.Frame2Implementation
open AcornVerif.V2.AgentV2Core AcornVerif.V2.AgentV2Frame2 AcornVerif.V2.AgentV2Frame2Float
open AcornVerif.V2.AgentV2PerceivingFrame2Select
open AcornVerif.V2.AgentV2RegimeShiftFrame2Worlds
open AcornVerif.V2.AgentV2CapacityMemory
open AcornVerif.V2.AgentV2CapacityRegimeShiftPlan
open AcornVerif.V2.AgentV2CapacityRegimeShiftHold
open AcornVerif.V2.AgentV2CapacityPerceivingStream

inductive RegimeShiftStreamState where
  | ask0
  | probeHit1 (a : Fin 2)
  | probeMiss1 (a : Fin 2)
  | ask1
  | probeHit2
  | probeMiss2
  | ask2
  | holdHit2
  | holdMiss2
  | done0
  | done1
  | done2
  | done3
  deriving DecidableEq

abbrev RegimeShiftStreamIdx : Type := Fin 2 ⊕ (Fin 2 × Fin 2)

def regimeShiftStreamMember (idx : RegimeShiftStreamIdx) :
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
    | .holdHit2 => 1 / 128
    | .holdMiss2 => -(1 / 128)
    | _ => 0
  step :=
    match idx with
    | .inl t1 => fun
        | .ask0, a => if a == t1 then .probeHit1 a else .probeMiss1 a
        | .probeHit1 _, _ => .ask1
        | .probeMiss1 _, _ => .ask1
        | .ask1, a => if a == t1 then .probeHit2 else .probeMiss2
        | .probeHit2, _ => .done0
        | .probeMiss2, _ => .done0
        | .done0, _ => .done1
        | .done1, _ => .done2
        | .done2, _ => .done3
        | s, _ => s
    | .inr (t1, t2) => fun
        | .ask0, a => if a == t1 then .probeHit1 a else .probeMiss1 a
        | .probeHit1 _, _ => .ask1
        | .probeMiss1 _, _ => .ask1
        | .ask1, a => if a == t2 then .probeHit2 else .probeMiss2
        | .probeHit2, _ => .ask2
        | .probeMiss2, _ => .ask2
        | .ask2, a => if a == t2 then .holdHit2 else .holdMiss2
        | .holdHit2, _ => .ask2
        | .holdMiss2, _ => .ask2
        | s, _ => s
  goal := fun
    | .probeHit1 _ => true
    | .probeHit2 => true
    | .holdHit2 => true
    | _ => false

def regimeShiftCounted : List RegimeShiftStreamIdx :=
  [.inl ⟨0, by decide⟩, .inl ⟨1, by decide⟩,
   .inr (⟨0, by decide⟩, ⟨0, by decide⟩), .inr (⟨0, by decide⟩, ⟨1, by decide⟩),
   .inr (⟨1, by decide⟩, ⟨0, by decide⟩), .inr (⟨1, by decide⟩, ⟨1, by decide⟩)]

theorem regimeShiftCounted_nodup : regimeShiftCounted.Nodup := by decide

def regimeShiftStreamTrial {AgentState : WireInterface → Type}
    (factory : PolyWireFactory AgentState) : StreamTrial where
  Obs := WireStreamObs binaryProbeWireInterface
  Act := Fin 2
  Index := RegimeShiftStreamIdx
  member := regimeShiftStreamMember
  counted := regimeShiftCounted
  length := 2
  horizon := 4
  lapses := 0
  stopStep := 3
  mode := .twoRivals
  WithinBound := StreamMemoryWithin (v2StateBits (AgentConfig.forWire binaryProbeWireInterface))
  agent := wireFactoryStreamAgent factory binaryProbeWireInterface rfl 0

private abbrev f0 : Fin 2 := ⟨0, by decide⟩
private abbrev f1 : Fin 2 := ⟨1, by decide⟩

private theorem rat_pos_1 : (0 : Rat) < 1 := by decide
private theorem rat_pos_16 : (0 : Rat) < 16 := by decide
private theorem rat_pos_inv128 : (0 : Rat) < 1 / 128 :=
  div_pos zero_lt_one (by decide : (0 : Rat) < 128)
private theorem rat_pos_inv16 : (0 : Rat) < 1 / 16 :=
  div_pos zero_lt_one (by decide : (0 : Rat) < 16)
private theorem rat_not_pos_zero : ¬ (0 : Rat) < 0 := lt_irrefl 0
private theorem rat_not_pos_neg1 : ¬ (0 : Rat) < -1 := by decide
private theorem rat_not_pos_neg16 : ¬ (0 : Rat) < -16 := by decide
private theorem rat_not_pos_negInv128 : ¬ (0 : Rat) < -(1 / 128) :=
  not_lt_of_ge (neg_nonpos.mpr (le_of_lt rat_pos_inv128))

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

private theorem rat_16_add_16 : (16 : Rat) + 16 = 32 := by
  change ((16 : Int) : Rat) + (16 : Int) = (32 : Int); rw [← Int.cast_add]; rfl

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

theorem regimeShiftStreamMember_rewardMatchesGoal (idx : RegimeShiftStreamIdx)
    (s : RegimeShiftStreamState) :
    0 < (regimeShiftStreamMember idx).reward s ↔ (regimeShiftStreamMember idx).goal s = true := by
  cases s with
  | probeHit1 _ => exact ⟨fun _ => rfl, fun _ => rat_pos_1⟩
  | probeHit2 => exact ⟨fun _ => rfl, fun _ => rat_pos_16⟩
  | holdHit2 => exact ⟨fun _ => rfl, fun _ => rat_pos_inv128⟩
  | probeMiss1 _ => exact ⟨fun h => absurd h rat_not_pos_neg1, fun h => nomatch h⟩
  | probeMiss2 => exact ⟨fun h => absurd h rat_not_pos_neg16, fun h => nomatch h⟩
  | holdMiss2 => exact ⟨fun h => absurd h rat_not_pos_negInv128, fun h => nomatch h⟩
  | ask0 | ask1 | ask2 | done0 | done1 | done2 | done3 =>
    exact ⟨fun h => absurd h rat_not_pos_zero, fun h => nomatch h⟩

theorem regimeShiftStream_run_shape_inl (t1 : Fin 2)
    (B : AcornVerif.Intent.WorldInterface.Agent
      (WireStreamObs binaryProbeWireInterface) (Fin 2)) :
    let M := regimeShiftStreamMember (.inl t1)
    let a0 := (B.act B.initial
      ((regimeShiftEmptyObs, ActionMask.all binaryProbeInterface.maxActions), 0)).1
    let a2 := (B.act (M.run B 2).2
      ((regimeShiftEmptyObs, ActionMask.all binaryProbeInterface.maxActions), 0)).1
    (M.run B 0).1 = .ask0 ∧
    (M.run B 1).1 = (if a0 == t1 then .probeHit1 a0 else .probeMiss1 a0) ∧
    (M.run B 2).1 = .ask1 ∧
    (M.run B 3).1 = (if a2 == t1 then .probeHit2 else .probeMiss2) ∧
    (M.run B 4).1 = .done0 ∧
    (M.run B 5).1 = .done1 ∧
    (M.run B 6).1 = .done2 ∧
    (M.run B 7).1 = .done3 := by
  intro M a0 a2
  have h0 : (M.run B 0).1 = .ask0 := rfl
  have h1 : (M.run B 1).1 = if a0 == t1 then .probeHit1 a0 else .probeMiss1 a0 := rfl
  have h2 : (M.run B 2).1 = .ask1 := by
    rw [run_succ_fst, h1]; cases a0 == t1 <;> rfl
  have h3 : (M.run B 3).1 = if a2 == t1 then .probeHit2 else .probeMiss2 := by
    rw [run_succ_fst, h2]; rfl
  have h4 : (M.run B 4).1 = .done0 := by
    rw [run_succ_fst, h3]; cases a2 == t1 <;> rfl
  have h5 : (M.run B 5).1 = .done1 := by rw [run_succ_fst, h4]; rfl
  have h6 : (M.run B 6).1 = .done2 := by rw [run_succ_fst, h5]; rfl
  have h7 : (M.run B 7).1 = .done3 := by rw [run_succ_fst, h6]; rfl
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩

theorem regimeShiftStream_run_shape_inr (idx : Fin 2 × Fin 2)
    (B : AcornVerif.Intent.WorldInterface.Agent
      (WireStreamObs binaryProbeWireInterface) (Fin 2)) :
    let M := regimeShiftStreamMember (.inr idx)
    let a0 := (B.act B.initial
      ((regimeShiftEmptyObs, ActionMask.all binaryProbeInterface.maxActions), 0)).1
    let a2 := (B.act (M.run B 2).2
      ((regimeShiftEmptyObs, ActionMask.all binaryProbeInterface.maxActions), 0)).1
    let a4 := (B.act (M.run B 4).2
      ((regimeShiftEmptyObs, ActionMask.all binaryProbeInterface.maxActions), 0)).1
    let a6 := (B.act (M.run B 6).2
      ((regimeShiftEmptyObs, ActionMask.all binaryProbeInterface.maxActions), 0)).1
    (M.run B 0).1 = .ask0 ∧
    (M.run B 1).1 = (if a0 == idx.1 then .probeHit1 a0 else .probeMiss1 a0) ∧
    (M.run B 2).1 = .ask1 ∧
    (M.run B 3).1 = (if a2 == idx.2 then .probeHit2 else .probeMiss2) ∧
    (M.run B 4).1 = .ask2 ∧
    (M.run B 5).1 = (if a4 == idx.2 then .holdHit2 else .holdMiss2) ∧
    (M.run B 6).1 = .ask2 ∧
    (M.run B 7).1 = (if a6 == idx.2 then .holdHit2 else .holdMiss2) := by
  intro M a0 a2 a4 a6
  have h0 : (M.run B 0).1 = .ask0 := rfl
  have h1 : (M.run B 1).1 = if a0 == idx.1 then .probeHit1 a0 else .probeMiss1 a0 := rfl
  have h2 : (M.run B 2).1 = .ask1 := by
    rw [run_succ_fst, h1]; cases a0 == idx.1 <;> rfl
  have h3 : (M.run B 3).1 = if a2 == idx.2 then .probeHit2 else .probeMiss2 := by
    rw [run_succ_fst, h2]; rfl
  have h4 : (M.run B 4).1 = .ask2 := by
    rw [run_succ_fst, h3]; cases a2 == idx.2 <;> rfl
  have h5 : (M.run B 5).1 = if a4 == idx.2 then .holdHit2 else .holdMiss2 := by
    rw [run_succ_fst, h4]; rfl
  have h6 : (M.run B 6).1 = .ask2 := by
    rw [run_succ_fst, h5]; cases a4 == idx.2 <;> rfl
  have h7 : (M.run B 7).1 = if a6 == idx.2 then .holdHit2 else .holdMiss2 := by
    rw [run_succ_fst, h6]; rfl
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩

theorem regimeShiftStream_earned_inl (t1 : Fin 2)
    (B : AcornVerif.Intent.WorldInterface.Agent
      (WireStreamObs binaryProbeWireInterface) (Fin 2)) :
    let M := regimeShiftStreamMember (.inl t1)
    let a0 := (B.act B.initial
      ((regimeShiftEmptyObs, ActionMask.all binaryProbeInterface.maxActions), 0)).1
    let a2 := (B.act (M.run B 2).2
      ((regimeShiftEmptyObs, ActionMask.all binaryProbeInterface.maxActions), 0)).1
    ((List.range 8).map fun t => M.reward (M.run B t).1).sum =
      (if a0 == t1 then (1 : Rat) else -1) + (if a2 == t1 then (16 : Rat) else -16) := by
  intro M a0 a2
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := regimeShiftStream_run_shape_inl t1 B
  rw [sum_range8, h0, h1, h2, h3, h4, h5, h6, h7]
  have hR0 : M.reward .ask0 = 0 := rfl
  have hR1 : M.reward (if a0 == t1 then .probeHit1 a0 else .probeMiss1 a0) =
      if a0 == t1 then (1 : Rat) else -1 := by cases a0 == t1 <;> rfl
  have hR2 : M.reward .ask1 = 0 := rfl
  have hR3 : M.reward (if a2 == t1 then .probeHit2 else .probeMiss2) =
      if a2 == t1 then (16 : Rat) else -16 := by cases a2 == t1 <;> rfl
  have hR4 : M.reward .done0 = 0 := rfl
  have hR5 : M.reward .done1 = 0 := rfl
  have hR6 : M.reward .done2 = 0 := rfl
  have hR7 : M.reward .done3 = 0 := rfl
  rw [hR0, hR1, hR2, hR3, hR4, hR5, hR6, hR7, zero_add, zero_add, zero_add, zero_add, zero_add,
    zero_add, add_zero]

theorem regimeShiftStream_earned_inr (idx : Fin 2 × Fin 2)
    (B : AcornVerif.Intent.WorldInterface.Agent
      (WireStreamObs binaryProbeWireInterface) (Fin 2)) :
    let M := regimeShiftStreamMember (.inr idx)
    let a0 := (B.act B.initial
      ((regimeShiftEmptyObs, ActionMask.all binaryProbeInterface.maxActions), 0)).1
    let a2 := (B.act (M.run B 2).2
      ((regimeShiftEmptyObs, ActionMask.all binaryProbeInterface.maxActions), 0)).1
    let a4 := (B.act (M.run B 4).2
      ((regimeShiftEmptyObs, ActionMask.all binaryProbeInterface.maxActions), 0)).1
    let a6 := (B.act (M.run B 6).2
      ((regimeShiftEmptyObs, ActionMask.all binaryProbeInterface.maxActions), 0)).1
    ((List.range 8).map fun t => M.reward (M.run B t).1).sum =
      (if a0 == idx.1 then (1 : Rat) else -1) +
        (if a2 == idx.2 then (16 : Rat) else -16) +
        (if a4 == idx.2 then (1 / 128 : Rat) else -(1 / 128)) +
        (if a6 == idx.2 then (1 / 128 : Rat) else -(1 / 128)) := by
  intro M a0 a2 a4 a6
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := regimeShiftStream_run_shape_inr idx B
  rw [sum_range8, h0, h1, h2, h3, h4, h5, h6, h7]
  have hR0 : M.reward .ask0 = 0 := rfl
  have hR1 : M.reward (if a0 == idx.1 then .probeHit1 a0 else .probeMiss1 a0) =
      if a0 == idx.1 then (1 : Rat) else -1 := by cases a0 == idx.1 <;> rfl
  have hR2 : M.reward .ask1 = 0 := rfl
  have hR3 : M.reward (if a2 == idx.2 then .probeHit2 else .probeMiss2) =
      if a2 == idx.2 then (16 : Rat) else -16 := by cases a2 == idx.2 <;> rfl
  have hR4 : M.reward .ask2 = 0 := rfl
  have hR5 : M.reward (if a4 == idx.2 then .holdHit2 else .holdMiss2) =
      if a4 == idx.2 then (1 / 128 : Rat) else -(1 / 128) := by cases a4 == idx.2 <;> rfl
  have hR7 : M.reward (if a6 == idx.2 then .holdHit2 else .holdMiss2) =
      if a6 == idx.2 then (1 / 128 : Rat) else -(1 / 128) := by cases a6 == idx.2 <;> rfl
  rw [hR0, hR1, hR2, hR3, hR4, hR5, hR7, zero_add, zero_add, zero_add, zero_add, add_zero,
    ← add_assoc, ← add_assoc]

private theorem add_pair_swap (x1 y1 x2 y2 : Rat) :
    (x1 + y1) + (x2 + y2) = (x1 + x2) + (y1 + y2) := by
  rw [add_assoc, add_left_comm y1 x2, ← add_assoc]

private theorem rs_total_regroup
    (y0 y1 p0 p1 r0 r1 r2 r3 s0 s1 s2 s3 t0 t1 t2 t3 : Rat) :
    ((y0 + p0) + (y1 + p1)) +
    ((y0 + r0 + s0 + t0) +
      ((y0 + r1 + s1 + t1) +
      ((y1 + r2 + s2 + t2) +
      (y1 + r3 + s3 + t3)))) =
    ((y0 + y1) + ((y0 + y1) + (y0 + y1))) + (p0 + p1) +
    ((r0 + r1) + (r2 + r3)) +
    (((s0 + s1) + (s2 + s3)) + ((t0 + t1) + (t2 + t3))) := by
  have h2 : ∀ a1 b1 c1 d1 a2 b2 c2 d2 : Rat,
      (a1 + b1 + c1 + d1) + (a2 + b2 + c2 + d2) =
        ((a1 + a2) + (b1 + b2)) + ((c1 + c2) + (d1 + d2)) := fun a1 b1 c1 d1 a2 b2 c2 d2 => by
    rw [add_assoc (a1 + b1), add_assoc (a2 + b2), add_pair_swap (a1 + b1),
      add_pair_swap a1, add_pair_swap c1]
  have hInr : (y0 + r0 + s0 + t0) +
      ((y0 + r1 + s1 + t1) + ((y1 + r2 + s2 + t2) + (y1 + r3 + s3 + t3))) =
      ((y0 + y1) + (y0 + y1)) + (((r0 + r1) + (r2 + r3)) +
        (((s0 + s1) + (s2 + s3)) + ((t0 + t1) + (t2 + t3)))) := by
    rw [← add_assoc (y0 + r0 + s0 + t0), h2 y0 r0 s0 t0 y0 r1 s1 t1, h2 y1 r2 s2 t2 y1 r3 s3 t3,
      add_pair_swap, add_pair_swap (y0 + y0), add_pair_swap (s0 + s1), add_pair_swap y0 y0 y1 y1,
      add_assoc ((y0 + y1) + (y0 + y1))]
  rw [add_pair_swap y0 p0 y1 p1, hInr, add_pair_swap (y0 + y1), ← add_assoc, ← add_assoc]

private theorem add6_reassoc (a b c d e f : Rat) :
    a + (b + (c + (d + (e + f)))) = (a + b) + (c + (d + (e + f))) := by
  simp only [add_assoc]

private theorem regimeShiftStream_total_expand {AgentState : WireInterface → Type}
    (factory : PolyWireFactory AgentState)
    (B : AcornVerif.Intent.WorldInterface.Agent
      (WireStreamObs binaryProbeWireInterface) (Fin 2)) :
    (regimeShiftStreamTrial factory).totalStreamReward B =
      (((List.range 8).map fun t => (regimeShiftStreamMember (.inl f0)).reward
          ((regimeShiftStreamMember (.inl f0)).run B t).1).sum +
        ((List.range 8).map fun t => (regimeShiftStreamMember (.inl f1)).reward
          ((regimeShiftStreamMember (.inl f1)).run B t).1).sum) +
      (((List.range 8).map fun t =>
          (regimeShiftStreamMember (.inr (f0, f0))).reward
          ((regimeShiftStreamMember (.inr (f0, f0))).run B t).1).sum +
        (((List.range 8).map fun t =>
          (regimeShiftStreamMember (.inr (f0, f1))).reward
          ((regimeShiftStreamMember (.inr (f0, f1))).run B t).1).sum +
        (((List.range 8).map fun t =>
          (regimeShiftStreamMember (.inr (f1, f0))).reward
          ((regimeShiftStreamMember (.inr (f1, f0))).run B t).1).sum +
        ((List.range 8).map fun t =>
          (regimeShiftStreamMember (.inr (f1, f1))).reward
          ((regimeShiftStreamMember (.inr (f1, f1))).run B t).1).sum))) := by
  unfold StreamTrial.totalStreamReward StreamTrial.streamEarned StreamTrial.horizonSteps
    StreamTrial.stateAt
  simp only [regimeShiftStreamTrial, regimeShiftCounted, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero]
  exact add6_reassoc _ _ _ _ _ _

private theorem regimeShiftStream_total_formula {AgentState : WireInterface → Type}
    (factory : PolyWireFactory AgentState)
    (B : AcornVerif.Intent.WorldInterface.Agent
      (WireStreamObs binaryProbeWireInterface) (Fin 2)) :
    let obsE : WireStreamObs binaryProbeWireInterface :=
      (regimeShiftEmptyObs, ActionMask.all binaryProbeInterface.maxActions)
    let a0 := (B.act B.initial (obsE, 0)).1
    let actL (t1 : Fin 2) :=
      (B.act ((regimeShiftStreamMember (.inl t1)).run B 2).2 (obsE, 0)).1
    let actR (i : Fin 2 × Fin 2) (t : Nat) :=
      (B.act ((regimeShiftStreamMember (.inr i)).run B t).2 (obsE, 0)).1
    let f1r (x y : Fin 2) : Rat := if x == y then 1 else -1
    let f16 (x y : Fin 2) : Rat := if x == y then 16 else -16
    let fH (x y : Fin 2) : Rat := if x == y then 1 / 128 else -(1 / 128)
    (regimeShiftStreamTrial factory).totalStreamReward B =
      ((f1r a0 f0 + f1r a0 f1) + ((f1r a0 f0 + f1r a0 f1) + (f1r a0 f0 + f1r a0 f1))) +
      (f16 (actL f0) f0 + f16 (actL f1) f1) +
      ((f16 (actR (f0, f0) 2) f0 + f16 (actR (f0, f1) 2) f1) +
       (f16 (actR (f1, f0) 2) f0 + f16 (actR (f1, f1) 2) f1)) +
      (((fH (actR (f0, f0) 4) f0 + fH (actR (f0, f1) 4) f1) +
        (fH (actR (f1, f0) 4) f0 + fH (actR (f1, f1) 4) f1)) +
       ((fH (actR (f0, f0) 6) f0 + fH (actR (f0, f1) 6) f1) +
        (fH (actR (f1, f0) 6) f0 + fH (actR (f1, f1) 6) f1))) := by
  intro obsE a0 actL actR f1r f16 fH
  rw [regimeShiftStream_total_expand,
    regimeShiftStream_earned_inl f0 B, regimeShiftStream_earned_inl f1 B,
    regimeShiftStream_earned_inr (f0, f0) B, regimeShiftStream_earned_inr (f0, f1) B,
    regimeShiftStream_earned_inr (f1, f0) B, regimeShiftStream_earned_inr (f1, f1) B]
  exact rs_total_regroup
    (f1r a0 f0) (f1r a0 f1) (f16 (actL f0) f0) (f16 (actL f1) f1)
    (f16 (actR (f0, f0) 2) f0) (f16 (actR (f0, f1) 2) f1)
    (f16 (actR (f1, f0) 2) f0) (f16 (actR (f1, f1) 2) f1)
    (fH (actR (f0, f0) 4) f0) (fH (actR (f0, f1) 4) f1)
    (fH (actR (f1, f0) 4) f0) (fH (actR (f1, f1) 4) f1)
    (fH (actR (f0, f0) 6) f0) (fH (actR (f0, f1) 6) f1)
    (fH (actR (f1, f0) 6) f0) (fH (actR (f1, f1) 6) f1)

private theorem regimeShiftStream_inr_pre (t1 : Fin 2)
    (B : AcornVerif.Intent.WorldInterface.Agent
      (WireStreamObs binaryProbeWireInterface) (Fin 2)) :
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
  change (B.act ((regimeShiftStreamMember (.inr (t1, f0))).run B 2).2
    ((regimeShiftStreamMember (.inr (t1, f0))).observe
      ((regimeShiftStreamMember (.inr (t1, f0))).run B 2).1,
    (regimeShiftStreamMember (.inr (t1, f0))).reward
      ((regimeShiftStreamMember (.inr (t1, f0))).run B 2).1)).2 =
    (B.act ((regimeShiftStreamMember (.inr (t1, f1))).run B 2).2
    ((regimeShiftStreamMember (.inr (t1, f1))).observe
      ((regimeShiftStreamMember (.inr (t1, f1))).run B 2).1,
    (regimeShiftStreamMember (.inr (t1, f1))).reward
      ((regimeShiftStreamMember (.inr (t1, f1))).run B 2).1)).2
  rw [hMem2, hS20, hS21]; rfl

theorem regimeShiftStream_keepsNothing_total {AgentState : WireInterface → Type}
    (factory : PolyWireFactory AgentState)
    (B : AcornVerif.Intent.WorldInterface.Agent
      (WireStreamObs binaryProbeWireInterface) (Fin 2))
    (hK : KeepsNothing B) :
    (regimeShiftStreamTrial factory).totalStreamReward B = 0 := by
  rw [regimeShiftStream_total_formula factory B]
  dsimp only
  have hInl2 := keepsNothing_memory_eq (regimeShiftStreamMember (.inl f0))
    (regimeShiftStreamMember (.inl f1)) B hK 2
  have hInr20 := keepsNothing_memory_eq (regimeShiftStreamMember (.inr (f0, f0)))
    (regimeShiftStreamMember (.inr (f0, f1))) B hK 2
  have hInr21 := keepsNothing_memory_eq (regimeShiftStreamMember (.inr (f1, f0)))
    (regimeShiftStreamMember (.inr (f1, f1))) B hK 2
  have hInr40 := keepsNothing_memory_eq (regimeShiftStreamMember (.inr (f0, f0)))
    (regimeShiftStreamMember (.inr (f0, f1))) B hK 4
  have hInr41 := keepsNothing_memory_eq (regimeShiftStreamMember (.inr (f1, f0)))
    (regimeShiftStreamMember (.inr (f1, f1))) B hK 4
  have hInr60 := keepsNothing_memory_eq (regimeShiftStreamMember (.inr (f0, f0)))
    (regimeShiftStreamMember (.inr (f0, f1))) B hK 6
  have hInr61 := keepsNothing_memory_eq (regimeShiftStreamMember (.inr (f1, f0)))
    (regimeShiftStreamMember (.inr (f1, f1))) B hK 6
  rw [← hInl2, ← hInr20, ← hInr21, ← hInr40, ← hInr41, ← hInr60, ← hInr61]
  rw [fin2_pair_sum_zero 1, fin2_pair_sum_zero 16, fin2_pair_sum_zero 16, fin2_pair_sum_zero 16,
    fin2_pair_sum_zero (1 / 128), fin2_pair_sum_zero (1 / 128),
    fin2_pair_sum_zero (1 / 128), fin2_pair_sum_zero (1 / 128)]
  simp only [add_zero]

theorem regimeShiftStream_freezes3_total_le {AgentState : WireInterface → Type}
    (factory : PolyWireFactory AgentState)
    (B : AcornVerif.Intent.WorldInterface.Agent
      (WireStreamObs binaryProbeWireInterface) (Fin 2))
    (hFroz : FreezesOnTrial (regimeShiftStreamTrial factory) B 3) :
    (regimeShiftStreamTrial factory).totalStreamReward B ≤ 32 := by
  have hMemEq : ∀ (t1 : Fin 2) (later : Nat),
      ((regimeShiftStreamMember (.inr (t1, f0))).run B (3 + later)).2 =
        ((regimeShiftStreamMember (.inr (t1, f1))).run B (3 + later)).2 := by
    intro t1 later
    have hIn : Sum.inr (t1, f0) ∈ regimeShiftCounted := by
      rcases fin2_cases t1 with rfl | rfl <;> decide
    obtain ⟨adv, law⟩ := hFroz (.inr (t1, f0)) hIn
    have hMem3 := (regimeShiftStream_inr_pre t1 B).2
    have h1 := freezesAfterMemory_memoryAt (regimeShiftStreamMember (.inr (t1, f0))) B 3 law later
    have hLaw1 : ∀ (k : Nat) (g : WireStreamObs binaryProbeWireInterface × Rat),
        (B.act (advanceIter adv
          ((regimeShiftStreamMember (.inr (t1, f1))).run B 3).2 k) g).2 =
          adv (advanceIter adv
            ((regimeShiftStreamMember (.inr (t1, f1))).run B 3).2 k) := by
      rw [← hMem3]; exact law
    have h2 := freezesAfterMemory_memoryAt (regimeShiftStreamMember (.inr (t1, f1))) B 3 hLaw1 later
    rw [h1, h2, hMem3]
  rw [regimeShiftStream_total_formula factory B]
  dsimp only
  rw [← (regimeShiftStream_inr_pre f0 B).1, ← (regimeShiftStream_inr_pre f1 B).1,
    ← hMemEq f0 1, ← hMemEq f1 1, ← hMemEq f0 3, ← hMemEq f1 3]
  rw [fin2_pair_sum_zero 1, fin2_pair_sum_zero 16, fin2_pair_sum_zero 16,
    fin2_pair_sum_zero (1 / 128), fin2_pair_sum_zero (1 / 128),
    fin2_pair_sum_zero (1 / 128), fin2_pair_sum_zero (1 / 128)]
  simp only [add_zero, zero_add]
  have h16 : (0 : Rat) ≤ 16 := by decide
  exact (add_le_add (ite_rat_le_pos _ 16 h16) (ite_rat_le_pos _ 16 h16)).trans
    (le_of_eq rat_16_add_16)

theorem wireFactoryStreamAgent_v2_binary_act
    (hSig : binaryProbeWireInterface.iface.signalCount = 0)
    (m : WireState binaryProbeWireInterface)
    (g : WireStreamObs binaryProbeWireInterface × Rat) :
    (wireFactoryStreamAgent v2WireFactory binaryProbeWireInterface hSig 0).act m g =
      ((step probeCfg m g.1.1 (ratToReward32 g.2) g.1.2 (Vector.replicate 0 Binary32.zero)).1,
       (step probeCfg m g.1.1 (ratToReward32 g.2) g.1.2
         (Vector.replicate 0 Binary32.zero)).2.1) := by
  have h0 :=
    wireFactoryStreamAgent_act_eq_poly v2WireFactory binaryProbeWireInterface hSig 0 m g
  have h1 := wireFactoryPolyAgent_act_eq v2WireFactory binaryProbeWireInterface 0
    (v2WireFactory_legal binaryProbeWireInterface) m
    ⟨g.1.1, g.1.2, ratToReward32 g.2, Vector.replicate 0 Binary32.zero⟩
  exact h0.trans (h1.trans ((v2WireFactory_step_eq binaryProbeWireInterface m _).trans
    (v2WireStep_eq_step binaryProbeWireInterface m _)))

private theorem regimeShiftStream_inr_a2_a4_a6_of
    (init : State probeCfg)
    (act : State probeCfg → WireStreamObs binaryProbeWireInterface × Rat → Fin 2 × State probeCfg)
    (hInit : init = State.initial probeCfg 0)
    (hActStep : ∀ (m : State probeCfg) (obs : StructuredObs 0 0)
      (mask : ActionMask probeCfg.maxActions) (r : Rat),
      act m ((obs, mask), r) =
        ((step probeCfg m obs (ratToReward32 r) mask (Vector.replicate 0 Binary32.zero)).1,
         (step probeCfg m obs (ratToReward32 r) mask (Vector.replicate 0 Binary32.zero)).2.1))
    (t1 t2 : Fin 2) :
    let A : AcornVerif.Intent.WorldInterface.Agent
        (WireStreamObs binaryProbeWireInterface) (Fin 2) := ⟨State probeCfg, init, act⟩
    let M := regimeShiftStreamMember (.inr (t1, t2))
    (A.act (M.run A 2).2
      ((regimeShiftEmptyObs, ActionMask.all binaryProbeInterface.maxActions), 0)).1 = t1 ∧
    (A.act (M.run A 4).2
      ((regimeShiftEmptyObs, ActionMask.all binaryProbeInterface.maxActions), 0)).1 = t2 ∧
    (A.act (M.run A 6).2
      ((regimeShiftEmptyObs, ActionMask.all binaryProbeInterface.maxActions), 0)).1 = t2 := by
  intro A M
  let sigs : Vector Binary32 0 := Vector.replicate 0 Binary32.zero
  let allM : ActionMask probeCfg.maxActions := ActionMask.all probeCfg.maxActions
  obtain ⟨_, hS1, hS2, hS3, hS4, hS5, _, _⟩ := regimeShiftStream_run_shape_inr (t1, t2) A
  dsimp only at hS1 hS3 hS5
  have hAct0 : A.act init ((regimeShiftEmptyObs, allM), 0) =
      ((step probeCfg init regimeShiftEmptyObs Binary32.zero allM sigs).1,
       (step probeCfg init regimeShiftEmptyObs Binary32.zero allM sigs).2.1) := by
    change act init ((regimeShiftEmptyObs, allM), 0) = _
    rw [hActStep, ratToReward32_zero]
  let a0 : Fin 2 := (A.act A.initial
    ((regimeShiftEmptyObs, ActionMask.all binaryProbeInterface.maxActions), 0)).1
  have hA0 : a0 = (step probeCfg init regimeShiftEmptyObs Binary32.zero allM sigs).1 :=
    congrArg Prod.fst hAct0
  have hM1 : (M.run A 1).2 =
      (step probeCfg init regimeShiftEmptyObs Binary32.zero allM sigs).2.1 := by
    rw [run_succ_snd M A 0]; exact congrArg Prod.snd hAct0
  have hAct1 : A.act (M.run A 1).2 (M.observe (M.run A 1).1, M.reward (M.run A 1).1) =
      ((step probeCfg (M.run A 1).2 regimeShiftEmptyObs
          (if a0 = t1 then Binary32.one else Binary32.one.negate)
          (singletonMask2 (otherFin2 a0)) sigs).1,
       (step probeCfg (M.run A 1).2 regimeShiftEmptyObs
          (if a0 = t1 then Binary32.one else Binary32.one.negate)
          (singletonMask2 (otherFin2 a0)) sigs).2.1) := by
    by_cases hEq : a0 = t1
    · rw [show (M.run A 1).1 = .probeHit1 a0 by rw [hS1, beq_iff_eq.mpr hEq]; rfl]
      exact (hActStep _ _ _ 1).trans (by rw [ratToReward32_one, ite_eq_left hEq])
    · rw [show (M.run A 1).1 = .probeMiss1 a0 by rw [hS1, beq_false_of_ne hEq]; rfl]
      exact (hActStep _ _ _ (-1)).trans (by rw [ratToReward32_negOne, ite_eq_right hEq])
  have hM2 : (M.run A 2).2 = (step probeCfg (M.run A 1).2 regimeShiftEmptyObs
      (if a0 = t1 then Binary32.one else Binary32.one.negate)
      (singletonMask2 (otherFin2 a0)) sigs).2.1 := by
    rw [run_succ_snd M A 1]; exact congrArg Prod.snd hAct1
  have hAct2 : A.act (M.run A 2).2 ((regimeShiftEmptyObs, allM), 0) =
      ((step probeCfg (M.run A 2).2 regimeShiftEmptyObs Binary32.zero allM sigs).1,
       (step probeCfg (M.run A 2).2 regimeShiftEmptyObs Binary32.zero allM sigs).2.1) := by
    exact (hActStep _ _ _ 0).trans (by rw [ratToReward32_zero])
  let a2 : Fin 2 := (A.act (M.run A 2).2
    ((regimeShiftEmptyObs, ActionMask.all binaryProbeInterface.maxActions), 0)).1
  have hA2 : a2 = (step probeCfg (M.run A 2).2 regimeShiftEmptyObs Binary32.zero allM sigs).1 :=
    congrArg Prod.fst hAct2
  have hM3 : (M.run A 3).2 =
      (step probeCfg (M.run A 2).2 regimeShiftEmptyObs Binary32.zero allM sigs).2.1 := by
    rw [run_succ_snd M A 2, hS2]; exact congrArg Prod.snd hAct2
  have hAct3 : A.act (M.run A 3).2 (M.observe (M.run A 3).1, M.reward (M.run A 3).1) =
      ((step probeCfg (M.run A 3).2 regimeShiftEmptyObs
          (if a2 = t2 then b32_16 else b32_neg16) allM sigs).1,
       (step probeCfg (M.run A 3).2 regimeShiftEmptyObs
          (if a2 = t2 then b32_16 else b32_neg16) allM sigs).2.1) := by
    by_cases hEq : a2 = t2
    · rw [show (M.run A 3).1 = .probeHit2 by rw [hS3, beq_iff_eq.mpr hEq]; rfl]
      exact (hActStep (M.run A 3).2 regimeShiftEmptyObs allM 16).trans
        (by rw [ratToReward32_16, ite_eq_left hEq])
    · rw [show (M.run A 3).1 = .probeMiss2 by rw [hS3, beq_false_of_ne hEq]; rfl]
      exact (hActStep (M.run A 3).2 regimeShiftEmptyObs allM (-16)).trans
        (by rw [ratToReward32_neg16, ite_eq_right hEq])
  have hA3 : (A.act (M.run A 3).2 (M.observe (M.run A 3).1, M.reward (M.run A 3).1)).1 =
      (step probeCfg (M.run A 3).2 regimeShiftEmptyObs
        (if a2 = t2 then b32_16 else b32_neg16) allM sigs).1 := congrArg Prod.fst hAct3
  have hM4 : (M.run A 4).2 = (step probeCfg (M.run A 3).2 regimeShiftEmptyObs
      (if a2 = t2 then b32_16 else b32_neg16) allM sigs).2.1 := by
    rw [run_succ_snd M A 3]; exact congrArg Prod.snd hAct3
  have hAct4 : A.act (M.run A 4).2 ((regimeShiftEmptyObs, allM), 0) =
      ((step probeCfg (M.run A 4).2 regimeShiftEmptyObs Binary32.zero allM sigs).1,
       (step probeCfg (M.run A 4).2 regimeShiftEmptyObs Binary32.zero allM sigs).2.1) := by
    exact (hActStep _ _ _ 0).trans (by rw [ratToReward32_zero])
  let a4 : Fin 2 := (A.act (M.run A 4).2
    ((regimeShiftEmptyObs, ActionMask.all binaryProbeInterface.maxActions), 0)).1
  have hA4 : a4 = (step probeCfg (M.run A 4).2 regimeShiftEmptyObs Binary32.zero allM sigs).1 :=
    congrArg Prod.fst hAct4
  have hM5 : (M.run A 5).2 =
      (step probeCfg (M.run A 4).2 regimeShiftEmptyObs Binary32.zero allM sigs).2.1 := by
    rw [run_succ_snd M A 4, hS4]; exact congrArg Prod.snd hAct4
  have hAct5 : A.act (M.run A 5).2 (M.observe (M.run A 5).1, M.reward (M.run A 5).1) =
      ((step probeCfg (M.run A 5).2 regimeShiftEmptyObs
          (if a4 = t2 then b32_inv128 else b32_negInv128) allM sigs).1,
       (step probeCfg (M.run A 5).2 regimeShiftEmptyObs
          (if a4 = t2 then b32_inv128 else b32_negInv128) allM sigs).2.1) := by
    by_cases hEq : a4 = t2
    · rw [show (M.run A 5).1 = .holdHit2 by rw [hS5, beq_iff_eq.mpr hEq]; rfl]
      exact (hActStep (M.run A 5).2 regimeShiftEmptyObs allM (1 / 128)).trans
        (by rw [ratToReward32_inv128, ite_eq_left hEq])
    · rw [show (M.run A 5).1 = .holdMiss2 by rw [hS5, beq_false_of_ne hEq]; rfl]
      exact (hActStep (M.run A 5).2 regimeShiftEmptyObs allM (-(1 / 128))).trans
        (by rw [ratToReward32_negInv128, ite_eq_right hEq])
  have hA5 : (A.act (M.run A 5).2 (M.observe (M.run A 5).1, M.reward (M.run A 5).1)).1 =
      (step probeCfg (M.run A 5).2 regimeShiftEmptyObs
        (if a4 = t2 then b32_inv128 else b32_negInv128) allM sigs).1 := congrArg Prod.fst hAct5
  have hM6 : (M.run A 6).2 = (step probeCfg (M.run A 5).2 regimeShiftEmptyObs
      (if a4 = t2 then b32_inv128 else b32_negInv128) allM sigs).2.1 := by
    rw [run_succ_snd M A 5]; exact congrArg Prod.snd hAct5
  have hAct6 : A.act (M.run A 6).2 ((regimeShiftEmptyObs, allM), 0) =
      ((step probeCfg (M.run A 6).2 regimeShiftEmptyObs Binary32.zero allM sigs).1,
       (step probeCfg (M.run A 6).2 regimeShiftEmptyObs Binary32.zero allM sigs).2.1) := by
    exact (hActStep _ _ _ 0).trans (by rw [ratToReward32_zero])
  have hA6 : (A.act (M.run A 6).2 ((regimeShiftEmptyObs, allM), 0)).1 =
      (step probeCfg (M.run A 6).2 regimeShiftEmptyObs Binary32.zero allM sigs).1 :=
    congrArg Prod.fst hAct6
  exact v2_step_regimeShiftHold_a2_a4_a6_of regimeShiftEmptyObs rfl 0
    v2Seed0_noExplore2 v2Seed0_noExplore4 v2Seed0_noExplore6 t1 t2
    init hInit a0 (M.run A 1).2 hA0 hM1 (M.run A 2).2 hM2
    a2 (M.run A 3).2 hA2 hM3 _ (M.run A 4).2 hA3 hM4
    a4 (M.run A 5).2 hA4 hM5 _ (M.run A 6).2 hA5 hM6 _ hA6

theorem v2WireFactory_regimeShiftStream_inr_a2_a4_a6 (idx : Fin 2 × Fin 2) :
    let A := wireFactoryStreamAgent v2WireFactory binaryProbeWireInterface rfl 0
    let M := regimeShiftStreamMember (.inr idx)
    (A.act (M.run A 2).2
      ((regimeShiftEmptyObs, ActionMask.all binaryProbeInterface.maxActions), 0)).1 = idx.1 ∧
    (A.act (M.run A 4).2
      ((regimeShiftEmptyObs, ActionMask.all binaryProbeInterface.maxActions), 0)).1 = idx.2 ∧
    (A.act (M.run A 6).2
      ((regimeShiftEmptyObs, ActionMask.all binaryProbeInterface.maxActions), 0)).1 = idx.2 := by
  rcases idx with ⟨t1, t2⟩
  exact regimeShiftStream_inr_a2_a4_a6_of
    (wireFactoryStreamAgent v2WireFactory binaryProbeWireInterface rfl 0).initial
    (wireFactoryStreamAgent v2WireFactory binaryProbeWireInterface rfl 0).act
    (v2WireFactory_init_eq binaryProbeWireInterface 0)
    (fun m obs mask r => wireFactoryStreamAgent_v2_binary_act rfl m ((obs, mask), r))
    t1 t2

private theorem regimeShiftStream_inl_run2_eq_of
    (A : AcornVerif.Intent.WorldInterface.Agent (WireStreamObs binaryProbeWireInterface) (Fin 2))
    (t1 : Fin 2) :
    ((regimeShiftStreamMember (.inl t1)).run A 2).2 =
      ((regimeShiftStreamMember (.inr (t1, t1))).run A 2).2 := by
  have hRun1 : (regimeShiftStreamMember (.inl t1)).run A 1 =
      (regimeShiftStreamMember (.inr (t1, t1))).run A 1 := rfl
  have hRun2 : (regimeShiftStreamMember (.inl t1)).run A 2 =
      (regimeShiftStreamMember (.inr (t1, t1))).run A 2 := by
    change (regimeShiftStreamMember (.inl t1)).next A
      ((regimeShiftStreamMember (.inl t1)).run A 1) =
      (regimeShiftStreamMember (.inr (t1, t1))).next A
      ((regimeShiftStreamMember (.inr (t1, t1))).run A 1)
    rw [hRun1]
    have hS1 := (regimeShiftStream_run_shape_inr (t1, t1) A).2.1
    unfold Member.next; rw [hS1]; cases _ == t1 <;> rfl
  exact congrArg Prod.snd hRun2

theorem v2WireFactory_regimeShiftStream_inl_a2 (t1 : Fin 2) :
    let A := wireFactoryStreamAgent v2WireFactory binaryProbeWireInterface rfl 0
    (A.act ((regimeShiftStreamMember (.inl t1)).run A 2).2
      ((regimeShiftEmptyObs, ActionMask.all binaryProbeInterface.maxActions), 0)).1 = t1 := by
  intro A
  rw [regimeShiftStream_inl_run2_eq_of A t1]
  exact (v2WireFactory_regimeShiftStream_inr_a2_a4_a6 (t1, t1)).1

theorem v2WireFactory_regimeShiftStream_total :
    (regimeShiftStreamTrial v2WireFactory).totalStreamReward
      (regimeShiftStreamTrial v2WireFactory).agent = 32 + 1 / 16 := by
  change (regimeShiftStreamTrial v2WireFactory).totalStreamReward
    (wireFactoryStreamAgent v2WireFactory binaryProbeWireInterface rfl 0) = 32 + 1 / 16
  rw [regimeShiftStream_total_formula v2WireFactory
    (wireFactoryStreamAgent v2WireFactory binaryProbeWireInterface rfl 0)]
  dsimp only
  have h00 := v2WireFactory_regimeShiftStream_inr_a2_a4_a6 (f0, f0)
  have h01 := v2WireFactory_regimeShiftStream_inr_a2_a4_a6 (f0, f1)
  have h10 := v2WireFactory_regimeShiftStream_inr_a2_a4_a6 (f1, f0)
  have h11 := v2WireFactory_regimeShiftStream_inr_a2_a4_a6 (f1, f1)
  rw [v2WireFactory_regimeShiftStream_inl_a2 f0, v2WireFactory_regimeShiftStream_inl_a2 f1,
    h00.1, h00.2.1, h00.2.2, h01.1, h01.2.1, h01.2.2,
    h10.1, h10.2.1, h10.2.2, h11.1, h11.2.1, h11.2.2]
  rw [fin2_pair_sum_zero 1]
  change (0 + (0 + 0)) + (16 + 16) + ((16 + (-16)) + ((-16) + 16)) +
    ((((1 / 128) + (1 / 128)) + ((1 / 128) + (1 / 128))) +
     (((1 / 128) + (1 / 128)) + ((1 / 128) + (1 / 128)))) = 32 + 1 / 16
  rw [rat_eight_inv128, add_neg_cancel, neg_add_cancel, zero_add, zero_add, zero_add, add_zero,
    rat_16_add_16]

private theorem rs_solves_eq {AgentState : WireInterface → Type}
    (factory : PolyWireFactory AgentState)
    (i : RegimeShiftStreamIdx) (n : Nat) :
    (regimeShiftStreamTrial factory).solves (regimeShiftStreamTrial factory).agent i n =
      ((regimeShiftStreamMember i).goal
          ((regimeShiftStreamMember i).run (regimeShiftStreamTrial factory).agent (2 * n)).1 ||
       (regimeShiftStreamMember i).goal
          ((regimeShiftStreamMember i).run
            (regimeShiftStreamTrial factory).agent (2 * n + 1)).1) := by
  unfold StreamTrial.solves StreamTrial.attemptTimes StreamTrial.stateAt
  simp only [regimeShiftStreamTrial, List.range_succ, List.range_zero, List.map_append,
    List.map_cons, List.map_nil, List.any_append, List.any_cons, List.any_nil, Bool.or_false,
    Bool.false_or, Nat.add_zero]

private theorem regimeShiftStream_solves1_inl_of {AgentState : WireInterface → Type}
    (factory : PolyWireFactory AgentState) (t1 : Fin 2)
    (hA2 : let A := wireFactoryStreamAgent factory binaryProbeWireInterface rfl 0
      (A.act ((regimeShiftStreamMember (.inl t1)).run A 2).2
        ((regimeShiftEmptyObs, ActionMask.all binaryProbeInterface.maxActions), 0)).1 = t1) :
    (regimeShiftStreamTrial factory).solves
      (regimeShiftStreamTrial factory).agent (.inl t1) 1 = true := by
  let A := wireFactoryStreamAgent factory binaryProbeWireInterface rfl 0
  rw [rs_solves_eq]
  have h3 := (regimeShiftStream_run_shape_inl t1 A).2.2.2.1
  have hGoal3 : (regimeShiftStreamMember (.inl t1)).goal
      ((regimeShiftStreamMember (.inl t1)).run A 3).1 = true := by
    rw [h3, hA2, beq_self_eq_true]; rfl
  exact (congrArg _ hGoal3).trans (Bool.or_true _)

theorem v2WireFactory_regimeShiftStream_solves1_inl (t1 : Fin 2) :
    (regimeShiftStreamTrial v2WireFactory).solves
      (regimeShiftStreamTrial v2WireFactory).agent (.inl t1) 1 = true :=
  regimeShiftStream_solves1_inl_of v2WireFactory t1 (v2WireFactory_regimeShiftStream_inl_a2 t1)

private theorem regimeShiftStream_solves2_inr_of {AgentState : WireInterface → Type}
    (factory : PolyWireFactory AgentState) (idx : Fin 2 × Fin 2)
    (hA4 : let A := wireFactoryStreamAgent factory binaryProbeWireInterface rfl 0
      (A.act ((regimeShiftStreamMember (.inr idx)).run A 4).2
        ((regimeShiftEmptyObs, ActionMask.all binaryProbeInterface.maxActions), 0)).1 = idx.2) :
    (regimeShiftStreamTrial factory).solves
      (regimeShiftStreamTrial factory).agent (.inr idx) 2 = true := by
  let A := wireFactoryStreamAgent factory binaryProbeWireInterface rfl 0
  rw [rs_solves_eq]
  have h5 := (regimeShiftStream_run_shape_inr idx A).2.2.2.2.2.1
  have hGoal5 : (regimeShiftStreamMember (.inr idx)).goal
      ((regimeShiftStreamMember (.inr idx)).run A 5).1 = true := by
    rw [h5, hA4, beq_self_eq_true]; rfl
  exact (congrArg _ hGoal5).trans (Bool.or_true _)

theorem v2WireFactory_regimeShiftStream_solves2_inr (idx : Fin 2 × Fin 2) :
    (regimeShiftStreamTrial v2WireFactory).solves
      (regimeShiftStreamTrial v2WireFactory).agent (.inr idx) 2 = true :=
  regimeShiftStream_solves2_inr_of v2WireFactory idx
    (v2WireFactory_regimeShiftStream_inr_a2_a4_a6 idx).2.1

private theorem regimeShiftStream_solves3_inr_of {AgentState : WireInterface → Type}
    (factory : PolyWireFactory AgentState) (idx : Fin 2 × Fin 2)
    (hA6 : let A := wireFactoryStreamAgent factory binaryProbeWireInterface rfl 0
      (A.act ((regimeShiftStreamMember (.inr idx)).run A 6).2
        ((regimeShiftEmptyObs, ActionMask.all binaryProbeInterface.maxActions), 0)).1 = idx.2) :
    (regimeShiftStreamTrial factory).solves
      (regimeShiftStreamTrial factory).agent (.inr idx) 3 = true := by
  let A := wireFactoryStreamAgent factory binaryProbeWireInterface rfl 0
  rw [rs_solves_eq]
  have h7 := (regimeShiftStream_run_shape_inr idx A).2.2.2.2.2.2.2
  have hGoal7 : (regimeShiftStreamMember (.inr idx)).goal
      ((regimeShiftStreamMember (.inr idx)).run A 7).1 = true := by
    rw [h7, hA6, beq_self_eq_true]; rfl
  exact (congrArg _ hGoal7).trans (Bool.or_true _)

theorem v2WireFactory_regimeShiftStream_solves3_inr (idx : Fin 2 × Fin 2) :
    (regimeShiftStreamTrial v2WireFactory).solves
      (regimeShiftStreamTrial v2WireFactory).agent (.inr idx) 3 = true :=
  regimeShiftStream_solves3_inr_of v2WireFactory idx
    (v2WireFactory_regimeShiftStream_inr_a2_a4_a6 idx).2.2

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

private theorem regimeShiftStream_reward_ge_neg16 (idx : RegimeShiftStreamIdx)
    (s : RegimeShiftStreamState) :
    -(16 : Rat) ≤ (regimeShiftStreamMember idx).reward s := by
  have hInv : -(16 : Rat) ≤ -(1 / 128) :=
    neg_le_neg (le_trans (le_of_lt (div_lt_one (by decide : (0 : Rat) < 128) |>.mpr (by decide)))
      (by decide : (1 : Rat) ≤ 16))
  cases s with
  | probeHit1 _ | probeMiss1 _ | probeHit2 | probeMiss2 =>
    dsimp only [regimeShiftStreamMember]; decide
  | holdHit2 =>
    dsimp only [regimeShiftStreamMember]
    exact le_trans (by decide : -(16 : Rat) ≤ 0) (le_of_lt rat_pos_inv128)
  | holdMiss2 => dsimp only [regimeShiftStreamMember]; exact hInv
  | ask0 | ask1 | ask2 | done0 | done1 | done2 | done3 =>
    dsimp only [regimeShiftStreamMember]; decide

private theorem regimeShiftStream_reach_hit2 (idx : RegimeShiftStreamIdx) :
    ReachableIn (regimeShiftStreamMember idx) 3 .probeHit2 := by
  cases idx with
  | inl t1 =>
    have h1 : (regimeShiftStreamMember (.inl t1)).step
        (regimeShiftStreamMember (.inl t1)).start t1 = .probeHit1 t1 := by
      simp [regimeShiftStreamMember]
    have h2 : (regimeShiftStreamMember (.inl t1)).step (.probeHit1 t1) f0 = .ask1 := rfl
    have h3 : (regimeShiftStreamMember (.inl t1)).step .ask1 t1 = .probeHit2 := by
      simp [regimeShiftStreamMember]
    exact h3 ▸ .succ t1 (h2 ▸ .succ f0 (h1 ▸ .succ t1 .zero))
  | inr p =>
    rcases p with ⟨t1, t2⟩
    have h1 : (regimeShiftStreamMember (.inr (t1, t2))).step
        (regimeShiftStreamMember (.inr (t1, t2))).start t1 = .probeHit1 t1 := by
      simp [regimeShiftStreamMember]
    have h2 : (regimeShiftStreamMember (.inr (t1, t2))).step (.probeHit1 t1) f0 = .ask1 := rfl
    have h3 : (regimeShiftStreamMember (.inr (t1, t2))).step .ask1 t2 = .probeHit2 := by
      simp [regimeShiftStreamMember]
    exact h3 ▸ .succ t2 (h2 ▸ .succ f0 (h1 ▸ .succ t1 .zero))

private theorem regimeShiftStream_sol1_inl_reward3 {AgentState : WireInterface → Type}
    (factory : PolyWireFactory AgentState)
    (hSol1 : (regimeShiftStreamTrial factory).solves
      (regimeShiftStreamTrial factory).agent (.inl f0) 1 = true) :
    (regimeShiftStreamMember (.inl f0)).reward
      ((regimeShiftStreamTrial factory).stateAt
        (regimeShiftStreamTrial factory).agent (.inl f0) 3) = 16 := by
  rw [rs_solves_eq] at hSol1
  obtain ⟨_, _, h2, h3, _, _, _, _⟩ :=
    regimeShiftStream_run_shape_inl f0 (regimeShiftStreamTrial factory).agent
  have hGoal3 : (regimeShiftStreamMember (.inl f0)).goal
      ((regimeShiftStreamMember (.inl f0)).run
        (regimeShiftStreamTrial factory).agent 3).1 = true := by
    change (regimeShiftStreamMember (.inl f0)).goal
          ((regimeShiftStreamMember (.inl f0)).run
            (regimeShiftStreamTrial factory).agent 2).1 ||
        (regimeShiftStreamMember (.inl f0)).goal
          ((regimeShiftStreamMember (.inl f0)).run
            (regimeShiftStreamTrial factory).agent 3).1 = true at hSol1
    rw [h2] at hSol1
    exact hSol1
  have hStep : ∀ {c : Bool} {x : RegimeShiftStreamState},
      x = (if c = true then .probeHit2 else .probeMiss2) →
      (regimeShiftStreamMember (.inl f0)).goal x = true →
      (regimeShiftStreamMember (.inl f0)).reward x = 16 := by
    intro c x hx hg
    cases c
    · simp only [Bool.false_eq_true, ↓reduceIte] at hx
      rw [hx] at hg; exact Bool.noConfusion hg
    · simp only [↓reduceIte] at hx
      rw [hx]; rfl
  exact hStep h3 hGoal3

private theorem regimeShiftStream_meets_of {AgentState : WireInterface → Type}
    (factory : PolyWireFactory AgentState)
    (hTot : (regimeShiftStreamTrial factory).totalStreamReward
      (regimeShiftStreamTrial factory).agent = 32 + 1 / 16)
    (hWithin : (regimeShiftStreamTrial factory).WithinBound
      (regimeShiftStreamTrial factory).agent)
    (hSol1Inl : (regimeShiftStreamTrial factory).solves
      (regimeShiftStreamTrial factory).agent (.inl f0) 1 = true)
    (hSol2Inr : ∀ idx, (regimeShiftStreamTrial factory).solves
      (regimeShiftStreamTrial factory).agent (.inr idx) 2 = true)
    (hSol3Inr : ∀ idx, (regimeShiftStreamTrial factory).solves
      (regimeShiftStreamTrial factory).agent (.inr idx) 3 = true) :
    streamPostcondition.Meets (regimeShiftStreamTrial factory) := by
  have hAgentRew16 := regimeShiftStream_sol1_inl_reward3 factory hSol1Inl
  refine streamPostcondition_meets.mpr
    ⟨regimeShiftCounted_nodup,
      ⟨show 0 < 3 by decide, show 3 < 2 * 4 by decide⟩,
      show 0 + 1 < 4 by decide,
      ?_,
      ⟨.inl f0, show Sum.inl f0 ∈ regimeShiftCounted by decide,
        1, show 1 + 0 + 1 < 4 by decide, hSol1Inl⟩,
      hWithin, streamMemoryWithin_closed _,
      ?_, (fun hMode => by cases hMode), ?_, ?_, ?_⟩
  · intro idx _ t _ s _
    refine ⟨regimeShiftStreamMember_rewardMatchesGoal idx s, fun _ => ?_⟩
    refine ⟨⟨3, show 3 < 2 * 4 by decide, .probeHit2, regimeShiftStream_reach_hit2 idx, rfl,
        regimeShiftStream_reward_ge_neg16 idx s⟩,
      ⟨.inl f0, show Sum.inl f0 ∈ regimeShiftCounted by decide,
        3, show 3 < 2 * 4 by decide, ?_⟩⟩
    change -((regimeShiftStreamMember (.inl f0)).reward
        ((regimeShiftStreamTrial factory).stateAt
          (regimeShiftStreamTrial factory).agent (.inl f0) 3)) ≤
      (regimeShiftStreamMember idx).reward s
    rw [hAgentRew16]
    exact regimeShiftStream_reward_ge_neg16 idx s
  · intro B hB
    have hEq := regimeShiftStream_keepsNothing_total factory B hB
    change (regimeShiftStreamTrial factory).totalStreamReward B <
      (regimeShiftStreamTrial factory).totalStreamReward
        (regimeShiftStreamTrial factory).agent
    rw [hEq, hTot]
    exact (by decide : (0 : Rat) < 32).trans (lt_add_of_pos_right 32 rat_pos_inv16)
  · intro B _ hF
    have hLe := regimeShiftStream_freezes3_total_le factory B hF
    change (regimeShiftStreamTrial factory).totalStreamReward B <
      (regimeShiftStreamTrial factory).totalStreamReward
        (regimeShiftStreamTrial factory).agent
    rw [hTot]; exact lt_of_le_of_lt hLe (lt_add_of_pos_right 32 rat_pos_inv16)
  · rintro (t1 | ⟨t1, t2⟩)
    · refine ⟨[], Nat.le_refl 0, fun n n' hle hlt hSame hs _ => ?_⟩
      change n' < 4 at hlt
      obtain ⟨h0, _, h2, _, h4, _, h6, _⟩ := regimeShiftStream_run_shape_inl t1
        (regimeShiftStreamTrial factory).agent
      rcases nat_lt4_le_cases hle hlt with
        rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hs
      · have hDiff := hSame 1 (Nat.zero_le 1) (Nat.le_refl 1)
        change ((regimeShiftStreamMember (.inl t1)).run _ 2).1 =
          ((regimeShiftStreamMember (.inl t1)).run _ 0).1 at hDiff
        rw [h2, h0] at hDiff; cases hDiff
      · have hDiff := hSame 1 (Nat.zero_le 1) (Nat.le_succ 1)
        change ((regimeShiftStreamMember (.inl t1)).run _ 2).1 =
          ((regimeShiftStreamMember (.inl t1)).run _ 0).1 at hDiff
        rw [h2, h0] at hDiff; cases hDiff
      · have hDiff := hSame 1 (Nat.zero_le 1) (Nat.le_succ_of_le (Nat.le_succ 1))
        change ((regimeShiftStreamMember (.inl t1)).run _ 2).1 =
          ((regimeShiftStreamMember (.inl t1)).run _ 0).1 at hDiff
        rw [h2, h0] at hDiff; cases hDiff
      · have hDiff := hSame 2 (Nat.le_succ 1) (Nat.le_refl 2)
        change ((regimeShiftStreamMember (.inl t1)).run _ 4).1 =
          ((regimeShiftStreamMember (.inl t1)).run _ 2).1 at hDiff
        rw [h4, h2] at hDiff; cases hDiff
      · have hDiff := hSame 2 (Nat.le_succ 1) (Nat.le_succ 2)
        change ((regimeShiftStreamMember (.inl t1)).run _ 4).1 =
          ((regimeShiftStreamMember (.inl t1)).run _ 2).1 at hDiff
        rw [h4, h2] at hDiff; cases hDiff
      · have hDiff := hSame 3 (Nat.le_succ 2) (Nat.le_refl 3)
        change ((regimeShiftStreamMember (.inl t1)).run _ 6).1 =
          ((regimeShiftStreamMember (.inl t1)).run _ 4).1 at hDiff
        rw [h6, h4] at hDiff; cases hDiff
    · refine ⟨[], Nat.le_refl 0, fun n n' hle hlt hSame hs _ => ?_⟩
      change n' < 4 at hlt
      obtain ⟨h0, _, h2, _, _, _, _, _⟩ := regimeShiftStream_run_shape_inr (t1, t2)
        (regimeShiftStreamTrial factory).agent
      rcases nat_lt4_le_cases hle hlt with
        rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hs
      · have hDiff := hSame 1 (Nat.zero_le 1) (Nat.le_refl 1)
        change ((regimeShiftStreamMember (.inr (t1, t2))).run _ 2).1 =
          ((regimeShiftStreamMember (.inr (t1, t2))).run _ 0).1 at hDiff
        rw [h2, h0] at hDiff; cases hDiff
      · exact hSol2Inr (t1, t2)
      · exact hSol3Inr (t1, t2)
      · exact hSol2Inr (t1, t2)
      · exact hSol3Inr (t1, t2)
      · exact hSol3Inr (t1, t2)
  · rintro (t1 | ⟨t1, t2⟩) n n' hle hlt hSame hs
    · have hlt4 : n' < 4 := by change n' + 0 + 1 < 4 at hlt; omega
      obtain ⟨h0, _, h2, _, h4, _, h6, _⟩ := regimeShiftStream_run_shape_inl t1
        (regimeShiftStreamTrial factory).agent
      rcases nat_lt4_le_cases hle hlt4 with
        rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨_, le_rfl, by omega, hs⟩
      · have hDiff := hSame 1 le_rfl (by decide : 1 < 4)
        change ((regimeShiftStreamMember (.inl t1)).run _ 2).1 =
          ((regimeShiftStreamMember (.inl t1)).run _ 0).1 at hDiff
        rw [h2, h0] at hDiff; cases hDiff
      · have hDiff := hSame 2 le_rfl (by decide : 2 < 4)
        change ((regimeShiftStreamMember (.inl t1)).run _ 4).1 =
          ((regimeShiftStreamMember (.inl t1)).run _ 0).1 at hDiff
        rw [h4, h0] at hDiff; cases hDiff
      · have hDiff := hSame 3 le_rfl (Nat.lt_succ_self 3)
        change ((regimeShiftStreamMember (.inl t1)).run _ 6).1 =
          ((regimeShiftStreamMember (.inl t1)).run _ 0).1 at hDiff
        rw [h6, h0] at hDiff; cases hDiff
      · have hDiff := hSame 2 le_rfl (by decide : 2 < 4)
        change ((regimeShiftStreamMember (.inl t1)).run _ 4).1 =
          ((regimeShiftStreamMember (.inl t1)).run _ 2).1 at hDiff
        rw [h4, h2] at hDiff; cases hDiff
      · have hDiff := hSame 3 le_rfl (Nat.lt_succ_self 3)
        change ((regimeShiftStreamMember (.inl t1)).run _ 6).1 =
          ((regimeShiftStreamMember (.inl t1)).run _ 2).1 at hDiff
        rw [h6, h2] at hDiff; cases hDiff
      · have hDiff := hSame 3 le_rfl (Nat.lt_succ_self 3)
        change ((regimeShiftStreamMember (.inl t1)).run _ 6).1 =
          ((regimeShiftStreamMember (.inl t1)).run _ 4).1 at hDiff
        rw [h6, h4] at hDiff; cases hDiff
    · have hlt4 : n' < 4 := by change n' + 0 + 1 < 4 at hlt; omega
      obtain ⟨h0, _, h2, _, _, _, _, _⟩ := regimeShiftStream_run_shape_inr (t1, t2)
        (regimeShiftStreamTrial factory).agent
      rcases nat_lt4_le_cases hle hlt4 with
        rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨_, le_rfl, by omega, hs⟩
      · have hDiff := hSame 1 le_rfl (by decide : 1 < 4)
        change ((regimeShiftStreamMember (.inr (t1, t2))).run _ 2).1 =
          ((regimeShiftStreamMember (.inr (t1, t2))).run _ 0).1 at hDiff
        rw [h2, h0] at hDiff; cases hDiff
      · exact ⟨2, le_rfl, by omega, hSol2Inr (t1, t2)⟩
      · exact ⟨3, le_rfl, by omega, hSol3Inr (t1, t2)⟩
      · exact ⟨2, le_rfl, by omega, hSol2Inr (t1, t2)⟩
      · exact ⟨3, le_rfl, by omega, hSol3Inr (t1, t2)⟩
      · exact ⟨3, le_rfl, by omega, hSol3Inr (t1, t2)⟩

theorem v2WireFactory_regimeShift_meets_streamPostcondition :
    streamPostcondition.Meets (regimeShiftStreamTrial v2WireFactory) :=
  regimeShiftStream_meets_of v2WireFactory
    v2WireFactory_regimeShiftStream_total
    (v2WireFactory_streamAgent_memoryWithin binaryProbeWireInterface rfl 0)
    (v2WireFactory_regimeShiftStream_solves1_inl ⟨0, by decide⟩)
    v2WireFactory_regimeShiftStream_solves2_inr
    v2WireFactory_regimeShiftStream_solves3_inr

theorem regimeShiftStreamTrial_refutes_const {AgentState : WireInterface → Type}
    (init : (w : WireInterface) → UInt64 → AgentState w)
    (wireEnv : WireInterface → Acorn.Wire.ResourceEnvelope) :
    ¬ streamPostcondition.Meets
      (regimeShiftStreamTrial (constWireFactory AgentState init wireEnv)) := by
  intro hMeets
  have hBeats := (streamPostcondition_meets.mp hMeets).2.2.2.2.2.2.2.1
  have hKeeps := constWireFactory_streamAgent_keepsNothing init wireEnv
    binaryProbeWireInterface rfl 0
  exact Rat.lt_irrefl (hBeats _ hKeeps)

def regimeShiftFrozenWitness :
    AcornVerif.Intent.WorldInterface.Agent
      (WireStreamObs binaryProbeWireInterface) (Fin 2) where
  Memory := Fin 4 × Bool
  initial := (⟨0, by decide⟩, false)
  act m g :=
    match m.1.val with
    | 0 => (⟨0, by decide⟩, (⟨1, by decide⟩, false))
    | 1 => (⟨0, by decide⟩, (⟨2, by decide⟩, !(g.2 == 1)))
    | 2 => (if m.2 then ⟨1, by decide⟩ else ⟨0, by decide⟩, (⟨3, by decide⟩, m.2))
    | _ => (if m.2 then ⟨1, by decide⟩ else ⟨0, by decide⟩, m)

theorem regimeShiftFrozenWitness_withinBound :
    (regimeShiftStreamTrial v2WireFactory).WithinBound regimeShiftFrozenWitness := by
  have hBits := v2StateBits_ge_eight (AgentConfig.forWire binaryProbeWireInterface)
  have hPow : 8 ≤ 2 ^ v2StateBits (AgentConfig.forWire binaryProbeWireInterface) :=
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

private theorem regimeShiftFrozenWitness_freezes3_of
    (M : Member (WireStreamObs binaryProbeWireInterface) (Fin 2)) :
    FreezesAfterMemory regimeShiftFrozenWitness (M.run regimeShiftFrozenWitness 3).2 := by
  have hAct0 : ∀ g, (regimeShiftFrozenWitness.act regimeShiftFrozenWitness.initial g).2.1.val = 1 :=
    fun _ => rfl
  have hAct1 : ∀ (m : Fin 4 × Bool) g, m.1.val = 1 →
      (regimeShiftFrozenWitness.act m g).2.1.val = 2 := by
    intro m g hm; dsimp only [regimeShiftFrozenWitness]; rw [hm]; rfl
  have hAct2 : ∀ (m : Fin 4 × Bool) g, m.1.val = 2 →
      (regimeShiftFrozenWitness.act m g).2.1.val = 3 := by
    intro m g hm; dsimp only [regimeShiftFrozenWitness]; rw [hm]; rfl
  have hAct3 : ∀ (m : Fin 4 × Bool) g, m.1.val = 3 →
      (regimeShiftFrozenWitness.act m g).2 = m := by
    intro m g hm; dsimp only [regimeShiftFrozenWitness]; rw [hm]; rfl
  have h1 : (M.run regimeShiftFrozenWitness 1).2.1.val = 1 := by
    rw [run_succ_snd M regimeShiftFrozenWitness 0]; exact hAct0 _
  have h2 : (M.run regimeShiftFrozenWitness 2).2.1.val = 2 := by
    rw [run_succ_snd M regimeShiftFrozenWitness 1]; exact hAct1 _ _ h1
  have h3 : (M.run regimeShiftFrozenWitness 3).2.1.val = 3 := by
    rw [run_succ_snd M regimeShiftFrozenWitness 2]; exact hAct2 _ _ h2
  have hIter : ∀ k (m : regimeShiftFrozenWitness.Memory), advanceIter id m k = m := by
    intro k; induction k with
    | zero => intro _; rfl
    | succ k ih => intro m; exact ih m
  refine ⟨id, fun later g => ?_⟩
  rw [hIter]
  exact hAct3 _ g h3

theorem regimeShiftFrozenWitness_freezes3 :
    FreezesOnTrial (regimeShiftStreamTrial v2WireFactory) regimeShiftFrozenWitness 3 :=
  fun idx _ => regimeShiftFrozenWitness_freezes3_of (regimeShiftStreamMember idx)

private theorem regimeShiftFrozenWitness_inl_a2 (t1 : Fin 2) :
    (regimeShiftFrozenWitness.act
      ((regimeShiftStreamMember (.inl t1)).run regimeShiftFrozenWitness 2).2
      ((regimeShiftEmptyObs, ActionMask.all binaryProbeInterface.maxActions), 0)).1 = t1 := by
  rcases fin2_cases t1 with rfl | rfl <;> rfl

private theorem regimeShiftFrozenWitness_inr_acts (t1 t2 : Fin 2) :
    let M := regimeShiftStreamMember (.inr (t1, t2))
    (regimeShiftFrozenWitness.act (M.run regimeShiftFrozenWitness 2).2
      ((regimeShiftEmptyObs, ActionMask.all binaryProbeInterface.maxActions), 0)).1 = t1 ∧
    (regimeShiftFrozenWitness.act (M.run regimeShiftFrozenWitness 4).2
      ((regimeShiftEmptyObs, ActionMask.all binaryProbeInterface.maxActions), 0)).1 = t1 ∧
    (regimeShiftFrozenWitness.act (M.run regimeShiftFrozenWitness 6).2
      ((regimeShiftEmptyObs, ActionMask.all binaryProbeInterface.maxActions), 0)).1 = t1 := by
  rcases fin2_cases t1 with rfl | rfl <;> rcases fin2_cases t2 with rfl | rfl <;>
    exact ⟨rfl, rfl, rfl⟩

theorem regimeShiftFrozenWitness_total :
    (regimeShiftStreamTrial v2WireFactory).totalStreamReward regimeShiftFrozenWitness = 32 := by
  rw [regimeShiftStream_total_formula v2WireFactory regimeShiftFrozenWitness]
  dsimp only
  have h00 := regimeShiftFrozenWitness_inr_acts f0 f0
  have h01 := regimeShiftFrozenWitness_inr_acts f0 f1
  have h10 := regimeShiftFrozenWitness_inr_acts f1 f0
  have h11 := regimeShiftFrozenWitness_inr_acts f1 f1
  rw [regimeShiftFrozenWitness_inl_a2 f0, regimeShiftFrozenWitness_inl_a2 f1,
    h00.1, h00.2.1, h00.2.2, h01.1, h01.2.1, h01.2.2,
    h10.1, h10.2.1, h10.2.2, h11.1, h11.2.1, h11.2.2]
  have hA0 : (regimeShiftFrozenWitness.act regimeShiftFrozenWitness.initial
      ((regimeShiftEmptyObs, ActionMask.all binaryProbeInterface.maxActions), 0)).1 = f0 := rfl
  rw [hA0, fin2_pair_sum_zero 1, fin2_pair_sum_zero 16, fin2_pair_sum_zero 16,
    fin2_pair_sum_zero (1 / 128), fin2_pair_sum_zero (1 / 128)]
  change (0 + (0 + 0)) + (16 + 16) + (0 + 0) + ((0 + 0) + (0 + 0)) = 32
  simp only [zero_add, add_zero, rat_16_add_16]

theorem regimeShiftStreamTrial_frozen_beats_keepsNothing :
    let w := regimeShiftStreamTrial v2WireFactory
    w.WithinBound regimeShiftFrozenWitness ∧
      FreezesOnTrial w regimeShiftFrozenWitness w.stopStep ∧
      (∀ B, KeepsNothing B →
        w.totalStreamReward B < w.totalStreamReward regimeShiftFrozenWitness) ∧
      w.totalStreamReward regimeShiftFrozenWitness < w.totalStreamReward w.agent := by
  intro w
  refine ⟨regimeShiftFrozenWitness_withinBound, regimeShiftFrozenWitness_freezes3, ?_, ?_⟩
  · intro B hB
    rw [regimeShiftStream_keepsNothing_total v2WireFactory B hB, regimeShiftFrozenWitness_total]
    decide
  · rw [regimeShiftFrozenWitness_total, v2WireFactory_regimeShiftStream_total]
    exact lt_add_of_pos_right 32 rat_pos_inv16

private theorem regimeShiftStream_sameProblem_2_3_of {AgentState : WireInterface → Type}
    (factory : PolyWireFactory AgentState) (idx : Fin 2 × Fin 2) :
    (regimeShiftStreamTrial factory).SameProblem (.inr idx) 2 3 := by
  obtain ⟨_, _, _, _, h4, _, h6, _⟩ := regimeShiftStream_run_shape_inr idx
    (regimeShiftStreamTrial factory).agent
  change ((regimeShiftStreamMember (.inr idx)).run (regimeShiftStreamTrial factory).agent 6).1 =
    ((regimeShiftStreamMember (.inr idx)).run (regimeShiftStreamTrial factory).agent 4).1
  rw [h6, h4]

theorem v2WireFactory_regimeShiftStream_nonVacuous_keepsSolving :
    let w := regimeShiftStreamTrial v2WireFactory
    ∃ i ∈ w.counted, ∃ n n', n < n' ∧ n' < w.horizon ∧
      (∀ k, n ≤ k → k ≤ n' → w.SameProblem i n k) ∧
      w.solves w.agent i n = true ∧ w.solves w.agent i n' = true := by
  intro w
  refine ⟨.inr (f0, f1),
    show Sum.inr (f0, f1) ∈ regimeShiftCounted by decide,
    2, 3, by decide, by decide, ?_,
    v2WireFactory_regimeShiftStream_solves2_inr (f0, f1),
    v2WireFactory_regimeShiftStream_solves3_inr (f0, f1)⟩
  intro k h1 h2
  rcases Nat.eq_or_lt_of_le h1 with rfl | h1'
  · rfl
  · have hk : k = 3 := Nat.le_antisymm h2 h1'
    subst hk
    exact regimeShiftStream_sameProblem_2_3_of v2WireFactory (f0, f1)

theorem v2WireFactory_regimeShiftStream_nonVacuous_relearns :
    let w := regimeShiftStreamTrial v2WireFactory
    w.solves w.agent (.inl ⟨0, by decide⟩) 1 = true ∧
      w.SameProblem (.inr (⟨0, by decide⟩, ⟨1, by decide⟩)) 2 3 ∧
      w.solves w.agent (.inr (⟨0, by decide⟩, ⟨1, by decide⟩)) 2 = true ∧
      w.solves w.agent (.inr (⟨0, by decide⟩, ⟨1, by decide⟩)) 3 = true :=
  ⟨v2WireFactory_regimeShiftStream_solves1_inl ⟨0, by decide⟩,
    regimeShiftStream_sameProblem_2_3_of v2WireFactory (⟨0, by decide⟩, ⟨1, by decide⟩),
    v2WireFactory_regimeShiftStream_solves2_inr (⟨0, by decide⟩, ⟨1, by decide⟩),
    v2WireFactory_regimeShiftStream_solves3_inr (⟨0, by decide⟩, ⟨1, by decide⟩)⟩

end AcornVerif.V2.AgentV2CapacityRegimeShiftStream
