module

public import AcornVerif.V2.AgentV2CapacityPerceivingStream
public import AcornVerif.V2.AgentV2RegimeShiftFrame2Worlds
public import AcornVerif.V2.CsluStreamRegimeShift

@[expose] public section

namespace AcornVerif.V2.AgentV2CapacityRegimeShiftStream

open LeanIntent
open Acorn Acorn.Poly Acorn.Wire Acorn.R2A2Cap Acorn.V2.Agent
open AcornVerif.PolyKernel AcornVerif.NonInterference
open AcornVerif.Intent.Postcondition
open AcornVerif.Intent.StreamPostcondition
open AcornVerif.Intent.Frame2Implementation
open AcornVerif.V2.AgentV2Core AcornVerif.V2.AgentV2Frame2 AcornVerif.V2.AgentV2Frame2Bridge
open AcornVerif.V2.AgentV2RegimeShiftFrame2Worlds
open AcornVerif.V2.CsluStreamRegimeShift
open AcornVerif.V2.AgentV2CapacityMemory
open AcornVerif.V2.AgentV2CapacityPerceivingStream

inductive RegimeShiftStreamState where
  | ask0
  | probeHit1 (a : Fin 2)
  | probeMiss1 (a : Fin 2)
  | ask1
  | probeHit2
  | probeMiss2
  | shiftHit1 (a : Fin 2)
  | shiftMiss1 (a : Fin 2)
  | shiftHit2 (a : Fin 2)
  | shiftMiss2 (a : Fin 2)
  | shiftPad (a : Fin 2)
  | ask2
  | holdHit (a : Fin 2)
  | holdMiss (a : Fin 2)
  | holdPad (a : Fin 2)
  | done0
  | done1
  | done2
  | done3
  | done4
  | done5
  | done6
  | done7
  deriving DecidableEq

abbrev RegimeShiftStreamIdx : Type := Fin 2 ⊕ (Fin 2 × Fin 2)

def regimeShiftStreamMember (idx : RegimeShiftStreamIdx) :
    Member (WireStreamObs binaryProbeWireInterface) (Fin 2) where
  State := RegimeShiftStreamState
  start := .ask0
  observe := fun
    | .probeHit1 a => (regimeShiftEmptyObs, singletonMask2 (otherFin2 a))
    | .probeMiss1 a => (regimeShiftEmptyObs, singletonMask2 (otherFin2 a))
    | .shiftHit1 a => (regimeShiftEmptyObs, singletonMask2 a)
    | .shiftMiss1 a => (regimeShiftEmptyObs, singletonMask2 a)
    | .shiftHit2 a => (regimeShiftEmptyObs, singletonMask2 a)
    | .shiftMiss2 a => (regimeShiftEmptyObs, singletonMask2 a)
    | .shiftPad a => (regimeShiftEmptyObs, singletonMask2 a)
    | .holdHit a => (regimeShiftEmptyObs, singletonMask2 a)
    | .holdMiss a => (regimeShiftEmptyObs, singletonMask2 a)
    | .holdPad a => (regimeShiftEmptyObs, singletonMask2 a)
    | _ => (regimeShiftEmptyObs, ActionMask.all binaryProbeInterface.maxActions)
  reward := fun
    | .probeHit1 _ => 1
    | .probeMiss1 _ => -1
    | .probeHit2 => 1
    | .probeMiss2 => -1
    | .shiftHit1 _ => 1
    | .shiftMiss1 _ => -1
    | .shiftHit2 _ => 1
    | .shiftMiss2 _ => -1
    | .holdHit _ => 1
    | .holdMiss _ => -1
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
        | .done3, _ => .done4
        | .done4, _ => .done5
        | .done5, _ => .done6
        | .done6, _ => .done7
        | s, _ => s
    | .inr (t1, t2) => fun
        | .ask0, a => if a == t1 then .probeHit1 a else .probeMiss1 a
        | .probeHit1 _, _ => .ask1
        | .probeMiss1 _, _ => .ask1
        | .ask1, a => if a == t2 then .shiftHit1 a else .shiftMiss1 a
        | .shiftHit1 a, _ => .shiftHit2 a
        | .shiftMiss1 a, _ => .shiftMiss2 a
        | .shiftHit2 a, _ => .shiftPad a
        | .shiftMiss2 a, _ => .shiftPad a
        | .shiftPad _, _ => .ask2
        | .ask2, a => if a == t2 then .holdHit a else .holdMiss a
        | .holdHit a, _ => .holdPad a
        | .holdMiss a, _ => .holdPad a
        | .holdPad _, _ => .ask2
        | s, _ => s
  goal := fun
    | .probeHit1 _ => true
    | .probeHit2 => true
    | .shiftHit1 _ => true
    | .shiftHit2 _ => true
    | .holdHit _ => true
    | _ => false

def regimeShiftCounted : List RegimeShiftStreamIdx :=
  [.inl f0, .inl f1, .inr (f0, f0), .inr (f0, f1), .inr (f1, f0), .inr (f1, f1)]

theorem regimeShiftCounted_nodup : regimeShiftCounted.Nodup := by decide

def regimeShiftStreamTrial {AgentState : WireInterface → Type}
    (factory : PolyWireFactory AgentState) : StreamTrial where
  Obs := WireStreamObs binaryProbeWireInterface
  Act := Fin 2
  Index := RegimeShiftStreamIdx
  member := regimeShiftStreamMember
  counted := regimeShiftCounted
  length := 3
  horizon := 4
  lapses := 0
  stopStep := 3
  mode := .twoRivals
  WithinBound := StreamMemoryWithin (v2StateBits (AgentConfig.forWire binaryProbeWireInterface))
  agent := wireFactoryStreamAgent factory binaryProbeWireInterface rfl 0

private theorem rat_pos_1 : (0 : Rat) < 1 := by decide
private theorem rat_not_pos_zero : ¬ (0 : Rat) < 0 := lt_irrefl 0
private theorem rat_not_pos_neg1 : ¬ (0 : Rat) < -1 := by decide

private theorem sum_range12 (f : Nat → Rat) :
    ((List.range 12).map f).sum =
      f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 +
        (f 6 + (f 7 + (f 8 + (f 9 + (f 10 + (f 11 + 0))))))))))) := rfl

theorem regimeShiftStreamMember_rewardMatchesGoal (idx : RegimeShiftStreamIdx)
    (s : RegimeShiftStreamState) :
    0 < (regimeShiftStreamMember idx).reward s ↔ (regimeShiftStreamMember idx).goal s = true := by
  cases s with
  | probeHit1 _ | probeHit2 | shiftHit1 _ | shiftHit2 _ | holdHit _ =>
    exact ⟨fun _ => rfl, fun _ => rat_pos_1⟩
  | probeMiss1 _ | probeMiss2 | shiftMiss1 _ | shiftMiss2 _ | holdMiss _ =>
    exact ⟨fun h => absurd h rat_not_pos_neg1, fun h => nomatch h⟩
  | ask0 | ask1 | shiftPad _ | ask2 | holdPad _
  | done0 | done1 | done2 | done3 | done4 | done5 | done6 | done7 =>
    exact ⟨fun h => absurd h rat_not_pos_zero, fun h => nomatch h⟩

theorem regimeShiftStreamMember_reward_ge_neg1 (idx : RegimeShiftStreamIdx)
    (s : RegimeShiftStreamState) :
    -(1 : Rat) ≤ (regimeShiftStreamMember idx).reward s := by
  cases s <;> dsimp only [regimeShiftStreamMember] <;> decide

theorem regimeShiftStream_run_shape_inl (t1 : Fin 2)
    (B : AcornVerif.Intent.WorldInterface.Agent
      (WireStreamObs binaryProbeWireInterface) (Fin 2)) :
    let M := regimeShiftStreamMember (.inl t1)
    let obsE : WireStreamObs binaryProbeWireInterface :=
      (regimeShiftEmptyObs, ActionMask.all binaryProbeInterface.maxActions)
    let a0 := (B.act B.initial (obsE, 0)).1
    let a2 := (B.act (M.run B 2).2 (obsE, 0)).1
    (M.run B 0).1 = .ask0 ∧
    (M.run B 1).1 = (if a0 == t1 then .probeHit1 a0 else .probeMiss1 a0) ∧
    (M.run B 2).1 = .ask1 ∧
    (M.run B 3).1 = (if a2 == t1 then .probeHit2 else .probeMiss2) ∧
    (M.run B 4).1 = .done0 ∧
    (M.run B 5).1 = .done1 ∧
    (M.run B 6).1 = .done2 ∧
    (M.run B 7).1 = .done3 ∧
    (M.run B 8).1 = .done4 ∧
    (M.run B 9).1 = .done5 ∧
    (M.run B 10).1 = .done6 ∧
    (M.run B 11).1 = .done7 := by
  intro M obsE a0 a2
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
  have h8 : (M.run B 8).1 = .done4 := by rw [run_succ_fst, h7]; rfl
  have h9 : (M.run B 9).1 = .done5 := by rw [run_succ_fst, h8]; rfl
  have h10 : (M.run B 10).1 = .done6 := by rw [run_succ_fst, h9]; rfl
  have h11 : (M.run B 11).1 = .done7 := by rw [run_succ_fst, h10]; rfl
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩

theorem regimeShiftStream_run_shape_inr (idx : Fin 2 × Fin 2)
    (B : AcornVerif.Intent.WorldInterface.Agent
      (WireStreamObs binaryProbeWireInterface) (Fin 2)) :
    let M := regimeShiftStreamMember (.inr idx)
    let obsE : WireStreamObs binaryProbeWireInterface :=
      (regimeShiftEmptyObs, ActionMask.all binaryProbeInterface.maxActions)
    let a0 := (B.act B.initial (obsE, 0)).1
    let a2 := (B.act (M.run B 2).2 (obsE, 0)).1
    let a6 := (B.act (M.run B 6).2 (obsE, 0)).1
    let a9 := (B.act (M.run B 9).2 (obsE, 0)).1
    (M.run B 0).1 = .ask0 ∧
    (M.run B 1).1 = (if a0 == idx.1 then .probeHit1 a0 else .probeMiss1 a0) ∧
    (M.run B 2).1 = .ask1 ∧
    (M.run B 3).1 = (if a2 == idx.2 then .shiftHit1 a2 else .shiftMiss1 a2) ∧
    (M.run B 4).1 = (if a2 == idx.2 then .shiftHit2 a2 else .shiftMiss2 a2) ∧
    (M.run B 5).1 = .shiftPad a2 ∧
    (M.run B 6).1 = .ask2 ∧
    (M.run B 7).1 = (if a6 == idx.2 then .holdHit a6 else .holdMiss a6) ∧
    (M.run B 8).1 = .holdPad a6 ∧
    (M.run B 9).1 = .ask2 ∧
    (M.run B 10).1 = (if a9 == idx.2 then .holdHit a9 else .holdMiss a9) ∧
    (M.run B 11).1 = .holdPad a9 := by
  intro M obsE a0 a2 a6 a9
  have h0 : (M.run B 0).1 = .ask0 := rfl
  have h1 : (M.run B 1).1 = if a0 == idx.1 then .probeHit1 a0 else .probeMiss1 a0 := rfl
  have h2 : (M.run B 2).1 = .ask1 := by
    rw [run_succ_fst, h1]; cases a0 == idx.1 <;> rfl
  have h3 : (M.run B 3).1 = if a2 == idx.2 then .shiftHit1 a2 else .shiftMiss1 a2 := by
    rw [run_succ_fst, h2]; rfl
  have h4 : (M.run B 4).1 = if a2 == idx.2 then .shiftHit2 a2 else .shiftMiss2 a2 := by
    rw [run_succ_fst, h3]; cases a2 == idx.2 <;> rfl
  have h5 : (M.run B 5).1 = .shiftPad a2 := by
    rw [run_succ_fst, h4]; cases a2 == idx.2 <;> rfl
  have h6 : (M.run B 6).1 = .ask2 := by rw [run_succ_fst, h5]; rfl
  have h7 : (M.run B 7).1 = if a6 == idx.2 then .holdHit a6 else .holdMiss a6 := by
    rw [run_succ_fst, h6]; rfl
  have h8 : (M.run B 8).1 = .holdPad a6 := by
    rw [run_succ_fst, h7]; cases a6 == idx.2 <;> rfl
  have h9 : (M.run B 9).1 = .ask2 := by rw [run_succ_fst, h8]; rfl
  have h10 : (M.run B 10).1 = if a9 == idx.2 then .holdHit a9 else .holdMiss a9 := by
    rw [run_succ_fst, h9]; rfl
  have h11 : (M.run B 11).1 = .holdPad a9 := by
    rw [run_succ_fst, h10]; cases a9 == idx.2 <;> rfl
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩

theorem regimeShiftStream_earned_inl (t1 : Fin 2)
    (B : AcornVerif.Intent.WorldInterface.Agent
      (WireStreamObs binaryProbeWireInterface) (Fin 2)) :
    let M := regimeShiftStreamMember (.inl t1)
    let obsE : WireStreamObs binaryProbeWireInterface :=
      (regimeShiftEmptyObs, ActionMask.all binaryProbeInterface.maxActions)
    let a0 := (B.act B.initial (obsE, 0)).1
    let a2 := (B.act (M.run B 2).2 (obsE, 0)).1
    ((List.range 12).map fun t => M.reward (M.run B t).1).sum =
      (if a0 == t1 then (1 : Rat) else -1) + (if a2 == t1 then (1 : Rat) else -1) := by
  intro M obsE a0 a2
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ :=
    regimeShiftStream_run_shape_inl t1 B
  rw [sum_range12, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
  have hR1 : M.reward (if a0 == t1 then .probeHit1 a0 else .probeMiss1 a0) =
      if a0 == t1 then (1 : Rat) else -1 := by cases a0 == t1 <;> rfl
  have hR3 : M.reward (if a2 == t1 then .probeHit2 else .probeMiss2) =
      if a2 == t1 then (1 : Rat) else -1 := by cases a2 == t1 <;> rfl
  change 0 + (M.reward _ + (0 + (M.reward _ +
    (0 + (0 + (0 + (0 + (0 + (0 + (0 + (0 + 0))))))))))) = _
  rw [hR1, hR3]
  ring

theorem regimeShiftStream_earned_inr (idx : Fin 2 × Fin 2)
    (B : AcornVerif.Intent.WorldInterface.Agent
      (WireStreamObs binaryProbeWireInterface) (Fin 2)) :
    let M := regimeShiftStreamMember (.inr idx)
    let obsE : WireStreamObs binaryProbeWireInterface :=
      (regimeShiftEmptyObs, ActionMask.all binaryProbeInterface.maxActions)
    let a0 := (B.act B.initial (obsE, 0)).1
    let a2 := (B.act (M.run B 2).2 (obsE, 0)).1
    let a6 := (B.act (M.run B 6).2 (obsE, 0)).1
    let a9 := (B.act (M.run B 9).2 (obsE, 0)).1
    ((List.range 12).map fun t => M.reward (M.run B t).1).sum =
      (if a0 == idx.1 then (1 : Rat) else -1) +
        (if a2 == idx.2 then (1 : Rat) else -1) +
        (if a2 == idx.2 then (1 : Rat) else -1) +
        (if a6 == idx.2 then (1 : Rat) else -1) +
        (if a9 == idx.2 then (1 : Rat) else -1) := by
  intro M obsE a0 a2 a6 a9
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ :=
    regimeShiftStream_run_shape_inr idx B
  rw [sum_range12, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
  have hR1 : M.reward (if a0 == idx.1 then .probeHit1 a0 else .probeMiss1 a0) =
      if a0 == idx.1 then (1 : Rat) else -1 := by cases a0 == idx.1 <;> rfl
  have hR3 : M.reward (if a2 == idx.2 then .shiftHit1 a2 else .shiftMiss1 a2) =
      if a2 == idx.2 then (1 : Rat) else -1 := by cases a2 == idx.2 <;> rfl
  have hR4 : M.reward (if a2 == idx.2 then .shiftHit2 a2 else .shiftMiss2 a2) =
      if a2 == idx.2 then (1 : Rat) else -1 := by cases a2 == idx.2 <;> rfl
  have hR7 : M.reward (if a6 == idx.2 then .holdHit a6 else .holdMiss a6) =
      if a6 == idx.2 then (1 : Rat) else -1 := by cases a6 == idx.2 <;> rfl
  have hR10 : M.reward (if a9 == idx.2 then .holdHit a9 else .holdMiss a9) =
      if a9 == idx.2 then (1 : Rat) else -1 := by cases a9 == idx.2 <;> rfl
  change 0 + (M.reward _ + (0 + (M.reward _ + (M.reward _ + (0 +
    (0 + (M.reward _ + (0 + (0 + (M.reward _ + (0 + 0))))))))))) = _
  rw [hR1, hR3, hR4, hR7, hR10]
  ring

theorem regimeShiftStream_total_formula {AgentState : WireInterface → Type}
    (factory : PolyWireFactory AgentState)
    (B : AcornVerif.Intent.WorldInterface.Agent
      (WireStreamObs binaryProbeWireInterface) (Fin 2)) :
    let obsE : WireStreamObs binaryProbeWireInterface :=
      (regimeShiftEmptyObs, ActionMask.all binaryProbeInterface.maxActions)
    let actL (t1 : Fin 2) :=
      (B.act ((regimeShiftStreamMember (.inl t1)).run B 2).2 (obsE, 0)).1
    let actR (i : Fin 2 × Fin 2) (t : Nat) :=
      (B.act ((regimeShiftStreamMember (.inr i)).run B t).2 (obsE, 0)).1
    let f1r (x y : Fin 2) : Rat := if x == y then 1 else -1
    (regimeShiftStreamTrial factory).totalStreamReward B =
      (f1r (actL f0) f0 + f1r (actL f1) f1) +
      2 * ((f1r (actR (f0, f0) 2) f0 + f1r (actR (f0, f1) 2) f1) +
           (f1r (actR (f1, f0) 2) f0 + f1r (actR (f1, f1) 2) f1)) +
      ((f1r (actR (f0, f0) 6) f0 + f1r (actR (f0, f1) 6) f1) +
       (f1r (actR (f1, f0) 6) f0 + f1r (actR (f1, f1) 6) f1)) +
      ((f1r (actR (f0, f0) 9) f0 + f1r (actR (f0, f1) 9) f1) +
       (f1r (actR (f1, f0) 9) f0 + f1r (actR (f1, f1) 9) f1)) := by
  intro obsE actL actR f1r
  let a0 := (B.act B.initial (obsE, 0)).1
  unfold StreamTrial.totalStreamReward StreamTrial.streamEarned StreamTrial.horizonSteps
    StreamTrial.stateAt
  simp only [regimeShiftStreamTrial, regimeShiftCounted, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero]
  rw [regimeShiftStream_earned_inl f0 B, regimeShiftStream_earned_inl f1 B,
    regimeShiftStream_earned_inr (f0, f0) B, regimeShiftStream_earned_inr (f0, f1) B,
    regimeShiftStream_earned_inr (f1, f0) B, regimeShiftStream_earned_inr (f1, f1) B]
  have hZ : f1r a0 f0 + f1r a0 f1 = 0 := fin2_pair_sum_zero 1 a0
  dsimp only [f1r, actL, actR, a0, obsE] at hZ ⊢
  linarith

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
  have hInr60 := keepsNothing_memory_eq (regimeShiftStreamMember (.inr (f0, f0)))
    (regimeShiftStreamMember (.inr (f0, f1))) B hK 6
  have hInr61 := keepsNothing_memory_eq (regimeShiftStreamMember (.inr (f1, f0)))
    (regimeShiftStreamMember (.inr (f1, f1))) B hK 6
  have hInr90 := keepsNothing_memory_eq (regimeShiftStreamMember (.inr (f0, f0)))
    (regimeShiftStreamMember (.inr (f0, f1))) B hK 9
  have hInr91 := keepsNothing_memory_eq (regimeShiftStreamMember (.inr (f1, f0)))
    (regimeShiftStreamMember (.inr (f1, f1))) B hK 9
  rw [← hInl2, ← hInr20, ← hInr21, ← hInr60, ← hInr61, ← hInr90, ← hInr91]
  rw [fin2_pair_sum_zero 1, fin2_pair_sum_zero 1, fin2_pair_sum_zero 1,
    fin2_pair_sum_zero 1, fin2_pair_sum_zero 1, fin2_pair_sum_zero 1, fin2_pair_sum_zero 1]
  ring

theorem regimeShiftStream_freezes3_total_le {AgentState : WireInterface → Type}
    (factory : PolyWireFactory AgentState)
    (B : AcornVerif.Intent.WorldInterface.Agent
      (WireStreamObs binaryProbeWireInterface) (Fin 2))
    (hFroz : FreezesOnTrial (regimeShiftStreamTrial factory) B 3) :
    (regimeShiftStreamTrial factory).totalStreamReward B ≤ 2 := by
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
    ← hMemEq f0 3, ← hMemEq f1 3, ← hMemEq f0 6, ← hMemEq f1 6]
  rw [fin2_pair_sum_zero 1, fin2_pair_sum_zero 1, fin2_pair_sum_zero 1,
    fin2_pair_sum_zero 1, fin2_pair_sum_zero 1, fin2_pair_sum_zero 1]
  have hLe0 : (if (B.act ((regimeShiftStreamMember (.inl f0)).run B 2).2
      ((regimeShiftEmptyObs, ActionMask.all binaryProbeInterface.maxActions), 0)).1 == f0
      then (1 : Rat) else -1) ≤ 1 := by split_ifs <;> decide
  have hLe1 : (if (B.act ((regimeShiftStreamMember (.inl f1)).run B 2).2
      ((regimeShiftEmptyObs, ActionMask.all binaryProbeInterface.maxActions), 0)).1 == f1
      then (1 : Rat) else -1) ≤ 1 := by split_ifs <;> decide
  linarith

abbrev rsCsluAgent :
    AcornVerif.Intent.WorldInterface.Agent (WireStreamObs rsW) (Fin 2) :=
  wireFactoryStreamAgent Acorn.Cslu.csluWireFactory rsW rfl 0

theorem cslu_rs_stream_act_eq (m : Acorn.Cslu.CsluState rsW)
    (obs : StructuredObs 0 0) (mask : ActionMask binaryProbeInterface.maxActions) (r : Rat) :
    rsCsluAgent.act m ((obs, mask), r) =
      Acorn.Cslu.csluWireFactory.step rsW m
        ⟨obs, mask, ratToReward32 r, Vector.replicate 0 Binary32.zero⟩ :=
  (wireFactoryStreamAgent_act_eq_poly Acorn.Cslu.csluWireFactory rsW rfl 0 m ((obs, mask), r)).trans
    (wireFactoryPolyAgent_act_eq Acorn.Cslu.csluWireFactory rsW 0
      (Acorn.Cslu.csluWireFactory_legal rsW) m _)

theorem cslu_rs_stream_act_fst_eq (m : Acorn.Cslu.CsluState rsW)
    (mask : ActionMask binaryProbeInterface.maxActions) (r : Rat) (rb : Binary32)
    (a : Fin 2) (m' : Acorn.Cslu.CsluState rsW)
    (hR : ratToReward32 r = rb)
    (hStep : Acorn.Cslu.csluWireFactory.step rsW m (rsPercept mask rb) = (a, m')) :
    (rsCsluAgent.act m ((regimeShiftEmptyObs, mask), r)).1 = a := by
  have hEq := cslu_rs_stream_act_eq m regimeShiftEmptyObs mask r
  rw [hR] at hEq
  exact congrArg Prod.fst (hEq.trans hStep)

theorem cslu_rs_stream_act_snd_eq (m : Acorn.Cslu.CsluState rsW)
    (mask : ActionMask binaryProbeInterface.maxActions) (r : Rat) (rb : Binary32)
    (a : Fin 2) (m' : Acorn.Cslu.CsluState rsW)
    (hR : ratToReward32 r = rb)
    (hStep : Acorn.Cslu.csluWireFactory.step rsW m (rsPercept mask rb) = (a, m')) :
    (rsCsluAgent.act m ((regimeShiftEmptyObs, mask), r)).2 = m' := by
  have hEq := cslu_rs_stream_act_eq m regimeShiftEmptyObs mask r
  rw [hR] at hEq
  exact congrArg Prod.snd (hEq.trans hStep)

private theorem v2_rs_stream_bisim (idx : RegimeShiftStreamIdx) :
    ∀ t : Nat, t ≤ Acorn.Or3.or3MinEvalSeen →
      let Av := wireFactoryStreamAgent v2WireFactory rsW rfl 0
      let M := regimeShiftStreamMember idx
      (M.run Av t).1 = (M.run rsCsluAgent t).1 ∧
      Acorn.Cslu.CsluStateEquiv rsW ((M.run Av t).2.cslu.toState rsW) (M.run rsCsluAgent t).2 ∧
      (M.run Av t).2.or2.val.base.stepIdx.toNat = t ∧
      (M.run Av t).2.or3.val.fifo.stepIdx.toNat = t
  | 0, _ =>
    ⟨rfl, v2WireInit_cslu_equiv rsW 0,
      congrArg UInt64.toNat (v2WireInit_or2_stepIdx rsW 0),
      congrArg UInt64.toNat (v2WireInit_or3_stepIdx rsW 0)⟩
  | t + 1, hLe => by
      dsimp only
      have ih := v2_rs_stream_bisim idx t (Nat.le_of_succ_le hLe)
      dsimp only at ih
      let Av := wireFactoryStreamAgent v2WireFactory rsW rfl 0
      let M := regimeShiftStreamMember idx
      let s := (M.run Av t).1
      let g := (M.observe s, M.reward s)
      let p : PolyPercept rsW.iface :=
        ⟨g.1.1, g.1.2, ratToReward32 g.2, Vector.replicate 0 Binary32.zero⟩
      have h2Lt : (M.run Av t).2.or2.val.base.stepIdx.toNat < Acorn.Or2.minEvalSeen := by
        rw [ih.2.2.1]; change t < Acorn.Or3.or3MinEvalSeen; omega
      have h3Lt : (M.run Av t).2.or3.val.fifo.stepIdx.toNat < Acorn.Or3.or3MinEvalSeen := by
        rw [ih.2.2.2]; omega
      have hStep := v2WireStep_cslu_equiv_lt16 rsW (M.run Av t).2 (M.run rsCsluAgent t).2 p
        ih.2.1 h2Lt h3Lt
      have hAv : Av.act (M.run Av t).2 g = v2WireFactory.step rsW (M.run Av t).2 p :=
        (wireFactoryStreamAgent_act_eq_poly v2WireFactory rsW rfl 0 _ g).trans
          (wireFactoryPolyAgent_act_eq v2WireFactory rsW 0 (v2WireFactory_legal rsW) _ p)
      have hAr : rsCsluAgent.act (M.run rsCsluAgent t).2 g =
          Acorn.Cslu.csluWireFactory.step rsW (M.run rsCsluAgent t).2 p :=
        (wireFactoryStreamAgent_act_eq_poly Acorn.Cslu.csluWireFactory rsW rfl 0 _ g).trans
          (wireFactoryPolyAgent_act_eq Acorn.Cslu.csluWireFactory rsW 0
            (Acorn.Cslu.csluWireFactory_legal rsW) _ p)
      have hSndV : (M.run Av (t + 1)).2 = (v2WireFactory.step rsW (M.run Av t).2 p).2 := by
        rw [run_succ_snd M Av t]
        change (Av.act (M.run Av t).2 g).2 = _
        rw [hAv]
      have hSndR : (M.run rsCsluAgent (t + 1)).2 =
          (Acorn.Cslu.csluWireFactory.step rsW (M.run rsCsluAgent t).2 p).2 := by
        rw [run_succ_snd M rsCsluAgent t, ← ih.1]
        change (rsCsluAgent.act (M.run rsCsluAgent t).2 g).2 = _
        rw [hAr]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [run_succ_fst M Av t, run_succ_fst M rsCsluAgent t, ← ih.1]
        change M.step s (Av.act (M.run Av t).2 g).1 =
          M.step s (rsCsluAgent.act (M.run rsCsluAgent t).2 g).1
        rw [hAv, hAr, hStep.1]
      · rw [hSndV, hSndR]; exact hStep.2.1
      · rw [hSndV, hStep.2.2.1, ih.2.2.1]
      · rw [hSndV, hStep.2.2.2, ih.2.2.2]

theorem v2_rs_stream_act_eq_cslu (idx : RegimeShiftStreamIdx) (t : Nat)
    (ht : t < Acorn.Or3.or3MinEvalSeen)
    (g : WireStreamObs rsW × Rat) :
    let Av := wireFactoryStreamAgent v2WireFactory rsW rfl 0
    let M := regimeShiftStreamMember idx
    (Av.act (M.run Av t).2 g).1 = (rsCsluAgent.act (M.run rsCsluAgent t).2 g).1 := by
  dsimp only
  let Av := wireFactoryStreamAgent v2WireFactory rsW rfl 0
  let M := regimeShiftStreamMember idx
  let p : PolyPercept rsW.iface :=
    ⟨g.1.1, g.1.2, ratToReward32 g.2, Vector.replicate 0 Binary32.zero⟩
  have hBis := v2_rs_stream_bisim idx t (Nat.le_of_lt ht)
  have hStep := v2WireStep_cslu_equiv_lt16 rsW (M.run Av t).2 (M.run rsCsluAgent t).2 p
    hBis.2.1 (by rw [hBis.2.2.1]; exact ht) (by rw [hBis.2.2.2]; exact ht)
  have hAv : Av.act (M.run Av t).2 g = v2WireFactory.step rsW (M.run Av t).2 p :=
    (wireFactoryStreamAgent_act_eq_poly v2WireFactory rsW rfl 0 _ g).trans
      (wireFactoryPolyAgent_act_eq v2WireFactory rsW 0 (v2WireFactory_legal rsW) _ p)
  have hAr : rsCsluAgent.act (M.run rsCsluAgent t).2 g =
      Acorn.Cslu.csluWireFactory.step rsW (M.run rsCsluAgent t).2 p :=
    (wireFactoryStreamAgent_act_eq_poly Acorn.Cslu.csluWireFactory rsW rfl 0 _ g).trans
      (wireFactoryPolyAgent_act_eq Acorn.Cslu.csluWireFactory rsW 0
        (Acorn.Cslu.csluWireFactory_legal rsW) _ p)
  rw [hAv, hAr]; exact hStep.1

private theorem rsStream_inr_a2_a6_a9_cslu (t1 t2 : Fin 2) :
    let M := regimeShiftStreamMember (.inr (t1, t2))
    let obsE : WireStreamObs rsW :=
      (regimeShiftEmptyObs, ActionMask.all binaryProbeInterface.maxActions)
    (rsCsluAgent.act (M.run rsCsluAgent 2).2 (obsE, 0)).1 = t1 ∧
    (rsCsluAgent.act (M.run rsCsluAgent 6).2 (obsE, 0)).1 = t2 ∧
    (rsCsluAgent.act (M.run rsCsluAgent 9).2 (obsE, 0)).1 = t2 := by
  dsimp only
  let M := regimeShiftStreamMember (.inr (t1, t2))
  let maskAll := ActionMask.all binaryProbeInterface.maxActions
  let pAll0 : PolyPercept rsW.iface := rsPercept maskAll Binary32.zero
  have hC := csluWireFactory_rsStream_inr_steps t1 t2
  dsimp only at hC
  obtain ⟨s0, hS0⟩ : ∃ r : Acorn.Cslu.CsluState rsW,
      Acorn.Cslu.csluWireFactory.init rsW 0 = r := ⟨_, rfl⟩
  obtain ⟨a0, s1, hOut0⟩ : ∃ (a : Fin 2) (r : Acorn.Cslu.CsluState rsW),
      Acorn.Cslu.csluWireFactory.step rsW s0 pAll0 = (a, r) := ⟨_, _, rfl⟩
  let hit1 : Bool := a0 == t1
  let rew1 : Binary32 := if hit1 then Binary32.one else Binary32.one.negate
  let p1 : PolyPercept rsW.iface := rsPercept (singletonMask2 (otherFin2 a0)) rew1
  obtain ⟨a1, s2, hOut1⟩ : ∃ (a : Fin 2) (r : Acorn.Cslu.CsluState rsW),
      Acorn.Cslu.csluWireFactory.step rsW s1 p1 = (a, r) := ⟨_, _, rfl⟩
  obtain ⟨a2Out, s3, hOut2⟩ : ∃ (a : Fin 2) (r : Acorn.Cslu.CsluState rsW),
      Acorn.Cslu.csluWireFactory.step rsW s2 pAll0 = (a, r) := ⟨_, _, rfl⟩
  let same : Bool := t1 == t2
  let rew3 : Binary32 := if same then Binary32.one else Binary32.one.negate
  let p3 : PolyPercept rsW.iface := rsPercept (singletonMask2 t1) rew3
  let p5 : PolyPercept rsW.iface := rsPercept (singletonMask2 t1) Binary32.zero
  obtain ⟨a3, s4, hOut3⟩ : ∃ (a : Fin 2) (r : Acorn.Cslu.CsluState rsW),
      Acorn.Cslu.csluWireFactory.step rsW s3 p3 = (a, r) := ⟨_, _, rfl⟩
  obtain ⟨a4, s5, hOut4⟩ : ∃ (a : Fin 2) (r : Acorn.Cslu.CsluState rsW),
      Acorn.Cslu.csluWireFactory.step rsW s4 p3 = (a, r) := ⟨_, _, rfl⟩
  obtain ⟨a5, s6, hOut5⟩ : ∃ (a : Fin 2) (r : Acorn.Cslu.CsluState rsW),
      Acorn.Cslu.csluWireFactory.step rsW s5 p5 = (a, r) := ⟨_, _, rfl⟩
  obtain ⟨a6Out, s7, hOut6⟩ : ∃ (a : Fin 2) (r : Acorn.Cslu.CsluState rsW),
      Acorn.Cslu.csluWireFactory.step rsW s6 pAll0 = (a, r) := ⟨_, _, rfl⟩
  let p7 : PolyPercept rsW.iface := rsPercept (singletonMask2 t2) Binary32.one
  obtain ⟨a7, s8, hOut7⟩ : ∃ (a : Fin 2) (r : Acorn.Cslu.CsluState rsW),
      Acorn.Cslu.csluWireFactory.step rsW s7 p7 = (a, r) := ⟨_, _, rfl⟩
  let p8 : PolyPercept rsW.iface := rsPercept (singletonMask2 t2) Binary32.zero
  obtain ⟨a8, s9, hOut8⟩ : ∃ (a : Fin 2) (r : Acorn.Cslu.CsluState rsW),
      Acorn.Cslu.csluWireFactory.step rsW s8 p8 = (a, r) := ⟨_, _, rfl⟩
  rw [hS0, hOut0] at hC
  dsimp only at hC
  change (Acorn.Cslu.csluWireFactory.step rsW
      (Acorn.Cslu.csluWireFactory.step rsW s1 p1).2 pAll0).1 = t1 ∧
    (Acorn.Cslu.csluWireFactory.step rsW
      (Acorn.Cslu.csluWireFactory.step rsW
        (Acorn.Cslu.csluWireFactory.step rsW
          (Acorn.Cslu.csluWireFactory.step rsW
            (Acorn.Cslu.csluWireFactory.step rsW
              (Acorn.Cslu.csluWireFactory.step rsW s1 p1).2 pAll0).2
            p3).2 p3).2 p5).2 pAll0).1 = t2 ∧
    (Acorn.Cslu.csluWireFactory.step rsW
      (Acorn.Cslu.csluWireFactory.step rsW
        (Acorn.Cslu.csluWireFactory.step rsW
          (Acorn.Cslu.csluWireFactory.step rsW
            (Acorn.Cslu.csluWireFactory.step rsW
              (Acorn.Cslu.csluWireFactory.step rsW
                (Acorn.Cslu.csluWireFactory.step rsW
                  (Acorn.Cslu.csluWireFactory.step rsW
                    (Acorn.Cslu.csluWireFactory.step rsW s1 p1).2 pAll0).2
                  p3).2 p3).2 p5).2 pAll0).2 p7).2 p8).2 pAll0).1 = t2 at hC
  rw [hOut1, hOut2, hOut3, hOut4, hOut5, hOut6, hOut7, hOut8] at hC
  dsimp only at hC
  have hRun1 : M.run rsCsluAgent 1 = (if hit1 then .probeHit1 a0 else .probeMiss1 a0, s1) := by
    have hInit : rsCsluAgent.initial = s0 := hS0
    refine Prod.ext ?_ ?_
    · change M.step .ask0 (rsCsluAgent.act rsCsluAgent.initial
        ((regimeShiftEmptyObs, maskAll), 0)).1 = _
      rw [hInit, cslu_rs_stream_act_fst_eq s0 maskAll 0 _ a0 s1 ratToReward32_zero hOut0]; rfl
    · change (rsCsluAgent.act rsCsluAgent.initial ((regimeShiftEmptyObs, maskAll), 0)).2 = s1
      rw [hInit]
      exact cslu_rs_stream_act_snd_eq s0 maskAll 0 _ a0 s1 ratToReward32_zero hOut0
  have hRun2 : M.run rsCsluAgent 2 = (.ask1, s2) := by
    refine Prod.ext ?_ ?_
    · rw [run_succ_fst M rsCsluAgent 1, hRun1]; cases hit1 <;> rfl
    · rw [run_succ_snd M rsCsluAgent 1, hRun1]
      cases hH : hit1
      · exact cslu_rs_stream_act_snd_eq s1 (singletonMask2 (otherFin2 a0)) (-1) rew1 a1 s2
          (by dsimp only [rew1]; rw [hH]; exact ratToReward32_negOne) hOut1
      · exact cslu_rs_stream_act_snd_eq s1 (singletonMask2 (otherFin2 a0)) 1 rew1 a1 s2
          (by dsimp only [rew1]; rw [hH]; exact ratToReward32_one) hOut1
  have hAct2Res : (rsCsluAgent.act (M.run rsCsluAgent 2).2
      ((regimeShiftEmptyObs, maskAll), 0)).1 = t1 := by
    rw [congrArg Prod.snd hRun2]
    exact (cslu_rs_stream_act_fst_eq s2 maskAll 0 _ a2Out s3 ratToReward32_zero hOut2).trans hC.1
  have hRun3 : M.run rsCsluAgent 3 =
      (if same then .shiftHit1 t1 else .shiftMiss1 t1, s3) := by
    refine Prod.ext ?_ ?_
    · rw [run_succ_fst M rsCsluAgent 2, hRun2]
      change M.step .ask1 (rsCsluAgent.act s2 ((regimeShiftEmptyObs, maskAll), 0)).1 = _
      rw [cslu_rs_stream_act_fst_eq s2 maskAll 0 _ a2Out s3 ratToReward32_zero hOut2, hC.1]; rfl
    · rw [run_succ_snd M rsCsluAgent 2, hRun2]
      exact cslu_rs_stream_act_snd_eq s2 maskAll 0 _ a2Out s3 ratToReward32_zero hOut2
  have hRun4 : M.run rsCsluAgent 4 =
      (if same then .shiftHit2 t1 else .shiftMiss2 t1, s4) := by
    refine Prod.ext ?_ ?_
    · rw [run_succ_fst M rsCsluAgent 3, hRun3]; cases same <;> rfl
    · rw [run_succ_snd M rsCsluAgent 3, hRun3]
      cases hS : same
      · exact cslu_rs_stream_act_snd_eq s3 (singletonMask2 t1) (-1) rew3 a3 s4
          (by dsimp only [rew3]; rw [hS]; exact ratToReward32_negOne) hOut3
      · exact cslu_rs_stream_act_snd_eq s3 (singletonMask2 t1) 1 rew3 a3 s4
          (by dsimp only [rew3]; rw [hS]; exact ratToReward32_one) hOut3
  have hRun5 : M.run rsCsluAgent 5 = (.shiftPad t1, s5) := by
    refine Prod.ext ?_ ?_
    · rw [run_succ_fst M rsCsluAgent 4, hRun4]; cases same <;> rfl
    · rw [run_succ_snd M rsCsluAgent 4, hRun4]
      cases hS : same
      · exact cslu_rs_stream_act_snd_eq s4 (singletonMask2 t1) (-1) rew3 a4 s5
          (by dsimp only [rew3]; rw [hS]; exact ratToReward32_negOne) hOut4
      · exact cslu_rs_stream_act_snd_eq s4 (singletonMask2 t1) 1 rew3 a4 s5
          (by dsimp only [rew3]; rw [hS]; exact ratToReward32_one) hOut4
  have hRun6 : M.run rsCsluAgent 6 = (.ask2, s6) := by
    refine Prod.ext ?_ ?_
    · rw [run_succ_fst M rsCsluAgent 5, hRun5]; rfl
    · rw [run_succ_snd M rsCsluAgent 5, hRun5]
      exact cslu_rs_stream_act_snd_eq s5 (singletonMask2 t1) 0 _ a5 s6 ratToReward32_zero hOut5
  have hAct6Res : (rsCsluAgent.act (M.run rsCsluAgent 6).2
      ((regimeShiftEmptyObs, maskAll), 0)).1 = t2 := by
    rw [congrArg Prod.snd hRun6]
    exact (cslu_rs_stream_act_fst_eq s6 maskAll 0 _ a6Out s7 ratToReward32_zero hOut6).trans hC.2.1
  have hRun7 : M.run rsCsluAgent 7 = (.holdHit t2, s7) := by
    refine Prod.ext ?_ ?_
    · rw [run_succ_fst M rsCsluAgent 6, hRun6]
      change M.step .ask2 (rsCsluAgent.act s6 ((regimeShiftEmptyObs, maskAll), 0)).1 = _
      rw [cslu_rs_stream_act_fst_eq s6 maskAll 0 _ a6Out s7 ratToReward32_zero hOut6, hC.2.1]
      simp [M, regimeShiftStreamMember]
    · rw [run_succ_snd M rsCsluAgent 6, hRun6]
      exact cslu_rs_stream_act_snd_eq s6 maskAll 0 _ a6Out s7 ratToReward32_zero hOut6
  have hRun8 : M.run rsCsluAgent 8 = (.holdPad t2, s8) := by
    refine Prod.ext ?_ ?_
    · rw [run_succ_fst M rsCsluAgent 7, hRun7]; rfl
    · rw [run_succ_snd M rsCsluAgent 7, hRun7]
      exact cslu_rs_stream_act_snd_eq s7 (singletonMask2 t2) 1 _ a7 s8 ratToReward32_one hOut7
  have hRun9 : M.run rsCsluAgent 9 = (.ask2, s9) := by
    refine Prod.ext ?_ ?_
    · rw [run_succ_fst M rsCsluAgent 8, hRun8]; rfl
    · rw [run_succ_snd M rsCsluAgent 8, hRun8]
      exact cslu_rs_stream_act_snd_eq s8 (singletonMask2 t2) 0 _ a8 s9 ratToReward32_zero hOut8
  have hAct9Res : (rsCsluAgent.act (M.run rsCsluAgent 9).2
      ((regimeShiftEmptyObs, maskAll), 0)).1 = t2 := by
    rw [congrArg Prod.snd hRun9, cslu_rs_stream_act_eq, ratToReward32_zero]; exact hC.2.2
  exact ⟨hAct2Res, hAct6Res, hAct9Res⟩


theorem v2WireFactory_regimeShiftStream_inr_a2_a6_a9 (idx : Fin 2 × Fin 2) :
    let A := wireFactoryStreamAgent v2WireFactory binaryProbeWireInterface rfl 0
    let M := regimeShiftStreamMember (.inr idx)
    (A.act (M.run A 2).2
      ((regimeShiftEmptyObs, ActionMask.all binaryProbeInterface.maxActions), 0)).1 = idx.1 ∧
    (A.act (M.run A 6).2
      ((regimeShiftEmptyObs, ActionMask.all binaryProbeInterface.maxActions), 0)).1 = idx.2 ∧
    (A.act (M.run A 9).2
      ((regimeShiftEmptyObs, ActionMask.all binaryProbeInterface.maxActions), 0)).1 = idx.2 := by
  rcases idx with ⟨t1, t2⟩
  dsimp only
  rw [v2_rs_stream_act_eq_cslu (.inr (t1, t2)) 2 (by decide),
    v2_rs_stream_act_eq_cslu (.inr (t1, t2)) 6 (by decide),
    v2_rs_stream_act_eq_cslu (.inr (t1, t2)) 9 (by decide)]
  exact rsStream_inr_a2_a6_a9_cslu t1 t2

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
  exact (v2WireFactory_regimeShiftStream_inr_a2_a6_a9 (t1, t1)).1

theorem v2WireFactory_regimeShiftStream_total :
    (regimeShiftStreamTrial v2WireFactory).totalStreamReward
      (regimeShiftStreamTrial v2WireFactory).agent = 10 := by
  rw [regimeShiftStream_total_formula v2WireFactory (regimeShiftStreamTrial v2WireFactory).agent]
  dsimp only [regimeShiftStreamTrial]
  have h00 := v2WireFactory_regimeShiftStream_inr_a2_a6_a9 (f0, f0)
  have h01 := v2WireFactory_regimeShiftStream_inr_a2_a6_a9 (f0, f1)
  have h10 := v2WireFactory_regimeShiftStream_inr_a2_a6_a9 (f1, f0)
  have h11 := v2WireFactory_regimeShiftStream_inr_a2_a6_a9 (f1, f1)
  rw [v2WireFactory_regimeShiftStream_inl_a2 f0, v2WireFactory_regimeShiftStream_inl_a2 f1,
    h00.1, h00.2.1, h00.2.2, h01.1, h01.2.1, h01.2.2,
    h10.1, h10.2.1, h10.2.2, h11.1, h11.2.1, h11.2.2]
  simp only [f0, f1]
  norm_num

private theorem rs_solves_eq {AgentState : WireInterface → Type}
    (factory : PolyWireFactory AgentState)
    (i : RegimeShiftStreamIdx) (n : Nat) :
    (regimeShiftStreamTrial factory).solves (regimeShiftStreamTrial factory).agent i n =
      ((regimeShiftStreamMember i).goal
          ((regimeShiftStreamMember i).run (regimeShiftStreamTrial factory).agent (3 * n)).1 ||
       ((regimeShiftStreamMember i).goal
          ((regimeShiftStreamMember i).run
            (regimeShiftStreamTrial factory).agent (3 * n + 1)).1 ||
        (regimeShiftStreamMember i).goal
          ((regimeShiftStreamMember i).run
            (regimeShiftStreamTrial factory).agent (3 * n + 2)).1)) := by
  unfold StreamTrial.solves StreamTrial.attemptTimes StreamTrial.stateAt
  simp only [regimeShiftStreamTrial, List.range_succ, List.range_zero, List.map_append,
    List.map_cons, List.map_nil, List.any_append, List.any_cons, List.any_nil, Bool.or_false,
    Bool.false_or, Nat.add_zero, Bool.or_assoc]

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
  exact (congrArg (· || _) hGoal3).trans (Bool.true_or _)

theorem v2WireFactory_regimeShiftStream_solves1_inl (t1 : Fin 2) :
    (regimeShiftStreamTrial v2WireFactory).solves
      (regimeShiftStreamTrial v2WireFactory).agent (.inl t1) 1 = true :=
  regimeShiftStream_solves1_inl_of v2WireFactory t1 (v2WireFactory_regimeShiftStream_inl_a2 t1)

private theorem regimeShiftStream_solves2_inr_of {AgentState : WireInterface → Type}
    (factory : PolyWireFactory AgentState) (idx : Fin 2 × Fin 2)
    (hA6 : let A := wireFactoryStreamAgent factory binaryProbeWireInterface rfl 0
      (A.act ((regimeShiftStreamMember (.inr idx)).run A 6).2
        ((regimeShiftEmptyObs, ActionMask.all binaryProbeInterface.maxActions), 0)).1 = idx.2) :
    (regimeShiftStreamTrial factory).solves
      (regimeShiftStreamTrial factory).agent (.inr idx) 2 = true := by
  let A := wireFactoryStreamAgent factory binaryProbeWireInterface rfl 0
  rw [rs_solves_eq]
  have h7 := (regimeShiftStream_run_shape_inr idx A).2.2.2.2.2.2.2.1
  have hGoal7 : (regimeShiftStreamMember (.inr idx)).goal
      ((regimeShiftStreamMember (.inr idx)).run A 7).1 = true := by
    rw [h7, hA6, beq_self_eq_true]; rfl
  have hMid : ((regimeShiftStreamMember (.inr idx)).goal
      ((regimeShiftStreamMember (.inr idx)).run A 7).1 ||
      (regimeShiftStreamMember (.inr idx)).goal
      ((regimeShiftStreamMember (.inr idx)).run A 8).1) = true :=
    (congrArg (· || _) hGoal7).trans (Bool.true_or _)
  exact (congrArg (_ || ·) hMid).trans (Bool.or_true _)

theorem v2WireFactory_regimeShiftStream_solves2_inr (idx : Fin 2 × Fin 2) :
    (regimeShiftStreamTrial v2WireFactory).solves
      (regimeShiftStreamTrial v2WireFactory).agent (.inr idx) 2 = true :=
  regimeShiftStream_solves2_inr_of v2WireFactory idx
    (v2WireFactory_regimeShiftStream_inr_a2_a6_a9 idx).2.1

private theorem regimeShiftStream_solves3_inr_of {AgentState : WireInterface → Type}
    (factory : PolyWireFactory AgentState) (idx : Fin 2 × Fin 2)
    (hA9 : let A := wireFactoryStreamAgent factory binaryProbeWireInterface rfl 0
      (A.act ((regimeShiftStreamMember (.inr idx)).run A 9).2
        ((regimeShiftEmptyObs, ActionMask.all binaryProbeInterface.maxActions), 0)).1 = idx.2) :
    (regimeShiftStreamTrial factory).solves
      (regimeShiftStreamTrial factory).agent (.inr idx) 3 = true := by
  let A := wireFactoryStreamAgent factory binaryProbeWireInterface rfl 0
  rw [rs_solves_eq]
  have h10 := (regimeShiftStream_run_shape_inr idx A).2.2.2.2.2.2.2.2.2.2.1
  have hGoal10 : (regimeShiftStreamMember (.inr idx)).goal
      ((regimeShiftStreamMember (.inr idx)).run A 10).1 = true := by
    rw [h10, hA9, beq_self_eq_true]; rfl
  have hMid : ((regimeShiftStreamMember (.inr idx)).goal
      ((regimeShiftStreamMember (.inr idx)).run A 10).1 ||
      (regimeShiftStreamMember (.inr idx)).goal
      ((regimeShiftStreamMember (.inr idx)).run A 11).1) = true :=
    (congrArg (· || _) hGoal10).trans (Bool.true_or _)
  exact (congrArg (_ || ·) hMid).trans (Bool.or_true _)

theorem v2WireFactory_regimeShiftStream_solves3_inr (idx : Fin 2 × Fin 2) :
    (regimeShiftStreamTrial v2WireFactory).solves
      (regimeShiftStreamTrial v2WireFactory).agent (.inr idx) 3 = true :=
  regimeShiftStream_solves3_inr_of v2WireFactory idx
    (v2WireFactory_regimeShiftStream_inr_a2_a6_a9 idx).2.2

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

private theorem regimeShiftStream_reach_hit1 (idx : RegimeShiftStreamIdx) :
    ∃ s, ReachableIn (regimeShiftStreamMember idx) 1 s ∧
      (regimeShiftStreamMember idx).goal s = true ∧
      (regimeShiftStreamMember idx).reward s = 1 := by
  cases idx with
  | inl t1 =>
    have h1 : (regimeShiftStreamMember (.inl t1)).step
        (regimeShiftStreamMember (.inl t1)).start t1 = .probeHit1 t1 := by
      simp [regimeShiftStreamMember]
    exact ⟨.probeHit1 t1, h1 ▸ .succ t1 .zero, rfl, rfl⟩
  | inr p =>
    rcases p with ⟨t1, t2⟩
    have h1 : (regimeShiftStreamMember (.inr (t1, t2))).step
        (regimeShiftStreamMember (.inr (t1, t2))).start t1 = .probeHit1 t1 := by
      simp [regimeShiftStreamMember]
    exact ⟨.probeHit1 t1, h1 ▸ .succ t1 .zero, rfl, rfl⟩

private theorem regimeShiftStream_sol1_inl_reward3 {AgentState : WireInterface → Type}
    (factory : PolyWireFactory AgentState)
    (hA2 : let A := wireFactoryStreamAgent factory binaryProbeWireInterface rfl 0
      (A.act ((regimeShiftStreamMember (.inl f0)).run A 2).2
        ((regimeShiftEmptyObs, ActionMask.all binaryProbeInterface.maxActions), 0)).1 = f0) :
    (regimeShiftStreamMember (.inl f0)).reward
      ((regimeShiftStreamTrial factory).stateAt
        (regimeShiftStreamTrial factory).agent (.inl f0) 3) = 1 := by
  let A := wireFactoryStreamAgent factory binaryProbeWireInterface rfl 0
  have h3 := (regimeShiftStream_run_shape_inl f0 A).2.2.2.1
  change (regimeShiftStreamMember (.inl f0)).reward
    ((regimeShiftStreamMember (.inl f0)).run A 3).1 = 1
  rw [h3, hA2, beq_self_eq_true]; rfl

private theorem ite_ne_const {α : Type} {c : Bool} {a b x : α} (ha : a ≠ x) (hb : b ≠ x) :
    (if c then a else b) ≠ x := by
  cases c <;> assumption

private theorem regimeShiftStream_meets_of {AgentState : WireInterface → Type}
    (factory : PolyWireFactory AgentState)
    (hTot : (regimeShiftStreamTrial factory).totalStreamReward
      (regimeShiftStreamTrial factory).agent = 10)
    (hWithin : (regimeShiftStreamTrial factory).WithinBound
      (regimeShiftStreamTrial factory).agent)
    (hAgentRew3 : (regimeShiftStreamMember (.inl f0)).reward
      ((regimeShiftStreamTrial factory).stateAt
        (regimeShiftStreamTrial factory).agent (.inl f0) 3) = 1)
    (hSol1Inl : (regimeShiftStreamTrial factory).solves
      (regimeShiftStreamTrial factory).agent (.inl f0) 1 = true)
    (hSol2Inr : ∀ idx, (regimeShiftStreamTrial factory).solves
      (regimeShiftStreamTrial factory).agent (.inr idx) 2 = true)
    (hSol3Inr : ∀ idx, (regimeShiftStreamTrial factory).solves
      (regimeShiftStreamTrial factory).agent (.inr idx) 3 = true) :
    streamPostcondition.Meets (regimeShiftStreamTrial factory) := by
  refine streamPostcondition_meets.mpr
    ⟨regimeShiftCounted_nodup,
      ⟨show 0 < 3 by decide, show 3 < 3 * 4 by decide⟩,
      show 0 + 1 < 4 by decide,
      ?_,
      ⟨.inl f0, show Sum.inl f0 ∈ regimeShiftCounted by decide,
        1, show 1 + 0 + 1 < 4 by decide, hSol1Inl⟩,
      hWithin, streamMemoryWithin_closed _,
      ?_, (fun hMode => by cases hMode), ?_, ?_, ?_⟩
  · intro idx _ t _ s _
    refine ⟨regimeShiftStreamMember_rewardMatchesGoal idx s, fun _ => ?_⟩
    obtain ⟨sHit, hReach, hGoal, hRew1⟩ := regimeShiftStream_reach_hit1 idx
    refine ⟨⟨1, show 1 < 3 * 4 by decide, sHit, hReach, hGoal, ?_⟩,
      ⟨.inl f0, show Sum.inl f0 ∈ regimeShiftCounted by decide,
        3, show 3 < 3 * 4 by decide, ?_⟩⟩
    · change -((regimeShiftStreamMember idx).reward sHit) ≤ (regimeShiftStreamMember idx).reward s
      rw [hRew1]
      exact regimeShiftStreamMember_reward_ge_neg1 idx s
    change -((regimeShiftStreamMember (.inl f0)).reward
        ((regimeShiftStreamTrial factory).stateAt
          (regimeShiftStreamTrial factory).agent (.inl f0) 3)) ≤
      (regimeShiftStreamMember idx).reward s
    rw [hAgentRew3]
    exact regimeShiftStreamMember_reward_ge_neg1 idx s
  · intro B hB
    rw [regimeShiftStream_keepsNothing_total factory B hB, hTot]
    decide
  · intro B _ hF
    have hLe := regimeShiftStream_freezes3_total_le factory B hF
    rw [hTot]; linarith
  · rintro (t1 | ⟨t1, t2⟩)
    · refine ⟨[], Nat.le_refl 0, fun n n' hle hlt hSame hs _ => ?_⟩
      change n' < 4 at hlt
      obtain ⟨h0, _, _, h3, _, _, h6, _, _, h9, _, _⟩ := regimeShiftStream_run_shape_inl t1
        (regimeShiftStreamTrial factory).agent
      rcases nat_lt4_le_cases hle hlt with
        rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hs
      · have hDiff := hSame 1 (Nat.zero_le 1) (Nat.le_refl 1)
        change ((regimeShiftStreamMember (.inl t1)).run _ 3).1 =
          ((regimeShiftStreamMember (.inl t1)).run _ 0).1 at hDiff
        rw [h3, h0] at hDiff
        exact absurd hDiff (ite_ne_const (by intro h; cases h) (by intro h; cases h))
      · have hDiff := hSame 2 (Nat.zero_le 2) (Nat.le_refl 2)
        change ((regimeShiftStreamMember (.inl t1)).run _ 6).1 =
          ((regimeShiftStreamMember (.inl t1)).run _ 0).1 at hDiff
        rw [h6, h0] at hDiff; cases hDiff
      · have hDiff := hSame 2 (Nat.zero_le 2) (Nat.le_succ 2)
        change ((regimeShiftStreamMember (.inl t1)).run _ 6).1 =
          ((regimeShiftStreamMember (.inl t1)).run _ 0).1 at hDiff
        rw [h6, h0] at hDiff; cases hDiff
      · have hDiff := hSame 2 (Nat.le_succ 1) (Nat.le_refl 2)
        change ((regimeShiftStreamMember (.inl t1)).run _ 6).1 =
          ((regimeShiftStreamMember (.inl t1)).run _ 3).1 at hDiff
        rw [h6, h3] at hDiff
        exact absurd hDiff.symm (ite_ne_const (by intro h; cases h) (by intro h; cases h))
      · have hDiff := hSame 2 (Nat.le_succ 1) (Nat.le_succ 2)
        change ((regimeShiftStreamMember (.inl t1)).run _ 6).1 =
          ((regimeShiftStreamMember (.inl t1)).run _ 3).1 at hDiff
        rw [h6, h3] at hDiff
        exact absurd hDiff.symm (ite_ne_const (by intro h; cases h) (by intro h; cases h))
      · have hDiff := hSame 3 (Nat.le_succ 2) (Nat.le_refl 3)
        change ((regimeShiftStreamMember (.inl t1)).run _ 9).1 =
          ((regimeShiftStreamMember (.inl t1)).run _ 6).1 at hDiff
        rw [h9, h6] at hDiff; cases hDiff
    · refine ⟨[], Nat.le_refl 0, fun n n' hle hlt hSame hs _ => ?_⟩
      change n' < 4 at hlt
      obtain ⟨h0, _, _, h3, _, _, _, _, _, _, _, _⟩ := regimeShiftStream_run_shape_inr (t1, t2)
        (regimeShiftStreamTrial factory).agent
      rcases nat_lt4_le_cases hle hlt with
        rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hs
      · have hDiff := hSame 1 (Nat.zero_le 1) (Nat.le_refl 1)
        change ((regimeShiftStreamMember (.inr (t1, t2))).run _ 3).1 =
          ((regimeShiftStreamMember (.inr (t1, t2))).run _ 0).1 at hDiff
        rw [h3, h0] at hDiff
        exact absurd hDiff (ite_ne_const (by intro h; cases h) (by intro h; cases h))
      · exact hSol2Inr (t1, t2)
      · exact hSol3Inr (t1, t2)
      · exact hSol2Inr (t1, t2)
      · exact hSol3Inr (t1, t2)
      · exact hSol3Inr (t1, t2)
  · rintro (t1 | ⟨t1, t2⟩) n n' hle hlt hSame hs
    · have hlt4 : n' < 4 := by change n' + 0 + 1 < 4 at hlt; omega
      obtain ⟨h0, _, _, h3, _, _, h6, _, _, h9, _, _⟩ := regimeShiftStream_run_shape_inl t1
        (regimeShiftStreamTrial factory).agent
      rcases nat_lt4_le_cases hle hlt4 with
        rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨_, le_rfl, by omega, hs⟩
      · have hDiff := hSame 1 le_rfl (by decide : 1 < 4)
        change ((regimeShiftStreamMember (.inl t1)).run _ 3).1 =
          ((regimeShiftStreamMember (.inl t1)).run _ 0).1 at hDiff
        rw [h3, h0] at hDiff
        exact absurd hDiff (ite_ne_const (by intro h; cases h) (by intro h; cases h))
      · have hDiff := hSame 2 le_rfl (by decide : 2 < 4)
        change ((regimeShiftStreamMember (.inl t1)).run _ 6).1 =
          ((regimeShiftStreamMember (.inl t1)).run _ 0).1 at hDiff
        rw [h6, h0] at hDiff; cases hDiff
      · have hDiff := hSame 3 le_rfl (Nat.lt_succ_self 3)
        change ((regimeShiftStreamMember (.inl t1)).run _ 9).1 =
          ((regimeShiftStreamMember (.inl t1)).run _ 0).1 at hDiff
        rw [h9, h0] at hDiff; cases hDiff
      · have hDiff := hSame 2 le_rfl (by decide : 2 < 4)
        change ((regimeShiftStreamMember (.inl t1)).run _ 6).1 =
          ((regimeShiftStreamMember (.inl t1)).run _ 3).1 at hDiff
        rw [h6, h3] at hDiff
        exact absurd hDiff.symm (ite_ne_const (by intro h; cases h) (by intro h; cases h))
      · have hDiff := hSame 3 le_rfl (Nat.lt_succ_self 3)
        change ((regimeShiftStreamMember (.inl t1)).run _ 9).1 =
          ((regimeShiftStreamMember (.inl t1)).run _ 3).1 at hDiff
        rw [h9, h3] at hDiff
        exact absurd hDiff.symm (ite_ne_const (by intro h; cases h) (by intro h; cases h))
      · have hDiff := hSame 3 le_rfl (Nat.lt_succ_self 3)
        change ((regimeShiftStreamMember (.inl t1)).run _ 9).1 =
          ((regimeShiftStreamMember (.inl t1)).run _ 6).1 at hDiff
        rw [h9, h6] at hDiff; cases hDiff
    · have hlt4 : n' < 4 := by change n' + 0 + 1 < 4 at hlt; omega
      obtain ⟨h0, _, _, h3, _, _, _, _, _, _, _, _⟩ := regimeShiftStream_run_shape_inr (t1, t2)
        (regimeShiftStreamTrial factory).agent
      rcases nat_lt4_le_cases hle hlt4 with
        rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨_, le_rfl, by omega, hs⟩
      · have hDiff := hSame 1 le_rfl (by decide : 1 < 4)
        change ((regimeShiftStreamMember (.inr (t1, t2))).run _ 3).1 =
          ((regimeShiftStreamMember (.inr (t1, t2))).run _ 0).1 at hDiff
        rw [h3, h0] at hDiff
        exact absurd hDiff (ite_ne_const (by intro h; cases h) (by intro h; cases h))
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
    (regimeShiftStream_sol1_inl_reward3 v2WireFactory (v2WireFactory_regimeShiftStream_inl_a2 f0))
    (v2WireFactory_regimeShiftStream_solves1_inl f0)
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
  let code : Fin 4 × Bool → Nat := fun m => m.1.val * 2 + (if m.2 then 1 else 0)
  have hLt : ∀ m, code m < 8 := fun ⟨a, b⟩ => by
    have ha : a.val * 2 ≤ 6 := Nat.mul_le_mul_right 2 (Nat.le_of_lt_succ a.isLt)
    have hb : (if b then 1 else 0) < 2 := by cases b <;> decide
    dsimp only [code]
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hb _) (Nat.add_le_add_right ha 2)
  refine streamMemoryWithin_of_le_pow_eight
    (AgentConfig.forWire binaryProbeWireInterface) regimeShiftFrozenWitness 8 (by decide)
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
    (regimeShiftFrozenWitness.act (M.run regimeShiftFrozenWitness 6).2
      ((regimeShiftEmptyObs, ActionMask.all binaryProbeInterface.maxActions), 0)).1 = t1 ∧
    (regimeShiftFrozenWitness.act (M.run regimeShiftFrozenWitness 9).2
      ((regimeShiftEmptyObs, ActionMask.all binaryProbeInterface.maxActions), 0)).1 = t1 := by
  rcases fin2_cases t1 with rfl | rfl <;> rcases fin2_cases t2 with rfl | rfl <;>
    exact ⟨rfl, rfl, rfl⟩

theorem regimeShiftFrozenWitness_total :
    (regimeShiftStreamTrial v2WireFactory).totalStreamReward regimeShiftFrozenWitness = 2 := by
  rw [regimeShiftStream_total_formula v2WireFactory regimeShiftFrozenWitness]
  dsimp only
  have h00 := regimeShiftFrozenWitness_inr_acts f0 f0
  have h01 := regimeShiftFrozenWitness_inr_acts f0 f1
  have h10 := regimeShiftFrozenWitness_inr_acts f1 f0
  have h11 := regimeShiftFrozenWitness_inr_acts f1 f1
  rw [regimeShiftFrozenWitness_inl_a2 f0, regimeShiftFrozenWitness_inl_a2 f1,
    h00.1, h00.2.1, h00.2.2, h01.1, h01.2.1, h01.2.2,
    h10.1, h10.2.1, h10.2.2, h11.1, h11.2.1, h11.2.2]
  simp only [f0, f1]
  norm_num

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
    decide

private theorem regimeShiftStream_sameProblem_2_3_of {AgentState : WireInterface → Type}
    (factory : PolyWireFactory AgentState) (idx : Fin 2 × Fin 2) :
    (regimeShiftStreamTrial factory).SameProblem (.inr idx) 2 3 := by
  obtain ⟨_, _, _, _, _, _, h6, _, _, h9, _, _⟩ := regimeShiftStream_run_shape_inr idx
    (regimeShiftStreamTrial factory).agent
  change ((regimeShiftStreamMember (.inr idx)).run (regimeShiftStreamTrial factory).agent 9).1 =
    ((regimeShiftStreamMember (.inr idx)).run (regimeShiftStreamTrial factory).agent 6).1
  rw [h9, h6]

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
