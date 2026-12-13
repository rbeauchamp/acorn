module

public import AcornVerif.V2.AgentV2CapacityPerceivingStream
public import AcornVerif.V2.AgentV2RegimeShiftFrame2Worlds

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

private theorem run_succ_fst {Obs Act : Type} (M : Member Obs Act)
    (B : AcornVerif.Intent.WorldInterface.Agent Obs Act) (t : Nat) :
    (M.run B (t + 1)).1 =
      M.step (M.run B t).1
        (B.act (M.run B t).2 (M.observe (M.run B t).1, M.reward (M.run B t).1)).1 := rfl

private theorem run_succ_snd {Obs Act : Type} (M : Member Obs Act)
    (B : AcornVerif.Intent.WorldInterface.Agent Obs Act) (t : Nat) :
    (M.run B (t + 1)).2 =
      (B.act (M.run B t).2 (M.observe (M.run B t).1, M.reward (M.run B t).1)).2 := rfl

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

private theorem regimeShiftStreamMember_reward_ge_neg1 (idx : RegimeShiftStreamIdx)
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

private theorem regimeShiftStream_total_formula {AgentState : WireInterface → Type}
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

private abbrev rsW : WireInterface := binaryProbeWireInterface

private def rsPercept (mask : ActionMask binaryProbeInterface.maxActions) (rew : Binary32) :
    PolyPercept rsW.iface :=
  regimeShiftPercept mask rew

private abbrev rsR2A2Agent :
    AcornVerif.Intent.WorldInterface.Agent (WireStreamObs rsW) (Fin 2) :=
  wireFactoryStreamAgent r2a2CapWireFactory rsW rfl 0

private theorem r2a2_rs_stream_act_eq (m : Acorn.R2A2Cap.WireState rsW)
    (obs : StructuredObs 0 0) (mask : ActionMask binaryProbeInterface.maxActions) (r : Rat) :
    rsR2A2Agent.act m ((obs, mask), r) =
      r2a2CapWireFactory.step rsW m
        ⟨obs, mask, ratToReward32 r, Vector.replicate 0 Binary32.zero⟩ :=
  (wireFactoryStreamAgent_act_eq_poly r2a2CapWireFactory rsW rfl 0 m ((obs, mask), r)).trans
    (wireFactoryPolyAgent_act_eq r2a2CapWireFactory rsW 0
      (r2a2CapWireFactory_legal rsW) m _)

private theorem r2a2_rs_stream_act_fst_eq (m : Acorn.R2A2Cap.WireState rsW)
    (mask : ActionMask binaryProbeInterface.maxActions) (r : Rat) (rb : Binary32)
    (a : Fin 2) (m' : Acorn.R2A2Cap.WireState rsW)
    (hR : ratToReward32 r = rb)
    (hStep : r2a2CapWireFactory.step rsW m (rsPercept mask rb) = (a, m')) :
    (rsR2A2Agent.act m ((regimeShiftEmptyObs, mask), r)).1 = a := by
  have hEq := r2a2_rs_stream_act_eq m regimeShiftEmptyObs mask r
  rw [hR] at hEq
  exact congrArg Prod.fst (hEq.trans hStep)

private theorem r2a2_rs_stream_act_snd_eq (m : Acorn.R2A2Cap.WireState rsW)
    (mask : ActionMask binaryProbeInterface.maxActions) (r : Rat) (rb : Binary32)
    (a : Fin 2) (m' : Acorn.R2A2Cap.WireState rsW)
    (hR : ratToReward32 r = rb)
    (hStep : r2a2CapWireFactory.step rsW m (rsPercept mask rb) = (a, m')) :
    (rsR2A2Agent.act m ((regimeShiftEmptyObs, mask), r)).2 = m' := by
  have hEq := r2a2_rs_stream_act_eq m regimeShiftEmptyObs mask r
  rw [hR] at hEq
  exact congrArg Prod.snd (hEq.trans hStep)

private theorem v2_rs_stream_bisim (idx : RegimeShiftStreamIdx) :
    ∀ t : Nat,
      let Av := wireFactoryStreamAgent v2WireFactory rsW rfl 0
      let M := regimeShiftStreamMember idx
      (M.run Av t).1 = (M.run rsR2A2Agent t).1 ∧
      Acorn.R2A2Cap.StateEquiv rsW ((M.run Av t).2.r2a2.toState rsW) (M.run rsR2A2Agent t).2
  | 0 => ⟨rfl, v2WireInit_r2a2_equiv rsW 0⟩
  | t + 1 => by
      dsimp only
      have ih := v2_rs_stream_bisim idx t
      dsimp only at ih
      let Av := wireFactoryStreamAgent v2WireFactory rsW rfl 0
      let M := regimeShiftStreamMember idx
      let s := (M.run Av t).1
      let g := (M.observe s, M.reward s)
      let p : PolyPercept rsW.iface :=
        ⟨g.1.1, g.1.2, ratToReward32 g.2, Vector.replicate 0 Binary32.zero⟩
      have hStep := v2WireStep_r2a2_equiv rsW (M.run Av t).2 (M.run rsR2A2Agent t).2 p ih.2
      have hAv : Av.act (M.run Av t).2 g = v2WireFactory.step rsW (M.run Av t).2 p :=
        (wireFactoryStreamAgent_act_eq_poly v2WireFactory rsW rfl 0 _ g).trans
          (wireFactoryPolyAgent_act_eq v2WireFactory rsW 0 (v2WireFactory_legal rsW) _ p)
      have hAr : rsR2A2Agent.act (M.run rsR2A2Agent t).2 g =
          r2a2CapWireFactory.step rsW (M.run rsR2A2Agent t).2 p :=
        (wireFactoryStreamAgent_act_eq_poly r2a2CapWireFactory rsW rfl 0 _ g).trans
          (wireFactoryPolyAgent_act_eq r2a2CapWireFactory rsW 0
            (r2a2CapWireFactory_legal rsW) _ p)
      refine ⟨?_, ?_⟩
      · rw [run_succ_fst M Av t, run_succ_fst M rsR2A2Agent t, ← ih.1]
        change M.step s (Av.act (M.run Av t).2 g).1 =
          M.step s (rsR2A2Agent.act (M.run rsR2A2Agent t).2 g).1
        rw [hAv, hAr, hStep.1]
      · rw [run_succ_snd M Av t, run_succ_snd M rsR2A2Agent t, ← ih.1]
        change Acorn.R2A2Cap.StateEquiv rsW ((Av.act (M.run Av t).2 g).2.r2a2.toState rsW)
          (rsR2A2Agent.act (M.run rsR2A2Agent t).2 g).2
        rw [hAv, hAr]; exact hStep.2

private theorem v2_rs_stream_act_eq_r2a2 (idx : RegimeShiftStreamIdx) (t : Nat)
    (g : WireStreamObs rsW × Rat) :
    let Av := wireFactoryStreamAgent v2WireFactory rsW rfl 0
    let M := regimeShiftStreamMember idx
    (Av.act (M.run Av t).2 g).1 = (rsR2A2Agent.act (M.run rsR2A2Agent t).2 g).1 := by
  dsimp only
  let Av := wireFactoryStreamAgent v2WireFactory rsW rfl 0
  let M := regimeShiftStreamMember idx
  let p : PolyPercept rsW.iface :=
    ⟨g.1.1, g.1.2, ratToReward32 g.2, Vector.replicate 0 Binary32.zero⟩
  have hBis := (v2_rs_stream_bisim idx t).2
  have hStep := v2WireStep_r2a2_equiv rsW (M.run Av t).2 (M.run rsR2A2Agent t).2 p hBis
  have hAv : Av.act (M.run Av t).2 g = v2WireFactory.step rsW (M.run Av t).2 p :=
    (wireFactoryStreamAgent_act_eq_poly v2WireFactory rsW rfl 0 _ g).trans
      (wireFactoryPolyAgent_act_eq v2WireFactory rsW 0 (v2WireFactory_legal rsW) _ p)
  have hAr : rsR2A2Agent.act (M.run rsR2A2Agent t).2 g =
      r2a2CapWireFactory.step rsW (M.run rsR2A2Agent t).2 p :=
    (wireFactoryStreamAgent_act_eq_poly r2a2CapWireFactory rsW rfl 0 _ g).trans
      (wireFactoryPolyAgent_act_eq r2a2CapWireFactory rsW 0
        (r2a2CapWireFactory_legal rsW) _ p)
  rw [hAv, hAr]; exact hStep.1

private structure RsStreamBiasState (a0 : Fin 2)
    (st : Acorn.R2A2Cap.AgentState rsW)
    (sig : Binary32) (armA armB : StreamArmState) : Prop where
  sigEq : st.sigmaR = sig
  wA : getB32 st.head.wBias a0.val = armA.w
  betaA : getB32 st.head.betaBias a0.val = armA.beta
  hA : getB32 st.head.hBias a0.val = armA.h
  vA : getB32 st.head.vBias a0.val = armA.v
  wB : getB32 st.head.wBias (otherFin2 a0).val = armB.w
  betaB : getB32 st.head.betaBias (otherFin2 a0).val = armB.beta
  hB : getB32 st.head.hBias (otherFin2 a0).val = armB.h
  vB : getB32 st.head.vBias (otherFin2 a0).val = armB.v

private theorem rsStreamBias_swap (a0 : Fin 2) (st : Acorn.R2A2Cap.AgentState rsW)
    (sig : Binary32) (armA armB : StreamArmState)
    (h : RsStreamBiasState a0 st sig armA armB) :
    RsStreamBiasState (otherFin2 a0) st sig armB armA := by
  refine ⟨h.sigEq, h.wB, h.betaB, h.hB, h.vB, ?_, ?_, ?_, ?_⟩
  · rw [otherFin2_other]; exact h.wA
  · rw [otherFin2_other]; exact h.betaA
  · rw [otherFin2_other]; exact h.hA
  · rw [otherFin2_other]; exact h.vA

private theorem rsStreamBias_step (a0 : Fin 2)
    (st : Acorn.R2A2Cap.AgentState rsW)
    (mask : ActionMask binaryProbeInterface.maxActions) (rew : Binary32)
    (sig : Binary32) (armA armB : StreamArmState)
    (hInv : ZeroObsInv rsW st)
    (hBias : RsStreamBiasState a0 st sig armA armB)
    (hCnt : st.stepCount < 399)
    (pr : PrevRecord rsW.iface.maxActions.word.toNat)
    (hPr : st.prev = some pr) :
    let p : PolyPercept rsW.iface := rsPercept mask rew
    let res := r2a2CapWireFactory.step rsW st p
    let act := (selectActionRawCosted (w := rsW) defaultR2A2CapOps
      st.cfg st.head.wBias mask st.rng).val.1
    let qAct := getB32 st.head.wBias act.val
    let updA := streamStepArm sig armA rew qAct pr.qVal
    let updB := streamStepArm sig armB rew qAct pr.qVal
    res.1 = act ∧
    ZeroObsInv rsW res.2 ∧
    res.2.rng = Rng.advance 2 st.rng ∧
    res.2.stepCount = st.stepCount + 1 ∧
    (∃ pr', res.2.prev = some pr' ∧ pr'.action = act ∧ pr'.qVal = qAct) ∧
    (pr.action = a0 → RsStreamBiasState a0 res.2 updA.1 updA.2 armB) ∧
    (pr.action = otherFin2 a0 → RsStreamBiasState a0 res.2 updB.1 armA updB.2) := by
  dsimp only
  let p : PolyPercept rsW.iface := rsPercept mask rew
  have hEmpty := binaryProbePercept_empty_obs p
  have hStep := r2a2CapStep_zeroObs_inv rsW st p hInv hCnt hEmpty.1 hEmpty.2
  have hEq : r2a2CapWireFactory.step rsW st p = r2a2CapStep rsW st p :=
    r2a2CapWireFactory_step_eq rsW st p
  have hUpd := hStep.2.2.2.2.2.2 pr hPr
  dsimp only at hUpd
  refine ⟨by rw [hEq]; exact hStep.1, by rw [hEq]; exact hStep.2.1,
    by rw [hEq]; exact hStep.2.2.1, by rw [hEq]; exact hStep.2.2.2.1,
    by rw [hEq]; exact hStep.2.2.2.2.1, ?_, ?_⟩
  · intro hPrA
    have hNe : otherFin2 a0 ≠ pr.action := by rw [hPrA]; exact otherFin2_ne a0
    have hOth := hUpd.2.2.2.2.2 (otherFin2 a0) hNe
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
    have hNe : a0 ≠ pr.action := by rw [hPrB]; exact (otherFin2_ne a0).symm
    have hOth := hUpd.2.2.2.2.2 a0 hNe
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

private def rsS1 (hit1 : Bool) : Binary32 × StreamArmState :=
  if hit1 then
    (⟨0x3f800000⟩, ⟨⟨0x3d800000⟩, ⟨0xc0317218⟩, ⟨0x3d800000⟩, ⟨0x0⟩⟩)
  else
    (⟨0x3f800000⟩, ⟨⟨0xbd800000⟩, ⟨0xc0317218⟩, ⟨0xbd800000⟩, ⟨0x0⟩⟩)

private def rsS2 (hit1 : Bool) : Binary32 × StreamArmState :=
  if hit1 then
    (⟨0x3f800000⟩, ⟨⟨0x3b733333⟩, ⟨0xc0317218⟩, ⟨0x3b733333⟩, ⟨0x0⟩⟩)
  else
    (⟨0x3f800000⟩, ⟨⟨0x0⟩, ⟨0xc0317218⟩, ⟨0x0⟩, ⟨0x0⟩⟩)

private def rsA2Init (hit1 : Bool) : StreamArmState :=
  if hit1 then (rsS1 true).2 else (rsS2 false).2

private def rsOthArm (hit1 : Bool) : StreamArmState :=
  if hit1 then (rsS2 true).2 else (rsS1 false).2

private def rsS3 (hit1 same : Bool) : Binary32 × StreamArmState :=
  match hit1, same with
  | false, false => (⟨0x3f800000⟩, ⟨⟨0xbd800000⟩, ⟨0xc0317218⟩, ⟨0xbd800000⟩, ⟨0x0⟩⟩)
  | false, true  => (⟨0x3f800000⟩, ⟨⟨0x3d800000⟩, ⟨0xc0317218⟩, ⟨0x3d800000⟩, ⟨0x0⟩⟩)
  | true,  false => (⟨0x3f800000⟩, ⟨⟨0x3b9d9bd8⟩, ⟨0xc036c53e⟩, ⟨0x3a9f4f40⟩, ⟨0x3d806666⟩⟩)
  | true,  true  => (⟨0x3f800000⟩, ⟨⟨0x3e04e496⟩, ⟨0xc02c87cd⟩, ⟨0x3e0092d8⟩, ⟨0x3d7f3333⟩⟩)

private def rsS4 (hit1 same : Bool) : Binary32 × StreamArmState :=
  match hit1, same with
  | false, false => (⟨0x3f800000⟩, ⟨⟨0xbe093654⟩, ⟨0xc02c87cd⟩, ⟨0xbe04e496⟩, ⟨0x3d87999a⟩⟩)
  | false, true  => (⟨0x3f800000⟩, ⟨⟨0x3e093654⟩, ⟨0xc02c87cd⟩, ⟨0x3e04e496⟩, ⟨0x3d87999a⟩⟩)
  | true,  false => (⟨0x3f800000⟩, ⟨⟨0xbd651855⟩, ⟨0xc036e06a⟩, ⟨0xbd741a83⟩, ⟨0x3d7e48e0⟩⟩)
  | true,  true  => (⟨0x3f800000⟩, ⟨⟨0x3e540e10⟩, ⟨0xc0279d82⟩, ⟨0x3e465d9a⟩, ⟨0x3e0863b7⟩⟩)

private def rsS5 (hit1 same : Bool) : Binary32 × StreamArmState :=
  match hit1, same with
  | false, false => (⟨0x3f800000⟩, ⟨⟨0xbe0dbc73⟩, ⟨0xc02be0ba⟩, ⟨0xbe005b28⟩, ⟨0x3d866a8e⟩⟩)
  | false, true  => (⟨0x3f800000⟩, ⟨⟨0x3e0dbc73⟩, ⟨0xc02be0ba⟩, ⟨0x3e005b28⟩, ⟨0x3d866a8e⟩⟩)
  | true,  false => (⟨0x3f800000⟩, ⟨⟨0xbd72c883⟩, ⟨0xc03696fa⟩, ⟨0xbd73b6ac⟩, ⟨0x3d7be21e⟩⟩)
  | true,  true  => (⟨0x3f800000⟩, ⟨⟨0x3e591730⟩, ⟨0xc0271d38⟩, ⟨0x3e3cd4d9⟩, ⟨0x3e07288f⟩⟩)

private def rsS6 (hit1 same : Bool) : Binary32 × StreamArmState :=
  streamStepArm (rsS5 hit1 same).1 (rsS5 hit1 same).2 .zero
    (if same then (rsS5 hit1 same).2.w else (rsOthArm hit1).w) (rsS4 hit1 same).2.w

private def rsT2Arm7 (hit1 same : Bool) : StreamArmState :=
  if same then (rsS6 hit1 same).2 else rsOthArm hit1

private def rsNotT2Arm (hit1 same : Bool) : StreamArmState :=
  if same then rsOthArm hit1 else (rsS6 hit1 same).2

private def rsQPrev7 (hit1 same : Bool) : Binary32 :=
  if same then (rsS5 hit1 same).2.w else (rsOthArm hit1).w

private def rsS7 (hit1 same : Bool) : Binary32 × StreamArmState :=
  streamStepArm (rsS6 hit1 same).1 (rsT2Arm7 hit1 same) Binary32.one
    (rsT2Arm7 hit1 same).w (rsQPrev7 hit1 same)

private def rsS8 (hit1 same : Bool) : Binary32 × StreamArmState :=
  streamStepArm (rsS7 hit1 same).1 (rsS7 hit1 same).2 .zero
    (rsS7 hit1 same).2.w (rsT2Arm7 hit1 same).w

private theorem rsS1_eq_0 :
    streamStepArm .zero streamInitArm Binary32.one.negate .zero .zero = rsS1 false := by
  decide +kernel
private theorem rsS1_eq_1 :
    streamStepArm .zero streamInitArm Binary32.one .zero .zero = rsS1 true := by
  decide +kernel
private theorem rsS2_eq_0 :
    streamStepArm (rsS1 false).1 streamInitArm .zero .zero .zero = rsS2 false := by
  decide +kernel
private theorem rsS2_eq_1 :
    streamStepArm (rsS1 true).1 streamInitArm .zero (rsS1 true).2.w .zero = rsS2 true := by
  decide +kernel
private theorem rsS3_eq_00 :
    streamStepArm (rsS2 false).1 (rsA2Init false) Binary32.one.negate
      (rsA2Init false).w (rsA2Init false).w = rsS3 false false := by decide +kernel
private theorem rsS3_eq_01 :
    streamStepArm (rsS2 false).1 (rsA2Init false) Binary32.one
      (rsA2Init false).w (rsA2Init false).w = rsS3 false true := by decide +kernel
private theorem rsS3_eq_10 :
    streamStepArm (rsS2 true).1 (rsA2Init true) Binary32.one.negate
      (rsA2Init true).w (rsA2Init true).w = rsS3 true false := by decide +kernel
private theorem rsS3_eq_11 :
    streamStepArm (rsS2 true).1 (rsA2Init true) Binary32.one
      (rsA2Init true).w (rsA2Init true).w = rsS3 true true := by decide +kernel
private theorem rsS4_eq_00 :
    streamStepArm (rsS3 false false).1 (rsS3 false false).2 Binary32.one.negate
      (rsS3 false false).2.w (rsA2Init false).w = rsS4 false false := by decide +kernel
private theorem rsS4_eq_01 :
    streamStepArm (rsS3 false true).1 (rsS3 false true).2 Binary32.one
      (rsS3 false true).2.w (rsA2Init false).w = rsS4 false true := by decide +kernel
private theorem rsS4_eq_10 :
    streamStepArm (rsS3 true false).1 (rsS3 true false).2 Binary32.one.negate
      (rsS3 true false).2.w (rsA2Init true).w = rsS4 true false := by decide +kernel
private theorem rsS4_eq_11 :
    streamStepArm (rsS3 true true).1 (rsS3 true true).2 Binary32.one
      (rsS3 true true).2.w (rsA2Init true).w = rsS4 true true := by decide +kernel
private theorem rsS5_eq_00 :
    streamStepArm (rsS4 false false).1 (rsS4 false false).2 .zero
      (rsS4 false false).2.w (rsS3 false false).2.w = rsS5 false false := by decide +kernel
private theorem rsS5_eq_01 :
    streamStepArm (rsS4 false true).1 (rsS4 false true).2 .zero
      (rsS4 false true).2.w (rsS3 false true).2.w = rsS5 false true := by decide +kernel
private theorem rsS5_eq_10 :
    streamStepArm (rsS4 true false).1 (rsS4 true false).2 .zero
      (rsS4 true false).2.w (rsS3 true false).2.w = rsS5 true false := by decide +kernel
private theorem rsS5_eq_11 :
    streamStepArm (rsS4 true true).1 (rsS4 true true).2 .zero
      (rsS4 true true).2.w (rsS3 true true).2.w = rsS5 true true := by decide +kernel

private theorem rsS1_eq (hit1 : Bool) :
    streamStepArm .zero streamInitArm (if hit1 then Binary32.one else Binary32.one.negate)
      .zero .zero = rsS1 hit1 := by
  cases hit1
  · exact rsS1_eq_0
  · exact rsS1_eq_1

private theorem rsS2_eq (hit1 : Bool) :
    streamStepArm (rsS1 hit1).1 streamInitArm .zero
      (if hit1 then (rsS1 true).2.w else Binary32.zero) .zero = rsS2 hit1 := by
  cases hit1
  · exact rsS2_eq_0
  · exact rsS2_eq_1

private theorem rsS3_eq (hit1 same : Bool) :
    streamStepArm (rsS2 hit1).1 (rsA2Init hit1)
      (if same then Binary32.one else Binary32.one.negate)
      (rsA2Init hit1).w (rsA2Init hit1).w = rsS3 hit1 same := by
  cases hit1 <;> cases same
  · exact rsS3_eq_00
  · exact rsS3_eq_01
  · exact rsS3_eq_10
  · exact rsS3_eq_11

private theorem rsS4_eq (hit1 same : Bool) :
    streamStepArm (rsS3 hit1 same).1 (rsS3 hit1 same).2
      (if same then Binary32.one else Binary32.one.negate)
      (rsS3 hit1 same).2.w (rsA2Init hit1).w = rsS4 hit1 same := by
  cases hit1 <;> cases same
  · exact rsS4_eq_00
  · exact rsS4_eq_01
  · exact rsS4_eq_10
  · exact rsS4_eq_11

private theorem rsS5_eq (hit1 same : Bool) :
    streamStepArm (rsS4 hit1 same).1 (rsS4 hit1 same).2 .zero
      (rsS4 hit1 same).2.w (rsS3 hit1 same).2.w = rsS5 hit1 same := by
  cases hit1 <;> cases same
  · exact rsS5_eq_00
  · exact rsS5_eq_01
  · exact rsS5_eq_10
  · exact rsS5_eq_11

private theorem rsStream_sep2_0 : streamCheckSep (rsS1 false).2.w Binary32.zero = true := by
  decide +kernel
private theorem rsStream_sep2_1 : streamCheckSep Binary32.zero (rsS1 true).2.w = true := by
  decide +kernel

private theorem rsStream_sep6_00 :
    streamCheckSep (rsS5 false false).2.w (rsOthArm false).w = true := by decide +kernel
private theorem rsStream_sep6_01 :
    streamCheckSep (rsOthArm false).w (rsS5 false true).2.w = true := by decide +kernel
private theorem rsStream_sep6_10 :
    streamCheckSep (rsS5 true false).2.w (rsOthArm true).w = true := by decide +kernel
private theorem rsStream_sep6_11 :
    streamCheckSep (rsOthArm true).w (rsS5 true true).2.w = true := by decide +kernel

private theorem rsStream_sep9_00 :
    streamCheckSep (rsNotT2Arm false false).w (rsS8 false false).2.w = true := by decide +kernel
private theorem rsStream_sep9_01 :
    streamCheckSep (rsNotT2Arm false true).w (rsS8 false true).2.w = true := by decide +kernel
private theorem rsStream_sep9_10 :
    streamCheckSep (rsNotT2Arm true false).w (rsS8 true false).2.w = true := by decide +kernel
private theorem rsStream_sep9_11 :
    streamCheckSep (rsNotT2Arm true true).w (rsS8 true true).2.w = true := by decide +kernel

private theorem rsStream_sep9 (hit1 same : Bool) :
    streamCheckSep (rsNotT2Arm hit1 same).w (rsS8 hit1 same).2.w = true := by
  cases hit1 <;> cases same
  · exact rsStream_sep9_00
  · exact rsStream_sep9_01
  · exact rsStream_sep9_10
  · exact rsStream_sep9_11

private theorem v2Seed0_noExplore2_rs : seedExploresAt 2 v2SeedToRng 0 = false := by decide +kernel
private theorem v2Seed0_noExplore6_rs : seedExploresAt 6 v2SeedToRng 0 = false := by decide +kernel
private theorem v2Seed0_noExplore9_rs : seedExploresAt 9 v2SeedToRng 0 = false := by decide +kernel

private theorem rs_singleton_allowed (a x : Fin 2) :
    ((singletonMask2 a : ActionMask binaryProbeInterface.maxActions).allowed[x] = true) ↔
      x = a :=
  (congrArg (· = true) (singletonMask2_allowed a x)).to_iff.trans decide_eq_true_iff

private theorem rsStream_select_of_sep (st : Acorn.R2A2Cap.AgentState rsW)
    (win : Fin 2) (lo hi : Binary32) (k : Nat)
    (hCfg : st.cfg = Config.forWire rsW)
    (hRng : st.rng = Rng.advance (2 * k) (v2SeedToRng 0))
    (hNoExp : seedExploresAt k v2SeedToRng 0 = false)
    (hWin : getB32 st.head.wBias win.val = hi)
    (hLose : getB32 st.head.wBias (otherFin2 win).val = lo)
    (hSep : streamCheckSep lo hi = true) :
    (selectActionRawCosted (w := rsW) defaultR2A2CapOps st.cfg st.head.wBias
      (ActionMask.all binaryProbeInterface.maxActions) st.rng).val.1 = win := by
  have hParts := streamCheckSep_parts rsW hSep
  have hNoExp' : st.rng.nextF64.1.less
      (Conversion.widen (admitOp defaultR2A2CapOps st.cfg.epsilon)) = false := by
    rw [hRng, hCfg, cfgForWire_epsilon]
    have hAd : admitOp defaultR2A2CapOps defaultEpsilon = defaultInitialEpsilon32 := by
      unfold admitOp defaultR2A2CapOps defaultInitialEpsilon32; decide
    rw [hAd]; exact hNoExp
  refine selectActionRaw_picks_unique_argmax rsW st.cfg st.head.wBias
    (ActionMask.all binaryProbeInterface.maxActions) win st.rng hNoExp'
    (ActionMask.all_legal (iface := binaryProbeInterface) win) ?_ ?_ ?_
  · rw [hWin, hCfg]; exact hParts.2.2.2.1
  · rw [hWin]; exact hParts.2.2.1
  · intro a _ hNe
    have hOth : a = otherFin2 win := (fin2_eq_or_eq_other win a).resolve_left hNe
    rw [hOth, hLose, hWin, hCfg]
    exact ⟨hParts.1, hParts.2.1, hParts.2.2.2.2⟩

private theorem rsStream_singleton_step (M : Member (WireStreamObs rsW) (Fin 2))
    (t : Nat) (s sNext : M.State) (r : Acorn.R2A2Cap.WireState rsW)
    (pr : PrevRecord rsW.iface.maxActions.word.toNat)
    (arm : Fin 2) (sig : Binary32) (armA armB : StreamArmState)
    (rewRat : Rat) (rew32 : Binary32) (nextPair : Binary32 × StreamArmState)
    (hRun : M.run rsR2A2Agent t = (s, r))
    (hObs : M.observe s = (regimeShiftEmptyObs, singletonMask2 arm))
    (hRew : M.reward s = rewRat)
    (hRat : ratToReward32 rewRat = rew32)
    (hStepS : M.step s arm = sNext)
    (hInv : ZeroObsInv rsW r)
    (hBias : RsStreamBiasState arm r sig armA armB)
    (hCnt : r.stepCount < 399)
    (hPr : r.prev = some pr)
    (hPrA : pr.action = arm)
    (hPair : streamStepArm sig armA rew32 armA.w pr.qVal = nextPair) :
    ∃ (r' : Acorn.R2A2Cap.WireState rsW)
      (pr' : PrevRecord rsW.iface.maxActions.word.toNat),
      M.run rsR2A2Agent (t + 1) = (sNext, r') ∧
      ZeroObsInv rsW r' ∧
      r'.rng = Rng.advance 2 r.rng ∧
      r'.stepCount = r.stepCount + 1 ∧
      r'.prev = some pr' ∧
      pr'.action = arm ∧
      pr'.qVal = armA.w ∧
      RsStreamBiasState arm r' nextPair.1 nextPair.2 armB := by
  let p : PolyPercept rsW.iface := rsPercept (singletonMask2 arm) rew32
  obtain ⟨actOut, r', hOut⟩ :
      ∃ (a : Fin 2) (st' : Acorn.R2A2Cap.WireState rsW),
        r2a2CapWireFactory.step rsW r p = (a, st') := ⟨_, _, rfl⟩
  have hStep := rsStreamBias_step arm r (singletonMask2 arm) rew32 sig armA armB hInv hBias hCnt
    pr hPr
  dsimp (config := { zetaHave := true }) only at hStep
  rw [hOut] at hStep
  have hSel : (selectActionRawCosted (w := rsW) defaultR2A2CapOps r.cfg r.head.wBias
      (singletonMask2 arm) r.rng).val.1 = arm :=
    selectActionRaw_singleton rsW r.cfg r.head.wBias (singletonMask2 arm) arm
      (fun x => rs_singleton_allowed arm x) r.rng
  have hAct : actOut = arm := hStep.1.trans hSel
  have hQ : getB32 r.head.wBias (selectActionRawCosted (w := rsW) defaultR2A2CapOps r.cfg
      r.head.wBias (singletonMask2 arm) r.rng).val.1.val = armA.w := by
    rw [hSel]; exact hBias.wA
  obtain ⟨pr', hPr', hPrA', hPrQ'⟩ := hStep.2.2.2.2.1
  have hBias' : RsStreamBiasState arm r' nextPair.1 nextPair.2 armB := by
    have hRaw := hStep.2.2.2.2.2.1 hPrA
    rw [hQ, hPair] at hRaw; exact hRaw
  have hRun' : M.run rsR2A2Agent (t + 1) = (sNext, r') := by
    refine Prod.ext ?_ ?_
    · rw [run_succ_fst M rsR2A2Agent t, hRun]; dsimp only
      rw [hObs, hRew]
      have hAct1 :
          (rsR2A2Agent.act r ((regimeShiftEmptyObs, singletonMask2 arm), rewRat)).1 = arm :=
        (r2a2_rs_stream_act_fst_eq r (singletonMask2 arm) rewRat rew32 actOut r' hRat hOut).trans
          hAct
      exact (congrArg (M.step s) hAct1).trans hStepS
    · rw [run_succ_snd M rsR2A2Agent t, hRun]; dsimp only
      rw [hObs, hRew]
      exact r2a2_rs_stream_act_snd_eq r (singletonMask2 arm) rewRat rew32 actOut r' hRat hOut
  exact ⟨r', pr', hRun', hStep.2.1, hStep.2.2.1, hStep.2.2.2.1, hPr',
    hPrA'.trans hSel, hPrQ'.trans hQ, hBias'⟩

private theorem rsStream_inr_a2_a6_a9_r2a2 (t1 t2 : Fin 2) :
    let M := regimeShiftStreamMember (.inr (t1, t2))
    let obsE : WireStreamObs rsW :=
      (regimeShiftEmptyObs, ActionMask.all binaryProbeInterface.maxActions)
    (rsR2A2Agent.act (M.run rsR2A2Agent 2).2 (obsE, 0)).1 = t1 ∧
    (rsR2A2Agent.act (M.run rsR2A2Agent 6).2 (obsE, 0)).1 = t2 ∧
    (rsR2A2Agent.act (M.run rsR2A2Agent 9).2 (obsE, 0)).1 = t2 := by
  dsimp only
  let M := regimeShiftStreamMember (.inr (t1, t2))
  let maskAll := ActionMask.all binaryProbeInterface.maxActions
  let pE : PolyPercept rsW.iface := rsPercept maskAll Binary32.zero
  obtain ⟨r0, hR0⟩ : ∃ r : Acorn.R2A2Cap.WireState rsW,
      r2a2CapWireFactory.init rsW 0 = r := ⟨_, rfl⟩
  have hInv0 : ZeroObsInv rsW r0 := hR0 ▸ r2a2CapInit_zeroObsInv rsW 0
  have hF0 := r2a2CapInit_fields rsW 0
  rw [hR0] at hF0
  have hEmptyE := binaryProbePercept_empty_obs pE
  have hStep0 := r2a2CapStep_zeroObs_inv rsW r0 pE hInv0 (by rw [hF0.2.1]; decide)
    hEmptyE.1 hEmptyE.2
  obtain ⟨a0, r1, hOut0⟩ :
      ∃ (a : Fin 2) (r : Acorn.R2A2Cap.WireState rsW),
        r2a2CapWireFactory.step rsW r0 pE = (a, r) := ⟨_, _, rfl⟩
  have hEq0 : r2a2CapStep rsW r0 pE = (a0, r1) :=
    (r2a2CapWireFactory_step_eq rsW r0 pE).symm.trans hOut0
  rw [hEq0] at hStep0
  have hSigHead1 := hStep0.2.2.2.2.2.1 hF0.2.2.2.2.1
  obtain ⟨pr1, hPr1, hPr1A, hPr1Q⟩ := hStep0.2.2.2.2.1
  have hPr1A' : pr1.action = a0 := hPr1A.trans hStep0.1.symm
  have hPr1Q0 : pr1.qVal = .zero := by rw [hPr1Q]; exact hF0.2.2.2.2.2.2.2.2.1 _
  have hBias1 : RsStreamBiasState a0 r1 .zero streamInitArm streamInitArm :=
    { sigEq := hSigHead1.1.trans hF0.2.2.2.1
      wA := by rw [hSigHead1.2]; exact hF0.2.2.2.2.2.2.2.2.1 _
      betaA := by rw [hSigHead1.2]; exact hF0.2.2.2.2.2.2.2.2.2.2.2.1 _ a0.isLt
      hA := by rw [hSigHead1.2]; exact hF0.2.2.2.2.2.2.2.2.2.1 _
      vA := by rw [hSigHead1.2]; exact hF0.2.2.2.2.2.2.2.2.2.2.1 _
      wB := by rw [hSigHead1.2]; exact hF0.2.2.2.2.2.2.2.2.1 _
      betaB := by rw [hSigHead1.2]; exact hF0.2.2.2.2.2.2.2.2.2.2.2.1 _ (otherFin2 a0).isLt
      hB := by rw [hSigHead1.2]; exact hF0.2.2.2.2.2.2.2.2.2.1 _
      vB := by rw [hSigHead1.2]; exact hF0.2.2.2.2.2.2.2.2.2.2.1 _ }
  have hCnt1 : r1.stepCount = 1 := by rw [hStep0.2.2.2.1, hF0.2.1]
  have hRng1 : r1.rng = Rng.advance 2 (v2SeedToRng 0) := by
    rw [hStep0.2.2.1, ← hR0, r2a2CapInit_rng]; rfl
  let hit1 : Bool := a0 == t1
  have hRun1 : M.run rsR2A2Agent 1 = (if hit1 then .probeHit1 a0 else .probeMiss1 a0, r1) := by
    have hInit : rsR2A2Agent.initial = r0 := hR0
    refine Prod.ext ?_ ?_
    · rw [run_succ_fst M rsR2A2Agent 0]
      change M.step .ask0
        (rsR2A2Agent.act rsR2A2Agent.initial ((regimeShiftEmptyObs, maskAll), 0)).1 = _
      rw [hInit, r2a2_rs_stream_act_fst_eq r0 maskAll 0 _ a0 r1 ratToReward32_zero hOut0]; rfl
    · rw [run_succ_snd M rsR2A2Agent 0]
      change (rsR2A2Agent.act rsR2A2Agent.initial ((regimeShiftEmptyObs, maskAll), 0)).2 = r1
      rw [hInit]
      exact r2a2_rs_stream_act_snd_eq r0 maskAll 0 _ a0 r1 ratToReward32_zero hOut0
  let rew1 : Binary32 := if hit1 then Binary32.one else Binary32.one.negate
  let p1 : PolyPercept rsW.iface := rsPercept (singletonMask2 (otherFin2 a0)) rew1
  obtain ⟨a1, r2, hOut1⟩ :
      ∃ (a : Fin 2) (r : Acorn.R2A2Cap.WireState rsW),
        r2a2CapWireFactory.step rsW r1 p1 = (a, r) := ⟨_, _, rfl⟩
  have hStep1 := rsStreamBias_step a0 r1 (singletonMask2 (otherFin2 a0)) rew1 .zero
    streamInitArm streamInitArm hStep0.2.1 hBias1 (by rw [hCnt1]; decide) pr1 hPr1
  dsimp (config := { zetaHave := true }) only at hStep1
  rw [hOut1] at hStep1
  have hSel1 : (selectActionRawCosted (w := rsW) defaultR2A2CapOps r1.cfg r1.head.wBias
      (singletonMask2 (otherFin2 a0)) r1.rng).val.1 = otherFin2 a0 :=
    selectActionRaw_singleton rsW r1.cfg r1.head.wBias (singletonMask2 (otherFin2 a0))
      (otherFin2 a0) (fun x => rs_singleton_allowed (otherFin2 a0) x) r1.rng
  have hQ1 : getB32 r1.head.wBias (selectActionRawCosted (w := rsW) defaultR2A2CapOps r1.cfg
      r1.head.wBias (singletonMask2 (otherFin2 a0)) r1.rng).val.1.val = .zero := by
    rw [hSel1]; exact hBias1.wB
  have hBias2 : RsStreamBiasState a0 r2 (rsS1 hit1).1 (rsS1 hit1).2 streamInitArm := by
    have h := hStep1.2.2.2.2.2.1 hPr1A'
    rw [hQ1, hPr1Q0, rsS1_eq hit1] at h; exact h
  obtain ⟨pr2, hPr2, hPr2A, hPr2Q⟩ := hStep1.2.2.2.2.1
  have hPr2A' : pr2.action = otherFin2 a0 := hPr2A.trans hSel1
  have hPr2Q0 : pr2.qVal = .zero := hPr2Q.trans hQ1
  have hCnt2 : r2.stepCount = 2 := by rw [hStep1.2.2.2.1, hCnt1]
  have hRng2 : r2.rng = Rng.advance 4 (v2SeedToRng 0) := by
    rw [hStep1.2.2.1, hRng1, ← Rng.advance_add]
  have hRat1 : ratToReward32 (if hit1 then (1 : Rat) else -1) = rew1 := by
    dsimp only [rew1]
    cases hit1
    · simp only [Bool.false_eq_true, ↓reduceIte, ratToReward32_negOne]
    · simp only [↓reduceIte, ratToReward32_one]
  have hObs1 : M.observe (M.run rsR2A2Agent 1).1 =
      (regimeShiftEmptyObs, singletonMask2 (otherFin2 a0)) := by
    rw [hRun1]; cases hit1 <;> rfl
  have hRew1 : M.reward (M.run rsR2A2Agent 1).1 = if hit1 then 1 else -1 := by
    rw [hRun1]; cases hit1 <;> rfl
  have hRun2 : M.run rsR2A2Agent 2 = (.ask1, r2) := by
    refine Prod.ext ?_ ?_
    · rw [run_succ_fst M rsR2A2Agent 1, hRun1]; cases hit1 <;> rfl
    · rw [run_succ_snd M rsR2A2Agent 1, hObs1, hRew1, congrArg Prod.snd hRun1]
      exact r2a2_rs_stream_act_snd_eq r1 (singletonMask2 (otherFin2 a0))
        (if hit1 then 1 else -1) rew1 a1 r2 hRat1 hOut1
  obtain ⟨a2Out, r3, hOut2⟩ :
      ∃ (a : Fin 2) (r : Acorn.R2A2Cap.WireState rsW),
        r2a2CapWireFactory.step rsW r2 pE = (a, r) := ⟨_, _, rfl⟩
  have hStep2 := rsStreamBias_step a0 r2 maskAll Binary32.zero (rsS1 hit1).1 (rsS1 hit1).2
    streamInitArm hStep1.2.1 hBias2 (by rw [hCnt2]; decide) pr2 hPr2
  dsimp (config := { zetaHave := true }) only at hStep2
  rw [hOut2] at hStep2
  let a2 : Fin 2 := if hit1 then a0 else otherFin2 a0
  have hA2T1 : a2 = t1 := by
    dsimp only [a2, hit1]
    rcases fin2_cases a0 with rfl | rfl <;> rcases fin2_cases t1 with rfl | rfl <;> rfl
  have hSel2 : (selectActionRawCosted (w := rsW) defaultR2A2CapOps r2.cfg r2.head.wBias
      maskAll r2.rng).val.1 = a2 := by
    cases hH : hit1
    · dsimp only [a2]; rw [hH]; simp only [Bool.false_eq_true, ↓reduceIte]
      have hWA : getB32 r2.head.wBias a0.val = (rsS1 false).2.w := by rw [hBias2.wA, hH]
      exact rsStream_select_of_sep r2 (otherFin2 a0) (rsS1 false).2.w Binary32.zero 2
        hStep1.2.1.cfg_eq hRng2 v2Seed0_noExplore2_rs hBias2.wB
        (by rw [otherFin2_other]; exact hWA) rsStream_sep2_0
    · dsimp only [a2]; rw [hH]; simp only [↓reduceIte]
      have hWA : getB32 r2.head.wBias a0.val = (rsS1 true).2.w := by rw [hBias2.wA, hH]
      exact rsStream_select_of_sep r2 a0 Binary32.zero (rsS1 true).2.w 2
        hStep1.2.1.cfg_eq hRng2 v2Seed0_noExplore2_rs hWA hBias2.wB rsStream_sep2_1
  have hAct2Res : (rsR2A2Agent.act (M.run rsR2A2Agent 2).2
      ((regimeShiftEmptyObs, maskAll), 0)).1 = t1 := by
    rw [congrArg Prod.snd hRun2]
    exact (r2a2_rs_stream_act_fst_eq r2 maskAll 0 _ a2Out r3 ratToReward32_zero hOut2).trans
      (hStep2.1.trans (hSel2.trans hA2T1))
  have hQ2 : getB32 r2.head.wBias (selectActionRawCosted (w := rsW) defaultR2A2CapOps r2.cfg
      r2.head.wBias maskAll r2.rng).val.1.val =
      if hit1 then (rsS1 true).2.w else Binary32.zero := by
    rw [hSel2]
    cases hH : hit1
    · dsimp only [a2]; rw [hH]; simp only [Bool.false_eq_true, ↓reduceIte]; exact hBias2.wB
    · dsimp only [a2]; rw [hH]; simp only [↓reduceIte]; rw [hBias2.wA, hH]
  have hQ2Init : (if hit1 then (rsS1 true).2.w else Binary32.zero) = (rsA2Init hit1).w := by
    cases hit1 <;> rfl
  have hBias3A0 : RsStreamBiasState a0 r3 (rsS2 hit1).1 (rsS1 hit1).2 (rsS2 hit1).2 := by
    have h := hStep2.2.2.2.2.2.2 hPr2A'
    rw [hQ2, hPr2Q0, rsS2_eq hit1] at h; exact h
  have hBias3 : RsStreamBiasState a2 r3 (rsS2 hit1).1 (rsA2Init hit1) (rsOthArm hit1) := by
    cases hH : hit1
    · dsimp only [a2, rsA2Init, rsOthArm]; rw [hH] at hBias3A0 ⊢
      simp only [Bool.false_eq_true, ↓reduceIte] at hBias3A0 ⊢
      exact rsStreamBias_swap a0 r3 _ _ _ hBias3A0
    · dsimp only [a2, rsA2Init, rsOthArm]; rw [hH] at hBias3A0 ⊢
      simp only [↓reduceIte] at hBias3A0 ⊢
      exact hBias3A0
  obtain ⟨pr3, hPr3, hPr3A, hPr3Q⟩ := hStep2.2.2.2.2.1
  have hPr3A' : pr3.action = a2 := hPr3A.trans hSel2
  have hPr3Q' : pr3.qVal = (rsA2Init hit1).w := (hPr3Q.trans hQ2).trans hQ2Init
  have hCnt3 : r3.stepCount = 3 := by rw [hStep2.2.2.2.1, hCnt2]
  have hRng3 : r3.rng = Rng.advance 6 (v2SeedToRng 0) := by
    rw [hStep2.2.2.1, hRng2, ← Rng.advance_add]
  let same : Bool := a2 == t2
  let rewSame : Binary32 := if same then Binary32.one else Binary32.one.negate
  have hRatSame : ratToReward32 (if same then (1 : Rat) else -1) = rewSame := by
    dsimp only [rewSame]
    cases same
    · simp only [Bool.false_eq_true, ↓reduceIte, ratToReward32_negOne]
    · simp only [↓reduceIte, ratToReward32_one]
  have hRun3 : M.run rsR2A2Agent 3 =
      (if same then .shiftHit1 a2 else .shiftMiss1 a2, r3) := by
    refine Prod.ext ?_ ?_
    · rw [run_succ_fst M rsR2A2Agent 2, hRun2]
      have hAct2Eq : (rsR2A2Agent.act r2 ((regimeShiftEmptyObs, maskAll), 0)).1 = a2 :=
        (r2a2_rs_stream_act_fst_eq r2 maskAll 0 _ a2Out r3 ratToReward32_zero hOut2).trans
          (hStep2.1.trans hSel2)
      exact congrArg (M.step .ask1) hAct2Eq
    · rw [run_succ_snd M rsR2A2Agent 2, hRun2]
      exact r2a2_rs_stream_act_snd_eq r2 maskAll 0 _ a2Out r3 ratToReward32_zero hOut2
  obtain ⟨r4, pr4, hRun4, hInv4, hRng4Step, hCnt4Step, hPr4, hPr4A, hPr4Q, hBias4⟩ :=
    rsStream_singleton_step M 3 (if same then .shiftHit1 a2 else .shiftMiss1 a2)
      (if same then .shiftHit2 a2 else .shiftMiss2 a2) r3 pr3 a2
      (rsS2 hit1).1 (rsA2Init hit1) (rsOthArm hit1) (if same then 1 else -1) rewSame
      (rsS3 hit1 same) hRun3 (by cases same <;> rfl) (by cases same <;> rfl) hRatSame
      (by cases same <;> rfl) hStep2.2.1 hBias3 (by rw [hCnt3]; decide) hPr3 hPr3A'
      (by rw [hPr3Q']; exact rsS3_eq hit1 same)
  have hCnt4 : r4.stepCount = 4 := by rw [hCnt4Step, hCnt3]
  have hRng4 : r4.rng = Rng.advance 8 (v2SeedToRng 0) := by
    rw [hRng4Step, hRng3, ← Rng.advance_add]
  obtain ⟨r5, pr5, hRun5, hInv5, hRng5Step, hCnt5Step, hPr5, hPr5A, hPr5Q, hBias5⟩ :=
    rsStream_singleton_step M 4 (if same then .shiftHit2 a2 else .shiftMiss2 a2)
      (.shiftPad a2) r4 pr4 a2 (rsS3 hit1 same).1 (rsS3 hit1 same).2 (rsOthArm hit1)
      (if same then 1 else -1) rewSame (rsS4 hit1 same) hRun4 (by cases same <;> rfl)
      (by cases same <;> rfl) hRatSame (by cases same <;> rfl) hInv4 hBias4
      (by rw [hCnt4]; decide) hPr4 hPr4A (by rw [hPr4Q]; exact rsS4_eq hit1 same)
  have hCnt5 : r5.stepCount = 5 := by rw [hCnt5Step, hCnt4]
  have hRng5 : r5.rng = Rng.advance 10 (v2SeedToRng 0) := by
    rw [hRng5Step, hRng4, ← Rng.advance_add]
  obtain ⟨r6, pr6, hRun6, hInv6, hRng6Step, hCnt6Step, hPr6, hPr6A, hPr6Q, hBias6⟩ :=
    rsStream_singleton_step M 5 (.shiftPad a2) .ask2 r5 pr5 a2
      (rsS4 hit1 same).1 (rsS4 hit1 same).2 (rsOthArm hit1) 0 Binary32.zero
      (rsS5 hit1 same) hRun5 rfl rfl ratToReward32_zero rfl hInv5 hBias5
      (by rw [hCnt5]; decide) hPr5 hPr5A (by rw [hPr5Q]; exact rsS5_eq hit1 same)
  have hCnt6 : r6.stepCount = 6 := by rw [hCnt6Step, hCnt5]
  have hRng6 : r6.rng = Rng.advance 12 (v2SeedToRng 0) := by
    rw [hRng6Step, hRng5, ← Rng.advance_add]
  obtain ⟨a6Out, r7, hOut6⟩ :
      ∃ (a : Fin 2) (r : Acorn.R2A2Cap.WireState rsW),
        r2a2CapWireFactory.step rsW r6 pE = (a, r) := ⟨_, _, rfl⟩
  have hStep6 := rsStreamBias_step a2 r6 maskAll Binary32.zero (rsS5 hit1 same).1
    (rsS5 hit1 same).2 (rsOthArm hit1) hInv6 hBias6 (by rw [hCnt6]; decide) pr6 hPr6
  dsimp (config := { zetaHave := true }) only at hStep6
  rw [hOut6] at hStep6
  have hT2Eq : (if same then a2 else otherFin2 a2) = t2 := by
    have hAux : ∀ x y : Fin 2, (if x == y then x else otherFin2 x) = y := by
      intro x y
      rcases fin2_cases x with rfl | rfl <;> rcases fin2_cases y with rfl | rfl <;> rfl
    exact hAux a2 t2
  have hSel6 : (selectActionRawCosted (w := rsW) defaultR2A2CapOps r6.cfg r6.head.wBias
      maskAll r6.rng).val.1 = t2 := by
    rw [← hT2Eq]
    cases hH : hit1 <;> cases hSm : same
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hH, hSm] at hBias6
      exact rsStream_select_of_sep r6 (otherFin2 a2) (rsS5 false false).2.w (rsOthArm false).w 6
        hInv6.cfg_eq hRng6 v2Seed0_noExplore6_rs hBias6.wB
        (by rw [otherFin2_other]; exact hBias6.wA) rsStream_sep6_00
    · simp only [↓reduceIte]
      rw [hH, hSm] at hBias6
      exact rsStream_select_of_sep r6 a2 (rsOthArm false).w (rsS5 false true).2.w 6
        hInv6.cfg_eq hRng6 v2Seed0_noExplore6_rs hBias6.wA hBias6.wB rsStream_sep6_01
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hH, hSm] at hBias6
      exact rsStream_select_of_sep r6 (otherFin2 a2) (rsS5 true false).2.w (rsOthArm true).w 6
        hInv6.cfg_eq hRng6 v2Seed0_noExplore6_rs hBias6.wB
        (by rw [otherFin2_other]; exact hBias6.wA) rsStream_sep6_10
    · simp only [↓reduceIte]
      rw [hH, hSm] at hBias6
      exact rsStream_select_of_sep r6 a2 (rsOthArm true).w (rsS5 true true).2.w 6
        hInv6.cfg_eq hRng6 v2Seed0_noExplore6_rs hBias6.wA hBias6.wB rsStream_sep6_11
  have hAct6Res : (rsR2A2Agent.act (M.run rsR2A2Agent 6).2
      ((regimeShiftEmptyObs, maskAll), 0)).1 = t2 := by
    rw [congrArg Prod.snd hRun6]
    exact (r2a2_rs_stream_act_fst_eq r6 maskAll 0 _ a6Out r7 ratToReward32_zero hOut6).trans
      (hStep6.1.trans hSel6)
  have hQ6 : getB32 r6.head.wBias (selectActionRawCosted (w := rsW) defaultR2A2CapOps r6.cfg
      r6.head.wBias maskAll r6.rng).val.1.val = rsQPrev7 hit1 same := by
    rw [hSel6, ← hT2Eq]
    dsimp only [rsQPrev7]
    cases hSm : same
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact hBias6.wB
    · simp only [↓reduceIte]; rw [← hSm]; exact hBias6.wA
  have hBias7A2 :
      RsStreamBiasState a2 r7 (rsS6 hit1 same).1 (rsS6 hit1 same).2 (rsOthArm hit1) := by
    have h := hStep6.2.2.2.2.2.1 hPr6A
    rw [hQ6, hPr6Q] at h; exact h
  have hBias7 : RsStreamBiasState t2 r7 (rsS6 hit1 same).1 (rsT2Arm7 hit1 same)
      (rsNotT2Arm hit1 same) := by
    rw [← hT2Eq]
    cases hSm : same
    · dsimp only [rsT2Arm7, rsNotT2Arm]; rw [hSm] at hBias7A2
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact rsStreamBias_swap a2 r7 _ _ _ hBias7A2
    · dsimp only [rsT2Arm7, rsNotT2Arm]; rw [hSm] at hBias7A2
      simp only [↓reduceIte]
      exact hBias7A2
  obtain ⟨pr7, hPr7, hPr7A, hPr7Q⟩ := hStep6.2.2.2.2.1
  have hPr7A' : pr7.action = t2 := hPr7A.trans hSel6
  have hPr7Q' : pr7.qVal = rsQPrev7 hit1 same := hPr7Q.trans hQ6
  have hCnt7 : r7.stepCount = 7 := by rw [hStep6.2.2.2.1, hCnt6]
  have hRng7 : r7.rng = Rng.advance 14 (v2SeedToRng 0) := by
    rw [hStep6.2.2.1, hRng6, ← Rng.advance_add]
  have hRun7 : M.run rsR2A2Agent 7 = (.holdHit t2, r7) := by
    refine Prod.ext ?_ ?_
    · rw [run_succ_fst M rsR2A2Agent 6, hRun6]
      have hAct6Eq : (rsR2A2Agent.act r6 ((regimeShiftEmptyObs, maskAll), 0)).1 = t2 :=
        (r2a2_rs_stream_act_fst_eq r6 maskAll 0 _ a6Out r7 ratToReward32_zero hOut6).trans
          (hStep6.1.trans hSel6)
      exact (congrArg (M.step .ask2) hAct6Eq).trans (by simp [M, regimeShiftStreamMember])
    · rw [run_succ_snd M rsR2A2Agent 6, hRun6]
      exact r2a2_rs_stream_act_snd_eq r6 maskAll 0 _ a6Out r7 ratToReward32_zero hOut6
  obtain ⟨r8, pr8, hRun8, hInv8, hRng8Step, hCnt8Step, hPr8, hPr8A, hPr8Q, hBias8⟩ :=
    rsStream_singleton_step M 7 (.holdHit t2) (.holdPad t2) r7 pr7 t2
      (rsS6 hit1 same).1 (rsT2Arm7 hit1 same) (rsNotT2Arm hit1 same) 1 Binary32.one
      (rsS7 hit1 same) hRun7 rfl rfl ratToReward32_one rfl hStep6.2.1 hBias7
      (by rw [hCnt7]; decide) hPr7 hPr7A' (by rw [hPr7Q']; rfl)
  have hCnt8 : r8.stepCount = 8 := by rw [hCnt8Step, hCnt7]
  have hRng8 : r8.rng = Rng.advance 16 (v2SeedToRng 0) := by
    rw [hRng8Step, hRng7, ← Rng.advance_add]
  obtain ⟨r9, _, hRun9, hInv9, hRng9Step, hCnt9Step, _, _, _, hBias9⟩ :=
    rsStream_singleton_step M 8 (.holdPad t2) .ask2 r8 pr8 t2
      (rsS7 hit1 same).1 (rsS7 hit1 same).2 (rsNotT2Arm hit1 same) 0 Binary32.zero
      (rsS8 hit1 same) hRun8 rfl rfl ratToReward32_zero rfl hInv8 hBias8
      (by rw [hCnt8]; decide) hPr8 hPr8A (by rw [hPr8Q]; rfl)
  have hCnt9 : r9.stepCount = 9 := by rw [hCnt9Step, hCnt8]
  have hRng9 : r9.rng = Rng.advance 18 (v2SeedToRng 0) := by
    rw [hRng9Step, hRng8, ← Rng.advance_add]
  have hStep9 := r2a2CapStep_zeroObs_inv rsW r9 pE hInv9 (by rw [hCnt9]; decide)
    hEmptyE.1 hEmptyE.2
  have hSel9 : (selectActionRawCosted (w := rsW) defaultR2A2CapOps r9.cfg r9.head.wBias
      maskAll r9.rng).val.1 = t2 :=
    rsStream_select_of_sep r9 t2 (rsNotT2Arm hit1 same).w (rsS8 hit1 same).2.w 9
      hInv9.cfg_eq hRng9 v2Seed0_noExplore9_rs hBias9.wA hBias9.wB (rsStream_sep9 hit1 same)
  have hAct9Res : (rsR2A2Agent.act (M.run rsR2A2Agent 9).2
      ((regimeShiftEmptyObs, maskAll), 0)).1 = t2 := by
    rw [congrArg Prod.snd hRun9, r2a2_rs_stream_act_eq, ratToReward32_zero,
      r2a2CapWireFactory_step_eq]
    exact hStep9.1.trans hSel9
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
  rw [v2_rs_stream_act_eq_r2a2 (.inr (t1, t2)) 2, v2_rs_stream_act_eq_r2a2 (.inr (t1, t2)) 6,
    v2_rs_stream_act_eq_r2a2 (.inr (t1, t2)) 9]
  exact rsStream_inr_a2_a6_a9_r2a2 t1 t2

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
