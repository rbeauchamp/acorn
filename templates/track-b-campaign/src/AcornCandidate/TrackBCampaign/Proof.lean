module

public import AcornCandidate.TrackBCampaign.Agent
public import AcornContractsVerif.CompositionLaws
public import AcornContractsVerif.Kernel
public import AcornContractsVerif.PolyKernel
public import AcornContractsVerif.Targets.TrackBRung
public import AcornContractsVerif.Targets.TrackBRungWitnesses
public import AcornContractsVerif.WireCodec
public import AcornVerif.Intent.MissionTheorem

@[expose] public section

namespace AcornCandidate.TrackBCampaign.Proof

open Acorn Acorn.Checkpoint Acorn.Composition Acorn.Features Acorn.Poly Acorn.Wire
open AcornVerif AcornVerif.CompositionLaws AcornVerif.Comparators AcornVerif.Frame2
open AcornVerif.NonInterference AcornVerif.PolyKernel
open AcornVerif.Targets.TrackBRung AcornVerif.WireCodec
open AcornVerif.Intent.WorldInterface AcornVerif.Intent.Postcondition
open AcornVerif.Intent.BigClass AcornVerif.Intent.OneStream AcornVerif.Intent.MissionTheorem
open AcornCandidate.TrackBCampaign

theorem wireFactory_step_legal (w : WireInterface) (state : WireState w)
    (percept : PolyPercept w.iface) :
    PolyAction.Legal percept.available (candidateWireFactory.step w state percept).1 :=
  candidateStep_legal state percept

theorem wireFactory_session_activates (w : WireInterface) (h : Handshake)
    (hVer : h.version = currentProtocolVersion) (hIface : h.wireInterface = w) :
    Session.step (candidateWireFactory.opsFor w) .awaitingHandshake (.handshake h) =
      .ok (.handshakeAck ⟨currentProtocolVersion, candidateAgentId, candidateBuildId,
          candidateEnvelope w⟩,
        .active CandidateState.initial 0) :=
  session_handshake_activates (candidateWireFactory.opsFor w) h hVer hIface

theorem wireFactory_session_step_ok (w : WireInterface) (state : WireState w) (n : Nat)
    (p : StepPercept w.iface) (hIdx : p.stepIndex.toNat = n) :
    Session.step (candidateWireFactory.opsFor w) (.active state n) (.stepPercept p) =
      .ok (.stepAction ⟨p.stepIndex, (candidateStep state p.percept).1⟩,
        .active (candidateStep state p.percept).2 (n + 1)) := by
  have hLeg : p.percept.available.allowed[(candidateStep state p.percept).1] = true :=
    candidateStep_legal state p.percept
  unfold Session.step
  simp only [PolyWireFactory.opsFor, candidateWireFactory, hIdx, bne_self_eq_false,
    Bool.false_eq_true, ↓reduceIte, hLeg]

theorem wireFactory_envelope_sound (w : WireInterface) (state : WireState w)
    (percept : PolyPercept w.iface) (suffix : List UInt8) :
    (candidateCodec.format.encode state).length ≤
        (candidateWireFactory.envelope w).maxStateBytes.toNat ∧
      (candidateCodec.decodeCosted ((candidateCodec.encodeCosted state).val ++ suffix)).val =
        some (state, suffix) ∧
      (candidateStepCosted state percept).Within (fun _ => 1)
        (candidateWireFactory.envelope w).maxStepWorkUnits.toNat := by
  refine ⟨Nat.le_of_eq (candidateFormat_length state),
    ExactCodec.roundtrip_exact candidateCodec state suffix, ?_⟩
  exact candidateStepCosted_within (fun _ => 1) state percept

def candidatePolyAgent (iface : PolyInterface) : PolyAgent iface where
  Memory := CandidateState
  initial := CandidateState.initial
  act := candidateStep
  legal := candidateStep_legal

def candidateKernelAgent (fixed : Interface) : Kernel.Agent fixed :=
  (candidatePolyAgent (PolyInterface.ofFixed fixed)).toKernel

theorem candidate_kernel_loop_eq {fixed : Interface} (world : Kernel.World fixed)
    (start : world.State) (time : Nat) :
    PolyKernel.loop (PolyWorld.ofKernel world)
        (candidatePolyAgent (PolyInterface.ofFixed fixed)) start time =
      Kernel.loop world (candidateKernelAgent fixed) start time :=
  loop_ofKernel_toKernel world (candidatePolyAgent (PolyInterface.ofFixed fixed)) start time

def stateToFin4 (state : CandidateState) : Fin (2 ^ 2) :=
  match state with
  | ⟨false, false⟩ => ⟨0, by decide⟩
  | ⟨false, true⟩ => ⟨1, by decide⟩
  | ⟨true, false⟩ => ⟨2, by decide⟩
  | ⟨true, true⟩ => ⟨3, by decide⟩

theorem stateToFin4_injective : Function.Injective stateToFin4 := by
  intro a b hEq
  cases a with
  | mk ap aa =>
    cases b with
    | mk bp ba =>
      cases ap <;> cases aa <;> cases bp <;> cases ba <;> simp [stateToFin4] at hEq ⊢

theorem candidate_memoryWithin (fixed : Interface) :
    Kernel.MemoryWithin (candidateKernelAgent fixed) 2 :=
  ⟨⟨stateToFin4, stateToFin4_injective⟩⟩

def stateToPair (state : CandidateState) : Bool × Bool :=
  (state.phase, state.selectAlt)

private theorem preferredAction_draft_eq (state : CandidateState)
    (mask : ActionMask draftPolyInterface.maxActions) :
    preferredAction state mask = polyBitAct draftTwo state.selectAlt := by
  unfold preferredAction
  have hOneLt : 1 < draftPolyInterface.maxActions.word.toNat := by decide
  simp only [hOneLt, ↓reduceDIte]
  cases state.selectAlt <;> rfl

private theorem candidateStep_draft_eq (state : CandidateState)
    (percept : PolyPercept draftPolyInterface) :
    let rC := candidateStep state percept
    let rD := draftLearner.act (stateToPair state) percept
    rC.1 = rD.1 ∧ stateToPair rC.2 = rD.2 := by
  dsimp only [candidateStep, candidateStepCosted, selectLegalAction, draftLearner,
    polyTwoBitLearner, draftIsHit, stateToPair]
  simp only [CostedWith.charge_val, CostedWith.op_val, preferredAction_draft_eq]
  exact ⟨trivial, rfl⟩

private theorem candidatePolyAgent_loop_draft (world : PolyWorld draftPolyInterface)
    (start : world.State) :
    ∀ time : Nat,
      (PolyKernel.loop world (candidatePolyAgent draftPolyInterface) start time).1 =
        (PolyKernel.loop world draftLearner start time).1 ∧
      stateToPair (PolyKernel.loop world (candidatePolyAgent draftPolyInterface) start time).2 =
        (PolyKernel.loop world draftLearner start time).2
  | 0 => ⟨rfl, rfl⟩
  | time + 1 => by
    have ih := candidatePolyAgent_loop_draft world start time
    have hStep := candidateStep_draft_eq
      (PolyKernel.loop world (candidatePolyAgent draftPolyInterface) start time).2
      (world.percept (PolyKernel.loop world (candidatePolyAgent draftPolyInterface) start time).1)
    change world.step
        (PolyKernel.loop world (candidatePolyAgent draftPolyInterface) start time).1
        (candidateStep
          (PolyKernel.loop world (candidatePolyAgent draftPolyInterface) start time).2
          (world.percept
            (PolyKernel.loop world (candidatePolyAgent draftPolyInterface) start time).1)).1 =
      world.step (PolyKernel.loop world draftLearner start time).1
        (draftLearner.act (PolyKernel.loop world draftLearner start time).2
          (world.percept (PolyKernel.loop world draftLearner start time).1)).1 ∧
      stateToPair
        (candidateStep
          (PolyKernel.loop world (candidatePolyAgent draftPolyInterface) start time).2
          (world.percept
            (PolyKernel.loop world (candidatePolyAgent draftPolyInterface) start time).1)).2 =
      (draftLearner.act (PolyKernel.loop world draftLearner start time).2
        (world.percept (PolyKernel.loop world draftLearner start time).1)).2
    rw [ih.1] at hStep ⊢
    rw [ih.2] at hStep
    exact ⟨congrArg (world.step _) hStep.1, hStep.2⟩

def starterTrackBSpec : TrackBRungSpec Unit draftPolyInterface where
  scope := .monolithicTrackB
  task := polyDelayedTwoPhaseHitTask draftQuietPercept draftHitPercept
  maxBytes := 2
  maxEncodeWork := 2
  maxDecodeWork := 2
  maxMemoryBytes := 2
  maxWorkPerStep := 2
  cutoff := 2
  freezeWindow := 1
  cutoffPos := by decide
  beforeHorizon := by decide
  requirePerceiving := false
  publicSolvers :=
    { Params := Unit
      Admissible := fun _ => True
      nonempty := ⟨(), trivial⟩
      solver := fun _ => draftConstPolyAgent
      within := fun _ _ =>
        ⟨Unit, unitExactCodec, by decide, by decide, by decide, by decide, Nat.le_refl 0⟩ }
  constituents :=
    { ConstituentId := Empty
      agent := fun e => nomatch e }
  naiveWiring :=
    { Params := Unit
      Admissible := fun _ => True
      nonempty := ⟨(), trivial⟩
      members := fun _ => []
      wire := fun _ _ => draftConstPolyAgent
      within := fun _ _ =>
        ⟨Unit, unitExactCodec, by decide, by decide, by decide, by decide, Nat.le_refl 0⟩ }

def starterTrackBCandidate : TrackBCandidate Unit draftPolyInterface where
  seeded := ⟨fun _ => candidatePolyAgent draftPolyInterface⟩
  costSite := CandidateSite
  codec := fun _ => candidateCodec
  actCosted := fun _ state percept => candidateStepCosted state percept
  actMatches := fun _ _ _ => rfl
  stepWork := fun _ => candidateStepWork
  stepWithin := fun _ κ state percept => candidateStepCosted_within κ state percept

theorem candidate_meets_trackBRung :
    TrackBRungStatement starterTrackBSpec starterTrackBCandidate := by
  have hConstFree : PolyExperienceFree draftConstPolyAgent := ⟨id, fun _ _ => rfl⟩
  have hJoint : ∀ secret : Bool,
      PolyJointRelabelTraceInvariant
        (polyDelayedTwoPhaseWorld draftQuietPercept draftHitPercept secret)
        (0, false)
        (starterTrackBSpec.task.Goal secret)
        starterTrackBCandidate.seeded.agent := by
    intro secret π σ _
    let w := permutePolyWorld π (relabelPolyWorld σ
      (polyDelayedTwoPhaseWorld draftQuietPercept draftHitPercept secret))
    have hLoop := (candidatePolyAgent_loop_draft w (0, false) 6).1
    have hDraft := draftLearner_delayed_joint_solves π σ secret
    change (PolyKernel.loop w (candidatePolyAgent draftPolyInterface) (0, false) 6).1.2 = true
    rw [hLoop]
    exact hDraft
  have hMeets : PolyDeterministicMeets starterTrackBSpec.task starterTrackBCandidate.seeded := by
    intro _ secret
    have hLoop := (candidatePolyAgent_loop_draft
      (polyDelayedTwoPhaseWorld draftQuietPercept draftHitPercept secret) (0, false) 6).1
    have hId := draftLearner_delayed_joint_solves
      (ActionPerm.id draftPolyInterface.maxActions.word.toNat)
      (PolyObsRelabel.id draftPolyInterface) secret
    have hL1 := loop_permutePolyWorld_id
      (relabelPolyWorld (PolyObsRelabel.id draftPolyInterface)
        (polyDelayedTwoPhaseWorld draftQuietPercept draftHitPercept secret))
      draftLearner (0, false) 6
    have hL2 := loop_relabelPolyWorld_id
      (polyDelayedTwoPhaseWorld draftQuietPercept draftHitPercept secret)
      draftLearner (0, false) 6
    change (PolyKernel.loop
      (permutePolyWorld (ActionPerm.id draftPolyInterface.maxActions.word.toNat)
        (relabelPolyWorld (PolyObsRelabel.id draftPolyInterface)
          (polyDelayedTwoPhaseWorld draftQuietPercept draftHitPercept secret)))
      draftLearner (0, false) 6).1.2 = true at hId
    rw [hL1, hL2] at hId
    change (PolyKernel.loop
      (polyDelayedTwoPhaseWorld draftQuietPercept draftHitPercept secret)
      (candidatePolyAgent draftPolyInterface) (0, false) 6).1.2 = true
    rw [hLoop]
    exact hId
  exact
    { frame2 :=
        { cutoffPos := starterTrackBSpec.cutoffPos
          beforeHorizon := starterTrackBSpec.beforeHorizon
          candidateMeets := hMeets
          candidateWithin := fun _ =>
            ⟨CandidateSite, candidateCodec, Nat.le_refl 2, Nat.le_refl 2,
              Nat.le_refl 2, Nat.le_refl 2, Nat.le_refl 2⟩
          beatsExperienceFree := fun rival free =>
            polyDelayedTwoPhaseHitTask_freezesWindow_fails draftQuietPercept draftHitPercept rival
              (w := 0) (by decide)
              (free.freezesWithWindowOnClass
                (polyDelayedTwoPhaseClass draftQuietPercept draftHitPercept) 2 0)
          beatsReactive := fun rival react =>
            polyDelayedTwoPhaseHitTask_freezesWindow_fails draftQuietPercept draftHitPercept rival
              (w := 0) (by decide)
              (react.freezesWithWindowOnClass
                (polyDelayedTwoPhaseClass draftQuietPercept draftHitPercept) 2 0)
          beatsRewardOnly := fun hFalse => Bool.noConfusion hFalse
          beatsStopsLearning := fun rival _ t ht w hw postPolicy postPolicyLegal =>
            polyDelayedTwoPhaseHitTask_freezesWindow_fails draftQuietPercept draftHitPercept
              (polyFreezeWindowAt t w rival postPolicy postPolicyLegal) hw
              ((polyFreezeWindowAt_freezesWithWindowOnClass
                (polyDelayedTwoPhaseClass draftQuietPercept draftHitPercept) t w rival
                postPolicy postPolicyLegal).mono_time ht)
          beatsPublicSolver := fun _ _ =>
            polyDelayedTwoPhaseHitTask_freezesWindow_fails draftQuietPercept draftHitPercept
              draftConstPolyAgent (w := 0) (by decide)
              (hConstFree.freezesWithWindowOnClass
                (polyDelayedTwoPhaseClass draftQuietPercept draftHitPercept) 2 0)
          constituentsDistinct := fun h => Frame2Scope.noConfusion h
          naiveWiringCovers := fun h => Frame2Scope.noConfusion h
          constituentsFail := fun h => Frame2Scope.noConfusion h
          naiveWiringFails := fun h => Frame2Scope.noConfusion h
          beatsUncoupledRouter := fun h => Frame2Scope.noConfusion h
          nonDecomposable := fun h => Frame2Scope.noConfusion h
          nonFactorized := fun h => Frame2Scope.noConfusion h }
      jointRelabelInvariant := hJoint
      codecWithin := fun _ =>
        ⟨Nat.le_refl 2, Nat.le_refl 2, Nat.le_refl 2, Nat.le_refl 2, Nat.le_refl 2⟩
      stepWorkWithin := fun _ => Nat.le_refl 2 }

def doorPercept (obs : Option Bool) : PolyPercept draftPolyInterface where
  obs := ⟨[], by decide, #v[], #v[]⟩
  available := ActionMask.all draftPolyInterface.maxActions
  reward := if obs == some true then Binary32.one else Binary32.zero
  signals := #v[]

def candidateDoorAgent : AcornVerif.Intent.WorldInterface.Agent (Option Bool) Bool where
  Memory := CandidateState
  initial := CandidateState.initial
  act state obs :=
    let stepped := candidateStep state (doorPercept obs.1)
    (stepped.1.val == 1, stepped.2)

private theorem candidateDoorAgent_act (state : CandidateState) (tag : Option Bool) (r : Rat) :
    candidateDoorAgent.act state (tag, r) =
      (state.selectAlt,
        ⟨!state.phase,
          if state.phase then
            if tag == some true then state.selectAlt else !state.selectAlt
          else
            state.selectAlt⟩) := by
  have hHit : ∀ t : Option Bool,
      ((if t == some true then Binary32.one else Binary32.zero) == Binary32.one) =
        (t == some true) := by
    intro t
    cases t with
    | none => decide
    | some v => cases v <;> decide
  dsimp only [candidateDoorAgent, candidateStep, candidateStepCosted, doorPercept,
    selectLegalAction]
  simp only [CostedWith.charge_val, CostedWith.op_val, preferredAction_draft_eq, hHit]
  cases state with
  | mk p a => cases p <;> cases a <;> rfl

private theorem candidateDoorAgent_step (b : Bool) (pay : Rat) :
    (door pay b).next candidateDoorAgent
      ((door pay b).next candidateDoorAgent (Door.ask, ⟨false, b⟩)) =
      (Door.ask, ⟨false, b⟩) := by
  unfold Member.next
  cases b <;> simp only [door, candidateDoorAgent_act] <;> rfl

private theorem candidateDoorAgent_knows (pay : Rat) (b : Bool) :
    ∀ n : Nat, (door pay b).run candidateDoorAgent (2 * (n + 1)) = (Door.ask, ⟨false, b⟩)
  | 0 => by
    change (door pay b).next candidateDoorAgent
      ((door pay b).next candidateDoorAgent (Door.ask, CandidateState.initial)) = _
    unfold Member.next CandidateState.initial
    cases b <;> simp only [door, candidateDoorAgent_act] <;> rfl
  | n + 1 => by
    have ih := candidateDoorAgent_knows pay b n
    change (door pay b).next candidateDoorAgent
      ((door pay b).next candidateDoorAgent
        ((door pay b).run candidateDoorAgent (2 * (n + 1)))) = _
    rw [ih]
    exact candidateDoorAgent_step b pay

private theorem candidateDoorAgent_solves (total : List Rat → Rat) (pay : Rat)
    (b : Bool) (n : Nat) :
    (doors total pay candidateDoorAgent).solves candidateDoorAgent b (n + 1) = true := by
  have hRun := candidateDoorAgent_knows pay b n
  rw [doors_solves]
  unfold tried
  rw [hRun]
  cases b <;> simp only [door, candidateDoorAgent_act] <;> rfl

private theorem candidateState_finite :
    ∃ L : List CandidateState, ∀ m : CandidateState, m ∈ L :=
  ⟨[⟨false, false⟩, ⟨false, true⟩, ⟨true, false⟩, ⟨true, true⟩], fun m => by
    cases m with
    | mk p a => cases p <;> cases a <;> decide⟩

def candidateMissionRung (total : List Rat → Rat) (pay : Rat) : Rung where
  toTrial := doors total pay candidateDoorAgent
  updates := fun _ _ => [.learn (.stream 0), .other]
  work := fun _ _ => 2
  resume := id

theorem candidate_meets_contracts_1_to_4 (total : List Rat → Rat) (pay : Rat)
    (hFair : Fair total pay) :
    Mission (candidateMissionRung total pay) := by
  refine Mission.of_records (doors_big total pay candidateDoorAgent) ?_ ?_
  · intro _
    exact learner_meets _ _ _ _ _
      (fun _ _ => Nat.le_refl 1)
      (fun _ _ d hd => by
        cases List.mem_cons.mp hd with
        | inl h1 => exact Update.learn.inj h1
        | inr h2 => exact nomatch List.mem_singleton.mp h2)
      ⟨2, fun _ _ => ⟨Nat.le_refl _, Nat.le_refl _⟩⟩
      candidateState_finite
      (.inl fun _ _ => ⟨_, List.mem_cons_self⟩)
      (.inr fun _ _ hp => by
        cases List.mem_cons.mp hp with
        | inl h1 => exact nomatch h1
        | inr h2 => exact nomatch List.mem_singleton.mp h2)
      (fun _ _ hr => by
        cases List.mem_cons.mp hr with
        | inl h1 => exact nomatch h1
        | inr h2 => exact nomatch List.mem_singleton.mp h2)
      (fun _ => rfl)
  · refine postcondition_meets.mpr ⟨doors_rewardCounts total pay candidateDoorAgent hFair,
      ⟨1, Nat.lt_succ_self 2,
        fun (B : AcornVerif.Intent.WorldInterface.Agent (Option Bool) Bool) hB k => ?_⟩,
      fun b => ⟨[], Nat.le_refl 0, fun n n' hle _ _ hs _ => ?_⟩,
      fun b n n' hle _ _ hs => ?_⟩
    · change (doors total pay candidateDoorAgent).classReward B k <
        (doors total pay candidateDoorAgent).classReward candidateDoorAgent 1
      rw [doors_classReward, doors_classReward,
        candidateDoorAgent_solves, candidateDoorAgent_solves,
        doors_solves, doors_solves,
        keepsNothing_tried pay hB, keepsNothing_tried pay hB]
      exact (hFair _ _ _ _).mpr (by cases guess B k <;> decide)
    · cases n' with
      | zero => exact (Nat.le_zero.mp hle) ▸ hs
      | succ n' => exact candidateDoorAgent_solves total pay b n'
    · cases n' with
      | zero => exact ⟨0, Nat.le_refl 0, Nat.le_add_right _ _, (Nat.le_zero.mp hle) ▸ hs⟩
      | succ n' =>
        exact ⟨n' + 1, Nat.le_refl _, Nat.le_add_right _ _,
          candidateDoorAgent_solves total pay b n'⟩

end AcornCandidate.TrackBCampaign.Proof
