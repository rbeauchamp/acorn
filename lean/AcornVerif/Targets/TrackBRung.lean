module

public import Acorn.Composition
public import Acorn.Poly
public import AcornVerif.Comparators
public import AcornVerif.CompositionLaws
public import AcornVerif.Frame2
public import AcornVerif.NonInterference
public import AcornVerif.PolyKernel

@[expose] public section

namespace AcornVerif.Targets.TrackBRung
open Acorn Acorn.Poly Acorn.Composition Acorn.Checkpoint
open AcornVerif.PolyKernel AcornVerif.Comparators AcornVerif.Frame2 AcornVerif.NonInterference
open AcornVerif.CompositionLaws

def PolyCodecWithin {iface : PolyInterface} (agent : PolyAgent iface)
    (maxBytes maxEncodeWork maxDecodeWork : Nat) : Prop :=
  ∃ (σ : Type) (codec : ExactCodec agent.Memory σ),
    codec.budget.maxBytes ≤ maxBytes ∧
    codec.budget.encodeWorkBound ≤ maxEncodeWork ∧
    codec.budget.decodeWorkBound ≤ maxDecodeWork

structure TrackBCandidate (Seed : Type) (iface : PolyInterface) where
  seeded : SeededPolyAgent Seed iface
  costSite : Type
  codec : (seed : Seed) → ExactCodec (seeded.agent seed).Memory costSite
  actCosted : (seed : Seed) → (seeded.agent seed).Memory → PolyPercept iface →
    CostedWith costSite (PolyAction iface × (seeded.agent seed).Memory)
  actMatches : ∀ seed mem percept,
    (actCosted seed mem percept).val = (seeded.agent seed).act mem percept
  stepWork : Seed → CostsOf costSite → Nat
  stepWithin : ∀ seed κ mem percept,
    (actCosted seed mem percept).Within κ (stepWork seed κ)

structure TrackBRungSpec (Seed : Type) [Nonempty Seed] (iface : PolyInterface) where
  scope : Frame2Scope
  task : PolyTask iface
  Within : PolyAgent iface → Prop
  maxBytes : Nat
  maxEncodeWork : Nat
  maxDecodeWork : Nat
  maxWorkPerStep : Nat
  withinCodec : ∀ agent, Within agent →
    PolyCodecWithin agent maxBytes maxEncodeWork maxDecodeWork
  cutoff : ℕ
  horizon : ℕ
  beforeHorizon : cutoff < horizon
  requirePerceiving : Bool
  publicSolvers : PolyPublicSolverClass iface Within
  constituents : PolyUncomposedConstituents iface
  naiveWiring : PolySoundNaiveWiring iface Within

structure TrackBRungStatement {Seed : Type} [Nonempty Seed] {iface : PolyInterface}
    (spec : TrackBRungSpec Seed iface) (candidate : TrackBCandidate Seed iface) : Prop where
  frame2 : PolyResult spec.scope spec.task spec.Within spec.cutoff spec.horizon
    spec.requirePerceiving spec.publicSolvers spec.constituents spec.naiveWiring candidate.seeded
  jointRelabelInvariant : ∀ index : spec.task.family.Index,
    PolyJointRelabelTraceInvariant (spec.task.family.world index) (spec.task.family.start index)
      (spec.task.Goal index) candidate.seeded.agent
  codecWithin : ∀ seed : Seed,
    (candidate.codec seed).budget.maxBytes ≤ spec.maxBytes ∧
    (candidate.codec seed).budget.encodeWorkBound ≤ spec.maxEncodeWork ∧
    (candidate.codec seed).budget.decodeWorkBound ≤ spec.maxDecodeWork
  stepWorkWithin : ∀ seed : Seed,
    candidate.stepWork seed (fun _ => 1) ≤ spec.maxWorkPerStep

theorem TrackBRungStatement.actionPermInvariant {Seed : Type} [Nonempty Seed]
    {iface : PolyInterface} {spec : TrackBRungSpec Seed iface}
    {candidate : TrackBCandidate Seed iface}
    (holds : TrackBRungStatement spec candidate) (index : spec.task.family.Index) :
    PolyPermInvariantTraceGoal (spec.task.family.world index) (spec.task.family.start index)
      (spec.task.Goal index) candidate.seeded.agent :=
  (holds.jointRelabelInvariant index).toActionPerm

theorem TrackBRungStatement.obsRelabelInvariant {Seed : Type} [Nonempty Seed]
    {iface : PolyInterface} {spec : TrackBRungSpec Seed iface}
    {candidate : TrackBCandidate Seed iface}
    (holds : TrackBRungStatement spec candidate) (index : spec.task.family.Index) :
    PolyObsRelabelTraceInvariant (spec.task.family.world index) (spec.task.family.start index)
      (spec.task.Goal index) candidate.seeded.agent :=
  (holds.jointRelabelInvariant index).toObsRelabel

theorem TrackBRungStatement.codec_roundtrip {Seed : Type} [Nonempty Seed]
    {iface : PolyInterface} {spec : TrackBRungSpec Seed iface}
    {candidate : TrackBCandidate Seed iface}
    (_holds : TrackBRungStatement spec candidate) (seed : Seed)
    (mem : (candidate.seeded.agent seed).Memory) (suffix : List UInt8) :
    ((candidate.codec seed).decodeCosted
      (((candidate.codec seed).encodeCosted mem).val ++ suffix)).val = some (mem, suffix) :=
  ExactCodec.roundtrip_exact (candidate.codec seed) mem suffix

theorem TrackBRungStatement.codec_canonical {Seed : Type} [Nonempty Seed]
    {iface : PolyInterface} {spec : TrackBRungSpec Seed iface}
    {candidate : TrackBCandidate Seed iface}
    (_holds : TrackBRungStatement spec candidate) (seed : Seed)
    (bytes : List UInt8) (mem : (candidate.seeded.agent seed).Memory) (rest : List UInt8)
    (decoded : ((candidate.codec seed).decodeCosted bytes).val = some (mem, rest)) :
    bytes = ((candidate.codec seed).encodeCosted mem).val ++ rest :=
  ExactCodec.canonical_exact (candidate.codec seed) bytes mem rest decoded

theorem TrackBRungStatement.codec_length_le {Seed : Type} [Nonempty Seed]
    {iface : PolyInterface} {spec : TrackBRungSpec Seed iface}
    {candidate : TrackBCandidate Seed iface}
    (holds : TrackBRungStatement spec candidate) (seed : Seed)
    (mem : (candidate.seeded.agent seed).Memory) :
    ((candidate.codec seed).format.encode mem).length ≤ spec.maxBytes :=
  Nat.le_trans ((candidate.codec seed).encodedBounded mem) (holds.codecWithin seed).1

theorem TrackBRungStatement.candidate_polyCodecWithin {Seed : Type} [Nonempty Seed]
    {iface : PolyInterface} {spec : TrackBRungSpec Seed iface}
    {candidate : TrackBCandidate Seed iface}
    (holds : TrackBRungStatement spec candidate) (seed : Seed) :
    PolyCodecWithin (candidate.seeded.agent seed) spec.maxBytes spec.maxEncodeWork
      spec.maxDecodeWork :=
  ⟨candidate.costSite, candidate.codec seed, holds.codecWithin seed⟩

theorem TrackBRungStatement.encode_unit_within {Seed : Type} [Nonempty Seed]
    {iface : PolyInterface} {spec : TrackBRungSpec Seed iface}
    {candidate : TrackBCandidate Seed iface}
    (holds : TrackBRungStatement spec candidate) (seed : Seed)
    (mem : (candidate.seeded.agent seed).Memory) :
    ((candidate.codec seed).encodeCosted mem).Within (fun _ => 1) spec.maxEncodeWork :=
  ((candidate.codec seed).encodeWithin (fun _ => 1) mem).mono
    (Nat.le_trans (candidate.codec seed).encodeUnitBound (holds.codecWithin seed).2.1)

theorem TrackBRungStatement.decode_unit_within {Seed : Type} [Nonempty Seed]
    {iface : PolyInterface} {spec : TrackBRungSpec Seed iface}
    {candidate : TrackBCandidate Seed iface}
    (holds : TrackBRungStatement spec candidate) (seed : Seed) (bytes : List UInt8) :
    ((candidate.codec seed).decodeCosted bytes).Within (fun _ => 1) spec.maxDecodeWork :=
  ((candidate.codec seed).decodeWithin (fun _ => 1) bytes).mono
    (Nat.le_trans (candidate.codec seed).decodeUnitBound (holds.codecWithin seed).2.2)

theorem TrackBRungStatement.step_unit_within {Seed : Type} [Nonempty Seed]
    {iface : PolyInterface} {spec : TrackBRungSpec Seed iface}
    {candidate : TrackBCandidate Seed iface}
    (holds : TrackBRungStatement spec candidate) (seed : Seed)
    (mem : (candidate.seeded.agent seed).Memory) (percept : PolyPercept iface) :
    (candidate.actCosted seed mem percept).Within (fun _ => 1) spec.maxWorkPerStep :=
  (candidate.stepWithin seed (fun _ => 1) mem percept).mono (holds.stepWorkWithin seed)

theorem TrackBRungStatement.refuses_experienceFree {Seed : Type} [Nonempty Seed]
    {iface : PolyInterface} {spec : TrackBRungSpec Seed iface}
    {candidate : TrackBCandidate Seed iface}
    (holds : TrackBRungStatement spec candidate) (seed : Seed)
    (free : PolyExperienceFree (candidate.seeded.agent seed)) : False :=
  holds.frame2.refuses_experienceFree seed free

theorem TrackBRungStatement.refuses_reactive {Seed : Type} [Nonempty Seed]
    {iface : PolyInterface} {spec : TrackBRungSpec Seed iface}
    {candidate : TrackBCandidate Seed iface}
    (holds : TrackBRungStatement spec candidate) (seed : Seed)
    (react : PolyReactive (candidate.seeded.agent seed)) : False :=
  holds.frame2.refuses_reactive seed react

theorem TrackBRungStatement.refuses_rewardOnly {Seed : Type} [Nonempty Seed]
    {iface : PolyInterface} {spec : TrackBRungSpec Seed iface}
    {candidate : TrackBCandidate Seed iface}
    (holds : TrackBRungStatement spec candidate) (hPerc : spec.requirePerceiving = true)
    (seed : Seed) (blind : PolyRunsAsRewardOnly spec.task.family (candidate.seeded.agent seed)) :
    False :=
  holds.frame2.refuses_rewardOnly hPerc seed blind

theorem TrackBRungStatement.refuses_frozen {Seed : Type} [Nonempty Seed]
    {iface : PolyInterface} {spec : TrackBRungSpec Seed iface}
    {candidate : TrackBCandidate Seed iface}
    (holds : TrackBRungStatement spec candidate) (seed : Seed)
    (frozen : PolyFreezesOnClass spec.task.family (candidate.seeded.agent seed) spec.cutoff) :
    False :=
  holds.frame2.refuses_frozen seed frozen

theorem TrackBRungStatement.refuses_frozen_le {Seed : Type} [Nonempty Seed]
    {iface : PolyInterface} {spec : TrackBRungSpec Seed iface}
    {candidate : TrackBCandidate Seed iface}
    (holds : TrackBRungStatement spec candidate) (seed : Seed) {t : ℕ} (hle : t ≤ spec.cutoff)
    (frozen : PolyFreezesOnClass spec.task.family (candidate.seeded.agent seed) t) : False :=
  holds.frame2.refuses_frozen_le seed hle frozen

theorem TrackBRungStatement.refuses_publicSolver {Seed : Type} [Nonempty Seed]
    {iface : PolyInterface} {spec : TrackBRungSpec Seed iface}
    {candidate : TrackBCandidate Seed iface}
    (holds : TrackBRungStatement spec candidate) (seed : Seed)
    (p : spec.publicSolvers.Params) (hadm : spec.publicSolvers.Admissible p)
    (hEq : candidate.seeded.agent seed = spec.publicSolvers.solver p) : False :=
  holds.frame2.refuses_publicSolver seed p hadm hEq

theorem TrackBRungStatement.refuses_constituent {Seed : Type} [Nonempty Seed]
    {iface : PolyInterface} {spec : TrackBRungSpec Seed iface}
    {candidate : TrackBCandidate Seed iface}
    (holds : TrackBRungStatement spec candidate) (hScope : spec.scope ≠ .monolithicTrackB)
    (seed : Seed) (c : spec.constituents.ConstituentId)
    (hEq : candidate.seeded.agent seed = spec.constituents.agent c) : False :=
  holds.frame2.refuses_constituent hScope seed c hEq

theorem TrackBRungStatement.refuses_naiveWiring {Seed : Type} [Nonempty Seed]
    {iface : PolyInterface} {spec : TrackBRungSpec Seed iface}
    {candidate : TrackBCandidate Seed iface}
    (holds : TrackBRungStatement spec candidate) (hScope : spec.scope ≠ .monolithicTrackB)
    (seed : Seed) (p : spec.naiveWiring.Params) (hadm : spec.naiveWiring.Admissible p)
    (hEq : candidate.seeded.agent seed = spec.naiveWiring.wired p) : False :=
  holds.frame2.refuses_naiveWiring hScope seed p hadm hEq

theorem TrackBRungStatement.refuses_disjointUnion {Seed : Type} [Nonempty Seed]
    {iface : PolyInterface} {spec : TrackBRungSpec Seed iface}
    {candidate : TrackBCandidate Seed iface}
    (holds : TrackBRungStatement spec candidate) (hScope : spec.scope ≠ .monolithicTrackB)
    (hDecomp : PolyDisjointUnionDecomposable spec.task spec.constituents) : False :=
  holds.frame2.refuses_disjointUnion hScope hDecomp

theorem TrackBRungStatement.refuses_factorizedProductGoal {Seed : Type} [Nonempty Seed]
    {iface : PolyInterface} {spec : TrackBRungSpec Seed iface}
    {candidate : TrackBCandidate Seed iface}
    (holds : TrackBRungStatement spec candidate) (hScope : spec.scope ≠ .monolithicTrackB)
    (split : PolyParallelChannelFactorization spec.task spec.constituents) : False :=
  holds.frame2.refuses_factorizedProductGoal hScope split

private theorem polyWorld_step_heq {iface : PolyInterface} {w₁ w₂ : PolyWorld iface} (h : w₁ = w₂) :
    HEq w₁.step w₂.step := by
  cases h
  rfl

def polyTwoPhaseHitTask {iface : PolyInterface} (quiet hit : PolyPercept iface) :
    PolyTask iface where
  family := polyTwoPhaseClass quiet hit
  Goal _ tr := (tr 5).1.2 = true
  sameWorld first second hw _ trace holds := by
    cases first <;> cases second
    · exact holds
    · exfalso
      have hStep : (polyTwoPhaseWorld quiet hit false).step =
          (polyTwoPhaseWorld quiet hit true).step := eq_of_heq (polyWorld_step_heq hw)
      have hEval := congrFun (congrFun hStep (2, false)) ⟨0, iface.maxActions.positive⟩
      simp [polyTwoPhaseWorld] at hEval
    · exfalso
      have hStep : (polyTwoPhaseWorld quiet hit true).step =
          (polyTwoPhaseWorld quiet hit false).step := eq_of_heq (polyWorld_step_heq hw)
      have hEval := congrFun (congrFun hStep (2, false)) ⟨0, iface.maxActions.positive⟩
      simp [polyTwoPhaseWorld] at hEval
    · exact holds

theorem polyTwoPhaseHitTask_freezes_fails {iface : PolyInterface} (quiet hit : PolyPercept iface)
    (rival : PolyAgent iface) (frozen : PolyFreezesOnClass (polyTwoPhaseClass quiet hit) rival 2) :
    PolyDeterministicFails (polyTwoPhaseHitTask quiet hit) rival := by
  by_contra hAll
  have hFalse : (PolyKernel.stateAt (polyTwoPhaseWorld quiet hit false) rival (0, false) 5).2 =
      true := by
    apply Classical.byContradiction
    intro hNe
    exact hAll ⟨false, hNe⟩
  have hTrue : (PolyKernel.stateAt (polyTwoPhaseWorld quiet hit true) rival (0, false) 5).2 =
      true := by
    apply Classical.byContradiction
    intro hNe
    exact hAll ⟨true, hNe⟩
  obtain ⟨advance, law⟩ := frozen false
  have hEq2 : PolyKernel.memoryAt (polyTwoPhaseWorld quiet hit false) rival (0, false) 2 =
      PolyKernel.memoryAt (polyTwoPhaseWorld quiet hit true) rival (0, false) 2 :=
    congrArg Prod.snd (polyTwoPhase_step2_eq quiet hit rival)
  have lawT : ∀ (later : ℕ) (percept : PolyPercept iface),
      (rival.act (Kernel.advanced advance
          (PolyKernel.memoryAt (polyTwoPhaseWorld quiet hit true) rival (0, false) 2) later)
          percept).2 =
        advance (Kernel.advanced advance
          (PolyKernel.memoryAt (polyTwoPhaseWorld quiet hit true) rival (0, false) 2) later) := by
    rw [← hEq2]
    exact law
  have hm4F : PolyKernel.memoryAt (polyTwoPhaseWorld quiet hit false) rival (0, false) 4 =
      Kernel.advanced advance
        (PolyKernel.memoryAt (polyTwoPhaseWorld quiet hit false) rival (0, false) 2) 2 :=
    (PolyKernel.memoryAt_add (polyTwoPhaseWorld quiet hit false) rival (0, false) 2 2).trans
      (PolyFreezesFrom.memoryAt_eq law _ _ 2)
  have hm4T : PolyKernel.memoryAt (polyTwoPhaseWorld quiet hit true) rival (0, false) 4 =
      Kernel.advanced advance
        (PolyKernel.memoryAt (polyTwoPhaseWorld quiet hit false) rival (0, false) 2) 2 :=
    ((PolyKernel.memoryAt_add (polyTwoPhaseWorld quiet hit true) rival (0, false) 2 2).trans
      (PolyFreezesFrom.memoryAt_eq lawT _ _ 2)).trans (by rw [← hEq2])
  have hS4F := (polyTwoPhase_state_even quiet hit false rival).2
  have hS4T := (polyTwoPhase_state_even quiet hit true rival).2
  have hAct4 : PolyKernel.actionAt (polyTwoPhaseWorld quiet hit false) rival (0, false) 4 =
      PolyKernel.actionAt (polyTwoPhaseWorld quiet hit true) rival (0, false) 4 := by
    unfold PolyKernel.actionAt PolyKernel.perceptAt
    rw [hS4F, hS4T, hm4F, hm4T]
    rfl
  have hStepF : (PolyKernel.stateAt (polyTwoPhaseWorld quiet hit false) rival (0, false) 5).2 =
      decide ((PolyKernel.actionAt (polyTwoPhaseWorld quiet hit false) rival (0, false) 4).val =
        0) := by
    change ((polyTwoPhaseWorld quiet hit false).step
      (PolyKernel.stateAt (polyTwoPhaseWorld quiet hit false) rival (0, false) 4)
      (PolyKernel.actionAt (polyTwoPhaseWorld quiet hit false) rival (0, false) 4)).2 = _
    rw [hS4F]
    rfl
  have hStepT : (PolyKernel.stateAt (polyTwoPhaseWorld quiet hit true) rival (0, false) 5).2 =
      decide ((PolyKernel.actionAt (polyTwoPhaseWorld quiet hit true) rival (0, false) 4).val =
        1) := by
    change ((polyTwoPhaseWorld quiet hit true).step
      (PolyKernel.stateAt (polyTwoPhaseWorld quiet hit true) rival (0, false) 4)
      (PolyKernel.actionAt (polyTwoPhaseWorld quiet hit true) rival (0, false) 4)).2 = _
    rw [hS4T]
    rfl
  rw [hStepF] at hFalse
  rw [hStepT, ← hAct4] at hTrue
  have h0 : (PolyKernel.actionAt (polyTwoPhaseWorld quiet hit false) rival (0, false) 4).val = 0 :=
    of_decide_eq_true hFalse
  have h1 : (PolyKernel.actionAt (polyTwoPhaseWorld quiet hit false) rival (0, false) 4).val = 1 :=
    of_decide_eq_true hTrue
  omega

theorem polyTwoPhaseHitTask_reactive_fails {iface : PolyInterface} (quiet hit : PolyPercept iface)
    (rival : PolyAgent iface) (react : PolyReactive rival) :
    PolyDeterministicFails (polyTwoPhaseHitTask quiet hit) rival := by
  obtain ⟨rule, hRule⟩ := react
  by_contra hAll
  have hFalse : (PolyKernel.stateAt (polyTwoPhaseWorld quiet hit false) rival (0, false) 5).2 =
      true := by
    apply Classical.byContradiction
    intro hNe
    exact hAll ⟨false, hNe⟩
  have hTrue : (PolyKernel.stateAt (polyTwoPhaseWorld quiet hit true) rival (0, false) 5).2 =
      true := by
    apply Classical.byContradiction
    intro hNe
    exact hAll ⟨true, hNe⟩
  have hS4F := (polyTwoPhase_state_even quiet hit false rival).2
  have hS4T := (polyTwoPhase_state_even quiet hit true rival).2
  have hActF : PolyKernel.actionAt (polyTwoPhaseWorld quiet hit false) rival (0, false) 4 =
      rule quiet := by
    unfold PolyKernel.actionAt PolyKernel.perceptAt
    rw [hS4F]
    exact hRule _ quiet
  have hActT : PolyKernel.actionAt (polyTwoPhaseWorld quiet hit true) rival (0, false) 4 =
      rule quiet := by
    unfold PolyKernel.actionAt PolyKernel.perceptAt
    rw [hS4T]
    exact hRule _ quiet
  have hStepF : (PolyKernel.stateAt (polyTwoPhaseWorld quiet hit false) rival (0, false) 5).2 =
      decide ((rule quiet).val = 0) := by
    change ((polyTwoPhaseWorld quiet hit false).step
      (PolyKernel.stateAt (polyTwoPhaseWorld quiet hit false) rival (0, false) 4)
      (PolyKernel.actionAt (polyTwoPhaseWorld quiet hit false) rival (0, false) 4)).2 = _
    rw [hS4F, hActF]
    rfl
  have hStepT : (PolyKernel.stateAt (polyTwoPhaseWorld quiet hit true) rival (0, false) 5).2 =
      decide ((rule quiet).val = 1) := by
    change ((polyTwoPhaseWorld quiet hit true).step
      (PolyKernel.stateAt (polyTwoPhaseWorld quiet hit true) rival (0, false) 4)
      (PolyKernel.actionAt (polyTwoPhaseWorld quiet hit true) rival (0, false) 4)).2 = _
    rw [hS4T, hActT]
    rfl
  rw [hStepF] at hFalse
  rw [hStepT] at hTrue
  have h0 : (rule quiet).val = 0 := of_decide_eq_true hFalse
  have h1 : (rule quiet).val = 1 := of_decide_eq_true hTrue
  omega

def draftPolyInterface : PolyInterface where
  maxActions := ⟨2, by decide⟩
  maxTokens := 0
  maxScalars := 0
  signalCount := 0

def draftQuietPercept : PolyPercept draftPolyInterface where
  obs := ⟨[], by decide, #v[], #v[]⟩
  available := ActionMask.all draftPolyInterface.maxActions
  reward := .zero
  signals := #v[]

def draftHitPercept : PolyPercept draftPolyInterface where
  obs := ⟨[], by decide, #v[], #v[]⟩
  available := ActionMask.all draftPolyInterface.maxActions
  reward := .one
  signals := #v[]

def draftIsHit (percept : PolyPercept draftPolyInterface) : Bool :=
  percept.reward == .one

def draftConstPolyAgent : PolyAgent draftPolyInterface where
  Memory := Unit
  initial := ()
  act _ percept := (percept.available.firstLegal, ())
  legal _ percept := percept.available.firstLegal_allowed

theorem draftTwo : 2 ≤ draftPolyInterface.maxActions.word.toNat := by decide

def draftLearner : PolyAgent draftPolyInterface :=
  polyTwoBitLearner draftTwo draftIsHit

def unitExactCodec : ExactCodec Unit Unit where
  format := Format.unit
  exact := Format.unit_exact
  budget :=
    { maxBytes := 0
      encodeWorkBound := 1
      decodeWorkBound := 1
      memoryBoundBytes := 0 }
  encodedBounded u := by
    cases u
    decide
  encodeCosted u := CostedWith.op () (Format.unit.encode u)
  decodeCosted bytes := CostedWith.op () (Format.unit.decode bytes)
  encodeMatches u := CostedWith.op_val () (Format.unit.encode u)
  decodeMatches bytes := CostedWith.op_val () (Format.unit.decode bytes)
  encodeWork κ := κ ()
  decodeWork κ := κ ()
  encodeWithin κ u := CostedWith.op_within () (Format.unit.encode u) κ
  decodeWithin κ bytes := CostedWith.op_within () (Format.unit.decode bytes) κ
  encodeUnitBound := le_rfl
  decodeUnitBound := le_rfl

def boolPairExactCodec : ExactCodec (Bool × Bool) Unit where
  format := Format.bool.pair Format.bool
  exact := Format.pair_exact Format.bool_exact Format.bool_exact
  budget :=
    { maxBytes := 2
      encodeWorkBound := 2
      decodeWorkBound := 2
      memoryBoundBytes := 2 }
  encodedBounded pair := by
    cases pair with
    | mk b1 b2 =>
      change ((Format.bool.pair Format.bool).encode (b1, b2)).length ≤ 2
      cases b1 <;> cases b2 <;> decide
  encodeCosted pair :=
    CostedWith.charge () (CostedWith.op () ((Format.bool.pair Format.bool).encode pair))
  decodeCosted bytes :=
    CostedWith.charge () (CostedWith.op () ((Format.bool.pair Format.bool).decode bytes))
  encodeMatches pair :=
    (CostedWith.charge_val () _).trans (CostedWith.op_val () _)
  decodeMatches bytes :=
    (CostedWith.charge_val () _).trans (CostedWith.op_val () _)
  encodeWork κ := κ () + κ ()
  decodeWork κ := κ () + κ ()
  encodeWithin κ pair :=
    CostedWith.charge_within (CostedWith.op_within () _ κ)
  decodeWithin κ bytes :=
    CostedWith.charge_within (CostedWith.op_within () _ κ)
  encodeUnitBound := by decide
  decodeUnitBound := by decide

private theorem draftStep_eq (π : ActionPerm draftPolyInterface.maxActions.word.toNat)
    (σ : PolyObsRelabel draftPolyInterface) (secret : Bool) (st : ℕ × Bool) (mem : Bool × Bool) :
    PolyKernel.interact
        (permutePolyWorld π (relabelPolyWorld σ
          (polyTwoPhaseWorld draftQuietPercept draftHitPercept secret)))
        draftLearner (st, mem) =
      (if st.1 = 2 ∨ st.1 = 4 then
          (st.1 + 1, decide ((π.invFun (polyBitAct draftTwo mem.2)).val =
            if secret then 1 else 0))
        else (st.1 + 1, false),
        (!mem.1, if mem.1 then (if st.2 then mem.2 else !mem.2) else mem.2)) := by
  have hMask : permuteActionMask π (ActionMask.all draftPolyInterface.maxActions) =
      ActionMask.all draftPolyInterface.maxActions := permuteActionMask_all π
  have hHitQ : draftIsHit draftQuietPercept = false := by decide
  have hAll : ∀ a : PolyAction draftPolyInterface,
      (ActionMask.all draftPolyInterface.maxActions).allowed[a] = true :=
    fun a => ActionMask.all_legal a
  change ((permutePolyWorld π (relabelPolyWorld σ
      (polyTwoPhaseWorld draftQuietPercept draftHitPercept secret))).step st
      (draftLearner.act mem
        (permutePolyPercept π (relabelPolyPercept σ
          (if st.2 then draftHitPercept else draftQuietPercept)))).1,
      (draftLearner.act mem
        (permutePolyPercept π (relabelPolyPercept σ
          (if st.2 then draftHitPercept else draftQuietPercept)))).2) = _
  cases st.2 <;>
    simp only [Bool.false_eq_true, ↓reduceIte, permutePolyPercept, relabelPolyPercept,
      draftQuietPercept, draftHitPercept, hMask, draftLearner, polyTwoBitLearner, hAll,
      draftIsHit, permutePolyWorld, relabelPolyWorld, polyTwoPhaseWorld]
  · simp [show (Binary32.zero == Binary32.one) = false from hHitQ]
  · simp

theorem draftLearner_joint_solves (π : ActionPerm draftPolyInterface.maxActions.word.toNat)
    (σ : PolyObsRelabel draftPolyInterface) (secret : Bool) :
    (PolyKernel.stateAt
      (permutePolyWorld π (relabelPolyWorld σ
        (polyTwoPhaseWorld draftQuietPercept draftHitPercept secret)))
      draftLearner (0, false) 5).2 = true := by
  let w := permutePolyWorld π (relabelPolyWorld σ
    (polyTwoPhaseWorld draftQuietPercept draftHitPercept secret))
  let a0 : PolyAction draftPolyInterface := polyBitAct draftTwo false
  let a1 : PolyAction draftPolyInterface := polyBitAct draftTwo true
  have hBij : ∀ x y : PolyAction draftPolyInterface, π.invFun x = π.invFun y → x = y := by
    intro x y hEq
    have := congrArg π.toFun hEq
    rwa [π.right_inv, π.right_inv] at this
  have hNe : π.invFun a0 ≠ π.invFun a1 := by
    intro hEq
    have hVal := congrArg Fin.val (hBij a0 a1 hEq)
    simp [a0, a1, polyBitAct] at hVal
  have h0Lt : (π.invFun a0).val < 2 := (π.invFun a0).isLt
  have h1Lt : (π.invFun a1).val < 2 := (π.invFun a1).isLt
  have hValNe : (π.invFun a0).val ≠ (π.invFun a1).val := fun h => hNe (Fin.ext h)
  have hCases :
      ((π.invFun a0).val = 0 ∧ (π.invFun a1).val = 1) ∨
      ((π.invFun a0).val = 1 ∧ (π.invFun a1).val = 0) := by omega
  have h1 : PolyKernel.loop w draftLearner (0, false) 1 = ((1, false), (true, false)) :=
    (draftStep_eq π σ secret (0, false) (false, false)).trans (by simp; rfl)
  have h2 : PolyKernel.loop w draftLearner (0, false) 2 = ((2, false), (false, true)) := by
    change PolyKernel.interact w draftLearner (PolyKernel.loop w draftLearner (0, false) 1) = _
    rw [h1]
    exact (draftStep_eq π σ secret (1, false) (true, false)).trans (by simp; rfl)
  have h3 : PolyKernel.loop w draftLearner (0, false) 3 =
      ((3, decide ((π.invFun a1).val = if secret then 1 else 0)), (true, true)) := by
    change PolyKernel.interact w draftLearner (PolyKernel.loop w draftLearner (0, false) 2) = _
    rw [h2]
    exact (draftStep_eq π σ secret (2, false) (false, true)).trans (by simp [a1]; rfl)
  have h4 : PolyKernel.loop w draftLearner (0, false) 4 =
      ((4, false), (false, decide ((π.invFun a1).val = if secret then 1 else 0))) := by
    change PolyKernel.interact w draftLearner (PolyKernel.loop w draftLearner (0, false) 3) = _
    rw [h3]
    exact (draftStep_eq π σ secret _ (true, true)).trans (by
      cases decide ((π.invFun a1).val = if secret then 1 else 0) <;> simp <;> rfl)
  have h5 : (PolyKernel.loop w draftLearner (0, false) 5).1.2 =
      decide ((π.invFun (polyBitAct draftTwo
        (decide ((π.invFun a1).val = if secret then 1 else 0)))).val =
        if secret then 1 else 0) := by
    change (PolyKernel.interact w draftLearner
      (PolyKernel.loop w draftLearner (0, false) 4)).1.2 = _
    rw [h4]
    exact (congrArg (fun p : (ℕ × Bool) × (Bool × Bool) => p.1.2)
      (draftStep_eq π σ secret (4, false)
        (false, decide ((π.invFun a1).val = if secret then 1 else 0)))).trans (by simp)
  change (PolyKernel.loop w draftLearner (0, false) 5).1.2 = true
  rw [h5]
  rcases hCases with ⟨hv0, hv1⟩ | ⟨hv0, hv1⟩ <;> cases secret <;>
    simp [a0, a1] at hv0 hv1 ⊢ <;> simp [hv0, hv1]

theorem inhabited_draft :
    ∃ (spec : TrackBRungSpec Unit draftPolyInterface)
      (candidate : TrackBCandidate Unit draftPolyInterface),
      TrackBRungStatement spec candidate := by
  let Within : PolyAgent draftPolyInterface → Prop :=
    fun agent => PolyCodecWithin agent 2 2 2
  have hConstWithin : Within draftConstPolyAgent :=
    ⟨Unit, unitExactCodec, by decide, by decide, by decide⟩
  have hLearnerWithin : Within draftLearner :=
    ⟨Unit, boolPairExactCodec, le_rfl, le_rfl, le_rfl⟩
  let publicSolvers : PolyPublicSolverClass draftPolyInterface Within :=
    { Params := Unit
      Admissible := fun _ => True
      nonempty := ⟨(), trivial⟩
      solver := fun _ => draftConstPolyAgent
      within := fun _ _ => hConstWithin }
  let constituents : PolyUncomposedConstituents draftPolyInterface :=
    { ConstituentId := Empty
      agent := fun e => nomatch e }
  let naiveWiring : PolySoundNaiveWiring draftPolyInterface Within :=
    { Params := Unit
      Admissible := fun _ => True
      nonempty := ⟨(), trivial⟩
      wired := fun _ => draftConstPolyAgent
      within := fun _ _ => hConstWithin }
  let spec : TrackBRungSpec Unit draftPolyInterface :=
    { scope := .monolithicTrackB
      task := polyTwoPhaseHitTask draftQuietPercept draftHitPercept
      Within := Within
      maxBytes := 2
      maxEncodeWork := 2
      maxDecodeWork := 2
      maxWorkPerStep := 1
      withinCodec := fun _ h => h
      cutoff := 2
      horizon := 6
      beforeHorizon := by decide
      requirePerceiving := false
      publicSolvers := publicSolvers
      constituents := constituents
      naiveWiring := naiveWiring }
  let candidate : TrackBCandidate Unit draftPolyInterface :=
    { seeded := ⟨fun _ => draftLearner⟩
      costSite := Unit
      codec := fun _ => boolPairExactCodec
      actCosted := fun _ mem percept => CostedWith.op () (draftLearner.act mem percept)
      actMatches := fun _ mem percept => CostedWith.op_val () (draftLearner.act mem percept)
      stepWork := fun _ κ => κ ()
      stepWithin := fun _ κ mem percept =>
        CostedWith.op_within () (draftLearner.act mem percept) κ }
  have hConstFree : PolyExperienceFree draftConstPolyAgent := ⟨id, fun _ _ => rfl⟩
  have hMeets : PolyDeterministicMeets spec.task candidate.seeded := by
    intro _ secret
    have hId := draftLearner_joint_solves
      (ActionPerm.id draftPolyInterface.maxActions.word.toNat)
      (PolyObsRelabel.id draftPolyInterface) secret
    have hL1 := loop_permutePolyWorld_id
      (relabelPolyWorld (PolyObsRelabel.id draftPolyInterface)
        (polyTwoPhaseWorld draftQuietPercept draftHitPercept secret))
      draftLearner (0, false) 5
    have hL2 := loop_relabelPolyWorld_id
      (polyTwoPhaseWorld draftQuietPercept draftHitPercept secret)
      draftLearner (0, false) 5
    change (PolyKernel.loop
      (permutePolyWorld (ActionPerm.id draftPolyInterface.maxActions.word.toNat)
        (relabelPolyWorld (PolyObsRelabel.id draftPolyInterface)
          (polyTwoPhaseWorld draftQuietPercept draftHitPercept secret)))
      draftLearner (0, false) 5).1.2 = true at hId
    rw [hL1, hL2] at hId
    exact hId
  refine ⟨spec, candidate,
    { frame2 :=
        { beforeHorizon := spec.beforeHorizon
          candidateMeets := hMeets
          candidateWithin := fun _ => hLearnerWithin
          beatsExperienceFree := fun rival free =>
            polyTwoPhaseHitTask_freezes_fails draftQuietPercept draftHitPercept rival
              (free.freezesOnClass (polyTwoPhaseClass draftQuietPercept draftHitPercept) 2)
          beatsReactive := fun rival react =>
            polyTwoPhaseHitTask_reactive_fails draftQuietPercept draftHitPercept rival react
          beatsRewardOnly := fun hFalse => Bool.noConfusion hFalse
          beatsStopsLearning := fun rival _ frozen =>
            polyTwoPhaseHitTask_freezes_fails draftQuietPercept draftHitPercept rival frozen
          beatsPublicSolver := fun _ _ =>
            polyTwoPhaseHitTask_freezes_fails draftQuietPercept draftHitPercept draftConstPolyAgent
              (hConstFree.freezesOnClass (polyTwoPhaseClass draftQuietPercept draftHitPercept) 2)
          constituentsNonempty := fun hNe => False.elim (hNe rfl)
          constituentsFail := fun hNe => False.elim (hNe rfl)
          naiveWiringFails := fun hNe => False.elim (hNe rfl)
          nonDecomposable := fun hNe => False.elim (hNe rfl)
          nonFactorized := fun hNe => False.elim (hNe rfl) }
      jointRelabelInvariant := fun secret π σ _ => draftLearner_joint_solves π σ secret
      codecWithin := fun _ => ⟨le_rfl, le_rfl, le_rfl⟩
      stepWorkWithin := fun _ => le_rfl }⟩

def perceivingPolyInterface : PolyInterface where
  maxActions := ⟨2, by decide⟩
  maxTokens := 1
  maxScalars := 0
  signalCount := 0

theorem perceivingHasTok : 1 ≤ perceivingPolyInterface.maxTokens := by decide

theorem perceivingTwoEq : perceivingPolyInterface.maxActions.word.toNat = 2 := by decide

theorem perceivingTwo : 2 ≤ perceivingPolyInterface.maxActions.word.toNat := by decide

def perceivingTok0 : Features.SensorWord := ⟨0, 0⟩

def perceivingTok1 : Features.SensorWord := ⟨0, 1⟩

theorem perceivingToks_ne : perceivingTok0 ≠ perceivingTok1 := by decide

def polyCueMatchClass : PolyWorldClass perceivingPolyInterface where
  Index := Bool × Bool
  world idx := polyCueMatchWorld perceivingHasTok perceivingTok0 perceivingTok1 idx.1 idx.2
  start _ := (0, false)

def polyCueMatchTask : PolyTask perceivingPolyInterface where
  family := polyCueMatchClass
  Goal idx tr :=
    (tr 3).1.2 = true ∧
    (tr 2).2.val = if (if idx.2 then idx.1 else !idx.1) then 1 else 0
  sameWorld first second hw _ trace holds := by
    rcases first with ⟨s1, q1⟩
    rcases second with ⟨s2, q2⟩
    have hStep : (polyCueMatchWorld perceivingHasTok perceivingTok0 perceivingTok1 s1 q1).step =
        (polyCueMatchWorld perceivingHasTok perceivingTok0 perceivingTok1 s2 q2).step :=
      eq_of_heq (polyWorld_step_heq hw)
    cases s1 <;> cases s2
    · cases q1 <;> cases q2
      · exact holds
      · exfalso
        have hEval := congrFun (congrFun hStep (2, false)) ⟨0, by decide⟩
        simp [polyCueMatchWorld] at hEval
      · exfalso
        have hEval := congrFun (congrFun hStep (2, false)) ⟨0, by decide⟩
        simp [polyCueMatchWorld] at hEval
      · exact holds
    · exfalso
      have hEval := congrFun (congrFun hStep (0, false)) ⟨0, by decide⟩
      simp [polyCueMatchWorld] at hEval
    · exfalso
      have hEval := congrFun (congrFun hStep (0, false)) ⟨0, by decide⟩
      simp [polyCueMatchWorld] at hEval
    · cases q1 <;> cases q2
      · exact holds
      · exfalso
        have hEval := congrFun (congrFun hStep (2, false)) ⟨0, by decide⟩
        simp [polyCueMatchWorld] at hEval
      · exfalso
        have hEval := congrFun (congrFun hStep (2, false)) ⟨0, by decide⟩
        simp [polyCueMatchWorld] at hEval
      · exact holds

theorem polyCueMatchTask_freezes_fails (rival : PolyAgent perceivingPolyInterface)
    (frozen : PolyFreezesOnClass polyCueMatchClass rival 1) :
    PolyDeterministicFails polyCueMatchTask rival := by
  by_contra hAll
  let wF := polyCueMatchWorld perceivingHasTok perceivingTok0 perceivingTok1 false true
  let wT := polyCueMatchWorld perceivingHasTok perceivingTok0 perceivingTok1 true true
  let s0F : wF.State := (0, false)
  let s0T : wT.State := (0, false)
  have hFalse : (PolyKernel.stateAt wF rival s0F 3).2 = true :=
    (Classical.byContradiction fun hNe => hAll ⟨(false, true), hNe⟩).1
  have hTrue : (PolyKernel.stateAt wT rival s0T 3).2 = true :=
    (Classical.byContradiction fun hNe => hAll ⟨(true, true), hNe⟩).1
  obtain ⟨advance, law⟩ := frozen (false, true)
  have hEq1 : PolyKernel.memoryAt wF rival s0F 1 = PolyKernel.memoryAt wT rival s0T 1 := rfl
  have lawT : ∀ (later : ℕ) (percept : PolyPercept perceivingPolyInterface),
      (rival.act (Kernel.advanced advance (PolyKernel.memoryAt wT rival s0T 1) later)
          percept).2 =
        advance (Kernel.advanced advance (PolyKernel.memoryAt wT rival s0T 1) later) := by
    rw [← hEq1]
    exact law
  have hm2F : PolyKernel.memoryAt wF rival s0F 2 =
      Kernel.advanced advance (PolyKernel.memoryAt wF rival s0F 1) 1 :=
    (PolyKernel.memoryAt_add wF rival s0F 1 1).trans (PolyFreezesFrom.memoryAt_eq law _ _ 1)
  have hm2T : PolyKernel.memoryAt wT rival s0T 2 =
      Kernel.advanced advance (PolyKernel.memoryAt wF rival s0F 1) 1 :=
    ((PolyKernel.memoryAt_add wT rival s0T 1 1).trans
      (PolyFreezesFrom.memoryAt_eq lawT _ _ 1)).trans (by rw [← hEq1])
  have hS2F : PolyKernel.stateAt wF rival s0F 2 = (2, false) := by
    change wF.step (1, decide ((PolyKernel.actionAt wF rival s0F 0).val = 0))
      (PolyKernel.actionAt wF rival s0F 1) = (2, false)
    rfl
  have hS2T : PolyKernel.stateAt wT rival s0T 2 = (2, false) := by
    change wT.step (1, decide ((PolyKernel.actionAt wT rival s0T 0).val = 1))
      (PolyKernel.actionAt wT rival s0T 1) = (2, false)
    rfl
  have hAct2 : PolyKernel.actionAt wF rival s0F 2 = PolyKernel.actionAt wT rival s0T 2 := by
    unfold PolyKernel.actionAt PolyKernel.perceptAt
    rw [hS2F, hS2T, hm2F, hm2T]
    rfl
  have hStepF : (PolyKernel.stateAt wF rival s0F 3).2 =
      decide ((PolyKernel.actionAt wF rival s0F 2).val = 0) := by
    change (wF.step (PolyKernel.stateAt wF rival s0F 2)
      (PolyKernel.actionAt wF rival s0F 2)).2 = _
    rw [hS2F]
    rfl
  have hStepT : (PolyKernel.stateAt wT rival s0T 3).2 =
      decide ((PolyKernel.actionAt wT rival s0T 2).val = 1) := by
    change (wT.step (PolyKernel.stateAt wT rival s0T 2)
      (PolyKernel.actionAt wT rival s0T 2)).2 = _
    rw [hS2T]
    rfl
  rw [hStepF] at hFalse
  rw [hStepT, ← hAct2] at hTrue
  have h0 : (PolyKernel.actionAt wF rival s0F 2).val = 0 := of_decide_eq_true hFalse
  have h1 : (PolyKernel.actionAt wF rival s0F 2).val = 1 := of_decide_eq_true hTrue
  omega

theorem polyCueMatchTask_reactive_fails (rival : PolyAgent perceivingPolyInterface)
    (react : PolyReactive rival) :
    PolyDeterministicFails polyCueMatchTask rival := by
  obtain ⟨rule, hRule⟩ := react
  by_contra hAll
  let wF := polyCueMatchWorld perceivingHasTok perceivingTok0 perceivingTok1 false true
  let wT := polyCueMatchWorld perceivingHasTok perceivingTok0 perceivingTok1 true true
  let s0F : wF.State := (0, false)
  let s0T : wT.State := (0, false)
  have hFalse : (PolyKernel.stateAt wF rival s0F 3).2 = true :=
    (Classical.byContradiction fun hNe => hAll ⟨(false, true), hNe⟩).1
  have hTrue : (PolyKernel.stateAt wT rival s0T 3).2 = true :=
    (Classical.byContradiction fun hNe => hAll ⟨(true, true), hNe⟩).1
  have hS2F : PolyKernel.stateAt wF rival s0F 2 = (2, false) := by
    change wF.step (1, decide ((PolyKernel.actionAt wF rival s0F 0).val = 0))
      (PolyKernel.actionAt wF rival s0F 1) = (2, false)
    rfl
  have hS2T : PolyKernel.stateAt wT rival s0T 2 = (2, false) := by
    change wT.step (1, decide ((PolyKernel.actionAt wT rival s0T 0).val = 1))
      (PolyKernel.actionAt wT rival s0T 1) = (2, false)
    rfl
  let p2 := mkTokenPercept perceivingHasTok perceivingTok0 .zero
  have hActF : PolyKernel.actionAt wF rival s0F 2 = rule p2 := by
    unfold PolyKernel.actionAt PolyKernel.perceptAt
    rw [hS2F]
    exact hRule _ p2
  have hActT : PolyKernel.actionAt wT rival s0T 2 = rule p2 := by
    unfold PolyKernel.actionAt PolyKernel.perceptAt
    rw [hS2T]
    exact hRule _ p2
  have hStepF : (PolyKernel.stateAt wF rival s0F 3).2 = decide ((rule p2).val = 0) := by
    change (wF.step (PolyKernel.stateAt wF rival s0F 2)
      (PolyKernel.actionAt wF rival s0F 2)).2 = _
    rw [hS2F, hActF]
    rfl
  have hStepT : (PolyKernel.stateAt wT rival s0T 3).2 = decide ((rule p2).val = 1) := by
    change (wT.step (PolyKernel.stateAt wT rival s0T 2)
      (PolyKernel.actionAt wT rival s0T 2)).2 = _
    rw [hS2T, hActT]
    rfl
  rw [hStepF] at hFalse
  rw [hStepT] at hTrue
  have h0 : (rule p2).val = 0 := of_decide_eq_true hFalse
  have h1 : (rule p2).val = 1 := of_decide_eq_true hTrue
  omega

theorem polyCueMatchTask_rewardOnly_fails (rival : PolyAgent perceivingPolyInterface)
    (blind : PolyRunsAsRewardOnly polyCueMatchClass rival) :
    PolyDeterministicFails polyCueMatchTask rival := by
  obtain ⟨shadow, hDriven, hStates⟩ := blind
  have hSep := (polyCueMatchLearner_perceiving_obsRelabelInvariant perceivingTwo
    perceivingHasTok perceivingTok0 perceivingTok1 perceivingToks_ne).2.2 shadow
    (fun first second t hAgree => hDriven first second t fun k hk =>
      ⟨(hAgree k hk).1, (hAgree k hk).2.1⟩)
  obtain ⟨q, hShadowFail⟩ := hSep
  refine ⟨(false, q), fun hMet => ?_⟩
  have hEq := hStates (false, q) 3
  exact hShadowFail (hEq ▸ hMet.1)

def cueMatchMemExactCodec : ExactCodec (Fin 3 × Bool × Option Features.SensorWord) Unit where
  format := (Format.fin 1 3).pair (Format.bool.pair sensorWordFormat.option)
  exact := Format.pair_exact (Format.fin_exact 1 3 (by decide))
    (Format.pair_exact Format.bool_exact (Format.option_exact sensorWordFormat_exact))
  budget :=
    { maxBytes := 19
      encodeWorkBound := 3
      decodeWorkBound := 3
      memoryBoundBytes := 19 }
  encodedBounded mem := by
    rcases mem with ⟨phase, good, seen⟩
    have hFinLen : ((Format.fin 1 3).encode phase).length = 1 := by
      simp [Format.fin, Format.filterMap, Codec.format, wordCodec, encodeNat_length]
    have hBoolLen : (Format.bool.encode good).length = 1 := by
      cases good <;> rfl
    have hOptLen : (sensorWordFormat.option.encode seen).length ≤ 17 := by
      cases seen with
      | none => decide
      | some w =>
        simp [Format.option, sensorWordFormat_length]
    simp only [Format.pair, List.length_append, hFinLen, hBoolLen]
    omega
  encodeCosted mem :=
    CostedWith.charge () (CostedWith.charge ()
      (CostedWith.op ()
        (((Format.fin 1 3).pair (Format.bool.pair sensorWordFormat.option)).encode mem)))
  decodeCosted bytes :=
    CostedWith.charge () (CostedWith.charge ()
      (CostedWith.op ()
        (((Format.fin 1 3).pair (Format.bool.pair sensorWordFormat.option)).decode bytes)))
  encodeMatches _ :=
    (CostedWith.charge_val () _).trans
      ((CostedWith.charge_val () _).trans (CostedWith.op_val () _))
  decodeMatches _ :=
    (CostedWith.charge_val () _).trans
      ((CostedWith.charge_val () _).trans (CostedWith.op_val () _))
  encodeWork κ := κ () + (κ () + κ ())
  decodeWork κ := κ () + (κ () + κ ())
  encodeWithin κ mem :=
    CostedWith.charge_within (CostedWith.charge_within (CostedWith.op_within () _ κ))
  decodeWithin κ bytes :=
    CostedWith.charge_within (CostedWith.charge_within (CostedWith.op_within () _ κ))
  encodeUnitBound := by decide
  decodeUnitBound := by decide

def perceivingConstAgent0 : PolyAgent perceivingPolyInterface where
  Memory := Unit
  initial := ()
  act _ percept := (chooseLegal percept.available ⟨0, by decide⟩, ())
  legal _ percept := chooseLegal_allowed percept.available _

def perceivingOneShotFlipAgent : PolyAgent perceivingPolyInterface where
  Memory := Bool
  initial := true
  act mem percept :=
    (chooseLegal percept.available (if mem then ⟨1, by decide⟩ else ⟨0, by decide⟩), false)
  legal _ percept := chooseLegal_allowed percept.available _

def perceivingConstituents : PolyUncomposedConstituents perceivingPolyInterface where
  ConstituentId := Bool
  agent b := if b then perceivingOneShotFlipAgent else perceivingConstAgent0

private theorem perceivingConstituents_experienceFree
    (c : perceivingConstituents.ConstituentId) :
    PolyExperienceFree (perceivingConstituents.agent c) := by
  cases c
  · exact ⟨id, fun _ _ => rfl⟩
  · exact ⟨fun _ => false, fun _ _ => rfl⟩

private theorem perceivingConstituents_fail_trueTrue
    (c : perceivingConstituents.ConstituentId) :
    ¬ polyCueMatchTask.Goal (true, true)
      (polyTraceOf (polyCueMatchClass.world (true, true)) (perceivingConstituents.agent c)
        (polyCueMatchClass.start (true, true))) := by
  cases c
  · intro hMet
    have hState : (PolyKernel.stateAt (polyCueMatchClass.world (true, true))
        perceivingConstAgent0 (0, false) 3).2 = true := hMet.1
    simp [polyCueMatchClass, polyCueMatchWorld, mkTokenPercept, PolyKernel.stateAt,
      PolyKernel.loop, PolyKernel.interact, perceivingConstAgent0, chooseLegal_all] at hState
  · intro hMet
    have hState : (PolyKernel.stateAt (polyCueMatchClass.world (true, true))
        perceivingOneShotFlipAgent (0, false) 3).2 = true := hMet.1
    simp [polyCueMatchClass, polyCueMatchWorld, mkTokenPercept, PolyKernel.stateAt,
      PolyKernel.loop, PolyKernel.interact, perceivingOneShotFlipAgent, chooseLegal_all] at hState

private theorem perceivingConstituents_traces_ne :
    polyTraceOf (polyCueMatchClass.world (true, true)) (perceivingConstituents.agent false)
        (polyCueMatchClass.start (true, true)) ≠
      polyTraceOf (polyCueMatchClass.world (true, true)) (perceivingConstituents.agent true)
        (polyCueMatchClass.start (true, true)) := by
  intro hEq
  have hVal := congrArg (fun tr => (tr 0).2.val) hEq
  simp [perceivingConstituents, polyCueMatchClass, polyCueMatchWorld, mkTokenPercept,
    polyTraceOf, PolyKernel.actionAt, PolyKernel.memoryAt, PolyKernel.perceptAt,
    PolyKernel.stateAt, PolyKernel.loop, perceivingConstAgent0, perceivingOneShotFlipAgent,
    chooseLegal_all] at hVal

theorem inhabited_compositional_perceiving_draft :
    ∃ (spec : TrackBRungSpec Unit perceivingPolyInterface)
      (candidate : TrackBCandidate Unit perceivingPolyInterface)
      (idx : spec.task.family.Index)
      (c₀ c₁ : spec.constituents.ConstituentId),
      spec.scope = .compositional ∧
      spec.requirePerceiving = true ∧
      TrackBRungStatement spec candidate ∧
      polyTraceOf (spec.task.family.world idx) (spec.constituents.agent c₀)
          (spec.task.family.start idx) ≠
        polyTraceOf (spec.task.family.world idx) (spec.constituents.agent c₁)
          (spec.task.family.start idx) := by
  let Within : PolyAgent perceivingPolyInterface → Prop :=
    fun agent => PolyCodecWithin agent 19 3 3
  have hConstWithin : Within perceivingConstAgent0 :=
    ⟨Unit, unitExactCodec, by decide, by decide, by decide⟩
  have hLearnerWithin : Within (polyCueMatchLearner perceivingTwo) :=
    ⟨Unit, cueMatchMemExactCodec, le_rfl, le_rfl, le_rfl⟩
  let publicSolvers : PolyPublicSolverClass perceivingPolyInterface Within :=
    { Params := Unit
      Admissible := fun _ => True
      nonempty := ⟨(), trivial⟩
      solver := fun _ => perceivingConstAgent0
      within := fun _ _ => hConstWithin }
  let naiveWiring : PolySoundNaiveWiring perceivingPolyInterface Within :=
    { Params := Unit
      Admissible := fun _ => True
      nonempty := ⟨(), trivial⟩
      wired := fun _ => perceivingConstAgent0
      within := fun _ _ => hConstWithin }
  let spec : TrackBRungSpec Unit perceivingPolyInterface :=
    { scope := .compositional
      task := polyCueMatchTask
      Within := Within
      maxBytes := 19
      maxEncodeWork := 3
      maxDecodeWork := 3
      maxWorkPerStep := 2
      withinCodec := fun _ h => h
      cutoff := 1
      horizon := 4
      beforeHorizon := by decide
      requirePerceiving := true
      publicSolvers := publicSolvers
      constituents := perceivingConstituents
      naiveWiring := naiveWiring }
  let learner := polyCueMatchLearner perceivingTwo
  let candidate : TrackBCandidate Unit perceivingPolyInterface :=
    { seeded := ⟨fun _ => learner⟩
      costSite := Unit
      codec := fun _ => cueMatchMemExactCodec
      actCosted := fun _ mem percept =>
        CostedWith.charge () (CostedWith.op () (learner.act mem percept))
      actMatches := fun _ mem percept =>
        (CostedWith.charge_val () _).trans (CostedWith.op_val () (learner.act mem percept))
      stepWork := fun _ κ => κ () + κ ()
      stepWithin := fun _ κ mem percept =>
        CostedWith.charge_within (CostedWith.op_within () (learner.act mem percept) κ) }
  have hJoint : ∀ index : spec.task.family.Index,
      PolyJointRelabelTraceInvariant (spec.task.family.world index) (spec.task.family.start index)
        (spec.task.Goal index) candidate.seeded.agent := by
    intro ⟨secret, queryIsFirst⟩ π σ _
    exact polyCueMatchLearner_joint_solves perceivingTwoEq perceivingHasTok
      perceivingTok0 perceivingTok1 perceivingToks_ne secret queryIsFirst π σ
  have hMeets : PolyDeterministicMeets spec.task candidate.seeded := by
    intro _ ⟨secret, queryIsFirst⟩
    have hRel := polyCueMatchLearner_relabel_solves perceivingTwo perceivingHasTok
      perceivingTok0 perceivingTok1 perceivingToks_ne secret queryIsFirst
      (PolyObsRelabel.id perceivingPolyInterface)
    have hL := loop_relabelPolyWorld_id
      (polyCueMatchWorld perceivingHasTok perceivingTok0 perceivingTok1 secret queryIsFirst)
      learner (0, false) 3
    have hA := actionAt_relabelPolyWorld_id
      (polyCueMatchWorld perceivingHasTok perceivingTok0 perceivingTok1 secret queryIsFirst)
      learner (0, false) 2
    constructor
    · have hS := hRel.1
      change (PolyKernel.loop (relabelPolyWorld (PolyObsRelabel.id perceivingPolyInterface)
        (polyCueMatchWorld perceivingHasTok perceivingTok0 perceivingTok1 secret queryIsFirst))
        learner (0, false) 3).1.2 = true at hS
      rw [hL] at hS
      exact hS
    · have hAct := hRel.2
      rw [hA] at hAct
      exact hAct
  refine ⟨spec, candidate, (true, true), false, true, rfl, rfl,
    { frame2 :=
        { beforeHorizon := spec.beforeHorizon
          candidateMeets := hMeets
          candidateWithin := fun _ => hLearnerWithin
          beatsExperienceFree := fun rival free =>
            polyCueMatchTask_freezes_fails rival (free.freezesOnClass polyCueMatchClass 1)
          beatsReactive := fun rival react =>
            polyCueMatchTask_reactive_fails rival react
          beatsRewardOnly := fun _ rival blind =>
            polyCueMatchTask_rewardOnly_fails rival blind
          beatsStopsLearning := fun rival _ frozen =>
            polyCueMatchTask_freezes_fails rival frozen
          beatsPublicSolver := fun _ _ =>
            ⟨(true, true), perceivingConstituents_fail_trueTrue false⟩
          constituentsNonempty := fun _ => ⟨false⟩
          constituentsFail := fun _ c =>
            ⟨(true, true), perceivingConstituents_fail_trueTrue c⟩
          naiveWiringFails := fun _ _ _ =>
            ⟨(true, true), perceivingConstituents_fail_trueTrue false⟩
          nonDecomposable := fun _ ⟨cover, hCover⟩ =>
            perceivingConstituents_fail_trueTrue (cover (true, true)) (hCover (true, true))
          nonFactorized := fun _ ⟨split⟩ => by
            have hFree : PolyExperienceFree split.parallelProduct :=
              split.parallelProduct_experienceFree fun j =>
                perceivingConstituents_experienceFree (split.member j)
            obtain ⟨idx, hFail⟩ := polyCueMatchTask_freezes_fails split.parallelProduct
              (hFree.freezesOnClass polyCueMatchClass 1)
            exact hFail (split.parallelProduct_meets idx) }
      jointRelabelInvariant := hJoint
      codecWithin := fun _ => ⟨le_rfl, le_rfl, le_rfl⟩
      stepWorkWithin := fun _ => le_rfl },
    perceivingConstituents_traces_ne⟩

end AcornVerif.Targets.TrackBRung
