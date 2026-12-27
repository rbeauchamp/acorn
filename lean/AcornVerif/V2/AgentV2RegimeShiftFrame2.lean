module

public import AcornVerif.V2.AgentV2RegimeShiftFrame2Worlds
public import AcornVerif.V2.CsluRegimeShiftPart2
public import AcornVerif.V2.CsluRegimeShiftPart5b
public import AcornVerif.V2.CsluRegimeShiftPart6b

@[expose] public section

namespace AcornVerif.V2.AgentV2RegimeShiftFrame2

open Acorn Acorn.Poly Acorn.Checkpoint Acorn.Wire
open Acorn.R2A2Cap Acorn.Cslu Acorn.V2.Agent
open AcornVerif.CurrentArithmetic AcornVerif.CurrentOrder
open AcornVerif.PolyKernel AcornVerif.Comparators AcornVerif.Frame2 AcornVerif.NonInterference
open AcornVerif.Targets.TrackBRung
open AcornVerif.V2.AgentV2Core AcornVerif.V2.AgentV2Frame2 AcornVerif.V2.AgentV2Frame2Bridge
open AcornVerif.V2.AgentV2RegimeShiftFrame2Worlds
open AcornVerif.V2.CsluBridge AcornVerif.V2.CsluZeroObs AcornVerif.V2.CsluRegimeShift
open AcornVerif.Intent.Decisions AcornVerif.Intent.Frame2.Linkage
open AcornVerif.Intent.Frame2Implementation

private theorem v2_actionAt_eq_cslu_bin
    (world : PolyWorld binaryProbeInterface) (seed : UInt64) (s0 : world.State)
    (t : Nat) (ht : t < Acorn.Or3.or3MinEvalSeen) :
    PolyKernel.actionAt world (wireFactoryPolyAgent v2WireFactory binaryProbeWireInterface seed)
        s0 t =
      PolyKernel.actionAt world
        (wireFactoryPolyAgent Acorn.Cslu.csluWireFactory binaryProbeWireInterface seed) s0 t :=
  v2WireFactory_actionAt_eq_cslu_lt16 binaryProbeWireInterface world seed s0 t ht

theorem v2WireFactory_regimeShift_joint_solves (seed : UInt64)
    (hNoExp : seedExploresAt2Or7 csluSeedToRng seed = false)
    (idx : Fin 2 × Fin 2)
    (π : ActionPerm binaryProbeInterface.maxActions.word.toNat)
    (σ : PolyObsRelabel binaryProbeInterface) :
    let w := permutePolyWorld π (relabelPolyWorld σ (regimeShiftProbeWorld idx))
    (π.invFun (PolyKernel.actionAt w
      (wireFactoryPolyAgent v2WireFactory binaryProbeWireInterface seed)
      regimeShiftStart 2)).val = idx.1.val ∧
    (π.invFun (PolyKernel.actionAt w
      (wireFactoryPolyAgent v2WireFactory binaryProbeWireInterface seed)
      regimeShiftStart 7)).val = idx.2.val := by
  dsimp only
  let world : PolyWorld binaryProbeInterface :=
    permutePolyWorld π (relabelPolyWorld σ (regimeShiftProbeWorld idx))
  have hLift2 := v2_actionAt_eq_cslu_bin world seed regimeShiftStart 2 (by decide)
  have hLift7 := v2_actionAt_eq_cslu_bin world seed regimeShiftStart 7 (by decide)
  have hNo2 : seedExploresAt 2 csluSeedToRng seed = false := by
    unfold seedExploresAt2Or7 at hNoExp; exact (Bool.or_eq_false_iff.mp hNoExp).1
  have hNo7 : seedExploresAt 7 csluSeedToRng seed = false := by
    unfold seedExploresAt2Or7 at hNoExp; exact (Bool.or_eq_false_iff.mp hNoExp).2
  let ag : PolyAgent binaryProbeInterface :=
    wireFactoryPolyAgent Acorn.Cslu.csluWireFactory binaryProbeWireInterface seed
  have hActEq : ∀ m p, ag.act m p = Acorn.Cslu.csluWireFactory.step binaryProbeWireInterface m p :=
    wireFactoryPolyAgent_act_eq Acorn.Cslu.csluWireFactory binaryProbeWireInterface seed
      (Acorn.Cslu.csluWireFactory_legal binaryProbeWireInterface)
  let p0 := csluRegimeShiftPercept (ActionMask.all binaryProbeInterface.maxActions) Binary32.zero
  let s0 := Acorn.Cslu.csluWireFactory.init binaryProbeWireInterface seed
  let r1 := Acorn.Cslu.csluWireFactory.step binaryProbeWireInterface s0 p0
  let a0 : Fin 2 := r1.1
  let hit1 : Bool := decide ((π.invFun a0).val = idx.1.val)
  let rew1 : Binary32 := if hit1 then Binary32.one else Binary32.one.negate
  let p1 := csluRegimeShiftPercept (singletonMask2 (otherFin2 a0)) rew1
  let r2 := Acorn.Cslu.csluWireFactory.step binaryProbeWireInterface r1.2 p1
  let r3 := Acorn.Cslu.csluWireFactory.step binaryProbeWireInterface r2.2 p0
  obtain ⟨hAct1, hAct2, pr3, hSt3⟩ := cslu_rs_step_0_to_3 seed hNo2 hit1
  let a2 : Fin 2 := if hit1 then a0 else otherFin2 a0
  have hAct2Val : (π.invFun a2).val = idx.1.val := by
    dsimp only [a2]; cases hH : hit1
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hNe : (π.invFun a0).val ≠ idx.1.val := of_decide_eq_false hH
      have hInvNe : (π.invFun (otherFin2 a0)).val ≠ (π.invFun a0).val := fun hV =>
        otherFin2_ne a0 (by
          have hF : π.invFun (otherFin2 a0) = π.invFun a0 := Fin.ext hV
          exact (π.right_inv (otherFin2 a0)).symm.trans
            (Eq.trans (congrArg π.toFun hF) (π.right_inv a0)))
      exact fin2_eq_of_ne_both hInvNe hNe
    · simp only [↓reduceIte]; exact of_decide_eq_true hH
  have hA2Inv : π.invFun a2 = idx.1 := Fin.ext hAct2Val
  have hPiA2 : π.toFun idx.1 = a2 := (congrArg π.toFun hA2Inv).symm.trans (π.right_inv a2)
  have hL0 : PolyKernel.loop world ag regimeShiftStart 0 = (regimeShiftStart, s0) := rfl
  have hS0 := loop_step_eq world ag regimeShiftStart 0 regimeShiftStart s0 hL0 p0
    (permute_relabel_rs_all π σ Binary32.zero)
  have hL1 : PolyKernel.loop world ag regimeShiftStart 1 =
      ((1, π.invFun a0, ⟨0, by decide⟩), r1.2) := by rw [hS0.2.2, hActEq s0 p0]; rfl
  have hP1 : world.percept (1, π.invFun a0, ⟨0, by decide⟩) = p1 := by
    let a0Inv : Fin 2 := π.invFun a0
    change permutePolyPercept π (relabelPolyPercept σ
      (csluRegimeShiftPercept (singletonMask2 (otherFin2 a0Inv))
        (if a0Inv = idx.1 then Binary32.one else Binary32.one.negate))) = p1
    rw [permute_relabel_rs_singleton, perm_otherFin2 π a0]
    apply congrArg (csluRegimeShiftPercept (singletonMask2 (otherFin2 a0)))
    dsimp only [rew1, hit1, a0Inv]
    by_cases hV : (π.invFun a0).val = idx.1.val
    · have hE : a0Inv = idx.1 := Fin.ext hV
      simp only [hV, decide_true, ↓reduceIte]; exact ite_eq_left hE
    · have hE : a0Inv ≠ idx.1 := fun h => hV (congrArg Fin.val h)
      simp only [hV, decide_false, Bool.false_eq_true, ↓reduceIte]; exact ite_eq_right hE
  have hS1 := loop_step_eq world ag regimeShiftStart 1 _ r1.2 hL1 p1 hP1
  have hL2 : PolyKernel.loop world ag regimeShiftStart 2 =
      ((2, π.invFun a0, ⟨0, by decide⟩), r2.2) := by rw [hS1.2.2, hActEq r1.2 p1]; rfl
  have hS2 := loop_step_eq world ag regimeShiftStart 2 _ r2.2 hL2 p0
    (permute_relabel_rs_all π σ Binary32.zero)
  have hAct2Loop : PolyKernel.actionAt world ag regimeShiftStart 2 = a2 :=
    hS2.2.1.trans (by rw [hActEq r2.2 p0]; exact hAct2)
  have hL3 : PolyKernel.loop world ag regimeShiftStart 3 =
      ((3, π.invFun a0, idx.1), r3.2) := by
    rw [hS2.2.2, hActEq r2.2 p0]
    change ((3, π.invFun a0, π.invFun r3.1), r3.2) = ((3, π.invFun a0, idx.1), r3.2)
    rw [hAct2, hA2Inv]
    rfl
  let same : Bool := decide (idx.1.val = idx.2.val)
  let rew3 : Binary32 := if same then Binary32.one else Binary32.one.negate
  let p3 := csluRegimeShiftPercept (singletonMask2 a2) rew3
  let p5 := csluRegimeShiftPercept (singletonMask2 a2) Binary32.zero
  let r4 := Acorn.Cslu.csluWireFactory.step binaryProbeWireInterface r3.2 p3
  let r5 := Acorn.Cslu.csluWireFactory.step binaryProbeWireInterface r4.2 p3
  let r6 := Acorn.Cslu.csluWireFactory.step binaryProbeWireInterface r5.2 p5
  obtain ⟨hAct4, hAct5, hAct6, pr6, hSt6⟩ := cslu_rs_step_3_to_6 hSt3 same
  obtain ⟨hAct7Pad, hAct7⟩ := cslu_rs_step6_pad_and_step7_select hSt6 hNo7
  have hP34 : ∀ t : Nat, t = 3 ∨ t = 4 →
      world.percept (t, π.invFun a0, idx.1) = p3 := fun t ht => by
    have hPer : world.percept (t, π.invFun a0, idx.1) =
        permutePolyPercept π (relabelPolyPercept σ
          (csluRegimeShiftPercept (singletonMask2 idx.1)
            (if idx.1 = idx.2 then Binary32.one else Binary32.one.negate))) := by
      rcases ht with rfl | rfl <;> rfl
    rw [hPer, permute_relabel_rs_singleton, hPiA2]
    apply congrArg (csluRegimeShiftPercept (singletonMask2 a2))
    dsimp only [rew3, same]
    by_cases hV : idx.1.val = idx.2.val
    · have hE : idx.1 = idx.2 := Fin.ext hV; simp only [hE, decide_true, ↓reduceIte]
    · have hE : idx.1 ≠ idx.2 := fun h => hV (congrArg Fin.val h)
      simp only [hE, hV, decide_false, Bool.false_eq_true, ↓reduceIte]
  have hP56 : ∀ t : Nat, t = 5 ∨ t = 6 →
      world.percept (t, π.invFun a0, idx.1) = p5 := fun t ht => by
    have hPer : world.percept (t, π.invFun a0, idx.1) =
        permutePolyPercept π (relabelPolyPercept σ
          (csluRegimeShiftPercept (singletonMask2 idx.1) Binary32.zero)) := by
      rcases ht with rfl | rfl <;> rfl
    rw [hPer, permute_relabel_rs_singleton, hPiA2]
  have hS3 := loop_step_eq world ag regimeShiftStart 3 _ r3.2 hL3 p3 (hP34 3 (Or.inl rfl))
  have hL4 : PolyKernel.loop world ag regimeShiftStart 4 = ((4, π.invFun a0, idx.1), r4.2) := by
    rw [hS3.2.2, hActEq r3.2 p3]; rfl
  have hS4 := loop_step_eq world ag regimeShiftStart 4 _ r4.2 hL4 p3 (hP34 4 (Or.inr rfl))
  have hL5 : PolyKernel.loop world ag regimeShiftStart 5 = ((5, π.invFun a0, idx.1), r5.2) := by
    rw [hS4.2.2, hActEq r4.2 p3]; rfl
  have hS5 := loop_step_eq world ag regimeShiftStart 5 _ r5.2 hL5 p5 (hP56 5 (Or.inl rfl))
  have hL6 : PolyKernel.loop world ag regimeShiftStart 6 = ((6, π.invFun a0, idx.1), r6.2) := by
    rw [hS5.2.2, hActEq r5.2 p5]; rfl
  have hS6 := loop_step_eq world ag regimeShiftStart 6 _ r6.2 hL6 p5 (hP56 6 (Or.inr rfl))
  set r7 := Acorn.Cslu.csluWireFactory.step binaryProbeWireInterface r6.2 p5
  have hL7 : PolyKernel.loop world ag regimeShiftStart 7 = ((7, π.invFun a0, idx.1), r7.2) := by
    rw [hS6.2.2, hActEq r6.2 p5]; rfl
  have hS7 := loop_step_eq world ag regimeShiftStart 7 _ r7.2 hL7 p0
    (permute_relabel_rs_all π σ Binary32.zero)
  let target7 : Fin 2 := if hit1 == same then a0 else otherFin2 a0
  have hAct7Loop : PolyKernel.actionAt world ag regimeShiftStart 7 = target7 :=
    hS7.2.1.trans (by rw [hActEq r7.2 p0]; exact hAct7)
  have hAct7Val : (π.invFun target7).val = idx.2.val := by
    dsimp only [target7]
    cases hHit : hit1 <;> cases hSame : same
    · simp only [beq_self_eq_true, ↓reduceIte]
      exact fin2_eq_of_ne_both (of_decide_eq_false hHit) (of_decide_eq_false hSame)
    · simp only [Bool.false_eq_true, beq_iff_eq, ↓reduceIte]
      have hNe1 : (π.invFun a0).val ≠ idx.1.val := of_decide_eq_false hHit
      have hEq2 : idx.1.val = idx.2.val := of_decide_eq_true hSame
      have hInvNe : (π.invFun (otherFin2 a0)).val ≠ (π.invFun a0).val := fun hV =>
        otherFin2_ne a0 (by
          have hF : π.invFun (otherFin2 a0) = π.invFun a0 := Fin.ext hV
          exact (π.right_inv (otherFin2 a0)).symm.trans
            (Eq.trans (congrArg π.toFun hF) (π.right_inv a0)))
      rw [← hEq2]; exact fin2_eq_of_ne_both hInvNe hNe1
    · simp only [Bool.true_eq_false, beq_iff_eq, ↓reduceIte]
      have hEq1 : (π.invFun a0).val = idx.1.val := of_decide_eq_true hHit
      have hNe2 : idx.1.val ≠ idx.2.val := of_decide_eq_false hSame
      have hInvNe : (π.invFun (otherFin2 a0)).val ≠ (π.invFun a0).val := fun hV =>
        otherFin2_ne a0 (by
          have hF : π.invFun (otherFin2 a0) = π.invFun a0 := Fin.ext hV
          exact (π.right_inv (otherFin2 a0)).symm.trans
            (Eq.trans (congrArg π.toFun hF) (π.right_inv a0)))
      rw [hEq1] at hInvNe; exact fin2_eq_of_ne_both hInvNe hNe2
    · simp only [beq_self_eq_true, ↓reduceIte]
      exact (of_decide_eq_true hHit).trans (of_decide_eq_true hSame)
  exact ⟨(congrArg (fun a => (π.invFun a).val) (hLift2.trans hAct2Loop)).trans hAct2Val,
         (congrArg (fun a => (π.invFun a).val) (hLift7.trans hAct7Loop)).trans hAct7Val⟩

private def regimeShiftDetSpec : TrackBRungSpec Unit binaryProbeInterface where
  scope := .monolithicTrackB
  task := regimeShiftProbeTask
  maxBytes := v2WireProbeEnvelope.maxBytes
  maxEncodeWork := v2WireProbeEnvelope.maxEncodeWork
  maxDecodeWork := v2WireProbeEnvelope.maxDecodeWork
  maxMemoryBytes := v2WireProbeEnvelope.maxMemoryBytes
  maxWorkPerStep := v2WireProbeEnvelope.maxWorkPerStep
  cutoff := 3
  freezeWindow := 2
  cutoffPos := by decide
  beforeHorizon := by decide
  requirePerceiving := false
  publicSolvers := binaryProbePublicSolvers _ _ _ _
    (Nat.le_max_left _ _) (Nat.le_max_left _ _) (Nat.le_max_left _ _) (Nat.le_max_left _ _)
  constituents := binaryProbeEmptyConstituents
  naiveWiring := binaryProbeTrivialWiring _ _ _ _
    (Nat.le_max_left _ _) (Nat.le_max_left _ _) (Nat.le_max_left _ _) (Nat.le_max_left _ _)

private def regimeShiftHighProbSpec : TrackBHighProbSpec UInt64 binaryProbeInterface where
  scope := .monolithicTrackB
  family := regimeShiftProbeClass
  spec := PolyHighProbSpec.ofPolyTask regimeShiftProbeTask defaultProbeSeedDist (1 / 4)
    q_0_lt_quarter (by norm_num)
  maxBytes := v2WireProbeEnvelope.maxBytes
  maxEncodeWork := v2WireProbeEnvelope.maxEncodeWork
  maxDecodeWork := v2WireProbeEnvelope.maxDecodeWork
  maxMemoryBytes := v2WireProbeEnvelope.maxMemoryBytes
  maxWorkPerStep := v2WireProbeEnvelope.maxWorkPerStep
  cutoff := 3
  freezeWindow := 2
  cutoffPos := by decide
  beforeHorizon := by decide
  requirePerceiving := false
  publicSolvers := binaryProbePublicSolvers _ _ _ _
    (Nat.le_max_left _ _) (Nat.le_max_left _ _) (Nat.le_max_left _ _) (Nat.le_max_left _ _)
  constituents := binaryProbeEmptyConstituents
  naiveWiring := binaryProbeTrivialWiring _ _ _ _
    (Nat.le_max_left _ _) (Nat.le_max_left _ _) (Nat.le_max_left _ _) (Nat.le_max_left _ _)

private def regimeShiftRegretSpec : TrackBExpectedRegretSpec UInt64 binaryProbeInterface where
  scope := .monolithicTrackB
  family := regimeShiftProbeClass
  spec := regimeShiftProbeExpectedRegretSpec defaultProbeSeedDist (1 / 4)
  maxHorizon := 7
  maxBytes := v2WireProbeEnvelope.maxBytes
  maxEncodeWork := v2WireProbeEnvelope.maxEncodeWork
  maxDecodeWork := v2WireProbeEnvelope.maxDecodeWork
  maxMemoryBytes := v2WireProbeEnvelope.maxMemoryBytes
  maxWorkPerStep := v2WireProbeEnvelope.maxWorkPerStep
  cutoff := 3
  freezeWindow := 2
  cutoffPos := by decide
  beforeHorizon := by decide
  horizonActive := le_rfl
  requirePerceiving := false
  publicSolvers := binaryProbePublicSolvers _ _ _ _
    (Nat.le_max_left _ _) (Nat.le_max_left _ _) (Nat.le_max_left _ _) (Nat.le_max_left _ _)
  constituents := binaryProbeEmptyConstituents
  naiveWiring := binaryProbeTrivialWiring _ _ _ _
    (Nat.le_max_left _ _) (Nat.le_max_left _ _) (Nat.le_max_left _ _) (Nat.le_max_left _ _)

private def regimeShiftTrackBCandidate {Seed : Type} (seedOf : Seed → UInt64) :
    TrackBCandidate Seed binaryProbeInterface where
  seeded :=
    { agent := fun s => wireFactoryPolyAgent v2WireFactory binaryProbeWireInterface (seedOf s) }
  costSite := AgentSite
  codec _ := exactCodecOfBoundedSite AgentSite.visit (stateFormat_boundedExact probeCfg)
  actCosted _ := v2ProbeStepCosted
  actMatches _ := fun m p =>
    (v2ProbeStepCosted_matches m p).trans
      (wireFactoryPolyAgent_act_eq v2WireFactory binaryProbeWireInterface _
        (v2WireFactory_legal binaryProbeWireInterface) m p).symm
  stepWork _ := v2StepWork probeCfg
  stepWithin _ := v2ProbeStepCosted_within

private theorem v2WireRegimeShift_work_le_env :
    v2StepWork probeCfg (fun _ => 1) ≤ v2WireProbeEnvelope.maxWorkPerStep := by
  change v2StepWork probeCfg (fun _ => 1) ≤
    (v2WireFactory.envelope binaryProbeWireInterface).maxStepWorkUnits.toNat
  rw [v2Envelope_maxStepWorkUnits_eq]
  exact v2StepWork_unit_linear probeCfg

private theorem rs_actionAt_id (idx : Fin 2 × Fin 2) (seed : UInt64) (t : Nat) :
    PolyKernel.actionAt (regimeShiftProbeWorld idx)
      (wireFactoryPolyAgent v2WireFactory binaryProbeWireInterface seed) regimeShiftStart t =
      PolyKernel.actionAt
        (permutePolyWorld (ActionPerm.id binaryProbeInterface.maxActions.word.toNat)
          (relabelPolyWorld (PolyObsRelabel.id binaryProbeInterface) (regimeShiftProbeWorld idx)))
        (wireFactoryPolyAgent v2WireFactory binaryProbeWireInterface seed) regimeShiftStart t :=
  ((actionAt_permutePolyWorld_id
    (relabelPolyWorld (PolyObsRelabel.id binaryProbeInterface) (regimeShiftProbeWorld idx))
    (wireFactoryPolyAgent v2WireFactory binaryProbeWireInterface seed) regimeShiftStart t).trans
    (actionAt_relabelPolyWorld_id (regimeShiftProbeWorld idx)
      (wireFactoryPolyAgent v2WireFactory binaryProbeWireInterface seed) regimeShiftStart t)).symm

private theorem ite_zero_one_le_one (P : Prop) [Decidable P] :
    (if P then (0 : ℚ) else 1) ≤ 1 := by
  by_cases h : P
  · rw [ite_eq_left h]; norm_num
  · rw [ite_eq_right h]

private theorem frame2_det_transfer
    {I : AcornVerif.Intent.Frame2.Interface} {F : AcornVerif.Intent.Frame2.WorldClass I}
    {C : AcornVerif.Intent.Frame2.Constituents I}
    {Seed : Type} {hor cut fw : Nat}
    {goal : (i : F.Index) → (Nat → (F.world i).State × I.Act) → Prop}
    {env : AcornVerif.Intent.Frame2.ResourceEnvelope}
    {ps : AcornVerif.Intent.Frame2.PublicSolvers I}
    {nw : AcornVerif.Intent.Frame2.NaiveWiring I C}
    {ag : Seed → AcornVerif.Intent.Frame2.Agent I}
    {sw₁ sw₂ : (s : Seed) → (ag s).Memory → AcornVerif.Intent.Frame2.Percept I → Nat}
    (hSW : ∀ s m p, sw₂ s m p ≤ env.maxWorkPerStep)
    (hM : frame2Deliverable.record.Meets
      { iface := I, scope := .monolithicTrackB, family := F, requirePerceiving := false,
        constituents := C,
        harnessStep := fun i A s m => AcornVerif.Intent.Frame2.closedLoopStep (F.world i) A s m,
        regime := .deterministic
          { Seed := Seed, horizon := hor, cutoff := cut, freezeWindow := fw,
            Goal := goal, envelope := env, publicSolvers := ps, naiveWiring := nw,
            candidate := ⟨ag, sw₁⟩ } }) :
    frame2Deliverable.record.Meets
      { iface := I, scope := .monolithicTrackB, family := F, requirePerceiving := false,
        constituents := C,
        harnessStep := fun i A s m => AcornVerif.Intent.Frame2.closedLoopStep (F.world i) A s m,
        regime := .deterministic
          { Seed := Seed, horizon := hor, cutoff := cut, freezeWindow := fw,
            Goal := goal, envelope := env, publicSolvers := ps, naiveWiring := nw,
            candidate := ⟨ag, sw₂⟩ } } := by
  have hBase := AcornVerif.Intent.Frame2.frame2_meets.mp hM
  refine AcornVerif.Intent.Frame2.frame2_meets.mpr
    ⟨fun _ _ _ _ => rfl, hBase.2.1, hBase.2.2.1, ?_, hBase.2.2.2.2.1, hBase.2.2.2.2.2.1,
     hBase.2.2.2.2.2.2.1, hBase.2.2.2.2.2.2.2.1, hBase.2.2.2.2.2.2.2.2.1,
     hBase.2.2.2.2.2.2.2.2.2⟩
  intro s; exact ⟨(hBase.2.2.2.1 s).1, fun m p => hSW s m p⟩

private theorem frame2_highProb_transfer
    {I : AcornVerif.Intent.Frame2.Interface} {F : AcornVerif.Intent.Frame2.WorldClass I}
    {C : AcornVerif.Intent.Frame2.Constituents I}
    {Seed : Type} {d₁ d₂ : AcornVerif.Intent.Frame2.SeedDist Seed}
    (hFp : ∀ Bad, d₂.failProb Bad = d₁.failProb Bad)
    {hor cut fw : Nat} {del : Rat}
    {goal : (i : F.Index) → (Nat → (F.world i).State × I.Act) → Prop}
    {env : AcornVerif.Intent.Frame2.ResourceEnvelope}
    {ps : AcornVerif.Intent.Frame2.PublicSolvers I}
    {nw : AcornVerif.Intent.Frame2.NaiveWiring I C}
    {ag : Seed → AcornVerif.Intent.Frame2.Agent I}
    {sw₁ sw₂ : (s : Seed) → (ag s).Memory → AcornVerif.Intent.Frame2.Percept I → Nat}
    (hSW : ∀ s m p, sw₂ s m p ≤ env.maxWorkPerStep)
    (hM : frame2Deliverable.record.Meets
      { iface := I, scope := .monolithicTrackB, family := F, requirePerceiving := false,
        constituents := C,
        harnessStep := fun i A s m => AcornVerif.Intent.Frame2.closedLoopStep (F.world i) A s m,
        regime := .highProb
          { Seed := Seed, dist := d₁, horizon := hor, cutoff := cut, freezeWindow := fw,
            failBound := del, Goal := goal, envelope := env, publicSolvers := ps,
            naiveWiring := nw, candidate := ⟨ag, sw₁⟩ } }) :
    frame2Deliverable.record.Meets
      { iface := I, scope := .monolithicTrackB, family := F, requirePerceiving := false,
        constituents := C,
        harnessStep := fun i A s m => AcornVerif.Intent.Frame2.closedLoopStep (F.world i) A s m,
        regime := .highProb
          { Seed := Seed, dist := d₂, horizon := hor, cutoff := cut, freezeWindow := fw,
            failBound := del, Goal := goal, envelope := env, publicSolvers := ps,
            naiveWiring := nw, candidate := ⟨ag, sw₂⟩ } } := by
  have hBase := AcornVerif.Intent.Frame2.frame2_meets.mp hM
  refine AcornVerif.Intent.Frame2.frame2_meets.mpr
    ⟨fun _ _ _ _ => rfl, hBase.2.1, hBase.2.2.1, ?_, ?_, hBase.2.2.2.2.2.1,
    hBase.2.2.2.2.2.2.1, hBase.2.2.2.2.2.2.2.1, hBase.2.2.2.2.2.2.2.2.1, ?_⟩
  · intro s; exact ⟨(hBase.2.2.2.1 s).1, fun m p => hSW s m p⟩
  · intro i; rw [hFp]; exact hBase.2.2.2.2.1 i
  · intro π σ i; rw [hFp]; exact hBase.2.2.2.2.2.2.2.2.2 π σ i

private theorem frame2_expectedRegret_transfer
    {I : AcornVerif.Intent.Frame2.Interface} {F : AcornVerif.Intent.Frame2.WorldClass I}
    {C : AcornVerif.Intent.Frame2.Constituents I}
    {Seed : Type} {d₁ d₂ : AcornVerif.Intent.Frame2.SeedDist Seed}
    (hExp : ∀ f, d₂.expect f = d₁.expect f)
    {minH maxH cut fw : Nat}
    {reg : (i : F.Index) → Nat → (Nat → (F.world i).State × I.Act) → Rat}
    {bnd : Nat → Rat} {env : AcornVerif.Intent.Frame2.ResourceEnvelope}
    {ps : AcornVerif.Intent.Frame2.PublicSolvers I}
    {nw : AcornVerif.Intent.Frame2.NaiveWiring I C}
    {ag : Seed → AcornVerif.Intent.Frame2.Agent I}
    {sw₁ sw₂ : (s : Seed) → (ag s).Memory → AcornVerif.Intent.Frame2.Percept I → Nat}
    (hSW : ∀ s m p, sw₂ s m p ≤ env.maxWorkPerStep)
    (hM : frame2Deliverable.record.Meets
      { iface := I, scope := .monolithicTrackB, family := F, requirePerceiving := false,
        constituents := C,
        harnessStep := fun i A s m => AcornVerif.Intent.Frame2.closedLoopStep (F.world i) A s m,
        regime := .expectedRegret
          { Seed := Seed, dist := d₁, minHorizon := minH, maxHorizon := maxH,
            cutoff := cut, freezeWindow := fw, regret := reg, bound := bnd,
            envelope := env, publicSolvers := ps, naiveWiring := nw,
            candidate := ⟨ag, sw₁⟩ } }) :
    frame2Deliverable.record.Meets
      { iface := I, scope := .monolithicTrackB, family := F, requirePerceiving := false,
        constituents := C,
        harnessStep := fun i A s m => AcornVerif.Intent.Frame2.closedLoopStep (F.world i) A s m,
        regime := .expectedRegret
          { Seed := Seed, dist := d₂, minHorizon := minH, maxHorizon := maxH,
            cutoff := cut, freezeWindow := fw, regret := reg, bound := bnd,
            envelope := env, publicSolvers := ps, naiveWiring := nw,
            candidate := ⟨ag, sw₂⟩ } } := by
  have hBase := AcornVerif.Intent.Frame2.frame2_meets.mp hM
  refine AcornVerif.Intent.Frame2.frame2_meets.mpr
    ⟨fun _ _ _ _ => rfl, hBase.2.1, hBase.2.2.1, ?_, ?_, hBase.2.2.2.2.2.1,
     hBase.2.2.2.2.2.2.1, hBase.2.2.2.2.2.2.2.1, hBase.2.2.2.2.2.2.2.2.1, ?_⟩
  · intro s; exact ⟨(hBase.2.2.2.1 s).1, fun m p => hSW s m p⟩
  · intro i h hMin; rw [hExp]; exact hBase.2.2.2.2.1 i h hMin
  · intro π σ i h hMin; rw [hExp]; exact hBase.2.2.2.2.2.2.2.2.2 π σ i h hMin

theorem v2WireFactory_regimeShift_meets_frame2_det :
    frame2Deliverable.record.Meets
      (regimeShiftWireFactoryDetView Acorn.V2.Agent.WireState v2WireProbeEnvelope 0
        v2WireFactory) := by
  have hJoint : ∀ idx : Fin 2 × Fin 2,
      PolyJointRelabelTraceInvariant (regimeShiftProbeWorld idx) regimeShiftStart
        (regimeShiftProbeTask.Goal idx)
        (regimeShiftTrackBCandidate (fun _ : Unit => (0 : UInt64))).seeded.agent :=
    fun idx π σ _ => v2WireFactory_regimeShift_joint_solves 0 v2Seed0_noExplore27 idx π σ
  have hMeets : PolyDeterministicMeets regimeShiftProbeTask
      (regimeShiftTrackBCandidate (fun _ : Unit => (0 : UInt64))).seeded := fun _ idx => by
    have hId := hJoint idx (ActionPerm.id binaryProbeInterface.maxActions.word.toNat)
      (PolyObsRelabel.id binaryProbeInterface) ()
    exact ⟨(congrArg Fin.val (rs_actionAt_id idx 0 2)).trans hId.1,
      (congrArg Fin.val (rs_actionAt_id idx 0 7)).trans hId.2⟩
  have hTr : TrackBRungStatement regimeShiftDetSpec
      (regimeShiftTrackBCandidate (fun _ : Unit => (0 : UInt64))) :=
    { frame2 :=
        { cutoffPos := by decide
          beforeHorizon := by decide
          candidateMeets := hMeets
          candidateWithin := fun _ =>
            ⟨AgentSite,
              exactCodecOfBoundedSite AgentSite.visit (stateFormat_boundedExact probeCfg),
              Nat.le_max_right _ _, Nat.le_max_right _ _, Nat.le_max_right _ _,
              Nat.le_max_right _ _, (stateFormat_boundedExact probeCfg).bounds.bytesLeHeap⟩
          beatsExperienceFree := fun rival free =>
            regimeShiftProbe_freezes32_fails rival
              (free.freezesWithWindowOnClass regimeShiftProbeClass 3 2)
          beatsReactive := fun rival react =>
            regimeShiftProbe_freezes32_fails rival
              (react.freezesWithWindowOnClass regimeShiftProbeClass 3 2)
          beatsRewardOnly := fun h => Bool.noConfusion h
          beatsStopsLearning := fun rival _ t ht w hw post postLegal =>
            regimeShiftProbe_freezes32_fails _
              (((polyFreezeWindowAt_freezesWithWindowOnClass regimeShiftProbeClass t w rival
                post postLegal).mono_time ht).mono_window hw)
          beatsPublicSolver := fun stream _ =>
            regimeShiftProbe_freezes32_fails (binaryProbeOpenLoopComparator stream)
              ((binaryProbeOpenLoopComparator_experienceFree stream).freezesWithWindowOnClass
                regimeShiftProbeClass 3 2)
          constituentsDistinct := fun h => Frame2Scope.noConfusion h
          naiveWiringCovers := fun h => Frame2Scope.noConfusion h
          constituentsFail := fun h => Frame2Scope.noConfusion h
          naiveWiringFails := fun h => Frame2Scope.noConfusion h
          beatsUncoupledRouter := fun h => Frame2Scope.noConfusion h
          nonDecomposable := fun h => Frame2Scope.noConfusion h
          nonFactorized := fun h => Frame2Scope.noConfusion h }
      jointRelabelInvariant := hJoint
      codecWithin := fun _ =>
        ⟨Nat.le_max_right _ _, Nat.le_max_right _ _, Nat.le_max_right _ _, Nat.le_max_right _ _,
          (stateFormat_boundedExact probeCfg).bounds.bytesLeHeap⟩
      stepWorkWithin := fun _ => v2WireRegimeShift_work_le_env }
  exact frame2_det_transfer (fun _ _ _ => le_rfl) (trackBRung_meets_frame2 hTr)

theorem v2WireFactory_regimeShift_meets_frame2_highProb :
    frame2Deliverable.record.Meets
      (regimeShiftWireFactoryHighProbView Acorn.V2.Agent.WireState v2WireProbeEnvelope
        defaultProbeIntentSeedDist (1 / 4) v2WireFactory) := by
  have hJoint : PolyJointRelabelHighProbInvariant regimeShiftHighProbSpec.spec
      (regimeShiftTrackBCandidate id).seeded := by
    intro π σ idx
    refine le_trans (defaultProbeSeedDist.failProb_mono fun s _ hNot => ?_)
      defaultProbeSeedDist_v2_failProb27_le
    cases hE : seedExploresAt2Or7 csluSeedToRng s with
    | true => rfl
    | false => exact False.elim (hNot (v2WireFactory_regimeShift_joint_solves s hE idx π σ))
  have hMeets : PolyMeetsHighProb regimeShiftHighProbSpec.spec
      (regimeShiftTrackBCandidate id).seeded := fun idx => by
    have hId := hJoint (ActionPerm.id binaryProbeInterface.maxActions.word.toNat)
      (PolyObsRelabel.id binaryProbeInterface) idx
    refine le_trans (defaultProbeSeedDist.failProb_mono fun s _ hNot hIdSol => ?_) hId
    exact hNot ⟨(congrArg Fin.val (rs_actionAt_id idx s 2)).trans hIdSol.1,
      (congrArg Fin.val (rs_actionAt_id idx s 7)).trans hIdSol.2⟩
  have hTr : TrackBHighProbStatement regimeShiftHighProbSpec (regimeShiftTrackBCandidate id) :=
    { frame2 :=
        { cutoffPos := by decide
          beforeHorizon := by decide
          candidateMeets := hMeets
          candidateWithin := fun _ =>
            ⟨AgentSite,
              exactCodecOfBoundedSite AgentSite.visit (stateFormat_boundedExact probeCfg),
              Nat.le_max_right _ _, Nat.le_max_right _ _, Nat.le_max_right _ _,
              Nat.le_max_right _ _, (stateFormat_boundedExact probeCfg).bounds.bytesLeHeap⟩
          beatsUnionRivalMixture := fun RivalSeed rivalDist rival hMix =>
            regimeShiftProbe_unionRivalMixture_highProb_fails
              (Nat.le_max_left _ _) (Nat.le_max_left _ _) (Nat.le_max_left _ _)
              (Nat.le_max_left _ _) q_0_lt_quarter q_quarter_lt_half defaultProbeSeedDist
              RivalSeed rivalDist rival hMix
          constituentsDistinct := fun h => Frame2Scope.noConfusion h
          naiveWiringCovers := fun h => Frame2Scope.noConfusion h
          nonDecomposable := fun h => Frame2Scope.noConfusion h
          nonFactorized := fun h => Frame2Scope.noConfusion h }
      jointRelabelInvariant := hJoint
      codecWithin := fun _ =>
        ⟨Nat.le_max_right _ _, Nat.le_max_right _ _, Nat.le_max_right _ _, Nat.le_max_right _ _,
          (stateFormat_boundedExact probeCfg).bounds.bytesLeHeap⟩
      stepWorkWithin := fun _ => v2WireRegimeShift_work_le_env }
  have hDistFp : ∀ Bad : UInt64 → Prop,
      defaultProbeIntentSeedDist.failProb Bad =
        (ofFrame2SeedDist defaultProbeSeedDist).failProb Bad := fun Bad => by
    rw [ofFrame2SeedDist_failProb, ← toFrame2SeedDist_defaultProbeIntentSeedDist,
      toFrame2SeedDist_failProb]
  exact frame2_highProb_transfer hDistFp (fun _ _ _ => le_rfl) (trackBHighProb_meets_frame2 hTr)

theorem v2WireFactory_regimeShift_meets_frame2_expectedRegret :
    frame2Deliverable.record.Meets
      (regimeShiftWireFactoryExpectedRegretView Acorn.V2.Agent.WireState v2WireProbeEnvelope
        defaultProbeIntentSeedDist (1 / 4) v2WireFactory) := by
  have hJoint : PolyJointRelabelExpectedRegretInvariant regimeShiftRegretSpec.spec
      (regimeShiftTrackBCandidate id).seeded := by
    intro π σ idx _ _
    refine le_trans (defaultProbeSeedDist.expect_mono fun s _ => ?_)
      defaultProbeSeedDist_v2_expect27_le
    unfold regimeShiftRegretSpec regimeShiftProbeExpectedRegretSpec regimeShiftProbeRegret
    dsimp only
    cases hE : seedExploresAt2Or7 csluSeedToRng s with
    | true => exact ite_zero_one_le_one _
    | false =>
      have hSol := v2WireFactory_regimeShift_joint_solves s hE idx π σ
      exact le_of_eq (by
        change (if (π.invFun (PolyKernel.actionAt
            (permutePolyWorld π (relabelPolyWorld σ (regimeShiftProbeWorld idx)))
            (wireFactoryPolyAgent v2WireFactory binaryProbeWireInterface s)
            regimeShiftStart 2)).val = idx.1.val ∧
          (π.invFun (PolyKernel.actionAt
            (permutePolyWorld π (relabelPolyWorld σ (regimeShiftProbeWorld idx)))
            (wireFactoryPolyAgent v2WireFactory binaryProbeWireInterface s)
            regimeShiftStart 7)).val = idx.2.val
          then (0 : ℚ) else 1) = 0
        rw [ite_eq_left hSol])
  have hTr : TrackBExpectedRegretStatement regimeShiftRegretSpec
      (regimeShiftTrackBCandidate id) :=
    { frame2 :=
        { cutoffPos := by decide
          beforeHorizon := by decide
          horizonActive := le_rfl
          candidateMeets := hJoint.toMeets
          candidateWithin := fun _ =>
            ⟨AgentSite,
              exactCodecOfBoundedSite AgentSite.visit (stateFormat_boundedExact probeCfg),
              Nat.le_max_right _ _, Nat.le_max_right _ _, Nat.le_max_right _ _,
              Nat.le_max_right _ _, (stateFormat_boundedExact probeCfg).bounds.bytesLeHeap⟩
          beatsUnionRivalMixture := fun RivalSeed rivalDist rival hMix =>
            regimeShiftProbe_unionRivalMixture_regret_fails
              (Nat.le_max_left _ _) (Nat.le_max_left _ _) (Nat.le_max_left _ _)
              (Nat.le_max_left _ _) q_quarter_lt_half defaultProbeSeedDist
              RivalSeed rivalDist rival hMix
          constituentsDistinct := fun h => Frame2Scope.noConfusion h
          naiveWiringCovers := fun h => Frame2Scope.noConfusion h
          nonDecomposable := fun h => Frame2Scope.noConfusion h
          nonFactorized := fun h => Frame2Scope.noConfusion h }
      jointRelabelInvariant := hJoint
      codecWithin := fun _ =>
        ⟨Nat.le_max_right _ _, Nat.le_max_right _ _, Nat.le_max_right _ _, Nat.le_max_right _ _,
          (stateFormat_boundedExact probeCfg).bounds.bytesLeHeap⟩
      stepWorkWithin := fun _ => v2WireRegimeShift_work_le_env }
  have hDistExp : ∀ f : UInt64 → Rat,
      defaultProbeIntentSeedDist.expect f =
        (ofFrame2SeedDist defaultProbeSeedDist).expect f := fun f => by
    rw [ofFrame2SeedDist_expect, ← toFrame2SeedDist_defaultProbeIntentSeedDist,
      toFrame2SeedDist_expect]
  exact frame2_expectedRegret_transfer hDistExp (fun _ _ _ => le_rfl)
    (trackBExpectedRegret_meets_frame2 hTr)

end AcornVerif.V2.AgentV2RegimeShiftFrame2
