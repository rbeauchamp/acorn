module

public import AcornVerif.V2.AgentV2Frame2Bridge
public import AcornVerif.V2.CsluPerceiving

@[expose] public section

namespace AcornVerif.V2.AgentV2PerceivingFrame2

open Acorn Acorn.Features Acorn.Poly Acorn.Checkpoint Acorn.Wire
open Acorn.R2A2Cap
open Acorn.V2.Agent
open AcornVerif.CurrentArithmetic AcornVerif.CurrentOrder
open AcornVerif.PolyKernel AcornVerif.Comparators AcornVerif.Frame2 AcornVerif.NonInterference
open AcornVerif.Targets.TrackBRung
open AcornVerif.V2.AgentV2Core AcornVerif.V2.AgentV2Frame2 AcornVerif.V2.AgentV2Frame2Bridge
open AcornVerif.V2.AgentV2PerceivingFrame2Worlds
open AcornVerif.V2.CsluBridge
open AcornVerif.V2.CsluPerceiving
open AcornVerif.Intent.Decisions AcornVerif.Intent.Frame2.Linkage
open AcornVerif.Intent.Frame2Implementation

theorem v2WireFactory_perceiving_joint_solves (seed : UInt64)
    (hNoExp : seedExploresAt 5 csluSeedToRng seed = false)
    (idx : Fin 2 × Bool)
    (π : ActionPerm perceivingProbeInterface.maxActions.word.toNat)
    (σ : PolyObsRelabel perceivingProbeInterface) :
    (π.invFun (PolyKernel.actionAt
      (permutePolyWorld π (relabelPolyWorld σ (perceivingProbeWorld idx)))
      (wireFactoryPolyAgent v2WireFactory perceivingProbeWireInterface seed)
      perceivingProbeStart 5)).val = (perceivingGoalAction idx).val := by
  let W' : PolyWorld perceivingProbeWireInterface.iface :=
    permutePolyWorld π (relabelPolyWorld σ (perceivingProbeWorld idx))
  refine (congrArg (fun a : Fin perceivingProbeInterface.maxActions.word.toNat =>
    (π.invFun a).val)
    (v2WireFactory_actionAt_eq_cslu_lt16 perceivingProbeWireInterface W' seed
      perceivingProbeStart 5 (by decide))).trans ?_
  exact csluWireFactory_perceiving_joint_solves seed hNoExp idx π σ

theorem v2Seed0_noExplore5 : seedExploresAt 5 csluSeedToRng 0 = false :=
  csluSeed0_noExplore5

private theorem defaultProbeSeedDist_v2_failProb5_le :
    defaultProbeSeedDist.failProb (fun s => seedExploresAt 5 csluSeedToRng s = true) ≤ 1 / 4 :=
  csluDefaultProbeSeedDist_failProb5_le

private theorem defaultProbeSeedDist_v2_expect5_le :
    defaultProbeSeedDist.expect (fun s => if seedExploresAt 5 csluSeedToRng s then 1 else 0) ≤
      1 / 4 :=
  csluDefaultProbeSeedDist_expect5_le

abbrev v2PercCfg : AgentConfig := AgentConfig.forWire perceivingProbeWireInterface

def v2PerceivingStepCosted (m : Acorn.V2.Agent.WireState perceivingProbeWireInterface)
    (p : PolyPercept perceivingProbeInterface) :
    AgentCosted (PolyAction perceivingProbeInterface ×
      Acorn.V2.Agent.WireState perceivingProbeWireInterface) := do
  let res ← stepCosted v2PercCfg m p.obs p.reward p.available p.signals
  CostedWith.pure (res.1, res.2.1)

theorem v2PerceivingStepCosted_matches (m : Acorn.V2.Agent.WireState perceivingProbeWireInterface)
    (p : PolyPercept perceivingProbeInterface) :
    (v2PerceivingStepCosted m p).val =
      v2WireFactory.step perceivingProbeWireInterface m p := by
  unfold v2PerceivingStepCosted
  rw [CostedWith.bind_val, CostedWith.pure_val]
  have h1 := v2WireFactory_step_eq perceivingProbeWireInterface m p
  have h2 := v2WireStep_eq_step perceivingProbeWireInterface m p
  have h3 := step_eq_stepCosted_val v2PercCfg m p.obs p.reward p.available p.signals
  exact (congrArg (fun r => (r.1, r.2.1)) h3.symm).trans (h1.trans h2).symm

theorem v2PerceivingStepCosted_within (κ : CostsOf AgentSite)
    (m : Acorn.V2.Agent.WireState perceivingProbeWireInterface)
    (p : PolyPercept perceivingProbeInterface) :
    (v2PerceivingStepCosted m p).Within κ (v2StepWork v2PercCfg κ) := by
  unfold v2PerceivingStepCosted
  exact (CostedWith.bind_within_all
    (v2StepCosted_within v2PercCfg m p.obs p.reward p.available p.signals κ)
    fun _ => CostedWith.pure_within _ κ).mono (Nat.le_of_eq (Nat.add_zero _))

def v2WirePerceivingEnvelope : AcornVerif.Intent.Frame2.ResourceEnvelope where
  maxBytes := max xoshiroLocalBounds.maxBytes
    (stateFormat_boundedExact v2PercCfg).bounds.maxBytes
  maxEncodeWork := max xoshiroLocalBounds.maxEncodeSteps
    (stateFormat_boundedExact v2PercCfg).bounds.maxEncodeSteps
  maxDecodeWork := max xoshiroLocalBounds.maxDecodeSteps
    (stateFormat_boundedExact v2PercCfg).bounds.maxDecodeSteps
  maxMemoryBytes := max xoshiroLocalBounds.maxHeapBytes
    (stateFormat_boundedExact v2PercCfg).bounds.maxHeapBytes
  maxWorkPerStep := (v2WireFactory.envelope perceivingProbeWireInterface).maxStepWorkUnits.toNat

private theorem v2WirePerceiving_work_le_env :
    v2StepWork v2PercCfg (fun _ => 1) ≤
      (v2WireFactory.envelope perceivingProbeWireInterface).maxStepWorkUnits.toNat := by
  rw [v2Envelope_maxStepWorkUnits_eq]
  exact v2StepWork_unit_linear v2PercCfg

private def perceivingTrackBCandidate {Seed : Type} (toSeed : Seed → UInt64) :
    TrackBCandidate Seed perceivingProbeInterface where
  seeded :=
    ⟨fun s => wireFactoryPolyAgent v2WireFactory perceivingProbeWireInterface (toSeed s)⟩
  costSite := AgentSite
  codec _ := exactCodecOfBoundedSite AgentSite.visit (stateFormat_boundedExact v2PercCfg)
  actCosted _ m p := v2PerceivingStepCosted m p
  actMatches s m p := (v2PerceivingStepCosted_matches m p).trans
    (wireFactoryPolyAgent_act_eq v2WireFactory perceivingProbeWireInterface (toSeed s)
      (v2WireFactory_legal perceivingProbeWireInterface) m p).symm
  stepWork _ κ := v2StepWork v2PercCfg κ
  stepWithin _ κ m p := v2PerceivingStepCosted_within κ m p

private def perceivingDetSpec : TrackBRungSpec Unit perceivingProbeInterface where
  scope := .monolithicTrackB
  task := perceivingProbeTask
  maxBytes := v2WirePerceivingEnvelope.maxBytes
  maxEncodeWork := v2WirePerceivingEnvelope.maxEncodeWork
  maxDecodeWork := v2WirePerceivingEnvelope.maxDecodeWork
  maxMemoryBytes := v2WirePerceivingEnvelope.maxMemoryBytes
  maxWorkPerStep := v2WirePerceivingEnvelope.maxWorkPerStep
  cutoff := 1
  freezeWindow := 2
  cutoffPos := by decide
  beforeHorizon := by decide
  requirePerceiving := true
  publicSolvers := perceivingProbePublicSolvers _ _ _ _
    (Nat.le_max_left _ _) (Nat.le_max_left _ _) (Nat.le_max_left _ _) (Nat.le_max_left _ _)
  constituents := perceivingProbeEmptyConstituents
  naiveWiring := perceivingProbeTrivialWiring _ _ _ _
    (Nat.le_max_left _ _) (Nat.le_max_left _ _) (Nat.le_max_left _ _) (Nat.le_max_left _ _)

private def perceivingHighProbSpec : TrackBHighProbSpec UInt64 perceivingProbeInterface where
  scope := .monolithicTrackB
  family := perceivingProbeClass
  spec := PolyHighProbSpec.ofPolyTask perceivingProbeTask defaultProbeSeedDist (1 / 4)
    (by norm_num) (by norm_num)
  maxBytes := v2WirePerceivingEnvelope.maxBytes
  maxEncodeWork := v2WirePerceivingEnvelope.maxEncodeWork
  maxDecodeWork := v2WirePerceivingEnvelope.maxDecodeWork
  maxMemoryBytes := v2WirePerceivingEnvelope.maxMemoryBytes
  maxWorkPerStep := v2WirePerceivingEnvelope.maxWorkPerStep
  cutoff := 1
  freezeWindow := 2
  cutoffPos := by decide
  beforeHorizon := by decide
  requirePerceiving := true
  publicSolvers := perceivingProbePublicSolvers _ _ _ _
    (Nat.le_max_left _ _) (Nat.le_max_left _ _) (Nat.le_max_left _ _) (Nat.le_max_left _ _)
  constituents := perceivingProbeEmptyConstituents
  naiveWiring := perceivingProbeTrivialWiring _ _ _ _
    (Nat.le_max_left _ _) (Nat.le_max_left _ _) (Nat.le_max_left _ _) (Nat.le_max_left _ _)

private def perceivingRegretSpec : TrackBExpectedRegretSpec UInt64 perceivingProbeInterface where
  scope := .monolithicTrackB
  family := perceivingProbeClass
  spec := perceivingProbeExpectedRegretSpec defaultProbeSeedDist (1 / 4)
  maxHorizon := 5
  maxBytes := v2WirePerceivingEnvelope.maxBytes
  maxEncodeWork := v2WirePerceivingEnvelope.maxEncodeWork
  maxDecodeWork := v2WirePerceivingEnvelope.maxDecodeWork
  maxMemoryBytes := v2WirePerceivingEnvelope.maxMemoryBytes
  maxWorkPerStep := v2WirePerceivingEnvelope.maxWorkPerStep
  cutoff := 1
  freezeWindow := 2
  cutoffPos := by decide
  beforeHorizon := by decide
  horizonActive := le_rfl
  requirePerceiving := true
  publicSolvers := perceivingProbePublicSolvers _ _ _ _
    (Nat.le_max_left _ _) (Nat.le_max_left _ _) (Nat.le_max_left _ _) (Nat.le_max_left _ _)
  constituents := perceivingProbeEmptyConstituents
  naiveWiring := perceivingProbeTrivialWiring _ _ _ _
    (Nat.le_max_left _ _) (Nat.le_max_left _ _) (Nat.le_max_left _ _) (Nat.le_max_left _ _)

private theorem perc_actionAt_id (idx : Fin 2 × Bool) (s : UInt64) (t : Nat) :
    PolyKernel.actionAt (perceivingProbeWorld idx)
      (wireFactoryPolyAgent v2WireFactory perceivingProbeWireInterface s) perceivingProbeStart t =
    (ActionPerm.id perceivingProbeInterface.maxActions.word.toNat).invFun
      (PolyKernel.actionAt
        (permutePolyWorld (ActionPerm.id perceivingProbeInterface.maxActions.word.toNat)
          (relabelPolyWorld (PolyObsRelabel.id perceivingProbeInterface)
            (perceivingProbeWorld idx)))
        (wireFactoryPolyAgent v2WireFactory perceivingProbeWireInterface s)
        perceivingProbeStart t) :=
  ((actionAt_permutePolyWorld_id
    (relabelPolyWorld (PolyObsRelabel.id perceivingProbeInterface) (perceivingProbeWorld idx))
    (wireFactoryPolyAgent v2WireFactory perceivingProbeWireInterface s)
    perceivingProbeStart t).trans
  (actionAt_relabelPolyWorld_id (perceivingProbeWorld idx)
    (wireFactoryPolyAgent v2WireFactory perceivingProbeWireInterface s)
    perceivingProbeStart t)).symm

private theorem frame2_perc_det_transfer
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
      { iface := I, scope := .monolithicTrackB, family := F, requirePerceiving := true,
        constituents := C,
        harnessStep := fun i A s m => AcornVerif.Intent.Frame2.closedLoopStep (F.world i) A s m,
        regime := .deterministic
          { Seed := Seed, horizon := hor, cutoff := cut, freezeWindow := fw,
            Goal := goal, envelope := env, publicSolvers := ps, naiveWiring := nw,
            candidate := ⟨ag, sw₁⟩ } }) :
    frame2Deliverable.record.Meets
      { iface := I, scope := .monolithicTrackB, family := F, requirePerceiving := true,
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

private theorem frame2_perc_highProb_transfer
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
      { iface := I, scope := .monolithicTrackB, family := F, requirePerceiving := true,
        constituents := C,
        harnessStep := fun i A s m => AcornVerif.Intent.Frame2.closedLoopStep (F.world i) A s m,
        regime := .highProb
          { Seed := Seed, dist := d₁, horizon := hor, cutoff := cut, freezeWindow := fw,
            failBound := del, Goal := goal, envelope := env, publicSolvers := ps,
            naiveWiring := nw, candidate := ⟨ag, sw₁⟩ } }) :
    frame2Deliverable.record.Meets
      { iface := I, scope := .monolithicTrackB, family := F, requirePerceiving := true,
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

private theorem frame2_perc_expectedRegret_transfer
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
      { iface := I, scope := .monolithicTrackB, family := F, requirePerceiving := true,
        constituents := C,
        harnessStep := fun i A s m => AcornVerif.Intent.Frame2.closedLoopStep (F.world i) A s m,
        regime := .expectedRegret
          { Seed := Seed, dist := d₁, minHorizon := minH, maxHorizon := maxH,
            cutoff := cut, freezeWindow := fw, regret := reg, bound := bnd,
            envelope := env, publicSolvers := ps, naiveWiring := nw,
            candidate := ⟨ag, sw₁⟩ } }) :
    frame2Deliverable.record.Meets
      { iface := I, scope := .monolithicTrackB, family := F, requirePerceiving := true,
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

theorem v2WireFactory_perceiving_meets_frame2_det :
    frame2Deliverable.record.Meets
      (perceivingWireFactoryDetView Acorn.V2.Agent.WireState v2WirePerceivingEnvelope 0
        v2WireFactory) := by
  have hJoint : ∀ idx : Fin 2 × Bool,
      PolyJointRelabelTraceInvariant (perceivingProbeWorld idx) perceivingProbeStart
        (perceivingProbeTask.Goal idx)
        (perceivingTrackBCandidate (fun _ : Unit => (0 : UInt64))).seeded.agent :=
    fun idx π σ _ => v2WireFactory_perceiving_joint_solves 0 v2Seed0_noExplore5 idx π σ
  have hMeets : PolyDeterministicMeets perceivingProbeTask
      (perceivingTrackBCandidate (fun _ : Unit => (0 : UInt64))).seeded := fun _ idx => by
    have hId := hJoint idx (ActionPerm.id perceivingProbeInterface.maxActions.word.toNat)
      (PolyObsRelabel.id perceivingProbeInterface) ()
    exact (congrArg Fin.val (perc_actionAt_id idx 0 5)).trans hId
  have hTr : TrackBRungStatement perceivingDetSpec
      (perceivingTrackBCandidate (fun _ : Unit => (0 : UInt64))) :=
    { frame2 :=
        { cutoffPos := by decide
          beforeHorizon := by decide
          candidateMeets := hMeets
          candidateWithin := fun _ =>
            ⟨AgentSite,
              exactCodecOfBoundedSite AgentSite.visit (stateFormat_boundedExact v2PercCfg),
              Nat.le_max_right _ _, Nat.le_max_right _ _, Nat.le_max_right _ _,
              Nat.le_max_right _ _, (stateFormat_boundedExact v2PercCfg).bounds.bytesLeHeap⟩
          beatsExperienceFree := fun rival free =>
            perceivingProbe_freezes12_fails rival
              (free.freezesWithWindowOnClass perceivingProbeClass 1 2)
          beatsReactive := fun rival react =>
            perceivingProbe_freezes12_fails rival
              (react.freezesWithWindowOnClass perceivingProbeClass 1 2)
          beatsRewardOnly := fun _ rival hRO => perceivingProbe_rewardOnly_fails rival hRO
          beatsStopsLearning := fun rival _ t ht w hw post postLegal =>
            perceivingProbe_freezes12_fails _
              (((polyFreezeWindowAt_freezesWithWindowOnClass perceivingProbeClass t w rival
                post postLegal).mono_time ht).mono_window hw)
          beatsPublicSolver := fun stream _ =>
            perceivingProbe_freezes12_fails (perceivingProbeOpenLoopComparator stream)
              ((perceivingProbeOpenLoopComparator_experienceFree stream).freezesWithWindowOnClass
                perceivingProbeClass 1 2)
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
          (stateFormat_boundedExact v2PercCfg).bounds.bytesLeHeap⟩
      stepWorkWithin := fun _ => v2WirePerceiving_work_le_env }
  exact frame2_perc_det_transfer (fun _ _ _ => le_rfl) (trackBRung_meets_frame2 hTr)

theorem v2WireFactory_perceiving_meets_frame2_highProb :
    frame2Deliverable.record.Meets
      (perceivingWireFactoryHighProbView Acorn.V2.Agent.WireState v2WirePerceivingEnvelope
        defaultProbeIntentSeedDist (1 / 4) v2WireFactory) := by
  have hJoint : PolyJointRelabelHighProbInvariant perceivingHighProbSpec.spec
      (perceivingTrackBCandidate id).seeded := by
    intro π σ idx
    refine le_trans (defaultProbeSeedDist.failProb_mono fun s _ hNot => ?_)
      defaultProbeSeedDist_v2_failProb5_le
    cases hE : seedExploresAt 5 csluSeedToRng s with
    | true => rfl
    | false => exact False.elim (hNot (v2WireFactory_perceiving_joint_solves s hE idx π σ))
  have hMeets : PolyMeetsHighProb perceivingHighProbSpec.spec
      (perceivingTrackBCandidate id).seeded := fun idx => by
    have hId := hJoint (ActionPerm.id perceivingProbeInterface.maxActions.word.toNat)
      (PolyObsRelabel.id perceivingProbeInterface) idx
    refine le_trans (defaultProbeSeedDist.failProb_mono fun s _ hNot hIdSol => ?_) hId
    exact hNot ((congrArg Fin.val (perc_actionAt_id idx s 5)).trans hIdSol)
  have hTr : TrackBHighProbStatement perceivingHighProbSpec (perceivingTrackBCandidate id) :=
    { frame2 :=
        { cutoffPos := by decide
          beforeHorizon := by decide
          candidateMeets := hMeets
          candidateWithin := fun _ =>
            ⟨AgentSite,
              exactCodecOfBoundedSite AgentSite.visit (stateFormat_boundedExact v2PercCfg),
              Nat.le_max_right _ _, Nat.le_max_right _ _, Nat.le_max_right _ _,
              Nat.le_max_right _ _, (stateFormat_boundedExact v2PercCfg).bounds.bytesLeHeap⟩
          beatsUnionRivalMixture := fun RivalSeed rivalDist rival hMix =>
            perceivingProbe_unionRivalMixture_highProb_fails
              (Nat.le_max_left _ _) (Nat.le_max_left _ _) (Nat.le_max_left _ _)
              (Nat.le_max_left _ _) perc_q_bounds.1 perc_q_bounds.2 defaultProbeSeedDist
              RivalSeed rivalDist rival hMix
          constituentsDistinct := fun h => Frame2Scope.noConfusion h
          naiveWiringCovers := fun h => Frame2Scope.noConfusion h
          nonDecomposable := fun h => Frame2Scope.noConfusion h
          nonFactorized := fun h => Frame2Scope.noConfusion h }
      jointRelabelInvariant := hJoint
      codecWithin := fun _ =>
        ⟨Nat.le_max_right _ _, Nat.le_max_right _ _, Nat.le_max_right _ _, Nat.le_max_right _ _,
          (stateFormat_boundedExact v2PercCfg).bounds.bytesLeHeap⟩
      stepWorkWithin := fun _ => v2WirePerceiving_work_le_env }
  have hDistFp : ∀ Bad : UInt64 → Prop,
      defaultProbeIntentSeedDist.failProb Bad =
        (ofFrame2SeedDist defaultProbeSeedDist).failProb Bad := fun Bad => by
    rw [ofFrame2SeedDist_failProb, ← toFrame2SeedDist_defaultProbeIntentSeedDist,
      toFrame2SeedDist_failProb]
  exact frame2_perc_highProb_transfer hDistFp (fun _ _ _ => le_rfl)
    (trackBHighProb_meets_frame2 hTr)

theorem v2WireFactory_perceiving_meets_frame2_expectedRegret :
    frame2Deliverable.record.Meets
      (perceivingWireFactoryExpectedRegretView Acorn.V2.Agent.WireState v2WirePerceivingEnvelope
        defaultProbeIntentSeedDist (1 / 4) v2WireFactory) := by
  have hJoint : PolyJointRelabelExpectedRegretInvariant perceivingRegretSpec.spec
      (perceivingTrackBCandidate id).seeded := by
    intro π σ idx _ _
    refine le_trans (defaultProbeSeedDist.expect_mono fun s _ => ?_)
      defaultProbeSeedDist_v2_expect5_le
    unfold perceivingRegretSpec perceivingProbeExpectedRegretSpec perceivingProbeRegret
    dsimp only
    cases hE : seedExploresAt 5 csluSeedToRng s with
    | true =>
      split
      · exact zero_le_one
      · exact le_rfl
    | false =>
      have hSol := v2WireFactory_perceiving_joint_solves s hE idx π σ
      exact le_of_eq (by
        change (if (π.invFun (PolyKernel.actionAt
          (permutePolyWorld π (relabelPolyWorld σ (perceivingProbeWorld idx)))
          (wireFactoryPolyAgent v2WireFactory perceivingProbeWireInterface s)
          perceivingProbeStart 5)).val = (perceivingGoalAction idx).val
          then (0 : ℚ) else 1) = 0
        rw [ite_eq_left hSol])
  have hTr : TrackBExpectedRegretStatement perceivingRegretSpec (perceivingTrackBCandidate id) :=
    { frame2 :=
        { cutoffPos := by decide
          beforeHorizon := by decide
          horizonActive := le_rfl
          candidateMeets := hJoint.toMeets
          candidateWithin := fun _ =>
            ⟨AgentSite,
              exactCodecOfBoundedSite AgentSite.visit (stateFormat_boundedExact v2PercCfg),
              Nat.le_max_right _ _, Nat.le_max_right _ _, Nat.le_max_right _ _,
              Nat.le_max_right _ _, (stateFormat_boundedExact v2PercCfg).bounds.bytesLeHeap⟩
          beatsUnionRivalMixture := fun RivalSeed rivalDist rival hMix =>
            perceivingProbe_unionRivalMixture_regret_fails
              (Nat.le_max_left _ _) (Nat.le_max_left _ _) (Nat.le_max_left _ _)
              (Nat.le_max_left _ _) perc_q_bounds.2 defaultProbeSeedDist
              RivalSeed rivalDist rival hMix
          constituentsDistinct := fun h => Frame2Scope.noConfusion h
          naiveWiringCovers := fun h => Frame2Scope.noConfusion h
          nonDecomposable := fun h => Frame2Scope.noConfusion h
          nonFactorized := fun h => Frame2Scope.noConfusion h }
      jointRelabelInvariant := hJoint
      codecWithin := fun _ =>
        ⟨Nat.le_max_right _ _, Nat.le_max_right _ _, Nat.le_max_right _ _, Nat.le_max_right _ _,
          (stateFormat_boundedExact v2PercCfg).bounds.bytesLeHeap⟩
      stepWorkWithin := fun _ => v2WirePerceiving_work_le_env }
  have hDistExp : ∀ f : UInt64 → Rat,
      defaultProbeIntentSeedDist.expect f =
        (ofFrame2SeedDist defaultProbeSeedDist).expect f := fun f => by
    rw [ofFrame2SeedDist_expect, ← toFrame2SeedDist_defaultProbeIntentSeedDist,
      toFrame2SeedDist_expect]
  exact frame2_perc_expectedRegret_transfer hDistExp (fun _ _ _ => le_rfl)
    (trackBExpectedRegret_meets_frame2 hTr)

end AcornVerif.V2.AgentV2PerceivingFrame2
