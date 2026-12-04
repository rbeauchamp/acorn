module

public import AcornContracts.Envelope
public import AcornContracts.PortableTrig
public import AcornPrimitives.RealSwiftTd
public import AcornPrimitives.CompactTrunk
public import AcornPrimitives.DiagonalRtu
public import AcornPrimitives.LatentActionModel
public import AcornPrimitives.AmortizedPlanner
public import AcornWorlds.MicroduckAdapter
public import AcornVerif.V2.RealSwiftTd
public import AcornVerif.V2.CompactTrunk
public import AcornVerif.V2.DiagonalRtu
public import AcornVerif.V2.ModelPlanWorlds

@[expose] public section

namespace AcornVerif.Targets.Layer1V2Certificates
open Acorn Acorn.Checkpoint Acorn.Host Acorn.Host.Microduck
open AcornVerif.CurrentArithmetic AcornVerif.Intent

abbrev RealSwiftTdSlice1Certified : Prop :=
  AcornVerif.V2.RealSwiftTd.RealSwiftTdSlice1Certified

theorem realSwiftTd_slice1_certified : RealSwiftTdSlice1Certified :=
  AcornVerif.V2.RealSwiftTd.realSwiftTd_slice1_certified

def CompactTrunkSlice2Certified : Prop :=
  (∀ (d : Nat) (hdPos : 0 < d) (hdBound : d ≤ Acorn.CompactTrunk.maxDim)
      (x : Vector Binary32 d), (∀ i : Fin d, (x[i]).Finite) →
      ∀ (eps : Acorn.CompactTrunk.RmsEps32) (i : Fin d),
        ((Acorn.CompactTrunk.rmsNorm x hdPos eps)[i]).Finite) ∧
  (∀ (alpha : Acorn.CompactTrunk.UnitRate32) (kappa : Acorn.CompactTrunk.ObGDKappa32)
      (delta : Binary32) (traceL1 : Binary64),
      traceL1.Finite → 0 ≤ numerical64 traceL1 → numerical64 traceL1 ≤ (2 : ℚ) ^ (164 : Int) →
      let step32 := Acorn.CompactTrunk.obgdEffectiveStep alpha kappa delta traceL1
      step32.Finite ∧ 0 ≤ numerical32 step32 ∧
        numerical32 step32 ≤ numerical32 alpha.value) ∧
  (∀ (alpha : Acorn.CompactTrunk.UnitRate32) (kappa : Acorn.CompactTrunk.ObGDKappa32)
      (delta : Binary32) (traceL1 : Binary64),
      traceL1.Finite → 0 ≤ numerical64 traceL1 → numerical64 traceL1 ≤ (2 : ℚ) ^ (164 : Int) →
      delta.Finite →
      ((numerical32 (Acorn.CompactTrunk.obgdEffectiveStep alpha kappa delta traceL1) : ℚ) : ℝ) *
        ((numerical32 kappa.value : ℝ) * |(numerical32 delta : ℝ)| *
          (numerical64 traceL1 : ℝ)) ≤
        2 * (1 + (2 : ℝ) ^ (-49 : Int)) * (numerical32 alpha.value : ℝ)) ∧
  (∀ (shape : Acorn.CompactTrunk.Shape) (config : Acorn.CompactTrunk.Config)
      (state : Acorn.CompactTrunk.TrunkState shape) (unit : Fin shape.hiddenDim)
      (x : Vector Binary32 shape.inputDim),
      (∀ k : Fin shape.outputDim, (state.wOut[k][unit]).value.magnitudeEq 0 = true) →
      Acorn.CompactTrunk.forward config
        (Acorn.CompactTrunk.replaceUnit state unit config.initScale) x =
        Acorn.CompactTrunk.forward config state x) ∧
  (∀ (shape : Acorn.CompactTrunk.Shape) (state : Acorn.CompactTrunk.TrunkState shape),
      decodeEnvelopeExact (Acorn.CompactTrunk.trunkEnvelopeSpec shape)
        (Acorn.CompactTrunk.trunkStateFormat shape)
        (encodeEnvelope (Acorn.CompactTrunk.trunkEnvelopeSpec shape)
          (Acorn.CompactTrunk.trunkStateFormat shape) state) = .ok state) ∧
  (∀ (shape : Acorn.CompactTrunk.Shape) (config : Acorn.CompactTrunk.Config)
      (state : Acorn.CompactTrunk.TrunkState shape)
      (x : Vector Binary32 shape.inputDim) (outputGrad : Vector Binary32 shape.outputDim)
      (tdError : Binary32),
      (Acorn.CompactTrunk.stepCosted config state x outputGrad tdError).val =
        Acorn.CompactTrunk.step config state x outputGrad tdError ∧
      (Acorn.CompactTrunk.stepCosted config state x outputGrad tdError).Within (fun _ => 1)
        (42 * shape.paramCount + 36))

theorem compactTrunk_slice2_certified : CompactTrunkSlice2Certified :=
  ⟨fun _ hdPos hdBound x hFin eps i =>
     AcornVerif.V2.CompactTrunk.rmsNorm_output_finite hdPos hdBound x hFin eps i,
   fun alpha kappa delta traceL1 hFin h0 hHi =>
     AcornVerif.V2.CompactTrunk.obgdEffectiveStep_finite_and_bounds alpha kappa delta traceL1
       hFin h0 hHi,
   fun alpha kappa delta traceL1 hFin h0 hHi hDF =>
     AcornVerif.V2.CompactTrunk.obgdEffectiveStep_overshoot_unconditional alpha kappa delta traceL1
       hFin h0 hHi hDF,
   fun _ config state unit x hZero =>
     AcornVerif.V2.CompactTrunk.replaceUnit_output_invariant_of_zero_outgoing config state unit
       x hZero,
   fun shape state => AcornVerif.V2.CompactTrunk.trunkEnvelope_roundtrip shape state,
   fun _ config state x grad td =>
     AcornVerif.V2.CompactTrunk.step_work_linear config state x grad td⟩

def ModelPlanWorldsSlice4Certified : Prop :=
  (∀ track : Acorn.V2.LatentActionModel.OptionTrack,
      ¬ (track.isExecuting = true ∧ track.isFollowing = true)) ∧
  (∀ (gamma : Acorn.V2.LatentActionModel.StrictDiscount)
      (cont : Acorn.V2.LatentActionModel.UnitProb),
      let eff := numerical32 gamma.value * numerical32 cont.value
      0 ≤ eff ∧ eff ≤ numerical32 gamma.value ∧ eff ≤ 1023 / 1024 ∧ eff < 1) ∧
  (∀ (n : Nat) (dag : Acorn.V2.LatentActionModel.GvfDag n) (i : Fin n),
      ¬ AcornVerif.V2.ModelPlanWorlds.DagReachable dag i i) ∧
  (∀ (cfg : Acorn.V2.AmortizedPlanner.PlannerConfig)
      (state : Acorn.V2.AmortizedPlanner.PlannerState cfg)
      (z : Acorn.V2.LatentActionModel.LatentVec cfg.model.latentDim)
      (allowed : Vector Bool cfg.model.actionCount)
      (hNonempty : ∃ a : Fin cfg.model.actionCount, allowed[a] = true),
      allowed[Acorn.V2.AmortizedPlanner.choose state z allowed hNonempty] = true) ∧
  (∀ (W : WorldInterface.World) (cfg : Acorn.V2.AmortizedPlanner.PlannerConfig)
      (mkInput : Acorn.V2.AmortizedPlanner.PlannerState cfg → W.Obs × Rat →
        Acorn.V2.LatentActionModel.ModelTransitionInput cfg.model)
      (decodeAct : Fin cfg.model.actionCount → W.Act),
      let L := AcornVerif.V2.ModelPlanWorlds.coupledPlannerLearner W cfg mkInput decodeAct
      OneStream.learnsOnArrival.holds L ∧
        OneStream.boundedWork.holds L ∧
        OneStream.learnsEveryStep.holds L ∧
        OneStream.plansEveryStep.holds L ∧
        OneStream.neverResetsItself.holds L ∧
        OneStream.keepsItsMemory.holds L ∧
        OneStream.resumesWhereStopped.holds L) ∧
  (∀ (r1 r2 : Microduck.Reading),
      r1.StampsFit → r2.StampsFit → microduckAdapter r1 = microduckAdapter r2 → r1 = r2) ∧
  (∀ action : Microduck.Action,
      microduckActionFromPoly (microduckActionToPoly action) = action) ∧
  (∀ (cfg : Acorn.V2.LatentActionModel.ModelConfig),
      (Acorn.V2.LatentActionModel.latentModelStateFormat cfg).Exact) ∧
  (∀ (cfg : Acorn.V2.AmortizedPlanner.PlannerConfig),
      (Acorn.V2.AmortizedPlanner.plannerStateFormat cfg).Exact)

theorem modelPlanWorlds_slice4_certified : ModelPlanWorldsSlice4Certified :=
  ⟨AcornVerif.V2.ModelPlanWorlds.optionTrack_exclusive,
   AcornVerif.V2.ModelPlanWorlds.optionEffectiveDiscount_strict_contraction,
   fun _ dag i => AcornVerif.V2.ModelPlanWorlds.gvfDag_acyclic dag i,
   fun _ state z allowed hNonempty =>
     AcornVerif.V2.ModelPlanWorlds.amortizedPlanner_choose_legal state z allowed hNonempty,
   AcornVerif.V2.ModelPlanWorlds.coupledPlanner_oneStream_clauses,
   AcornVerif.V2.ModelPlanWorlds.microduckAdapter_injective_certified,
   AcornVerif.V2.ModelPlanWorlds.microduckAction_bijection_certified.1,
   fun cfg => (AcornVerif.V2.ModelPlanWorlds.latentModelStateFormat_certified cfg).1,
   fun cfg => (AcornVerif.V2.ModelPlanWorlds.plannerStateFormat_certified cfg).1⟩

theorem realSwiftTd_layer1_linked {cfg : Acorn.RealSwiftTd.RealSwiftSarsaConfig}
    {dim : Nat} {maxActions : Word.Count}
    (state : Acorn.RealSwiftTd.RealSwiftSarsaState cfg dim maxActions)
    (input : Acorn.RealSwiftTd.ControlStepInput dim maxActions)
    (lambda pi mu : Binary32) :
    (Acorn.RealSwiftTd.retraceCoeff lambda pi mu).Finite ∧
      (Acorn.RealSwiftTd.treeBackupCoeff lambda pi).Finite ∧
      (state.stepCosted input).Within (fun _ => 1)
        (5 * maxActions.word.toNat * dim + 25 * maxActions.word.toNat + 11 * dim + 35) :=
  ⟨(AcornVerif.V2.RealSwiftTd.retraceCoeff_finite_bounds lambda pi mu).1,
   (AcornVerif.V2.RealSwiftTd.treeBackupCoeff_finite_bounds lambda pi).1,
   AcornVerif.V2.RealSwiftTd.realSwiftSarsa_stepCosted_unit_linear state input⟩

theorem compactTrunk_layer1_linked {shape : Acorn.CompactTrunk.Shape}
    (config : Acorn.CompactTrunk.Config) (state : Acorn.CompactTrunk.TrunkState shape)
    (x : Vector Binary32 shape.inputDim) (outputGrad : Vector Binary32 shape.outputDim)
    (tdError : Binary32) :
    (Acorn.CompactTrunk.stepCosted config state x outputGrad tdError).val =
      Acorn.CompactTrunk.step config state x outputGrad tdError ∧
      (Acorn.CompactTrunk.stepCosted config state x outputGrad tdError).Within (fun _ => 1)
        (42 * shape.paramCount + 36) :=
  AcornVerif.V2.CompactTrunk.step_work_linear config state x outputGrad tdError

theorem modelPlanWorlds_layer1_linked {cfg : Acorn.V2.AmortizedPlanner.PlannerConfig}
    (state : Acorn.V2.AmortizedPlanner.PlannerState cfg)
    (input : Acorn.V2.LatentActionModel.ModelTransitionInput cfg.model)
    (r1 r2 : Microduck.Reading) (hFit1 : r1.StampsFit) (hFit2 : r2.StampsFit)
    (hEq : microduckAdapter r1 = microduckAdapter r2) :
    (Acorn.V2.AmortizedPlanner.learnAndPlan state input).2.backupsExecuted = cfg.planBudget ∧
      r1 = r2 :=
  ⟨(AcornVerif.V2.ModelPlanWorlds.amortizedPlanner_plansEveryStep_exact state input).1,
   AcornVerif.V2.ModelPlanWorlds.microduckAdapter_injective_certified r1 r2 hFit1 hFit2 hEq⟩

def DiagonalRtuSlice3Certified : Prop :=
  (∀ (x : Binary32), x.Finite → |(numerical32 x : ℝ)| ≤ 32768 →
      (Acorn.PortableTrig.cos x).Finite ∧
        |(numerical32 (Acorn.PortableTrig.cos x) : ℝ) - Real.cos (numerical32 x : ℝ)| ≤
          1 / 1000000 ∧
        (Acorn.PortableTrig.sin x).Finite ∧
        |(numerical32 (Acorn.PortableTrig.sin x) : ℝ) - Real.sin (numerical32 x : ℝ)| ≤
          1 / 1000000) ∧
  (∀ (x : Binary64), x.Finite → |(numerical64 x : ℝ)| ≤ 32768 →
      let sc := Acorn.PortableTrig.sincosWide x
      sc.1.Finite ∧ sc.2.Finite ∧
        |(numerical64 sc.1 : ℝ) - Real.cos (numerical64 x : ℝ)| ≤ 1 / 1000000000 ∧
        |(numerical64 sc.2 : ℝ) - Real.sin (numerical64 x : ℝ)| ≤ 1 / 1000000000 ∧
        |(numerical64 sc.1 : ℝ) ^ 2 + (numerical64 sc.2 : ℝ) ^ 2 - 1| ≤ 5 / 1000000000) ∧
  (∀ (nuLog : Acorn.DiagonalRtu.NuLogParam) (thetaLog : Acorn.DiagonalRtu.ThetaLogParam),
      let dyn := Acorn.DiagonalRtu.UnitDynamics.compute nuLog thetaLog
      dyn.r.Finite ∧ dyn.g.Finite ∧ dyn.phi.Finite ∧ dyn.gamma.Finite ∧
        dyn.dgammaDNuLog.Finite ∧
        0 < numerical64 dyn.r ∧ numerical64 dyn.r ≤ 1 - 1 / 10000 ∧
        (numerical64 dyn.g : ℝ) ^ 2 + (numerical64 dyn.phi : ℝ) ^ 2 ≤
          (1 - 1 / 10000 : ℝ) ^ 2 ∧
        0 < numerical64 dyn.gamma ∧ 0 ≤ numerical64 dyn.dgammaDNuLog) ∧
  (∀ (g phi gamma : ℝ) (xs : ℕ → ℝ) (t : ℕ),
      let full := AcornVerif.V2.DiagonalRtu.linearFullWxTrace g phi gamma xs t
      let half := AcornVerif.V2.DiagonalRtu.linearHalfWxTrace g phi gamma xs t
      full.1 = half.1 ∧ full.2.1 = half.2 ∧ full.2.2.1 = -half.2 ∧ full.2.2.2 = half.1) ∧
  (∀ (units inputDim : Nat),
      (Acorn.DiagonalRtu.linearCheckpointFormat units inputDim).Exact ∧
        (Acorn.DiagonalRtu.nonLinearCheckpointFormat units inputDim).Exact) ∧
  (∀ (act : Acorn.DiagonalRtu.PostActivation) (units inputDim : Nat)
      (params : Acorn.DiagonalRtu.Params units inputDim)
      (state : Acorn.DiagonalRtu.LinearState units inputDim)
      (x : Vector Binary32 inputDim),
      (Acorn.DiagonalRtu.linearStepCosted act params state x).Within (fun _ => 1)
        (11 + 30 * units + 10 * (units * inputDim))) ∧
  (∀ (act : Acorn.DiagonalRtu.RecurrentActivation) (units inputDim : Nat)
      (params : Acorn.DiagonalRtu.Params units inputDim)
      (state : Acorn.DiagonalRtu.NonLinearState units inputDim)
      (x : Vector Binary32 inputDim),
      (Acorn.DiagonalRtu.nonLinearStepCosted act params state x).Within (fun _ => 1)
        (13 + 36 * units + 14 * (units * inputDim))) ∧
  (∀ (units inputDim : Nat) (act : Acorn.DiagonalRtu.PostActivation)
      (params : Acorn.DiagonalRtu.Params units inputDim)
      (s1 s2 : Acorn.DiagonalRtu.LinearState units inputDim)
      (nl1 nl2 : Acorn.DiagonalRtu.NonLinearState units inputDim)
      (stepOut : Acorn.DiagonalRtu.NonLinearStepOutput units)
      (dy1 dy2 : Vector Binary32 units),
      let lb := (Acorn.DiagonalRtu.linearBackward act params s1 dy1 dy2).2
      let nlb := (Acorn.DiagonalRtu.nonLinearBackward params nl1 stepOut dy1 dy2).2
      lb.stopGradientOnPrevState = true ∧ lb.temporalCreditToInput = false ∧
        nlb.stopGradientOnPrevState = true ∧ nlb.temporalCreditToInput = false ∧
        (s1.h1 = s2.h1 → s1.h2 = s2.h2 →
          (Acorn.DiagonalRtu.linearBackward act params s1 dy1 dy2).2.dxInstantaneous =
            (Acorn.DiagonalRtu.linearBackward act params s2 dy1 dy2).2.dxInstantaneous) ∧
        (Acorn.DiagonalRtu.nonLinearBackward params nl1 stepOut dy1 dy2).2.dxInstantaneous =
          (Acorn.DiagonalRtu.nonLinearBackward params nl2 stepOut dy1 dy2).2.dxInstantaneous)

theorem diagonalRtu_slice3_certified : DiagonalRtuSlice3Certified :=
  ⟨AcornVerif.V2.DiagonalRtu.cos_sin_32_error,
   AcornVerif.V2.DiagonalRtu.sincosWide_error_and_unit_circle,
   fun nuLog thetaLog =>
     let h := AcornVerif.V2.DiagonalRtu.unitDynamics_finite_and_contractive nuLog thetaLog
     ⟨h.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1,
      h.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩,
   AcornVerif.V2.DiagonalRtu.linear_cauchy_riemann_trace_equivalence,
   fun units inputDim =>
     ⟨(AcornVerif.V2.DiagonalRtu.linearCheckpoint_roundtrip_and_canonical units inputDim).1,
      (AcornVerif.V2.DiagonalRtu.nonLinearCheckpoint_roundtrip_and_canonical units inputDim).1⟩,
   fun act _ _ params state x =>
     AcornVerif.V2.DiagonalRtu.linearStep_work_linear act params state x,
   fun act _ _ params state x =>
     AcornVerif.V2.DiagonalRtu.nonLinearStep_work_linear act params state x,
   fun _ _ act params s1 s2 nl1 nl2 stepOut dy1 dy2 =>
     AcornVerif.V2.DiagonalRtu.spatialTemporalBoundary_enforced
       act params s1 s2 nl1 nl2 stepOut dy1 dy2⟩

theorem diagonalRtu_layer1_linked (x32 : Binary32) (hxFin : x32.Finite)
    (hxBd : |(numerical32 x32 : ℝ)| ≤ 32768)
    (nuLog : Acorn.DiagonalRtu.NuLogParam) (thetaLog : Acorn.DiagonalRtu.ThetaLogParam)
    {units inputDim : Nat} (actL : Acorn.DiagonalRtu.PostActivation)
    (actN : Acorn.DiagonalRtu.RecurrentActivation)
    (params : Acorn.DiagonalRtu.Params units inputDim)
    (stL : Acorn.DiagonalRtu.LinearState units inputDim)
    (stN : Acorn.DiagonalRtu.NonLinearState units inputDim)
    (x : Vector Binary32 inputDim) :
    (Acorn.PortableTrig.cos x32).Finite ∧
      (Acorn.PortableTrig.sin x32).Finite ∧
      numerical64 (Acorn.DiagonalRtu.UnitDynamics.compute nuLog thetaLog).r ≤ 1 - 1 / 10000 ∧
      (Acorn.DiagonalRtu.linearStepCosted actL params stL x).Within (fun _ => 1)
        (11 + 30 * units + 10 * (units * inputDim)) ∧
      (Acorn.DiagonalRtu.nonLinearStepCosted actN params stN x).Within (fun _ => 1)
        (13 + 36 * units + 14 * (units * inputDim)) :=
  let hTrig := AcornVerif.V2.DiagonalRtu.cos_sin_32_error x32 hxFin hxBd
  let hDyn := AcornVerif.V2.DiagonalRtu.unitDynamics_finite_and_contractive nuLog thetaLog
  ⟨hTrig.1, hTrig.2.2.1, hDyn.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
   AcornVerif.V2.DiagonalRtu.linearStep_work_linear actL params stL x,
   AcornVerif.V2.DiagonalRtu.nonLinearStep_work_linear actN params stN x⟩

def Layer1V2PrimitivesCertified : Prop :=
  RealSwiftTdSlice1Certified ∧
  CompactTrunkSlice2Certified ∧
  DiagonalRtuSlice3Certified ∧
  ModelPlanWorldsSlice4Certified

theorem layer1_v2Primitives_certified : Layer1V2PrimitivesCertified :=
  ⟨realSwiftTd_slice1_certified,
   compactTrunk_slice2_certified,
   diagonalRtu_slice3_certified,
   modelPlanWorlds_slice4_certified⟩

end AcornVerif.Targets.Layer1V2Certificates
