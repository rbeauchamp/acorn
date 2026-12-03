module

public import AcornContracts.Envelope
public import AcornPrimitives.RealSwiftTd
public import AcornPrimitives.CompactTrunk
public import AcornPrimitives.LatentActionModel
public import AcornPrimitives.AmortizedPlanner
public import AcornWorlds.MicroduckAdapter
public import AcornVerif.V2.RealSwiftTd
public import AcornVerif.V2.CompactTrunk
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

end AcornVerif.Targets.Layer1V2Certificates
