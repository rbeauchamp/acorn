module

public import AcornVerif.Intent.Decisions
public import AcornVerif.Intent.DayCycleWorld
public import AcornVerif.Intent.WorldInterfaceImplementation
public import AcornVerif.Intent.OneStreamImplementation
public import AcornVerif.Intent.StreamPostconditionImplementation
public import AcornVerif.Intent.BigClassImplementation
public import AcornVerif.Intent.CsluImplementation
public import AcornVerif.Intent.R2A2CapImplementation
public import AcornVerif.V2.AgentV2Frame2Bridge

@[expose] public section

namespace AcornVerif.Intent.Implementations

open LeanIntent Acorn Acorn.Host AcornVerif.Intent.DayCycle AcornVerif.Intent.Decisions
open AcornVerif.Intent.Frame2Implementation AcornVerif.V2.AgentV2Frame2Bridge

abbrev DayPhaseFn : Type :=
  {config : WorldConfig} → World config → Fin FeatureConstants.dayPhases

def dayView (phase : DayPhaseFn) : DayWorld Unit Action UInt8 Nat :=
  (acornDay standardConfig (World.empty standardConfig) phase).at (World.empty standardConfig)

def dayImplementation : ImplementationVia dayDeliverable dayView where
  subject := @World.dayPhase
  meets := acornStandardDay_meets

def constDayPhase : DayPhaseFn :=
  fun _ => ⟨0, by decide⟩

theorem dayView_refutes_const :
    ¬ dayDeliverable.record.Meets (dayView @constDayPhase) := by
  intro h
  obtain ⟨h1, -⟩ := dayCycle_meets.mp h
  obtain ⟨t, _, ht, _⟩ := exists_night_and_day h1
  simp [dayView, acornDay, DayWorld.at, constDayPhase] at ht

theorem dayView_no_const_impl :
    ¬ ∃ v : ImplementationVia dayDeliverable dayView,
      @Eq DayPhaseFn v.subject @constDayPhase :=
  ImplementationVia.refutes dayView_refutes_const

theorem dayView_nonConstant :
    dayView @constDayPhase ≠ dayView dayImplementation.subject :=
  dayImplementation.nonConstant_of_refuted dayView_refutes_const

def hashAwaiting : AwaitingImplementation hashDeliverable where
  reason := "rbeauchamp/acorn#184"
  stated := by decide

def csluImplementation :
    ImplementationVia csluDeliverable CsluImplementation.csluView where
  subject := Acorn.Cslu.csluKernel
  meets := CsluImplementation.csluKernel_meets_cslu

theorem csluView_refutes_lobotomizedStub :
    ¬ csluDeliverable.record.Meets
      (CsluImplementation.csluView CsluImplementation.lobotomizedStubKernel) :=
  CsluImplementation.csluView_refutes_lobotomizedStub

theorem csluView_no_lobotomizedStub_impl :
    ¬ ∃ v : ImplementationVia csluDeliverable CsluImplementation.csluView,
      @Eq CsluImplementation.CsluKernelFn v.subject
        CsluImplementation.lobotomizedStubKernel :=
  ImplementationVia.refutes csluView_refutes_lobotomizedStub

theorem csluView_nonConstant_lobotomizedStub :
    CsluImplementation.csluView CsluImplementation.lobotomizedStubKernel ≠
      CsluImplementation.csluView csluImplementation.subject :=
  csluImplementation.nonConstant_of_refuted csluView_refutes_lobotomizedStub

theorem csluView_refutes_noOpFactory :
    ¬ csluDeliverable.record.Meets
      (CsluImplementation.csluView CsluImplementation.noOpFactoryKernel) :=
  CsluImplementation.csluView_refutes_noOpFactory

theorem csluView_no_noOpFactory_impl :
    ¬ ∃ v : ImplementationVia csluDeliverable CsluImplementation.csluView,
      @Eq CsluImplementation.CsluKernelFn v.subject
        CsluImplementation.noOpFactoryKernel :=
  ImplementationVia.refutes csluView_refutes_noOpFactory

theorem csluView_nonConstant_noOpFactory :
    CsluImplementation.csluView CsluImplementation.noOpFactoryKernel ≠
      CsluImplementation.csluView csluImplementation.subject :=
  csluImplementation.nonConstant_of_refuted csluView_refutes_noOpFactory

theorem csluView_refutes_mismatchedFactory :
    ¬ csluDeliverable.record.Meets
      (CsluImplementation.csluView CsluImplementation.mismatchedFactoryKernel) :=
  CsluImplementation.csluView_refutes_mismatchedFactory

theorem csluView_no_mismatchedFactory_impl :
    ¬ ∃ v : ImplementationVia csluDeliverable CsluImplementation.csluView,
      @Eq CsluImplementation.CsluKernelFn v.subject
        CsluImplementation.mismatchedFactoryKernel :=
  ImplementationVia.refutes csluView_refutes_mismatchedFactory

theorem csluView_nonConstant_mismatchedFactory :
    CsluImplementation.csluView CsluImplementation.mismatchedFactoryKernel ≠
      CsluImplementation.csluView csluImplementation.subject :=
  csluImplementation.nonConstant_of_refuted csluView_refutes_mismatchedFactory

theorem csluView_refutes_cFloorLeak :
    ¬ csluDeliverable.record.Meets
      (CsluImplementation.csluView CsluImplementation.cFloorLeakKernel) :=
  CsluImplementation.csluView_refutes_cFloorLeak

theorem csluView_no_cFloorLeak_impl :
    ¬ ∃ v : ImplementationVia csluDeliverable CsluImplementation.csluView,
      @Eq CsluImplementation.CsluKernelFn v.subject
        CsluImplementation.cFloorLeakKernel :=
  ImplementationVia.refutes csluView_refutes_cFloorLeak

theorem csluView_nonConstant_cFloorLeak :
    CsluImplementation.csluView CsluImplementation.cFloorLeakKernel ≠
      CsluImplementation.csluView csluImplementation.subject :=
  csluImplementation.nonConstant_of_refuted csluView_refutes_cFloorLeak

theorem csluView_refutes_instantDropScale :
    ¬ csluDeliverable.record.Meets
      (CsluImplementation.csluView CsluImplementation.instantDropScaleKernel) :=
  CsluImplementation.csluView_refutes_instantDropScale

theorem csluView_no_instantDropScale_impl :
    ¬ ∃ v : ImplementationVia csluDeliverable CsluImplementation.csluView,
      @Eq CsluImplementation.CsluKernelFn v.subject
        CsluImplementation.instantDropScaleKernel :=
  ImplementationVia.refutes csluView_refutes_instantDropScale

theorem csluView_nonConstant_instantDropScale :
    CsluImplementation.csluView CsluImplementation.instantDropScaleKernel ≠
      CsluImplementation.csluView csluImplementation.subject :=
  csluImplementation.nonConstant_of_refuted csluView_refutes_instantDropScale

theorem csluView_refutes_frozenScale :
    ¬ csluDeliverable.record.Meets
      (CsluImplementation.csluView CsluImplementation.frozenScaleKernel) :=
  CsluImplementation.csluView_refutes_frozenScale

theorem csluView_no_frozenScale_impl :
    ¬ ∃ v : ImplementationVia csluDeliverable CsluImplementation.csluView,
      @Eq CsluImplementation.CsluKernelFn v.subject
        CsluImplementation.frozenScaleKernel :=
  ImplementationVia.refutes csluView_refutes_frozenScale

theorem csluView_nonConstant_frozenScale :
    CsluImplementation.csluView CsluImplementation.frozenScaleKernel ≠
      CsluImplementation.csluView csluImplementation.subject :=
  csluImplementation.nonConstant_of_refuted csluView_refutes_frozenScale

theorem csluView_refutes_hardcodedLvScale :
    ¬ csluDeliverable.record.Meets
      (CsluImplementation.csluView CsluImplementation.hardcodedLvScaleKernel) :=
  CsluImplementation.csluView_refutes_hardcodedLvScale

theorem csluView_no_hardcodedLvScale_impl :
    ¬ ∃ v : ImplementationVia csluDeliverable CsluImplementation.csluView,
      @Eq CsluImplementation.CsluKernelFn v.subject
        CsluImplementation.hardcodedLvScaleKernel :=
  ImplementationVia.refutes csluView_refutes_hardcodedLvScale

theorem csluView_nonConstant_hardcodedLvScale :
    CsluImplementation.csluView CsluImplementation.hardcodedLvScaleKernel ≠
      CsluImplementation.csluView csluImplementation.subject :=
  csluImplementation.nonConstant_of_refuted csluView_refutes_hardcodedLvScale

theorem csluView_refutes_noRtrl :
    ¬ csluDeliverable.record.Meets
      (CsluImplementation.csluView CsluImplementation.noRtrlKernel) :=
  CsluImplementation.csluView_refutes_noRtrl

theorem csluView_no_noRtrl_impl :
    ¬ ∃ v : ImplementationVia csluDeliverable CsluImplementation.csluView,
      @Eq CsluImplementation.CsluKernelFn v.subject
        CsluImplementation.noRtrlKernel :=
  ImplementationVia.refutes csluView_refutes_noRtrl

theorem csluView_nonConstant_noRtrl :
    CsluImplementation.csluView CsluImplementation.noRtrlKernel ≠
      CsluImplementation.csluView csluImplementation.subject :=
  csluImplementation.nonConstant_of_refuted csluView_refutes_noRtrl

theorem csluView_refutes_noGate :
    ¬ csluDeliverable.record.Meets
      (CsluImplementation.csluView CsluImplementation.noGateKernel) :=
  CsluImplementation.csluView_refutes_noGate

theorem csluView_no_noGate_impl :
    ¬ ∃ v : ImplementationVia csluDeliverable CsluImplementation.csluView,
      @Eq CsluImplementation.CsluKernelFn v.subject
        CsluImplementation.noGateKernel :=
  ImplementationVia.refutes csluView_refutes_noGate

theorem csluView_nonConstant_noGate :
    CsluImplementation.csluView CsluImplementation.noGateKernel ≠
      CsluImplementation.csluView csluImplementation.subject :=
  csluImplementation.nonConstant_of_refuted csluView_refutes_noGate

theorem csluView_refutes_unboundedBias :
    ¬ csluDeliverable.record.Meets
      (CsluImplementation.csluView CsluImplementation.unboundedBiasKernel) :=
  CsluImplementation.csluView_refutes_unboundedBias

theorem csluView_no_unboundedBias_impl :
    ¬ ∃ v : ImplementationVia csluDeliverable CsluImplementation.csluView,
      @Eq CsluImplementation.CsluKernelFn v.subject
        CsluImplementation.unboundedBiasKernel :=
  ImplementationVia.refutes csluView_refutes_unboundedBias

theorem csluView_nonConstant_unboundedBias :
    CsluImplementation.csluView CsluImplementation.unboundedBiasKernel ≠
      CsluImplementation.csluView csluImplementation.subject :=
  csluImplementation.nonConstant_of_refuted csluView_refutes_unboundedBias

theorem csluView_refutes_noDebias :
    ¬ csluDeliverable.record.Meets
      (CsluImplementation.csluView CsluImplementation.noDebiasKernel) :=
  CsluImplementation.csluView_refutes_noDebias

theorem csluView_no_noDebias_impl :
    ¬ ∃ v : ImplementationVia csluDeliverable CsluImplementation.csluView,
      @Eq CsluImplementation.CsluKernelFn v.subject
        CsluImplementation.noDebiasKernel :=
  ImplementationVia.refutes csluView_refutes_noDebias

theorem csluView_nonConstant_noDebias :
    CsluImplementation.csluView CsluImplementation.noDebiasKernel ≠
      CsluImplementation.csluView csluImplementation.subject :=
  csluImplementation.nonConstant_of_refuted csluView_refutes_noDebias

theorem csluView_refutes_noNullFloor :
    ¬ csluDeliverable.record.Meets
      (CsluImplementation.csluView CsluImplementation.noNullFloorKernel) :=
  CsluImplementation.csluView_refutes_noNullFloor

theorem csluView_no_noNullFloor_impl :
    ¬ ∃ v : ImplementationVia csluDeliverable CsluImplementation.csluView,
      @Eq CsluImplementation.CsluKernelFn v.subject
        CsluImplementation.noNullFloorKernel :=
  ImplementationVia.refutes csluView_refutes_noNullFloor

theorem csluView_nonConstant_noNullFloor :
    CsluImplementation.csluView CsluImplementation.noNullFloorKernel ≠
      CsluImplementation.csluView csluImplementation.subject :=
  csluImplementation.nonConstant_of_refuted csluView_refutes_noNullFloor

theorem csluView_refutes_badSlotRewire :
    ¬ csluDeliverable.record.Meets
      (CsluImplementation.csluView CsluImplementation.badSlotRewireKernel) :=
  CsluImplementation.csluView_refutes_badSlotRewire

theorem csluView_no_badSlotRewire_impl :
    ¬ ∃ v : ImplementationVia csluDeliverable CsluImplementation.csluView,
      @Eq CsluImplementation.CsluKernelFn v.subject
        CsluImplementation.badSlotRewireKernel :=
  ImplementationVia.refutes csluView_refutes_badSlotRewire

theorem csluView_nonConstant_badSlotRewire :
    CsluImplementation.csluView CsluImplementation.badSlotRewireKernel ≠
      CsluImplementation.csluView csluImplementation.subject :=
  csluImplementation.nonConstant_of_refuted csluView_refutes_badSlotRewire

theorem csluView_refutes_nanPass :
    ¬ csluDeliverable.record.Meets
      (CsluImplementation.csluView CsluImplementation.nanPassKernel) :=
  CsluImplementation.csluView_refutes_nanPass

theorem csluView_no_nanPass_impl :
    ¬ ∃ v : ImplementationVia csluDeliverable CsluImplementation.csluView,
      @Eq CsluImplementation.CsluKernelFn v.subject
        CsluImplementation.nanPassKernel :=
  ImplementationVia.refutes csluView_refutes_nanPass

theorem csluView_nonConstant_nanPass :
    CsluImplementation.csluView CsluImplementation.nanPassKernel ≠
      CsluImplementation.csluView csluImplementation.subject :=
  csluImplementation.nonConstant_of_refuted csluView_refutes_nanPass

theorem csluView_refutes_badTieWindow :
    ¬ csluDeliverable.record.Meets
      (CsluImplementation.csluView CsluImplementation.badTieWindowKernel) :=
  CsluImplementation.csluView_refutes_badTieWindow

theorem csluView_no_badTieWindow_impl :
    ¬ ∃ v : ImplementationVia csluDeliverable CsluImplementation.csluView,
      @Eq CsluImplementation.CsluKernelFn v.subject
        CsluImplementation.badTieWindowKernel :=
  ImplementationVia.refutes csluView_refutes_badTieWindow

theorem csluView_nonConstant_badTieWindow :
    CsluImplementation.csluView CsluImplementation.badTieWindowKernel ≠
      CsluImplementation.csluView csluImplementation.subject :=
  csluImplementation.nonConstant_of_refuted csluView_refutes_badTieWindow

theorem csluView_refutes_zeroWork :
    ¬ csluDeliverable.record.Meets
      (CsluImplementation.csluView CsluImplementation.zeroWorkEnvelopeKernel) :=
  CsluImplementation.csluView_refutes_zeroWork

theorem csluView_no_zeroWork_impl :
    ¬ ∃ v : ImplementationVia csluDeliverable CsluImplementation.csluView,
      @Eq CsluImplementation.CsluKernelFn v.subject
        CsluImplementation.zeroWorkEnvelopeKernel :=
  ImplementationVia.refutes csluView_refutes_zeroWork

theorem csluView_nonConstant_zeroWork :
    CsluImplementation.csluView CsluImplementation.zeroWorkEnvelopeKernel ≠
      CsluImplementation.csluView csluImplementation.subject :=
  csluImplementation.nonConstant_of_refuted csluView_refutes_zeroWork

theorem csluView_refutes_dupSlotIndices :
    ¬ csluDeliverable.record.Meets
      (CsluImplementation.csluView CsluImplementation.duplicateSlotIndicesKernel) :=
  CsluImplementation.csluView_refutes_dupSlotIndices

theorem csluView_no_dupSlotIndices_impl :
    ¬ ∃ v : ImplementationVia csluDeliverable CsluImplementation.csluView,
      @Eq CsluImplementation.CsluKernelFn v.subject
        CsluImplementation.duplicateSlotIndicesKernel :=
  ImplementationVia.refutes csluView_refutes_dupSlotIndices

theorem csluView_nonConstant_dupSlotIndices :
    CsluImplementation.csluView CsluImplementation.duplicateSlotIndicesKernel ≠
      CsluImplementation.csluView csluImplementation.subject :=
  csluImplementation.nonConstant_of_refuted csluView_refutes_dupSlotIndices

theorem csluView_refutes_unweightedStepScale :
    ¬ csluDeliverable.record.Meets
      (CsluImplementation.csluView CsluImplementation.unweightedStepScaleKernel) :=
  CsluImplementation.csluView_refutes_unweightedStepScale

theorem csluView_no_unweightedStepScale_impl :
    ¬ ∃ v : ImplementationVia csluDeliverable CsluImplementation.csluView,
      @Eq CsluImplementation.CsluKernelFn v.subject
        CsluImplementation.unweightedStepScaleKernel :=
  ImplementationVia.refutes csluView_refutes_unweightedStepScale

theorem csluView_nonConstant_unweightedStepScale :
    CsluImplementation.csluView CsluImplementation.unweightedStepScaleKernel ≠
      CsluImplementation.csluView csluImplementation.subject :=
  csluImplementation.nonConstant_of_refuted csluView_refutes_unweightedStepScale

theorem csluView_refutes_signOnlyNormStep :
    ¬ csluDeliverable.record.Meets
      (CsluImplementation.csluView CsluImplementation.signOnlyNormStepKernel) :=
  CsluImplementation.csluView_refutes_signOnlyNormStep

theorem csluView_no_signOnlyNormStep_impl :
    ¬ ∃ v : ImplementationVia csluDeliverable CsluImplementation.csluView,
      @Eq CsluImplementation.CsluKernelFn v.subject
        CsluImplementation.signOnlyNormStepKernel :=
  ImplementationVia.refutes csluView_refutes_signOnlyNormStep

theorem csluView_nonConstant_signOnlyNormStep :
    CsluImplementation.csluView CsluImplementation.signOnlyNormStepKernel ≠
      CsluImplementation.csluView csluImplementation.subject :=
  csluImplementation.nonConstant_of_refuted csluView_refutes_signOnlyNormStep

def r2a2CapImplementation :
    ImplementationVia r2a2CapDeliverable R2A2CapImplementation.r2a2CapView where
  subject := Acorn.R2A2Cap.r2a2CapKernel
  meets := R2A2CapImplementation.r2a2CapKernel_meets_r2a2Cap

theorem r2a2CapView_refutes_lobotomizedStub :
    ¬ r2a2CapDeliverable.record.Meets
      (R2A2CapImplementation.r2a2CapView R2A2CapImplementation.lobotomizedStubKernel) :=
  R2A2CapImplementation.r2a2CapView_refutes_lobotomizedStub

theorem r2a2CapView_no_lobotomizedStub_impl :
    ¬ ∃ v : ImplementationVia r2a2CapDeliverable R2A2CapImplementation.r2a2CapView,
      @Eq R2A2CapImplementation.R2A2CapKernelFn v.subject
        R2A2CapImplementation.lobotomizedStubKernel :=
  ImplementationVia.refutes r2a2CapView_refutes_lobotomizedStub

theorem r2a2CapView_nonConstant_lobotomizedStub :
    R2A2CapImplementation.r2a2CapView R2A2CapImplementation.lobotomizedStubKernel ≠
      R2A2CapImplementation.r2a2CapView r2a2CapImplementation.subject :=
  r2a2CapImplementation.nonConstant_of_refuted r2a2CapView_refutes_lobotomizedStub

theorem r2a2CapView_refutes_noOpFactory :
    ¬ r2a2CapDeliverable.record.Meets
      (R2A2CapImplementation.r2a2CapView R2A2CapImplementation.noOpFactoryKernel) :=
  R2A2CapImplementation.r2a2CapView_refutes_noOpFactory

theorem r2a2CapView_no_noOpFactory_impl :
    ¬ ∃ v : ImplementationVia r2a2CapDeliverable R2A2CapImplementation.r2a2CapView,
      @Eq R2A2CapImplementation.R2A2CapKernelFn v.subject
        R2A2CapImplementation.noOpFactoryKernel :=
  ImplementationVia.refutes r2a2CapView_refutes_noOpFactory

theorem r2a2CapView_nonConstant_noOpFactory :
    R2A2CapImplementation.r2a2CapView R2A2CapImplementation.noOpFactoryKernel ≠
      R2A2CapImplementation.r2a2CapView r2a2CapImplementation.subject :=
  r2a2CapImplementation.nonConstant_of_refuted r2a2CapView_refutes_noOpFactory

theorem r2a2CapView_refutes_mismatchedFactory :
    ¬ r2a2CapDeliverable.record.Meets
      (R2A2CapImplementation.r2a2CapView R2A2CapImplementation.mismatchedFactoryKernel) :=
  R2A2CapImplementation.r2a2CapView_refutes_mismatchedFactory

theorem r2a2CapView_no_mismatchedFactory_impl :
    ¬ ∃ v : ImplementationVia r2a2CapDeliverable R2A2CapImplementation.r2a2CapView,
      @Eq R2A2CapImplementation.R2A2CapKernelFn v.subject
        R2A2CapImplementation.mismatchedFactoryKernel :=
  ImplementationVia.refutes r2a2CapView_refutes_mismatchedFactory

theorem r2a2CapView_nonConstant_mismatchedFactory :
    R2A2CapImplementation.r2a2CapView R2A2CapImplementation.mismatchedFactoryKernel ≠
      R2A2CapImplementation.r2a2CapView r2a2CapImplementation.subject :=
  r2a2CapImplementation.nonConstant_of_refuted r2a2CapView_refutes_mismatchedFactory

theorem r2a2CapView_refutes_constStepSize :
    ¬ r2a2CapDeliverable.record.Meets
      (R2A2CapImplementation.r2a2CapView R2A2CapImplementation.constStepSizeKernel) :=
  R2A2CapImplementation.r2a2CapView_refutes_constStepSize

theorem r2a2CapView_no_constStepSize_impl :
    ¬ ∃ v : ImplementationVia r2a2CapDeliverable R2A2CapImplementation.r2a2CapView,
      @Eq R2A2CapImplementation.R2A2CapKernelFn v.subject
        R2A2CapImplementation.constStepSizeKernel :=
  ImplementationVia.refutes r2a2CapView_refutes_constStepSize

theorem r2a2CapView_nonConstant_constStepSize :
    R2A2CapImplementation.r2a2CapView R2A2CapImplementation.constStepSizeKernel ≠
      R2A2CapImplementation.r2a2CapView r2a2CapImplementation.subject :=
  r2a2CapImplementation.nonConstant_of_refuted r2a2CapView_refutes_constStepSize

theorem r2a2CapView_refutes_nanPass :
    ¬ r2a2CapDeliverable.record.Meets
      (R2A2CapImplementation.r2a2CapView R2A2CapImplementation.nanPassKernel) :=
  R2A2CapImplementation.r2a2CapView_refutes_nanPass

theorem r2a2CapView_no_nanPass_impl :
    ¬ ∃ v : ImplementationVia r2a2CapDeliverable R2A2CapImplementation.r2a2CapView,
      @Eq R2A2CapImplementation.R2A2CapKernelFn v.subject
        R2A2CapImplementation.nanPassKernel :=
  ImplementationVia.refutes r2a2CapView_refutes_nanPass

theorem r2a2CapView_nonConstant_nanPass :
    R2A2CapImplementation.r2a2CapView R2A2CapImplementation.nanPassKernel ≠
      R2A2CapImplementation.r2a2CapView r2a2CapImplementation.subject :=
  r2a2CapImplementation.nonConstant_of_refuted r2a2CapView_refutes_nanPass

theorem r2a2CapView_refutes_uncappedBeta :
    ¬ r2a2CapDeliverable.record.Meets
      (R2A2CapImplementation.r2a2CapView R2A2CapImplementation.uncappedBetaKernel) :=
  R2A2CapImplementation.r2a2CapView_refutes_uncappedBeta

theorem r2a2CapView_no_uncappedBeta_impl :
    ¬ ∃ v : ImplementationVia r2a2CapDeliverable R2A2CapImplementation.r2a2CapView,
      @Eq R2A2CapImplementation.R2A2CapKernelFn v.subject
        R2A2CapImplementation.uncappedBetaKernel :=
  ImplementationVia.refutes r2a2CapView_refutes_uncappedBeta

theorem r2a2CapView_nonConstant_uncappedBeta :
    R2A2CapImplementation.r2a2CapView R2A2CapImplementation.uncappedBetaKernel ≠
      R2A2CapImplementation.r2a2CapView r2a2CapImplementation.subject :=
  r2a2CapImplementation.nonConstant_of_refuted r2a2CapView_refutes_uncappedBeta

theorem r2a2CapView_refutes_frozenBeta :
    ¬ r2a2CapDeliverable.record.Meets
      (R2A2CapImplementation.r2a2CapView R2A2CapImplementation.frozenBetaKernel) :=
  R2A2CapImplementation.r2a2CapView_refutes_frozenBeta

theorem r2a2CapView_no_frozenBeta_impl :
    ¬ ∃ v : ImplementationVia r2a2CapDeliverable R2A2CapImplementation.r2a2CapView,
      @Eq R2A2CapImplementation.R2A2CapKernelFn v.subject
        R2A2CapImplementation.frozenBetaKernel :=
  ImplementationVia.refutes r2a2CapView_refutes_frozenBeta

theorem r2a2CapView_nonConstant_frozenBeta :
    R2A2CapImplementation.r2a2CapView R2A2CapImplementation.frozenBetaKernel ≠
      R2A2CapImplementation.r2a2CapView r2a2CapImplementation.subject :=
  r2a2CapImplementation.nonConstant_of_refuted r2a2CapView_refutes_frozenBeta

theorem r2a2CapView_refutes_meanUtil :
    ¬ r2a2CapDeliverable.record.Meets
      (R2A2CapImplementation.r2a2CapView R2A2CapImplementation.meanUtilKernel) :=
  R2A2CapImplementation.r2a2CapView_refutes_meanUtil

theorem r2a2CapView_no_meanUtil_impl :
    ¬ ∃ v : ImplementationVia r2a2CapDeliverable R2A2CapImplementation.r2a2CapView,
      @Eq R2A2CapImplementation.R2A2CapKernelFn v.subject
        R2A2CapImplementation.meanUtilKernel :=
  ImplementationVia.refutes r2a2CapView_refutes_meanUtil

theorem r2a2CapView_nonConstant_meanUtil :
    R2A2CapImplementation.r2a2CapView R2A2CapImplementation.meanUtilKernel ≠
      R2A2CapImplementation.r2a2CapView r2a2CapImplementation.subject :=
  r2a2CapImplementation.nonConstant_of_refuted r2a2CapView_refutes_meanUtil

theorem r2a2CapView_refutes_thresholdGt :
    ¬ r2a2CapDeliverable.record.Meets
      (R2A2CapImplementation.r2a2CapView R2A2CapImplementation.thresholdGtKernel) :=
  R2A2CapImplementation.r2a2CapView_refutes_thresholdGt

theorem r2a2CapView_no_thresholdGt_impl :
    ¬ ∃ v : ImplementationVia r2a2CapDeliverable R2A2CapImplementation.r2a2CapView,
      @Eq R2A2CapImplementation.R2A2CapKernelFn v.subject
        R2A2CapImplementation.thresholdGtKernel :=
  ImplementationVia.refutes r2a2CapView_refutes_thresholdGt

theorem r2a2CapView_nonConstant_thresholdGt :
    R2A2CapImplementation.r2a2CapView R2A2CapImplementation.thresholdGtKernel ≠
      R2A2CapImplementation.r2a2CapView r2a2CapImplementation.subject :=
  r2a2CapImplementation.nonConstant_of_refuted r2a2CapView_refutes_thresholdGt

theorem r2a2CapView_refutes_frozenGt :
    ¬ r2a2CapDeliverable.record.Meets
      (R2A2CapImplementation.r2a2CapView R2A2CapImplementation.frozenGtKernel) :=
  R2A2CapImplementation.r2a2CapView_refutes_frozenGt

theorem r2a2CapView_no_frozenGt_impl :
    ¬ ∃ v : ImplementationVia r2a2CapDeliverable R2A2CapImplementation.r2a2CapView,
      @Eq R2A2CapImplementation.R2A2CapKernelFn v.subject
        R2A2CapImplementation.frozenGtKernel :=
  ImplementationVia.refutes r2a2CapView_refutes_frozenGt

theorem r2a2CapView_nonConstant_frozenGt :
    R2A2CapImplementation.r2a2CapView R2A2CapImplementation.frozenGtKernel ≠
      R2A2CapImplementation.r2a2CapView r2a2CapImplementation.subject :=
  r2a2CapImplementation.nonConstant_of_refuted r2a2CapView_refutes_frozenGt

theorem r2a2CapView_refutes_badBiasTransfer :
    ¬ r2a2CapDeliverable.record.Meets
      (R2A2CapImplementation.r2a2CapView R2A2CapImplementation.badBiasTransferKernel) :=
  R2A2CapImplementation.r2a2CapView_refutes_badBiasTransfer

theorem r2a2CapView_no_badBiasTransfer_impl :
    ¬ ∃ v : ImplementationVia r2a2CapDeliverable R2A2CapImplementation.r2a2CapView,
      @Eq R2A2CapImplementation.R2A2CapKernelFn v.subject
        R2A2CapImplementation.badBiasTransferKernel :=
  ImplementationVia.refutes r2a2CapView_refutes_badBiasTransfer

theorem r2a2CapView_nonConstant_badBiasTransfer :
    R2A2CapImplementation.r2a2CapView R2A2CapImplementation.badBiasTransferKernel ≠
      R2A2CapImplementation.r2a2CapView r2a2CapImplementation.subject :=
  r2a2CapImplementation.nonConstant_of_refuted r2a2CapView_refutes_badBiasTransfer

theorem r2a2CapView_refutes_badTieWindow :
    ¬ r2a2CapDeliverable.record.Meets
      (R2A2CapImplementation.r2a2CapView R2A2CapImplementation.badTieWindowKernel) :=
  R2A2CapImplementation.r2a2CapView_refutes_badTieWindow

theorem r2a2CapView_no_badTieWindow_impl :
    ¬ ∃ v : ImplementationVia r2a2CapDeliverable R2A2CapImplementation.r2a2CapView,
      @Eq R2A2CapImplementation.R2A2CapKernelFn v.subject
        R2A2CapImplementation.badTieWindowKernel :=
  ImplementationVia.refutes r2a2CapView_refutes_badTieWindow

theorem r2a2CapView_nonConstant_badTieWindow :
    R2A2CapImplementation.r2a2CapView R2A2CapImplementation.badTieWindowKernel ≠
      R2A2CapImplementation.r2a2CapView r2a2CapImplementation.subject :=
  r2a2CapImplementation.nonConstant_of_refuted r2a2CapView_refutes_badTieWindow

theorem r2a2CapView_refutes_zeroWork :
    ¬ r2a2CapDeliverable.record.Meets
      (R2A2CapImplementation.r2a2CapView R2A2CapImplementation.zeroWorkEnvelopeKernel) :=
  R2A2CapImplementation.r2a2CapView_refutes_zeroWork

theorem r2a2CapView_no_zeroWork_impl :
    ¬ ∃ v : ImplementationVia r2a2CapDeliverable R2A2CapImplementation.r2a2CapView,
      @Eq R2A2CapImplementation.R2A2CapKernelFn v.subject
        R2A2CapImplementation.zeroWorkEnvelopeKernel :=
  ImplementationVia.refutes r2a2CapView_refutes_zeroWork

theorem r2a2CapView_nonConstant_zeroWork :
    R2A2CapImplementation.r2a2CapView R2A2CapImplementation.zeroWorkEnvelopeKernel ≠
      R2A2CapImplementation.r2a2CapView r2a2CapImplementation.subject :=
  r2a2CapImplementation.nonConstant_of_refuted r2a2CapView_refutes_zeroWork

theorem r2a2CapView_refutes_dupFanIn :
    ¬ r2a2CapDeliverable.record.Meets
      (R2A2CapImplementation.r2a2CapView R2A2CapImplementation.duplicateFanInKernel) :=
  R2A2CapImplementation.r2a2CapView_refutes_dupFanIn

theorem r2a2CapView_no_dupFanIn_impl :
    ¬ ∃ v : ImplementationVia r2a2CapDeliverable R2A2CapImplementation.r2a2CapView,
      @Eq R2A2CapImplementation.R2A2CapKernelFn v.subject
        R2A2CapImplementation.duplicateFanInKernel :=
  ImplementationVia.refutes r2a2CapView_refutes_dupFanIn

theorem r2a2CapView_nonConstant_dupFanIn :
    R2A2CapImplementation.r2a2CapView R2A2CapImplementation.duplicateFanInKernel ≠
      R2A2CapImplementation.r2a2CapView r2a2CapImplementation.subject :=
  r2a2CapImplementation.nonConstant_of_refuted r2a2CapView_refutes_dupFanIn

def bigClass10Implementation :
    ImplementationVia bigClass10Deliverable BigClassImplementation.bigClass10View where
  subject := @Acorn.Host.World.step
  meets := BigClassImplementation.worldStep_meets_bigClass10

theorem bigClass10View_refutes_const :
    ¬ bigClass10Deliverable.record.Meets
      (BigClassImplementation.bigClass10View @BigClassImplementation.constNoOpWorldStep) :=
  BigClassImplementation.bigClass10View_refutes_const

theorem bigClass10View_no_const_impl :
    ¬ ∃ v : ImplementationVia bigClass10Deliverable BigClassImplementation.bigClass10View,
      @Eq BigClassImplementation.WorldStepFn v.subject
        @BigClassImplementation.constNoOpWorldStep :=
  ImplementationVia.refutes bigClass10View_refutes_const

theorem bigClass10View_nonConstant :
    BigClassImplementation.bigClass10View @BigClassImplementation.constNoOpWorldStep ≠
      BigClassImplementation.bigClass10View bigClass10Implementation.subject :=
  bigClass10Implementation.nonConstant_of_refuted bigClass10View_refutes_const

theorem bigClass10View_refutes_wrongDone :
    ¬ bigClass10Deliverable.record.Meets
      (BigClassImplementation.bigClass10View @BigClassImplementation.wrongDoneWorldStep) :=
  BigClassImplementation.bigClass10View_refutes_wrongDone

theorem bigClass10View_no_wrongDone_impl :
    ¬ ∃ v : ImplementationVia bigClass10Deliverable BigClassImplementation.bigClass10View,
      @Eq BigClassImplementation.WorldStepFn v.subject
        @BigClassImplementation.wrongDoneWorldStep :=
  ImplementationVia.refutes bigClass10View_refutes_wrongDone

theorem bigClass10View_nonConstant_wrongDone :
    BigClassImplementation.bigClass10View @BigClassImplementation.wrongDoneWorldStep ≠
      BigClassImplementation.bigClass10View bigClass10Implementation.subject :=
  bigClass10Implementation.nonConstant_of_refuted bigClass10View_refutes_wrongDone

abbrev WireFactoryFn : Type :=
  Acorn.Wire.PolyWireFactory Acorn.V2.Agent.WireState

def frame2View (factory : WireFactoryFn) : AcornVerif.Intent.Frame2.Evaluation :=
  wireFactoryExpectedRegretView Acorn.V2.Agent.WireState v2WireProbeEnvelope
    defaultProbeIntentSeedDist (1 / 4) factory

def frame2Implementation : ImplementationVia frame2Deliverable frame2View where
  subject := Acorn.V2.Agent.v2WireFactory
  meets := v2WireFactory_meets_frame2_expectedRegret

def constV2WireFactory : WireFactoryFn :=
  constWireFactory Acorn.V2.Agent.WireState
    (fun w seed => Acorn.V2.Agent.State.initial (Acorn.V2.Agent.AgentConfig.forWire w) seed)
    Acorn.V2.Agent.v2WireFactory.envelope

theorem frame2View_refutes_const :
    ¬ frame2Deliverable.record.Meets (frame2View constV2WireFactory) :=
  wireFactoryExpectedRegretView_refutes_const v2WireProbeEnvelope defaultProbeIntentSeedDist
    (boundVal := (1 / 4 : Rat)) (by norm_num)
    (fun w seed => Acorn.V2.Agent.State.initial (Acorn.V2.Agent.AgentConfig.forWire w) seed)
    Acorn.V2.Agent.v2WireFactory.envelope

theorem frame2View_no_const_impl :
    ¬ ∃ v : ImplementationVia frame2Deliverable frame2View,
      @Eq WireFactoryFn v.subject constV2WireFactory :=
  ImplementationVia.refutes frame2View_refutes_const

theorem frame2View_nonConstant :
    frame2View constV2WireFactory ≠ frame2View frame2Implementation.subject :=
  frame2Implementation.nonConstant_of_refuted frame2View_refutes_const

def worldInterfaceImplementation :
    ImplementationVia worldInterfaceDeliverable
      WorldInterfaceImplementation.worldInterfaceView where
  subject := Acorn.V2.Agent.v2WireFactory
  meets := WorldInterfaceImplementation.v2WireFactory_meets_worldInterface

theorem worldInterfaceView_refutes_const :
    ¬ worldInterfaceDeliverable.record.Meets
      (WorldInterfaceImplementation.worldInterfaceView
        WorldInterfaceImplementation.constAction0WireFactory) :=
  WorldInterfaceImplementation.worldInterfaceView_refutes_const

theorem worldInterfaceView_no_const_impl :
    ¬ ∃ v : ImplementationVia worldInterfaceDeliverable
        WorldInterfaceImplementation.worldInterfaceView,
      @Eq WireFactoryFn v.subject WorldInterfaceImplementation.constAction0WireFactory :=
  ImplementationVia.refutes worldInterfaceView_refutes_const

theorem worldInterfaceView_nonConstant :
    WorldInterfaceImplementation.worldInterfaceView
        WorldInterfaceImplementation.constAction0WireFactory ≠
      WorldInterfaceImplementation.worldInterfaceView worldInterfaceImplementation.subject :=
  worldInterfaceImplementation.nonConstant_of_refuted worldInterfaceView_refutes_const

def oneStreamImplementation :
    ImplementationVia oneStreamDeliverable OneStreamImplementation.oneStreamView where
  subject := Acorn.V2.Agent.v2WireFactory
  meets := OneStreamImplementation.v2WireFactory_meets_oneStream

theorem oneStreamView_refutes_bad :
    ¬ oneStreamDeliverable.record.Meets
      (OneStreamImplementation.oneStreamView OneStreamImplementation.badV2WireFactory) :=
  OneStreamImplementation.oneStreamView_refutes_bad

theorem oneStreamView_no_bad_impl :
    ¬ ∃ v : ImplementationVia oneStreamDeliverable OneStreamImplementation.oneStreamView,
      @Eq WireFactoryFn v.subject OneStreamImplementation.badV2WireFactory :=
  ImplementationVia.refutes oneStreamView_refutes_bad

theorem oneStreamView_nonConstant :
    OneStreamImplementation.oneStreamView OneStreamImplementation.badV2WireFactory ≠
      OneStreamImplementation.oneStreamView oneStreamImplementation.subject :=
  oneStreamImplementation.nonConstant_of_refuted oneStreamView_refutes_bad

theorem oneStreamView_refutes_zeroWorkEnvelope :
    ¬ oneStreamDeliverable.record.Meets
      (OneStreamImplementation.oneStreamView
        OneStreamImplementation.zeroWorkEnvelopeV2WireFactory) :=
  OneStreamImplementation.oneStreamView_refutes_zeroWorkEnvelope

theorem oneStreamView_nonConstant_zeroWorkEnvelope :
    OneStreamImplementation.oneStreamView
        OneStreamImplementation.zeroWorkEnvelopeV2WireFactory ≠
      OneStreamImplementation.oneStreamView oneStreamImplementation.subject :=
  oneStreamImplementation.nonConstant_of_refuted oneStreamView_refutes_zeroWorkEnvelope

theorem oneStreamView_refutes_fakePlanDecrement :
    ¬ oneStreamDeliverable.record.Meets
      (OneStreamImplementation.oneStreamView
        OneStreamImplementation.fakePlanDecrementV2WireFactory) :=
  OneStreamImplementation.oneStreamView_refutes_fakePlanDecrement

theorem oneStreamView_nonConstant_fakePlanDecrement :
    OneStreamImplementation.oneStreamView
        OneStreamImplementation.fakePlanDecrementV2WireFactory ≠
      OneStreamImplementation.oneStreamView oneStreamImplementation.subject :=
  oneStreamImplementation.nonConstant_of_refuted oneStreamView_refutes_fakePlanDecrement

theorem oneStreamView_refutes_counterStub :
    ¬ oneStreamDeliverable.record.Meets
      (OneStreamImplementation.oneStreamView
        OneStreamImplementation.counterStubV2WireFactory) :=
  OneStreamImplementation.oneStreamView_refutes_counterStub

theorem oneStreamView_nonConstant_counterStub :
    OneStreamImplementation.oneStreamView
        OneStreamImplementation.counterStubV2WireFactory ≠
      OneStreamImplementation.oneStreamView oneStreamImplementation.subject :=
  oneStreamImplementation.nonConstant_of_refuted oneStreamView_refutes_counterStub

theorem oneStreamView_refutes_hiddenResetKeepPrev :
    ¬ oneStreamDeliverable.record.Meets
      (OneStreamImplementation.oneStreamView
        OneStreamImplementation.hiddenResetKeepPrevV2WireFactory) :=
  OneStreamImplementation.oneStreamView_refutes_hiddenResetKeepPrev

theorem oneStreamView_nonConstant_hiddenResetKeepPrev :
    OneStreamImplementation.oneStreamView
        OneStreamImplementation.hiddenResetKeepPrevV2WireFactory ≠
      OneStreamImplementation.oneStreamView oneStreamImplementation.subject :=
  oneStreamImplementation.nonConstant_of_refuted oneStreamView_refutes_hiddenResetKeepPrev

theorem oneStreamView_refutes_stalePrevReplay :
    ¬ oneStreamDeliverable.record.Meets
      (OneStreamImplementation.oneStreamView
        OneStreamImplementation.stalePrevReplayV2WireFactory) :=
  OneStreamImplementation.oneStreamView_refutes_stalePrevReplay

theorem oneStreamView_nonConstant_stalePrevReplay :
    OneStreamImplementation.oneStreamView
        OneStreamImplementation.stalePrevReplayV2WireFactory ≠
      OneStreamImplementation.oneStreamView oneStreamImplementation.subject :=
  oneStreamImplementation.nonConstant_of_refuted oneStreamView_refutes_stalePrevReplay

def streamPostconditionView (factory : WireFactoryFn) :
    AcornVerif.Intent.StreamPostcondition.StreamTrial :=
  StreamPostconditionImplementation.wireFactoryStreamPerceivingView
    Acorn.V2.Agent.WireState factory

def streamPostconditionImplementation :
    ImplementationVia streamPostconditionDeliverable streamPostconditionView where
  subject := Acorn.V2.Agent.v2WireFactory
  meets := StreamPostconditionImplementation.v2WireFactory_meets_streamPerceivingView

theorem streamPostconditionView_refutes_const :
    ¬ streamPostconditionDeliverable.record.Meets
      (streamPostconditionView constV2WireFactory) :=
  StreamPostconditionImplementation.wireFactoryStreamPerceivingView_refutes_const
    (fun w seed => Acorn.V2.Agent.State.initial (Acorn.V2.Agent.AgentConfig.forWire w) seed)
    Acorn.V2.Agent.v2WireFactory.envelope

theorem streamPostconditionView_no_const_impl :
    ¬ ∃ v : ImplementationVia streamPostconditionDeliverable streamPostconditionView,
      @Eq WireFactoryFn v.subject constV2WireFactory :=
  ImplementationVia.refutes streamPostconditionView_refutes_const

theorem streamPostconditionView_nonConstant :
    streamPostconditionView constV2WireFactory ≠
      streamPostconditionView streamPostconditionImplementation.subject :=
  streamPostconditionImplementation.nonConstant_of_refuted streamPostconditionView_refutes_const

end AcornVerif.Intent.Implementations
