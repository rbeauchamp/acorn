module

public import AcornVerif.Intent.Decisions
public import AcornVerif.Intent.DayCycleWorld
public import AcornVerif.Intent.WorldInterfaceImplementation
public import AcornVerif.Intent.OneStreamImplementation
public import AcornVerif.Intent.StreamPostconditionImplementation
public import AcornVerif.Intent.BigClassImplementation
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

def r2a2CapAwaiting : AwaitingImplementation r2a2CapDeliverable where
  reason := "rbeauchamp/acorn#19"
  stated := by decide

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
