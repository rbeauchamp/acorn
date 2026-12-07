module

public import AcornVerif.Intent.Decisions
public import AcornVerif.Intent.Frame2Implementation
public import AcornVerif.V2.AgentV2CapacityPerceivingStream
public import AcornVerif.V2.AgentV2CapacityRegimeShiftStream
public import AcornVerif.V2.AgentV2CapacityTenDoor

@[expose] public section

namespace AcornVerif.Intent.StreamPostconditionImplementation

open LeanIntent Acorn.Wire Acorn.V2.Agent
open AcornVerif.Intent.Decisions AcornVerif.Intent.StreamPostcondition
open AcornVerif.Intent.Frame2Implementation
open AcornVerif.V2.AgentV2CapacityPerceivingStream
open AcornVerif.V2.AgentV2CapacityRegimeShiftStream
open AcornVerif.V2.AgentV2CapacityTenDoor

def wireFactoryStreamPerceivingView (AgentState : WireInterface → Type)
    (factory : PolyWireFactory AgentState) : StreamTrial :=
  perceivingStreamTrial factory

theorem wireFactoryStreamPerceivingView_refutes_const {AgentState : WireInterface → Type}
    (init : (w : WireInterface) → UInt64 → AgentState w)
    (wireEnv : WireInterface → ResourceEnvelope) :
    ¬ streamPostconditionDeliverable.record.Meets
      (wireFactoryStreamPerceivingView AgentState (constWireFactory AgentState init wireEnv)) :=
  perceivingStreamTrial_refutes_const init wireEnv

theorem wireFactoryStreamPerceivingView_no_const_impl {AgentState : WireInterface → Type}
    (init : (w : WireInterface) → UInt64 → AgentState w)
    (wireEnv : WireInterface → ResourceEnvelope) :
    ¬ ∃ v : ImplementationVia streamPostconditionDeliverable
        (wireFactoryStreamPerceivingView AgentState),
      v.subject = constWireFactory AgentState init wireEnv :=
  ImplementationVia.refutes (wireFactoryStreamPerceivingView_refutes_const init wireEnv)

theorem wireFactoryStreamPerceivingView_nonConstant {AgentState : WireInterface → Type}
    (init : (w : WireInterface) → UInt64 → AgentState w)
    (wireEnv : WireInterface → ResourceEnvelope)
    (v : ImplementationVia streamPostconditionDeliverable
      (wireFactoryStreamPerceivingView AgentState)) :
    wireFactoryStreamPerceivingView AgentState (constWireFactory AgentState init wireEnv) ≠
      wireFactoryStreamPerceivingView AgentState v.subject :=
  v.nonConstant_of_refuted (wireFactoryStreamPerceivingView_refutes_const init wireEnv)

theorem v2WireFactory_meets_streamPerceivingView :
    streamPostconditionDeliverable.record.Meets
      (wireFactoryStreamPerceivingView WireState v2WireFactory) :=
  v2WireFactory_meets_streamPostcondition

def wireFactoryStreamRegimeShiftView (AgentState : WireInterface → Type)
    (factory : PolyWireFactory AgentState) : StreamTrial :=
  regimeShiftStreamTrial factory

theorem wireFactoryStreamRegimeShiftView_refutes_const {AgentState : WireInterface → Type}
    (init : (w : WireInterface) → UInt64 → AgentState w)
    (wireEnv : WireInterface → ResourceEnvelope) :
    ¬ streamPostconditionDeliverable.record.Meets
      (wireFactoryStreamRegimeShiftView AgentState (constWireFactory AgentState init wireEnv)) :=
  regimeShiftStreamTrial_refutes_const init wireEnv

theorem wireFactoryStreamRegimeShiftView_no_const_impl {AgentState : WireInterface → Type}
    (init : (w : WireInterface) → UInt64 → AgentState w)
    (wireEnv : WireInterface → ResourceEnvelope) :
    ¬ ∃ v : ImplementationVia streamPostconditionDeliverable
        (wireFactoryStreamRegimeShiftView AgentState),
      v.subject = constWireFactory AgentState init wireEnv :=
  ImplementationVia.refutes (wireFactoryStreamRegimeShiftView_refutes_const init wireEnv)

theorem wireFactoryStreamRegimeShiftView_nonConstant {AgentState : WireInterface → Type}
    (init : (w : WireInterface) → UInt64 → AgentState w)
    (wireEnv : WireInterface → ResourceEnvelope)
    (v : ImplementationVia streamPostconditionDeliverable
      (wireFactoryStreamRegimeShiftView AgentState)) :
    wireFactoryStreamRegimeShiftView AgentState (constWireFactory AgentState init wireEnv) ≠
      wireFactoryStreamRegimeShiftView AgentState v.subject :=
  v.nonConstant_of_refuted (wireFactoryStreamRegimeShiftView_refutes_const init wireEnv)

theorem v2WireFactory_meets_streamRegimeShiftView :
    streamPostconditionDeliverable.record.Meets
      (wireFactoryStreamRegimeShiftView WireState v2WireFactory) :=
  v2WireFactory_regimeShift_meets_streamPostcondition

def wireFactoryStreamTenDoorView (AgentState : WireInterface → Type)
    (factory : PolyWireFactory AgentState) : StreamTrial :=
  tenDoorStreamTrial factory

theorem wireFactoryStreamTenDoorView_refutes_const {AgentState : WireInterface → Type}
    (init : (w : WireInterface) → UInt64 → AgentState w)
    (wireEnv : WireInterface → ResourceEnvelope) :
    ¬ streamPostconditionDeliverable.record.Meets
      (wireFactoryStreamTenDoorView AgentState (constWireFactory AgentState init wireEnv)) :=
  tenDoorStreamTrial_refutes_const init wireEnv

theorem wireFactoryStreamTenDoorView_no_const_impl {AgentState : WireInterface → Type}
    (init : (w : WireInterface) → UInt64 → AgentState w)
    (wireEnv : WireInterface → ResourceEnvelope) :
    ¬ ∃ v : ImplementationVia streamPostconditionDeliverable
        (wireFactoryStreamTenDoorView AgentState),
      v.subject = constWireFactory AgentState init wireEnv :=
  ImplementationVia.refutes (wireFactoryStreamTenDoorView_refutes_const init wireEnv)

theorem wireFactoryStreamTenDoorView_nonConstant {AgentState : WireInterface → Type}
    (init : (w : WireInterface) → UInt64 → AgentState w)
    (wireEnv : WireInterface → ResourceEnvelope)
    (v : ImplementationVia streamPostconditionDeliverable
      (wireFactoryStreamTenDoorView AgentState)) :
    wireFactoryStreamTenDoorView AgentState (constWireFactory AgentState init wireEnv) ≠
      wireFactoryStreamTenDoorView AgentState v.subject :=
  v.nonConstant_of_refuted (wireFactoryStreamTenDoorView_refutes_const init wireEnv)

theorem v2WireFactory_meets_streamTenDoorView :
    streamPostconditionDeliverable.record.Meets
      (wireFactoryStreamTenDoorView WireState v2WireFactory) :=
  v2WireFactory_tenDoor_meets_streamPostcondition

end AcornVerif.Intent.StreamPostconditionImplementation
