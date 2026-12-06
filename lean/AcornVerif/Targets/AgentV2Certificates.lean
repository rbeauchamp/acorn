module

public import AcornAgentV2.Step
public import AcornVerif.V2.AgentV2Core
public import AcornVerif.V2.AgentV2Frame2Bridge
public import AcornVerif.V2.AgentV2PerceivingFrame2
public import AcornVerif.V2.AgentV2RegimeShiftFrame2
public import AcornVerif.Intent.Implementations
public import AcornVerif.Targets.Layer1V2Certificates

@[expose] public section

namespace AcornVerif.Targets.AgentV2Certificates

open Acorn Acorn.Poly Acorn.Wire Acorn.V2.Agent
open AcornVerif.Targets.Layer1V2Certificates
open AcornVerif.V2.AgentV2Core AcornVerif.V2.AgentV2Frame2Bridge
open AcornVerif.V2.AgentV2PerceivingFrame2Worlds AcornVerif.V2.AgentV2PerceivingFrame2
open AcornVerif.V2.AgentV2RegimeShiftFrame2Worlds AcornVerif.V2.AgentV2RegimeShiftFrame2
open AcornVerif.Intent.Decisions AcornVerif.Intent.Frame2Implementation
open AcornVerif.Intent.Implementations

def perceivingFrame2View (factory : WireFactoryFn) : AcornVerif.Intent.Frame2.Evaluation :=
  perceivingWireFactoryExpectedRegretView WireState v2WirePerceivingEnvelope
    defaultProbeIntentSeedDist (1 / 4) factory

theorem perceivingFrame2View_refutes_const :
    ¬ frame2Deliverable.record.Meets (perceivingFrame2View constV2WireFactory) :=
  perceivingWireFactoryExpectedRegretView_refutes_const v2WirePerceivingEnvelope
    defaultProbeIntentSeedDist (boundVal := (1 / 4 : Rat)) (by norm_num)
    (fun w seed => State.initial (AgentConfig.forWire w) seed)
    v2WireFactory.envelope

theorem perceivingFrame2View_nonConstant :
    perceivingFrame2View constV2WireFactory ≠ perceivingFrame2View v2WireFactory :=
  fun h => perceivingFrame2View_refutes_const
    (h.symm ▸ v2WireFactory_perceiving_meets_frame2_expectedRegret)

def regimeShiftFrame2View (factory : WireFactoryFn) : AcornVerif.Intent.Frame2.Evaluation :=
  regimeShiftWireFactoryExpectedRegretView WireState v2WireProbeEnvelope
    defaultProbeIntentSeedDist (1 / 4) factory

theorem regimeShiftFrame2View_refutes_const :
    ¬ frame2Deliverable.record.Meets (regimeShiftFrame2View constV2WireFactory) :=
  regimeShiftWireFactoryExpectedRegretView_refutes_const v2WireProbeEnvelope
    defaultProbeIntentSeedDist (boundVal := (1 / 4 : Rat)) (by norm_num)
    (fun w seed => State.initial (AgentConfig.forWire w) seed)
    v2WireFactory.envelope

theorem regimeShiftFrame2View_nonConstant :
    regimeShiftFrame2View constV2WireFactory ≠ regimeShiftFrame2View v2WireFactory :=
  fun h => regimeShiftFrame2View_refutes_const
    (h.symm ▸ v2WireFactory_regimeShift_meets_frame2_expectedRegret)

def AgentV2Certified : Prop :=
  Layer1V2PrimitivesCertified ∧
  AgentV2CoreCertified ∧
  frame2Deliverable.record.Meets
    (wireFactoryDetView WireState v2WireProbeEnvelope 0 v2WireFactory) ∧
  frame2Deliverable.record.Meets
    (wireFactoryHighProbView WireState v2WireProbeEnvelope
      defaultProbeIntentSeedDist (1 / 4) v2WireFactory) ∧
  frame2Deliverable.record.Meets (frame2View v2WireFactory) ∧
  (¬ frame2Deliverable.record.Meets (frame2View constV2WireFactory)) ∧
  (frame2View constV2WireFactory ≠ frame2View frame2Implementation.subject) ∧
  frame2Deliverable.record.Meets
    (perceivingWireFactoryDetView WireState v2WirePerceivingEnvelope 0 v2WireFactory) ∧
  frame2Deliverable.record.Meets
    (perceivingWireFactoryHighProbView WireState v2WirePerceivingEnvelope
      defaultProbeIntentSeedDist (1 / 4) v2WireFactory) ∧
  frame2Deliverable.record.Meets (perceivingFrame2View v2WireFactory) ∧
  (¬ frame2Deliverable.record.Meets (perceivingFrame2View constV2WireFactory)) ∧
  (perceivingFrame2View constV2WireFactory ≠ perceivingFrame2View v2WireFactory) ∧
  frame2Deliverable.record.Meets
    (regimeShiftWireFactoryDetView WireState v2WireProbeEnvelope 0 v2WireFactory) ∧
  frame2Deliverable.record.Meets
    (regimeShiftWireFactoryHighProbView WireState v2WireProbeEnvelope
      defaultProbeIntentSeedDist (1 / 4) v2WireFactory) ∧
  frame2Deliverable.record.Meets (regimeShiftFrame2View v2WireFactory) ∧
  (¬ frame2Deliverable.record.Meets (regimeShiftFrame2View constV2WireFactory)) ∧
  (regimeShiftFrame2View constV2WireFactory ≠ regimeShiftFrame2View v2WireFactory)

theorem agentV2_certified : AgentV2Certified :=
  ⟨layer1_v2Primitives_certified,
   agentV2Core_certified,
   v2WireFactory_meets_frame2_det,
   v2WireFactory_meets_frame2_highProb,
   v2WireFactory_meets_frame2_expectedRegret,
   frame2View_refutes_const,
   frame2View_nonConstant,
   v2WireFactory_perceiving_meets_frame2_det,
   v2WireFactory_perceiving_meets_frame2_highProb,
   v2WireFactory_perceiving_meets_frame2_expectedRegret,
   perceivingFrame2View_refutes_const,
   perceivingFrame2View_nonConstant,
   v2WireFactory_regimeShift_meets_frame2_det,
   v2WireFactory_regimeShift_meets_frame2_highProb,
   v2WireFactory_regimeShift_meets_frame2_expectedRegret,
   regimeShiftFrame2View_refutes_const,
   regimeShiftFrame2View_nonConstant⟩

theorem agentV2_mission_linked (w : WireInterface) (state : WireState w)
    (percept : PolyPercept w.iface) :
    PolyAction.Legal percept.available (v2WireFactory.step w state percept).1 ∧
      (stepCosted (AgentConfig.forWire w) state percept.obs percept.reward
        percept.available percept.signals).Within (fun _ => 1)
        (v2WireFactory.envelope w).maxStepWorkUnits.toNat ∧
      0 < (step (AgentConfig.forWire w) state percept.obs percept.reward
        percept.available percept.signals).2.2.backupsExecuted ∧
      decodeState (AgentConfig.forWire w)
        (encodeState (AgentConfig.forWire w) state) = .ok state :=
  ⟨v2WireFactory_legal w state percept,
   v2WireFactory_envelope_stepWork_sound w state percept,
   v2Step_backups_pos (AgentConfig.forWire w) state percept.obs percept.reward
     percept.available percept.signals,
   v2Envelope_roundtrip (AgentConfig.forWire w) state⟩

end AcornVerif.Targets.AgentV2Certificates
