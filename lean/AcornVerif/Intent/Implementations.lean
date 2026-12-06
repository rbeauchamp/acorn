module

public import AcornVerif.Intent.Decisions
public import AcornVerif.Intent.DayCycleWorld
public import AcornVerif.V2.AgentV2Frame2Bridge
import Mathlib.Tactic.NormNum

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

def worldInterfaceAwaiting : AwaitingImplementation worldInterfaceDeliverable where
  reason := "rbeauchamp/acorn#213"
  stated := by decide

def oneStreamAwaiting : AwaitingImplementation oneStreamDeliverable where
  reason := "rbeauchamp/acorn#215"
  stated := by decide

def bigClass10Awaiting : AwaitingImplementation bigClass10Deliverable where
  reason := "rbeauchamp/acorn#214"
  stated := by decide

def streamPostconditionAwaiting : AwaitingImplementation streamPostconditionDeliverable where
  reason := "rbeauchamp/acorn#219"
  stated := by decide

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

end AcornVerif.Intent.Implementations
