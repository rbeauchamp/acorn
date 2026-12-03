module

public import AcornVerif.Intent.Decisions
public import AcornVerif.Intent.DayCycleWorld

@[expose] public section

namespace AcornVerif.Intent.Implementations

open LeanIntent Acorn Acorn.Host AcornVerif.Intent.DayCycle AcornVerif.Intent.Decisions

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

def frame2Awaiting : AwaitingImplementation frame2Deliverable where
  reason := "rbeauchamp/acorn#327"
  stated := by decide

end AcornVerif.Intent.Implementations
