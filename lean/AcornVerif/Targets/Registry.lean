module

public import AcornVerif.Targets.PolymorphicRegistry

@[expose] public section

namespace AcornVerif.Targets

def baselineRegistry : List Target := []

def registry : List Target :=
  polymorphicRegistry ++ baselineRegistry

def statementOf (name : Lean.Name) : Prop :=
  statementOfIn registry name

theorem registry_distinct : (registry.map (·.name)).Nodup := by
  simp [registry, polymorphicRegistry, baselineRegistry, ofMission]

theorem statementOf_name : ∀ target ∈ registry, statementOf target.name = target.statement :=
  statementOfIn_name registry_distinct

theorem statementOf_registered {name : Lean.Name} (holds : statementOf name) :
    ∃ target ∈ registry, target.name = name ∧ target.statement :=
  statementOfIn_registered holds

structure Landing where
  target : Lean.Name
  provedBy : Lean.Name
  proof : statementOf target

theorem Landing.proves (landing : Landing) :
    ∃ target ∈ registry, target.name = landing.target ∧ target.statement :=
  statementOf_registered landing.proof

end AcornVerif.Targets
