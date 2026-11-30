module

public import AcornVerif.Targets.Json
public import Mathlib.Basic.Logic.Basic

@[expose] public section

namespace AcornVerif.Targets

structure Target where
  mission : Nat
  name : Lean.Name
  statement : Prop

def ofMission (mission : Nat) (statements : List (Lean.Name × Prop)) : List Target :=
  statements.map fun entry => ⟨mission, entry.1, entry.2⟩

def registry : List Target :=
  ofMission 163 [
    (``Json.parse_complete, Json.parse_complete)]

def statementOf (name : Lean.Name) : Prop :=
  match registry.find? (·.name == name) with
  | some target => target.statement
  | none => False

theorem find_named {targets : List Target} (distinct : (targets.map (·.name)).Nodup)
    {target : Target} (member : target ∈ targets) :
    targets.find? (·.name == target.name) = some target := by
  induction targets with
  | nil => cases member
  | cons head tail step =>
    obtain ⟨fresh, rest⟩ := List.nodup_cons.mp distinct
    rcases List.mem_cons.mp member with same | later
    · subst same
      simp
    · have differs : head.name ≠ target.name := fun same =>
        fresh (List.mem_map.mpr ⟨target, later, same.symm⟩)
      simp [differs, step rest later]

theorem registry_distinct : (registry.map (·.name)).Nodup := by
  simp [registry, ofMission]

theorem statementOf_name : ∀ target ∈ registry, statementOf target.name = target.statement := by
  intro target member
  simp only [statementOf, find_named registry_distinct member]

theorem statementOf_registered {name : Lean.Name} (holds : statementOf name) :
    ∃ target ∈ registry, target.name = name ∧ target.statement := by
  unfold statementOf at holds
  split at holds
  · rename_i target found
    have named : (target.name == name) = true :=
      List.find?_some (p := fun entry : Target => entry.name == name) found
    exact ⟨target, List.mem_of_find?_eq_some found, eq_of_beq named, holds⟩
  · exact holds.elim

structure Landing where
  target : Lean.Name
  provedBy : Lean.Name
  proof : statementOf target

theorem Landing.proves (landing : Landing) :
    ∃ target ∈ registry, target.name = landing.target ∧ target.statement :=
  statementOf_registered landing.proof

end AcornVerif.Targets
