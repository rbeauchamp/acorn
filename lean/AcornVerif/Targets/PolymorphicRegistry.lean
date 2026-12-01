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

def polymorphicRegistry : List Target :=
  ofMission 163 [
    (``Json.parse_complete, Json.parse_complete)]

def statementOfIn (targets : List Target) (name : Lean.Name) : Prop :=
  match targets.find? (·.name == name) with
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

theorem polymorphicRegistry_distinct : (polymorphicRegistry.map (·.name)).Nodup := by
  simp [polymorphicRegistry, ofMission]

theorem statementOfIn_name {targets : List Target} (distinct : (targets.map (·.name)).Nodup) :
    ∀ target ∈ targets, statementOfIn targets target.name = target.statement := by
  intro target member
  simp only [statementOfIn, find_named distinct member]

theorem statementOfIn_registered {targets : List Target} {name : Lean.Name}
    (holds : statementOfIn targets name) :
    ∃ target ∈ targets, target.name = name ∧ target.statement := by
  unfold statementOfIn at holds
  split at holds
  · rename_i target found
    have named : (target.name == name) = true :=
      List.find?_some (p := fun entry : Target => entry.name == name) found
    exact ⟨target, List.mem_of_find?_eq_some found, eq_of_beq named, holds⟩
  · exact holds.elim

end AcornVerif.Targets
