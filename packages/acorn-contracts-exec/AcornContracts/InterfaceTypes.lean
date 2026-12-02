module

public import AcornContracts.FeatureConstants
public import AcornContracts.Provenance
public import AcornContracts.Word

@[expose] public section

namespace Acorn.Features

structure SensorWord where
  channel : UInt64
  value : UInt64
  deriving DecidableEq

structure PatchShape where
  inputs : Nat
  positive : 0 < inputs
  bounded : inputs ≤ 65536

abbrev Patch (shape : PatchShape) := Vector UInt64 shape.inputs

abbrev Action (actions : Nat) := Fin actions

def Action.admit (actions raw : Nat) : Option (Action actions) :=
  if h : raw < actions then some ⟨raw, h⟩ else none

theorem Action.admit_none (actions raw : Nat) :
    Action.admit actions raw = none ↔ actions ≤ raw := by
  simp [Action.admit]

abbrev Potential := Bool

structure DeclaredPotentials where
  origin : Departure
  values : Vector Potential Acorn.FeatureConstants.skillCount

end Acorn.Features
