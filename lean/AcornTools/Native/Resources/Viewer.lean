module

public import Lean.Data.Name

namespace AcornNativeResourceAudit.Viewer
open Lean

@[expose] public def roots : Array (Name × Nat) := #[]

@[expose] public def reviewedNonNumericalInitializers : List (Name × Name) := []

end AcornNativeResourceAudit.Viewer
