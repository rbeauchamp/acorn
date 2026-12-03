module

public import Lean.Data.Name

namespace AcornNativeResourceAudit.Host
open Lean

@[expose] public def roots : Array (Name × Nat) := #[
  (`Acorn.Host.coordinateFloatWord, 18),
  (`Acorn.Host.coordinateFloat, 22),
  (`Acorn.Host.coordinateWord, 3),
  (`Acorn.Host.floor32, 69),
  (`Acorn.Host.coordinateCast, 143)
]

@[expose] public def reviewedNonNumericalInitializers : List (Name × Name) := [
  (`AcornWorlds.Geometry, `Acorn.Host.RawWorldConfig.maxSide)
]

end AcornNativeResourceAudit.Host
