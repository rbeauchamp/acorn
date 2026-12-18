module

import AcornTools.AxiomPins.Core
import Acorn.Host.Viewer.ClockProgram

public meta section

namespace AcornTools.AxiomPins.Viewer

private def pins : Array (Lean.Name × Array Lean.Name) := #[
  (`Acorn.Host.Viewer.ClockProgram.snapshotFollows_goal,
    #[`propext, `Classical.choice, `Quot.sound])
]

run_cmd AcornTools.AxiomPins.verifyPins pins

end AcornTools.AxiomPins.Viewer
