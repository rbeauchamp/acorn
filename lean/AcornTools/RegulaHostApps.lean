module

import Lean.ImportingFlag
import Regula.Shell
import Regula.Workspace

public section

namespace AcornRegulaHostApps

private def hostAppsLakeCalls : Regula.Effect.LakeCalls Lake.LeanLib :=
  { Regula.Load.lakeCalls with
    loadWorkspace := fun sysroot wsDir => do
      match ← Regula.Load.lakeCalls.loadWorkspace sysroot wsDir with
      | .error err => return .error err
      | .ok (root?, messages) =>
        let overridden := root?.map fun root =>
          { root with defaultTargets := [`AcornViewer, `AcornMicroduck] }
        return .ok (overridden, messages)
    loadRoot := fun _ _ =>
      pure (.error "regula-host-apps refuses out-of-tree loadRoot mode") }

private unsafe def hostAppsTable :
    (o : Regula.Effect.Op Lake.LeanLib Lean.Environment) → BaseIO (Regula.Effect.Resp o)
  | .getEnv name =>
    if name == Regula.Shell.fullVariable || name == Regula.Shell.proofVariable then
      pure none
    else
      IO.getEnv name
  | other => Regula.Effect.table Lean.enableInitializersExecution hostAppsLakeCalls other

unsafe def run : IO UInt32 :=
  (Regula.Effect.Prog.interpret hostAppsTable
    (Regula.Shell.run ["standard-logical"])).toIO

end AcornRegulaHostApps

unsafe def main (args : List String) : IO UInt32 := do
  unless args.isEmpty do
    IO.eprintln "usage: regula-host-apps"
    return 1
  AcornRegulaHostApps.run
