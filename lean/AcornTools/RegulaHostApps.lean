module

import Lean.ImportingFlag
import Regula.Shell
import Regula.Workspace
import AcornTools.TrackedFiles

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

private def hostAppsAllowlistFileName : String :=
  ".regula-allow-host-apps.json"

private def resolveHostAppsAllowlistPath (leanDir path : System.FilePath) : System.FilePath :=
  if path == leanDir / Regula.Closed.allowlistFileName then
    leanDir / hostAppsAllowlistFileName
  else
    path

private unsafe def hostAppsTable (leanDir : System.FilePath) :
    (o : Regula.Effect.Op Lake.LeanLib Lean.Environment) → BaseIO (Regula.Effect.Resp o)
  | .getEnv name =>
    if name == Regula.Shell.fullVariable || name == Regula.Shell.proofVariable then
      pure none
    else
      IO.getEnv name
  | .symlinkMetadata path =>
    Regula.Effect.table Lean.enableInitializersExecution hostAppsLakeCalls
      (.symlinkMetadata (resolveHostAppsAllowlistPath leanDir path))
  | .readFile path =>
    Regula.Effect.table Lean.enableInitializersExecution hostAppsLakeCalls
      (.readFile (resolveHostAppsAllowlistPath leanDir path))
  | other => Regula.Effect.table Lean.enableInitializersExecution hostAppsLakeCalls other

unsafe def run : IO UInt32 := do
  AcornTrackedFiles.verifyGitRoot "." "lean/" true
  AcornTrackedFiles.runTrackedHelper ".."
    #["sync-config", "--clean", "--for-regula", "--admit-manifest", ".."] true
  AcornTrackedFiles.runTrackedHelper ".."
    #["admit-file", "--clean", "..", s!"lean/{hostAppsAllowlistFileName}"] true
  let leanDir ← IO.FS.realPath "."
  (Regula.Effect.Prog.interpret (hostAppsTable leanDir)
    (Regula.Shell.run ["standard-logical"])).toIO

end AcornRegulaHostApps

unsafe def main (args : List String) : IO UInt32 := do
  unless args.isEmpty do
    IO.eprintln "usage: regula-host-apps"
    return 1
  try
    AcornRegulaHostApps.run
  catch error =>
    IO.eprintln s!"regula-host-apps: {error}"
    return 1
