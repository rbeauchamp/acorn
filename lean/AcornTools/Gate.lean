module

import AcornTools.ArtifactCache
import AcornTools.Artifacts
import AcornTools.CollisionAudit
import AcornTools.ModuleInventory
public import AcornTools.Ownership
import AcornTools.OwnershipSource
import AcornTools.ReplayPreflight
import AcornTools.TrackedFiles
import AcornTools.UnusedImports

public section

namespace AcornGate

def run (cmd : String) (args : Array String := #[]) (cwd : Option System.FilePath := none)
    (env : Array (String × Option String) := #[]) (whole : Bool := false) : IO Unit := do
  let started ← IO.monoMsNow
  let report (status : UInt32) : IO String :=
    return s!"check {cmd}: {(← IO.monoMsNow) - started} ms; status {status}\n"
  let status ← if whole then
      let output ← IO.Process.output { cmd, args, cwd, env, stdin := .null }
      IO.eprint output.stderr
      IO.print (output.stdout ++ (← report output.exitCode))
      pure output.exitCode
    else
      let child ← IO.Process.spawn { cmd, args, cwd, env, stdin := .null }
      let status ← child.wait
      IO.print (← report status)
      pure status
  (← IO.getStdout).flush
  unless status == 0 do throw (IO.userError s!"{cmd} {args} exited {status}")

def together (checks : List (IO Unit)) : IO Unit := do
  let tasks ← checks.mapM fun check => IO.asTask (prio := .dedicated) check
  let mut failures := []
  for task in tasks do
    match task.get with
    | .ok () => pure ()
    | .error error => failures := error.toString :: failures
  unless failures.isEmpty do
    throw (IO.userError (String.intercalate "\n" failures.reverse))

def lake (args : Array String) : IO Unit := do
  let process ← AcornTrackedFiles.bootstrapProcess args
  run process.cmd process.args

def audits : IO Unit :=
  together <| [#["audit"], #["audit", "--explore-rate", "annealed"],
      #["audit", "--arm", "differential"]].map fun args =>
    run "lean/.lake/build/bin/acorn-core" args (some "..")

def lastLine (text : String) : String :=
  let body := if text.endsWith "\n" then (text.dropEnd 1).toString else text
  match (body.splitOn "\n").reverse with
  | line :: _ => line
  | [] => ""

private def formatModuleName : Lean.Name → String
  | .anonymous => ""
  | .str .anonymous seg => seg
  | .str parent seg => formatModuleName parent ++ "." ++ seg
  | .num .anonymous n => toString n
  | .num parent n => formatModuleName parent ++ "." ++ toString n

private def moduleBuildRequestList (modules : List Lean.Name) : List String :=
  modules.map (fun name => "+" ++ formatModuleName name) ++
    (modules.filter AcornModuleInventory.nativeModule).map
      fun name => "+" ++ formatModuleName name ++ ":c.o.export"

def moduleBuildRequests (modules : Array Lean.Name) : Array String :=
  (moduleBuildRequestList modules.toList).toArray

def localWorkspaceModules (keep : Lean.Name → Bool)
    (includeVerification : Bool := true) (requireClean : Bool := true) :
    IO (Array Lean.Name) := do
  let manifest ← AcornArtifacts.admitManifest requireClean (some "acorn")
  let mut out : Array Lean.Name := #[]
  let mut seen : Lean.NameSet := {}
  for dep in manifest.deps do
    if dep.isLocalWorkspace then
      let some wp := AcornModuleInventory.localWorkspacePackageByDir? dep.dirName
        | throw (IO.userError s!"unlisted local workspace dependency: {dep.dirName}")
      let pkgMods ← AcornModuleInventory.localPackageModules wp requireClean
      for mod in pkgMods do
        if seen.contains mod then
          throw (IO.userError s!"duplicate local workspace module: {mod}")
        seen := seen.insert mod
        if (includeVerification || !wp.tier.isVerification) && keep mod then
          out := out.push mod
  return out

def admitAndBuild (keep : Lean.Name → Bool)
    (keepExe : String × Lean.Name → Bool := AcornOwnership.isCoreExecutable)
    (forRegula : Bool := false) (includeVerification : Bool := true) : IO Unit := do
  let syncArgs := if forRegula then
    #["sync-config", "--clean", "--for-regula", "--admit-manifest", ".."]
  else
    #["sync-config", "--clean", ".."]
  AcornTrackedFiles.runTrackedHelper ".." syncArgs true
  lake #["build", "lean-boundary-audit"]
  let modules ← AcornOwnershipAudit.sources
  let waiting ← IO.mkRef #[]
  let localRef ← IO.mkRef #[]
  together [
    do waiting.set (← AcornOwnershipAudit.inventory modules).2,
    do localRef.set (← localWorkspaceModules keep includeVerification true),
    AcornOwnershipAudit.checkSourceReachability modules,
    run ".lake/build/bin/lean-boundary-audit" #["source"] (whole := true),
    run ".lake/build/bin/lean-boundary-audit" #["proof-source"] (whole := true)]
  IO.println "ownership: source modules and Lake entries admitted"
  (← IO.getStdout).flush
  let localMods ← localRef.get
  for mod in localMods do
    if modules.contains mod then
      throw (IO.userError s!"local workspace module collides with root module: {mod}")
  let modules := modules.filter keep
  let waiting ← waiting.get
  let activeExes := AcornOwnership.executables.filter keepExe
  let late := activeExes.filter fun entry => waiting.contains entry.1
  let (lateModules, modules) := modules.partition fun name => late.any (·.2 == name)
  let (lateTargets, executableTargets) := activeExes.partition late.contains
  lake (#["build"] ++ moduleBuildRequests modules ++ moduleBuildRequests localMods ++
    executableTargets.map (·.1) ++ lateTargets.map (·.1) ++ moduleBuildRequests lateModules)

def runRegulaHostApps : IO Unit := do
  let started ← IO.monoMsNow
  let process ← AcornTrackedFiles.bootstrapProcess #["env", ".lake/build/bin/regula-host-apps"]
  let output ← IO.Process.output
    { process with env := #[("REGULA_FULL", none), ("REGULA_PROOF", none)] }
  IO.eprint output.stderr
  IO.print output.stdout
  IO.println s!"check {process.cmd}: {(← IO.monoMsNow) - started} ms; status {output.exitCode}"
  (← IO.getStdout).flush
  let realLean ← IO.FS.realPath "."
  let expected :=
    s!"regula: proof verdict: pass, which says nothing about what ran during the build, on {realLean}"
  let verdict := lastLine output.stdout
  unless output.exitCode == 0 && verdict == expected do
    throw (IO.userError s!"regula-host-apps exited {output.exitCode} with last line: {verdict}")

def verify : IO Unit := do
  admitAndBuild (!AcornModuleInventory.isDeferredHostAppModule ·)
  together [
    run ".lake/build/bin/lean-boundary-audit" #["compiled"] (whole := true),
    run ".lake/build/bin/native-audit" (whole := true),
    run ".lake/build/bin/ownership-audit" #["complete"] (whole := true),
    run ".lake/build/bin/acorn-gates" #["collision-check"] (whole := true),
    run ".lake/build/bin/acorn-gates" #["unused-imports"] (whole := true)]
  IO.println "All required Lean checks passed, including proof, execution and corpus admission."

def verifyHostApps : IO Unit := do
  admitAndBuild (fun _ => true) (fun _ => true) (forRegula := true)
  together [
    run ".lake/build/bin/lean-boundary-audit" #["compiled-host-apps"] (whole := true),
    run ".lake/build/bin/native-audit" #["host-apps"] (whole := true),
    run ".lake/build/bin/ownership-audit" #["host-apps"] (whole := true),
    run ".lake/build/bin/acorn-gates" #["collision-check", "--host-apps"] (whole := true),
    run ".lake/build/bin/acorn-gates" #["unused-imports", "--host-apps"] (whole := true)]
  run ".lake/build/bin/viewer-audit" (whole := true)
  run ".lake/build/bin/intent-check" #["--all-executables"] (whole := true)
  runRegulaHostApps
  IO.println ("All host-app checks passed, including " ++
    "viewer/microduck boundaries, ownership, docs and Regula.")

private theorem selfCheck_moduleBuildRequests :
    moduleBuildRequestList [`Acorn.State, `Acorn.Decisions, `AcornVerif.Kernel] =
      ["+Acorn.State", "+Acorn.Decisions", "+AcornVerif.Kernel", "+Acorn.State:c.o.export"] ∧
    moduleBuildRequestList [`AcornContracts.Wire, `AcornPrimitives.SwiftTd,
        `AcornContracts.Decisions, `AcornContractsVerif.Frame2] =
      ["+AcornContracts.Wire", "+AcornPrimitives.SwiftTd", "+AcornContracts.Decisions",
        "+AcornContractsVerif.Frame2",
        "+AcornContracts.Wire:c.o.export", "+AcornPrimitives.SwiftTd:c.o.export"] ∧
    moduleBuildRequestList [] = [] := by
  decide

end AcornGate

def main (args : List String) : IO UInt32 := do
  try
    match args with
    | [] => AcornGate.verify
    | ["build-executing"] =>
      AcornGate.admitAndBuild (fun name =>
        !(`AcornVerif).isPrefixOf name &&
          !(`AcornContractsVerif).isPrefixOf name &&
          !(`AcornTools.AxiomPins).isPrefixOf name &&
          !AcornModuleInventory.isDeferredHostAppModule name)
        (includeVerification := false)
      IO.println ("build-executing: sources admitted; " ++
        "core modules outside AcornVerif except axiom pins and entries built")
    | ["host-apps"] => AcornGate.verifyHostApps
    | "collision-check" :: rest => AcornCollisionAudit.run rest
    | "unused-imports" :: rest => AcornUnusedImports.run rest
    | "artifact-cache" :: rest => AcornArtifactCache.run rest
    | "replay-preflight" :: rest => return (← AcornReplayPreflight.run rest)
    | ["diagnostics"] =>
      AcornGate.lake #["build", "acorn-core"]
      AcornGate.audits
      IO.println "Optional mutation diagnostics passed; this is not ordinary merge verification."
    | _ =>
      throw (IO.userError
        ("usage: acorn-gates [build-executing | host-apps | collision-check | " ++
          "unused-imports | artifact-cache | replay-preflight | diagnostics]"))
    return 0
  catch error =>
    IO.eprintln s!"acorn-gates: {error}"
    return 1
