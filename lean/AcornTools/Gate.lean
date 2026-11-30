module

import AcornTools.ModuleInventory
public import AcornTools.Ownership
import AcornTools.OwnershipSource
import AcornTools.TrackedFiles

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

def admitAndBuild (keep : Lean.Name → Bool)
    (keepExe : String × Lean.Name → Bool := AcornOwnership.isCoreExecutable)
    (forRegula : Bool := false) : IO Unit := do
  let syncArgs := if forRegula then
    #["sync-config", "--clean", "--for-regula", "--admit-manifest", ".."]
  else
    #["sync-config", "--clean", ".."]
  AcornTrackedFiles.runTrackedHelper ".." syncArgs true
  lake #["build", "lean-boundary-audit"]
  let modules ← AcornOwnershipAudit.sources
  let waiting ← IO.mkRef #[]
  together [
    do waiting.set (← AcornOwnershipAudit.inventory modules).2,
    run ".lake/build/bin/lean-boundary-audit" #["source"] (whole := true),
    run ".lake/build/bin/lean-boundary-audit" #["proof-source"] (whole := true)]
  IO.println "ownership: source modules and Lake entries admitted"
  (← IO.getStdout).flush
  let modules := modules.filter keep
  let waiting ← waiting.get
  let activeExes := AcornOwnership.executables.filter keepExe
  let late := activeExes.filter fun entry => waiting.contains entry.1
  let (lateModules, modules) := modules.partition fun name => late.any (·.2 == name)
  let (lateTargets, executableTargets) := activeExes.partition late.contains
  let requests (modules : Array Lean.Name) : Array String :=
    modules.map (fun name => "+" ++ name.toString) ++
      (modules.filter AcornModuleInventory.nativeModule).map
        fun name => "+" ++ name.toString ++ ":c.o.export"
  lake (#["build"] ++ requests modules ++ executableTargets.map (·.1) ++
    lateTargets.map (·.1) ++ requests lateModules)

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
    run ".lake/build/bin/ownership-audit" #["complete"] (whole := true)]
  IO.println "All required Lean checks passed, including proof, execution and corpus admission."

def verifyHostApps : IO Unit := do
  admitAndBuild (fun _ => true) (fun _ => true) (forRegula := true)
  together [
    run ".lake/build/bin/lean-boundary-audit" #["compiled-host-apps"] (whole := true),
    run ".lake/build/bin/native-audit" #["host-apps"] (whole := true),
    run ".lake/build/bin/ownership-audit" #["host-apps"] (whole := true)]
  run ".lake/build/bin/viewer-audit" (whole := true)
  run ".lake/build/bin/intent-check" #["--all-executables"] (whole := true)
  runRegulaHostApps
  IO.println ("All host-app checks passed, including " ++
    "viewer/microduck boundaries, ownership, docs and Regula.")

end AcornGate

def main (args : List String) : IO UInt32 := do
  try
    match args with
    | [] => AcornGate.verify
    | ["build-executing"] =>
      AcornGate.admitAndBuild fun name =>
        !(`AcornVerif).isPrefixOf name &&
          !(`AcornTools.AxiomPins).isPrefixOf name &&
          !AcornModuleInventory.isDeferredHostAppModule name
      IO.println ("build-executing: sources admitted; " ++
        "core modules outside AcornVerif except axiom pins and entries built")
    | ["host-apps"] => AcornGate.verifyHostApps
    | ["diagnostics"] =>
      AcornGate.lake #["build", "acorn-core"]
      AcornGate.audits
      IO.println "Optional mutation diagnostics passed; this is not ordinary merge verification."
    | _ => throw (IO.userError "usage: acorn-gates [build-executing | host-apps | diagnostics]")
    return 0
  catch error =>
    IO.eprintln s!"acorn-gates: {error}"
    return 1
