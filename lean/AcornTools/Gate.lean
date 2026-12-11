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

def nativeAuditBudgetSeconds : Nat := 45

def nativeAuditBudgetMs : Nat := nativeAuditBudgetSeconds * 1000

def ceilSeconds (elapsedMs : Nat) : Nat :=
  (elapsedMs + 999) / 1000

def nativeAuditOverBudget (elapsedMs : Nat) : Bool :=
  elapsedMs > nativeAuditBudgetMs

private def natDecimalAux : Nat → Nat → List Char → List Char
  | 0, _, acc => acc
  | fuel + 1, n, acc =>
    let d := Char.ofNat ('0'.toNat + n % 10)
    if n < 10 then d :: acc else natDecimalAux fuel (n / 10) (d :: acc)

private def natDecimal (n : Nat) : String :=
  String.ofList (natDecimalAux (n + 1) n [])

def formatDurationSecs (secs : Nat) : String :=
  let mins := secs / 60
  let rem := secs % 60
  let pad := if rem < 10 then "0" ++ natDecimal rem else natDecimal rem
  natDecimal mins ++ "m " ++ pad ++ "s (" ++ natDecimal secs ++ " s)"

def nativeAuditBudgetWarningLine (githubActions : Bool) (elapsedMs : Nat) : Option String :=
  if nativeAuditOverBudget elapsedMs then
    let actual := formatDurationSecs (ceilSeconds elapsedMs)
    let budget := formatDurationSecs nativeAuditBudgetSeconds
    if githubActions then
      some ("::warning title=Verify / gate budget::Stage-2 native-audit took " ++
        actual ++ " (target <= " ++ budget ++ ").")
    else
      some ("acorn-gates: budget warning: Stage-2 native-audit took " ++
        actual ++ " (target <= " ++ budget ++ ")")
  else
    none

private def nativeAuditMetricsDirEnv : String :=
  "ACORN_NATIVE_AUDIT_METRICS_DIR"

private def resolveMetricsDir? : IO (Option System.FilePath) := do
  match ← IO.getEnv nativeAuditMetricsDirEnv with
  | none => return none
  | some raw =>
    if raw.isEmpty then
      return none
    let dir : System.FilePath := raw
    let dirMeta ← dir.symlinkMetadata
    unless dirMeta.type == .dir do
      throw (IO.userError s!"{nativeAuditMetricsDirEnv} is not a real directory: {raw}")
    return some dir

private def writeMetricFileNew (path : System.FilePath) (content : String) : IO Unit := do
  let h ← IO.FS.Handle.mk path .writeNew
  h.putStr content
  h.flush

private def writeMetricFileAtomic (dir : System.FilePath) (name content : String) : IO Unit := do
  let pid ← IO.Process.getPID
  let tmp := dir / s!".{name}.{pid}.tmp"
  let dst := dir / name
  try
    writeMetricFileNew tmp content
    IO.FS.rename tmp dst
  catch err =>
    try IO.FS.removeFile tmp catch _ => pure ()
    throw err

private def runMeasured (cmd : String) (args : Array String := #[])
    (cwd : Option System.FilePath := none)
    (env : Array (String × Option String) := #[]) (whole : Bool := false) : IO (Nat × UInt32) := do
  let started ← IO.monoMsNow
  let (elapsed, status) ← if whole then
      let output ← IO.Process.output { cmd, args, cwd, env, stdin := .null }
      let elapsed := (← IO.monoMsNow) - started
      IO.eprint output.stderr
      IO.print (output.stdout ++ s!"check {cmd}: {elapsed} ms; status {output.exitCode}\n")
      pure (elapsed, output.exitCode)
    else
      let child ← IO.Process.spawn { cmd, args, cwd, env, stdin := .null }
      let status ← child.wait
      let elapsed := (← IO.monoMsNow) - started
      IO.print s!"check {cmd}: {elapsed} ms; status {status}\n"
      pure (elapsed, status)
  (← IO.getStdout).flush
  return (elapsed, status)

def run (cmd : String) (args : Array String := #[]) (cwd : Option System.FilePath := none)
    (env : Array (String × Option String) := #[]) (whole : Bool := false) : IO Unit := do
  let (_, status) ← runMeasured cmd args cwd env whole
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

private def runStage2NativeAudit : IO Unit := do
  let metricsDir? ← resolveMetricsDir?
  if let some dir := metricsDir? then
    writeMetricFileAtomic dir "native-audit.started" "1\n"
  let (elapsedMs, status) ← runMeasured ".lake/build/bin/native-audit" (whole := true)
  match metricsDir? with
  | some dir =>
    writeMetricFileAtomic dir "native-audit.ms" s!"{elapsedMs}\n"
    writeMetricFileAtomic dir "native-audit.status" s!"{status}\n"
  | none =>
    let gha := (← IO.getEnv "GITHUB_ACTIONS") == some "true"
    if let some warning := nativeAuditBudgetWarningLine gha elapsedMs then
      IO.println warning
      (← IO.getStdout).flush
  unless status == 0 do
    throw (IO.userError s!".lake/build/bin/native-audit #[] exited {status}")

def verify : IO Unit := do
  admitAndBuild (!AcornModuleInventory.isDeferredHostAppModule ·)
  together [
    run ".lake/build/bin/lean-boundary-audit" #["compiled"] (whole := true),
    runStage2NativeAudit,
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

private theorem ceilSeconds_gt_iff (elapsedMs budgetSeconds : Nat) :
    ceilSeconds elapsedMs > budgetSeconds ↔ elapsedMs > budgetSeconds * 1000 := by
  unfold ceilSeconds
  omega

private theorem nativeAuditOverBudget_iff_ceilSeconds (elapsedMs : Nat) :
    nativeAuditOverBudget elapsedMs = true ↔
      ceilSeconds elapsedMs > nativeAuditBudgetSeconds := by
  unfold nativeAuditOverBudget nativeAuditBudgetMs
  rw [decide_eq_true_eq]
  exact (ceilSeconds_gt_iff elapsedMs nativeAuditBudgetSeconds).symm

private theorem selfCheck_nativeAuditBudget :
    ceilSeconds 0 = 0 ∧
    ceilSeconds 19100 = 20 ∧
    ceilSeconds 45000 = 45 ∧
    ceilSeconds 45001 = 46 ∧
    ceilSeconds 127200 = 128 ∧
    nativeAuditOverBudget 0 = false ∧
    nativeAuditOverBudget 19100 = false ∧
    nativeAuditOverBudget 45000 = false ∧
    nativeAuditOverBudget 45001 = true ∧
    nativeAuditOverBudget 127200 = true ∧
    formatDurationSecs 45 = "0m 45s (45 s)" ∧
    formatDurationSecs 46 = "0m 46s (46 s)" ∧
    formatDurationSecs 60 = "1m 00s (60 s)" ∧
    formatDurationSecs 128 = "2m 08s (128 s)" ∧
    nativeAuditBudgetWarningLine false 45000 = none ∧
    nativeAuditBudgetWarningLine true 45000 = none ∧
    nativeAuditBudgetWarningLine false 45001 =
      some "acorn-gates: budget warning: Stage-2 native-audit took 0m 46s (46 s) (target <= 0m 45s (45 s))" ∧
    nativeAuditBudgetWarningLine true 127200 =
      some "::warning title=Verify / gate budget::Stage-2 native-audit took 2m 08s (128 s) (target <= 0m 45s (45 s))." := by
  decide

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
          !(`AcornTools.AxiomPins).isPrefixOf name &&
          !AcornModuleInventory.isDeferredHostAppModule name)
        (includeVerification := true)
      IO.println ("build-executing: sources admitted; " ++
        "core modules outside AcornVerif and local packages except axiom pins and entries built")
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
