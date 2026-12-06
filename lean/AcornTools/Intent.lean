module

import LeanIntent.Confirmation.Read
import LeanIntent.Implementation.Read
import LeanIntent.Required.Read
import LeanIntent.Execution.Read
import AcornVerif.Intent.Awaiting
import AcornTools.Artifacts
import AcornTools.ModuleInventory
import AcornTools.Ownership
import AcornTools.TrackedFiles

namespace AcornIntentCheck

open Lean

public def awaiting : List (Name × String) :=
  [(`AcornVerif.Intent.Decisions.hashDeliverable, "rbeauchamp/acorn#184"),
    (`AcornVerif.Intent.Decisions.worldInterfaceDeliverable, "rbeauchamp/acorn#213"),
    (`AcornVerif.Intent.Decisions.bigClass10Deliverable, "rbeauchamp/acorn#214"),
    (`AcornVerif.Intent.Decisions.oneStreamDeliverable, "rbeauchamp/acorn#215"),
    (`AcornVerif.Intent.Decisions.streamPostconditionDeliverable, "rbeauchamp/acorn#219")]

def toolExempt (allExecutables : Bool := false) : List Name :=
  (AcornOwnership.executables.toList.filter fun (_, root) =>
    AcornModuleInventory.isToolingModule root &&
      (allExecutables || !AcornModuleInventory.isDeferredHostAppModule root)).map
    fun (target, _) => Name.mkSimple target

def coreNonDeliverableEntries : List Name :=
  [`«swifttd-native», `«feature-native», `«control-native», `«temporal-native»,
    `«agent-native», `«checkpoint-native», `«world-certificates»]

def deferredHostAppEntries : List Name :=
  [`«acorn-viewer», `«microduck-host»]

public def exemptExecutables (allExecutables : Bool := false) : List Name :=
  let entries :=
    if allExecutables then
      coreNonDeliverableEntries ++ deferredHostAppEntries
    else
      coreNonDeliverableEntries
  entries ++ toolExempt allExecutables

private def memName (x : Name) (xs : List Name) : Bool :=
  xs.any (AcornModuleInventory.nameEq x)

private def noDupNames : List Name → Bool
  | [] => true
  | x :: xs => !memName x xs && noDupNames xs

private theorem selfCheck_exemptExecutables :
    let hot := exemptExecutables false
    let all := exemptExecutables true
    let hotTargets := (AcornOwnership.executables.toList.filter AcornOwnership.isCoreExecutable).map
      (fun p => Name.mkSimple p.1)
    let allTargets := AcornOwnership.executables.toList.map (fun p => Name.mkSimple p.1)
    let claimed : List Name := [`«acorn-core», `«world-native», `«wire-agent»]
    hot.length = 15 ∧ noDupNames hot = true ∧
    all.length = 19 ∧ noDupNames all = true ∧
    hot.all (fun x => memName x hotTargets && !memName x claimed) = true ∧
    hotTargets.all (fun x => memName x claimed || memName x hot) = true ∧
    all.all (fun x => memName x allTargets && !memName x claimed) = true ∧
    allTargets.all (fun x => memName x claimed || memName x all) = true := by
  decide

def selectLocalVerificationPackages (declaredLocalDirs : List String) :
    Except String (List AcornModuleInventory.WorkspacePackage) := do
  let mut seen : List String := []
  let mut verif : List AcornModuleInventory.WorkspacePackage := []
  for dirName in declaredLocalDirs do
    if seen.contains dirName then
      throw s!"duplicate local workspace dependency: {dirName}"
    let some wp := AcornModuleInventory.localWorkspacePackageByDir? dirName
      | throw s!"unlisted local workspace dependency: {dirName}"
    seen := dirName :: seen
    if wp.tier.isVerification then
      verif := wp :: verif
  return verif.reverse

def checkDeclaredLocalVerificationDirs (onDiskDirs declaredLocalDirs : List String) :
    Except String Unit := do
  for dirName in onDiskDirs do
    unless declaredLocalDirs.contains dirName do
      throw s!"local verification package packages/{dirName} exists on disk but is absent from lake-manifest.json"

def mergeIntentPackageModules (groups : List (String × List Name)) :
    Except String (List String × List Name) := do
  if groups.isEmpty then
    throw "Lake lists no default library"
  let mut labels : List String := []
  let mut modules : List Name := []
  for (label, mods) in groups do
    if label.isEmpty then
      throw "empty intent library or package label"
    if labels.contains label then
      throw s!"duplicate intent library or package: {label}"
    if mods.isEmpty then
      throw s!"Lake lists no module of {label}"
    labels := label :: labels
    for mod in mods do
      if memName mod modules then
        throw s!"duplicate intent module across libraries/packages: {mod}"
      modules := mod :: modules
  return (labels.reverse, modules.reverse)

private theorem selfCheck_localVerificationAggregation :
    ((selectLocalVerificationPackages
      ["acorn-contracts-exec", "acorn-contracts-verif", "acorn-worlds", "acorn-primitives"]).map
        (fun pkgs => pkgs.map (·.dirName))).toOption = some ["acorn-contracts-verif"] ∧
    ((selectLocalVerificationPackages []).map (fun pkgs => pkgs.map (·.dirName))).toOption =
      some ([] : List String) ∧
    (selectLocalVerificationPackages ["acorn-unknown"]).isOk = false ∧
    (selectLocalVerificationPackages ["acorn-contracts-verif", "acorn-contracts-verif"]).isOk = false ∧
    (checkDeclaredLocalVerificationDirs [] []).isOk = true ∧
    (checkDeclaredLocalVerificationDirs ["acorn-contracts-verif"]
      ["acorn-contracts-exec", "acorn-contracts-verif"]).isOk = true ∧
    (checkDeclaredLocalVerificationDirs ["acorn-contracts-verif"]
      ["acorn-contracts-exec"]).isOk = false ∧
    (mergeIntentPackageModules []).isOk = false ∧
    (mergeIntentPackageModules [("AcornVerif", [])]).isOk = false ∧
    (mergeIntentPackageModules [("AcornVerif", [`AcornVerif.Kernel]),
      ("AcornVerif", [`AcornVerif.Oak])]).isOk = false ∧
    (mergeIntentPackageModules [("AcornVerif", [`AcornVerif.Kernel]),
      ("acorn-contracts-verif", [`AcornVerif.Kernel])]).isOk = false ∧
    ((mergeIntentPackageModules [("AcornVerif", [`AcornVerif.Kernel]),
      ("acorn-contracts-verif", [`AcornVerif.Intent.OwnersLog])]).map
        (fun p => (p.1, p.2.length, memName `AcornVerif.Kernel p.2,
          memName `AcornVerif.Intent.OwnersLog p.2))).toOption =
        some (["AcornVerif", "acorn-contracts-verif"], 2, true, true) := by
  decide

def bootstrap (args : Array String) : IO String := do
  let output ← IO.Process.output (← AcornTrackedFiles.bootstrapProcess args)
  unless output.exitCode == 0 do
    throw (IO.userError s!"the bootstrap refused {args}: {output.stderr}")
  return output.stdout

def strings (text : String) : IO (Array String) := do
  IO.ofExcept (fromJson? (← IO.ofExcept (Json.parse text)) : Except String (Array String))

def localVerificationPackageModules (ctx : AcornArtifacts.GuardContext) :
    IO (List (String × List Name)) := do
  let declaredLocalDirs := (ctx.deps.filter (·.isLocalWorkspace)).toList.map (·.dirName)
  let verifPkgs ← IO.ofExcept (selectLocalVerificationPackages declaredLocalDirs)
  if let some pkgsMeta ← AcornArtifacts.symlinkMetadata? "../packages" then
    unless pkgsMeta.type == .dir do
      throw (IO.userError "non-directory local workspace root: ../packages")
    let realRoot ← IO.FS.realPath ".."
    let realPackages ← IO.FS.realPath "../packages"
    unless realPackages == realRoot / "packages" do
      throw (IO.userError "../packages resolves outside repository")
    let mut onDiskDirs : List String := []
    for wp in AcornModuleInventory.localVerificationPackages do
      let wpDir : System.FilePath := wp.relFromLean
      if let some wpMeta ← AcornArtifacts.symlinkMetadata? wpDir then
        unless wpMeta.type == .dir do
          throw (IO.userError s!"non-directory local verification package: {wpDir}")
        let realWp ← IO.FS.realPath wpDir
        unless realWp == realPackages / wp.dirName do
          throw (IO.userError s!"local verification package {wpDir} resolves outside {realPackages}")
        if (← AcornArtifacts.symlinkMetadata? (wpDir / ".git")).isSome then
          throw (IO.userError s!"local verification package {wpDir} must not contain nested .git")
        onDiskDirs := wp.dirName :: onDiskDirs
    IO.ofExcept (checkDeclaredLocalVerificationDirs onDiskDirs.reverse declaredLocalDirs)
  let mut groups : List (String × List Name) := []
  for wp in verifPkgs do
    let pkgMods ← AcornModuleInventory.localPackageModules wp true
    for mod in pkgMods do
      if AcornModuleInventory.isArchiveModule mod || AcornModuleInventory.isToolingModule mod then
        throw (IO.userError s!"unsupported archive or tooling module {mod} in {wp.dirName}")
    groups := (wp.dirName, pkgMods.toList) :: groups
  return groups.reverse

def projectModules : IO (Array String × Array Name) := do
  let allTracked ← AcornModuleInventory.allTrackedModules
  let ctx ← AcornArtifacts.newGuardContext allTracked true (some "acorn")
  let libraries ← strings (← bootstrap #["script", "run", "intentLibraries"])
  if libraries.isEmpty then throw (IO.userError "Lake lists no default library")
  let output ← bootstrap (#["query", "--json"] ++ libraries.map (· ++ ":modules"))
  let lines := (output.splitOn "\n").filter (!·.isEmpty)
  unless lines.length == libraries.size do
    throw (IO.userError s!"Lake answered {lines.length} module lists for {libraries.size} libraries")
  let mut groups : List (String × List Name) := []
  for (library, line) in libraries.toList.zip lines do
    let names ← strings line
    if names.isEmpty then throw (IO.userError s!"Lake lists no module of {library}")
    groups := (library, (names.map String.toName).toList) :: groups
  let localGroups ← localVerificationPackageModules ctx
  let (mergedLabels, mergedModules) ←
    IO.ofExcept (mergeIntentPackageModules (groups.reverse ++ localGroups))
  return (mergedLabels.toArray, mergedModules.toArray)

def projectExecutables (allExecutables : Bool := false) : IO (Array (Name × Name)) := do
  let output ← bootstrap #["script", "run", "acornTargets"]
  let values ← IO.ofExcept ((← IO.ofExcept (Json.parse output)).getArr?)
  let mut executables : Array (Name × Name) := #[]
  for value in values do
    let target ← IO.ofExcept (value.getObjValAs? String "target")
    let root ← IO.ofExcept (value.getObjValAs? String "module")
    let rootName := root.toName
    if allExecutables || !AcornModuleInventory.isDeferredHostAppModule rootName then
      executables := executables.push (Name.mkSimple target, rootName)
  if executables.isEmpty then throw (IO.userError "Lake lists no executable")
  unless executables.toList.eraseDups.length == executables.size do
    throw (IO.userError "Lake lists an executable twice")
  return executables

def describeQuestion : LeanIntent.Confirmation.Asked → String
  | .restatement => LeanIntent.Confirmation.restatementConsequence
  | .consequence name => s!"consequence '{name}'"

def describe : LeanIntent.Confirmation.Finding → String
  | .noLog => "the project has no owners' log"
  | .severalLogs names => s!"several owners' logs: {names}"
  | .unreadable index => s!"statement {index} of the log is not a printed statement"
  | .noOwners => "the log declares no owner"
  | .severalOwners ids => s!"several owners declarations: {ids.map (·.toString)}"
  | .foreign id => s!"statement {id.toString} belongs to another project"
  | .repeated id => s!"the id {id.toString} is repeated"
  | .noDeliverable => "the project declares no deliverable"
  | .sourceless id => s!"answer {id.toString} records no source"
  | .unanswered record question older refused =>
    s!"{record}: {describeQuestion question} is not answered at the current revision (older: \
      {older.map (·.toString)}, refused: {refused.map (·.toString)})"
  | .declined record question ids =>
    s!"{record}: {describeQuestion question} is declined by {ids.map (·.toString)}"
  | .ownerUnrecorded record ids =>
    s!"{record}: the owner's confirmations {ids.map (·.toString)} are not recorded"
  | .statusDisagrees record consequence ids =>
    s!"{record}: the status of '{consequence}' disagrees with {ids.map (·.toString)}"
  | .fork record consequence => s!"{record}: '{consequence}' is a fork for the owner"
  | .unbacked record consequence stale =>
    s!"{record}: no answer backs the kept answer to '{consequence}' (stale: \
      {stale.map (·.toString)})"
  | .unkept record id => s!"{record}: answer {id.toString} counts and is not kept"
  | .keptDisagrees record consequence =>
    s!"{record}: the status of '{consequence}' disagrees with the answers kept"
  | .undeclared name => s!"{name} says who settled something and no deliverable holds it"

def describeExecution : LeanIntent.Execution.Finding → String
  | .noDeliverable => "the project declares no deliverable"
  | .untied claim => s!"Runs claim {claim} names no declared deliverable"
  | .unknownExecutable claim executable =>
    s!"Runs claim {claim} names unknown executable {executable}"
  | .noEntryPoint executable root =>
    s!"executable {executable} (root {root}) has no compiled main entry point"
  | .unimplemented deliverable executable =>
    s!"executable {executable} claims to run unimplemented deliverable {deliverable}"
  | .unreached deliverable executable impl =>
    s!"executable {executable} does not reach {impl.name} of {impl.module} for {deliverable}"
  | .idleExecutable executable => s!"executable {executable} claims no deliverable"
  | .deliverableNotRun deliverable => s!"deliverable {deliverable} is run by no executable"
  | .noncomputableSubject deliverable executable impl =>
    s!"executable {executable} claims noncomputable subject {impl.name} of {impl.module} \
      for {deliverable}"
  | .unknownExemption executable =>
    s!"exempt executable {executable} is not a Lake executable"
  | .duplicateExemption executable =>
    s!"exempt executable {executable} is listed more than once"
  | .claimedExemption claim executable =>
    s!"exempt executable {executable} is claimed by {claim}"

def heartbeats : Nat := 2000000

def inEnvironment {α : Type} (env : Environment) (x : MetaM α) : IO (α × Nat) := do
  let start ← IO.getNumHeartbeats
  let (value, _, _) ← x.toIO
    { fileName := "intent-check", fileMap := default, maxHeartbeats := heartbeats * 1000,
      initHeartbeats := start } { env }
  return (value, ((← IO.getNumHeartbeats) - start) / 1000)

structure ModulesResult where
  ok : Bool
  summaryLines : Array String
  detailLines : Array String
  inputs : LeanIntent.Execution.Inputs
  claimingHeartbeats : Nat

def modulesResultToJson (result : ModulesResult) : Json :=
  Json.mkObj [
    ("ok", toJson result.ok),
    ("summaryLines", toJson result.summaryLines),
    ("detailLines", toJson result.detailLines),
    ("inputs", toJson (LeanIntent.Execution.encodeInputs result.inputs)),
    ("claimingHeartbeats", toJson result.claimingHeartbeats)]

def modulesResultFromJson (json : Json) : Except String ModulesResult := do
  let ok ← json.getObjValAs? Bool "ok"
  let summaryLines ← json.getObjValAs? (Array String) "summaryLines"
  let detailLines ← json.getObjValAs? (Array String) "detailLines"
  let inputsRaw ← json.getObjValAs? String "inputs"
  let inputs ← LeanIntent.Execution.decodeInputs inputsRaw
  let claimingHeartbeats ← json.getObjValAs? Nat "claimingHeartbeats"
  return { ok, summaryLines, detailLines, inputs, claimingHeartbeats }

def writeStdin
    (child : IO.Process.Child { stdin := .piped, stdout := .piped, stderr := .piped })
    (text : String) :
    IO (IO.Process.Child { stdin := .null, stdout := .piped, stderr := .piped }) := do
  let (stdin, child) ← child.takeStdin
  stdin.putStr text
  stdin.flush
  return child

def runWorkerText (flag : String) (input : String) : IO String := do
  let app ← IO.appPath
  let child ← IO.Process.spawn {
    cmd := app.toString
    args := #[flag]
    stdin := .piped
    stdout := .piped
    stderr := .piped
  }
  let child ← writeStdin child input
  let stdoutTask ← IO.asTask child.stdout.readToEnd Task.Priority.dedicated
  let stderr ← child.stderr.readToEnd
  let exitCode ← child.wait
  let stdout ← IO.ofExcept stdoutTask.get
  unless exitCode == 0 do
    let detail := stderr.trimAscii.toString
    let message := if detail.isEmpty then stdout.trimAscii.toString else detail
    throw (IO.userError message)
  return stdout

def runWorkerJson (flag : String) (payload : Json) : IO Json := do
  let stdout ← runWorkerText flag payload.compress
  IO.ofExcept (Json.parse stdout)

def storedOfEnv (env : Environment) : LeanIntent.Imported.Stored := {
  contains := fun n => env.contains n
  moduleOf := fun n => (env.getModuleIdxFor? n).bind fun i =>
    env.header.modules[i.toNat]?.map (·.module)
  modules := env.header.modules.mapIdx fun i mod =>
    (mod.module, ((env.header.moduleData[i]?.map (·.imports)).getD #[]).map (·.module))
  irDecl? := fun n => IR.findEnvDecl env n
  constCount := env.const2ModIdx.size
}

unsafe def runModulesWorker : IO Unit := do
  let input ← (← IO.getStdin).readToEnd
  let payload ← IO.ofExcept (Json.parse input)
  let libraries ← IO.ofExcept (payload.getObjValAs? (Array String) "libraries")
  let modulesRaw ← IO.ofExcept (payload.getObjValAs? String "modules")
  let modules := (← IO.ofExcept (LeanIntent.Execution.decodeModules modulesRaw)).toArray
  let allTracked ← AcornModuleInventory.allTrackedModules
  let ctx ← AcornArtifacts.newGuardContext allTracked true (some "acorn")
  initSearchPath ctx.sysroot
  let admitted ← AcornArtifacts.admitBuildClosure ctx modules
    (requireModule := fun _ => true) (includeDeps := true)
  enableInitializersExecution
  let env ← AcornArtifacts.importAdmitted admitted
    (modules.map ({ module := ·, importAll := true })) {}
    (leakEnv := true) (loadExts := true) (checkLakeOutputs := true)
  let implTask ← IO.asTask (prio := .dedicated)
    (inEnvironment env (LeanIntent.Implementation.Read.check modules))
  let reqTask ← IO.asTask (prio := .dedicated)
    (inEnvironment env (LeanIntent.Required.Read.check modules))
  let claimsTask ← IO.asTask (prio := .dedicated)
    (inEnvironment env (LeanIntent.Execution.Read.claims modules))
  let ((deliverables, _), (confirmed, confirming)) ← try
    let d ← inEnvironment env
      (LeanIntent.Confirmation.Read.declaredIn modules ``LeanIntent.Deliverable)
    let c ← inEnvironment env (LeanIntent.Confirmation.Read.check modules)
    pure (d, c)
  catch error =>
    let _ := implTask.get
    let _ := reqTask.get
    let _ := claimsTask.get
    throw error
  let (implemented, implementing) ← try
    IO.ofExcept implTask.get
  catch error =>
    let _ := reqTask.get
    let _ := claimsTask.get
    throw error
  let (required, requiring) ← try
    IO.ofExcept reqTask.get
  catch error =>
    let _ := claimsTask.get
    throw error
  let (claims, claiming) ← IO.ofExcept claimsTask.get
  let summaryLines : Array String := #[
    s!"intent: all four checks read the same {modules.size} modules, those Lake lists for \
      the default libraries {libraries.toList}",
    s!"intent: deliverables declared: {deliverables.toList}",
    s!"intent: confirmation check: {confirmed.counted.length} answers count, \
      {confirmed.findings.length} findings, {confirming} of {heartbeats} thousand heartbeats",
    s!"intent: implementation check: {implemented.findings.length} findings, \
      {implementing} of {heartbeats} thousand heartbeats",
    s!"intent: required check: {required.theorems.length} theorems, \
      {required.findings.length} findings, {requiring} of {heartbeats} thousand heartbeats"]
  let mut detailLines : Array String := #[]
  for finding in confirmed.findings do
    detailLines := detailLines.push s!"intent: confirmation finding: {describe finding}"
  for (deliverable, value, constant) in implemented.implementations do
    detailLines := detailLines.push
      s!"intent: implementation check: {deliverable} is implemented by {value}, which \
        records {constant.name} of {constant.module}"
  for (deliverable, value, reason) in implemented.awaiting do
    if awaiting.contains (deliverable, reason) then
      detailLines := detailLines.push
        s!"intent: implementation check: {deliverable} declares {value} awaiting ({reason})"
    else
      detailLines := detailLines.push
        s!"intent: implementation finding: {deliverable} declares unexpected awaiting \
          {value} ({reason})"
  for finding in implemented.findings do
    detailLines := detailLines.push s!"intent: implementation finding: {repr finding}"
  for (deliverable, issue) in awaiting do
    unless implemented.awaiting.any fun (d, _, r) => d == deliverable && r == issue do
      detailLines := detailLines.push
        s!"intent: implementation finding: expected awaiting {deliverable} ({issue}) is absent"
  for (value, reason) in required.deferredO2Run do
    detailLines := detailLines.push s!"intent: required check: {value} defers O2Run ({reason})"
  for (value, direction, reason) in required.unprovedComparisons do
    detailLines := detailLines.push
      s!"intent: required check: {value} leaves {direction} comparison unproved ({reason})"
  for (value, reason) in required.casesComparisons do
    detailLines := detailLines.push
      s!"intent: required check: {value} compares by concrete cases ({reason})"
  for finding in required.findings do
    detailLines := detailLines.push s!"intent: required finding: {finding.message}"
  if required.theorems.isEmpty then
    detailLines := detailLines.push "intent: required finding: no Required theorems were checked"
  let is := implemented.implementations.map fun (d, _, c) => (d, c)
  let as := implemented.awaiting.map (·.1)
  let ncs := (is.map (·.2)).eraseDups.filter fun c => Lean.isNoncomputable env c.name
  let inputs : LeanIntent.Execution.Inputs :=
    ⟨deliverables.toList, is, as, claims.toList, ncs⟩
  let ok := confirmed.findings.isEmpty && !deliverables.isEmpty &&
    implemented.findings.isEmpty &&
    AcornVerif.Intent.expectedAwaiting awaiting implemented.awaiting &&
    required.findings.isEmpty && !required.theorems.isEmpty
  let result : ModulesResult := {
    ok
    summaryLines
    detailLines
    inputs
    claimingHeartbeats := claiming
  }
  IO.println (modulesResultToJson result).compress

unsafe def runExecutablesWorker : IO Unit := do
  let input ← (← IO.getStdin).readToEnd
  let payload ← IO.ofExcept (Json.parse input)
  let rawReqs ← IO.ofExcept (fromJson? payload : Except String (Array String))
  let mut reqs : Array LeanIntent.Execution.Request := #[]
  for raw in rawReqs do
    reqs := reqs.push (← IO.ofExcept (LeanIntent.Execution.decodeRequest raw))
  let allTracked ← AcornModuleInventory.allTrackedModules
  let ctx ← AcornArtifacts.newGuardContext allTracked true (some "acorn")
  initSearchPath ctx.sysroot
  let admitted ← AcornArtifacts.admitBuildClosure ctx (reqs.map (·.root))
    (requireModule := fun _ => true) (includeDeps := true)
  let verifiedCache ← IO.mkRef ({} : NameSet)
  let mut outputs : Array String := #[]
  for req in reqs do
    let exe ← AcornArtifacts.withAdmittedImportModules admitted #[{ module := req.root }] {}
      (checkLakeOutputs := true) (verifiedCache? := some verifiedCache)
      fun env =>
        IO.ofExcept (LeanIntent.Execution.Read.executableIn
          (storedOfEnv env) req.name req.root req.targets)
    outputs := outputs.push (LeanIntent.Execution.encodeExecutable exe)
  IO.println (toJson outputs).compress

public def run (allExecutables : Bool := false) : IO Bool := do
  AcornTrackedFiles.verifyGitRoot ".." "" true
  let execTask ← IO.asTask (prio := .dedicated) (projectExecutables allExecutables)
  let (libraries, modules) ← try
    projectModules
  catch error =>
    let _ := execTask.get
    throw error
  let executables ← IO.ofExcept execTask.get
  let exempt := exemptExecutables allExecutables
  let phase1Json ← runWorkerJson "--worker-modules" <| Json.mkObj [
    ("libraries", toJson libraries),
    ("modules", toJson (LeanIntent.Execution.encodeModules modules.toList))]
  let phase1 ← IO.ofExcept (modulesResultFromJson phase1Json)
  let encodedReqs := executables.map fun (name, root) =>
    LeanIntent.Execution.encodeRequest (LeanIntent.Execution.requestFor phase1.inputs name root)
  let exeJson ← runWorkerJson "--worker-executables" (toJson encodedReqs)
  let encodedExes ← IO.ofExcept (fromJson? exeJson : Except String (Array String))
  unless encodedExes.size == encodedReqs.size do
    throw (IO.userError
      s!"executable worker answered {encodedExes.size} results for {encodedReqs.size} requests")
  let mut byReq : Std.HashMap String String := {}
  for h : i in [:encodedReqs.size] do
    byReq := byReq.insert encodedReqs[i] encodedExes[i]!
  let lookup (reqText : String) : IO String := do
    match byReq[reqText]? with
    | some ans => return ans
    | none => throw (IO.userError "missing executable inspection response")
  let executed ← LeanIntent.Execution.Read.checkStrictInputsWith phase1.inputs executables
    (LeanIntent.Execution.Read.inspectVia lookup)
    (exempt := exempt)
  for line in phase1.summaryLines do
    IO.println line
  IO.println s!"intent: execution check (strict := true): {executables.size} executables \
    ({exempt.length} exempt), {executed.reached.length} reached, \
    {executed.awaiting.length} awaiting, {executed.notRun.length} not run, \
    {executed.idle.length} idle, {executed.findings.length} findings, \
    {phase1.claimingHeartbeats} of {heartbeats} thousand heartbeats"
  for line in phase1.detailLines do
    IO.println line
  for (deliverable, executable, constant) in executed.reached do
    IO.println s!"intent: execution check: {executable} reaches {constant.name} of \
      {constant.module} for {deliverable}"
  for (deliverable, executable) in executed.awaiting do
    IO.println s!"intent: execution check: {executable} awaits implementation of {deliverable}"
  for deliverable in executed.notRun do
    IO.println s!"intent: execution check: {deliverable} is run by no executable"
  for executable in executed.idle do
    IO.println s!"intent: execution check: {executable} claims no deliverable"
  for finding in executed.findings do
    IO.println s!"intent: execution finding: {describeExecution finding}"
  return phase1.ok && executed.findings.isEmpty &&
    executed.idle.isEmpty && executed.notRun.isEmpty

end AcornIntentCheck

public section

unsafe def main (args : List String) : IO UInt32 := do
  match args with
  | [] =>
    try
      if ← AcornIntentCheck.run then
        IO.println "intent: all four lean-intent checks pass"
        return 0
      IO.println "intent: the lean-intent checks do not pass"
      return 1
    catch error =>
      IO.eprintln s!"intent-check: {error}"
      return 1
  | ["--all-executables"] =>
    try
      if ← AcornIntentCheck.run true then
        IO.println "intent: all four lean-intent checks pass"
        return 0
      IO.println "intent: the lean-intent checks do not pass"
      return 1
    catch error =>
      IO.eprintln s!"intent-check: {error}"
      return 1
  | ["--worker-modules"] =>
    try
      AcornIntentCheck.runModulesWorker
      return 0
    catch error =>
      IO.eprintln s!"{error}"
      return 1
  | ["--worker-executables"] =>
    try
      AcornIntentCheck.runExecutablesWorker
      return 0
    catch error =>
      IO.eprintln s!"{error}"
      return 1
  | _ =>
    IO.eprintln "usage: intent-check"
    return 2
