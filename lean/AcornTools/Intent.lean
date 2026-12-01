module

import LeanIntent.Confirmation.Read
import LeanIntent.Implementation.Read
import LeanIntent.Required.Read
import LeanIntent.Execution.Read
import AcornVerif.Intent.Awaiting
import AcornTools.ModuleInventory
import AcornTools.Ownership
import AcornTools.TrackedFiles

namespace AcornIntentCheck

open Lean

public def awaiting : List (Name × String) :=
  [(`AcornVerif.Intent.Decisions.hashDeliverable, "rbeauchamp/acorn#184"),
    (`AcornVerif.Intent.Decisions.worldInterfaceDeliverable, "rbeauchamp/acorn#213"),
    (`AcornVerif.Intent.Decisions.oneStreamDeliverable, "rbeauchamp/acorn#215")]

def toolExempt (allExecutables : Bool := false) : List Name :=
  (AcornOwnership.executables.toList.filter fun (_, root) =>
    AcornModuleInventory.isToolingModule root &&
      (allExecutables || !AcornModuleInventory.isDeferredHostAppModule root)).map
    fun (target, _) => Name.mkSimple target

def coreNonDeliverableEntries : List Name :=
  [`«swifttd-native», `«feature-native», `«control-native», `«temporal-native»,
    `«agent-native», `«checkpoint-native», `«world-certificates», `«wire-agent»]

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
    let claimed : List Name := [`«acorn-core», `«world-native»]
    hot.length = 16 ∧ noDupNames hot = true ∧
    all.length = 20 ∧ noDupNames all = true ∧
    hot.all (fun x => memName x hotTargets && !memName x claimed) = true ∧
    hotTargets.all (fun x => memName x claimed || memName x hot) = true ∧
    all.all (fun x => memName x allTargets && !memName x claimed) = true ∧
    allTargets.all (fun x => memName x claimed || memName x all) = true := by
  decide

def bootstrap (args : Array String) : IO String := do
  let output ← IO.Process.output (← AcornTrackedFiles.bootstrapProcess args)
  unless output.exitCode == 0 do
    throw (IO.userError s!"the bootstrap refused {args}: {output.stderr}")
  return output.stdout

def strings (text : String) : IO (Array String) := do
  IO.ofExcept (fromJson? (← IO.ofExcept (Json.parse text)) : Except String (Array String))

def projectModules : IO (Array String × Array Name) := do
  let libraries ← strings (← bootstrap #["script", "run", "intentLibraries"])
  if libraries.isEmpty then throw (IO.userError "Lake lists no default library")
  let output ← bootstrap (#["query", "--json"] ++ libraries.map (· ++ ":modules"))
  let lines := (output.splitOn "\n").filter (!·.isEmpty)
  unless lines.length == libraries.size do
    throw (IO.userError s!"Lake answered {lines.length} module lists for {libraries.size} libraries")
  let mut modules : Array Name := #[]
  for (library, line) in libraries.toList.zip lines do
    let names ← strings line
    if names.isEmpty then throw (IO.userError s!"Lake lists no module of {library}")
    modules := modules ++ names.map String.toName
  unless modules.toList.eraseDups.length == modules.size do
    throw (IO.userError "Lake lists a module twice")
  return (libraries, modules)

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

unsafe def runModulesWorker : IO Unit := do
  let input ← (← IO.getStdin).readToEnd
  let payload ← IO.ofExcept (Json.parse input)
  let libraries ← IO.ofExcept (payload.getObjValAs? (Array String) "libraries")
  let modulesRaw ← IO.ofExcept (payload.getObjValAs? String "modules")
  let modules := (← IO.ofExcept (LeanIntent.Execution.decodeModules modulesRaw)).toArray
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules (modules.map ({ module := ·, importAll := true })) {} (loadExts := true)
  let (deliverables, _) ← inEnvironment env
    (LeanIntent.Confirmation.Read.declaredIn modules ``LeanIntent.Deliverable)
  let (confirmed, confirming) ← inEnvironment env (LeanIntent.Confirmation.Read.check modules)
  let (implemented, implementing) ←
    inEnvironment env (LeanIntent.Implementation.Read.check modules)
  let (required, requiring) ← inEnvironment env (LeanIntent.Required.Read.check modules)
  let (claims, claiming) ← inEnvironment env (LeanIntent.Execution.Read.claims modules)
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

def runExecutableWorker : IO Unit := do
  initSearchPath (← findSysroot)
  LeanIntent.Execution.Read.runExecutableWorker {}

public def run (allExecutables : Bool := false) : IO Bool := do
  AcornTrackedFiles.verifyGitRoot ".." "" true
  let (libraries, modules) ← projectModules
  let executables ← projectExecutables allExecutables
  let exempt := exemptExecutables allExecutables
  let phase1Json ← runWorkerJson "--worker-modules" <| Json.mkObj [
    ("libraries", toJson libraries),
    ("modules", toJson (LeanIntent.Execution.encodeModules modules.toList))]
  let phase1 ← IO.ofExcept (modulesResultFromJson phase1Json)
  let executed ← LeanIntent.Execution.Read.checkStrictInputsWith phase1.inputs executables
    (LeanIntent.Execution.Read.inspectVia (runWorkerText "--worker-executable"))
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
  | ["--worker-executable"] =>
    try
      AcornIntentCheck.runExecutableWorker
      return 0
    catch error =>
      IO.eprintln s!"{error}"
      return 1
  | _ =>
    IO.eprintln "usage: intent-check"
    return 2
