module

import AcornTools.ArtifactCache
import AcornTools.Artifacts
import AcornTools.CollisionAudit
import AcornTools.Corpus.CodeownersMatch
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

private def localWorkspaceModulesPartitioned (keep : Lean.Name → Bool)
    (requireClean : Bool := true) : IO (Array Lean.Name × Array Lean.Name) := do
  let manifest ← AcornArtifacts.admitManifest requireClean (some "acorn")
  let mut execOut : Array Lean.Name := #[]
  let mut verifOut : Array Lean.Name := #[]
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
        if keep mod then
          if wp.tier.isVerification then
            verifOut := verifOut.push mod
          else
            execOut := execOut.push mod
  return (execOut, verifOut)

def localWorkspaceModules (keep : Lean.Name → Bool)
    (includeVerification : Bool := true) (requireClean : Bool := true) :
    IO (Array Lean.Name) := do
  let (execOut, verifOut) ← localWorkspaceModulesPartitioned keep requireClean
  if includeVerification then
    return execOut ++ verifOut
  else
    return execOut

@[expose] def isStage1ToolRoot (name : Lean.Name) : Bool :=
  AcornModuleInventory.nameEq name `Bootstrap ||
    AcornModuleInventory.nameEq name `AcornTools.Gate ||
    AcornModuleInventory.nameEq name `AcornTools.Boundary.Main

@[expose] def isStage1CoreExecutable (entry : String × Lean.Name) : Bool :=
  AcornOwnership.isCoreExecutable entry &&
    (!AcornModuleInventory.isToolingModule entry.2 || isStage1ToolRoot entry.2)

@[expose] def isStage2ToolExecutable (entry : String × Lean.Name) : Bool :=
  AcornOwnership.isCoreExecutable entry && !isStage1CoreExecutable entry

@[expose] def stage1ToolRoots : List Lean.Name :=
  `Bootstrap :: (AcornOwnership.executables.filter isStage1CoreExecutable).toList.map Prod.snd

@[expose] def isStage1RootModule (isStage1Tool : Lean.Name → Bool) (name : Lean.Name) : Bool :=
  !AcornModuleInventory.isDeferredHostAppModule name &&
    !AcornModuleInventory.nameIsPrefixOf `AcornVerif name &&
    !AcornModuleInventory.nameIsPrefixOf `AcornTools.AxiomPins name &&
    (!AcornModuleInventory.isToolingModule name || isStage1Tool name)

@[expose] def isStage2VerifRootModule (isStage1Tool : Lean.Name → Bool) (name : Lean.Name) : Bool :=
  !AcornModuleInventory.isDeferredHostAppModule name &&
    !isStage1RootModule isStage1Tool name

@[expose] def parseStrictPosNatAux : List Char → Nat → Option Nat
  | [], acc => some acc
  | c :: rest, acc =>
    if '0' ≤ c && c ≤ '9' then
      parseStrictPosNatAux rest (acc * 10 + (c.toNat - '0'.toNat))
    else
      none

@[expose] def parseStrictPosNat (s : String) : Option Nat :=
  match s.toList with
  | [] => none
  | c :: rest =>
    if '1' ≤ c && c ≤ '9' then
      parseStrictPosNatAux rest (c.toNat - '0'.toNat)
    else
      none

@[expose] def parseVerifPartArgs (args : List String) : Except String (Nat × Nat) :=
  match args with
  | [kStr, nStr] =>
    match parseStrictPosNat kStr, parseStrictPosNat nStr with
    | some k, some n =>
      if 2 ≤ n && 1 ≤ k && k < n then
        .ok (k, n)
      else
        .error s!"build-verif-part: expected 1 <= k < N and N >= 2, got k={k} N={n}"
    | _, _ =>
      .error ("usage: acorn-gates build-verif-part <k> <N> " ++
        "(positive integers with 1 <= k < N, N >= 2)")
  | _ =>
    .error ("usage: acorn-gates build-verif-part <k> <N> " ++
      "(positive integers with 1 <= k < N, N >= 2)")

@[expose] def nameInList (xs : List Lean.Name) (target : Lean.Name) : Bool :=
  xs.any (AcornModuleInventory.nameEq · target)

@[expose] def edgesFor (edges : List (Lean.Name × List Lean.Name)) (u : Lean.Name) :
    List Lean.Name :=
  edges.foldr (fun (src, dsts) acc =>
    if AcornModuleInventory.nameEq src u then dsts ++ acc else acc) []

@[expose] def depsInSet (edges : List (Lean.Name × List Lean.Name))
    (nodes : List Lean.Name) (u : Lean.Name) : List Lean.Name :=
  (edgesFor edges u).filter (nameInList nodes)

@[expose] def kahnInit (nodes : List Lean.Name)
    (edges : List (Lean.Name × List Lean.Name)) : List (Lean.Name × List Lean.Name) :=
  nodes.map fun u => (u, depsInSet edges nodes u)

@[expose] def partitionReady :
    List (Lean.Name × List Lean.Name) →
      List Lean.Name × List (Lean.Name × List Lean.Name)
  | [] => ([], [])
  | (u, []) :: rest =>
    let (ready, waiting) := partitionReady rest
    (u :: ready, waiting)
  | (u, d :: ds) :: rest =>
    let (ready, waiting) := partitionReady rest
    (ready, (u, d :: ds) :: waiting)

@[expose] def removeDeps (done : List Lean.Name) (rem : List (Lean.Name × List Lean.Name)) :
    List (Lean.Name × List Lean.Name) :=
  rem.map fun (v, ds) => (v, ds.filter fun d => !nameInList done d)

@[expose] def kahnLayerLoop :
    Nat → Nat → List (Lean.Name × List Lean.Name) → List (Lean.Name × Nat) →
      Except String (List (Lean.Name × Nat))
  | _, _, [], acc => .ok acc.reverse
  | 0, _, _, _ => .error "build-verif-part: Kahn topological sort fuel exhausted"
  | fuel + 1, wave, rem, acc =>
    let (ready, waiting) := partitionReady rem
    if ready.isEmpty then
      let cycleNodes := String.intercalate ", " (rem.map fun p => toString p.1)
      .error s!"build-verif-part: dependency cycle among verification modules ({rem.length}): {cycleNodes}"
    else
      let tagged := ready.map fun u => (u, wave)
      kahnLayerLoop fuel (wave + 1) (removeDeps ready waiting) (tagged.reverse ++ acc)

def kahnTopoSortLayered (verifModules : List Lean.Name)
    (edges : List (Lean.Name × List Lean.Name)) : Except String (List (Lean.Name × Nat)) :=
  let nodes := AcornOwnershipAudit.sortDedupNames verifModules
  kahnLayerLoop nodes.length 0 (kahnInit nodes edges) []

def kahnTopoSort (verifModules : List Lean.Name)
    (edges : List (Lean.Name × List Lean.Name)) : Except String (List Lean.Name) :=
  (kahnTopoSortLayered verifModules edges).map (·.map Prod.fst)

@[expose] def verifBaseWeight : Nat := 8

@[expose] def verifModuleWeight (depth : Nat) : Nat :=
  depth + verifBaseWeight

@[expose] def sumWeights : List Nat → Nat
  | [] => 0
  | w :: ws => w + sumWeights ws

@[expose] def prefixIndexForTargetAux : List Nat → Nat → Nat → Nat → Nat
  | [], _, _, idx => idx
  | w :: ws, target, acc, idx =>
    let acc' := acc + w
    let idx' := idx + 1
    if target ≤ acc' then idx'
    else prefixIndexForTargetAux ws target acc' idx'

@[expose] def prefixIndexForTarget (weights : List Nat) (target : Nat) : Nat :=
  if target == 0 then 0
  else prefixIndexForTargetAux weights target 0 0

@[expose] def verifWeightedPrefixCount (weights : List Nat) (k n : Nat) : Nat :=
  if k == 0 then 0
  else if n ≤ k then weights.length
  else
    let total := weights.length
    let raw := prefixIndexForTarget weights ((sumWeights weights * k) / n)
    if total < n then min raw total
    else max k (min raw (total - (n - k)))

@[expose] def verifLayeredWeights (layered : List (Lean.Name × Nat)) : List Nat :=
  layered.map fun p => verifModuleWeight p.2

@[expose] def verifPrefixCount (layered : List (Lean.Name × Nat)) (k n : Nat) : Nat :=
  verifWeightedPrefixCount (verifLayeredWeights layered) k n

@[expose] def verifPrefixSlice (layered : List (Lean.Name × Nat)) (k n : Nat) : List Lean.Name :=
  (layered.map Prod.fst).take (verifPrefixCount layered k n)

@[expose] def verifPartSlice (layered : List (Lean.Name × Nat)) (k n : Nat) : List Lean.Name :=
  let lo := verifPrefixCount layered (k - 1) n
  let hi := verifPrefixCount layered k n
  ((layered.map Prod.fst).drop lo).take (hi - lo)

@[expose] def verifAllPartSlices (layered : List (Lean.Name × Nat)) (n : Nat) : List (List Lean.Name) :=
  (List.range n).map fun i => verifPartSlice layered (i + 1) n

private def seedReachableRoots (nodes : Array Lean.Name) (roots : List Lean.Name) :
    List Nat × Array Bool :=
  roots.foldl (init := ([], (List.replicate nodes.size false).toArray)) fun (work, vis) root =>
    match AcornOwnershipAudit.indexOfSorted nodes root with
    | none => (work, vis)
    | some i =>
      let seen := match vis[i]? with | some b => b | none => true
      if seen then (work, vis)
      else (i :: work, vis.setIfInBounds i true)

private def collectVisitedNamesAux (nodes : Array Lean.Name) (visited : Array Bool) :
    Nat → Lean.NameSet → Lean.NameSet
  | 0, acc => acc
  | i + 1, acc =>
    let seen := match visited[i]? with | some b => b | none => false
    let acc' :=
      if seen then
        match nodes[i]? with
        | some mod => acc.insert mod
        | none => acc
      else acc
    collectVisitedNamesAux nodes visited i acc'

private def stage1ReachableTools (hotModules : Array Lean.Name)
    (sortedEdges : Array (Lean.Name × List Lean.Name)) : Lean.NameSet :=
  let nodes := (AcornOwnershipAudit.sortDedupNames hotModules.toList).toArray
  let adj := AcornOwnershipAudit.buildAdj nodes sortedEdges.toList
  let (initWork, initVisited) := seedReachableRoots nodes stage1ToolRoots
  let finalVisited := AcornOwnershipAudit.visitReachableAux adj nodes.size initWork initVisited
  collectVisitedNamesAux nodes finalVisited nodes.size {}

private structure AdmittedSources where
  rootModules : Array Lean.Name
  execLocalModules : Array Lean.Name
  verifLocalModules : Array Lean.Name
  waitingExes : Array String
  hotModules : Array Lean.Name
  sortedEdges : Array (Lean.Name × List Lean.Name)

private def admitSources (localKeep : Lean.Name → Bool) (forRegula : Bool := false) :
    IO AdmittedSources := do
  let syncArgs := if forRegula then
    #["sync-config", "--clean", "--for-regula", "--admit-manifest", ".."]
  else
    #["sync-config", "--clean", ".."]
  AcornTrackedFiles.runTrackedHelper ".." syncArgs true
  lake #["build", "lean-boundary-audit"]
  let modules ← AcornOwnershipAudit.sources
  let waiting ← IO.mkRef #[]
  let localRef ← IO.mkRef (#[], #[])
  let graphRef ← IO.mkRef ({ hotModules := #[], sortedEdges := #[] } :
    AcornOwnershipAudit.SourceReachabilityGraph)
  together [
    do waiting.set (← AcornOwnershipAudit.inventory modules).2,
    do localRef.set (← localWorkspaceModulesPartitioned localKeep true),
    do graphRef.set (← AcornOwnershipAudit.checkSourceReachabilityGraph modules),
    run ".lake/build/bin/lean-boundary-audit" #["source"] (whole := true),
    run ".lake/build/bin/lean-boundary-audit" #["proof-source"] (whole := true)]
  IO.println "ownership: source modules and Lake entries admitted"
  (← IO.getStdout).flush
  let (execLocalModules, verifLocalModules) ← localRef.get
  for mod in execLocalModules do
    if modules.contains mod then
      throw (IO.userError s!"local workspace module collides with root module: {mod}")
  for mod in verifLocalModules do
    if modules.contains mod then
      throw (IO.userError s!"local workspace module collides with root module: {mod}")
  let graph ← graphRef.get
  return {
    rootModules := modules,
    execLocalModules,
    verifLocalModules,
    waitingExes := ← waiting.get,
    hotModules := graph.hotModules,
    sortedEdges := graph.sortedEdges
  }

private def buildSelected (admitted : AdmittedSources) (keepRoot : Lean.Name → Bool)
    (keepExe : String × Lean.Name → Bool) (includeVerification : Bool) : IO Unit := do
  let localMods :=
    if includeVerification then
      admitted.execLocalModules ++ admitted.verifLocalModules
    else
      admitted.execLocalModules
  let modules := admitted.rootModules.filter keepRoot
  let activeExes := AcornOwnership.executables.filter keepExe
  let late := activeExes.filter fun entry => admitted.waitingExes.contains entry.1
  let (lateModules, modules) := modules.partition fun name => late.any (·.2 == name)
  let (lateTargets, executableTargets) := activeExes.partition late.contains
  lake (#["build"] ++ moduleBuildRequests modules ++ moduleBuildRequests localMods ++
    executableTargets.map (·.1) ++ lateTargets.map (·.1) ++ moduleBuildRequests lateModules)

def admitAndBuild (keep : Lean.Name → Bool)
    (keepExe : String × Lean.Name → Bool := AcornOwnership.isCoreExecutable)
    (forRegula : Bool := false) (includeVerification : Bool := true) : IO Unit := do
  let admitted ← admitSources keep forRegula
  buildSelected admitted keep keepExe includeVerification

def buildExecuting : IO Unit := do
  let admitted ← admitSources (!AcornModuleInventory.isDeferredHostAppModule ·) false
  let stage1Tools := stage1ReachableTools admitted.hotModules admitted.sortedEdges
  buildSelected admitted (isStage1RootModule (stage1Tools.contains ·))
    isStage1CoreExecutable (includeVerification := false)
  IO.println ("build-executing: sources admitted; " ++
    "executing modules, Stage-1 tools, executing core executables, and executing local packages built")

def buildVerifPart (args : List String) : IO Unit := do
  let (k, n) ← IO.ofExcept (parseVerifPartArgs args)
  let admitted ← admitSources (!AcornModuleInventory.isDeferredHostAppModule ·) false
  let stage1Tools := stage1ReachableTools admitted.hotModules admitted.sortedEdges
  let verifRoots := admitted.rootModules.filter
    (isStage2VerifRootModule (stage1Tools.contains ·))
  let verifAll := verifRoots.toList ++ admitted.verifLocalModules.toList
  let layered ← IO.ofExcept (kahnTopoSortLayered verifAll admitted.sortedEdges.toList)
  if layered.isEmpty then
    throw (IO.userError "build-verif-part: no verification modules discovered")
  if layered.length < n then
    throw (IO.userError
      s!"build-verif-part: partition count N={n} exceeds verification module count {layered.length}")
  let prefixSlice := (verifPrefixSlice layered k n).toArray
  if prefixSlice.isEmpty then
    throw (IO.userError s!"build-verif-part: empty prefix slice for {k}/{n}")
  let partToolExes := AcornOwnership.executables.filter fun entry =>
    isStage2ToolExecutable entry && prefixSlice.any (AcornModuleInventory.nameEq · entry.2)
  let (lateExes, readyExes) := partToolExes.partition fun entry =>
    admitted.waitingExes.contains entry.1
  lake (#["build"] ++ moduleBuildRequests prefixSlice ++
    readyExes.map (·.1) ++ lateExes.map (·.1))
  IO.println (s!"build-verif-part {k}/{n}: sources admitted " ++
    s!"({prefixSlice.size}/{layered.length} verification modules built)")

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

structure CodeownersTouchedConfig where
  repoRoot : String := "."
  mergeBase : String
  requireClean : Bool := false
  deriving DecidableEq

private def isLowerHex40 (s : String) : Bool :=
  let cs := s.toList
  cs.length == 40 && cs.all fun c => ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f')

private def parseCodeownersTouchedArgsLoop (repo? : Option String) (mergeBase? : Option String)
    (clean : Bool) : List String → Except String CodeownersTouchedConfig
  | [] =>
    match mergeBase? with
    | some mb => .ok { repoRoot := repo?.getD ".", mergeBase := mb, requireClean := clean }
    | none => .error "usage: acorn-gates codeowners-touched [--repo <dir>] [--clean] --merge-base <40-hex>"
  | "--repo" :: dir :: rest =>
    if repo?.isSome || dir.isEmpty then
      .error "codeowners-touched: invalid or duplicate --repo"
    else
      parseCodeownersTouchedArgsLoop (some dir) mergeBase? clean rest
  | "--merge-base" :: sha :: rest =>
    if mergeBase?.isSome || !isLowerHex40 sha then
      .error "codeowners-touched: --merge-base requires a single 40-char lowercase hex commit SHA"
    else
      parseCodeownersTouchedArgsLoop repo? (some sha) clean rest
  | "--clean" :: rest =>
    if clean then
      .error "codeowners-touched: duplicate --clean flag"
    else
      parseCodeownersTouchedArgsLoop repo? mergeBase? true rest
  | _ =>
    .error "usage: acorn-gates codeowners-touched [--repo <dir>] [--clean] --merge-base <40-hex>"

def parseCodeownersTouchedArgs (args : List String) : Except String CodeownersTouchedConfig :=
  parseCodeownersTouchedArgsLoop none none false args

private def parseNulDelimitedPaths (stdout : String) : Except String (List String) :=
  let cs := stdout.toList
  if cs.isEmpty then
    .ok []
  else if cs.getLast? != some (Char.ofNat 0) then
    .error "codeowners-touched: unterminated NUL-delimited git diff output"
  else
    let parts := (AcornDocHygiene.splitOnChar (Char.ofNat 0) cs).dropLast
    if parts.any List.isEmpty then
      .error "codeowners-touched: empty path record in git diff output"
    else
      .ok (parts.map String.ofList)

private def stripTrailingNewlines (text : String) : String :=
  (text.dropEndWhile fun c => c == '\n' || c == '\r').toString

def codeownersTouched (args : List String) : IO Unit := do
  let cfg ← IO.ofExcept (parseCodeownersTouchedArgs args)
  let repoRoot : System.FilePath := cfg.repoRoot
  AcornTrackedFiles.verifyGitRoot repoRoot "" cfg.requireClean
  let verifyOut ← IO.Process.output {
    cmd := "git",
    args := #["--no-optional-locks", "-C", repoRoot.toString,
      "rev-parse", "--verify", "-q", s!"{cfg.mergeBase}^\x7bcommit\x7d"],
    stdin := .null }
  unless verifyOut.exitCode == 0 && stripTrailingNewlines verifyOut.stdout == cfg.mergeBase do
    throw (IO.userError s!"codeowners-touched: unknown commit SHA for --merge-base: {cfg.mergeBase}")
  let ancOut ← IO.Process.output {
    cmd := "git",
    args := #["--no-optional-locks", "-C", repoRoot.toString,
      "merge-base", "--is-ancestor", cfg.mergeBase, "HEAD"],
    stdin := .null }
  unless ancOut.exitCode == 0 do
    throw (IO.userError s!"codeowners-touched: --merge-base {cfg.mergeBase} is not an ancestor of HEAD")
  AcornTrackedFiles.ensureTrackedRegular repoRoot "" ".github/CODEOWNERS" cfg.requireClean
  let baseCoOut ← IO.Process.output {
    cmd := "git",
    args := #["--no-optional-locks", "-C", repoRoot.toString,
      "show", s!"{cfg.mergeBase}:.github/CODEOWNERS"],
    stdin := .null }
  unless baseCoOut.exitCode == 0 do
    throw (IO.userError s!"codeowners-touched: failed to read {cfg.mergeBase}:.github/CODEOWNERS")
  let headCoOut ← IO.Process.output {
    cmd := "git",
    args := #["--no-optional-locks", "-C", repoRoot.toString,
      "show", "HEAD:.github/CODEOWNERS"],
    stdin := .null }
  unless headCoOut.exitCode == 0 do
    throw (IO.userError "codeowners-touched: failed to read HEAD:.github/CODEOWNERS")
  let diffOut ← IO.Process.output {
    cmd := "git",
    args := #["--no-optional-locks", "-C", repoRoot.toString,
      "-c", "core.quotePath=false", "-c", "diff.renames=false",
      "diff", "--name-only", "--no-renames", "-z", s!"{cfg.mergeBase}..HEAD"],
    stdin := .null }
  unless diffOut.exitCode == 0 do
    throw (IO.userError s!"codeowners-touched: git diff failed for {cfg.mergeBase}..HEAD: {diffOut.stderr}")
  let changedPaths ← IO.ofExcept (parseNulDelimitedPaths diffOut.stdout)
  let matched ← IO.ofExcept
    (AcornDocHygiene.filterCodeownersTouched [baseCoOut.stdout, headCoOut.stdout] changedPaths)
  IO.println (AcornDocHygiene.formatCodeownersTouched matched)

private theorem selfCheck_codeownersTouchedCli :
    let sha := "0b718784f541d1d29506ba70c1ac8e7c2ad24b5c"
    let nul := String.singleton (Char.ofNat 0)
    (parseCodeownersTouchedArgs ["--merge-base", sha]).toOption =
      some { repoRoot := ".", mergeBase := sha, requireClean := false } ∧
    (parseCodeownersTouchedArgs ["--repo", "..", "--clean", "--merge-base", sha]).toOption =
      some { repoRoot := "..", mergeBase := sha, requireClean := true } ∧
    (parseCodeownersTouchedArgs []).isOk = false ∧
    (parseCodeownersTouchedArgs ["--merge-base", "notasha"]).isOk = false ∧
    (parseCodeownersTouchedArgs ["--merge-base", sha, "--unknown"]).isOk = false ∧
    (parseCodeownersTouchedArgs ["--repo", "", "--merge-base", sha]).isOk = false ∧
    (parseCodeownersTouchedArgs ["--clean", "--clean", "--merge-base", sha]).isOk = false ∧
    (parseNulDelimitedPaths "").toOption = some [] ∧
    (parseNulDelimitedPaths ("a/b" ++ nul ++ "c/d" ++ nul)).toOption = some ["a/b", "c/d"] ∧
    (parseNulDelimitedPaths "a/b").isOk = false ∧
    (parseNulDelimitedPaths ("a/b" ++ nul ++ nul)).isOk = false := by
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

private theorem nameEq_eq_true_iff : ∀ a b : Lean.Name,
    AcornModuleInventory.nameEq a b = true ↔ a = b
  | .anonymous, .anonymous => by simp [AcornModuleInventory.nameEq]
  | .anonymous, .str _ _ => by simp [AcornModuleInventory.nameEq]
  | .anonymous, .num _ _ => by simp [AcornModuleInventory.nameEq]
  | .str _ _, .anonymous => by simp [AcornModuleInventory.nameEq]
  | .num _ _, .anonymous => by simp [AcornModuleInventory.nameEq]
  | .str _ _, .num _ _ => by simp [AcornModuleInventory.nameEq]
  | .num _ _, .str _ _ => by simp [AcornModuleInventory.nameEq]
  | .str p1 s1, .str p2 s2 => by
    simp only [AcornModuleInventory.nameEq, Bool.and_eq_true, beq_iff_eq,
      nameEq_eq_true_iff p1 p2, Lean.Name.str.injEq]
    exact ⟨fun ⟨hs, hp⟩ => ⟨hp, hs⟩, fun ⟨hp, hs⟩ => ⟨hs, hp⟩⟩
  | .num p1 n1, .num p2 n2 => by
    simp only [AcornModuleInventory.nameEq, Bool.and_eq_true, beq_iff_eq,
      nameEq_eq_true_iff p1 p2, Lean.Name.num.injEq]
    exact ⟨fun ⟨hn, hp⟩ => ⟨hp, hn⟩, fun ⟨hp, hn⟩ => ⟨hn, hp⟩⟩

private theorem nameInList_eq_true_iff (xs : List Lean.Name) (z : Lean.Name) :
    nameInList xs z = true ↔ z ∈ xs := by
  unfold nameInList
  simp only [List.any_eq_true, nameEq_eq_true_iff]
  exact ⟨fun ⟨x, hx, hxz⟩ => hxz ▸ hx, fun hz => ⟨z, hz, rfl⟩⟩

private theorem mem_depsInSet_iff (edges : List (Lean.Name × List Lean.Name))
    (nodes : List Lean.Name) (u d : Lean.Name) :
    d ∈ depsInSet edges nodes u ↔ d ∈ edgesFor edges u ∧ d ∈ nodes := by
  unfold depsInSet
  simp only [List.mem_filter, nameInList_eq_true_iff]

private theorem partitionReady_spec :
    ∀ rem : List (Lean.Name × List Lean.Name),
      let res := partitionReady rem
      (∀ u, u ∈ res.1 → (u, []) ∈ rem) ∧
        (∀ entry, entry ∈ res.2 → entry ∈ rem) ∧
        List.Perm (rem.map Prod.fst) (res.1 ++ res.2.map Prod.fst)
  | [] => by simp [partitionReady]
  | (u, []) :: rest => by
    have ⟨h1, h2, hperm⟩ := partitionReady_spec rest
    simp only [partitionReady, List.map_cons, List.cons_append]
    refine ⟨fun w hw => ?_, fun e he => List.Mem.tail _ (h2 e he), List.Perm.cons u hperm⟩
    cases hw with
    | head => exact List.Mem.head rest
    | tail _ htl => exact List.Mem.tail _ (h1 w htl)
  | (u, d :: ds) :: rest => by
    have ⟨h1, h2, hperm⟩ := partitionReady_spec rest
    simp only [partitionReady, List.map_cons]
    refine ⟨fun w hw => List.Mem.tail _ (h1 w hw), fun e he => ?_, ?_⟩
    · cases he with
      | head => exact List.Mem.head rest
      | tail _ htl => exact List.Mem.tail _ (h2 e htl)
    · exact (List.Perm.cons u hperm).trans List.perm_middle.symm

private def RevClosed (depsOf : Lean.Name → List Lean.Name) : List Lean.Name → Prop
  | [] => True
  | u :: rest => (∀ d, d ∈ depsOf u → d ∈ rest) ∧ RevClosed depsOf rest

private theorem revClosed_append_of_deps_in_tail {depsOf : Lean.Name → List Lean.Name} :
    ∀ (xs acc : List Lean.Name),
      (∀ u, u ∈ xs → ∀ d, d ∈ depsOf u → d ∈ acc) →
      RevClosed depsOf acc →
      RevClosed depsOf (xs ++ acc)
  | [], acc, _, hacc => hacc
  | x :: xs, acc, hxs, hacc => by
    refine ⟨fun d hd => List.mem_append_right xs (hxs x (List.Mem.head xs) d hd), ?_⟩
    exact revClosed_append_of_deps_in_tail xs acc
      (fun u hu d hd => hxs u (List.Mem.tail x hu) d hd) hacc

private theorem revClosed_prefix_closed {depsOf : Lean.Name → List Lean.Name} :
    ∀ {acc : List Lean.Name}, RevClosed depsOf acc →
      ∀ (m : Nat) (u d : Lean.Name),
        u ∈ acc.reverse.take m → d ∈ depsOf u → d ∈ acc.reverse.take m
  | [], _, _, _, _, hu, _ => by simp at hu
  | w :: rest, ⟨hw, hrest⟩, m, u, d, hu, hd => by
    simp only [List.reverse_cons] at hu ⊢
    by_cases hm : m ≤ rest.reverse.length
    · rw [List.take_append_of_le_length hm] at hu ⊢
      exact revClosed_prefix_closed hrest m u d hu hd
    · have hge : (rest.reverse ++ [w]).length ≤ m := by
        simp only [List.length_append, List.length_singleton]
        omega
      rw [List.take_of_length_le hge] at hu ⊢
      rw [List.mem_append, List.mem_singleton] at hu
      rcases hu with hurest | huw
      · have huTake : u ∈ rest.reverse.take rest.reverse.length := by
          rwa [List.take_length]
        have hdTake := revClosed_prefix_closed hrest rest.reverse.length u d huTake hd
        rw [List.take_length] at hdTake
        exact List.mem_append_left [w] hdTake
      · subst huw
        exact List.mem_append_left [u] (List.mem_reverse.mpr (hw d hd))

private theorem kahnLayerLoop_sound (depsOf : Lean.Name → List Lean.Name) (nodes : List Lean.Name) :
    ∀ fuel wave rem acc layered,
      (∀ v ds, (v, ds) ∈ rem → ∀ d, d ∈ depsOf v → d ∈ acc.map Prod.fst ∨ d ∈ ds) →
      RevClosed depsOf (acc.map Prod.fst) →
      List.Perm (rem.map Prod.fst ++ acc.map Prod.fst) nodes →
      kahnLayerLoop fuel wave rem acc = .ok layered →
      (∀ (m : Nat) (u d : Lean.Name),
        u ∈ (layered.map Prod.fst).take m → d ∈ depsOf u → d ∈ (layered.map Prod.fst).take m) ∧
        List.Perm (layered.map Prod.fst) nodes
  | _, _, [], acc, layered, _, hclosed, hperm, hok => by
    simp only [kahnLayerLoop, Except.ok.injEq] at hok
    subst hok
    rw [List.map_reverse]
    refine ⟨revClosed_prefix_closed hclosed, ?_⟩
    simp only [List.map_nil, List.nil_append] at hperm
    exact (List.reverse_perm (acc.map Prod.fst)).trans hperm
  | 0, _, _ :: _, _, _, _, _, _, hok => by
    simp [kahnLayerLoop] at hok
  | fuel + 1, wave, entry :: remTail, acc, layered, hrem, hclosed, hperm, hok => by
    simp only [kahnLayerLoop] at hok
    have hSpec := partitionReady_spec (entry :: remTail)
    cases hEmpty : (partitionReady (entry :: remTail)).1.isEmpty with
    | true =>
      rw [hEmpty] at hok
      simp only [↓reduceIte] at hok
      cases hok
    | false =>
      rw [hEmpty] at hok
      simp only [Bool.false_eq_true, ↓reduceIte] at hok
      let ready := (partitionReady (entry :: remTail)).1
      let waiting := (partitionReady (entry :: remTail)).2
      let tagged := ready.map fun u => (u, wave)
      have ⟨hReadyMem, hWaitSub, hPartPerm⟩ := hSpec
      have hTaggedMap : tagged.reverse.map Prod.fst = ready.reverse := by
        simp only [tagged, List.map_reverse, List.map_map, Function.comp_def, List.map_id']
      have hReadyDeps : ∀ u, u ∈ ready → ∀ d, d ∈ depsOf u → d ∈ acc.map Prod.fst := by
        intro u hu d hd
        rcases hrem u [] (hReadyMem u hu) d hd with hacc | hnil
        · exact hacc
        · cases hnil
      have hAcc'Map : (tagged.reverse ++ acc).map Prod.fst = ready.reverse ++ acc.map Prod.fst := by
        rw [List.map_append, hTaggedMap]
      have hClosed' : RevClosed depsOf ((tagged.reverse ++ acc).map Prod.fst) := by
        rw [hAcc'Map]
        exact revClosed_append_of_deps_in_tail ready.reverse (acc.map Prod.fst)
          (fun u hu d hd => hReadyDeps u (List.mem_reverse.mp hu) d hd) hclosed
      have hRem' : ∀ v ds', (v, ds') ∈ removeDeps ready waiting →
          ∀ d, d ∈ depsOf v → d ∈ (tagged.reverse ++ acc).map Prod.fst ∨ d ∈ ds' := by
        intro v ds' hv d hd
        unfold removeDeps at hv
        rw [List.mem_map] at hv
        rcases hv with ⟨⟨v0, ds0⟩, hv0Mem, hv0Eq⟩
        simp only [Prod.mk.injEq] at hv0Eq
        rcases hv0Eq with ⟨rfl, rfl⟩
        rw [hAcc'Map]
        rcases hrem v0 ds0 (hWaitSub (v0, ds0) hv0Mem) d hd with hacc | hds0
        · exact Or.inl (List.mem_append_right ready.reverse hacc)
        · by_cases hdReady : d ∈ ready
          · exact Or.inl (List.mem_append_left (acc.map Prod.fst) (List.mem_reverse.mpr hdReady))
          · refine Or.inr (List.mem_filter.mpr ⟨hds0, ?_⟩)
            have hNotIn : nameInList ready d = false := by
              cases hIn : nameInList ready d with
              | false => rfl
              | true => exact absurd ((nameInList_eq_true_iff ready d).mp hIn) hdReady
            simp [hNotIn]
      have hRemoveMap : (removeDeps ready waiting).map Prod.fst = waiting.map Prod.fst := by
        unfold removeDeps
        rw [List.map_map]
        rfl
      have hPerm' : List.Perm
          ((removeDeps ready waiting).map Prod.fst ++ (tagged.reverse ++ acc).map Prod.fst) nodes := by
        rw [hRemoveMap, hAcc'Map]
        have hstep1 : List.Perm
            (waiting.map Prod.fst ++ (ready.reverse ++ acc.map Prod.fst))
            ((ready.reverse ++ waiting.map Prod.fst) ++ acc.map Prod.fst) := by
          rw [← List.append_assoc]
          exact List.Perm.append_right (acc.map Prod.fst) List.perm_append_comm
        have hstep2 : List.Perm
            ((ready.reverse ++ waiting.map Prod.fst) ++ acc.map Prod.fst)
            ((ready ++ waiting.map Prod.fst) ++ acc.map Prod.fst) :=
          List.Perm.append_right (acc.map Prod.fst)
            (List.Perm.append_right (waiting.map Prod.fst) (List.reverse_perm ready))
        have hstep3 : List.Perm
            ((ready ++ waiting.map Prod.fst) ++ acc.map Prod.fst)
            ((entry :: remTail).map Prod.fst ++ acc.map Prod.fst) :=
          List.Perm.append_right (acc.map Prod.fst) hPartPerm.symm
        exact ((hstep1.trans hstep2).trans hstep3).trans hperm
      exact kahnLayerLoop_sound depsOf nodes fuel (wave + 1)
        (removeDeps ready waiting) (tagged.reverse ++ acc) layered hRem' hClosed' hPerm' hok

private theorem kahnTopoSortLayered_perm_and_prefix_closed
    (verifModules : List Lean.Name)
    (edges : List (Lean.Name × List Lean.Name))
    (layered : List (Lean.Name × Nat))
    (hSort : kahnTopoSortLayered verifModules edges = .ok layered) :
    (∀ (m : Nat) (u d : Lean.Name),
      u ∈ (layered.map Prod.fst).take m → d ∈ edgesFor edges u → d ∈ verifModules →
        d ∈ (layered.map Prod.fst).take m) ∧
      List.Perm (layered.map Prod.fst) (AcornOwnershipAudit.sortDedupNames verifModules) := by
  unfold kahnTopoSortLayered at hSort
  let nodes := AcornOwnershipAudit.sortDedupNames verifModules
  have hrem0 : ∀ v ds, (v, ds) ∈ kahnInit nodes edges →
      ∀ d, d ∈ depsInSet edges nodes v → d ∈ (([] : List (Lean.Name × Nat)).map Prod.fst) ∨ d ∈ ds := by
    intro v ds hv d hd
    unfold kahnInit at hv
    rw [List.mem_map] at hv
    rcases hv with ⟨v0, _, hv0Eq⟩
    simp only [Prod.mk.injEq] at hv0Eq
    rcases hv0Eq with ⟨rfl, rfl⟩
    exact Or.inr hd
  have hperm0 : List.Perm ((kahnInit nodes edges).map Prod.fst ++ ([] : List (Lean.Name × Nat)).map Prod.fst) nodes := by
    unfold kahnInit
    simp only [List.map_nil, List.append_nil, List.map_map]
    simpa only [Function.comp_def, List.map_id'] using List.Perm.refl nodes
  have ⟨hclosed, hperm⟩ :=
    kahnLayerLoop_sound (depsInSet edges nodes) nodes nodes.length 0 (kahnInit nodes edges) [] layered
      hrem0 trivial hperm0 hSort
  refine ⟨fun m u d hu hedge hd => ?_, hperm⟩
  have hdNodes : d ∈ nodes := (AcornOwnershipAudit.mem_sortDedupNames_iff verifModules d).mpr hd
  exact hclosed m u d hu ((mem_depsInSet_iff edges nodes u d).mpr ⟨hedge, hdNodes⟩)

private theorem kahnTopoSort_prefix_dep_closed
    (verifModules : List Lean.Name)
    (edges : List (Lean.Name × List Lean.Name))
    (layered : List (Lean.Name × Nat)) (k n : Nat) (u d : Lean.Name)
    (hSort : kahnTopoSortLayered verifModules edges = .ok layered)
    (hu : u ∈ verifPrefixSlice layered k n)
    (hedge : d ∈ edgesFor edges u)
    (hd : d ∈ verifModules) :
    d ∈ verifPrefixSlice layered k n :=
  (kahnTopoSortLayered_perm_and_prefix_closed verifModules edges layered hSort).1
    (verifPrefixCount layered k n) u d hu hedge hd

private theorem list_take_append_drop_take {α : Type} :
    ∀ (xs : List α) (a b : Nat), a ≤ b →
      xs.take a ++ (xs.drop a).take (b - a) = xs.take b
  | [], _, _, _ => by simp
  | x :: xs, 0, b, _ => by simp
  | x :: xs, a + 1, 0, h => by omega
  | x :: xs, a + 1, b + 1, h => by
    simp only [List.take_succ_cons, List.drop_succ_cons, List.cons_append,
      Nat.add_sub_add_right]
    exact congrArg (List.cons x) (list_take_append_drop_take xs a b (by omega))

private theorem prefixIndexForTargetAux_ge :
    ∀ (ws : List Nat) (target acc idx : Nat),
      idx ≤ prefixIndexForTargetAux ws target acc idx
  | [], _, _, idx => Nat.le_refl idx
  | w :: ws, target, acc, idx => by
    unfold prefixIndexForTargetAux
    dsimp only
    split
    · omega
    · exact Nat.le_trans (Nat.le_succ idx) (prefixIndexForTargetAux_ge ws target (acc + w) (idx + 1))

private theorem prefixIndexForTargetAux_le :
    ∀ (ws : List Nat) (target acc idx : Nat),
      prefixIndexForTargetAux ws target acc idx ≤ idx + ws.length
  | [], _, _, idx => by simp [prefixIndexForTargetAux]
  | w :: ws, target, acc, idx => by
    unfold prefixIndexForTargetAux
    dsimp only
    split
    · simp only [List.length_cons]
      omega
    · have ih := prefixIndexForTargetAux_le ws target (acc + w) (idx + 1)
      simp only [List.length_cons]
      omega

private theorem prefixIndexForTargetAux_mono :
    ∀ (ws : List Nat) (t₁ t₂ acc idx : Nat), t₁ ≤ t₂ →
      prefixIndexForTargetAux ws t₁ acc idx ≤ prefixIndexForTargetAux ws t₂ acc idx
  | [], _, _, _, idx, _ => Nat.le_refl idx
  | w :: ws, t₁, t₂, acc, idx, h => by
    unfold prefixIndexForTargetAux
    dsimp only
    split
    · split
      · exact Nat.le_refl _
      · exact prefixIndexForTargetAux_ge ws t₂ (acc + w) (idx + 1)
    · split
      · omega
      · exact prefixIndexForTargetAux_mono ws t₁ t₂ (acc + w) (idx + 1) h

private theorem prefixIndexForTarget_le (weights : List Nat) (target : Nat) :
    prefixIndexForTarget weights target ≤ weights.length := by
  unfold prefixIndexForTarget
  split
  · exact Nat.zero_le _
  · simpa only [Nat.zero_add] using prefixIndexForTargetAux_le weights target 0 0

private theorem prefixIndexForTarget_mono (weights : List Nat) (t₁ t₂ : Nat) (h : t₁ ≤ t₂) :
    prefixIndexForTarget weights t₁ ≤ prefixIndexForTarget weights t₂ := by
  unfold prefixIndexForTarget
  split
  · exact Nat.zero_le _
  · split
    · rename_i h1 h2
      simp only [beq_iff_eq] at h1 h2
      omega
    · exact prefixIndexForTargetAux_mono weights t₁ t₂ 0 0 h

private theorem verifWeightedPrefixCount_le_length (weights : List Nat) (k n : Nat) :
    verifWeightedPrefixCount weights k n ≤ weights.length := by
  unfold verifWeightedPrefixCount
  dsimp only
  split
  · exact Nat.zero_le _
  · split
    · exact Nat.le_refl _
    · split
      · omega
      · omega

private theorem verifWeightedPrefixCount_mono (weights : List Nat) (k₁ k₂ n : Nat) (h : k₁ ≤ k₂) :
    verifWeightedPrefixCount weights k₁ n ≤ verifWeightedPrefixCount weights k₂ n := by
  unfold verifWeightedPrefixCount
  dsimp only
  split
  · exact Nat.zero_le _
  · rename_i hk1Ne
    simp only [beq_iff_eq] at hk1Ne
    have hk2Ne : (k₂ == 0) = false := by
      simp only [beq_eq_false_iff_ne]
      omega
    simp only [hk2Ne, Bool.false_eq_true, ↓reduceIte]
    by_cases h1 : n ≤ k₁
    · have h2 : n ≤ k₂ := Nat.le_trans h1 h
      simp only [h1, h2, ↓reduceIte, Nat.le_refl]
    · simp only [h1, ↓reduceIte]
      by_cases h2 : n ≤ k₂
      · simp only [h2, ↓reduceIte]
        split <;> omega
      · simp only [h2, ↓reduceIte]
        have hRaw :
            prefixIndexForTarget weights ((sumWeights weights * k₁) / n) ≤
              prefixIndexForTarget weights ((sumWeights weights * k₂) / n) :=
          prefixIndexForTarget_mono weights _ _
            (Nat.div_le_div_right (Nat.mul_le_mul_left (sumWeights weights) h))
        by_cases hLt : weights.length < n
        · simp only [hLt, ↓reduceIte]
          omega
        · simp only [hLt, ↓reduceIte]
          omega

private theorem verifPrefixCount_mono (layered : List (Lean.Name × Nat)) (k₁ k₂ n : Nat)
    (h : k₁ ≤ k₂) :
    verifPrefixCount layered k₁ n ≤ verifPrefixCount layered k₂ n :=
  verifWeightedPrefixCount_mono (verifLayeredWeights layered) k₁ k₂ n h

private theorem verifPrefixSlice_eq_flatten_parts (layered : List (Lean.Name × Nat)) :
    ∀ k n,
      ((List.range k).map fun i => verifPartSlice layered (i + 1) n).flatten =
        verifPrefixSlice layered k n
  | 0, n => by
    simp [verifPrefixSlice, verifPrefixCount, verifWeightedPrefixCount]
  | k + 1, n => by
    rw [List.range_succ, List.map_append, List.map_singleton, List.flatten_append,
      List.flatten_singleton, verifPrefixSlice_eq_flatten_parts layered k n]
    unfold verifPrefixSlice verifPartSlice
    simp only [Nat.add_sub_cancel]
    exact list_take_append_drop_take (layered.map Prod.fst)
      (verifPrefixCount layered k n)
      (verifPrefixCount layered (k + 1) n)
      (verifPrefixCount_mono layered k (k + 1) n (Nat.le_succ k))

private theorem verifAllPartSlices_flatten (layered : List (Lean.Name × Nat)) (n : Nat) (hn : 0 < n) :
    (verifAllPartSlices layered n).flatten = layered.map Prod.fst := by
  unfold verifAllPartSlices
  rw [verifPrefixSlice_eq_flatten_parts layered n n]
  unfold verifPrefixSlice verifPrefixCount verifWeightedPrefixCount verifLayeredWeights
  have hnNe : (n == 0) = false := by
    simp only [beq_eq_false_iff_ne]
    omega
  simp only [hnNe, Bool.false_eq_true, ↓reduceIte, Nat.le_refl, List.length_map]
  simpa only [List.length_map] using List.take_length (l := layered.map Prod.fst)

private theorem verifPartSlice_subset_prefix (layered : List (Lean.Name × Nat)) (k n : Nat) (hk1 : 1 ≤ k) :
    ∀ u, u ∈ verifPartSlice layered k n → u ∈ verifPrefixSlice layered k n := by
  intro u hu
  have hfl := verifPrefixSlice_eq_flatten_parts layered k n
  rw [← hfl, List.mem_flatten]
  refine ⟨verifPartSlice layered k n, ?_, hu⟩
  rw [List.mem_map]
  refine ⟨k - 1, List.mem_range.mpr (by omega), ?_⟩
  have hkEq : k - 1 + 1 = k := by omega
  rw [hkEq]

private theorem kahnTopoSort_part_dep_le_slice
    (verifModules : List Lean.Name)
    (edges : List (Lean.Name × List Lean.Name))
    (layered : List (Lean.Name × Nat)) (k n : Nat) (u d : Lean.Name)
    (hSort : kahnTopoSortLayered verifModules edges = .ok layered)
    (hk1 : 1 ≤ k)
    (hu : u ∈ verifPartSlice layered k n)
    (hedge : d ∈ edgesFor edges u)
    (hd : d ∈ verifModules) :
    ∃ j, 1 ≤ j ∧ j ≤ k ∧ d ∈ verifPartSlice layered j n := by
  have huPref := verifPartSlice_subset_prefix layered k n hk1 u hu
  have hdPref := kahnTopoSort_prefix_dep_closed verifModules edges layered k n u d hSort huPref hedge hd
  rw [← verifPrefixSlice_eq_flatten_parts layered k n, List.mem_flatten] at hdPref
  rcases hdPref with ⟨sl, hslMem, hdSl⟩
  rw [List.mem_map] at hslMem
  rcases hslMem with ⟨i, hiRange, rfl⟩
  have hiLt : i < k := List.mem_range.mp hiRange
  exact ⟨i + 1, Nat.succ_le_succ (Nat.zero_le i), hiLt, hdSl⟩

private theorem nodup_flatten_unique_idx {α : Type} :
    ∀ (ls : List (List α)) (i j : Nat) (hi : i < ls.length) (hj : j < ls.length) (x : α),
      ls.flatten.Nodup → x ∈ ls[i] → x ∈ ls[j] → i = j
  | [], _, _, hi, _, _, _, _, _ => by simp at hi
  | l :: ls, 0, 0, _, _, _, _, _, _ => rfl
  | l :: ls, 0, j + 1, _, hj, x, hnd, hxi, hxj => by
    rw [List.flatten_cons, List.nodup_append] at hnd
    have hj' : j < ls.length := by simp at hj; omega
    have hfl : x ∈ ls.flatten := List.mem_flatten.mpr ⟨ls[j]'hj', List.getElem_mem hj', hxj⟩
    exact absurd rfl (hnd.2.2 x hxi x hfl)
  | l :: ls, i + 1, 0, hi, _, x, hnd, hxi, hxj => by
    rw [List.flatten_cons, List.nodup_append] at hnd
    have hi' : i < ls.length := by simp at hi; omega
    have hfl : x ∈ ls.flatten := List.mem_flatten.mpr ⟨ls[i]'hi', List.getElem_mem hi', hxi⟩
    exact absurd rfl (hnd.2.2 x hxj x hfl)
  | l :: ls, i + 1, j + 1, hi, hj, x, hnd, hxi, hxj => by
    rw [List.flatten_cons, List.nodup_append] at hnd
    exact congrArg Nat.succ (nodup_flatten_unique_idx ls i j
      (by simp at hi; omega) (by simp at hj; omega) x hnd.2.1 hxi hxj)

private theorem kahnTopoSort_partition_covers
    (verifModules : List Lean.Name)
    (edges : List (Lean.Name × List Lean.Name))
    (layered : List (Lean.Name × Nat)) (n : Nat)
    (hSort : kahnTopoSortLayered verifModules edges = .ok layered)
    (hn : 0 < n) :
    (verifAllPartSlices layered n).flatten = layered.map Prod.fst ∧
      (layered.map Prod.fst).Nodup ∧
      (∀ m, m ∈ verifModules ↔ ∃ k, 1 ≤ k ∧ k ≤ n ∧ m ∈ verifPartSlice layered k n) ∧
      (∀ j k m, 1 ≤ j → j ≤ n → 1 ≤ k → k ≤ n →
        m ∈ verifPartSlice layered j n → m ∈ verifPartSlice layered k n → j = k) := by
  have hfl := verifAllPartSlices_flatten layered n hn
  have hperm := (kahnTopoSortLayered_perm_and_prefix_closed verifModules edges layered hSort).2
  have hnodup : (layered.map Prod.fst).Nodup :=
    hperm.nodup_iff.mpr (AcornOwnershipAudit.sortDedupNames_nodup verifModules)
  refine ⟨hfl, hnodup, ?_, ?_⟩
  · intro m
    constructor
    · intro hm
      have hmNodes : m ∈ AcornOwnershipAudit.sortDedupNames verifModules :=
        (AcornOwnershipAudit.mem_sortDedupNames_iff verifModules m).mpr hm
      have hmOrd : m ∈ layered.map Prod.fst := hperm.mem_iff.mpr hmNodes
      rw [← hfl, List.mem_flatten] at hmOrd
      rcases hmOrd with ⟨sl, hslMem, hmSl⟩
      unfold verifAllPartSlices at hslMem
      rw [List.mem_map] at hslMem
      rcases hslMem with ⟨i, hiRange, rfl⟩
      have hiLt : i < n := List.mem_range.mp hiRange
      exact ⟨i + 1, Nat.succ_le_succ (Nat.zero_le i), hiLt, hmSl⟩
    · rintro ⟨k, hk1, hkn, hmSl⟩
      have hmFl : m ∈ (verifAllPartSlices layered n).flatten := by
        rw [List.mem_flatten]
        refine ⟨verifPartSlice layered k n, ?_, hmSl⟩
        unfold verifAllPartSlices
        rw [List.mem_map]
        refine ⟨k - 1, List.mem_range.mpr (by omega), ?_⟩
        have hkEq : k - 1 + 1 = k := by omega
        rw [hkEq]
      rw [hfl] at hmFl
      exact (AcornOwnershipAudit.mem_sortDedupNames_iff verifModules m).mp (hperm.mem_iff.mp hmFl)
  · intro j k m hj1 hjn hk1 hkn hmj hmk
    have hlsNd : (verifAllPartSlices layered n).flatten.Nodup := by rwa [hfl]
    have hlen : (verifAllPartSlices layered n).length = n := by
      simp [verifAllPartSlices]
    have hjLt : j - 1 < (verifAllPartSlices layered n).length := by omega
    have hkLt : k - 1 < (verifAllPartSlices layered n).length := by omega
    have hmj' : m ∈ (verifAllPartSlices layered n)[j - 1] := by
      simp only [verifAllPartSlices, List.getElem_map, List.getElem_range]
      have hEq : j - 1 + 1 = j := by omega
      rwa [hEq]
    have hmk' : m ∈ (verifAllPartSlices layered n)[k - 1] := by
      simp only [verifAllPartSlices, List.getElem_map, List.getElem_range]
      have hEq : k - 1 + 1 = k := by omega
      rwa [hEq]
    have hidx := nodup_flatten_unique_idx (verifAllPartSlices layered n) (j - 1) (k - 1)
      hjLt hkLt m hlsNd hmj' hmk'
    omega

private theorem verifPrefixCount_bounds (layered : List (Lean.Name × Nat)) (k n : Nat)
    (hTotal : n ≤ layered.length) (hk1 : 1 ≤ k) (hkn : k < n) :
    1 ≤ verifPrefixCount layered k n ∧ verifPrefixCount layered k n < layered.length := by
  unfold verifPrefixCount verifWeightedPrefixCount verifLayeredWeights
  have hkNe : (k == 0) = false := by
    simp only [beq_eq_false_iff_ne]
    omega
  have hNotLe : ¬ (n ≤ k) := by omega
  have hNotLt : ¬ (layered.length < n) := by omega
  simp only [hkNe, Bool.false_eq_true, ↓reduceIte, hNotLe, List.length_map, hNotLt]
  omega

private theorem stage1_stage2_core_exe_partition (entry : String × Lean.Name)
    (hCore : AcornOwnership.isCoreExecutable entry = true) :
    (isStage1CoreExecutable entry = true ∧ isStage2ToolExecutable entry = false) ∨
    (isStage1CoreExecutable entry = false ∧ isStage2ToolExecutable entry = true) := by
  unfold isStage2ToolExecutable
  cases h : isStage1CoreExecutable entry <;> simp [hCore]

private theorem parseVerifPartArgs_sound (args : List String) (k n : Nat)
    (h : parseVerifPartArgs args = .ok (k, n)) :
    2 ≤ n ∧ 1 ≤ k ∧ k < n := by
  unfold parseVerifPartArgs at h
  split at h
  · split at h
    · split at h
      · rename_i hcond
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        exact ⟨hcond.1.1, hcond.1.2, hcond.2⟩
      · cases h
    · cases h
  · cases h

private theorem stage1_stage2_root_partition
    (isStage1Tool : Lean.Name → Bool) (name : Lean.Name)
    (hNotDeferred : AcornModuleInventory.isDeferredHostAppModule name = false) :
    (isStage1RootModule isStage1Tool name = true ∧
      isStage2VerifRootModule isStage1Tool name = false) ∨
    (isStage1RootModule isStage1Tool name = false ∧
      isStage2VerifRootModule isStage1Tool name = true) := by
  unfold isStage2VerifRootModule
  cases h : isStage1RootModule isStage1Tool name <;> simp [hNotDeferred]

private def nameListEq : List Lean.Name → List Lean.Name → Bool
  | [], [] => true
  | x :: xs, y :: ys => AcornModuleInventory.nameEq x y && nameListEq xs ys
  | _, _ => false

private def nameListListEq : List (List Lean.Name) → List (List Lean.Name) → Bool
  | [], [] => true
  | x :: xs, y :: ys => nameListEq x y && nameListListEq xs ys
  | _, _ => false

private def layeredListEq : List (Lean.Name × Nat) → List (Lean.Name × Nat) → Bool
  | [], [] => true
  | (x, dx) :: xs, (y, dy) :: ys => AcornModuleInventory.nameEq x y && dx == dy && layeredListEq xs ys
  | _, _ => false

private theorem selfCheck_buildVerifPart :
    (parseVerifPartArgs ["1", "5"]).toOption = some (1, 5) ∧
    (parseVerifPartArgs ["4", "5"]).toOption = some (4, 5) ∧
    (parseVerifPartArgs ["1", "4"]).toOption = some (1, 4) ∧
    (parseVerifPartArgs ["1", "2"]).toOption = some (1, 2) ∧
    (parseVerifPartArgs []).isOk = false ∧
    (parseVerifPartArgs ["1"]).isOk = false ∧
    (parseVerifPartArgs ["1", "5", "6"]).isOk = false ∧
    (parseVerifPartArgs ["0", "5"]).isOk = false ∧
    (parseVerifPartArgs ["5", "5"]).isOk = false ∧
    (parseVerifPartArgs ["6", "5"]).isOk = false ∧
    (parseVerifPartArgs ["1", "1"]).isOk = false ∧
    (parseVerifPartArgs ["1", "0"]).isOk = false ∧
    (parseVerifPartArgs ["01", "5"]).isOk = false ∧
    (parseVerifPartArgs ["-1", "5"]).isOk = false ∧
    (parseVerifPartArgs ["a", "5"]).isOk = false ∧
    (parseVerifPartArgs ["1", "b"]).isOk = false ∧
    (match kahnTopoSortLayered
      [`AcornVerif.Top, `AcornVerif.MidB, `AcornVerif.MidA, `AcornVerif.Base]
      [(`AcornVerif.Top, [`AcornVerif.MidB, `AcornVerif.MidA]),
        (`AcornVerif.MidB, [`AcornVerif.Base, `Acorn.State]),
        (`AcornVerif.MidA, [`AcornVerif.Base]),
        (`AcornVerif.Base, [`Acorn.State])] with
      | .ok lyr =>
        layeredListEq lyr
          [(`AcornVerif.Base, 0), (`AcornVerif.MidA, 1), (`AcornVerif.MidB, 1), (`AcornVerif.Top, 2)]
      | .error _ => false) = true ∧
    (kahnTopoSort [`AcornVerif.A, `AcornVerif.B]
      [(`AcornVerif.A, [`AcornVerif.B]), (`AcornVerif.B, [`AcornVerif.A])]).isOk = false ∧
    (kahnTopoSort [`AcornVerif.Self] [(`AcornVerif.Self, [`AcornVerif.Self])]).isOk = false ∧
    nameListEq
      (verifPrefixSlice
        [(`AcornVerif.Base, 0), (`AcornVerif.MidA, 1), (`AcornVerif.MidB, 1), (`AcornVerif.Top, 2)] 1 4)
      [`AcornVerif.Base] = true ∧
    nameListEq
      (verifPrefixSlice
        [(`AcornVerif.Base, 0), (`AcornVerif.MidA, 1), (`AcornVerif.MidB, 1), (`AcornVerif.Top, 2)] 2 4)
      [`AcornVerif.Base, `AcornVerif.MidA] = true ∧
    nameListListEq
      (verifAllPartSlices
        [(`AcornVerif.Base, 0), (`AcornVerif.MidA, 1), (`AcornVerif.MidB, 1), (`AcornVerif.Top, 2)] 4)
      [[`AcornVerif.Base], [`AcornVerif.MidA], [`AcornVerif.MidB], [`AcornVerif.Top]] = true ∧
    verifWeightedPrefixCount [8, 8, 8, 8, 16, 16] 1 2 = 4 ∧
    isStage1CoreExecutable ("acorn-core", `Entry.AcornCore) = true ∧
    isStage1CoreExecutable ("wire-agent", `Entry.WireAgent) = true ∧
    isStage1CoreExecutable ("acorn-gates", `AcornTools.Gate) = true ∧
    isStage1CoreExecutable ("lean-boundary-audit", `AcornTools.Boundary.Main) = true ∧
    isStage1CoreExecutable ("native-audit", `AcornTools.Native.Audit) = false ∧
    isStage2ToolExecutable ("native-audit", `AcornTools.Native.Audit) = true ∧
    isStage2ToolExecutable ("ownership-audit", `AcornTools.OwnershipAudit) = true ∧
    isStage2ToolExecutable ("corpus-audit", `AcornTools.Corpus.Main) = true ∧
    isStage2ToolExecutable ("theorem-count", `AcornTools.TheoremCount) = true ∧
    isStage2ToolExecutable ("intent-check", `AcornTools.Intent) = true ∧
    isStage2ToolExecutable ("frame-check", `AcornTools.Frame) = true ∧
    isStage2ToolExecutable ("acorn-viewer", `Entry.AcornViewer) = false ∧
    isStage1RootModule (fun m => AcornModuleInventory.nameEq m `AcornTools.Gate) `Acorn.State = true ∧
    isStage1RootModule (fun m => AcornModuleInventory.nameEq m `AcornTools.Gate) `AcornTools.Gate = true ∧
    isStage1RootModule (fun m => AcornModuleInventory.nameEq m `AcornTools.Gate)
      `AcornTools.Native.Audit = false ∧
    isStage2VerifRootModule (fun m => AcornModuleInventory.nameEq m `AcornTools.Gate)
      `AcornTools.Native.Audit = true ∧
    isStage2VerifRootModule (fun m => AcornModuleInventory.nameEq m `AcornTools.Gate)
      `AcornTools.Native.RuntimeResources.CostedSelfCheckCore = true ∧
    isStage2VerifRootModule (fun m => AcornModuleInventory.nameEq m `AcornTools.Gate)
      `AcornTools.Corpus.StudiesSelfCheck = true ∧
    isStage2VerifRootModule (fun m => AcornModuleInventory.nameEq m `AcornTools.Gate)
      `AcornVerif.Kernel = true ∧
    isStage2VerifRootModule (fun m => AcornModuleInventory.nameEq m `AcornTools.Gate)
      `AcornTools.AxiomPins.VerifCore = true ∧
    isStage2VerifRootModule (fun m => AcornModuleInventory.nameEq m `AcornTools.Gate)
      `AcornVerif.Decimal = false := by
  decide

end AcornGate

def main (args : List String) : IO UInt32 := do
  try
    match args with
    | [] => AcornGate.verify
    | ["build-executing"] => AcornGate.buildExecuting
    | "build-verif-part" :: rest => AcornGate.buildVerifPart rest
    | ["host-apps"] => AcornGate.verifyHostApps
    | "collision-check" :: rest => AcornCollisionAudit.run rest
    | "unused-imports" :: rest => AcornUnusedImports.run rest
    | "artifact-cache" :: rest => AcornArtifactCache.run rest
    | "replay-preflight" :: rest => return (← AcornReplayPreflight.run rest)
    | "codeowners-touched" :: rest => AcornGate.codeownersTouched rest
    | ["diagnostics"] =>
      AcornGate.lake #["build", "acorn-core"]
      AcornGate.audits
      IO.println "Optional mutation diagnostics passed; this is not ordinary merge verification."
    | _ =>
      throw (IO.userError
        ("usage: acorn-gates [build-executing | build-verif-part <k> <N> | host-apps | " ++
          "collision-check | unused-imports | artifact-cache | replay-preflight | " ++
          "codeowners-touched | diagnostics]"))
    return 0
  catch error =>
    IO.eprintln s!"acorn-gates: {error}"
    return 1
