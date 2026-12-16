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

@[expose] def stage1ToolRoots : List Lean.Name :=
  `Bootstrap :: (AcornOwnership.executables.filter AcornOwnership.isCoreExecutable).toList.map Prod.snd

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

@[expose] def pickReady :
    List (Lean.Name × List Lean.Name) →
      Option (Lean.Name × List (Lean.Name × List Lean.Name))
  | [] => none
  | (u, []) :: rest => some (u, rest)
  | entry :: rest =>
    match pickReady rest with
    | none => none
    | some (u, rest') => some (u, entry :: rest')

@[expose] def removeDep (u : Lean.Name) (rem : List (Lean.Name × List Lean.Name)) :
    List (Lean.Name × List Lean.Name) :=
  rem.map fun (v, ds) => (v, ds.filter fun d => !AcornModuleInventory.nameEq d u)

@[expose] def kahnLoop :
    Nat → List (Lean.Name × List Lean.Name) → List Lean.Name → Except String (List Lean.Name)
  | _, [], acc => .ok acc.reverse
  | 0, _, _ => .error "build-verif-part: Kahn topological sort fuel exhausted"
  | fuel + 1, rem, acc =>
    match pickReady rem with
    | none =>
      let cycleNodes := String.intercalate ", " (rem.map fun p => toString p.1)
      .error s!"build-verif-part: dependency cycle among verification modules ({rem.length}): {cycleNodes}"
    | some (u, rest) =>
      kahnLoop fuel (removeDep u rest) (u :: acc)

def kahnTopoSort (verifModules : List Lean.Name)
    (edges : List (Lean.Name × List Lean.Name)) : Except String (List Lean.Name) :=
  let nodes := AcornOwnershipAudit.sortDedupNames verifModules
  kahnLoop nodes.length (kahnInit nodes edges) []

@[expose] def verifPrefixCount (total k n : Nat) : Nat :=
  (total * k) / n

@[expose] def verifPrefixSlice (order : List Lean.Name) (k n : Nat) : List Lean.Name :=
  order.take (verifPrefixCount order.length k n)

@[expose] def verifPartSlice (order : List Lean.Name) (k n : Nat) : List Lean.Name :=
  let lo := verifPrefixCount order.length (k - 1) n
  let hi := verifPrefixCount order.length k n
  (order.drop lo).take (hi - lo)

@[expose] def verifAllPartSlices (order : List Lean.Name) (n : Nat) : List (List Lean.Name) :=
  (List.range n).map fun i => verifPartSlice order (i + 1) n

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
    AcornOwnership.isCoreExecutable (includeVerification := false)
  IO.println ("build-executing: sources admitted; " ++
    "executing modules, reachable tools, core executables, and executing local packages built")

def buildVerifPart (args : List String) : IO Unit := do
  let (k, n) ← IO.ofExcept (parseVerifPartArgs args)
  let admitted ← admitSources (!AcornModuleInventory.isDeferredHostAppModule ·) false
  let stage1Tools := stage1ReachableTools admitted.hotModules admitted.sortedEdges
  let verifRoots := admitted.rootModules.filter
    (isStage2VerifRootModule (stage1Tools.contains ·))
  let verifAll := verifRoots.toList ++ admitted.verifLocalModules.toList
  let ordered ← IO.ofExcept (kahnTopoSort verifAll admitted.sortedEdges.toList)
  if ordered.isEmpty then
    throw (IO.userError "build-verif-part: no verification modules discovered")
  if ordered.length < n then
    throw (IO.userError
      s!"build-verif-part: partition count N={n} exceeds verification module count {ordered.length}")
  let prefixSlice := (verifPrefixSlice ordered k n).toArray
  if prefixSlice.isEmpty then
    throw (IO.userError s!"build-verif-part: empty prefix slice for {k}/{n}")
  lake (#["build"] ++ moduleBuildRequests prefixSlice)
  IO.println (s!"build-verif-part {k}/{n}: sources admitted " ++
    s!"({prefixSlice.size}/{ordered.length} verification modules built)")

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

private theorem pickReady_spec :
    ∀ {rem : List (Lean.Name × List Lean.Name)} {u : Lean.Name}
      {rest : List (Lean.Name × List Lean.Name)},
      pickReady rem = some (u, rest) →
      (u, []) ∈ rem ∧
        (∀ entry, entry ∈ rest → entry ∈ rem) ∧
        List.Perm (rem.map Prod.fst) (u :: rest.map Prod.fst)
  | [], _, _, h => by simp [pickReady] at h
  | (w, []) :: tl, u, rest, h => by
    simp only [pickReady, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨List.Mem.head tl, fun _ he => List.Mem.tail _ he, List.Perm.refl _⟩
  | (w, d :: ds) :: tl, u, rest, h => by
    simp only [pickReady] at h
    cases hp : pickReady tl with
    | none => rw [hp] at h; cases h
    | some p =>
      rcases p with ⟨u', rest'⟩
      rw [hp] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      have ⟨hmem, hsub, hperm⟩ := pickReady_spec hp
      refine ⟨List.Mem.tail _ hmem, fun e he => ?_, ?_⟩
      · cases he with
        | head => exact List.Mem.head _
        | tail _ htl => exact List.Mem.tail _ (hsub e htl)
      · simp only [List.map_cons]
        exact (List.Perm.cons w hperm).trans (List.Perm.swap u' w (rest'.map Prod.fst))

private def RevClosed (depsOf : Lean.Name → List Lean.Name) : List Lean.Name → Prop
  | [] => True
  | u :: rest => (∀ d, d ∈ depsOf u → d ∈ rest) ∧ RevClosed depsOf rest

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

private theorem kahnLoop_sound (depsOf : Lean.Name → List Lean.Name) (nodes : List Lean.Name) :
    ∀ fuel rem acc order,
      (∀ v ds, (v, ds) ∈ rem → ∀ d, d ∈ depsOf v → d ∈ acc ∨ d ∈ ds) →
      RevClosed depsOf acc →
      List.Perm (rem.map Prod.fst ++ acc) nodes →
      kahnLoop fuel rem acc = .ok order →
      (∀ (m : Nat) (u d : Lean.Name),
        u ∈ order.take m → d ∈ depsOf u → d ∈ order.take m) ∧
        List.Perm order nodes
  | _, [], acc, order, _, hclosed, hperm, hok => by
    simp only [kahnLoop, Except.ok.injEq] at hok
    subst hok
    refine ⟨revClosed_prefix_closed hclosed, ?_⟩
    simp only [List.map_nil, List.nil_append] at hperm
    exact (List.reverse_perm acc).trans hperm
  | 0, _ :: _, _, _, _, _, _, hok => by
    simp [kahnLoop] at hok
  | fuel + 1, entry :: remTail, acc, order, hrem, hclosed, hperm, hok => by
    simp only [kahnLoop] at hok
    cases hp : pickReady (entry :: remTail) with
    | none => rw [hp] at hok; cases hok
    | some p =>
      rcases p with ⟨u, rest⟩
      rw [hp] at hok
      have ⟨huMem, hrestSub, hpickPerm⟩ := pickReady_spec hp
      have huDeps : ∀ d, d ∈ depsOf u → d ∈ acc := by
        intro d hd
        rcases hrem u [] huMem d hd with hacc | hnil
        · exact hacc
        · cases hnil
      have hrem' : ∀ v ds', (v, ds') ∈ removeDep u rest →
          ∀ d, d ∈ depsOf v → d ∈ u :: acc ∨ d ∈ ds' := by
        intro v ds' hv d hd
        unfold removeDep at hv
        rw [List.mem_map] at hv
        rcases hv with ⟨⟨v0, ds0⟩, hv0Mem, hv0Eq⟩
        simp only [Prod.mk.injEq] at hv0Eq
        rcases hv0Eq with ⟨rfl, rfl⟩
        rcases hrem v0 ds0 (hrestSub (v0, ds0) hv0Mem) d hd with hacc | hds0
        · exact Or.inl (List.Mem.tail u hacc)
        · by_cases hdu : d = u
          · subst hdu; exact Or.inl (List.Mem.head acc)
          · refine Or.inr (List.mem_filter.mpr ⟨hds0, ?_⟩)
            have hneq : AcornModuleInventory.nameEq d u = false := by
              cases heq : AcornModuleInventory.nameEq d u with
              | false => rfl
              | true => exact absurd ((nameEq_eq_true_iff d u).mp heq) hdu
            simp [hneq]
      have hmapEq : (removeDep u rest).map Prod.fst = rest.map Prod.fst := by
        unfold removeDep
        rw [List.map_map]
        rfl
      have hperm' : List.Perm ((removeDep u rest).map Prod.fst ++ (u :: acc)) nodes := by
        rw [hmapEq]
        have hstep1 : List.Perm (rest.map Prod.fst ++ (u :: acc)) ((u :: rest.map Prod.fst) ++ acc) := by
          simpa only [List.cons_append] using List.perm_middle
        have hstep2 : List.Perm ((u :: rest.map Prod.fst) ++ acc)
            ((entry :: remTail).map Prod.fst ++ acc) :=
          List.Perm.append_right acc hpickPerm.symm
        exact (hstep1.trans hstep2).trans hperm
      exact kahnLoop_sound depsOf nodes fuel (removeDep u rest) (u :: acc) order
        hrem' ⟨huDeps, hclosed⟩ hperm' hok

private theorem kahnTopoSort_perm_and_prefix_closed
    (verifModules : List Lean.Name)
    (edges : List (Lean.Name × List Lean.Name))
    (order : List Lean.Name)
    (hSort : kahnTopoSort verifModules edges = .ok order) :
    (∀ (m : Nat) (u d : Lean.Name),
      u ∈ order.take m → d ∈ edgesFor edges u → d ∈ verifModules → d ∈ order.take m) ∧
      List.Perm order (AcornOwnershipAudit.sortDedupNames verifModules) := by
  unfold kahnTopoSort at hSort
  let nodes := AcornOwnershipAudit.sortDedupNames verifModules
  have hrem0 : ∀ v ds, (v, ds) ∈ kahnInit nodes edges →
      ∀ d, d ∈ depsInSet edges nodes v → d ∈ ([] : List Lean.Name) ∨ d ∈ ds := by
    intro v ds hv d hd
    unfold kahnInit at hv
    rw [List.mem_map] at hv
    rcases hv with ⟨v0, _, hv0Eq⟩
    simp only [Prod.mk.injEq] at hv0Eq
    rcases hv0Eq with ⟨rfl, rfl⟩
    exact Or.inr hd
  have hperm0 : List.Perm ((kahnInit nodes edges).map Prod.fst ++ []) nodes := by
    unfold kahnInit
    rw [List.append_nil, List.map_map]
    simpa only [Function.comp_def, List.map_id'] using List.Perm.refl nodes
  have ⟨hclosed, hperm⟩ :=
    kahnLoop_sound (depsInSet edges nodes) nodes nodes.length (kahnInit nodes edges) [] order
      hrem0 trivial hperm0 hSort
  refine ⟨fun m u d hu hedge hd => ?_, hperm⟩
  have hdNodes : d ∈ nodes := (AcornOwnershipAudit.mem_sortDedupNames_iff verifModules d).mpr hd
  exact hclosed m u d hu ((mem_depsInSet_iff edges nodes u d).mpr ⟨hedge, hdNodes⟩)

private theorem kahnTopoSort_prefix_dep_closed
    (verifModules : List Lean.Name)
    (edges : List (Lean.Name × List Lean.Name))
    (order : List Lean.Name) (k n : Nat) (u d : Lean.Name)
    (hSort : kahnTopoSort verifModules edges = .ok order)
    (hu : u ∈ verifPrefixSlice order k n)
    (hedge : d ∈ edgesFor edges u)
    (hd : d ∈ verifModules) :
    d ∈ verifPrefixSlice order k n :=
  (kahnTopoSort_perm_and_prefix_closed verifModules edges order hSort).1
    (verifPrefixCount order.length k n) u d hu hedge hd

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

private theorem verifPrefixCount_mono (total k₁ k₂ n : Nat) (h : k₁ ≤ k₂) :
    verifPrefixCount total k₁ n ≤ verifPrefixCount total k₂ n := by
  unfold verifPrefixCount
  exact Nat.div_le_div_right (Nat.mul_le_mul_left total h)

private theorem verifPrefixSlice_eq_flatten_parts (order : List Lean.Name) :
    ∀ k n,
      ((List.range k).map fun i => verifPartSlice order (i + 1) n).flatten =
        verifPrefixSlice order k n
  | 0, n => by
    simp [verifPrefixSlice, verifPrefixCount]
  | k + 1, n => by
    rw [List.range_succ, List.map_append, List.map_singleton, List.flatten_append,
      List.flatten_singleton, verifPrefixSlice_eq_flatten_parts order k n]
    unfold verifPrefixSlice verifPartSlice
    simp only [Nat.add_sub_cancel]
    exact list_take_append_drop_take order
      (verifPrefixCount order.length k n)
      (verifPrefixCount order.length (k + 1) n)
      (verifPrefixCount_mono order.length k (k + 1) n (Nat.le_succ k))

private theorem verifAllPartSlices_flatten (order : List Lean.Name) (n : Nat) (hn : 0 < n) :
    (verifAllPartSlices order n).flatten = order := by
  unfold verifAllPartSlices
  rw [verifPrefixSlice_eq_flatten_parts order n n]
  unfold verifPrefixSlice verifPrefixCount
  rw [Nat.mul_div_cancel order.length hn, List.take_length]

private theorem verifPartSlice_subset_prefix (order : List Lean.Name) (k n : Nat) (hk1 : 1 ≤ k) :
    ∀ u, u ∈ verifPartSlice order k n → u ∈ verifPrefixSlice order k n := by
  intro u hu
  have hfl := verifPrefixSlice_eq_flatten_parts order k n
  rw [← hfl, List.mem_flatten]
  refine ⟨verifPartSlice order k n, ?_, hu⟩
  rw [List.mem_map]
  refine ⟨k - 1, List.mem_range.mpr (by omega), ?_⟩
  have hkEq : k - 1 + 1 = k := by omega
  rw [hkEq]

private theorem kahnTopoSort_part_dep_le_slice
    (verifModules : List Lean.Name)
    (edges : List (Lean.Name × List Lean.Name))
    (order : List Lean.Name) (k n : Nat) (u d : Lean.Name)
    (hSort : kahnTopoSort verifModules edges = .ok order)
    (hk1 : 1 ≤ k)
    (hu : u ∈ verifPartSlice order k n)
    (hedge : d ∈ edgesFor edges u)
    (hd : d ∈ verifModules) :
    ∃ j, 1 ≤ j ∧ j ≤ k ∧ d ∈ verifPartSlice order j n := by
  have huPref := verifPartSlice_subset_prefix order k n hk1 u hu
  have hdPref := kahnTopoSort_prefix_dep_closed verifModules edges order k n u d hSort huPref hedge hd
  rw [← verifPrefixSlice_eq_flatten_parts order k n, List.mem_flatten] at hdPref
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
    (order : List Lean.Name) (n : Nat)
    (hSort : kahnTopoSort verifModules edges = .ok order)
    (hn : 0 < n) :
    (verifAllPartSlices order n).flatten = order ∧
      order.Nodup ∧
      (∀ m, m ∈ verifModules ↔ ∃ k, 1 ≤ k ∧ k ≤ n ∧ m ∈ verifPartSlice order k n) ∧
      (∀ j k m, 1 ≤ j → j ≤ n → 1 ≤ k → k ≤ n →
        m ∈ verifPartSlice order j n → m ∈ verifPartSlice order k n → j = k) := by
  have hfl := verifAllPartSlices_flatten order n hn
  have hperm := (kahnTopoSort_perm_and_prefix_closed verifModules edges order hSort).2
  have hnodup : order.Nodup :=
    hperm.nodup_iff.mpr (AcornOwnershipAudit.sortDedupNames_nodup verifModules)
  refine ⟨hfl, hnodup, ?_, ?_⟩
  · intro m
    constructor
    · intro hm
      have hmNodes : m ∈ AcornOwnershipAudit.sortDedupNames verifModules :=
        (AcornOwnershipAudit.mem_sortDedupNames_iff verifModules m).mpr hm
      have hmOrd : m ∈ order := hperm.mem_iff.mpr hmNodes
      rw [← hfl, List.mem_flatten] at hmOrd
      rcases hmOrd with ⟨sl, hslMem, hmSl⟩
      unfold verifAllPartSlices at hslMem
      rw [List.mem_map] at hslMem
      rcases hslMem with ⟨i, hiRange, rfl⟩
      have hiLt : i < n := List.mem_range.mp hiRange
      exact ⟨i + 1, Nat.succ_le_succ (Nat.zero_le i), hiLt, hmSl⟩
    · rintro ⟨k, hk1, hkn, hmSl⟩
      have hmFl : m ∈ (verifAllPartSlices order n).flatten := by
        rw [List.mem_flatten]
        refine ⟨verifPartSlice order k n, ?_, hmSl⟩
        unfold verifAllPartSlices
        rw [List.mem_map]
        refine ⟨k - 1, List.mem_range.mpr (by omega), ?_⟩
        have hkEq : k - 1 + 1 = k := by omega
        rw [hkEq]
      rw [hfl] at hmFl
      exact (AcornOwnershipAudit.mem_sortDedupNames_iff verifModules m).mp (hperm.mem_iff.mp hmFl)
  · intro j k m hj1 hjn hk1 hkn hmj hmk
    have hlsNd : (verifAllPartSlices order n).flatten.Nodup := by rwa [hfl]
    have hlen : (verifAllPartSlices order n).length = n := by
      simp [verifAllPartSlices]
    have hjLt : j - 1 < (verifAllPartSlices order n).length := by omega
    have hkLt : k - 1 < (verifAllPartSlices order n).length := by omega
    have hmj' : m ∈ (verifAllPartSlices order n)[j - 1] := by
      simp only [verifAllPartSlices, List.getElem_map, List.getElem_range]
      have hEq : j - 1 + 1 = j := by omega
      rwa [hEq]
    have hmk' : m ∈ (verifAllPartSlices order n)[k - 1] := by
      simp only [verifAllPartSlices, List.getElem_map, List.getElem_range]
      have hEq : k - 1 + 1 = k := by omega
      rwa [hEq]
    have hidx := nodup_flatten_unique_idx (verifAllPartSlices order n) (j - 1) (k - 1)
      hjLt hkLt m hlsNd hmj' hmk'
    omega

private theorem verifPrefixCount_bounds (total k n : Nat)
    (hTotal : n ≤ total) (hk1 : 1 ≤ k) (hkn : k < n) :
    1 ≤ verifPrefixCount total k n ∧ verifPrefixCount total k n < total := by
  unfold verifPrefixCount
  have hnPos : 0 < n := by omega
  constructor
  · have hge : n ≤ total * k :=
      Nat.le_trans hTotal (Nat.le_mul_of_pos_right total (by omega))
    exact Nat.le_div_iff_mul_le hnPos |>.mpr (by simpa only [Nat.one_mul] using hge)
  · have hlt : total * k < total * n := Nat.mul_lt_mul_of_pos_left hkn (by omega)
    exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm n total]; exact hlt)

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

private theorem selfCheck_buildVerifPart :
    (parseVerifPartArgs ["1", "4"]).toOption = some (1, 4) ∧
    (parseVerifPartArgs ["3", "4"]).toOption = some (3, 4) ∧
    (parseVerifPartArgs ["1", "2"]).toOption = some (1, 2) ∧
    (parseVerifPartArgs []).isOk = false ∧
    (parseVerifPartArgs ["1"]).isOk = false ∧
    (parseVerifPartArgs ["1", "4", "5"]).isOk = false ∧
    (parseVerifPartArgs ["0", "4"]).isOk = false ∧
    (parseVerifPartArgs ["4", "4"]).isOk = false ∧
    (parseVerifPartArgs ["5", "4"]).isOk = false ∧
    (parseVerifPartArgs ["1", "1"]).isOk = false ∧
    (parseVerifPartArgs ["1", "0"]).isOk = false ∧
    (parseVerifPartArgs ["01", "4"]).isOk = false ∧
    (parseVerifPartArgs ["-1", "4"]).isOk = false ∧
    (parseVerifPartArgs ["a", "4"]).isOk = false ∧
    (parseVerifPartArgs ["1", "b"]).isOk = false ∧
    (match kahnTopoSort
      [`AcornVerif.Top, `AcornVerif.MidB, `AcornVerif.MidA, `AcornVerif.Base]
      [(`AcornVerif.Top, [`AcornVerif.MidB, `AcornVerif.MidA]),
        (`AcornVerif.MidB, [`AcornVerif.Base, `Acorn.State]),
        (`AcornVerif.MidA, [`AcornVerif.Base]),
        (`AcornVerif.Base, [`Acorn.State])] with
      | .ok ord => nameListEq ord [`AcornVerif.Base, `AcornVerif.MidA, `AcornVerif.MidB, `AcornVerif.Top]
      | .error _ => false) = true ∧
    (kahnTopoSort [`AcornVerif.A, `AcornVerif.B]
      [(`AcornVerif.A, [`AcornVerif.B]), (`AcornVerif.B, [`AcornVerif.A])]).isOk = false ∧
    (kahnTopoSort [`AcornVerif.Self] [(`AcornVerif.Self, [`AcornVerif.Self])]).isOk = false ∧
    nameListEq
      (verifPrefixSlice [`AcornVerif.Base, `AcornVerif.MidA, `AcornVerif.MidB, `AcornVerif.Top] 1 4)
      [`AcornVerif.Base] = true ∧
    nameListEq
      (verifPrefixSlice [`AcornVerif.Base, `AcornVerif.MidA, `AcornVerif.MidB, `AcornVerif.Top] 2 4)
      [`AcornVerif.Base, `AcornVerif.MidA] = true ∧
    nameListListEq
      (verifAllPartSlices [`AcornVerif.Base, `AcornVerif.MidA, `AcornVerif.MidB, `AcornVerif.Top] 4)
      [[`AcornVerif.Base], [`AcornVerif.MidA], [`AcornVerif.MidB], [`AcornVerif.Top]] = true ∧
    isStage1RootModule (fun m => AcornModuleInventory.nameEq m `AcornTools.Gate) `Acorn.State = true ∧
    isStage1RootModule (fun m => AcornModuleInventory.nameEq m `AcornTools.Gate) `AcornTools.Gate = true ∧
    isStage1RootModule (fun m => AcornModuleInventory.nameEq m `AcornTools.Gate)
      `AcornTools.Native.RuntimeResources.CostedSelfCheckCore = false ∧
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
