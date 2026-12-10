module

import AcornTools.Artifacts
public import AcornTools.ModuleInventory
public import AcornTools.Ownership
import AcornTools.TrackedFiles

public section

namespace AcornOwnershipAudit
open Lean

def require (condition : Bool) (message : String) : IO Unit :=
  unless condition do throw (IO.userError s!"ownership: {message}")

@[expose] def umbrellaBarrels : List Name :=
  AcornModuleInventory.umbrellaBarrels

@[expose] def isUmbrellaBarrel (mod : Name) : Bool :=
  umbrellaBarrels.any (AcornModuleInventory.nameEq · mod)

@[expose] def isHotModule (mod : Name) : Bool :=
  !AcornModuleInventory.isArchiveModule mod &&
    !AcornModuleInventory.isDeferredHostAppModule mod

@[expose] def activeIntentRoots : List Name := [
  `AcornVerif.Intent.OwnersLog,
  `AcornVerif.Intent.Executions,
  `AcornVerif.Intent.Required,
  `AcornVerif.Intent.HashImplementation,
  `AcornVerif.Intent.OneStreamBlindCompare,
  `AcornVerif.Intent.WorldInterfaceBlindCases
]

@[expose] def isActiveRoot (mod : Name) : Bool :=
  if !isHotModule mod || isUmbrellaBarrel mod then
    false
  else
    AcornModuleInventory.nameEq mod `Bootstrap ||
      AcornOwnership.executables.toList.any
        (fun entry => AcornModuleInventory.nameEq entry.2 mod) ||
      activeIntentRoots.any (AcornModuleInventory.nameEq · mod) ||
      AcornModuleInventory.isShardUnder `AcornVerif.Targets mod ||
      AcornModuleInventory.nameEq mod `AcornVerif.ChallengeBoard ||
      AcornModuleInventory.isDecisionRegistry mod ||
      AcornModuleInventory.isProofDecisionRegistry mod ||
      AcornModuleInventory.hotReflectionPinModules.any
        (AcornModuleInventory.nameEq · mod)

@[expose] def byteArrayCmpAux (a b : Array UInt8) : Nat → Nat → Ordering
  | 0, _ =>
    if a.size < b.size then .lt
    else if b.size < a.size then .gt
    else .eq
  | fuel + 1, i =>
    match a[i]?, b[i]? with
    | some x, some y =>
      let xn := x.toNat
      let yn := y.toNat
      if xn < yn then .lt
      else if yn < xn then .gt
      else byteArrayCmpAux a b fuel (i + 1)
    | some _, none => .gt
    | none, some _ => .lt
    | none, none => .eq

@[expose] def strCmp (a b : String) : Ordering :=
  let ba := a.toByteArray.data
  let bb := b.toByteArray.data
  byteArrayCmpAux ba bb (min ba.size bb.size) 0

@[expose] def nameCmp : Name → Name → Ordering
  | .anonymous, .anonymous => .eq
  | .anonymous, _ => .lt
  | _, .anonymous => .gt
  | .str p1 s1, .str p2 s2 =>
    match strCmp s1 s2 with
    | .eq => nameCmp p1 p2
    | ord => ord
  | .str _ _, .num _ _ => .lt
  | .num _ _, .str _ _ => .gt
  | .num p1 n1, .num p2 n2 =>
    if n1 < n2 then .lt
    else if n2 < n1 then .gt
    else nameCmp p1 p2

@[expose] def mergeNamesAux : Nat → List Name → List Name → List Name
  | 0, xs, ys => xs ++ ys
  | _, [], ys => ys
  | _, xs, [] => xs
  | fuel + 1, x :: xs, y :: ys =>
    match nameCmp x y with
    | .lt => x :: mergeNamesAux fuel xs (y :: ys)
    | .gt => y :: mergeNamesAux fuel (x :: xs) ys
    | .eq => x :: mergeNamesAux fuel xs ys

@[expose] def mergeNames (xs ys : List Name) : List Name :=
  mergeNamesAux (xs.length + ys.length) xs ys

@[expose] def splitNames : List Name → List Name × List Name
  | [] => ([], [])
  | [x] => ([x], [])
  | x :: y :: rest =>
    let (l, r) := splitNames rest
    (x :: l, y :: r)

@[expose] def sortDedupNamesAux : Nat → List Name → List Name
  | 0, xs => xs
  | _ + 1, [] => []
  | _ + 1, [x] => [x]
  | fuel + 1, xs =>
    let (l, r) := splitNames xs
    mergeNames (sortDedupNamesAux fuel l) (sortDedupNamesAux fuel r)

@[expose] def sortDedupNames (xs : List Name) : List Name :=
  sortDedupNamesAux (xs.length + 1) xs

@[expose] def indexOfSortedAux (nodes : Array Name) (target : Name) :
    Nat → Nat → Nat → Option Nat
  | 0, _, _ => none
  | fuel + 1, lo, hi =>
    if lo ≥ hi then none
    else
      let mid := lo + (hi - lo) / 2
      match nodes[mid]? with
      | none => none
      | some cur =>
        match nameCmp target cur with
        | .eq => some mid
        | .lt => indexOfSortedAux nodes target fuel lo mid
        | .gt => indexOfSortedAux nodes target fuel (mid + 1) hi

@[expose] def indexOfSorted (nodes : Array Name) (target : Name) : Option Nat :=
  indexOfSortedAux nodes target (nodes.size + 1) 0 nodes.size

@[expose] def buildAdj (nodes : Array Name) (edges : List (Name × List Name)) :
    Array (List Nat) :=
  edges.foldl (init := (List.replicate nodes.size []).toArray) fun adj (src, dsts) =>
    match indexOfSorted nodes src with
    | none => adj
    | some i =>
      let prev := match adj[i]? with | some xs => xs | none => []
      let next := dsts.foldl (init := prev) fun acc dst =>
        match indexOfSorted nodes dst with
        | some j => j :: acc
        | none => acc
      adj.setIfInBounds i next

@[expose] def seedRootsAux (nodes : Array Name) :
    Nat → List Nat → Array Bool → List Nat × Array Bool
  | 0, work, vis => (work, vis)
  | i + 1, work, vis =>
    match nodes[i]? with
    | some mod =>
      if isActiveRoot mod then
        seedRootsAux nodes i (i :: work) (vis.setIfInBounds i true)
      else
        seedRootsAux nodes i work vis
    | none => seedRootsAux nodes i work vis

@[expose] def visitReachableAux (adj : Array (List Nat)) :
    Nat → List Nat → Array Bool → Array Bool
  | 0, _, visited => visited
  | _, [], visited => visited
  | fuel + 1, u :: rest, visited =>
    let neighbors := match adj[u]? with | some xs => xs | none => []
    let (nextWork, nextVisited) :=
      neighbors.foldl (init := (rest, visited)) fun (work, vis) v =>
        let seen := match vis[v]? with | some b => b | none => true
        if seen then (work, vis)
        else (v :: work, vis.setIfInBounds v true)
    visitReachableAux adj fuel nextWork nextVisited

@[expose] def collectUnvisitedAux (nodes : Array Name) (visited : Array Bool) :
    Nat → List Name → List Name
  | 0, acc => acc
  | i + 1, acc =>
    let seen := match visited[i]? with | some b => b | none => true
    let acc' :=
      if seen then acc
      else match nodes[i]? with
        | some mod => mod :: acc
        | none => acc
    collectUnvisitedAux nodes visited i acc'

@[expose] def hotNonBarrelNodes (modules : List Name) : Array Name :=
  let hotNonBarrels := modules.filter fun mod => isHotModule mod && !isUmbrellaBarrel mod
  (sortDedupNames hotNonBarrels).toArray

@[expose] def unreachableHotModulesPure (modules : List Name)
    (edges : List (Name × List Name)) : List Name :=
  let nodes := hotNonBarrelNodes modules
  let adj := buildAdj nodes edges
  let (initWork, initVisited) :=
    seedRootsAux nodes nodes.size [] (List.replicate nodes.size false).toArray
  let finalVisited := visitReachableAux adj nodes.size initWork initVisited
  collectUnvisitedAux nodes finalVisited nodes.size []

@[expose] def checkActiveRootReachabilityPure (modules : List Name)
    (edges : List (Name × List Name)) : Except String Unit := do
  let nodes := hotNonBarrelNodes modules
  if nodes.isEmpty then
    throw "orphan-module audit: no hot non-barrel modules discovered"
  let orphans := unreachableHotModulesPure modules edges
  unless orphans.isEmpty do
    let names := String.intercalate ", " (orphans.map toString)
    throw s!"orphan modules unreachable from active roots ({orphans.length}): {names}"

private def parseSourceDirectImports (pkgDir : System.FilePath) (mod : Name) :
    IO (List Name) := do
  let some parts := AcornArtifacts.moduleComponents? mod
    | throw (IO.userError s!"ownership: invalid module path components for {mod}")
  let srcPath := AcornArtifacts.moduleRelPath pkgDir parts "lean"
  let text ← IO.FS.readFile srcPath
  let inputCtx := Parser.mkInputContext text srcPath.toString
  let (header, _, messages) ← Parser.parseHeader inputCtx
  if messages.hasErrors then
    throw (IO.userError s!"ownership: header parse error in {srcPath}")
  let imps := Elab.headerToImports header (includeInit := false)
  return (imps.map (·.module)).toList

private def discoverLocalWorkspaceSourceTargets (rootModules : Array Name)
    (requireClean : Bool := true) : IO (Array (Name × System.FilePath)) := do
  if requireClean then
    AcornTrackedFiles.verifyGitRoot ".." "" true
  AcornTrackedFiles.ensureTrackedRegular "." "lean/" "lake-manifest.json" false
  let lock ← IO.ofExcept (Json.parse (← IO.FS.readFile "lake-manifest.json"))
  let version ← IO.ofExcept (lock.getObjValAs? String "version")
  let rawPkgName ← IO.ofExcept (lock.getObjValAs? String "name")
  require (rawPkgName == "acorn")
    s!"lake-manifest.json package {rawPkgName} differs from expected acorn"
  let packagesDir ← IO.ofExcept (lock.getObjValAs? String "packagesDir")
  let lakeDir ← IO.ofExcept (lock.getObjValAs? String "lakeDir")
  let packages ← IO.ofExcept (lock.getObjValAs? (Array Json) "packages")
  let mut rawEntries : List AcornArtifacts.RawManifestEntry := []
  for entry in packages do
    let parsed ← IO.ofExcept (AcornArtifacts.parseRawManifestEntry entry)
    rawEntries := parsed :: rawEntries
  let specs ← IO.ofExcept (AcornArtifacts.validateManifestLayout version rawPkgName packagesDir
    lakeDir rawEntries.reverse)
  let declaredLocalDirs : List String := specs.filterMap fun spec =>
    match spec.source with
    | .localPath _ => some spec.dirName
    | .git _ => none
  if let some pkgsMeta ← AcornArtifacts.symlinkMetadata? "../packages" then
    require (pkgsMeta.type == .dir) "non-directory local workspace root ../packages"
    let realRoot ← IO.FS.realPath ".."
    let realPackages ← IO.FS.realPath "../packages"
    require (realPackages == realRoot / "packages") "../packages resolves outside repository"
    for entry in ← (System.FilePath.mk "../packages").readDir do
      let name := entry.fileName
      let some _ := AcornModuleInventory.localWorkspacePackageByDir? name
        | throw (IO.userError s!"ownership: unadmitted entry in ../packages: {name}")
    for wp in AcornModuleInventory.localWorkspacePackages do
      let wpDir : System.FilePath := wp.relFromLean
      if let some wpMeta ← AcornArtifacts.symlinkMetadata? wpDir then
        require (wpMeta.type == .dir) s!"non-directory local package {wpDir}"
        let realWp ← IO.FS.realPath wpDir
        require (realWp == realPackages / wp.dirName)
          s!"local package {wpDir} resolves outside {realPackages}"
        require (← AcornArtifacts.symlinkMetadata? (wpDir / ".git")).isNone
          s!"local package {wpDir} must not contain nested .git"
        require (declaredLocalDirs.contains wp.dirName)
          s!"local package packages/{wp.dirName} is absent from lake-manifest.json"
  let mut localPkgs : Array AcornModuleInventory.WorkspacePackage := #[]
  for dirName in declaredLocalDirs do
    let some wp := AcornModuleInventory.localWorkspacePackageByDir? dirName
      | throw (IO.userError s!"ownership: unlisted local workspace package {dirName}")
    localPkgs := localPkgs.push wp
  let pkgTasks ← localPkgs.mapM fun wp =>
    IO.asTask (prio := .dedicated) do
      let pkgMods ← AcornModuleInventory.localPackageModules wp false
      return (wp, pkgMods)
  let pkgResults := pkgTasks.map Task.get
  let rootSet : NameSet := rootModules.foldl (fun s m => s.insert m) {}
  let mut seen : NameSet := {}
  let mut out : Array (Name × System.FilePath) := #[]
  for r in pkgResults do
    let (wp, pkgMods) ← match r with
      | .ok v => pure v
      | .error e => throw e
    let pkgDir : System.FilePath := wp.relFromLean
    for mod in pkgMods do
      require (!rootSet.contains mod && !seen.contains mod)
        s!"local workspace module {mod} collides across packages ({wp.dirName})"
      let badClass := AcornModuleInventory.isToolingModule mod ||
        AcornModuleInventory.isArchiveModule mod
      require (!badClass)
        s!"unsupported tooling or archive module {mod} in {wp.dirName}"
      seen := seen.insert mod
      out := out.push (mod, pkgDir)
  return out

def checkSourceReachability (rootModules : Array Name) (requireClean : Bool := true) : IO Unit := do
  let started ← IO.monoMsNow
  IO.ofExcept (AcornModuleInventory.checkShardsCoveredPure `AcornTools.AxiomPins
    rootModules.toList AcornModuleInventory.registeredAxiomPinShards)
  let localTargets ← discoverLocalWorkspaceSourceTargets rootModules requireClean
  let mut hotTargets : Array (Name × System.FilePath) := #[]
  for mod in rootModules do
    if isHotModule mod then
      hotTargets := hotTargets.push (mod, ".")
  for (mod, pkgDir) in localTargets do
    if isHotModule mod then
      hotTargets := hotTargets.push (mod, pkgDir)
  let workers := min 8 (max 1 hotTargets.size)
  let mut tasks : Array (Task (Except IO.Error (Array (Nat × Name × List Name)))) := #[]
  for w in [:workers] do
    tasks := tasks.push <| ← IO.asTask (prio := .dedicated) do
      let mut loc : Array (Nat × Name × List Name) := #[]
      let mut idx := w
      while idx < hotTargets.size do
        let (mod, pkgDir) := hotTargets[idx]!
        let imps ← parseSourceDirectImports pkgDir mod
        loc := loc.push (idx, mod, imps)
        idx := idx + workers
      return loc
  let results := tasks.map Task.get
  let mut allEdges : Array (Nat × Name × List Name) := Array.mkEmpty hotTargets.size
  for r in results do
    let loc ← match r with
      | .ok v => pure v
      | .error e => throw e
    allEdges := allEdges ++ loc
  let sortedEdges := (allEdges.qsort fun a b => a.1 < b.1).map fun (_, mod, imps) => (mod, imps)
  let hotNames := (hotTargets.map Prod.fst).toList
  IO.ofExcept ((checkActiveRootReachabilityPure hotNames sortedEdges.toList).mapError
    fun msg => s!"ownership: {msg}")
  let checkedCount := (hotNonBarrelNodes hotNames).size
  let elapsed := (← IO.monoMsNow) - started
  IO.println (s!"ownership: active-root source reachability admitted " ++
    s!"({checkedCount} hot non-barrel modules, 0 orphans, {elapsed} ms)")

inductive TrackedSourceClass where
  | library
  | tooling
  | retiredArchive
  | unowned
  | ambiguous
  deriving BEq, DecidableEq

@[expose] def classifyTrackedSourceModule (name : Name) : TrackedSourceClass :=
  let isLib := AcornModuleInventory.libraryModule name
  let isTool := AcornModuleInventory.isToolingModule name
  if AcornModuleInventory.isArchiveModule name then
    .retiredArchive
  else if isLib && isTool then
    .ambiguous
  else if isLib then
    .library
  else if isTool then
    .tooling
  else
    .unowned

theorem classifyTrackedSourceModule_rejects_archive (name : Name)
    (h : AcornModuleInventory.isArchiveModule name = true) :
    classifyTrackedSourceModule name = .retiredArchive := by
  simp [classifyTrackedSourceModule, h]

private theorem selfCheck_classifyTrackedSourceModule :
    classifyTrackedSourceModule `AcornRung1Archive = .retiredArchive ∧
    classifyTrackedSourceModule `AcornRung1Archive.CurrentMultiStep = .retiredArchive ∧
    classifyTrackedSourceModule `Unowned.Module = .unowned ∧
    classifyTrackedSourceModule `AcornVerif.Endurance = .library ∧
    classifyTrackedSourceModule `AcornVerif.Decimal = .library ∧
    classifyTrackedSourceModule `AcornTools.OwnershipSource = .tooling := by
  decide

def sources : IO (Array Name) := do
  let tracked ← AcornModuleInventory.allTrackedModules
  require (tracked.toList.eraseDups.length == tracked.size) "duplicate discovered module"
  let mut toolCount := 0
  for name in tracked do
    match classifyTrackedSourceModule name with
    | .library => pure ()
    | .tooling => toolCount := toolCount + 1
    | .retiredArchive =>
      require false s!"retired archive module {name} is no longer owned"
    | .unowned =>
      require false s!"unowned maintained module {name}"
    | .ambiguous =>
      require false s!"module owned by multiple classes {name}"
  require (toolCount > 0) "no tooling modules discovered"
  return tracked

def inventory (modules : Array Name) : IO (Array (String × Name) × Array String) := do
  let output ← IO.Process.output (← AcornTrackedFiles.bootstrapProcess
    #["script", "run", "acornTargets"])
  require (output.exitCode == 0) s!"Lake target discovery failed: {output.stderr}"
  let values ← IO.ofExcept ((← IO.ofExcept (Json.parse output.stdout)).getArr?)
  let mut actual := #[]
  let mut waiting := #[]
  for value in values do
    let target ← IO.ofExcept (value.getObjValAs? String "target")
    let owner ← IO.ofExcept (value.getObjValAs? String "module")
    actual := actual.push (target, owner.toName)
    if ← IO.ofExcept (value.getObjValAs? Bool "needs") then waiting := waiting.push target
  require (actual.toList.eraseDups.length == actual.size) "duplicate Lake executable"
  for entry in actual do
    require (AcornOwnership.executables.contains entry) s!"unowned Lake executable {entry}"
  for entry in AcornOwnership.executables do
    require (actual.contains entry) s!"stale executable owner {entry}"
    require (modules.contains entry.2) s!"unmaintained executable root {entry}"
  return (actual, waiting)

def targets (modules : Array Name) : IO (Array (String × Name)) :=
  return (← inventory modules).1

end AcornOwnershipAudit
