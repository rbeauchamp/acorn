module

public import AcornContracts.Provenance
public import AcornTools.Artifacts
public import AcornTools.Boundary.Departures.Blessed
public import AcornTools.Boundary.Departures.Candidates
public import AcornTools.ModuleInventory
import AcornTools.TrackedFiles

public section

namespace AcornDepartureAudit
open Lean Acorn

@[expose] def key : Departure → String := Blessed.key

@[expose] def modules : List (Name × List Departure) := Blessed.modules

@[expose] def types : List Name := Blessed.types

@[expose] def registeredShards : List Name :=
  [`AcornTools.Boundary.Departures.Blessed,
   `AcornTools.Boundary.Departures.Candidates]

private def require (legal : Bool) (message : String) : IO Unit :=
  unless legal do throw (IO.userError s!"departure ownership: {message}")

private def inductiveOwnerOf (env : Environment) (name : Name) : Option Name :=
  match env.find? name with
  | some (.inductInfo _) =>
    (env.constants.map₁.findConstModIdxCached? name).bind fun idx =>
      (env.header.modules[idx]?).map (·.module)
  | _ => none

@[expose] def isQuarantineModule (mod : Name) : Bool :=
  AcornArtifacts.nameIsPrefixOf `Acorn.Handcrafted mod

@[expose] def mergeMaintainedPackages (rootMods : List Name)
    (pkgGroups : List (String × List Name)) : Except String (List Name) := do
  let mut acc : List Name := []
  for mod in rootMods do
    if AcornArtifacts.nameIn acc mod then
      throw s!"duplicate maintained module in root package: {mod}"
    acc := mod :: acc
  for (pkgName, mods) in pkgGroups do
    for mod in mods do
      if AcornArtifacts.nameIn acc mod then
        throw s!"duplicate or colliding maintained module {mod} in {pkgName}"
      acc := mod :: acc
  return acc.reverse

@[expose] def checkLocalPackagesCovered (localExecMods maintained : List Name) :
    Except String Unit := do
  for mod in localExecMods do
    if !AcornModuleInventory.isDecisionRegistry mod &&
        !AcornModuleInventory.isDeferredHostAppModule mod then
      unless AcornArtifacts.nameIn maintained mod do
        throw s!"local executing workspace module {mod} is absent from maintained departure scope"

@[expose] def checkQuarantineInventory (maintained blessedOwners candidateOwners : List Name) :
    Except String (List Name) := do
  let owners := maintained.filter isQuarantineModule
  let allowedOwners := blessedOwners ++ candidateOwners
  if Candidates.hasDupNames owners then
    throw "duplicate quarantine module in maintained inventory"
  if Candidates.hasDupNames blessedOwners then
    throw "duplicate module in blessed departure inventory"
  if Candidates.hasDupNames candidateOwners then
    throw "duplicate module in candidate departure inventory"
  if candidateOwners.any (AcornArtifacts.nameIn blessedOwners) then
    throw "candidate departure module collides with blessed departure inventory"
  unless blessedOwners.all (AcornArtifacts.nameIn owners) &&
      candidateOwners.all (AcornArtifacts.nameIn owners) &&
      owners.length == allowedOwners.length &&
      owners.all (AcornArtifacts.nameIn allowedOwners) do
    throw "quarantine module inventory differs"
  return owners

private def localExecutingWorkspaceGroupsFrom (deps : Array AcornArtifacts.LockedDep)
    (requireClean : Bool := true) : IO (List (String × List Name)) := do
  let declaredLocalDirs := (deps.filter (·.isLocalWorkspace)).toList.map (·.dirName)
  if let some pkgsMeta ← AcornArtifacts.symlinkMetadata? "../packages" then
    unless pkgsMeta.type == .dir do
      throw (IO.userError "departure ownership: non-directory local workspace root ../packages")
    let realRoot ← IO.FS.realPath ".."
    let realPackages ← IO.FS.realPath "../packages"
    unless realPackages == realRoot / "packages" do
      throw (IO.userError "departure ownership: ../packages resolves outside repository")
    for wp in AcornModuleInventory.localExecutingPackages do
      let wpDir : System.FilePath := wp.relFromLean
      if let some wpMeta ← AcornArtifacts.symlinkMetadata? wpDir then
        unless wpMeta.type == .dir do
          throw (IO.userError s!"departure ownership: non-directory local package {wpDir}")
        let realWp ← IO.FS.realPath wpDir
        unless realWp == realPackages / wp.dirName do
          throw (IO.userError
            s!"departure ownership: local package {wpDir} resolves outside {realPackages}")
        if (← AcornArtifacts.symlinkMetadata? (wpDir / ".git")).isSome then
          throw (IO.userError
            s!"departure ownership: local package {wpDir} must not contain nested .git")
        unless declaredLocalDirs.contains wp.dirName do
          throw (IO.userError
            (s!"departure ownership: local executing package packages/{wp.dirName} " ++
              "is absent from lake-manifest.json"))
  let mut localDeps :
      Array (AcornArtifacts.LockedDep × AcornModuleInventory.WorkspacePackage) := #[]
  for dep in deps do
    if dep.isLocalWorkspace then
      let some wp := AcornModuleInventory.localWorkspacePackageByDir? dep.dirName
        | throw (IO.userError
            s!"departure ownership: unlisted local workspace package {dep.dirName}")
      if wp.tier.isExecuting then
        localDeps := localDeps.push (dep, wp)
  let tasks ← localDeps.mapM fun (dep, wp) =>
    IO.asTask (prio := .dedicated) do
      let pkgMods ← AcornModuleInventory.localPackageModules wp requireClean
      let execMods := (pkgMods.filter (!AcornModuleInventory.isDecisionRegistry ·)).toList
      return (dep.dirName, execMods)
  let mut groups : List (String × List Name) := []
  let mut firstErr? : Option IO.Error := none
  for task in tasks do
    match task.get with
    | .ok group => groups := group :: groups
    | .error err =>
      if firstErr?.isNone then
        firstErr? := some err
  if let some err := firstErr? then
    throw err
  return groups.reverse

def localExecutingWorkspaceGroups (requireClean : Bool := true) :
    IO (List (String × List Name)) := do
  let manifest ← AcornArtifacts.admitManifest requireClean (some "acorn")
  localExecutingWorkspaceGroupsFrom manifest.deps requireClean

def checkWith (allRootModules : Array Name) (deps : Array AcornArtifacts.LockedDep)
    (env : Environment) (rootMaintained maintained : Array Name) : IO Unit := do
  let nonArchive := allRootModules.filter (!AcornModuleInventory.isArchiveModule ·)
  IO.ofExcept (AcornModuleInventory.checkShardsCoveredPure `AcornTools.Boundary.Departures
    nonArchive.toList registeredShards)
  IO.ofExcept (Candidates.validateCandidates Candidates.manifests (inductiveOwnerOf env))
  let departures := Blessed.allDepartures
  let some (.inductInfo declaration) := env.find? `Acorn.Departure
    | throw (IO.userError "departure type is not a compiled inductive")
  require (declaration.ctors.length == departures.length &&
    (departures.map Blessed.key).eraseDups.length == departures.length)
    "closed departure domain differs"
  let localGroups ← localExecutingWorkspaceGroupsFrom deps true
  let merged ← IO.ofExcept ((mergeMaintainedPackages rootMaintained.toList localGroups).mapError
    fun msg => s!"departure ownership: {msg}")
  let localExecMods := localGroups.flatMap Prod.snd
  IO.ofExcept ((checkLocalPackagesCovered localExecMods maintained.toList).mapError
    fun msg => s!"departure ownership: {msg}")
  let mergedSet : NameSet := merged.foldl (fun acc m => acc.insert m) {}
  require (maintained.all mergedSet.contains)
    "maintained departure scope contains module outside merged root and local packages"
  let blessedOwners := Blessed.modules.map Prod.fst
  let candidateOwners := Candidates.candidateModules Candidates.manifests
  let allowedOwners := blessedOwners ++ candidateOwners
  discard (IO.ofExcept ((checkQuarantineInventory merged blessedOwners candidateOwners).mapError
    fun msg => s!"departure ownership: {msg}"))
  let blessedOwnerSet : NameSet := blessedOwners.foldl (fun acc m => acc.insert m) {}
  let candidateOwnerSet : NameSet := candidateOwners.foldl (fun acc m => acc.insert m) {}
  for owner in allowedOwners do
    require (env.getModuleIdx? owner).isSome
      s!"quarantine module {owner} is absent from compiled environment"
  let mut actualBlessed : List Name := []
  let mut actualCandidate : List (Name × Name) := []
  let mut seenInductives : NameSet := {}
  for h : modIdx in [:env.header.modules.size] do
    let modName := env.header.modules[modIdx].module
    if AcornArtifacts.nameIsPrefixOf `Init modName ||
        AcornArtifacts.nameIsPrefixOf `Std modName then
      continue
    let some data := env.header.moduleData[modIdx]? | continue
    for cname in data.constNames do
      if seenInductives.contains cname then continue
      seenInductives := seenInductives.insert cname
      if let some (.inductInfo _) := env.find? cname then
        if let some index := env.constants.map₁.findConstModIdxCached? cname then
          if let some owner := (env.header.modules[index]?).map (·.module) then
            if blessedOwnerSet.contains owner then
              actualBlessed := cname :: actualBlessed
            else if candidateOwnerSet.contains owner then
              actualCandidate := (owner, cname) :: actualCandidate
  require (actualBlessed.length == Blessed.types.length &&
    actualBlessed.all (AcornArtifacts.nameIn Blessed.types))
    s!"quarantine data-type inventory differs: {actualBlessed}"
  for (owner, name) in actualCandidate do
    let declared := Candidates.candidateTypesFor Candidates.manifests owner
    require (AcornArtifacts.nameIn declared name)
      s!"undeclared candidate departure data type {name} in {owner}"
  AcornTrackedFiles.ensureTrackedRegular ".." "" "docs/learned-only-binding.md"
  let text ← IO.FS.readFile "../docs/learned-only-binding.md"
  let entries := ((text.splitOn "### D").drop 1).map fun entry =>
    ("D" ++ (entry.takeWhile Char.isDigit).toString, entry)
  require (entries.length == departures.length &&
    (entries.map Prod.fst).eraseDups.length == departures.length) "register entry inventory differs"
  for departure in departures do
    let some (_, entry) := entries.find? (fun row => row.1 == Blessed.key departure)
      | throw (IO.userError s!"missing register {Blessed.key departure}")
    require (entry.contains "*Replacement:*") s!"{Blessed.key departure} omits replacement search"
    for (owner, origins) in Blessed.modules do
      if origins.any (fun origin => Blessed.key origin == Blessed.key departure) then
        require (entry.contains s!"`{owner}`") s!"{Blessed.key departure} omits locus {owner}"
  IO.println "departures: compiled domain, quarantine modules/types and register loci admitted"

def check (env : Environment) (rootMaintained maintained : Array Name) : IO Unit := do
  let allRootModules ← AcornModuleInventory.allTrackedModules
  let manifest ← AcornArtifacts.admitManifest true (some "acorn")
  checkWith allRootModules manifest.deps env rootMaintained maintained

private theorem selfCheck_shards_and_blessed :
    (AcornModuleInventory.checkShardsCoveredPure `AcornTools.Boundary.Departures
      [`Acorn.State, `AcornTools.Boundary.Departures,
       `AcornTools.Boundary.Departures.Blessed,
       `AcornTools.Boundary.Departures.Candidates]
      registeredShards).isOk = true ∧
    (AcornModuleInventory.checkShardsCoveredPure `AcornTools.Boundary.Departures
      [`AcornTools.Boundary.Departures.Blessed,
       `AcornTools.Boundary.Departures.Candidates,
       `AcornTools.Boundary.Departures.Extra]
      registeredShards).isOk = false ∧
    (AcornModuleInventory.checkShardsCoveredPure `AcornTools.Boundary.Departures
      [`AcornTools.Boundary.Departures.Blessed]
      registeredShards).isOk = false ∧
    (AcornModuleInventory.checkShardsCoveredPure `AcornTools.Boundary.Departures
      [`Acorn.State, `AcornTools.Boundary.Departures]
      registeredShards).isOk = false ∧
    (AcornModuleInventory.checkShardsCoveredPure `AcornTools.Boundary.Departures
      [`AcornTools.Boundary.Departures.Blessed,
       `AcornTools.Boundary.Departures.Candidates]
      [`AcornTools.Boundary.Departures.Blessed,
       `AcornTools.Boundary.Departures.Blessed,
       `AcornTools.Boundary.Departures.Candidates]).isOk = false ∧
    Blessed.allDepartures.length = 8 ∧
    Blessed.modules.length = 14 ∧
    Blessed.types.length = 17 := by
  decide

private theorem selfCheck_multiPackage_departures :
    let worldAdapters :=
      [`Acorn.Handcrafted.Signals, `Acorn.Handcrafted.Observation, `Acorn.Handcrafted.Cumulants,
       `Acorn.Handcrafted.GridWorld, `Acorn.Handcrafted.Microduck]
    let baselineHandcrafted :=
      [`Acorn.Handcrafted.FeatureProfile, `Acorn.Handcrafted.TemporalProfile,
       `Acorn.Handcrafted.PredictionControl, `Acorn.Handcrafted.TemporalControl,
       `Acorn.Handcrafted.AgentAlignment, `Acorn.Handcrafted.AgentEpisodes,
       `Acorn.Handcrafted.DrawFirst, `Acorn.Handcrafted.Agent, `Acorn.Handcrafted.StepParts]
    let blessed := Blessed.modules.map Prod.fst
    let merged := mergeMaintainedPackages
      (`Acorn.Host.Runner :: baselineHandcrafted)
      [("acorn-contracts-exec", [`Acorn.Interface]),
       ("acorn-worlds", `Acorn.Host.WorldState :: worldAdapters),
       ("acorn-primitives", [`Acorn.SwiftTd])]
    (merged.bind fun all => checkQuarantineInventory all blessed []).isOk = true ∧
    (merged.bind fun all =>
      checkLocalPackagesCovered (`Acorn.Interface :: `Acorn.SwiftTd :: worldAdapters) all).isOk = true ∧
    (checkLocalPackagesCovered worldAdapters baselineHandcrafted).isOk = false ∧
    (checkQuarantineInventory baselineHandcrafted blessed []).isOk = false ∧
    (checkQuarantineInventory (worldAdapters ++ baselineHandcrafted ++ [`Acorn.Handcrafted.Rogue])
      blessed []).isOk = false ∧
    (checkQuarantineInventory (worldAdapters ++ baselineHandcrafted ++ [`Acorn.Handcrafted.Candidate])
      blessed [`Acorn.Handcrafted.Candidate]).isOk = true ∧
    (checkQuarantineInventory (worldAdapters ++ baselineHandcrafted)
      blessed [`Acorn.Handcrafted.Agent]).isOk = false ∧
    (mergeMaintainedPackages [`Acorn.Interface]
      [("acorn-contracts-exec", [`Acorn.Interface])]).isOk = false := by
  decide

end AcornDepartureAudit
