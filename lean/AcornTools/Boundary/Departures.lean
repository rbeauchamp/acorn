module

public import Lean
public import Acorn.Provenance
public import AcornTools.Artifacts
public import AcornTools.Boundary.Departures.Blessed
public import AcornTools.Boundary.Departures.Candidates
import AcornTools.ModuleInventory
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

@[expose] def isDepartureShard (name : Name) : Bool :=
  AcornArtifacts.nameIsPrefixOf `AcornTools.Boundary.Departures name &&
    !AcornArtifacts.nameEq name `AcornTools.Boundary.Departures

@[expose] def checkShardsCoveredPure (discovered registered : List Name) : Except String Unit := do
  let shards := discovered.filter isDepartureShard
  if shards.isEmpty then
    throw "no departure shards discovered under AcornTools.Boundary.Departures"
  if Candidates.hasDupNames registered then
    throw "duplicate module in registered departure shards"
  for mod in shards do
    unless AcornArtifacts.nameIn registered mod do
      throw s!"unregistered departure shard: {mod}"
  for mod in registered do
    unless AcornArtifacts.nameIn shards mod do
      throw s!"stale registered departure shard: {mod}"

def checkShardsCovered (requireClean : Bool := true) : IO Unit := do
  let discovered ← AcornModuleInventory.allModules "." requireClean
  IO.ofExcept (checkShardsCoveredPure discovered.toList registeredShards)

private def require (legal : Bool) (message : String) : IO Unit :=
  unless legal do throw (IO.userError s!"departure ownership: {message}")

private def inductiveOwnerOf (env : Environment) (name : Name) : Option Name :=
  match env.find? name with
  | some (.inductInfo _) =>
    (env.getModuleIdxFor? name).bind fun idx => (env.header.modules[idx.toNat]?).map (·.module)
  | _ => none

def check (env : Environment) (maintained : Array Name) : IO Unit := do
  checkShardsCovered
  IO.ofExcept (Candidates.validateCandidates Candidates.manifests (inductiveOwnerOf env))
  let departures := Blessed.allDepartures
  let some (.inductInfo declaration) := env.find? `Acorn.Departure
    | throw (IO.userError "departure type is not a compiled inductive")
  require (declaration.ctors.length == departures.length &&
    (departures.map Blessed.key).eraseDups.length == departures.length)
    "closed departure domain differs"
  let owners := maintained.toList.filter (`Acorn.Handcrafted).isPrefixOf
  let blessedOwners := Blessed.modules.map Prod.fst
  let candidateOwners := Candidates.candidateModules Candidates.manifests
  let allowedOwners := blessedOwners ++ candidateOwners
  require (!Candidates.hasDupNames blessedOwners &&
    blessedOwners.all (AcornArtifacts.nameIn owners) &&
    candidateOwners.all (AcornArtifacts.nameIn owners) &&
    owners.length == allowedOwners.length &&
    owners.all (AcornArtifacts.nameIn allowedOwners))
    "quarantine module inventory differs"
  let mut actualBlessed : List Name := []
  let mut actualCandidate : List (Name × Name) := []
  for (name, info) in env.constants do
    if let .inductInfo _ := info then
      if let some index := env.getModuleIdxFor? name then
        if let some owner := (env.header.modules[index.toNat]?).map (·.module) then
          if AcornArtifacts.nameIn blessedOwners owner then
            actualBlessed := name :: actualBlessed
          else if AcornArtifacts.nameIn candidateOwners owner then
            actualCandidate := (owner, name) :: actualCandidate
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

private theorem selfCheck_shards_and_blessed :
    (checkShardsCoveredPure
      [`Acorn.State, `AcornTools.Boundary.Departures,
       `AcornTools.Boundary.Departures.Blessed,
       `AcornTools.Boundary.Departures.Candidates]
      registeredShards).isOk = true ∧
    (checkShardsCoveredPure
      [`AcornTools.Boundary.Departures.Blessed,
       `AcornTools.Boundary.Departures.Candidates,
       `AcornTools.Boundary.Departures.Extra]
      registeredShards).isOk = false ∧
    (checkShardsCoveredPure
      [`AcornTools.Boundary.Departures.Blessed]
      registeredShards).isOk = false ∧
    (checkShardsCoveredPure
      [`Acorn.State, `AcornTools.Boundary.Departures]
      registeredShards).isOk = false ∧
    (checkShardsCoveredPure
      [`AcornTools.Boundary.Departures.Blessed,
       `AcornTools.Boundary.Departures.Candidates]
      [`AcornTools.Boundary.Departures.Blessed,
       `AcornTools.Boundary.Departures.Blessed,
       `AcornTools.Boundary.Departures.Candidates]).isOk = false ∧
    Blessed.allDepartures.length = 8 ∧
    Blessed.modules.length = 14 ∧
    Blessed.types.length = 17 := by
  decide

end AcornDepartureAudit
