module

import AcornTools.TrackedFiles

public section

namespace AcornModuleInventory
open Lean

@[expose] def nameEq : Name → Name → Bool
  | .anonymous, .anonymous => true
  | .str p1 s1, .str p2 s2 => s1 == s2 && nameEq p1 p2
  | .num p1 n1, .num p2 n2 => n1 == n2 && nameEq p1 p2
  | _, _ => false

@[expose] def nameIsPrefixOf (p : Name) : Name → Bool
  | .anonymous => nameEq p .anonymous
  | .str parent s => nameEq p (.str parent s) || nameIsPrefixOf p parent
  | .num parent k => nameEq p (.num parent k) || nameIsPrefixOf p parent

@[expose] def hasDecisionParent (root : String) : Name → Bool
  | .str .anonymous seg => seg == root
  | .str parent seg => seg != "Decisions" && hasDecisionParent root parent
  | _ => false

@[expose] def isDecisionRegistry : Name → Bool
  | .str parent "Decisions" =>
    ["Acorn", "AcornContracts", "AcornWorlds", "AcornPrimitives", "AcornCandidate",
      "AcornAgentV2"].any (hasDecisionParent · parent)
  | _ => false

@[expose] def isProofDecisionRegistry : Name → Bool
  | .str parent "Decisions" =>
    (["AcornVerif", "AcornContractsVerif"].any
      (hasDecisionParent · parent)) && !nameIsPrefixOf `AcornVerif.Intent parent
  | _ => false

@[expose] def isToolingModule (name : Name) : Bool :=
  nameEq name `Bootstrap || nameIsPrefixOf `AcornTools name

@[expose] def isArchiveModule (name : Name) : Bool :=
  nameIsPrefixOf `AcornRung1Archive name

@[expose] def isViewerProjectModule (name : Name) : Bool :=
  nameIsPrefixOf `Acorn.Host.Viewer name ||
    nameEq name `NativeApp.Viewer ||
    nameEq name `NativeApp.Assets ||
    nameEq name `Entry.AcornViewer

@[expose] def isMicroduckProjectModule (name : Name) : Bool :=
  nameEq name `Entry.MicroduckHost ||
    [`Acorn.Host.Microduck.Session, `Acorn.Host.Microduck.Loop,
      `Acorn.Host.Microduck.Transport, `Acorn.Host.Microduck.Driver,
      `Acorn.Host.Microduck.Decisions].any (nameEq · name)

@[expose] def isHostAppProjectModule (name : Name) : Bool :=
  isViewerProjectModule name || isMicroduckProjectModule name

@[expose] def isHostAppToolingModule (name : Name) : Bool :=
  [`AcornTools.AxiomPins.Viewer, `AcornTools.ViewerAudit, `AcornTools.Corpus.Browser,
    `AcornTools.RegulaHostApps].any (nameEq · name)

@[expose] def isDeferredHostAppModule (name : Name) : Bool :=
  isHostAppProjectModule name || isHostAppToolingModule name

@[expose] def hotBarrelRoots : List Name := [
  `Acorn,
  `AcornVerif,
  `AcornTools,
  `NativeApp,
  `Acorn.Host.Checkpoint.Codec,
  `Acorn.Host.Checkpoint.Format,
  `AcornContractsVerif.LeanIntentBridge
]

@[expose] def packageRootBarrels : List Name := [
  `AcornContracts,
  `AcornContractsVerif,
  `AcornWorlds,
  `AcornPrimitives,
  `AcornAgentV2
]

@[expose] def umbrellaBarrels : List Name :=
  hotBarrelRoots ++ packageRootBarrels

@[expose] def hotReflectionPinModules : List Name := [
  `AcornTools.AxiomPins.AcornCore,
  `AcornTools.AxiomPins.CurrentLearner,
  `AcornTools.AxiomPins.CurrentNumerics,
  `AcornTools.AxiomPins.CurrentWorld,
  `AcornTools.AxiomPins.Host,
  `AcornTools.AxiomPins.Kernel,
  `AcornTools.AxiomPins.V2Primitives,
  `AcornTools.AxiomPins.VerifCore
]

@[expose] def deferredHostAppReflectionPinModules : List Name := [
  `AcornTools.AxiomPins.Viewer
]

@[expose] def allReflectionPinModules : List Name :=
  hotReflectionPinModules ++ deferredHostAppReflectionPinModules

@[expose] def registeredAxiomPinShards : List Name :=
  `AcornTools.AxiomPins.Core :: allReflectionPinModules

inductive WorkspacePackageTier where
  | contractsExec
  | contractsVerif
  | worldsExec
  | primitivesExec
  | candidateExec
  | baselineExec
  | baselineVerif
  | tooling
  deriving DecidableEq, Repr

@[expose] def WorkspacePackageTier.isExecuting : WorkspacePackageTier → Bool
  | .contractsExec | .worldsExec | .primitivesExec | .candidateExec | .baselineExec => true
  | .contractsVerif | .baselineVerif | .tooling => false

@[expose] def WorkspacePackageTier.isVerification : WorkspacePackageTier → Bool
  | .contractsVerif | .baselineVerif => true
  | .contractsExec | .worldsExec | .primitivesExec | .candidateExec | .baselineExec | .tooling => false

@[expose] def WorkspacePackageTier.isTooling : WorkspacePackageTier → Bool
  | .tooling => true
  | _ => false

structure WorkspacePackage where
  name : Name
  dirName : String
  relFromLean : String
  repoPrefix : String
  tier : WorkspacePackageTier
  deriving DecidableEq

@[expose] def localWorkspacePackages : List WorkspacePackage := [
  { name := `«acorn-contracts-exec»,
    dirName := "acorn-contracts-exec",
    relFromLean := "../packages/acorn-contracts-exec",
    repoPrefix := "packages/acorn-contracts-exec/",
    tier := .contractsExec },
  { name := `«acorn-contracts-verif»,
    dirName := "acorn-contracts-verif",
    relFromLean := "../packages/acorn-contracts-verif",
    repoPrefix := "packages/acorn-contracts-verif/",
    tier := .contractsVerif },
  { name := `«acorn-worlds»,
    dirName := "acorn-worlds",
    relFromLean := "../packages/acorn-worlds",
    repoPrefix := "packages/acorn-worlds/",
    tier := .worldsExec },
  { name := `«acorn-primitives»,
    dirName := "acorn-primitives",
    relFromLean := "../packages/acorn-primitives",
    repoPrefix := "packages/acorn-primitives/",
    tier := .primitivesExec },
  { name := `«acorn-agent-v2»,
    dirName := "acorn-agent-v2",
    relFromLean := "../packages/acorn-agent-v2",
    repoPrefix := "packages/acorn-agent-v2/",
    tier := .candidateExec }
]

@[expose] def localWorkspacePackageByDir? (dirName : String) : Option WorkspacePackage :=
  localWorkspacePackages.find? fun pkg => pkg.dirName == dirName

@[expose] def localExecutingPackages : List WorkspacePackage :=
  localWorkspacePackages.filter (·.tier.isExecuting)

@[expose] def localVerificationPackages : List WorkspacePackage :=
  localWorkspacePackages.filter (·.tier.isVerification)

@[expose] def workspacePackageTier? (pkg : Name) : Option WorkspacePackageTier :=
  if nameEq pkg `«acorn-contracts-exec» then some .contractsExec
  else if nameEq pkg `«acorn-contracts-verif» then some .contractsVerif
  else if nameEq pkg `«acorn-worlds» then some .worldsExec
  else if nameEq pkg `«acorn-primitives» then some .primitivesExec
  else if nameEq pkg `«acorn-agent-v2» then some .candidateExec
  else if nameEq pkg `«acorn-candidate» then some .candidateExec
  else if nameEq pkg `«acorn-baseline» || nameEq pkg `acorn then some .baselineExec
  else none

@[expose] def rootModuleTier? (mod : Name) : Option WorkspacePackageTier :=
  if isToolingModule mod then some .tooling
  else if nameIsPrefixOf `AcornContractsVerif mod then some .contractsVerif
  else if nameIsPrefixOf `AcornContracts mod then some .contractsExec
  else if nameIsPrefixOf `AcornWorlds mod then some .worldsExec
  else if nameIsPrefixOf `AcornPrimitives mod then some .primitivesExec
  else if nameIsPrefixOf `AcornCandidate mod || nameIsPrefixOf `Acorn.Candidate mod ||
      nameIsPrefixOf `Entry.Candidate mod || nameIsPrefixOf `AcornAgentV2 mod then
    some .candidateExec
  else if nameIsPrefixOf `AcornVerif mod || isArchiveModule mod then some .baselineVerif
  else if nameIsPrefixOf `Acorn mod || nameIsPrefixOf `NativeApp mod ||
      nameIsPrefixOf `Entry mod || nameEq mod `AcornDocument then
    some .baselineExec
  else none

@[expose] def moduleTier? (pkg? : Option Name) (mod : Name) : Option WorkspacePackageTier :=
  if isToolingModule mod then some .tooling
  else
    match pkg? with
    | none => rootModuleTier? mod
    | some pkg =>
      if nameEq pkg `acorn then rootModuleTier? mod
      else workspacePackageTier? pkg

def modulesUnder (root : System.FilePath) (skipped : Array String)
    (expectedPrefix : String) (requireClean : Bool := true) : IO (Array Name) := do
  let paths ← AcornTrackedFiles.listTracked root expectedPrefix requireClean
  let mut modules : Array Name := #[]
  for path in paths do
    let parts := path.splitOn "/"
    if parts.head?.any skipped.contains then continue
    if (System.FilePath.mk path).extension == some "lean" then
      let stem := ((System.FilePath.mk (parts.getLastD "")).withExtension "").toString
      let modParts := parts.dropLast ++ [stem]
      if modParts.any (·.isEmpty) then
        throw (IO.userError s!"empty module component in {path}")
      modules := modules.push (modParts.foldl Name.str .anonymous)
  if modules.isEmpty then
    throw (IO.userError s!"no tracked Lean modules under {root}")
  pure (modules.qsort fun a b => a.toString < b.toString)

def localPackageModules (pkg : WorkspacePackage) (requireClean : Bool := true) :
    IO (Array Name) :=
  modulesUnder pkg.relFromLean #[".lake", "lake-packages", ".git", ".DS_Store", "lakefile.lean"]
    pkg.repoPrefix requireClean

def allTrackedModules (package : System.FilePath := ".") (requireClean : Bool := true) :
    IO (Array Name) :=
  modulesUnder package #[".lake", "lake-packages", ".git", ".DS_Store", "lakefile.lean"]
    "lean/" requireClean

def allModules (package : System.FilePath := ".") (requireClean : Bool := true) :
    IO (Array Name) := do
  return (← allTrackedModules package requireClean).filter (!isArchiveModule ·)

def archiveModules (package : System.FilePath := ".") (requireClean : Bool := true) :
    IO (Array Name) := do
  return (← allTrackedModules package requireClean).filter isArchiveModule

@[expose] def libraryModule (name : Name) : Bool :=
  [`Acorn, `AcornVerif, `NativeApp, `AcornDocument, `Entry].any (fun p => nameIsPrefixOf p name)

def projectModules : IO (Array Name) := do
  return (← allModules).filter (!isToolingModule ·)

@[expose] def nativeModule (owner : Name) : Bool :=
  !isDecisionRegistry owner &&
    [`Acorn, `AcornContracts, `AcornWorlds, `AcornPrimitives, `AcornCandidate, `AcornAgentV2,
      `NativeApp, `Entry].any (fun p => nameIsPrefixOf p owner)

@[expose] def isShardUnder (ns mod : Name) : Bool :=
  nameIsPrefixOf ns mod && !nameEq ns mod

@[expose] def checkShardsCoveredPure (ns : Name)
    (discovered registered : List Name) : Except String Unit := do
  let mut seen : List Name := []
  for mod in registered do
    unless isShardUnder ns mod do
      throw s!"registered shard {mod} is not strictly under {ns}"
    if seen.any (nameEq · mod) then
      throw s!"duplicate registered shard {mod} under {ns}"
    seen := mod :: seen
  let onDisk := discovered.filter (isShardUnder ns)
  if onDisk.isEmpty then
    throw s!"no tracked shard modules discovered under {ns}"
  for mod in onDisk do
    unless registered.any (nameEq · mod) do
      throw s!"unregistered shard module on disk: {mod}"
  for mod in registered do
    unless onDisk.any (nameEq · mod) do
      throw s!"stale registered shard not present on disk: {mod}"

def checkShardsCovered (ns : Name) (registered : List Name)
    (package : System.FilePath := ".") (requireClean : Bool := true) : IO Unit := do
  let discovered ← allModules package requireClean
  IO.ofExcept (checkShardsCoveredPure ns discovered.toList registered)

private theorem workspacePackageTier_partition (t : WorkspacePackageTier) :
    (t.isExecuting && !t.isVerification && !t.isTooling) ||
    (!t.isExecuting && t.isVerification && !t.isTooling) ||
    (!t.isExecuting && !t.isVerification && t.isTooling) = true := by
  cases t <;> rfl

private theorem selfCheck_localWorkspacePackages :
    localWorkspacePackages.length = 5 ∧
    localExecutingPackages.length = 4 ∧
    localVerificationPackages.length = 1 ∧
    (localWorkspacePackageByDir? "acorn-contracts-exec").map (·.tier) = some .contractsExec ∧
    (localWorkspacePackageByDir? "acorn-contracts-verif").map (·.tier) = some .contractsVerif ∧
    (localWorkspacePackageByDir? "acorn-worlds").map (·.tier) = some .worldsExec ∧
    (localWorkspacePackageByDir? "acorn-primitives").map (·.tier) = some .primitivesExec ∧
    (localWorkspacePackageByDir? "acorn-agent-v2").map (·.tier) = some .candidateExec ∧
    (localWorkspacePackageByDir? "acorn-contracts-exec").map (·.relFromLean) =
      some "../packages/acorn-contracts-exec" ∧
    (localWorkspacePackageByDir? "acorn-agent-v2").map (·.relFromLean) =
      some "../packages/acorn-agent-v2" ∧
    (localWorkspacePackageByDir? "acorn-contracts-verif").map (·.repoPrefix) =
      some "packages/acorn-contracts-verif/" ∧
    (localWorkspacePackageByDir? "acorn-unknown").isNone = true ∧
    (localWorkspacePackageByDir? "../packages/acorn-contracts-exec").isNone = true ∧
    (localWorkspacePackageByDir? "mathlib").isNone = true := by
  decide

private theorem selfCheck_workspaceTiers_and_modules :
    workspacePackageTier? `«acorn-contracts-exec» = some .contractsExec ∧
    workspacePackageTier? `«acorn-contracts-verif» = some .contractsVerif ∧
    workspacePackageTier? `«acorn-worlds» = some .worldsExec ∧
    workspacePackageTier? `«acorn-worlds-verif» = none ∧
    workspacePackageTier? `«acorn-primitives» = some .primitivesExec ∧
    workspacePackageTier? `«acorn-primitives-verif» = none ∧
    workspacePackageTier? `«acorn-candidate» = some .candidateExec ∧
    workspacePackageTier? `«acorn-baseline» = some .baselineExec ∧
    workspacePackageTier? `«acorn-baseline-verif» = none ∧
    workspacePackageTier? `«acorn-tools» = none ∧
    workspacePackageTier? `mathlib = none ∧
    moduleTier? none `Acorn.State = some .baselineExec ∧
    moduleTier? none `NativeApp.Core = some .baselineExec ∧
    moduleTier? none `Entry.AcornCore = some .baselineExec ∧
    moduleTier? none `Entry.WireAgent = some .baselineExec ∧
    moduleTier? none `Entry.Candidate.V2 = some .candidateExec ∧
    moduleTier? (some `acorn) `Entry.Candidate.V2 = some .candidateExec ∧
    moduleTier? none `AcornDocument = some .baselineExec ∧
    moduleTier? none `AcornVerif.Kernel = some .baselineVerif ∧
    moduleTier? none `AcornRung1Archive.CurrentMultiStep = some .baselineVerif ∧
    moduleTier? none `Bootstrap = some .tooling ∧
    moduleTier? none `AcornTools.Gate = some .tooling ∧
    moduleTier? none `AcornContracts.Wire = some .contractsExec ∧
    moduleTier? none `AcornContractsVerif.Frame2 = some .contractsVerif ∧
    moduleTier? none `AcornWorlds.Grid = some .worldsExec ∧
    moduleTier? none `AcornWorldsVerif.CurrentWorld = none ∧
    moduleTier? none `AcornPrimitives.SwiftTd = some .primitivesExec ∧
    moduleTier? none `AcornPrimitivesVerif.SwiftTd = none ∧
    moduleTier? none `AcornCandidate.V2 = some .candidateExec ∧
    moduleTier? none `Acorn.Candidate.V2 = some .candidateExec ∧
    moduleTier? (some `«acorn-contracts-exec») `Acorn.Interface = some .contractsExec ∧
    moduleTier? (some `«acorn-contracts-verif») `AcornVerif.Kernel = some .contractsVerif ∧
    moduleTier? (some `«acorn-worlds») `Acorn.Host.WorldState = some .worldsExec ∧
    moduleTier? (some `«acorn-primitives») `Acorn.SwiftTd = some .primitivesExec ∧
    moduleTier? (some `acorn) `AcornVerif.Kernel = some .baselineVerif ∧
    moduleTier? (some `acorn) `AcornTools.Artifacts = some .tooling ∧
    moduleTier? (some `mathlib) `Mathlib.Data.Nat.Basic = none ∧
    moduleTier? none `Unknown.Mod = none ∧
    nativeModule `Acorn.State = true ∧
    nativeModule `AcornContracts.Wire = true ∧
    nativeModule `AcornWorlds.Grid = true ∧
    nativeModule `AcornPrimitives.SwiftTd = true ∧
    nativeModule `AcornCandidate.V2 = true ∧
    nativeModule `Entry.Candidate.V2 = true ∧
    nativeModule `AcornContracts.Decisions = false ∧
    nativeModule `AcornContractsVerif.Frame2 = false ∧
    isDecisionRegistry `AcornContracts.Decisions = true ∧
    isProofDecisionRegistry `AcornContractsVerif.Decisions = true ∧
    isProofDecisionRegistry `AcornWorldsVerif.Decisions = false ∧
    isProofDecisionRegistry `AcornPrimitivesVerif.Decisions = false := by
  decide

private theorem selfCheck_agentV2_tier_and_native :
    workspacePackageTier? `«acorn-agent-v2» = some .candidateExec ∧
    moduleTier? none `AcornAgentV2.Step = some .candidateExec ∧
    moduleTier? (some `«acorn-agent-v2») `AcornAgentV2.Step = some .candidateExec ∧
    nativeModule `AcornAgentV2.Step = true ∧
    isDecisionRegistry `AcornAgentV2.Decisions = true ∧
    nativeModule `AcornAgentV2.Decisions = false := by
  decide

end AcornModuleInventory
