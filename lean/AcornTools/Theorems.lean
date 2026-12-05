module

public import Lean
public import AcornTools.ModuleInventory
import AcornTools.Artifacts
import AcornTools.Boundary.Audit
import AcornTools.Ownership
import Regula.Load

public section

namespace AcornTheoremCount

open Lean

inductive TheoremBucket where
  | verification
  | current
  | application
  | document
  deriving DecidableEq, Repr

@[expose] def theoremBucket? (owner : Name) : Option TheoremBucket :=
  if [`AcornVerif, `AcornContractsVerif].any
      (fun p => AcornModuleInventory.nameIsPrefixOf p owner) then
    some .verification
  else if [`Acorn, `AcornContracts, `AcornWorlds, `AcornPrimitives, `AcornCandidate,
      `AcornAgentV2].any (fun p => AcornModuleInventory.nameIsPrefixOf p owner) then
    some .current
  else if AcornModuleInventory.nameIsPrefixOf `NativeApp owner then
    some .application
  else if AcornModuleInventory.nameEq owner `AcornDocument then
    some .document
  else
    none

structure Counts where
  verification : Nat := 0
  current : Nat := 0
  application : Nat := 0
  document : Nat := 0

def Counts.add (a b : Counts) : Counts :=
  { verification := a.verification + b.verification
    current := a.current + b.current
    application := a.application + b.application
    document := a.document + b.document }

def Counts.report (counts : Counts) : IO Unit := do
  IO.println s!"theorem-count AcornVerif={counts.verification}"
  IO.println s!"theorem-count Acorn={counts.current}"
  IO.println s!"theorem-count NativeApp={counts.application}"
  IO.println s!"theorem-count AcornDocument={counts.document}"
  let total := counts.verification + counts.current + counts.application + counts.document
  IO.println s!"theorem-count total={total}"

def isCompilerCtorIdx (env : Environment) (library : System.FilePath) (owner name : Name)
    (info : ConstantInfo) : IO Bool := do
  if (getExternAttrData? env name).isSome then return false
  let .defn ind := Regula.Load.ctorIdxFormOf env name info | return false
  let implName := Name.str name "_impl"
  unless Compiler.getImplementedBy? env name == some implName do return false
  unless (← AcornBoundaryAudit.declarationOwner env ind) == owner do return false
  let some implInfo := env.find? implName | return false
  unless (← AcornBoundaryAudit.declarationOwner env implName) == owner do return false
  unless Regula.Load.ctorIdxFormOf env implName implInfo == .impl ind do return false
  if (Compiler.getImplementedBy? env implName).isSome then return false
  if (getExternAttrData? env implName).isSome then return false
  let tagOwner ← AcornBoundaryAudit.declarationOwner env `getObjTagNat
  unless (`Init).isPrefixOf tagOwner do return false
  AcornBoundaryAudit.checkOrigin library tagOwner
  return true

def countEnvironment (env : Environment) (owners : Array Name) : IO Counts := do
  let library ← getLibDir (← findSysroot)
  let selected := owners.foldl (fun selected owner => selected.insert owner) ({} : NameSet)
  let mut counts : Counts := {}
  for (name, info) in env.constants do
    let owner ← AcornBoundaryAudit.declarationOwner env name
    if !selected.contains owner then continue
    if (Compiler.getImplementedBy? env name).isSome || (getExternAttrData? env name).isSome then
      unless (← isCompilerCtorIdx env library owner name info) do
        throw (IO.userError s!"{owner}: native replacement for {name}")
    if let .thmInfo _ := info then
      match theoremBucket? owner with
      | some .verification =>
        counts := { counts with verification := counts.verification + 1 }
      | some .current =>
        counts := { counts with current := counts.current + 1 }
      | some .application =>
        counts := { counts with application := counts.application + 1 }
      | some .document =>
        counts := { counts with document := counts.document + 1 }
      | none =>
        if owner == `Entry.Forever && isPrivateName name && name.isInternalDetail then
          pure ()
        else
          throw (IO.userError s!"{owner}: unexpected project module")
  pure counts

private def discoverLocalWorkspaceModules (ctx : AcornArtifacts.GuardContext)
    (allTracked : Array Name) : IO (Array Name) := do
  let declaredLocalDirs := (ctx.deps.filter (·.isLocalWorkspace)).toList.map (·.dirName)
  if let some pkgsMeta ← AcornArtifacts.symlinkMetadata? "../packages" then
    unless pkgsMeta.type == .dir do
      throw (IO.userError "theorem-count: non-directory local workspace root ../packages")
    let realRoot ← IO.FS.realPath ".."
    let realPackages ← IO.FS.realPath "../packages"
    unless realPackages == realRoot / "packages" do
      throw (IO.userError "theorem-count: ../packages resolves outside repository")
    for wp in AcornModuleInventory.localWorkspacePackages do
      let wpDir : System.FilePath := wp.relFromLean
      if let some wpMeta ← AcornArtifacts.symlinkMetadata? wpDir then
        unless wpMeta.type == .dir do
          throw (IO.userError s!"theorem-count: non-directory local package {wpDir}")
        let realWp ← IO.FS.realPath wpDir
        unless realWp == realPackages / wp.dirName do
          throw (IO.userError s!"theorem-count: local package {wpDir} resolves outside {realPackages}")
        if (← AcornArtifacts.symlinkMetadata? (wpDir / ".git")).isSome then
          throw (IO.userError s!"theorem-count: local package {wpDir} must not contain nested .git")
        unless declaredLocalDirs.contains wp.dirName do
          throw (IO.userError
            s!"theorem-count: local package packages/{wp.dirName} is absent from lake-manifest.json")
  let mut out : Array Name := #[]
  let mut seen : NameSet := {}
  for dep in ctx.deps do
    if dep.isLocalWorkspace then
      let some wp := AcornModuleInventory.localWorkspacePackageByDir? dep.dirName
        | throw (IO.userError s!"theorem-count: unlisted local workspace package {dep.dirName}")
      let pkgMods ← AcornModuleInventory.localPackageModules wp true
      for mod in pkgMods do
        if allTracked.contains mod || seen.contains mod then
          throw (IO.userError s!"theorem-count: local workspace module {mod} collides across packages ({dep.dirName})")
        if AcornModuleInventory.isToolingModule mod || AcornModuleInventory.isArchiveModule mod then
          throw (IO.userError s!"theorem-count: unsupported tooling or archive module {mod} in {dep.dirName}")
        seen := seen.insert mod
        out := out.push mod
  return out

unsafe def inventory : IO Counts := do
  let allTracked ← AcornModuleInventory.allTrackedModules
  let ctx ← AcornArtifacts.newGuardContext allTracked true (some "acorn")
  initSearchPath ctx.sysroot
  let rootProjects := (allTracked.filter (!AcornModuleInventory.isArchiveModule ·)).filter
    (!AcornModuleInventory.isToolingModule ·)
  let localMods ← discoverLocalWorkspaceModules ctx allTracked
  let modules := rootProjects ++ localMods
  let admitted ← AcornArtifacts.admitBuildClosure ctx modules
    (requireModule := fun _ => true) (includeDeps := true)
  let shared := modules.filter fun owner => !AcornOwnership.executables.any (·.2 == owner)
  enableInitializersExecution
  let env ← AcornArtifacts.importAdmitted admitted
    (shared.map fun owner => { module := owner, importAll := true }) {}
    (leakEnv := true) (loadExts := true) (checkLakeOutputs := true)
  let included := modules.filter fun name => (env.getModuleIdx? name).isSome
  let mut counts ← countEnvironment env included
  for name in modules do
    if !included.contains name then
      enableInitializersExecution
      let other ← AcornArtifacts.importAdmitted admitted #[{ module := name, importAll := true }] {}
        (leakEnv := true) (loadExts := true) (checkLakeOutputs := true)
      let extra ← countEnvironment other #[name]
      counts := counts.add extra
  pure counts

private theorem selfCheck_theoremBucket :
    theoremBucket? `AcornVerif.Kernel = some .verification ∧
    theoremBucket? `AcornContractsVerif.Frame2 = some .verification ∧
    theoremBucket? `AcornWorldsVerif.CurrentWorld = none ∧
    theoremBucket? `AcornPrimitivesVerif.SwiftTd = none ∧
    theoremBucket? `Acorn.State = some .current ∧
    theoremBucket? `AcornContracts.Wire = some .current ∧
    theoremBucket? `AcornWorlds.Grid = some .current ∧
    theoremBucket? `AcornPrimitives.SwiftTd = some .current ∧
    theoremBucket? `AcornCandidate.V2 = some .current ∧
    theoremBucket? `AcornAgentV2.Step = some .current ∧
    theoremBucket? `NativeApp.Core = some .application ∧
    theoremBucket? `AcornDocument = some .document ∧
    theoremBucket? `AcornDocument.Extra = none ∧
    theoremBucket? `Entry.AcornCore = none ∧
    theoremBucket? `Mathlib.Data.Nat.Basic = none ∧
    theoremBucket? `Unknown.Mod = none := by
  decide

end AcornTheoremCount
