module

public import Lean.Data.Name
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
  | .str parent "Decisions" => hasDecisionParent "Acorn" parent
  | _ => false

@[expose] def isProofDecisionRegistry : Name → Bool
  | .str parent "Decisions" =>
    hasDecisionParent "AcornVerif" parent && !nameIsPrefixOf `AcornVerif.Intent parent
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
  !isDecisionRegistry owner && (nameIsPrefixOf `Acorn owner || nameIsPrefixOf `NativeApp owner ||
    nameIsPrefixOf `Entry owner)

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

end AcornModuleInventory
