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

def allModules (package : System.FilePath := ".") (requireClean : Bool := true) : IO (Array Name) :=
  modulesUnder package #[".lake", "lake-packages", ".git", ".DS_Store", "lakefile.lean"]
    "lean/" requireClean

@[expose] def libraryModule (name : Name) : Bool :=
  [`Acorn, `AcornVerif, `NativeApp, `AcornDocument, `Entry].any (fun p => nameIsPrefixOf p name)

def siteModules (requireClean : Bool := true) : IO (Array Name) :=
  modulesUnder (System.FilePath.mk ".." / "site") #[".lake", "_out", ".DS_Store"] "site/"
    requireClean

def projectModules : IO (Array Name) := do
  return (← allModules).filter (!isToolingModule ·)

@[expose] def nativeModule (owner : Name) : Bool :=
  !isDecisionRegistry owner && (nameIsPrefixOf `Acorn owner || nameIsPrefixOf `NativeApp owner ||
    nameIsPrefixOf `Entry owner)

end AcornModuleInventory
