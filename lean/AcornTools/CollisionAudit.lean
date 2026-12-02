module

public import Lean
public import AcornTools.ModuleInventory
public import AcornTools.Ownership
import AcornTools.Artifacts
import AcornTools.TrackedFiles

public section

namespace AcornCollisionAudit
open Lean

@[expose] def nameEq : Name → Name → Bool := AcornModuleInventory.nameEq

@[expose] def nameIn (xs : List Name) (n : Name) : Bool :=
  xs.any (nameEq n)

@[expose] def isAllAsciiDigitsChars : List Char → Bool
  | [] => false
  | cs => cs.all Char.isDigit

@[expose] def hasPrefixDigitsChars (cs pfx : List Char) : Bool :=
  pfx.isPrefixOf cs && isAllAsciiDigitsChars (cs.drop pfx.length)

@[expose] def isSparseCasesOnSeg (seg : String) : Bool :=
  hasPrefixDigitsChars seg.toList "_sparseCasesOn_".toList

@[expose] def realizedTheoremExactLeafs : List String := [
  "eq_def",
  "eq_unfold",
  "unfold",
  "congr_simp",
  "splitter",
  "induct",
  "induct_unfolding",
  "fun_cases",
  "fun_cases_unfolding",
  "mutual_induct",
  "fixpoint_induct",
  "mutual_fixpoint_induct",
  "partial_correctness",
  "hinj"
]

@[expose] def isRealizedTheoremLeaf (leaf : String) : Bool :=
  let cs := leaf.toList
  realizedTheoremExactLeafs.contains leaf ||
    hasPrefixDigitsChars cs "eq_".toList ||
    hasPrefixDigitsChars cs "hcongr_".toList ||
    hasPrefixDigitsChars cs "congr_eq_".toList

@[expose] def isRealizedTheoremName : Name → Bool
  | .str parent leaf =>
    match parent with
    | .anonymous => false
    | .str grand pseg =>
      if leaf == "else_eq" && !nameEq grand .anonymous && isSparseCasesOnSeg pseg then
        true
      else
        isRealizedTheoremLeaf leaf
    | .num _ _ => isRealizedTheoremLeaf leaf
  | _ => false

@[expose] def entryModules : List Name :=
  `Bootstrap :: AcornOwnership.executables.toList.map Prod.snd

inductive DeclShape (α : Type) where
  | thm (sig : α)
  | other (kind : String)
  deriving BEq, DecidableEq, Repr

structure DeclEntry (α : Type) where
  declName : Name
  ownerMod : Name
  ownerPkg : Option Name
  shape : DeclShape α
  deriving BEq, DecidableEq, Repr

structure Collision where
  declName : Name
  firstMod : Name
  firstPkg : Option Name
  secondMod : Name
  secondPkg : Option Name
  reason : String
  deriving BEq, DecidableEq, Repr

@[expose] def classifyDuplicate {α : Type} (entries : List Name) (sameSig : α → α → Bool)
    (first second : DeclEntry α) : Option Collision :=
  if nameEq first.ownerMod second.ownerMod then
    some {
      declName := second.declName
      firstMod := first.ownerMod
      firstPkg := first.ownerPkg
      secondMod := second.ownerMod
      secondPkg := second.ownerPkg
      reason := "duplicate declaration within a single module artifact"
    }
  else if nameEq second.declName `main then
    if nameIn entries first.ownerMod && nameIn entries second.ownerMod then
      none
    else
      some {
        declName := second.declName
        firstMod := first.ownerMod
        firstPkg := first.ownerPkg
        secondMod := second.ownerMod
        secondPkg := second.ownerPkg
        reason := "duplicate top-level main outside admitted executable roots"
      }
  else if isRealizedTheoremName second.declName then
    match first.shape, second.shape with
    | .thm s1, .thm s2 =>
      if sameSig s1 s2 then
        none
      else
        some {
          declName := second.declName
          firstMod := first.ownerMod
          firstPkg := first.ownerPkg
          secondMod := second.ownerMod
          secondPkg := second.ownerPkg
          reason := "conflicting realized theorem signatures across modules"
        }
    | _, _ =>
      some {
        declName := second.declName
        firstMod := first.ownerMod
        firstPkg := first.ownerPkg
        secondMod := second.ownerMod
        secondPkg := second.ownerPkg
        reason := "non-theorem declaration collides on reserved realized-theorem name"
      }
  else
    some {
      declName := second.declName
      firstMod := first.ownerMod
      firstPkg := first.ownerPkg
      secondMod := second.ownerMod
      secondPkg := second.ownerPkg
      reason := "duplicate top-level declaration exported across distinct modules"
    }

@[expose] def detectCollisionsPure {α : Type} (entries : List Name) (sameSig : α → α → Bool)
    (decls : List (DeclEntry α)) : List Collision :=
  let rec go (seen : List (DeclEntry α)) (cols : List Collision) :
      List (DeclEntry α) → List Collision
    | [] => cols.reverse
    | d :: rest =>
      match seen.find? (fun prev => nameEq prev.declName d.declName) with
      | none => go (d :: seen) cols rest
      | some prev =>
        match classifyDuplicate entries sameSig prev d with
        | none => go seen cols rest
        | some col => go seen (col :: cols) rest
  go [] [] decls

private def formatOwner (pkg? : Option Name) (mod : Name) : String :=
  match pkg? with
  | none => s!"acorn:{mod}"
  | some pkg => s!"{pkg.toString (escape := false)}:{mod}"

def formatCollision (c : Collision) : String :=
  s!"{c.declName}: {c.reason} ({formatOwner c.firstPkg c.firstMod} vs {formatOwner c.secondPkg c.secondMod})"

structure TheoremSig where
  levelParams : List Name
  type : Expr
  all : List Name

private def sameTheoremSig (a b : TheoremSig) : Bool :=
  a.levelParams == b.levelParams && a.type == b.type && a.all == b.all

private def declShapeOfInfo : ConstantInfo → DeclShape TheoremSig
  | .thmInfo t => .thm { levelParams := t.levelParams, type := t.type, all := t.all }
  | .axiomInfo _ => .other "axiom"
  | .defnInfo _ => .other "defn"
  | .opaqueInfo _ => .other "opaque"
  | .quotInfo _ => .other "quot"
  | .inductInfo _ => .other "induct"
  | .ctorInfo _ => .other "ctor"
  | .recInfo _ => .other "rec"

private def discoverLocalWorkspaceModules (ctx : AcornArtifacts.GuardContext)
    (rootTracked : Array Name) (requireClean : Bool) : IO (Array (Name × Option Name) × Nat) := do
  let declaredLocalDirs := (ctx.deps.filter (·.isLocalWorkspace)).toList.map (·.dirName)
  if let some pkgsMeta ← AcornArtifacts.symlinkMetadata? "../packages" then
    unless pkgsMeta.type == .dir do
      throw (IO.userError "collision-audit: non-directory local workspace root ../packages")
    let realRoot ← IO.FS.realPath ".."
    let realPackages ← IO.FS.realPath "../packages"
    unless realPackages == realRoot / "packages" do
      throw (IO.userError "collision-audit: ../packages resolves outside repository")
    for entry in ← (System.FilePath.mk "../packages").readDir do
      let name := entry.fileName
      let some _ := AcornModuleInventory.localWorkspacePackageByDir? name
        | throw (IO.userError s!"collision-audit: unadmitted entry in ../packages: {name}")
    for wp in AcornModuleInventory.localWorkspacePackages do
      let wpDir : System.FilePath := wp.relFromLean
      if let some wpMeta ← AcornArtifacts.symlinkMetadata? wpDir then
        unless wpMeta.type == .dir do
          throw (IO.userError s!"collision-audit: non-directory local package {wpDir}")
        let realWp ← IO.FS.realPath wpDir
        unless realWp == realPackages / wp.dirName do
          throw (IO.userError s!"collision-audit: local package {wpDir} resolves outside {realPackages}")
        if (← AcornArtifacts.symlinkMetadata? (wpDir / ".git")).isSome then
          throw (IO.userError s!"collision-audit: local package {wpDir} must not contain nested .git")
        unless declaredLocalDirs.contains wp.dirName do
          throw (IO.userError
            s!"collision-audit: local package packages/{wp.dirName} is absent from lake-manifest.json")
  let mut out : Array (Name × Option Name) := #[]
  let mut seen : NameSet := {}
  let mut pkgCount := 0
  for dep in ctx.deps do
    if dep.isLocalWorkspace then
      let some wp := AcornModuleInventory.localWorkspacePackageByDir? dep.dirName
        | throw (IO.userError s!"collision-audit: unlisted local workspace package {dep.dirName}")
      pkgCount := pkgCount + 1
      let pkgMods ← AcornModuleInventory.localPackageModules wp requireClean
      for mod in pkgMods do
        if rootTracked.contains mod || seen.contains mod then
          throw (IO.userError
            s!"collision-audit: local workspace module {mod} collides across packages ({dep.dirName})")
        if AcornModuleInventory.isToolingModule mod || AcornModuleInventory.isArchiveModule mod then
          throw (IO.userError
            s!"collision-audit: unsupported tooling or archive module {mod} in {dep.dirName}")
        seen := seen.insert mod
        out := out.push (mod, some dep.name)
  return (out, pkgCount)

def audit (includeHostApps : Bool := false) (requireClean : Bool := true) : IO Unit := do
  let allTracked ← AcornModuleInventory.allTrackedModules (requireClean := requireClean)
  let ctx ← AcornArtifacts.newGuardContext allTracked requireClean (some "acorn")
  let rootActive := allTracked.filter fun mod =>
    !AcornModuleInventory.isArchiveModule mod &&
      (includeHostApps || !AcornModuleInventory.isDeferredHostAppModule mod)
  let (localTagged, localPkgCount) ← discoverLocalWorkspaceModules ctx allTracked requireClean
  let mut tagged : Array (Name × Option Name) := rootActive.map (·, none)
  tagged := tagged ++ localTagged
  tagged := tagged.qsort fun a b => a.1.toString < b.1.toString
  if tagged.isEmpty then
    throw (IO.userError "collision-audit: no workspace modules discovered")
  let requiredMods := tagged.map Prod.fst
  let admitted ← AcornArtifacts.admitBuildClosure ctx requiredMods
    (requireModule := fun _ => true) (includeDeps := true)
  let mut seenDecls : Std.HashMap Name (DeclEntry TheoremSig) := {}
  let mut collisions : Array Collision := #[]
  let mut declCount := 0
  let mut realizedMerged := 0
  let mut entryMainShared := 0
  for (mod, expectedPkg?) in tagged do
    let some info := admitted.verified.find? mod
      | throw (IO.userError s!"collision-audit: module {mod} is absent from admitted build closure")
    unless info.pkgName? == expectedPkg? do
      throw (IO.userError s!"collision-audit: module {mod} package ownership disagrees with manifest")
    let fnames := info.artifacts.importArtifacts.oleanParts (inServer := true)
    unless fnames.size == 3 do
      throw (IO.userError s!"collision-audit: module {mod} lacks complete Lean 4 module .olean parts")
    let parts ← readModuleDataParts fnames
    let #[pubPart, _, privPart] := parts
      | throw (IO.userError s!"collision-audit: module {mod} readModuleDataParts returned {parts.size} parts")
    let pubData := pubPart.1
    let privData := privPart.1
    unless pubData.isModule && privData.isModule do
      throw (IO.userError s!"collision-audit: module {mod} is not compiled as a Lean 4 module")
    unless pubData.constNames.size == pubData.constants.size do
      throw (IO.userError s!"collision-audit: module {mod} public .olean constNames/constants mismatch")
    unless privData.constNames.size == privData.constants.size do
      throw (IO.userError s!"collision-audit: module {mod} private .olean constNames/constants mismatch")
    let mut modPrivNames : Std.HashSet Name := {}
    for h : i in [:privData.constNames.size] do
      let cname := privData.constNames[i]
      let cinfo := privData.constants[i]!
      unless cname == cinfo.name do
        throw (IO.userError
          s!"collision-audit: module {mod} corrupted private .olean entry {cname} vs {cinfo.name}")
      let entry : DeclEntry TheoremSig := {
        declName := cname
        ownerMod := mod
        ownerPkg := expectedPkg?
        shape := declShapeOfInfo cinfo
      }
      declCount := declCount + 1
      if modPrivNames.contains cname then
        collisions := collisions.push {
          declName := cname
          firstMod := mod
          firstPkg := expectedPkg?
          secondMod := mod
          secondPkg := expectedPkg?
          reason := "duplicate declaration within a single module artifact"
        }
      else
        modPrivNames := modPrivNames.insert cname
        match seenDecls[cname]? with
        | none =>
          seenDecls := seenDecls.insert cname entry
        | some prev =>
          match classifyDuplicate entryModules sameTheoremSig prev entry with
          | none =>
            if nameEq cname `main then
              entryMainShared := entryMainShared + 1
            else
              realizedMerged := realizedMerged + 1
          | some col =>
            collisions := collisions.push col
    for h : i in [:pubData.constNames.size] do
      let pubName := pubData.constNames[i]
      let pubInfo := pubData.constants[i]!
      unless pubName == pubInfo.name do
        throw (IO.userError
          s!"collision-audit: module {mod} corrupted public .olean entry {pubName} vs {pubInfo.name}")
      unless modPrivNames.contains pubName do
        throw (IO.userError
          s!"collision-audit: module {mod} public export {pubName} is absent from private .olean")
  if !collisions.isEmpty then
    let shown := (collisions.extract 0 50).toList.map (fun c => "  " ++ formatCollision c)
    let suffix := if collisions.size > 50 then
        s!"\n  ... and {collisions.size - 50} more collision(s)"
      else ""
    throw (IO.userError
      s!"collision-audit: {collisions.size} declaration-name collision(s) detected:\n{String.intercalate "\n" shown}{suffix}")
  IO.println (s!"collision-audit: {tagged.size} workspace modules ({localPkgCount} local packages), " ++
    s!"{declCount} declarations checked, {realizedMerged} realized theorems merged, " ++
    s!"{entryMainShared} entry main roots, 0 collisions")

def run (args : List String) : IO Unit := do
  match args with
  | [] => audit false true
  | ["--host-apps"] => audit true true
  | _ => throw (IO.userError "usage: acorn-gates collision-check [--host-apps]")

private theorem selfCheck_isRealizedTheoremName :
    isRealizedTheoremName `Acorn.SwiftTd.swapRemove.eq_1 = true ∧
    isRealizedTheoremName `Acorn.SwiftTd.swapRemove.eq_12 = true ∧
    isRealizedTheoremName `Acorn.SwiftTd.swapRemove.eq_def = true ∧
    isRealizedTheoremName `Acorn.SwiftTd.swapRemove.eq_unfold = true ∧
    isRealizedTheoremName `Acorn.SwiftTd.swapRemove.unfold = true ∧
    isRealizedTheoremName `Acorn.Agreement.Ratio.mk.congr_simp = true ∧
    isRealizedTheoremName `Acorn.Foo.hcongr_3 = true ∧
    isRealizedTheoremName `Acorn.Foo.congr_eq_2 = true ∧
    isRealizedTheoremName `Acorn.Foo.splitter = true ∧
    isRealizedTheoremName `Acorn.NumericState.learnFirstLoopGoCosted.induct = true ∧
    isRealizedTheoremName `Acorn.NumericState.learnFirstLoopGoCosted._unary.induct = true ∧
    isRealizedTheoremName `Acorn.Foo.fun_cases = true ∧
    isRealizedTheoremName `Acorn.Foo.hinj = true ∧
    isRealizedTheoremName `Acorn.Digits.natural._sparseCasesOn_1.else_eq = true ∧
    isRealizedTheoremName `eq_1 = false ∧
    isRealizedTheoremName `Acorn.Foo.eq_ = false ∧
    isRealizedTheoremName `Acorn.Foo.eq_1a = false ∧
    isRealizedTheoremName `Acorn.Foo.else_eq = false ∧
    isRealizedTheoremName `_sparseCasesOn_1.else_eq = false ∧
    isRealizedTheoremName `Acorn.SwiftTd.step = false ∧
    isRealizedTheoremName `main = false := by
  decide

private theorem selfCheck_detectCollisionsPure :
    let sameStr : String → String → Bool := (· == ·)
    let entries : List Name := [`Bootstrap, `Entry.AcornCore, `AcornTools.Gate]
    let mkDef (d m : Name) (pkg : Option Name := none) : DeclEntry String :=
      { declName := d, ownerMod := m, ownerPkg := pkg, shape := .other "defn" }
    let mkThm (d m : Name) (sig : String) (pkg : Option Name := none) : DeclEntry String :=
      { declName := d, ownerMod := m, ownerPkg := pkg, shape := .thm sig }
    detectCollisionsPure entries sameStr [] = [] ∧
    detectCollisionsPure entries sameStr [
      mkDef `AcornPrimitives.a `AcornPrimitives.A (some `«acorn-primitives»),
      mkDef `AcornPrimitives.b `AcornPrimitives.B (some `«acorn-primitives»)
    ] = [] ∧
    (detectCollisionsPure entries sameStr [
      mkDef `AcornPrimitives.dup `AcornPrimitives.A (some `«acorn-primitives»),
      mkDef `AcornPrimitives.dup `AcornPrimitives.B (some `«acorn-primitives»)
    ]).length = 1 ∧
    (detectCollisionsPure entries sameStr [
      mkThm `AcornPrimitives.dupThm `AcornPrimitives.A "True" (some `«acorn-primitives»),
      mkThm `AcornPrimitives.dupThm `AcornPrimitives.B "True" (some `«acorn-primitives»)
    ]).length = 1 ∧
    detectCollisionsPure entries sameStr [
      mkDef `main `Entry.AcornCore,
      mkDef `main `AcornTools.Gate,
      mkDef `main `Bootstrap
    ] = [] ∧
    (detectCollisionsPure entries sameStr [
      mkDef `main `Entry.AcornCore,
      mkDef `main `AcornPrimitives.Rogue (some `«acorn-primitives»)
    ]).length = 1 ∧
    detectCollisionsPure entries sameStr [
      mkThm `Acorn.SwiftTd.step.eq_1 `AcornVerif.A "eq_sig",
      mkThm `Acorn.SwiftTd.step.eq_1 `AcornVerif.B "eq_sig"
    ] = [] ∧
    (detectCollisionsPure entries sameStr [
      mkThm `Acorn.SwiftTd.step.eq_1 `AcornVerif.A "eq_sig_1",
      mkThm `Acorn.SwiftTd.step.eq_1 `AcornVerif.B "eq_sig_2"
    ]).length = 1 ∧
    (detectCollisionsPure entries sameStr [
      mkThm `Acorn.SwiftTd.step.eq_1 `AcornVerif.A "eq_sig",
      mkDef `Acorn.SwiftTd.step.eq_1 `AcornVerif.B
    ]).length = 1 ∧
    (detectCollisionsPure entries sameStr [
      mkDef `Acorn.x `Acorn.A,
      mkDef `Acorn.x `Acorn.A
    ]).length = 1 := by
  decide

end AcornCollisionAudit
