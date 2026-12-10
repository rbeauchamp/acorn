module

public import Lean
public import AcornTools.ModuleInventory
import AcornTools.TrackedFiles

namespace AcornArtifacts

open Lean

public abbrev nameEq : Name → Name → Bool := AcornModuleInventory.nameEq

public abbrev nameIsPrefixOf : Name → Name → Bool := AcornModuleInventory.nameIsPrefixOf

@[expose] public def nameIn (xs : List Name) (n : Name) : Bool :=
  xs.any (nameEq n)

@[expose] public def hasPrefixIn (xs : List Name) (n : Name) : Bool :=
  xs.any (fun p => nameIsPrefixOf p n)

@[expose] public def toLowerAsciiChar (c : Char) : Char :=
  if 'A' ≤ c && c ≤ 'Z' then Char.ofNat (c.toNat + 32) else c

@[expose] public def toLowerAsciiChars (cs : List Char) : List Char :=
  cs.map toLowerAsciiChar

@[expose] public def endsWithChars (s suffix : List Char) : Bool :=
  suffix.length ≤ s.length && s.drop (s.length - suffix.length) == suffix

@[expose] public def rootSegString : Name → String
  | .anonymous => ""
  | .str .anonymous s => s
  | .str parent _ => rootSegString parent
  | .num parent _ => rootSegString parent

@[expose] public def leafSegString : Name → String
  | .anonymous => ""
  | .str _ s => s
  | .num _ _ => ""

@[expose] public def proofOnlyPackages : List Name :=
  [`«lean-intent», `mathlib, `regula, `aesop, `batteries, `Qq,
    `plausible, `LeanSearchClient, `importGraph, `proofwidgets, `Cli]

@[expose] public def isProofOnlyPackageChars (cs : List Char) : Bool :=
  let lower := toLowerAsciiChars cs
  proofOnlyPackages.any (fun p => toLowerAsciiChars (rootSegString p).toList == lower) ||
    endsWithChars lower "-verif".toList ||
    endsWithChars lower "_verif".toList ||
    endsWithChars cs "Verif".toList

@[expose] public def isProofOnlyPackage (pkg : Name) : Bool :=
  let rootCs := (rootSegString pkg).toList
  let leafCs := (leafSegString pkg).toList
  nameIn proofOnlyPackages pkg ||
    isProofOnlyPackageChars rootCs ||
    isProofOnlyPackageChars leafCs

@[expose] public def proofOnlyModulePrefixes : List Name :=
  [`LeanIntent, `Mathlib, `Regula, `Aesop, `Batteries, `Qq,
    `Plausible, `LeanSearchClient, `ImportGraph, `ProofWidgets, `Cli,
    `AcornVerif, `AcornRung1Archive, `Lean, `Lake]

@[expose] public def isProofOnlyModule (mod : Name) : Bool :=
  let seg := (rootSegString mod).toList
  hasPrefixIn proofOnlyModulePrefixes mod || endsWithChars seg "Verif".toList

@[expose] public def execPackageImportAllowed (pkgName? : Option Name) (mod : Name) : Bool :=
  match pkgName? with
  | none =>
    if nameIsPrefixOf `Init mod || nameIsPrefixOf `Std mod then true
    else !isProofOnlyModule mod
  | some pkg =>
    !nameIsPrefixOf `Init mod && !nameIsPrefixOf `Std mod &&
      !isProofOnlyModule mod && !isProofOnlyPackage pkg

public def moduleComponents? : Name → Option (List String)
  | .anonymous => some []
  | .str parent seg => do
    if seg.isEmpty || seg == "." || seg == ".." ||
        seg.toList.any (fun c => c == '/' || c == ':' || c == '«' || c == '»' ||
          c == '\n' || c == '\r' || c == Char.ofNat 0) then
      none
    let rest ← moduleComponents? parent
    return rest ++ [seg]
  | .num _ _ => none

public def moduleRelPath (base : System.FilePath) (parts : List String) (ext : String) :
    System.FilePath :=
  base / s!"{String.intercalate "/" parts}.{ext}"

public def requestText (module : Name) : Option String :=
  let text := module.toString
  if !module.isAnonymous && (moduleComponents? module).isSome &&
      !text.toList.any (fun c => c == ':' || c == '/') &&
      text.toName == module then some text
  else none

private def stripNewline (text : String) : String :=
  (text.dropEndWhile fun c => c == '\n' || c == '\r').toString

@[expose] public def isSafeComponent (value : String) : Bool :=
  !value.isEmpty && value != "." && value != ".." &&
    value.toList.all (fun c => c.isAlphanum || c == '-' || c == '_' || c == '.')

@[expose] public def isHex40 (value : String) : Bool :=
  value.length == 40 && value.toList.all (fun c => c.isDigit || ('a' ≤ c && c ≤ 'f'))

public def isHexOid (value : String) : Bool :=
  (value.length == 40 || value.length == 64) &&
    value.toList.all (fun c => c.isDigit || ('a' ≤ c && c ≤ 'f'))

public def symlinkMetadata? (path : System.FilePath) : IO (Option IO.FS.Metadata) :=
  try some <$> path.symlinkMetadata catch error =>
    if error matches .noFileOrDirectory .. then pure none else throw error

public def ensureRegularDir (path : System.FilePath) : IO Unit := do
  let entryMeta ← path.symlinkMetadata
  unless entryMeta.type == .dir do
    throw (IO.userError s!"non-directory path: {path}")

public def ensureNoSymlinkChain (root : System.FilePath) (parts : List String)
    (isLeafDir : Bool := false) : IO System.FilePath := do
  ensureRegularDir root
  let mut cur := root
  for part in parts.dropLast do
    if part.isEmpty || part == "." || part == ".." then
      throw (IO.userError s!"unsupported path component in {root}/{part}")
    cur := cur / part
    ensureRegularDir cur
  let some leaf := parts.getLast?
    | throw (IO.userError s!"empty relative path under {root}")
  if leaf.isEmpty || leaf == "." || leaf == ".." then
    throw (IO.userError s!"unsupported path component in {root}/{leaf}")
  cur := cur / leaf
  let leafMeta ← cur.symlinkMetadata
  let expected := if isLeafDir then IO.FS.FileType.dir else .file
  unless leafMeta.type == expected do
    throw (IO.userError s!"non-regular path: {cur}")
  return cur

private def splitSlashChars : List Char → List Char → List String
  | [], cur => [String.ofList cur.reverse]
  | '/' :: rest, cur => String.ofList cur.reverse :: splitSlashChars rest []
  | c :: rest, cur => splitSlashChars rest (c :: cur)

public def cleanSegments (raw : String) (expectAbs : Bool) : Except String (List String) := do
  let chars := raw.toList
  if chars.isEmpty || chars.any (fun c => c == '\n' || c == '\r' || c == Char.ofNat 0 || c == '\\') then
    throw s!"unsupported path: {raw}"
  let bodyChars ← if expectAbs then
      match chars with
      | '/' :: rest => pure rest
      | _ => throw s!"expected absolute path: {raw}"
    else
      match chars with
      | '/' :: _ => throw s!"expected relative path: {raw}"
      | _ => pure chars
  if bodyChars.isEmpty then
    return []
  let mut segs : Array String := #[]
  for seg in splitSlashChars bodyChars [] do
    if seg.isEmpty || seg == ".." then
      throw s!"unsupported path component in {raw}"
    if seg != "." then
      segs := segs.push seg
  return segs.toList

public def stripPrefixParts : List String → List String → Option (List String)
  | [], rest => some rest
  | p :: ps, f :: fs => if p == f then stripPrefixParts ps fs else none
  | _ :: _, [] => none

public def hasSuffixParts (parts suffix : List String) : Bool :=
  suffix.length ≤ parts.length && parts.drop (parts.length - suffix.length) == suffix

public def relativePartsUnder (ownerDir realOwner candidate : System.FilePath) :
    IO (List String) := do
  let realOwnerParts ← IO.ofExcept (cleanSegments realOwner.toString true)
  let relParts? : Option (List String) ←
    if ownerDir.isAbsolute then
      if !candidate.isAbsolute then
        throw (IO.userError s!"path {candidate} must be absolute under {ownerDir}")
      let candParts ← IO.ofExcept (cleanSegments candidate.toString true)
      let ownerParts ← IO.ofExcept (cleanSegments ownerDir.toString true)
      pure (stripPrefixParts ownerParts candParts <|> stripPrefixParts realOwnerParts candParts)
    else if !candidate.isAbsolute then
      let candParts ← IO.ofExcept (cleanSegments candidate.toString false)
      let ownerParts ← IO.ofExcept (cleanSegments ownerDir.toString false)
      pure (stripPrefixParts ownerParts candParts)
    else
      let candParts ← IO.ofExcept (cleanSegments candidate.toString true)
      match stripPrefixParts realOwnerParts candParts with
      | some rest => pure (some rest)
      | none =>
        let logicalOwner := (← IO.currentDir) / ownerDir
        if (← IO.FS.realPath logicalOwner) == realOwner then
          let lp ← IO.ofExcept (cleanSegments logicalOwner.toString true)
          pure (stripPrefixParts lp candParts)
        else
          pure none
  let some relParts := relParts?
    | throw (IO.userError s!"path {candidate} is lexically outside {ownerDir}")
  if relParts.isEmpty then
    throw (IO.userError s!"path {candidate} names directory {ownerDir} itself")
  return relParts

private structure PathCache where
  realOwners : Std.HashMap String System.FilePath := {}
  verifiedDirs : Std.HashMap String System.FilePath := {}
  dirEntries : Std.HashMap String (Std.HashSet String) := {}

private def cachedDirHasEntry (cacheRef : IO.Ref PathCache) (realParent : System.FilePath)
    (leaf : String) : IO Bool := do
  let key := realParent.toString
  if let some entries := (← cacheRef.get).dirEntries.get? key then
    return entries.contains leaf
  let items ← realParent.readDir
  let entries := items.foldl (fun acc item => acc.insert item.fileName) ({} : Std.HashSet String)
  cacheRef.modify fun c => { c with dirEntries := c.dirEntries.insert key entries }
  return entries.contains leaf

private def cachedRealOwner (cacheRef? : Option (IO.Ref PathCache)) (ownerDir : System.FilePath) :
    IO System.FilePath := do
  let key := ownerDir.toString
  if let some ref := cacheRef? then
    if let some hit := (← ref.get).realOwners.get? key then
      return hit
  ensureRegularDir ownerDir
  let realOwner ← IO.FS.realPath ownerDir
  if let some ref := cacheRef? then
    ref.modify fun c => { c with realOwners := c.realOwners.insert key realOwner }
  return realOwner

private def ensureNoSymlinkDirChainCached (cacheRef? : Option (IO.Ref PathCache))
    (ownerDir realOwner : System.FilePath) (dirParts : List String) :
    IO (System.FilePath × System.FilePath) := do
  let mut cur := ownerDir
  let mut curReal := realOwner
  let mut relAcc := ""
  for part in dirParts do
    if part.isEmpty || part == "." || part == ".." then
      throw (IO.userError s!"unsupported path component in {ownerDir}/{part}")
    relAcc := if relAcc.isEmpty then part else relAcc ++ "/" ++ part
    cur := cur / part
    curReal := curReal / part
    let key := cur.toString
    let hit ← match cacheRef? with
      | some ref => pure ((← ref.get).verifiedDirs.get? key)
      | none => pure none
    match hit with
    | some cachedReal =>
      unless cachedReal == curReal do
        throw (IO.userError s!"canonical path {cachedReal} disagrees with {ownerDir}/{relAcc}")
    | none =>
      ensureRegularDir cur
      let actualReal ← IO.FS.realPath cur
      unless actualReal == curReal do
        throw (IO.userError s!"canonical path {actualReal} disagrees with {ownerDir}/{relAcc}")
      if let some ref := cacheRef? then
        ref.modify fun c => { c with verifiedDirs := c.verifiedDirs.insert key actualReal }
  return (cur, curReal)

private def ensureContainedRegularCached (cacheRef? : Option (IO.Ref PathCache))
    (ownerDir candidate : System.FilePath)
    (expectedRel? : Option (List String) := none) : IO (List String × System.FilePath) := do
  let realOwner ← cachedRealOwner cacheRef? ownerDir
  let relParts ← relativePartsUnder ownerDir realOwner candidate
  if let some expectedRel := expectedRel? then
    unless relParts == expectedRel do
      throw (IO.userError s!"path {candidate} has relative path {String.intercalate "/" relParts}, \
        expected {String.intercalate "/" expectedRel}")
  let some leaf := relParts.getLast?
    | throw (IO.userError s!"empty relative path under {ownerDir}")
  if leaf.isEmpty || leaf == "." || leaf == ".." then
    throw (IO.userError s!"unsupported path component in {ownerDir}/{leaf}")
  let (parentDir, realParent) ←
    ensureNoSymlinkDirChainCached cacheRef? ownerDir realOwner relParts.dropLast
  let verified := parentDir / leaf
  let leafMeta ← verified.symlinkMetadata
  unless leafMeta.type == .file do
    throw (IO.userError s!"non-regular path: {verified}")
  let relStr := String.intercalate "/" relParts
  let realVerified ← match cacheRef? with
    | some ref =>
      unless ← cachedDirHasEntry ref realParent leaf do
        throw (IO.userError s!"canonical path {realParent / leaf} disagrees with {ownerDir}/{relStr}")
      pure (realParent / leaf)
    | none => IO.FS.realPath verified
  unless realVerified == realOwner / relStr do
    throw (IO.userError s!"canonical path {realVerified} disagrees with {ownerDir}/{relStr}")
  if candidate != verified && candidate != realVerified &&
      !(ownerDir == "." && candidate.toString == relStr) then
    let realCand ← IO.FS.realPath candidate
    unless realCand == realVerified do
      throw (IO.userError s!"path mismatch for {candidate}: expected {verified}")
  return (relParts, realVerified)

public def ensureContainedRegular (ownerDir candidate : System.FilePath)
    (expectedRel? : Option (List String) := none) : IO (List String × System.FilePath) :=
  ensureContainedRegularCached none ownerDir candidate expectedRel?

public def moduleFileParts? (parts : List String) (ext : String) : Option (List String) := do
  let leaf ← parts.getLast?
  return parts.dropLast ++ [s!"{leaf}.{ext}"]

private def ensureContainedLibArtifactCached (cacheRef? : Option (IO.Ref PathCache))
    (pkgDir : System.FilePath) (parts : List String)
    (ext : String) (candidate : System.FilePath) : IO System.FilePath := do
  let some fileParts := moduleFileParts? parts ext
    | throw (IO.userError s!"empty module path under {pkgDir}")
  return (← ensureContainedRegularCached cacheRef? pkgDir candidate
    (some ([".lake", "build", "lib", "lean"] ++ fileParts))).2

private def ensureContainedIrArtifactCached (cacheRef? : Option (IO.Ref PathCache))
    (pkgDir : System.FilePath) (parts : List String)
    (ext : String) (candidate : System.FilePath) : IO System.FilePath := do
  let some fileParts := moduleFileParts? parts ext
    | throw (IO.userError s!"empty module path under {pkgDir}")
  return (← ensureContainedRegularCached cacheRef? pkgDir candidate
    (some ([".lake", "build", "ir"] ++ fileParts))).2

public def ensureContainedLibArtifact (pkgDir : System.FilePath) (parts : List String)
    (ext : String) (candidate : System.FilePath) : IO System.FilePath :=
  ensureContainedLibArtifactCached none pkgDir parts ext candidate

public def ensureContainedIrArtifact (pkgDir : System.FilePath) (parts : List String)
    (ext : String) (candidate : System.FilePath) : IO System.FilePath :=
  ensureContainedIrArtifactCached none pkgDir parts ext candidate

public inductive CompanionKind where
  | oleanServer
  | oleanPrivate
  | irSig
  | ir
  deriving DecidableEq

public def companionKinds : Array CompanionKind :=
  #[.oleanServer, .oleanPrivate, .irSig, .ir]

public def CompanionKind.ext : CompanionKind → String
  | .oleanServer => "olean.server"
  | .oleanPrivate => "olean.private"
  | .irSig => "ir.sig"
  | .ir => "ir"

public def CompanionKind.isIR : CompanionKind → Bool
  | .irSig | .ir => true
  | .oleanServer | .oleanPrivate => false

public structure CompanionArtifacts where
  oleanServer : System.FilePath
  oleanPrivate : System.FilePath
  irSig : System.FilePath
  ir : System.FilePath
  deriving BEq

public def CompanionArtifacts.path (self : CompanionArtifacts) : CompanionKind → System.FilePath
  | .oleanServer => self.oleanServer
  | .oleanPrivate => self.oleanPrivate
  | .irSig => self.irSig
  | .ir => self.ir

public def CompanionArtifacts.ofPairsExcept (text : String)
    (pairs : Array (CompanionKind × System.FilePath)) : Except String CompanionArtifacts := do
  let mut oleanServer? : Option System.FilePath := none
  let mut oleanPrivate? : Option System.FilePath := none
  let mut irSig? : Option System.FilePath := none
  let mut ir? : Option System.FilePath := none
  for (kind, path) in pairs do
    match kind with
    | .oleanServer =>
      if oleanServer?.isSome then
        throw s!"module {text}: duplicate companion artifact {kind.ext}"
      oleanServer? := some path
    | .oleanPrivate =>
      if oleanPrivate?.isSome then
        throw s!"module {text}: duplicate companion artifact {kind.ext}"
      oleanPrivate? := some path
    | .irSig =>
      if irSig?.isSome then
        throw s!"module {text}: duplicate companion artifact {kind.ext}"
      irSig? := some path
    | .ir =>
      if ir?.isSome then
        throw s!"module {text}: duplicate companion artifact {kind.ext}"
      ir? := some path
  match oleanServer?, oleanPrivate?, irSig?, ir? with
  | some oleanServer, some oleanPrivate, some irSig, some ir =>
    return { oleanServer, oleanPrivate, irSig, ir }
  | _, _, _, _ =>
    throw s!"module {text}: incomplete companion artifact set"

public def CompanionArtifacts.ofPairs (text : String)
    (pairs : Array (CompanionKind × System.FilePath)) : IO CompanionArtifacts :=
  IO.ofExcept (CompanionArtifacts.ofPairsExcept text pairs)

public structure LakeOutputs where
  ilean : System.FilePath
  c : System.FilePath
  bc? : Option System.FilePath := none
  obj? : Option System.FilePath := none

public structure AdmittedArtifacts where
  oleanPath : System.FilePath
  companions? : Option CompanionArtifacts
  irPair? : Option (System.FilePath × System.FilePath) := none

public def AdmittedArtifacts.importArtifacts (self : AdmittedArtifacts) : ImportArtifacts :=
  match self.companions? with
  | some comp =>
    .ofArrays #[#[self.oleanPath, comp.oleanServer, comp.oleanPrivate], #[comp.irSig, comp.ir]]
  | none =>
    match self.irPair? with
    | some (irSig, ir) => .ofArrays #[#[self.oleanPath], #[irSig, ir]]
    | none => .ofArrays #[#[self.oleanPath], #[]]

public inductive DepSource where
  | git (rev : String)
  | localPath (relDir : String)
  deriving BEq, DecidableEq, Repr

@[expose] public def DepSource.isLocalWorkspace : DepSource → Bool
  | .git _ => false
  | .localPath _ => true

public structure LockedDep where
  name : Name
  dirName : String
  pkgDir : System.FilePath
  realPkgDir : System.FilePath
  source : DepSource
  trackedFiles : Option (Std.HashSet String)

@[expose] public def LockedDep.isLocalWorkspace (dep : LockedDep) : Bool :=
  dep.source.isLocalWorkspace

public structure ManifestInfo where
  pkgName : Name
  rawPkgName : String
  deps : Array LockedDep

public structure VerifiedMod where
  pkgDir : System.FilePath
  pkgName? : Option Name
  artifacts : AdmittedArtifacts

public structure GuardContext where
  pkgName : Name
  allModules : Array Name
  deps : Array LockedDep
  sysroot : System.FilePath
  sysrootLib : System.FilePath

public structure AdmittedClosure where
  ctx : GuardContext
  verified : NameMap VerifiedMod
  coreArtifacts : NameMap AdmittedArtifacts

public def AdmittedClosure.importArtifactsMap (admitted : AdmittedClosure) :
    NameMap ImportArtifacts :=
  let base := admitted.coreArtifacts.foldl
    (fun acc mod art => acc.insert mod art.importArtifacts) {}
  admitted.verified.foldl
    (fun acc mod info => acc.insert mod info.artifacts.importArtifacts) base

public def admitSysroot (requireClean : Bool := true) : IO (System.FilePath × System.FilePath) := do
  AcornTrackedFiles.ensureTrackedRegular "." "lean/" "lean-toolchain" requireClean
  let rawToolchain ← IO.FS.readFile "lean-toolchain"
  let toolchain := stripNewline rawToolchain
  if toolchain.isEmpty || toolchain.startsWith "-" ||
      toolchain.any (fun c => c == '\n' || c == '\r' || c == '\x00' || c.isWhitespace) then
    throw (IO.userError s!"malformed lean-toolchain pin: {rawToolchain}")
  let pinnedOut ← IO.Process.output {
    cmd := "elan", args := #["run", toolchain, "lean", "--print-prefix"],
    env := #[("LEAN_SYSROOT", none), ("ELAN_TOOLCHAIN", none)], stdin := .null }
  unless pinnedOut.exitCode == 0 do
    throw (IO.userError s!"failed to resolve pinned Lean toolchain {toolchain}: {pinnedOut.stderr}")
  let expectedPrefix : System.FilePath := stripNewline pinnedOut.stdout
  if expectedPrefix.toString.isEmpty || !expectedPrefix.isAbsolute then
    throw (IO.userError s!"unexpected Lean toolchain prefix for {toolchain}: {expectedPrefix}")
  let sysrootLib ← ensureNoSymlinkChain expectedPrefix ["lib", "lean"] true
  let realExpected ← IO.FS.realPath expectedPrefix
  let realExpectedLib ← IO.FS.realPath sysrootLib
  unless realExpectedLib == realExpected / "lib" / "lean" do
    throw (IO.userError s!"sysroot library {sysrootLib} resolves outside {expectedPrefix}")
  let sysroot ← findSysroot
  ensureRegularDir sysroot
  unless (← IO.FS.realPath sysroot) == realExpected do
    throw (IO.userError s!"Lean sysroot {sysroot} differs from pinned toolchain prefix {expectedPrefix}")
  let ambientOut ← IO.Process.output {
    cmd := "lean", args := #["--print-prefix"],
    env := #[("LEAN_SYSROOT", none)], stdin := .null }
  unless ambientOut.exitCode == 0 do
    throw (IO.userError s!"failed to resolve ambient Lean prefix: {ambientOut.stderr}")
  let ambientPrefix : System.FilePath := stripNewline ambientOut.stdout
  ensureRegularDir ambientPrefix
  unless (← IO.FS.realPath ambientPrefix) == realExpected do
    throw (IO.userError s!"ambient Lean prefix {ambientPrefix} differs from pinned toolchain prefix {expectedPrefix}")
  let activeLib ← getLibDir expectedPrefix
  unless (← IO.FS.realPath activeLib) == realExpectedLib do
    throw (IO.userError s!"Lean library directory {activeLib} differs from {sysrootLib}")
  return (expectedPrefix, sysrootLib)

private def runDepGit (depDir : System.FilePath) (args : Array String) : IO IO.Process.Output :=
  IO.Process.output {
    cmd := "git",
    args := #["--no-replace-objects", "--no-optional-locks", "-C", depDir.toString] ++ args,
    env := #[("GIT_NO_REPLACE_OBJECTS", some "1")],
    stdin := .null }

private def checkDepRawDiff (depDir : System.FilePath) (configFile manifestFile : String) :
    List String → IO Unit
  | [] => pure ()
  | header :: path :: rest => do
    unless header.startsWith ":" do
      throw (IO.userError s!"malformed git diff header in {depDir}: {header}")
    let [oldMode, newMode, oldOid, _, status] := ((header.drop 1).toString).splitOn " "
      | throw (IO.userError s!"malformed git diff metadata in {depDir}: {header}")
    unless oldMode == "120000" && newMode == "100644" && status == "T" && isHexOid oldOid &&
        path != configFile && path != manifestFile && !path.endsWith ".lean" do
      throw (IO.userError s!"dependency checkout {depDir} working tree differs from locked revision at {path}")
    let parts ← AcornTrackedFiles.checkComponents path
    discard (ensureNoSymlinkChain depDir parts false)
    let hashOut ← runDepGit depDir #["hash-object", "--", path]
    unless hashOut.exitCode == 0 && stripNewline hashOut.stdout == oldOid do
      throw (IO.userError s!"dependency checkout {depDir} materialized entry {path} differs from locked revision")
    checkDepRawDiff depDir configFile manifestFile rest
  | _ => throw (IO.userError s!"malformed git diff output in {depDir}")

private def verifyLockedDepGit (depDir realDep : System.FilePath)
    (rev configFile manifestFile : String) : IO (Std.HashSet String) := do
  let rpOut ← runDepGit depDir #["rev-parse", "--show-toplevel", "--show-prefix", "HEAD",
    rev ++ "^{commit}"]
  unless rpOut.exitCode == 0 do
    throw (IO.userError s!"git rev-parse failed in {depDir}: {rpOut.stderr}")
  let rpLines := (stripNewline rpOut.stdout).splitOn "\n"
  let [topLine, prefixLine, headLine, commitLine] := rpLines
    | throw (IO.userError s!"unexpected git rev-parse output in {depDir}")
  unless prefixLine.isEmpty do
    throw (IO.userError s!"dependency checkout {depDir} is not a Git repository root")
  unless (← IO.FS.realPath topLine) == realDep do
    throw (IO.userError s!"dependency checkout {depDir} Git root mismatch")
  unless headLine == rev do
    throw (IO.userError s!"dependency checkout {depDir} HEAD does not match locked revision {rev}")
  unless commitLine == rev do
    throw (IO.userError s!"dependency checkout {depDir} literal commit {rev} is unavailable")
  let cachedOut ← runDepGit depDir
    #["diff-index", "--cached", "--quiet", "--ignore-submodules=none", rev, "--"]
  unless cachedOut.exitCode == 0 do
    throw (IO.userError s!"dependency checkout {depDir} has staged changes differing from locked revision {rev}")
  let untrackedOut ← runDepGit depDir
    #["-c", "core.quotePath=false", "ls-files", "--others", "--exclude-standard", "-z"]
  unless untrackedOut.exitCode == 0 && untrackedOut.stdout.isEmpty do
    throw (IO.userError s!"dependency checkout {depDir} contains untracked files")
  let wtOut ← runDepGit depDir
    #["-c", "core.symlinks=true", "-c", "core.fsmonitor=false",
      "diff", "--raw", "-z", "--no-abbrev", "--no-renames", "--no-ext-diff", "--no-textconv",
      "--ignore-submodules=none", rev, "--"]
  unless wtOut.exitCode == 0 do
    throw (IO.userError s!"git diff failed in {depDir}: {wtOut.stderr}")
  unless wtOut.stdout.isEmpty do
    let tokens := wtOut.stdout.splitOn (String.singleton (Char.ofNat 0))
    unless tokens.getLast? == some "" do
      throw (IO.userError s!"unterminated git diff output in {depDir}")
    checkDepRawDiff depDir configFile manifestFile tokens.dropLast
  let stageOut ← runDepGit depDir #["-c", "core.quotePath=false", "ls-files", "-v", "--stage", "-z"]
  unless stageOut.exitCode == 0 do
    throw (IO.userError s!"git ls-files -v --stage failed in {depDir}: {stageOut.stderr}")
  let stageRecords := (stageOut.stdout.splitOn (String.singleton (Char.ofNat 0))).filter (!·.isEmpty)
  if stageRecords.isEmpty then
    throw (IO.userError s!"git ls-files --stage returned no tracked files in {depDir}")
  let mut tracked : Std.HashSet String := {}
  for record in stageRecords do
    let [metaPart, path] := record.splitOn "\t"
      | throw (IO.userError s!"malformed git ls-files record in {depDir}: {record}")
    let [flag, mode, oid, stage] := metaPart.splitOn " "
      | throw (IO.userError s!"malformed git ls-files metadata in {depDir}: {metaPart}")
    unless flag == "H" do
      throw (IO.userError s!"dependency checkout {depDir} has non-clean Git index flag: {flag} {path}")
    unless stage == "0" && isHexOid oid do
      throw (IO.userError s!"unsupported tracked entry stage or oid in {depDir}: {path}")
    if mode == "100644" || mode == "100755" then
      tracked := tracked.insert path
  unless tracked.contains configFile && tracked.contains manifestFile do
    throw (IO.userError s!"dependency checkout {depDir} config or manifest is not tracked at {rev}")
  return tracked

private def verifiedRepoRoot : IO System.FilePath := do
  let topOut ← IO.Process.output {
    cmd := "git", args := #["--no-optional-locks", "-C", ".", "rev-parse", "--show-toplevel"],
    stdin := .null }
  unless topOut.exitCode == 0 do
    throw (IO.userError s!"git rev-parse --show-toplevel failed in lean directory: {topOut.stderr}")
  let realRoot ← IO.FS.realPath (stripNewline topOut.stdout)
  let realLean ← IO.FS.realPath "."
  unless realLean == realRoot / "lean" do
    throw (IO.userError "git root mismatch in lean directory")
  return realRoot

private def verifyLocalWorkspaceDep (realRepoRoot : System.FilePath)
    (wp : AcornModuleInventory.WorkspacePackage) (configFile manifestFile : String)
    (requireClean : Bool) : IO (System.FilePath × Std.HashSet String) := do
  let packagesDir : System.FilePath := "../packages"
  ensureRegularDir packagesDir
  let realPackages ← IO.FS.realPath packagesDir
  unless realPackages == realRepoRoot / "packages" do
    throw (IO.userError
      s!"local workspace packages root {packagesDir} resolves outside {realRepoRoot}/packages")
  let depDir : System.FilePath := wp.relFromLean
  ensureRegularDir depDir
  let realDep ← IO.FS.realPath depDir
  unless realDep == realPackages / wp.dirName do
    throw (IO.userError
      s!"local workspace package {depDir} resolves outside {realPackages}/{wp.dirName}")
  if (← symlinkMetadata? (depDir / ".git")).isSome then
    throw (IO.userError s!"local workspace package {depDir} must not contain a nested .git entry")
  if (← symlinkMetadata? (depDir / ".lake" / "package-overrides.json")).isSome then
    throw (IO.userError s!"unbound {depDir}/.lake/package-overrides.json; remove the ambient override")
  let trackedArr ← AcornTrackedFiles.listTracked depDir wp.repoPrefix requireClean
  let mut tracked : Std.HashSet String := {}
  for rel in trackedArr do
    tracked := tracked.insert rel
  unless tracked.contains configFile && tracked.contains manifestFile do
    throw (IO.userError
      s!"local workspace package {depDir} config or manifest is not tracked at {wp.repoPrefix}")
  discard (ensureNoSymlinkChain depDir [configFile] false)
  discard (ensureNoSymlinkChain depDir [manifestFile] false)
  return (realDep, tracked)

@[expose] public def unescapePkgName (raw : String) : String :=
  match raw.toList with
  | '«' :: rest =>
    match rest.reverse with
    | '»' :: innerRev => String.ofList innerRev.reverse
    | _ => raw
  | _ => raw

@[expose] public def parseManifestPkgName (raw : String) : Except String Name :=
  let clean := unescapePkgName raw
  if !isSafeComponent clean then
    .error s!"unsupported package name in lake-manifest.json: {raw}"
  else
    .ok (Name.str .anonymous clean)

public structure RawManifestEntry where
  rawName : String
  entryType : String
  rev? : Option String := none
  dir? : Option String := none
  copy? : Option Bool := none
  configFile : String
  manifestFile : String
  subDirIsNull : Bool
  deriving BEq, DecidableEq

public structure LockedPackageSpec where
  rawName : String
  dirName : String
  source : DepSource
  configFile : String
  manifestFile : String
  deriving BEq, DecidableEq

@[expose] public def validateLocalWorkspaceDir (dirName relDir : String) :
    Except String String :=
  match AcornModuleInventory.localWorkspacePackageByDir? dirName with
  | none => .error s!"unlisted local workspace dependency: {dirName}"
  | some wp =>
    if relDir == wp.relFromLean then
      .ok wp.relFromLean
    else
      .error s!"local workspace dependency {dirName} path {relDir} differs from expected {wp.relFromLean}"

public def parseRawManifestEntry (entry : Json) : Except String RawManifestEntry := do
  let obj ← entry.getObj?
  let name ← entry.getObjValAs? String "name"
  let entryType ← entry.getObjValAs? String "type"
  let configFile ← entry.getObjValAs? String "configFile"
  let manifestFile ← entry.getObjValAs? String "manifestFile"
  let rev? ← match obj.get? "rev" with
    | none => pure none
    | some j => some <$> (fromJson? j : Except String String)
  let dir? ← match obj.get? "dir" with
    | none => pure none
    | some j => some <$> (fromJson? j : Except String String)
  let copy? ← match obj.get? "copy" with
    | none => pure none
    | some j => some <$> (fromJson? j : Except String Bool)
  if entryType == "path" && (obj.get? "url").isSome then
    throw s!"unexpected url field for local workspace dependency {name}"
  let subDirIsNull ← match obj.get? "subDir" with
    | none => pure (entryType == "path")
    | some j => pure (j == Json.null)
  return { rawName := name, entryType, rev?, dir?, copy?, configFile, manifestFile, subDirIsNull }

@[expose] public def validateManifestEntry {α : Type}
    (validateLocalPath : String → String → Except String α)
    (entry : RawManifestEntry) : Except String (LockedPackageSpec × Option α) :=
  let dirName := unescapePkgName entry.rawName
  if !isSafeComponent dirName then
    .error s!"duplicate or unsupported locked dependency: {entry.rawName}"
  else if !(isSafeComponent entry.configFile && isSafeComponent entry.manifestFile) then
    .error s!"unsafe manifest filename for locked dependency {entry.rawName}"
  else if !entry.subDirIsNull then
    .error s!"unsupported subDir for locked dependency {entry.rawName}"
  else if entry.entryType == "git" then
    if !(entry.dir?.isNone && entry.copy?.isNone) then
      .error s!"unexpected path field for git dependency {entry.rawName}"
    else
      match entry.rev? with
      | none => .error s!"missing locked revision for {entry.rawName}"
      | some rev =>
        if !isHex40 rev then
          .error s!"invalid locked revision for {entry.rawName}"
        else
          .ok ({
            rawName := entry.rawName, dirName, source := .git rev,
            configFile := entry.configFile, manifestFile := entry.manifestFile
          }, none)
  else if entry.entryType == "path" then
    if !entry.rev?.isNone then
      .error s!"unexpected revision field for local workspace dependency {entry.rawName}"
    else if entry.configFile != "lakefile.toml" then
      .error s!"local workspace dependency {entry.rawName} configFile {entry.configFile} must be lakefile.toml"
    else if entry.manifestFile != "lake-manifest.json" then
      .error s!"local workspace dependency {entry.rawName} manifestFile {entry.manifestFile} must be lake-manifest.json"
    else if entry.copy? == some true then
      .error s!"copy=true is forbidden for local workspace dependency {entry.rawName}"
    else
      match entry.dir? with
      | none => .error s!"missing dir for local workspace dependency {entry.rawName}"
      | some relDir =>
        match validateLocalPath dirName relDir with
        | .error err => .error err
        | .ok localVal =>
          .ok ({
            rawName := entry.rawName, dirName, source := .localPath relDir,
            configFile := entry.configFile, manifestFile := entry.manifestFile
          }, some localVal)
  else
    .error s!"duplicate or unsupported locked dependency: {entry.rawName}"

@[expose] public def validateManifestEntriesLoop {α : Type}
    (validateLocalPath : String → String → Except String α) :
    List String → List (LockedPackageSpec × Option α) → List RawManifestEntry →
    Except String (List (LockedPackageSpec × Option α))
  | _, acc, [] => .ok acc.reverse
  | seenDirs, acc, entry :: rest =>
    match validateManifestEntry validateLocalPath entry with
    | .error err => .error err
    | .ok validated =>
      if seenDirs.contains validated.1.dirName then
        .error s!"duplicate or unsupported locked dependency: {entry.rawName}"
      else
        validateManifestEntriesLoop validateLocalPath
          (validated.1.dirName :: seenDirs) (validated :: acc) rest

@[expose] public def validateManifestEntries {α : Type}
    (validateLocalPath : String → String → Except String α)
    (rawEntries : List RawManifestEntry) :
    Except String (List (LockedPackageSpec × Option α)) :=
  validateManifestEntriesLoop validateLocalPath [] [] rawEntries

@[expose] public def validateManifestLayout (version rawPkgName packagesDir lakeDir : String)
    (rawEntries : List RawManifestEntry) :
    Except String (List LockedPackageSpec) :=
  if !(version == "1.3.0" && packagesDir == ".lake/packages" && lakeDir == ".lake") then
    .error "unsupported Lake lock layout in lake-manifest.json"
  else
    match parseManifestPkgName rawPkgName with
    | .error err => .error err
    | .ok _ =>
      if rawEntries.isEmpty then
        .error "empty locked dependency inventory in lake-manifest.json"
      else
        match validateManifestEntries validateLocalWorkspaceDir rawEntries with
        | .error err => .error err
        | .ok pairs => .ok (pairs.map Prod.fst)

public def admitManifest (requireClean : Bool := true)
    (expectedPkgName? : Option String := none) : IO ManifestInfo := do
  AcornTrackedFiles.ensureTrackedRegular "." "lean/" "Bootstrap.lean" requireClean
  AcornTrackedFiles.ensureTrackedRegular "." "lean/" "lakefile.lean" requireClean
  AcornTrackedFiles.ensureTrackedRegular "." "lean/" "lake-manifest.json" requireClean
  let realRepoRoot ← verifiedRepoRoot
  ensureRegularDir ".lake"
  ensureRegularDir ".lake/packages"
  let realLake ← IO.FS.realPath ".lake"
  let realPkgs ← IO.FS.realPath ".lake/packages"
  unless realPkgs == realLake / "packages" do
    throw (IO.userError ".lake/packages resolves outside .lake")
  if (← symlinkMetadata? ".lake/package-overrides.json").isSome then
    throw (IO.userError "unbound .lake/package-overrides.json; remove the ambient override")
  let lock ← IO.ofExcept (Json.parse (← IO.FS.readFile "lake-manifest.json"))
  let version ← IO.ofExcept (lock.getObjValAs? String "version")
  let rawPkgName ← IO.ofExcept (lock.getObjValAs? String "name")
  let pkgName ← IO.ofExcept (parseManifestPkgName rawPkgName)
  if let some expected := expectedPkgName? then
    unless rawPkgName == expected || pkgName.toString (escape := false) == expected do
      throw (IO.userError s!"lake-manifest.json package {rawPkgName} differs from expected {expected}")
  let packagesDir ← IO.ofExcept (lock.getObjValAs? String "packagesDir")
  let lakeDir ← IO.ofExcept (lock.getObjValAs? String "lakeDir")
  let packages ← IO.ofExcept (lock.getObjValAs? (Array Json) "packages")
  let mut rawEntries : List RawManifestEntry := []
  for entry in packages do
    let parsed ← IO.ofExcept (parseRawManifestEntry entry)
    rawEntries := parsed :: rawEntries
  let specs ← IO.ofExcept (validateManifestLayout version rawPkgName packagesDir lakeDir rawEntries.reverse)
  let mut seenNames : Array Name := #[]
  let mut checkedSpecs : Array (Name × String × LockedPackageSpec) := #[]
  for spec in specs do
    let decoded := spec.rawName.toName
    let dirName := decoded.toString (escape := false)
    unless !decoded.isAnonymous && dirName == spec.dirName && !seenNames.contains decoded do
      throw (IO.userError s!"duplicate or unsupported locked dependency: {spec.rawName}")
    seenNames := seenNames.push decoded
    checkedSpecs := checkedSpecs.push (decoded, dirName, spec)
  let depTasks ← checkedSpecs.mapM fun (decoded, dirName, spec) =>
    IO.asTask (prio := .dedicated) (show IO LockedDep from do
      match spec.source with
      | .git rev =>
        let depDir : System.FilePath := ".lake/packages" / dirName
        ensureRegularDir depDir
        let realDep ← IO.FS.realPath depDir
        unless realDep == realPkgs / dirName do
          throw (IO.userError s!"dependency checkout {depDir} resolves outside .lake/packages")
        let trackedFiles ←
          if let some gm ← symlinkMetadata? (depDir / ".git") then
            unless gm.type == .dir || gm.type == .file do
              throw (IO.userError s!"non-regular .git in dependency checkout: {depDir}")
            some <$> verifyLockedDepGit depDir realDep rev spec.configFile spec.manifestFile
          else
            pure none
        discard (ensureNoSymlinkChain depDir [spec.configFile] false)
        discard (ensureNoSymlinkChain depDir [spec.manifestFile] false)
        return {
          name := decoded
          dirName := dirName
          pkgDir := depDir
          realPkgDir := realDep
          source := .git rev
          trackedFiles := trackedFiles
        }
      | .localPath relDir =>
        let some wp := AcornModuleInventory.localWorkspacePackageByDir? dirName
          | throw (IO.userError s!"unlisted local workspace dependency: {dirName}")
        unless relDir == wp.relFromLean do
          throw (IO.userError
            s!"local workspace dependency {dirName} path {relDir} differs from expected {wp.relFromLean}")
        let (realDep, tracked) ←
          verifyLocalWorkspaceDep realRepoRoot wp spec.configFile spec.manifestFile requireClean
        return {
          name := decoded
          dirName := dirName
          pkgDir := realDep
          realPkgDir := realDep
          source := .localPath relDir
          trackedFiles := some tracked
        })
  let mut deps : Array LockedDep := #[]
  let mut firstError? : Option IO.Error := none
  for task in depTasks do
    match task.get with
    | .ok dep => deps := deps.push dep
    | .error err =>
      if firstError?.isNone then
        firstError? := some err
  if let some err := firstError? then
    throw err
  return { pkgName, rawPkgName, deps }

public def newGuardContext (allModules : Array Name) (requireClean : Bool := true)
    (expectedPkgName? : Option String := none) : IO GuardContext := do
  let (sysroot, sysrootLib) ← admitSysroot requireClean
  let manifest ← admitManifest requireClean expectedPkgName?
  return { pkgName := manifest.pkgName, allModules, deps := manifest.deps, sysroot, sysrootLib }

public def toolchainPrefixes : Array Name := #[`Init, `Std, `Lean, `Lake]

public def isToolchainPrefix (mod : Name) : Bool :=
  toolchainPrefixes.any (·.isPrefixOf mod)

private def verifyLakeOutputsCached (cacheRef? : Option (IO.Ref PathCache))
    (pkgDir : System.FilePath) (mod : Name) (parts : List String)
    (requireObj : Bool := false) : IO LakeOutputs := do
  let ileanCand := moduleRelPath (pkgDir / ".lake" / "build" / "lib" / "lean") parts "ilean"
  let ilean ← try
    ensureContainedLibArtifactCached cacheRef? pkgDir parts "ilean" ileanCand
  catch error =>
    throw (IO.userError s!"module {mod}: Lake .ilean artifact {ileanCand} is invalid: {error}")
  let cCand := moduleRelPath (pkgDir / ".lake" / "build" / "ir") parts "c"
  let c ← try
    ensureContainedIrArtifactCached cacheRef? pkgDir parts "c" cCand
  catch error =>
    throw (IO.userError s!"module {mod}: Lake .c artifact {cCand} is invalid: {error}")
  let bcCand := moduleRelPath (pkgDir / ".lake" / "build" / "ir") parts "bc"
  let bc? ←
    if Lean.Internal.hasLLVMBackend () then
      let realBc ← try
        ensureContainedIrArtifactCached cacheRef? pkgDir parts "bc" bcCand
      catch error =>
        throw (IO.userError s!"module {mod}: Lake .bc artifact {bcCand} is invalid: {error}")
      pure (some realBc)
    else if (← symlinkMetadata? bcCand).isSome then
      let realBc ← try
        ensureContainedIrArtifactCached cacheRef? pkgDir parts "bc" bcCand
      catch error =>
        throw (IO.userError s!"module {mod}: Lake .bc artifact {bcCand} is invalid: {error}")
      pure (some realBc)
    else
      pure none
  let objExt := if Lean.Internal.hasLLVMBackend () then "bc.o" else "c.o.export"
  let objCand := moduleRelPath (pkgDir / ".lake" / "build" / "ir") parts objExt
  let obj? ←
    if requireObj then
      let realObj ← try
        ensureContainedIrArtifactCached cacheRef? pkgDir parts objExt objCand
      catch error =>
        throw (IO.userError s!"module {mod}: Lake .{objExt} artifact {objCand} is invalid: {error}")
      pure (some realObj)
    else if (← symlinkMetadata? objCand).isSome then
      let realObj ← try
        ensureContainedIrArtifactCached cacheRef? pkgDir parts objExt objCand
      catch error =>
        throw (IO.userError s!"module {mod}: Lake .{objExt} artifact {objCand} is invalid: {error}")
      pure (some realObj)
    else
      pure none
  return { ilean, c, bc?, obj? }

public def verifyLakeOutputs (pkgDir : System.FilePath) (mod : Name) (parts : List String)
    (requireObj : Bool := false) : IO LakeOutputs :=
  verifyLakeOutputsCached none pkgDir mod parts requireObj

public def verifyOriginAllArtifacts (root : System.FilePath) (mod : Name) :
    IO AdmittedArtifacts := do
  let some parts := moduleComponents? mod
    | throw (IO.userError s!"module {mod}: invalid module path components")
  let some oleanParts := moduleFileParts? parts "olean"
    | throw (IO.userError s!"module {mod}: empty module path components")
  let found ← try findOLean mod catch error =>
    throw (IO.userError s!"module {mod}: Lean finds no compiled file: {error}")
  let (_, realOLean) ← try
    ensureContainedRegular root found (some oleanParts)
  catch error =>
    throw (IO.userError s!"module {mod}: artifact {found} resolves outside {root}: {error}")
  let serverCand := found.withExtension CompanionKind.oleanServer.ext
  let hasServer := (← symlinkMetadata? serverCand).isSome
  let (companions?, irPair?) ←
    if hasServer then
      let mut pairs : Array (CompanionKind × System.FilePath) := #[]
      for kind in companionKinds do
        let some sibParts := moduleFileParts? parts kind.ext
          | throw (IO.userError s!"module {mod}: invalid companion path")
        let sib := found.withExtension kind.ext
        let (_, realSib) ← try
          ensureContainedRegular root sib (some sibParts)
        catch error =>
          throw (IO.userError s!"module {mod}: companion artifact {sib} is invalid: {error}")
        pairs := pairs.push (kind, realSib)
      pure (some (← CompanionArtifacts.ofPairs mod.toString pairs), none)
    else
      let privCand := found.withExtension CompanionKind.oleanPrivate.ext
      if (← symlinkMetadata? privCand).isSome then
        throw (IO.userError s!"module {mod}: unexpected companion {privCand} without olean.server")
      let irSigCand := found.withExtension CompanionKind.irSig.ext
      let irCand := found.withExtension CompanionKind.ir.ext
      let hasSig := (← symlinkMetadata? irSigCand).isSome
      let hasIr := (← symlinkMetadata? irCand).isSome
      if hasSig != hasIr then
        throw (IO.userError s!"module {mod}: partial IR companion artifacts under {root}")
      if hasSig then
        let some sigParts := moduleFileParts? parts CompanionKind.irSig.ext
          | throw (IO.userError s!"module {mod}: invalid ir.sig path")
        let some irParts := moduleFileParts? parts CompanionKind.ir.ext
          | throw (IO.userError s!"module {mod}: invalid ir path")
        let (_, realSig) ← ensureContainedRegular root irSigCand (some sigParts)
        let (_, realIr) ← ensureContainedRegular root irCand (some irParts)
        pure (none, some (realSig, realIr))
      else
        pure (none, none)
  return { oleanPath := realOLean, companions?, irPair? }

public def queryLakeBatch (contextLabel : String) (specs : Array String) :
    IO (Array Json) := do
  if specs.isEmpty then return #[]
  let mut results : Array Json := #[]
  let maxSpecs := 1600
  let maxBytes := 128000
  let mut start := 0
  while start < specs.size do
    let mut stop := start
    let mut totalBytes := 0
    while stop < specs.size && stop - start < maxSpecs do
      let nextBytes := totalBytes + specs[stop]!.utf8ByteSize + 1
      if stop > start && nextBytes > maxBytes then break
      totalBytes := nextBytes
      stop := stop + 1
    let chunk := specs.extract start stop
    let output ← IO.Process.output (← AcornTrackedFiles.bootstrapProcess
      (#["query", "-J", "--no-build"] ++ chunk))
    unless output.exitCode == 0 do
      throw (IO.userError s!"{contextLabel}: Lake does not report all required modules and \
        artifacts built from the present sources (status {output.exitCode}). Lake said:\n\
        {(output.stdout ++ output.stderr).trimAscii}")
    let lines := output.stdout.splitOn "\n"
    unless lines.length == chunk.size + 1 && lines.getLast? == some "" do
      throw (IO.userError s!"{contextLabel}: Lake query answer line count mismatch \
        (expected {chunk.size}, got {lines.length - 1}). Lake said:\n{output.stdout}")
    for line in lines.dropLast do
      if line.isEmpty then
        throw (IO.userError s!"{contextLabel}: empty JSON line from Lake query")
      let parsed ← IO.ofExcept (Json.parse line)
      results := results.push parsed
    start := stop
  return results

public def requireLakeString (label : String) (json : Json) : IO String :=
  IO.ofExcept ((json.getStr?).mapError fun e => s!"{label}: malformed Lake string answer: {e}")

private def requireHeaderIsModule (label : String) (json : Json) : IO Bool :=
  IO.ofExcept ((json.getObjValAs? Bool "isModule").mapError fun e =>
    s!"{label}: malformed Lake module header: {e}")

public def parseTransImports (label : String) (json : Json) : IO (Array (Name × String)) := do
  let arr ← IO.ofExcept ((json.getArr?).mapError fun e =>
    s!"{label}: malformed Lake transImports array: {e}")
  let mut mods : Array (Name × String) := #[]
  for item in arr do
    let s ← IO.ofExcept ((item.getStr?).mapError fun e =>
      s!"{label}: malformed Lake transImports entry: {e}")
    let mod := s.toName
    unless requestText mod == some s do
      throw (IO.userError s!"{label}: unsupported transitive import name from Lake: {s}")
    mods := mods.push (mod, s)
  return mods

private def verifyRootFiles (cacheRef? : Option (IO.Ref PathCache)) (mod : Name) (text : String)
    (sourcePath answeredPath : System.FilePath) : IO (System.FilePath × System.FilePath) := do
  let some parts := moduleComponents? mod
    | throw (IO.userError s!"module {text}: invalid module path components")
  let some leanParts := moduleFileParts? parts "lean"
    | throw (IO.userError s!"module {text}: empty module path components")
  try
    discard (ensureContainedRegularCached cacheRef? "." sourcePath (some leanParts))
  catch error =>
    throw (IO.userError s!"module {text}: not read, since Lake reads its source at {sourcePath}, \
      which does not match tree file {moduleRelPath "." parts "lean"} ({error})")
  let found ← try findOLean mod catch error =>
    throw (IO.userError s!"module {text}: not read, since Lean finds no compiled file for it: \
      {error}")
  let realAnswered ← try
    ensureContainedLibArtifactCached cacheRef? "." parts "olean" answeredPath
  catch error =>
    throw (IO.userError s!"module {text}: compiled file {answeredPath} is invalid: {error}")
  let realFound ← try
    ensureContainedLibArtifactCached cacheRef? "." parts "olean" found
  catch error =>
    throw (IO.userError s!"module {text}: Lean resolved compiled file {found} is invalid: {error}")
  unless realFound == realAnswered do
    throw (IO.userError s!"module {text}: not read, since Lean finds its compiled file at \
      {found} and Lake answered for {answeredPath}, which is not that file")
  return (found, realAnswered)

public def findOwningDep (deps : Array LockedDep) (sourcePath : System.FilePath) :
    IO (Option LockedDep) := do
  for dep in deps do
    let matchesOwner ← try
      discard (relativePartsUnder dep.pkgDir dep.realPkgDir sourcePath)
      pure true
    catch _ => pure false
    if matchesOwner then
      return some dep
  return none

private def verifyDepFiles (cacheRef? : Option (IO.Ref PathCache)) (deps : Array LockedDep)
    (mod : Name) (text : String) (sourcePath answeredPath : System.FilePath) :
    IO (LockedDep × System.FilePath × System.FilePath) := do
  let some parts := moduleComponents? mod
    | throw (IO.userError s!"module {text}: invalid dependency module path components")
  let some leanParts := moduleFileParts? parts "lean"
    | throw (IO.userError s!"module {text}: empty dependency module path components")
  let mut shadowCur : System.FilePath := ".lake/build/lib/lean"
  for part in parts.dropLast do
    shadowCur := shadowCur / part
    if let some metaData ← symlinkMetadata? shadowCur then
      unless metaData.type == .dir do
        throw (IO.userError s!"module {text}: non-directory root entry shadows dependency at {shadowCur}")
  let rootShadow := moduleRelPath ".lake/build/lib/lean" parts "olean"
  if (← symlinkMetadata? rootShadow).isSome then
    throw (IO.userError s!"module {text}: non-inventoried root artifact shadows dependency at {rootShadow}")
  let found ← try findOLean mod catch error =>
    throw (IO.userError s!"module {text}: not read, since Lean finds no compiled file for it: \
      {error}")
  let some dep ← findOwningDep deps sourcePath
    | throw (IO.userError s!"module {text}: not read, since Lake resolved source {sourcePath} \
        outside the locked dependency checkouts")
  let (relSrcParts, _) ← try
    ensureContainedRegularCached cacheRef? dep.pkgDir sourcePath
  catch error =>
    throw (IO.userError s!"module {text}: dependency source {sourcePath} is invalid: {error}")
  unless hasSuffixParts relSrcParts leanParts do
    throw (IO.userError s!"module {text}: dependency source {sourcePath} disagrees with module suffix \
      {String.intercalate "/" leanParts}")
  match dep.trackedFiles with
  | some tracked =>
    let relSrc := String.intercalate "/" relSrcParts
    unless tracked.contains relSrc do
      throw (IO.userError s!"module {text}: dependency source {sourcePath} is not a stage-0 tracked \
        file of {dep.pkgDir}")
  | none =>
    if dep.isLocalWorkspace then
      throw (IO.userError
        s!"module {text}: local workspace package {dep.pkgDir} lacks tracked file inventory")
  let realAnswered ← try
    ensureContainedLibArtifactCached cacheRef? dep.pkgDir parts "olean" answeredPath
  catch error =>
    throw (IO.userError s!"module {text}: dependency compiled file {answeredPath} is invalid: {error}")
  let realFound ← try
    ensureContainedLibArtifactCached cacheRef? dep.pkgDir parts "olean" found
  catch error =>
    throw (IO.userError s!"module {text}: Lean resolved compiled file {found} is invalid: {error}")
  unless realFound == realAnswered do
    throw (IO.userError s!"module {text}: not read, since Lean finds its compiled file at \
      {found} and Lake answered for {answeredPath}, which is not that file")
  return (dep, found, realAnswered)

private def verifyCompanionArtifacts (cacheRef? : Option (IO.Ref PathCache))
    (pkgDir : System.FilePath) (mod : Name) (text : String)
    (found : System.FilePath) (answers : Array (CompanionKind × System.FilePath)) :
    IO CompanionArtifacts := do
  let some parts := moduleComponents? mod
    | throw (IO.userError s!"module {text}: invalid module path components")
  unless answers.size == companionKinds.size do
    throw (IO.userError s!"module {text}: incomplete companion artifact answer count")
  let mut verified : Array (CompanionKind × System.FilePath) := #[]
  for (kind, answered) in answers do
    let ext := kind.ext
    let realAnswered ← try
      ensureContainedLibArtifactCached cacheRef? pkgDir parts ext answered
    catch error =>
      throw (IO.userError s!"module {text}: companion artifact {answered} is invalid: {error}")
    let sibling := found.withExtension ext
    let realSibling ← try
      ensureContainedLibArtifactCached cacheRef? pkgDir parts ext sibling
    catch error =>
      throw (IO.userError s!"module {text}: companion artifact {sibling} is invalid: {error}")
    unless realSibling == realAnswered do
      throw (IO.userError s!"module {text}: companion artifact {sibling} differs from Lake's {answered}")
    verified := verified.push (kind, realAnswered)
  CompanionArtifacts.ofPairs text verified

private def verifyNonModuleIR (cacheRef? : Option (IO.Ref PathCache))
    (pkgDir : System.FilePath) (mod : Name) (parts : List String)
    (found : System.FilePath) : IO (Option (System.FilePath × System.FilePath)) := do
  let serverSib := found.withExtension CompanionKind.oleanServer.ext
  let privSib := found.withExtension CompanionKind.oleanPrivate.ext
  if (← symlinkMetadata? serverSib).isSome || (← symlinkMetadata? privSib).isSome then
    throw (IO.userError s!"module {mod}: unexpected module companion next to non-module {found}")
  let sigSib := found.withExtension CompanionKind.irSig.ext
  let irSib := found.withExtension CompanionKind.ir.ext
  let hasSig := (← symlinkMetadata? sigSib).isSome
  let hasIr := (← symlinkMetadata? irSib).isSome
  if hasSig != hasIr then
    throw (IO.userError s!"module {mod}: partial IR companion artifacts next to {found}")
  if hasSig then
    let realSig ← ensureContainedLibArtifactCached cacheRef? pkgDir parts CompanionKind.irSig.ext sigSib
    let realIr ← ensureContainedLibArtifactCached cacheRef? pkgDir parts CompanionKind.ir.ext irSib
    return some (realSig, realIr)
  return none

public def verifyClosure (ctx : GuardContext) (module : Name) : IO (NameMap VerifiedMod) := do
  let cacheRef ← IO.mkRef ({} : PathCache)
  let cacheRef? := some cacheRef
  let some text := requestText module
    | throw (IO.userError s!"module {module}: not read, since Lake cannot be asked about this \
        name (it is empty, holds a colon or a slash, or does not read back from its printed \
        text)")
  let rootIsLocal := ctx.allModules.contains module
  let rootPfx := if rootIsLocal then "@/+" else "+"
  let rootQuery := #[s!"{rootPfx}{text}:lean", s!"{rootPfx}{text}:olean",
    s!"{rootPfx}{text}:header", s!"{rootPfx}{text}:transImports"]
  let rootAnswers ← queryLakeBatch s!"module {text}" rootQuery
  let #[leanJson, oleanJson, headerJson, transJson] := rootAnswers
    | throw (IO.userError s!"module {text}: unexpected Lake query root response count")
  let rootSource ← requireLakeString s!"module {text}" leanJson
  let rootOLeanAns ← requireLakeString s!"module {text}" oleanJson
  let rootIsModule ← requireHeaderIsModule s!"module {text}" headerJson
  let transImports ← parseTransImports s!"module {text}" transJson
  let (rootPkgDir, rootPkgName?, rootFound, realRootOLean) ←
    if rootIsLocal then
      let (found, realAns) ← verifyRootFiles cacheRef? module text rootSource rootOLeanAns
      pure (System.FilePath.mk ".", none, found, realAns)
    else
      let (dep, found, realAns) ← verifyDepFiles cacheRef? ctx.deps module text rootSource rootOLeanAns
      if dep.isLocalWorkspace && !rootIsModule then
        throw (IO.userError
          s!"module {text}: local workspace package {dep.dirName} module must use Lean 4 module header")
      pure (dep.pkgDir, some dep.name, found, realAns)

  let mut verified : NameMap VerifiedMod := {}
  let mut needCompanions :
      Array (Name × String × Bool × System.FilePath × Option Name × System.FilePath × System.FilePath) := #[]
  if rootIsModule then
    needCompanions := needCompanions.push
      (module, text, rootIsLocal, rootPkgDir, rootPkgName?, rootFound, realRootOLean)
  else
    let some parts := moduleComponents? module
      | throw (IO.userError s!"module {text}: invalid module path components")
    let irPair? ← verifyNonModuleIR cacheRef? rootPkgDir module parts rootFound
    verified := verified.insert module
      { pkgDir := rootPkgDir, pkgName? := rootPkgName?,
        artifacts := { oleanPath := realRootOLean, companions? := none, irPair? } }

  let mut seen : NameSet := ({} : NameSet).insert module
  let mut pending : Array (Name × String × Bool) := #[]
  for (imp, impText) in transImports do
    if seen.contains imp then continue
    seen := seen.insert imp
    let isRoot := ctx.allModules.contains imp
    pending := pending.push (imp, impText, isRoot)

  let mut querySpecs : Array String := #[]
  for (_, impText, isRoot) in pending do
    let pfx := if isRoot then "@/+" else "+"
    querySpecs := querySpecs.push s!"{pfx}{impText}:lean"
    querySpecs := querySpecs.push s!"{pfx}{impText}:olean"
    querySpecs := querySpecs.push s!"{pfx}{impText}:header"
  let depAnswers ← queryLakeBatch s!"module {text} imports" querySpecs
  for h : i in [:pending.size] do
    let (imp, impText, isRoot) := pending[i]
    let idx := 3 * i
    let impLean ← requireLakeString s!"module {impText}" depAnswers[idx]!
    let impOLean ← requireLakeString s!"module {impText}" depAnswers[idx + 1]!
    let impIsModule ← requireHeaderIsModule s!"module {impText}" depAnswers[idx + 2]!
    let (impPkgDir, impPkgName?, impFound, realImpOLean) ← if isRoot then
      let (found, realAns) ← verifyRootFiles cacheRef? imp impText impLean impOLean
      pure (System.FilePath.mk ".", none, found, realAns)
    else
      let (dep, found, realAns) ← verifyDepFiles cacheRef? ctx.deps imp impText impLean impOLean
      if dep.isLocalWorkspace && !impIsModule then
        throw (IO.userError
          s!"module {impText}: local workspace package {dep.dirName} module must use Lean 4 module header")
      pure (dep.pkgDir, some dep.name, found, realAns)
    if impIsModule then
      needCompanions := needCompanions.push
        (imp, impText, isRoot, impPkgDir, impPkgName?, impFound, realImpOLean)
    else
      let some parts := moduleComponents? imp
        | throw (IO.userError s!"module {impText}: invalid module path components")
      let irPair? ← verifyNonModuleIR cacheRef? impPkgDir imp parts impFound
      verified := verified.insert imp
        { pkgDir := impPkgDir, pkgName? := impPkgName?,
          artifacts := { oleanPath := realImpOLean, companions? := none, irPair? } }

  if !needCompanions.isEmpty then
    let mut artSpecs : Array String := #[]
    for (_, mText, isRoot, _, _, _, _) in needCompanions do
      let pfx := if isRoot then "@/+" else "+"
      for kind in companionKinds do
        artSpecs := artSpecs.push s!"{pfx}{mText}:{kind.ext}"
    let artAnswers ← queryLakeBatch s!"module {text} module artifacts" artSpecs
    let stride := companionKinds.size
    for h : i in [:needCompanions.size] do
      let (mod, mText, _, impPkgDir, impPkgName?, modFound, realModOLean) := needCompanions[i]
      let base := stride * i
      let mut answers : Array (CompanionKind × System.FilePath) := #[]
      for hj : j in [:companionKinds.size] do
        let ans ← requireLakeString s!"module {mText}" artAnswers[base + j]!
        answers := answers.push (companionKinds[j], ans)
      let companions ← verifyCompanionArtifacts cacheRef? impPkgDir mod mText modFound answers
      verified := verified.insert mod {
        pkgDir := impPkgDir
        pkgName? := impPkgName?
        artifacts := { oleanPath := realModOLean, companions? := some companions }
      }
  return verified

private def isArtifactFileName (name : String) : Bool :=
  name.endsWith ".olean" || name.endsWith ".olean.server" || name.endsWith ".olean.private" ||
    name.endsWith ".ir" || name.endsWith ".ir.sig"

private def admitArtifactInDir (allowUnexpectedNonModuleIR : Bool)
    (dir realDir : System.FilePath) (regFiles : Std.HashSet String) (mod : Name) (stem : String)
    (requireModule : Bool := false) (subDirSet? : Option (Std.HashSet String) := none) :
    IO AdmittedArtifacts := do
  if (moduleComponents? mod).isNone then
    throw (IO.userError s!"module {mod}: invalid module path components")
  let oleanName := s!"{stem}.olean"
  unless regFiles.contains oleanName do
    throw (IO.userError s!"module {mod}: missing exact-case regular file {dir / oleanName}")
  let oleanPath := realDir / oleanName
  let serverName := s!"{stem}.{CompanionKind.oleanServer.ext}"
  let (companions?, irPair?) ←
    if regFiles.contains serverName then
      let mut pairs : Array (CompanionKind × System.FilePath) := #[]
      for kind in companionKinds do
        let cname := s!"{stem}.{kind.ext}"
        unless regFiles.contains cname do
          throw (IO.userError s!"module {mod}: missing regular companion {dir / cname}")
        pairs := pairs.push (kind, realDir / cname)
      pure (some (← CompanionArtifacts.ofPairs mod.toString pairs), none)
    else
      if requireModule then
        throw (IO.userError s!"module {mod}: missing required module companion {dir / serverName}")
      for kind in companionKinds do
        let cname := s!"{stem}.{kind.ext}"
        match subDirSet? with
        | some subDirSet =>
          if subDirSet.contains cname then
            throw (IO.userError s!"module {mod}: non-regular companion {dir / cname}")
          if regFiles.contains cname then
            unless kind.isIR && allowUnexpectedNonModuleIR do
              throw (IO.userError s!"module {mod}: unexpected companion {dir / cname}")
        | none =>
          if let some cm ← symlinkMetadata? (dir / cname) then
            unless cm.type == .file do
              throw (IO.userError s!"module {mod}: non-regular companion {dir / cname}")
            unless kind.isIR && allowUnexpectedNonModuleIR do
              throw (IO.userError s!"module {mod}: unexpected companion {dir / cname}")
      let sigName := s!"{stem}.{CompanionKind.irSig.ext}"
      let irName := s!"{stem}.{CompanionKind.ir.ext}"
      let hasSig := regFiles.contains sigName
      let hasIr := regFiles.contains irName
      if hasSig != hasIr then
        throw (IO.userError s!"module {mod}: partial IR companions in {dir}")
      if hasSig then
        pure (none, some (realDir / sigName, realDir / irName))
      else
        pure (none, none)
  return { oleanPath, companions?, irPair? }

private def admitCoreFile (allRootSet : NameSet) (verified : NameMap VerifiedMod)
    (dir realDir : System.FilePath) (regFiles : Std.HashSet String) (mod : Name) (stem : String)
    (subDirSet? : Option (Std.HashSet String) := none) :
    IO AdmittedArtifacts := do
  if allRootSet.contains mod || verified.contains mod then
    throw (IO.userError s!"core module {mod} collides with workspace module")
  admitArtifactInDir true dir realDir regFiles mod stem false subDirSet?

private partial def walkCoreDir (allRootSet : NameSet) (verified : NameMap VerifiedMod)
    (dir realDir : System.FilePath) (prefixMod : Name) (acc : NameMap AdmittedArtifacts) :
    IO (NameMap AdmittedArtifacts) := do
  let entries ← dir.readDir
  let mut regFiles : Std.HashSet String := {}
  let mut subDirs : Array String := #[]
  let mut subDirSet : Std.HashSet String := {}
  for entry in entries do
    let name := entry.fileName
    let metaData ← (dir / name).symlinkMetadata
    match metaData.type with
    | .file =>
      if isArtifactFileName name then
        regFiles := regFiles.insert name
    | .dir =>
      subDirs := subDirs.push name
      subDirSet := subDirSet.insert name
    | _ => throw (IO.userError s!"non-regular entry in sysroot library: {dir / name}")
  let mut out := acc
  for name in regFiles do
    if name.endsWith ".olean" then
      let stem := (name.dropEnd 6).toString
      let mod := prefixMod.str stem
      let art ← admitCoreFile allRootSet verified dir realDir regFiles mod stem (some subDirSet)
      out := out.insert mod art
  for subName in subDirs do
    let subMod := prefixMod.str subName
    if (moduleComponents? subMod).isNone then
      throw (IO.userError s!"invalid sysroot library directory name: {dir / subName}")
    let subDir := dir / subName
    let realSub ← IO.FS.realPath subDir
    unless realSub == realDir / subName do
      throw (IO.userError s!"sysroot library directory {subDir} resolves outside {realDir}")
    out ← walkCoreDir allRootSet verified subDir realSub subMod out
  return out

public def admitCoreModules (ctx : GuardContext) (verified : NameMap VerifiedMod) :
    IO (NameMap AdmittedArtifacts) := do
  let allRootSet : NameSet := ctx.allModules.foldl (fun acc m => acc.insert m) {}
  for pfx in toolchainPrefixes do
    let pfxStr := pfx.toString (escape := false)
    if (← symlinkMetadata? (System.FilePath.mk ".lake/build/lib/lean" / pfxStr)).isSome then
      throw (IO.userError s!"root build library shadows core prefix {pfxStr}")
    if (← symlinkMetadata? (System.FilePath.mk ".lake/build/lib/lean" / s!"{pfxStr}.olean")).isSome then
      throw (IO.userError s!"root build library shadows core module {pfxStr}")
  ensureRegularDir ctx.sysrootLib
  let realSysrootLib ← IO.FS.realPath ctx.sysrootLib
  let topEntries ← ctx.sysrootLib.readDir
  let mut topNames : Std.HashSet String := {}
  for entry in topEntries do
    topNames := topNames.insert entry.fileName
  let mut out : NameMap AdmittedArtifacts := {}
  for pfx in toolchainPrefixes do
    let pfxStr := pfx.toString (escape := false)
    let mut pfxRegFiles : Std.HashSet String := {}
    let candidateNames := #[s!"{pfxStr}.olean"] ++ companionKinds.map fun k => s!"{pfxStr}.{k.ext}"
    for cname in candidateNames do
      if let some m ← symlinkMetadata? (ctx.sysrootLib / cname) then
        unless m.type == .file && topNames.contains cname do
          throw (IO.userError s!"non-regular or case-mismatched sysroot artifact: {ctx.sysrootLib / cname}")
        pfxRegFiles := pfxRegFiles.insert cname
    if pfxRegFiles.contains s!"{pfxStr}.olean" then
      let art ← admitCoreFile allRootSet verified ctx.sysrootLib realSysrootLib pfxRegFiles pfx pfxStr
      out := out.insert pfx art
    let pfxDir := ctx.sysrootLib / pfxStr
    if let some dm ← symlinkMetadata? pfxDir then
      unless dm.type == .dir && topNames.contains pfxStr do
        throw (IO.userError s!"non-directory or case-mismatched sysroot prefix: {pfxDir}")
      let realPfxDir ← IO.FS.realPath pfxDir
      unless realPfxDir == realSysrootLib / pfxStr do
        throw (IO.userError s!"sysroot library directory {pfxDir} resolves outside {realSysrootLib}")
      out ← walkCoreDir allRootSet verified pfxDir realPfxDir pfx out
  if out.isEmpty then
    throw (IO.userError s!"no admitted core toolchain modules found under {ctx.sysrootLib}")
  return out

private def trackedContainsModule (tracked : Std.HashSet String) (mod : Name) : Bool :=
  match moduleComponents? mod >>= fun parts => moduleFileParts? parts "lean" with
  | none => false
  | some leanParts =>
    let rel := String.intercalate "/" leanParts
    tracked.contains rel ||
      tracked.fold (init := false) fun acc p => acc || p.endsWith ("/" ++ rel)

private partial def walkPkgLibDir (pkgDir : System.FilePath) (pkgName? : Option Name)
    (allRootSet : NameSet) (requireModule : Name → Bool)
    (trackedSourceSet? : Option (Std.HashSet String))
    (dir realDir : System.FilePath) (prefixMod : Name) (acc : NameMap VerifiedMod) :
    IO (NameMap VerifiedMod) := do
  let entries ← dir.readDir
  let mut regFiles : Std.HashSet String := {}
  let mut subDirs : Array String := #[]
  let mut subDirSet : Std.HashSet String := {}
  for entry in entries do
    let name := entry.fileName
    let metaData ← (dir / name).symlinkMetadata
    match metaData.type with
    | .file =>
      if isArtifactFileName name then
        regFiles := regFiles.insert name
    | .dir =>
      subDirs := subDirs.push name
      subDirSet := subDirSet.insert name
    | _ => throw (IO.userError s!"non-regular entry in build library: {dir / name}")
  let mut out := acc
  for name in regFiles do
    if name.endsWith ".olean" then
      let stem := (name.dropEnd 6).toString
      let mod := prefixMod.str stem
      if isToolchainPrefix mod then
        throw (IO.userError s!"package {pkgDir} build artifact shadows core module {mod}")
      match pkgName? with
      | none =>
        unless allRootSet.contains mod do
          throw (IO.userError s!"uninventoried root build artifact: {mod} in {dir}")
      | some depName =>
        if allRootSet.contains mod then
          throw (IO.userError s!"dependency {depName} module {mod} collides with root module")
        if out.contains mod then
          throw (IO.userError s!"duplicate module {mod} across locked dependencies ({depName})")
        if let some tracked := trackedSourceSet? then
          unless trackedContainsModule tracked mod do
            throw (IO.userError
              s!"untracked local workspace build artifact: {mod} in {depName}")
      let art ← admitArtifactInDir true dir realDir regFiles mod stem (requireModule mod)
        (some subDirSet)
      out := out.insert mod { pkgDir, pkgName?, artifacts := art }
  for subName in subDirs do
    let subMod := prefixMod.str subName
    if (moduleComponents? subMod).isNone then
      throw (IO.userError s!"invalid build library directory name: {dir / subName}")
    let subDir := dir / subName
    let realSub ← IO.FS.realPath subDir
    unless realSub == realDir / subName do
      throw (IO.userError s!"build library directory {subDir} resolves outside {realDir}")
    out ← walkPkgLibDir pkgDir pkgName? allRootSet requireModule trackedSourceSet?
      subDir realSub subMod out
  return out

private def admitPkgLibTree (pkgDir : System.FilePath) (pkgName? : Option Name)
    (allRootSet : NameSet) (requireModule : Name → Bool) (allowMissingDir : Bool)
    (trackedSourceSet? : Option (Std.HashSet String))
    (acc : NameMap VerifiedMod) : IO (NameMap VerifiedMod) := do
  let libDir := pkgDir / ".lake" / "build" / "lib" / "lean"
  match ← symlinkMetadata? libDir with
  | none =>
    if allowMissingDir then return acc
    throw (IO.userError s!"missing build library directory: {libDir}")
  | some _ =>
    let checkedLib ← ensureNoSymlinkChain pkgDir [".lake", "build", "lib", "lean"] true
    let realPkg ← IO.FS.realPath pkgDir
    let realLib ← IO.FS.realPath checkedLib
    unless realLib == realPkg / ".lake" / "build" / "lib" / "lean" do
      throw (IO.userError s!"build library {checkedLib} resolves outside {pkgDir}")
    walkPkgLibDir pkgDir pkgName? allRootSet requireModule trackedSourceSet?
      checkedLib realLib .anonymous acc

public def admitBuildClosure (ctx : GuardContext) (requiredRoots : Array Name)
    (requireModule : Name → Bool := fun _ => false)
    (includeDeps : Bool := true)
    (includeExternalDeps : Bool := true) : IO AdmittedClosure := do
  let allRootSet : NameSet := ctx.allModules.foldl (fun acc m => acc.insert m) {}
  let mut verified : NameMap VerifiedMod := {}
  if (← symlinkMetadata? ".lake/build/lib/lean").isSome || !requiredRoots.isEmpty then
    let allowMissingRoot := requiredRoots.isEmpty ||
      requiredRoots.all (fun m => isToolchainPrefix m || !allRootSet.contains m)
    verified ← admitPkgLibTree "." none allRootSet requireModule allowMissingRoot none verified
  if includeDeps then
    for dep in ctx.deps do
      if includeExternalDeps || dep.isLocalWorkspace then
        let depRequireModule : Name → Bool :=
          if dep.isLocalWorkspace then (fun _ => true) else (fun _ => false)
        let depTracked? : Option (Std.HashSet String) :=
          if dep.isLocalWorkspace then dep.trackedFiles else none
        if dep.isLocalWorkspace && depTracked?.isNone then
          throw (IO.userError
            s!"local workspace package {dep.dirName} lacks tracked file inventory")
        verified ← admitPkgLibTree dep.pkgDir (some dep.name) allRootSet
          depRequireModule true depTracked? verified
  let coreArtifacts ← admitCoreModules ctx verified
  for root in requiredRoots do
    unless verified.contains root || coreArtifacts.contains root do
      throw (IO.userError s!"required module {root} is absent from admitted build artifacts")
  return { ctx, verified, coreArtifacts }

private def heapModuleName (parts : List String) : Name :=
  parts.foldl (fun acc seg => Name.str acc (String.ofList seg.toList)) .anonymous

public def verifyLoadedEnvAll (admitted : AdmittedClosure) (roots : Array Name)
    (env : Environment) (checkLakeOutputs : Bool := true)
    (requireObj : Name → Bool := fun _ => false)
    (verifiedCache? : Option (IO.Ref NameSet) := none) : IO Unit := do
  let cacheRef ← IO.mkRef ({} : PathCache)
  let cacheRef? := some cacheRef
  unless env.header.modules.size == env.header.moduleData.size do
    throw (IO.userError "loaded environment: module inventory and metadata differ")
  for root in roots do
    unless (env.getModuleIdx? root).isSome do
      throw (IO.userError s!"module {root}: compiled module did not enter the environment")
  for h : i in [:env.header.modules.size] do
    let mod := env.header.modules[i].module
    let data := env.header.moduleData[i]!
    let some parts := moduleComponents? mod
      | throw (IO.userError s!"loaded environment: invalid loaded module name {mod}")
    let alreadyChecked ← match verifiedCache? with
      | some cache => pure ((← cache.get).contains mod)
      | none => pure false
    if let some info := admitted.verified.find? mod then
      unless data.isModule == info.artifacts.companions?.isSome do
        throw (IO.userError s!"module {mod}: loaded module-ness disagrees with admitted artifacts")
      if !alreadyChecked then
        let found ← try findOLean mod catch error =>
          throw (IO.userError s!"module {mod}: Lean finds no compiled file after import: {error}")
        let realLoaded ← try
          ensureContainedLibArtifactCached cacheRef? info.pkgDir parts "olean" found
        catch error =>
          throw (IO.userError s!"module {mod}: loaded artifact {found} is invalid ({error})")
        unless realLoaded == info.artifacts.oleanPath do
          throw (IO.userError s!"module {mod}: loaded artifact {found} differs from verified {info.artifacts.oleanPath}")
        if let some comp := info.artifacts.companions? then
          for kind in companionKinds do
            let sib := found.withExtension kind.ext
            let realSib ← try
              ensureContainedLibArtifactCached cacheRef? info.pkgDir parts kind.ext sib
            catch error =>
              throw (IO.userError s!"module {mod}: companion artifact {sib} is invalid ({error})")
            unless realSib == comp.path kind do
              throw (IO.userError s!"module {mod}: companion artifact {sib} differs from verified {comp.path kind}")
        else if let some (expSig, expIr) := info.artifacts.irPair? then
          let sigSib := found.withExtension CompanionKind.irSig.ext
          let irSib := found.withExtension CompanionKind.ir.ext
          let realSig ← ensureContainedLibArtifactCached cacheRef? info.pkgDir parts CompanionKind.irSig.ext sigSib
          let realIr ← ensureContainedLibArtifactCached cacheRef? info.pkgDir parts CompanionKind.ir.ext irSib
          unless realSig == expSig && realIr == expIr do
            throw (IO.userError s!"module {mod}: IR companion artifact differs from verified paths")
        if checkLakeOutputs then
          discard (verifyLakeOutputsCached cacheRef? info.pkgDir mod parts (requireObj mod))
        if let some cache := verifiedCache? then
          cache.modify (·.insert (heapModuleName parts))
    else
      unless isToolchainPrefix mod && !admitted.ctx.allModules.contains mod do
        throw (IO.userError s!"loaded environment: loaded unverified module {mod}")
      let some coreArt := admitted.coreArtifacts.find? mod
        | throw (IO.userError s!"loaded environment: loaded unadmitted core module {mod}")
      unless data.isModule == coreArt.companions?.isSome do
        throw (IO.userError s!"module {mod}: loaded core module-ness disagrees with admitted artifacts")
      if !alreadyChecked then
        let some oleanParts := moduleFileParts? parts "olean"
          | throw (IO.userError s!"module {mod}: invalid toolchain module path")
        let found ← try findOLean mod catch error =>
          throw (IO.userError s!"module {mod}: Lean finds no toolchain compiled file: {error}")
        let (_, realLoaded) ← try
          ensureContainedRegularCached cacheRef? admitted.ctx.sysrootLib found (some oleanParts)
        catch error =>
          throw (IO.userError s!"module {mod}: toolchain artifact {found} is invalid ({error})")
        unless realLoaded == coreArt.oleanPath do
          throw (IO.userError s!"module {mod}: toolchain artifact {found} differs from admitted {coreArt.oleanPath}")
        if let some comp := coreArt.companions? then
          for kind in companionKinds do
            let some sibParts := moduleFileParts? parts kind.ext
              | throw (IO.userError s!"module {mod}: invalid toolchain companion path")
            let sib := found.withExtension kind.ext
            let (_, realSib) ← try
              ensureContainedRegularCached cacheRef? admitted.ctx.sysrootLib sib (some sibParts)
            catch error =>
              throw (IO.userError s!"module {mod}: toolchain companion artifact {sib} is invalid ({error})")
            unless realSib == comp.path kind do
              throw (IO.userError s!"module {mod}: toolchain companion artifact {sib} differs from admitted {comp.path kind}")
        if let some cache := verifiedCache? then
          cache.modify (·.insert (heapModuleName parts))

public def verifyLoadedEnv (admitted : AdmittedClosure) (root : Name) (env : Environment)
    (checkLakeOutputs : Bool := true) (requireObj : Name → Bool := fun _ => false)
    (verifiedCache? : Option (IO.Ref NameSet) := none) : IO Unit :=
  verifyLoadedEnvAll admitted #[root] env checkLakeOutputs requireObj verifiedCache?

public def admitClosure (allModules : Array Name) (module : Name) (requireClean : Bool := true)
    (expectedPkgName? : Option String := none) : IO AdmittedClosure := do
  let ctx ← newGuardContext allModules requireClean expectedPkgName?
  let verified ← verifyClosure ctx module
  let coreArtifacts ← admitCoreModules ctx verified
  return { ctx, verified, coreArtifacts }

public def flushOLeanCache (library : System.FilePath) : IO Unit := do
  let original ← searchPathRef.get
  try
    searchPathRef.set [library]
    let _ ← findOLean `Init
    searchPathRef.set [library, library]
    let _ ← findOLean `Init
  finally
    searchPathRef.set original

public def importAdmitted (admitted : AdmittedClosure) (imports : Array Import)
    (opts : Options := {}) (leakEnv : Bool := false) (loadExts : Bool := false)
    (checkLakeOutputs : Bool := true) (requireObj : Name → Bool := fun _ => false) :
    IO Environment := do
  let arts := admitted.importArtifactsMap
  let origSearchPath ← searchPathRef.get
  let env ← try
    searchPathRef.set []
    importModules imports opts (leakEnv := leakEnv) (loadExts := loadExts) (arts := arts)
  finally
    searchPathRef.set origSearchPath
  verifyLoadedEnvAll admitted (imports.map (·.module)) env checkLakeOutputs requireObj
  return env

public unsafe def withAdmittedImportModules {α : Type} (admitted : AdmittedClosure)
    (imports : Array Import) (opts : Options) (action : Environment → IO α)
    (checkLakeOutputs : Bool := true) (requireObj : Name → Bool := fun _ => false)
    (verifiedCache? : Option (IO.Ref NameSet) := none) : IO α := do
  let arts := admitted.importArtifactsMap
  let origSearchPath ← searchPathRef.get
  let env ← try
    searchPathRef.set []
    importModules (loadExts := false) imports opts (arts := arts)
  finally
    searchPathRef.set origSearchPath
  try
    verifyLoadedEnvAll admitted (imports.map (·.module)) env checkLakeOutputs requireObj verifiedCache?
    action env
  finally
    flushOLeanCache admitted.ctx.sysrootLib
    env.freeRegions

public def readVerifiedImports (admitted : AdmittedClosure) (mod : Name) : IO (Array Import) := do
  let some info := admitted.verified.find? mod
    | throw (IO.userError s!"module {mod}: not in admitted artifact inventory")
  let fnames := info.artifacts.importArtifacts.oleanParts (inServer := true)
  let parts ← readModuleDataParts fnames
  let some first := parts[0]?
    | throw (IO.userError s!"module {mod}: readModuleDataParts returned no parts")
  unless first.1.isModule == info.artifacts.companions?.isSome do
    throw (IO.userError s!"module {mod}: olean header module-ness disagrees with companion set")
  let some last := parts.back?
    | throw (IO.userError s!"module {mod}: missing private module part")
  return last.1.imports

private theorem selfCheck_moduleComponents_rejects_traversal :
    moduleComponents? (Name.str `Acorn "..") = none ∧
    moduleComponents? (Name.str `Acorn ".") = none ∧
    moduleComponents? (Name.str `Acorn "a/b") = none ∧
    moduleComponents? (Name.str `Acorn "a:b") = none ∧
    moduleComponents? (Name.num `Acorn 1) = none ∧
    moduleComponents? `Acorn.State = some ["Acorn", "State"] := by
  decide

private theorem selfCheck_cleanSegments_rejects_escapes :
    (cleanSegments "../outside" false).isOk = false ∧
    (cleanSegments "a/../b" false).isOk = false ∧
    (cleanSegments "/abs" false).isOk = false ∧
    (cleanSegments "rel" true).isOk = false ∧
    (cleanSegments "a\\b" false).isOk = false ∧
    (cleanSegments "a/b" false).toOption = some ["a", "b"] := by
  decide

private theorem selfCheck_safeComponent_and_hex40 :
    isSafeComponent "" = false ∧
    isSafeComponent "." = false ∧
    isSafeComponent ".." = false ∧
    isSafeComponent "a/b" = false ∧
    isSafeComponent "acorn-contracts" = true ∧
    isHex40 "abc" = false ∧
    isHex40 "ABCDEF0123456789abcdef0123456789abcdef01" = false ∧
    isHex40 "0123456789abcdef0123456789abcdef01234567" = true := by
  decide

private theorem selfCheck_companions_fail_closed :
    (CompanionArtifacts.ofPairsExcept "M" #[
      (.oleanServer, "M.olean.server"),
      (.irSig, "M.ir.sig"),
      (.ir, "M.ir")]).isOk = false ∧
    (CompanionArtifacts.ofPairsExcept "M" #[
      (.oleanServer, "M.olean.server"),
      (.oleanPrivate, "M.olean.private"),
      (.irSig, "M.ir.sig")]).isOk = false ∧
    (CompanionArtifacts.ofPairsExcept "M" #[
      (.oleanServer, "M.olean.server"),
      (.oleanServer, "M.olean.server"),
      (.oleanPrivate, "M.olean.private"),
      (.irSig, "M.ir.sig"),
      (.ir, "M.ir")]).isOk = false ∧
    (CompanionArtifacts.ofPairsExcept "M" #[
      (.oleanServer, "M.olean.server"),
      (.oleanPrivate, "M.olean.private"),
      (.irSig, "M.ir.sig"),
      (.ir, "M.ir")]).isOk = true := by
  decide

private theorem selfCheck_parseManifestPkgName :
    (parseManifestPkgName "").isOk = false ∧
    (parseManifestPkgName "..").isOk = false ∧
    (parseManifestPkgName "acorn").toOption = some `acorn ∧
    (parseManifestPkgName "«acorn-contracts»").toOption = some `«acorn-contracts» :=
  ⟨by decide, by decide, rfl, rfl⟩

private theorem selfCheck_validateManifestLayout :
    let validSha := "0123456789abcdef0123456789abcdef01234567"
    let gitEntry (name : String) (rev : String := validSha) (subDirIsNull : Bool := true) :
        RawManifestEntry :=
      { rawName := name, entryType := "git", rev? := some rev,
        configFile := "lakefile.toml", manifestFile := "lake-manifest.json", subDirIsNull }
    let pathEntry (name dir : String) (copy? : Option Bool := some false)
        (subDirIsNull : Bool := true) (rev? : Option String := none) : RawManifestEntry :=
      { rawName := name, entryType := "path", rev?, dir? := some dir, copy?,
        configFile := "lakefile.toml", manifestFile := "lake-manifest.json", subDirIsNull }
    (validateManifestLayout "1.3.0" "acorn" ".lake/packages" ".lake" []).isOk = false ∧
    (validateManifestLayout "1.3.0" "acorn" ".lake/packages" ".lake"
      [pathEntry "dep" "../packages/dep"]).isOk = false ∧
    (validateManifestLayout "1.3.0" "acorn" ".lake/packages" ".lake"
      [gitEntry "dep" "not-a-sha"]).isOk = false ∧
    (validateManifestLayout "1.3.0" "acorn" ".lake/packages" ".lake"
      [gitEntry "dep" validSha false]).isOk = false ∧
    (validateManifestLayout "1.3.0" "acorn" "custom/packages" ".lake"
      [gitEntry "dep"]).isOk = false ∧
    (validateManifestLayout "1.3.0" "acorn" ".lake/packages" "custom-lake"
      [gitEntry "dep"]).isOk = false ∧
    (validateManifestLayout "1.3.0" "acorn" ".lake/packages" ".lake"
      [gitEntry "dep", gitEntry "«dep»"]).isOk = false ∧
    (validateManifestLayout "1.3.0" "other-pkg" ".lake/packages" ".lake"
      [gitEntry "«lean-intent»"]).isOk = true ∧
    (validateManifestLayout "1.3.0" "acorn" ".lake/packages" ".lake" [
      gitEntry "«lean-intent»",
      pathEntry "«acorn-contracts-exec»" "../packages/acorn-contracts-exec" (some false),
      pathEntry "«acorn-contracts-verif»" "../packages/acorn-contracts-verif" none,
      pathEntry "«acorn-worlds»" "../packages/acorn-worlds" (some false),
      pathEntry "«acorn-primitives»" "../packages/acorn-primitives" (some false)]).isOk = true ∧
    (validateManifestLayout "1.3.0" "acorn" ".lake/packages" ".lake"
      [pathEntry "«acorn-contracts-exec»" "../outside/acorn-contracts-exec"]).isOk = false ∧
    (validateManifestLayout "1.3.0" "acorn" ".lake/packages" ".lake"
      [pathEntry "«acorn-contracts-exec»" "/tmp/packages/acorn-contracts-exec"]).isOk = false ∧
    (validateManifestLayout "1.3.0" "acorn" ".lake/packages" ".lake"
      [pathEntry "«acorn-contracts-exec»" "../../packages/acorn-contracts-exec"]).isOk = false ∧
    (validateManifestLayout "1.3.0" "acorn" ".lake/packages" ".lake"
      [pathEntry "«acorn-contracts-exec»" "../packages/../packages/acorn-contracts-exec"]).isOk = false ∧
    (validateManifestLayout "1.3.0" "acorn" ".lake/packages" ".lake"
      [pathEntry "«acorn-contracts-exec»" "../packages/./acorn-contracts-exec"]).isOk = false ∧
    (validateManifestLayout "1.3.0" "acorn" ".lake/packages" ".lake"
      [pathEntry "«acorn-contracts-exec»" "../packages/acorn-contracts-exec/"]).isOk = false ∧
    (validateManifestLayout "1.3.0" "acorn" ".lake/packages" ".lake"
      [pathEntry "«acorn-contracts-exec»" "../packages/acorn-worlds"]).isOk = false ∧
    (validateManifestLayout "1.3.0" "acorn" ".lake/packages" ".lake"
      [pathEntry "«acorn-contracts-exec»" "../packages/acorn-contracts-exec" (some true)]).isOk = false ∧
    (validateManifestLayout "1.3.0" "acorn" ".lake/packages" ".lake"
      [pathEntry "«acorn-contracts-exec»" "../packages/acorn-contracts-exec" (some false) false]).isOk = false ∧
    (validateManifestLayout "1.3.0" "acorn" ".lake/packages" ".lake"
      [pathEntry "«acorn-contracts-exec»" "../packages/acorn-contracts-exec" (some false) true (some validSha)]).isOk = false ∧
    (validateManifestLayout "1.3.0" "acorn" ".lake/packages" ".lake"
      [{ rawName := "«acorn-contracts-exec»", entryType := "path", dir? := none,
         configFile := "lakefile.toml", manifestFile := "lake-manifest.json", subDirIsNull := true }]).isOk = false ∧
    (validateManifestLayout "1.3.0" "acorn" ".lake/packages" ".lake"
      [{ rawName := "«acorn-contracts-exec»", entryType := "path",
         dir? := some "../packages/acorn-contracts-exec", copy? := some false,
         configFile := "other.lean", manifestFile := "lake-manifest.json", subDirIsNull := true }]).isOk = false ∧
    (validateManifestLayout "1.3.0" "acorn" ".lake/packages" ".lake"
      [{ rawName := "«acorn-contracts-exec»", entryType := "path",
         dir? := some "../packages/acorn-contracts-exec", copy? := some false,
         configFile := "lakefile.lean", manifestFile := "lake-manifest.json", subDirIsNull := true }]).isOk = false ∧
    (validateManifestLayout "1.3.0" "acorn" ".lake/packages" ".lake"
      [{ rawName := "«acorn-contracts-exec»", entryType := "path",
         dir? := some "../packages/acorn-contracts-exec", copy? := some false,
         configFile := "lakefile.toml", manifestFile := "other-manifest.json", subDirIsNull := true }]).isOk = false ∧
    (validateManifestLayout "1.3.0" "acorn" ".lake/packages" ".lake"
      [gitEntry "«acorn-contracts-exec»",
       pathEntry "acorn-contracts-exec" "../packages/acorn-contracts-exec"]).isOk = false ∧
    (validateManifestLayout "1.3.0" "acorn" ".lake/packages" ".lake"
      [pathEntry "mathlib" "../packages/mathlib"]).isOk = false ∧
    (DepSource.git validSha).isLocalWorkspace = false ∧
    (DepSource.localPath "../packages/acorn-contracts-exec").isLocalWorkspace = true := by
  decide

private theorem selfCheck_proofOnly_packages_and_modules :
    isProofOnlyPackage `«lean-intent» = true ∧
    isProofOnlyPackage `mathlib = true ∧
    isProofOnlyPackage `regula = true ∧
    isProofOnlyPackage `aesop = true ∧
    isProofOnlyPackage `batteries = true ∧
    isProofOnlyPackage `Qq = true ∧
    isProofOnlyPackage `qq = true ∧
    isProofOnlyPackage `plausible = true ∧
    isProofOnlyPackage `LeanSearchClient = true ∧
    isProofOnlyPackage `leansearchclient = true ∧
    isProofOnlyPackage `importGraph = true ∧
    isProofOnlyPackage `importgraph = true ∧
    isProofOnlyPackage `proofwidgets = true ∧
    isProofOnlyPackage `Cli = true ∧
    isProofOnlyPackage `cli = true ∧
    isProofOnlyPackage `«acorn-contracts-verif» = true ∧
    isProofOnlyPackage `acorn_contracts_verif = true ∧
    isProofOnlyPackage `AcornContractsVerif = true ∧
    isProofOnlyPackage `«acorn-primitives» = false ∧
    isProofOnlyPackage `«acorn-contracts-exec» = false ∧
    isProofOnlyModule `LeanIntent.Confirmation = true ∧
    isProofOnlyModule `Mathlib.Data.Nat.Basic = true ∧
    isProofOnlyModule `Regula.Contract = true ∧
    isProofOnlyModule `Aesop.Frontend.Tactic = true ∧
    isProofOnlyModule `Batteries.Data.List.Basic = true ∧
    isProofOnlyModule `Qq.Macro = true ∧
    isProofOnlyModule `Plausible.Testable = true ∧
    isProofOnlyModule `LeanSearchClient.Basic = true ∧
    isProofOnlyModule `ImportGraph.RequiredModules = true ∧
    isProofOnlyModule `ProofWidgets.Component.Basic = true ∧
    isProofOnlyModule `Cli.Basic = true ∧
    isProofOnlyModule `AcornVerif.Kernel = true ∧
    isProofOnlyModule `AcornRung1Archive.CurrentMultiStep = true ∧
    isProofOnlyModule `Lean.Data.Json = true ∧
    isProofOnlyModule `Lake.CLI.Main = true ∧
    isProofOnlyModule `AcornContractsVerif.Kernel = true ∧
    isProofOnlyModule `AcornContracts.Kernel = false ∧
    execPackageImportAllowed (some `mathlib) `Init.Prelude = false ∧
    execPackageImportAllowed (some `batteries) `Batteries.Data.List.Basic = false ∧
    execPackageImportAllowed (some `«acorn-contracts-verif») `AcornContracts.Kernel = false ∧
    execPackageImportAllowed (some `«acorn-contracts-exec») `AcornContracts.Kernel = true ∧
    execPackageImportAllowed (some `«acorn-primitives») `AcornPrimitives.SwiftTd = true ∧
    execPackageImportAllowed none `Init.Prelude = true ∧
    execPackageImportAllowed none `Std.Sync.Mutex = true ∧
    execPackageImportAllowed none `Acorn.State = true ∧
    execPackageImportAllowed none `AcornRung1Archive.CurrentMultiStep = false := by
  decide

@[expose] public def AdmittedManifestEntry {α : Type}
    (validateLocalPath : String → String → Except String α)
    (entry : RawManifestEntry) (spec : LockedPackageSpec) (localOpt : Option α) : Prop :=
  let dirName := unescapePkgName entry.rawName
  isSafeComponent dirName = true ∧
  isSafeComponent entry.configFile = true ∧
  isSafeComponent entry.manifestFile = true ∧
  entry.subDirIsNull = true ∧
  spec.rawName = entry.rawName ∧
  spec.dirName = dirName ∧
  spec.configFile = entry.configFile ∧
  spec.manifestFile = entry.manifestFile ∧
  ((entry.entryType = "git" ∧
      entry.dir? = none ∧
      entry.copy? = none ∧
      localOpt = none ∧
      ∃ rev, entry.rev? = some rev ∧ isHex40 rev = true ∧ spec.source = .git rev) ∨
   (entry.entryType = "path" ∧
      entry.rev? = none ∧
      entry.configFile = "lakefile.toml" ∧
      entry.manifestFile = "lake-manifest.json" ∧
      entry.copy? ≠ some true ∧
      ∃ relDir localVal,
        entry.dir? = some relDir ∧
        validateLocalPath dirName relDir = .ok localVal ∧
        spec.source = .localPath relDir ∧
        localOpt = some localVal))

public inductive AdmittedManifestEntries {α : Type}
    (validateLocalPath : String → String → Except String α) :
    List RawManifestEntry → List (LockedPackageSpec × Option α) → Prop where
  | nil : AdmittedManifestEntries validateLocalPath [] []
  | cons {entry : RawManifestEntry} {pair : LockedPackageSpec × Option α}
      {rest : List RawManifestEntry} {tail : List (LockedPackageSpec × Option α)} :
      AdmittedManifestEntry validateLocalPath entry pair.1 pair.2 →
      AdmittedManifestEntries validateLocalPath rest tail →
      AdmittedManifestEntries validateLocalPath (entry :: rest) (pair :: tail)

public theorem AdmittedManifestEntries.forall_mem_left {α : Type}
    {validateLocalPath : String → String → Except String α}
    {rawEntries : List RawManifestEntry} {pairs : List (LockedPackageSpec × Option α)}
    (h : AdmittedManifestEntries validateLocalPath rawEntries pairs) :
    ∀ entry ∈ rawEntries, ∃ pair ∈ pairs,
      AdmittedManifestEntry validateLocalPath entry pair.1 pair.2 := by
  induction h with
  | nil =>
    intro _ hm
    cases hm
  | @cons entry pair rest tail hAdmit _ ih =>
    intro e he
    rcases List.mem_cons.mp he with rfl | heRest
    · exact ⟨pair, List.mem_cons_self, hAdmit⟩
    · rcases ih e heRest with ⟨p, hpMem, hpAdmit⟩
      exact ⟨p, List.mem_cons_of_mem pair hpMem, hpAdmit⟩

public theorem AdmittedManifestEntries.forall_mem_right {α : Type}
    {validateLocalPath : String → String → Except String α}
    {rawEntries : List RawManifestEntry} {pairs : List (LockedPackageSpec × Option α)}
    (h : AdmittedManifestEntries validateLocalPath rawEntries pairs) :
    ∀ pair ∈ pairs, ∃ entry ∈ rawEntries,
      AdmittedManifestEntry validateLocalPath entry pair.1 pair.2 := by
  induction h with
  | nil =>
    intro _ hm
    cases hm
  | @cons entry pair rest tail hAdmit _ ih =>
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hpRest
    · exact ⟨entry, List.mem_cons_self, hAdmit⟩
    · rcases ih p hpRest with ⟨e, heMem, heAdmit⟩
      exact ⟨e, List.mem_cons_of_mem entry heMem, heAdmit⟩

public theorem validateLocalWorkspaceDir_iff (dirName relDir checkedRel : String) :
    validateLocalWorkspaceDir dirName relDir = .ok checkedRel ↔
      ∃ wp,
        AcornModuleInventory.localWorkspacePackageByDir? dirName = some wp ∧
        relDir = wp.relFromLean ∧
        checkedRel = wp.relFromLean := by
  unfold validateLocalWorkspaceDir
  constructor
  · intro h
    cases hwp : AcornModuleInventory.localWorkspacePackageByDir? dirName with
    | none => simp [hwp] at h
    | some wp =>
      simp only [hwp] at h
      by_cases hrel : (relDir == wp.relFromLean) = true
      · simp only [hrel, ↓reduceIte, Except.ok.injEq] at h
        exact ⟨wp, rfl, beq_iff_eq.mp hrel, h.symm⟩
      · simp [hrel] at h
  · rintro ⟨wp, hwp, hrel, hchk⟩
    simp [hwp, hrel, hchk]

public theorem validateManifestEntry_iff {α : Type}
    (validateLocalPath : String → String → Except String α)
    (entry : RawManifestEntry) (spec : LockedPackageSpec) (localOpt : Option α) :
    validateManifestEntry validateLocalPath entry = .ok (spec, localOpt) ↔
      AdmittedManifestEntry validateLocalPath entry spec localOpt := by
  unfold validateManifestEntry AdmittedManifestEntry
  constructor
  · intro h
    by_cases hdir : isSafeComponent (unescapePkgName entry.rawName) = true
    · by_cases hcfg : (isSafeComponent entry.configFile && isSafeComponent entry.manifestFile) = true
      · by_cases hsub : entry.subDirIsNull = true
        · have hcfg' : isSafeComponent entry.configFile = true ∧ isSafeComponent entry.manifestFile = true :=
            Bool.and_eq_true_iff.mp hcfg
          simp only [hdir, hcfg, hsub, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
          by_cases hgit : (entry.entryType == "git") = true
          · simp only [hgit, ↓reduceIte] at h
            by_cases hgp : (entry.dir?.isNone && entry.copy?.isNone) = true
            · have hgp' := Bool.and_eq_true_iff.mp hgp
              have hdirNone : entry.dir? = none := Option.isNone_iff_eq_none.mp hgp'.1
              have hcopyNone : entry.copy? = none := Option.isNone_iff_eq_none.mp hgp'.2
              simp only [hgp, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
              cases hrev : entry.rev? with
              | none => simp [hrev] at h
              | some rev =>
                simp only [hrev] at h
                by_cases hhex : isHex40 rev = true
                · simp only [hhex, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                    Except.ok.injEq, Prod.mk.injEq] at h
                  rcases h with ⟨hspec, hloc⟩
                  cases hspec
                  exact ⟨hdir, hcfg'.1, hcfg'.2, hsub, rfl, rfl, rfl, rfl,
                    Or.inl ⟨beq_iff_eq.mp hgit, hdirNone, hcopyNone, hloc.symm, rev, rfl, hhex, rfl⟩⟩
                · simp [hhex] at h
            · simp [hgp] at h
          · simp only [hgit, Bool.false_eq_true, ↓reduceIte] at h
            by_cases hpath : (entry.entryType == "path") = true
            · simp only [hpath, ↓reduceIte] at h
              by_cases hrevNone : entry.rev?.isNone = true
              · by_cases hcf : (entry.configFile != "lakefile.toml") = true
                · simp [hrevNone, hcf] at h
                · by_cases hmf : (entry.manifestFile != "lake-manifest.json") = true
                  · simp [hrevNone, hcf, hmf] at h
                  · by_cases hcp : (entry.copy? == some true) = true
                    · simp [hrevNone, hcf, hmf, hcp] at h
                    · simp only [hrevNone, hcf, hmf, hcp, Bool.not_true, Bool.false_eq_true,
                        ↓reduceIte] at h
                      cases hdirVal : entry.dir? with
                      | none => simp [hdirVal] at h
                      | some relDir =>
                        simp only [hdirVal] at h
                        cases hval : validateLocalPath (unescapePkgName entry.rawName) relDir with
                        | error err => simp [hval] at h
                        | ok localVal =>
                          simp only [hval, Except.ok.injEq, Prod.mk.injEq] at h
                          rcases h with ⟨hspec, hloc⟩
                          cases hspec
                          have hcfEq : entry.configFile = "lakefile.toml" := by
                            cases heq : (entry.configFile == "lakefile.toml") with
                            | true => exact beq_iff_eq.mp heq
                            | false => simp [bne, heq] at hcf
                          have hmfEq : entry.manifestFile = "lake-manifest.json" := by
                            cases heq : (entry.manifestFile == "lake-manifest.json") with
                            | true => exact beq_iff_eq.mp heq
                            | false => simp [bne, heq] at hmf
                          have hcpNe : entry.copy? ≠ some true := by
                            intro hEq
                            simp [hEq] at hcp
                          exact ⟨hdir, hcfg'.1, hcfg'.2, hsub, rfl, rfl, rfl, rfl,
                            Or.inr ⟨beq_iff_eq.mp hpath, Option.isNone_iff_eq_none.mp hrevNone,
                              hcfEq, hmfEq, hcpNe, relDir, localVal, rfl, hval, rfl, hloc.symm⟩⟩
              · simp [hrevNone] at h
            · simp [hpath] at h
        · simp [hdir, hcfg, hsub] at h
      · simp [hdir, hcfg] at h
    · simp [hdir] at h
  · rintro ⟨hdir, hcfg, hman, hsub, hraw, hdn, hcf, hmf, hkind⟩
    cases spec with
    | mk sRaw sDir sSrc sCfg sMan =>
      simp only at hraw hdn hcf hmf
      rcases hkind with
        ⟨hgit, hdirNone, hcopyNone, hloc, rev, hrev, hhex, hsrc⟩ |
        ⟨hpath, hrevNone, hcfEq, hmfEq, hcpNe, relDir, localVal, hdirSome, hval, hsrc, hloc⟩
      · simp only at hsrc
        subst hraw hdn hcf hmf hsrc hloc
        simp [hdir, hcfg, hman, hsub, hgit, hdirNone, hcopyNone, hrev, hhex]
      · simp only at hsrc
        subst hraw hdn hcf hmf hsrc hloc
        have hcpFalse : (entry.copy? == some true) = false := by
          cases hc : entry.copy? with
          | none => rfl
          | some b =>
            cases b with
            | false => rfl
            | true => exact False.elim (hcpNe hc)
        simp only [hdir, hcfg, hman, hsub, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        simp [hpath, hrevNone, hcfEq, hmfEq, hcpFalse, hdirSome, hval]

private theorem validateManifestEntriesLoop_ok {α : Type}
    (validateLocalPath : String → String → Except String α)
    (rawEntries : List RawManifestEntry) :
    ∀ (seenDirs : List String) (acc pairs : List (LockedPackageSpec × Option α)),
      validateManifestEntriesLoop validateLocalPath seenDirs acc rawEntries = .ok pairs →
      ∃ tail,
        pairs = acc.reverse ++ tail ∧
        AdmittedManifestEntries validateLocalPath rawEntries tail ∧
        (rawEntries.map (fun e => unescapePkgName e.rawName)).Nodup ∧
        ∀ entry ∈ rawEntries, unescapePkgName entry.rawName ∉ seenDirs := by
  induction rawEntries with
  | nil =>
    intro seenDirs acc pairs h
    simp only [validateManifestEntriesLoop, Except.ok.injEq] at h
    exact ⟨[], by simpa using h.symm, AdmittedManifestEntries.nil, List.nodup_nil,
      by intro _ hm; cases hm⟩
  | cons entry rest ih =>
    intro seenDirs acc pairs h
    unfold validateManifestEntriesLoop at h
    cases hv : validateManifestEntry validateLocalPath entry with
    | error err => simp [hv] at h
    | ok validated =>
      rw [hv] at h
      dsimp only at h
      have hAdmit : AdmittedManifestEntry validateLocalPath entry validated.1 validated.2 :=
        (validateManifestEntry_iff validateLocalPath entry validated.1 validated.2).mp hv
      have hDir : validated.1.dirName = unescapePkgName entry.rawName := hAdmit.2.2.2.2.2.1
      cases hSeen : seenDirs.contains validated.1.dirName with
      | true =>
        rw [hSeen] at h
        simp at h
      | false =>
        rw [hSeen] at h
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        rcases ih (validated.1.dirName :: seenDirs) (validated :: acc) pairs h with
          ⟨tail', hPairs, hForall, hNodupRest, hDisjRest⟩
        refine ⟨validated :: tail', ?_, AdmittedManifestEntries.cons hAdmit hForall, ?_, ?_⟩
        · simpa [List.reverse_cons, List.append_assoc] using hPairs
        · rw [List.map_cons, List.nodup_cons]
          refine ⟨?_, hNodupRest⟩
          intro hMem
          rcases List.mem_map.mp hMem with ⟨e, heRest, heEq⟩
          have hNotIn := hDisjRest e heRest
          apply hNotIn
          rw [heEq, ← hDir]
          exact List.mem_cons_self
        · intro e he
          rcases List.mem_cons.mp he with rfl | heRest
          · intro hIn
            have hCont : seenDirs.contains validated.1.dirName = true := by
              rw [hDir]
              exact List.contains_iff_mem.mpr hIn
            rw [hSeen] at hCont
            cases hCont
          · intro hIn
            exact hDisjRest e heRest (List.mem_cons_of_mem validated.1.dirName hIn)

private theorem validateManifestEntriesLoop_of_spec {α : Type}
    (validateLocalPath : String → String → Except String α)
    {rawEntries : List RawManifestEntry} {tail : List (LockedPackageSpec × Option α)}
    (hForall : AdmittedManifestEntries validateLocalPath rawEntries tail) :
    ∀ (seenDirs : List String) (acc : List (LockedPackageSpec × Option α)),
      (rawEntries.map (fun e => unescapePkgName e.rawName)).Nodup →
      (∀ entry ∈ rawEntries, unescapePkgName entry.rawName ∉ seenDirs) →
      validateManifestEntriesLoop validateLocalPath seenDirs acc rawEntries = .ok (acc.reverse ++ tail) := by
  induction hForall with
  | nil =>
    intro seenDirs acc _ _
    simp [validateManifestEntriesLoop]
  | @cons entry pair rest tail' hAdmit hRest ih =>
    intro seenDirs acc hNodup hDisj
    rw [List.map_cons, List.nodup_cons] at hNodup
    rcases hNodup with ⟨hNotMemRest, hNodupRest⟩
    have hv : validateManifestEntry validateLocalPath entry = .ok pair :=
      (validateManifestEntry_iff validateLocalPath entry pair.1 pair.2).mpr hAdmit
    have hDir : pair.1.dirName = unescapePkgName entry.rawName := hAdmit.2.2.2.2.2.1
    have hNotSeen : seenDirs.contains pair.1.dirName = false := by
      cases hc : seenDirs.contains pair.1.dirName with
      | false => rfl
      | true =>
        have hIn : pair.1.dirName ∈ seenDirs := List.contains_iff_mem.mp hc
        rw [hDir] at hIn
        exact False.elim (hDisj entry List.mem_cons_self hIn)
    have hDisjRest : ∀ e ∈ rest, unescapePkgName e.rawName ∉ pair.1.dirName :: seenDirs := by
      intro e he hIn
      rcases List.mem_cons.mp hIn with hEq | hInSeen
      · rw [hDir] at hEq
        exact hNotMemRest (List.mem_map.mpr ⟨e, he, hEq⟩)
      · exact hDisj e (List.mem_cons_of_mem entry he) hInSeen
    have hStep := ih (pair.1.dirName :: seenDirs) (pair :: acc) hNodupRest hDisjRest
    unfold validateManifestEntriesLoop
    rw [hv]
    dsimp only
    rw [hNotSeen]
    simpa [List.reverse_cons, List.append_assoc] using hStep

public theorem validateManifestEntries_iff {α : Type}
    (validateLocalPath : String → String → Except String α)
    (rawEntries : List RawManifestEntry)
    (pairs : List (LockedPackageSpec × Option α)) :
    validateManifestEntries validateLocalPath rawEntries = .ok pairs ↔
      AdmittedManifestEntries validateLocalPath rawEntries pairs ∧
      (rawEntries.map (fun e => unescapePkgName e.rawName)).Nodup := by
  unfold validateManifestEntries
  constructor
  · intro h
    rcases validateManifestEntriesLoop_ok validateLocalPath rawEntries [] [] pairs h with
      ⟨tail, hPairs, hForall, hNodup, _⟩
    simp only [List.reverse_nil, List.nil_append] at hPairs
    subst hPairs
    exact ⟨hForall, hNodup⟩
  · rintro ⟨hForall, hNodup⟩
    have h := validateManifestEntriesLoop_of_spec validateLocalPath hForall [] [] hNodup
      (by intro _ _ hm; cases hm)
    simpa using h

public theorem validateManifestEntries_map_dirName {α : Type}
    (validateLocalPath : String → String → Except String α)
    {rawEntries : List RawManifestEntry}
    {pairs : List (LockedPackageSpec × Option α)}
    (hForall : AdmittedManifestEntries validateLocalPath rawEntries pairs) :
    pairs.map (fun p => p.1.dirName) = rawEntries.map (fun e => unescapePkgName e.rawName) := by
  induction hForall with
  | nil => rfl
  | cons hAdmit _ ih =>
    simp [hAdmit.2.2.2.2.2.1, ih]

public theorem validateManifestLayout_ok_invariants
    (version rawPkgName packagesDir lakeDir : String)
    (rawEntries : List RawManifestEntry) (specs : List LockedPackageSpec) :
    validateManifestLayout version rawPkgName packagesDir lakeDir rawEntries = .ok specs →
      version = "1.3.0" ∧
      packagesDir = ".lake/packages" ∧
      lakeDir = ".lake" ∧
      isSafeComponent (unescapePkgName rawPkgName) = true ∧
      rawEntries ≠ [] ∧
      (rawEntries.map (fun e => unescapePkgName e.rawName)).Nodup ∧
      (specs.map (·.dirName)).Nodup ∧
      (∀ entry ∈ rawEntries,
        isSafeComponent (unescapePkgName entry.rawName) = true ∧
        isSafeComponent entry.configFile = true ∧
        isSafeComponent entry.manifestFile = true ∧
        entry.subDirIsNull = true ∧
        ((entry.entryType = "git" ∧
            entry.dir? = none ∧
            entry.copy? = none ∧
            ∃ rev, entry.rev? = some rev ∧ isHex40 rev = true) ∨
         (entry.entryType = "path" ∧
            entry.rev? = none ∧
            entry.configFile = "lakefile.toml" ∧
            entry.manifestFile = "lake-manifest.json" ∧
            entry.copy? ≠ some true ∧
            ∃ relDir wp,
              entry.dir? = some relDir ∧
              AcornModuleInventory.localWorkspacePackageByDir?
                (unescapePkgName entry.rawName) = some wp ∧
              relDir = wp.relFromLean))) ∧
      (∀ spec ∈ specs,
        isSafeComponent spec.dirName = true ∧
        isSafeComponent spec.configFile = true ∧
        isSafeComponent spec.manifestFile = true ∧
        ((∃ rev, spec.source = .git rev ∧ isHex40 rev = true) ∨
         (∃ relDir wp,
            spec.source = .localPath relDir ∧
            spec.configFile = "lakefile.toml" ∧
            spec.manifestFile = "lake-manifest.json" ∧
            AcornModuleInventory.localWorkspacePackageByDir? spec.dirName = some wp ∧
            relDir = wp.relFromLean))) := by
  unfold validateManifestLayout
  intro h
  by_cases hhdr : (version == "1.3.0" && packagesDir == ".lake/packages" && lakeDir == ".lake") = true
  · simp only [hhdr, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    have hhdr1 := Bool.and_eq_true_iff.mp hhdr
    have hhdr2 := Bool.and_eq_true_iff.mp hhdr1.1
    cases hpkg : parseManifestPkgName rawPkgName with
    | error err => simp [hpkg] at h
    | ok pkgName =>
      simp only [hpkg] at h
      have hPkgSafe : isSafeComponent (unescapePkgName rawPkgName) = true := by
        unfold parseManifestPkgName at hpkg
        by_cases hs : isSafeComponent (unescapePkgName rawPkgName) = true
        · exact hs
        · simp [hs] at hpkg
      by_cases hemp : rawEntries.isEmpty = true
      · simp [hemp] at h
      · simp only [hemp, Bool.false_eq_true, ↓reduceIte] at h
        have hNonEmpty : rawEntries ≠ [] := by
          intro hNil
          simp [hNil] at hemp
        cases hEnt : validateManifestEntries validateLocalWorkspaceDir rawEntries with
        | error err => simp [hEnt] at h
        | ok pairs =>
          simp only [hEnt, Except.ok.injEq] at h
          rcases (validateManifestEntries_iff validateLocalWorkspaceDir rawEntries pairs).mp hEnt with
            ⟨hForall, hNodup⟩
          have hMapDir := validateManifestEntries_map_dirName validateLocalWorkspaceDir hForall
          have hSpecsDir : specs.map (·.dirName) = rawEntries.map (fun e => unescapePkgName e.rawName) := by
            rw [← h, List.map_map]
            exact hMapDir
          refine ⟨beq_iff_eq.mp hhdr2.1, beq_iff_eq.mp hhdr2.2, beq_iff_eq.mp hhdr1.2,
            hPkgSafe, hNonEmpty, hNodup, by rw [hSpecsDir]; exact hNodup, ?_, ?_⟩
          · intro entry hMem
            rcases hForall.forall_mem_left entry hMem with ⟨pair, _, hAdmit⟩
            rcases hAdmit with ⟨hDirS, hCfgS, hManS, hSub, _, _, _, _, hKind⟩
            refine ⟨hDirS, hCfgS, hManS, hSub, ?_⟩
            rcases hKind with
              ⟨hGit, hDirN, hCopyN, _, rev, hRev, hHex, _⟩ |
              ⟨hPath, hRevN, hCfgEq, hManEq, hCopyNe, relDir, checkedRel, hDirS', hVal, _, _⟩
            · exact Or.inl ⟨hGit, hDirN, hCopyN, rev, hRev, hHex⟩
            · rcases (validateLocalWorkspaceDir_iff _ _ _).mp hVal with ⟨wp, hWp, hRel, _⟩
              exact Or.inr ⟨hPath, hRevN, hCfgEq, hManEq, hCopyNe, relDir, wp, hDirS', hWp, hRel⟩
          · intro spec hMem
            rw [← h] at hMem
            rcases List.mem_map.mp hMem with ⟨pair, hPairMem, rfl⟩
            rcases hForall.forall_mem_right pair hPairMem with ⟨entry, _, hAdmit⟩
            rcases hAdmit with ⟨hDirS, hCfgS, hManS, _, _, hDn, hCf, hMf, hKind⟩
            rw [hDn, hCf, hMf]
            refine ⟨hDirS, hCfgS, hManS, ?_⟩
            rcases hKind with
              ⟨_, _, _, _, rev, _, hHex, hSrc⟩ |
              ⟨_, _, hCfgEq, hManEq, _, relDir, checkedRel, _, hVal, hSrc, _⟩
            · exact Or.inl ⟨rev, hSrc, hHex⟩
            · rcases (validateLocalWorkspaceDir_iff _ _ _).mp hVal with ⟨wp, hWp, hRel, _⟩
              exact Or.inr ⟨relDir, wp, hSrc, hCfgEq, hManEq, hWp, hRel⟩
  · simp [hhdr] at h

end AcornArtifacts
