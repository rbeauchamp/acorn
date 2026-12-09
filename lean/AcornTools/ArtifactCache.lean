module

public import AcornTools.ModuleInventory
public import AcornTools.Artifacts
import AcornTools.TrackedFiles

public section

namespace AcornArtifactCache
open Lean

@[expose] def schemaVersion : String := "acorn-lake-artifact-cache-v1"

@[expose] def workspaceSchemaVersion : String := "acorn-lake-workspace-cache-v1"

private def sha256RoundConstants : Array UInt32 := #[
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2]

private def sha256InitialHash : Array UInt32 := #[
  0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19]

private def rotateRight (word count : UInt32) : UInt32 :=
  (word >>> count) ||| (word <<< (32 - count))

private def sha256Padded (message : ByteArray) : ByteArray := Id.run do
  let mut out := message.push 0x80
  while out.size % 64 != 56 do
    out := out.push 0
  let bits : UInt64 := message.size.toUInt64 * 8
  for shift in [56, 48, 40, 32, 24, 16, 8, 0] do
    out := out.push (bits >>> shift.toUInt64).toUInt8
  return out

private def sha256Compress (hash : Array UInt32) (data : ByteArray) (offset : Nat) :
    Array UInt32 := Id.run do
  let mut schedule : Array UInt32 := Array.replicate 64 0
  for index in [0:16] do
    let at' := offset + 4 * index
    schedule := schedule.set! index
      ((data[at']!.toUInt32 <<< 24) ||| (data[at' + 1]!.toUInt32 <<< 16) |||
        (data[at' + 2]!.toUInt32 <<< 8) ||| data[at' + 3]!.toUInt32)
  for index in [16:64] do
    let fifteen := schedule[index - 15]!
    let two := schedule[index - 2]!
    let small0 := rotateRight fifteen 7 ^^^ rotateRight fifteen 18 ^^^ (fifteen >>> 3)
    let small1 := rotateRight two 17 ^^^ rotateRight two 19 ^^^ (two >>> 10)
    schedule := schedule.set! index
      (schedule[index - 16]! + small0 + schedule[index - 7]! + small1)
  let mut a := hash[0]!
  let mut b := hash[1]!
  let mut c := hash[2]!
  let mut d := hash[3]!
  let mut e := hash[4]!
  let mut f := hash[5]!
  let mut g := hash[6]!
  let mut h := hash[7]!
  for index in [0:64] do
    let big1 := rotateRight e 6 ^^^ rotateRight e 11 ^^^ rotateRight e 25
    let choice := (e &&& f) ^^^ ((~~~ e) &&& g)
    let first := h + big1 + choice + sha256RoundConstants[index]! + schedule[index]!
    let big0 := rotateRight a 2 ^^^ rotateRight a 13 ^^^ rotateRight a 22
    let majority := (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)
    let second := big0 + majority
    h := g
    g := f
    f := e
    e := d + first
    d := c
    c := b
    b := a
    a := first + second
  return #[hash[0]! + a, hash[1]! + b, hash[2]! + c, hash[3]! + d, hash[4]! + e, hash[5]! + f,
    hash[6]! + g, hash[7]! + h]

private def hexWord (word : UInt32) : String :=
  let digits := Nat.toDigits 16 word.toNat
  String.ofList (List.replicate (8 - digits.length) '0' ++ digits)

def sha256String (text : String) : String := Id.run do
  let data := sha256Padded text.toUTF8
  let mut hash := sha256InitialHash
  for block in [0:data.size / 64] do
    hash := sha256Compress hash data (64 * block)
  return String.join (hash.toList.map hexWord)

def sha256VectorsHold : Bool :=
  sha256String "" == "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855" &&
    sha256String "abc" == "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad" &&
    sha256String "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq" ==
      "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"

inductive CacheTarget where
  | rootAcorn
  | localWorkspace (pkg : AcornModuleInventory.WorkspacePackage)
  deriving DecidableEq

@[expose] def CacheTarget.ofName? (name : String) : Option CacheTarget :=
  if name == "acorn" then
    some .rootAcorn
  else
    (AcornModuleInventory.localWorkspacePackageByDir? name).map .localWorkspace

@[expose] def CacheTarget.name : CacheTarget → String
  | .rootAcorn => "acorn"
  | .localWorkspace pkg => pkg.dirName

@[expose] def CacheTarget.relFromLean : CacheTarget → String
  | .rootAcorn => "."
  | .localWorkspace pkg => pkg.relFromLean

@[expose] def CacheTarget.repoPrefix : CacheTarget → String
  | .rootAcorn => "lean/"
  | .localWorkspace pkg => pkg.repoPrefix

@[expose] def CacheTarget.configFile : CacheTarget → String
  | .rootAcorn => "lakefile.lean"
  | .localWorkspace _ => "lakefile.toml"

@[expose] def CacheTarget.manifestFile : CacheTarget → String
  | _ => "lake-manifest.json"

@[expose] def CacheTarget.expectedDepRelDir (target : CacheTarget)
    (depPkg : AcornModuleInventory.WorkspacePackage) : String :=
  match target with
  | .rootAcorn => depPkg.relFromLean
  | .localWorkspace _ => s!"../{depPkg.dirName}"

@[expose] def CacheTarget.expectedPackagesDir : CacheTarget → String
  | .rootAcorn => ".lake/packages"
  | .localWorkspace pkg =>
    if pkg.dirName == "acorn-contracts-exec" then ".lake/packages"
    else "../../lean/.lake/packages"

inductive CacheScope where
  | layer01
  | all
  deriving BEq, DecidableEq, Repr

@[expose] def CacheScope.ofName? : String → Option CacheScope
  | "layer01" => some .layer01
  | "all" => some .all
  | _ => none

@[expose] def CacheScope.name : CacheScope → String
  | .layer01 => "layer01"
  | .all => "all"

@[expose] def CacheScope.packageNames : CacheScope → List String
  | .layer01 =>
    ["acorn-contracts-exec", "acorn-contracts-verif", "acorn-worlds", "acorn-primitives"]
  | .all =>
    ["acorn-contracts-exec", "acorn-contracts-verif", "acorn-worlds", "acorn-primitives",
      "acorn-agent-v2", "acorn"]

@[expose] def isSha256Hex (value : String) : Bool :=
  value.length == 64 && value.toList.all (fun c => c.isDigit || ('a' ≤ c && c ≤ 'f'))

@[expose] def isSafePlatform (value : String) : Bool :=
  !value.isEmpty && value.length ≤ 64 &&
    value.toList.all (fun c => c.isAlphanum || c == '-' || c == '_') &&
    value.toList.contains '-'

@[expose] def parseNatDecimal (text : String) : Option Nat :=
  match text.toList with
  | [] => none
  | cs =>
    if cs.all Char.isDigit then
      some (cs.foldl (fun acc c => acc * 10 + (c.toNat - '0'.toNat)) 0)
    else
      none

@[expose] def strLtChars : List Char → List Char → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs =>
    if a.toNat < b.toNat then true
    else if a.toNat > b.toNat then false
    else strLtChars as bs

@[expose] def strLt (a b : String) : Bool :=
  strLtChars a.toList b.toList

@[expose] def intercalateStrings (sep : String) : List String → String
  | [] => ""
  | [s] => s
  | s :: rest => s ++ sep ++ intercalateStrings sep rest

@[expose] def natToDecimalFuel : Nat → Nat → List Char → List Char
  | 0, _, acc => acc
  | _ + 1, 0, acc => acc
  | fuel + 1, n, acc =>
    natToDecimalFuel fuel (n / 10) (Char.ofNat ('0'.toNat + n % 10) :: acc)

@[expose] def natToDecimal (n : Nat) : String :=
  if n == 0 then "0" else String.ofList (natToDecimalFuel 64 n [])

@[expose] def splitCharChars (sep : Char) : List Char → List Char → List String
  | [], cur => [String.ofList cur.reverse]
  | c :: rest, cur =>
    if c == sep then
      String.ofList cur.reverse :: splitCharChars sep rest []
    else
      splitCharChars sep rest (c :: cur)

@[expose] def splitAtFirstDotChars : List Char → List Char → Option (String × String)
  | [], _ => none
  | '.' :: rest, cur => some (String.ofList cur.reverse, String.ofList ('.' :: rest))
  | c :: rest, cur => splitAtFirstDotChars rest (c :: cur)

@[expose] def isModuleSeg (seg : String) : Bool :=
  !seg.isEmpty && seg.toList.all (fun c => c.isAlphanum || c == '_')

@[expose] def allowedLibExtensions : List String := [
  ".olean",
  ".olean.hash",
  ".olean.server",
  ".olean.server.hash",
  ".olean.private",
  ".olean.private.hash",
  ".ir.sig",
  ".ir.sig.hash",
  ".ir",
  ".ir.hash",
  ".ilean",
  ".ilean.hash",
  ".trace"
]

@[expose] def allowedIrExtensions : List String := [
  ".c",
  ".c.hash",
  ".bc",
  ".bc.hash",
  ".c.o.export",
  ".c.o.export.hash",
  ".c.o.export.trace",
  ".c.o.noexport",
  ".c.o.noexport.hash",
  ".c.o.noexport.trace",
  ".setup.json",
  ".trace"
]

inductive ArtifactArea where
  | libLean
  | ir
  deriving BEq, DecidableEq, Repr

structure ParsedArtifactPath where
  area : ArtifactArea
  dirParts : List String
  stem : String
  ext : String
  deriving BEq, DecidableEq, Repr

@[expose] def ParsedArtifactPath.moduleRel (p : ParsedArtifactPath) : String :=
  intercalateStrings "/" (p.dirParts ++ [p.stem])

@[expose] def ParsedArtifactPath.segments (p : ParsedArtifactPath) : List String :=
  let areaParts := match p.area with
    | .libLean => ["lib", "lean"]
    | .ir => ["ir"]
  areaParts ++ p.dirParts ++ [p.stem ++ p.ext]

@[expose] def admitArtifactRelPath (rel : String) : Except String ParsedArtifactPath := do
  let chars := rel.toList
  if chars.isEmpty ||
      chars.any (fun c => c == '\n' || c == '\r' || c == Char.ofNat 0 || c == '\\') then
    throw s!"unsupported artifact relative path: {rel}"
  if chars.head? == some '/' || chars.getLast? == some '/' then
    throw s!"artifact path must be relative without leading or trailing slash: {rel}"
  let segs := splitCharChars '/' chars []
  match segs with
  | "lib" :: "lean" :: rest =>
    match rest.reverse with
    | [] => throw s!"missing artifact filename under lib/lean/: {rel}"
    | leaf :: dirRev =>
      let dirs := dirRev.reverse
      unless dirs.all isModuleSeg do
        throw s!"unsupported directory segment in artifact path: {rel}"
      let some (stem, ext) := splitAtFirstDotChars leaf.toList []
        | throw s!"artifact filename lacks extension: {rel}"
      unless isModuleSeg stem do
        throw s!"unsupported artifact stem in path: {rel}"
      unless allowedLibExtensions.contains ext do
        throw s!"unadmitted lib/lean artifact extension {ext} in {rel}"
      return { area := .libLean, dirParts := dirs, stem, ext }
  | "ir" :: rest =>
    match rest.reverse with
    | [] => throw s!"missing artifact filename under ir/: {rel}"
    | leaf :: dirRev =>
      let dirs := dirRev.reverse
      unless dirs.all isModuleSeg do
        throw s!"unsupported directory segment in artifact path: {rel}"
      let some (stem, ext) := splitAtFirstDotChars leaf.toList []
        | throw s!"artifact filename lacks extension: {rel}"
      unless isModuleSeg stem do
        throw s!"unsupported artifact stem in path: {rel}"
      unless allowedIrExtensions.contains ext do
        throw s!"unadmitted ir artifact extension {ext} in {rel}"
      return { area := .ir, dirParts := dirs, stem, ext }
  | _ =>
    throw s!"artifact path must lie under lib/lean/ or ir/: {rel}"

@[expose] def validateBundlePath (raw : String) : Except String Unit :=
  let chars := raw.toList
  if chars.isEmpty then
    .error "empty --bundle path"
  else if chars.any (fun c => c == '\n' || c == '\r' || c == Char.ofNat 0) then
    .error s!"unsupported control character in --bundle path: {raw}"
  else if chars.getLast? == some '/' then
    .error s!"--bundle path must not end with '/': {raw}"
  else
    match (splitCharChars '/' chars []).getLast? with
    | some "." | some ".." =>
      .error s!"--bundle path must not end with '.' or '..': {raw}"
    | _ => .ok ()

structure CacheKeyInfo where
  package : String
  platform : String
  hasLlvm : Bool
  toolchainSha256 : String
  configSha256 : String
  manifestSha256 : String
  sourcesSha256 : String
  depsSha256 : String
  deriving BEq, DecidableEq, Repr

@[expose] def CacheKeyInfo.headerLines (k : CacheKeyInfo) : List String :=
  let llvmStr := if k.hasLlvm then "true" else "false"
  [
    "schema " ++ schemaVersion,
    "package " ++ k.package,
    "platform " ++ k.platform,
    "llvm " ++ llvmStr,
    "toolchain_sha256 " ++ k.toolchainSha256,
    "config_sha256 " ++ k.configSha256,
    "manifest_sha256 " ++ k.manifestSha256,
    "sources_sha256 " ++ k.sourcesSha256,
    "deps_sha256 " ++ k.depsSha256
  ]

@[expose] def CacheKeyInfo.preimage (k : CacheKeyInfo) : String :=
  intercalateStrings "\n" k.headerLines ++ "\n"

def CacheKeyInfo.contentKey (k : CacheKeyInfo) : String :=
  sha256String k.preimage

structure ManifestEntry where
  sha256 : String
  sizeBytes : Nat
  relPath : String
  deriving BEq, DecidableEq, Repr

structure CacheManifest where
  keyInfo : CacheKeyInfo
  contentKey : String
  entries : List ManifestEntry
  deriving BEq, DecidableEq, Repr

@[expose] def CacheManifest.renderLines (m : CacheManifest) : List String :=
  m.keyInfo.headerLines ++
    ["content_key " ++ m.contentKey] ++
    m.entries.map fun e =>
      "entry " ++ e.sha256 ++ " " ++ natToDecimal e.sizeBytes ++ " " ++ e.relPath

def CacheManifest.render (m : CacheManifest) : String :=
  String.intercalate "\n" m.renderLines ++ "\n"

@[expose] def requiredModuleLibExts : List String := [
  ".olean",
  ".olean.server",
  ".olean.private",
  ".ir.sig",
  ".ir",
  ".ilean",
  ".trace"
]

@[expose] def checkManifestCompletenessUsing (checkHex : String → Bool) (hasLlvm : Bool)
    (entries : List ManifestEntry) (hasPath : String → Bool) : Except String Unit := do
  if entries.isEmpty then
    throw "artifact manifest contains no entries"
  let mut parsed : List (ManifestEntry × ParsedArtifactPath) := []
  let mut prevPath? : Option String := none
  for entry in entries do
    unless checkHex entry.sha256 do
      throw s!"malformed SHA-256 digest for {entry.relPath}: {entry.sha256}"
    let info ← admitArtifactRelPath entry.relPath
    if let some prev := prevPath? then
      unless strLt prev entry.relPath do
        throw s!"artifact manifest entries are not strictly sorted/unique at {entry.relPath}"
    prevPath? := some entry.relPath
    parsed := (entry, info) :: parsed
  let mut oleanCount := 0
  for (_, info) in parsed do
    let modRel := info.moduleRel
    let ownerOlean := "lib/lean/" ++ modRel ++ ".olean"
    match info.area with
    | .libLean =>
      if info.ext == ".olean" then
        oleanCount := oleanCount + 1
        for reqExt in requiredModuleLibExts do
          let req := "lib/lean/" ++ modRel ++ reqExt
          unless hasPath req do
            throw s!"incomplete module artifact set for {modRel}: missing {req}"
        let reqC := "ir/" ++ modRel ++ ".c"
        unless hasPath reqC do
          throw s!"incomplete module artifact set for {modRel}: missing {reqC}"
        if hasLlvm then
          let reqBc := "ir/" ++ modRel ++ ".bc"
          unless hasPath reqBc do
            throw s!"incomplete LLVM module artifact set for {modRel}: missing {reqBc}"
      else
        unless hasPath ownerOlean do
          throw s!"orphan lib/lean artifact lib/lean/{modRel}{info.ext} lacks {ownerOlean}"
        match info.ext with
        | ".olean.server.hash" =>
          unless hasPath ("lib/lean/" ++ modRel ++ ".olean.server") do
            throw s!"orphan hash lib/lean/{modRel}.olean.server.hash lacks .olean.server"
        | ".olean.private.hash" =>
          unless hasPath ("lib/lean/" ++ modRel ++ ".olean.private") do
            throw s!"orphan hash lib/lean/{modRel}.olean.private.hash lacks .olean.private"
        | ".ir.sig.hash" =>
          unless hasPath ("lib/lean/" ++ modRel ++ ".ir.sig") do
            throw s!"orphan hash lib/lean/{modRel}.ir.sig.hash lacks .ir.sig"
        | ".ir.hash" =>
          unless hasPath ("lib/lean/" ++ modRel ++ ".ir") do
            throw s!"orphan hash lib/lean/{modRel}.ir.hash lacks .ir"
        | ".ilean.hash" =>
          unless hasPath ("lib/lean/" ++ modRel ++ ".ilean") do
            throw s!"orphan hash lib/lean/{modRel}.ilean.hash lacks .ilean"
        | _ => pure ()
    | .ir =>
      unless hasPath ownerOlean do
        throw s!"orphan ir artifact ir/{modRel}{info.ext} lacks {ownerOlean}"
      if !hasLlvm && (info.ext == ".bc" || info.ext == ".bc.hash") then
        throw s!"unexpected LLVM bitcode artifact ir/{modRel}{info.ext} when llvm=false"
      match info.ext with
      | ".c.hash" =>
        unless hasPath ("ir/" ++ modRel ++ ".c") do
          throw s!"orphan hash ir/{modRel}.c.hash lacks ir/{modRel}.c"
      | ".bc.hash" =>
        unless hasPath ("ir/" ++ modRel ++ ".bc") do
          throw s!"orphan hash ir/{modRel}.bc.hash lacks ir/{modRel}.bc"
      | ".c.o.export" =>
        unless hasPath ("ir/" ++ modRel ++ ".c.o.export.trace") do
          throw s!"compiled object ir/{modRel}.c.o.export lacks ir/{modRel}.c.o.export.trace"
        unless hasPath ("ir/" ++ modRel ++ ".c") do
          throw s!"compiled object ir/{modRel}.c.o.export lacks ir/{modRel}.c"
      | ".c.o.export.hash" =>
        unless hasPath ("ir/" ++ modRel ++ ".c.o.export") do
          throw s!"orphan hash ir/{modRel}.c.o.export.hash lacks ir/{modRel}.c.o.export"
      | ".c.o.export.trace" =>
        unless hasPath ("ir/" ++ modRel ++ ".c.o.export") do
          throw s!"compile trace ir/{modRel}.c.o.export.trace lacks ir/{modRel}.c.o.export"
        unless hasPath ("ir/" ++ modRel ++ ".c") do
          throw s!"compile trace ir/{modRel}.c.o.export.trace lacks ir/{modRel}.c"
      | ".c.o.noexport" =>
        unless hasPath ("ir/" ++ modRel ++ ".c.o.noexport.trace") do
          throw s!"compiled object ir/{modRel}.c.o.noexport lacks ir/{modRel}.c.o.noexport.trace"
        unless hasPath ("ir/" ++ modRel ++ ".c") do
          throw s!"compiled object ir/{modRel}.c.o.noexport lacks ir/{modRel}.c"
      | ".c.o.noexport.hash" =>
        unless hasPath ("ir/" ++ modRel ++ ".c.o.noexport") do
          throw s!"orphan hash ir/{modRel}.c.o.noexport.hash lacks ir/{modRel}.c.o.noexport"
      | ".c.o.noexport.trace" =>
        unless hasPath ("ir/" ++ modRel ++ ".c.o.noexport") do
          throw s!"compile trace ir/{modRel}.c.o.noexport.trace lacks ir/{modRel}.c.o.noexport"
        unless hasPath ("ir/" ++ modRel ++ ".c") do
          throw s!"compile trace ir/{modRel}.c.o.noexport.trace lacks ir/{modRel}.c"
      | _ => pure ()
  if oleanCount == 0 then
    throw "artifact manifest contains no compiled .olean module"

def checkManifestCompletenessFast (hasLlvm : Bool) (entries : List ManifestEntry) :
    Except String Unit :=
  let pathSet : Std.HashSet String := entries.foldl (fun acc e => acc.insert e.relPath) {}
  checkManifestCompletenessUsing isSha256Hex hasLlvm entries pathSet.contains

@[expose] def expectHeaderPair (expectedKey line : String) : Except String String :=
  match splitCharChars ' ' line.toList [] with
  | [k, v] =>
    if k == expectedKey && !v.isEmpty then .ok v
    else .error s!"malformed manifest header line (expected {expectedKey}): {line}"
  | _ => .error s!"malformed manifest header line (expected {expectedKey}): {line}"

@[expose] def expectHexHeaderWith (checkHex : String → Bool) (expectedKey line : String) :
    Except String String := do
  let v ← expectHeaderPair expectedKey line
  unless checkHex v do
    throw s!"malformed SHA-256 value for {expectedKey}: {v}"
  return v

@[expose] def parseEntryLineWith (checkHex : String → Bool) (line : String) :
    Except String ManifestEntry :=
  match splitCharChars ' ' line.toList [] with
  | ["entry", sha, sizeStr, relPath] => do
    unless checkHex sha do
      throw s!"malformed entry SHA-256 for {relPath}: {sha}"
    let some sizeBytes := parseNatDecimal sizeStr
      | throw s!"malformed entry byte size for {relPath}: {sizeStr}"
    discard (admitArtifactRelPath relPath)
    return { sha256 := sha, sizeBytes, relPath }
  | _ => .error s!"malformed manifest entry line: {line}"

@[expose] def CacheManifest.parseLinesWithCheck (checkHex : String → Bool) (hashFn : String → String)
    (checkEntries : Bool → List ManifestEntry → Except String Unit) (lines : List String) :
    Except String CacheManifest := do
  match lines with
  | lSchema :: lPkg :: lPlat :: lLlvm :: lTc :: lCfg :: lMan :: lSrc :: lDeps :: lKey :: entryLines =>
    let schema ← expectHeaderPair "schema" lSchema
    unless schema == schemaVersion do
      throw s!"unsupported artifact manifest schema: {schema}"
    let package ← expectHeaderPair "package" lPkg
    unless (CacheTarget.ofName? package).isSome do
      throw s!"unadmitted artifact cache package: {package}"
    let platform ← expectHeaderPair "platform" lPlat
    unless isSafePlatform platform do
      throw s!"malformed platform in artifact manifest: {platform}"
    let llvmRaw ← expectHeaderPair "llvm" lLlvm
    let hasLlvm ← match llvmRaw with
      | "true" => pure true
      | "false" => pure false
      | _ => throw s!"malformed llvm flag in artifact manifest: {llvmRaw}"
    let toolchainSha256 ← expectHexHeaderWith checkHex "toolchain_sha256" lTc
    let configSha256 ← expectHexHeaderWith checkHex "config_sha256" lCfg
    let manifestSha256 ← expectHexHeaderWith checkHex "manifest_sha256" lMan
    let sourcesSha256 ← expectHexHeaderWith checkHex "sources_sha256" lSrc
    let depsSha256 ← expectHexHeaderWith checkHex "deps_sha256" lDeps
    let contentKey ← expectHexHeaderWith checkHex "content_key" lKey
    let keyInfo : CacheKeyInfo := {
      package, platform, hasLlvm, toolchainSha256, configSha256,
      manifestSha256, sourcesSha256, depsSha256
    }
    let expectedKey := hashFn keyInfo.preimage
    unless contentKey == expectedKey do
      throw s!"artifact manifest content_key mismatch: recorded {contentKey}, expected {expectedKey}"
    let mut entriesRev : List ManifestEntry := []
    for line in entryLines do
      let entry ← parseEntryLineWith checkHex line
      entriesRev := entry :: entriesRev
    let entries := entriesRev.reverse
    checkEntries hasLlvm entries
    return { keyInfo, contentKey, entries }
  | _ => throw "truncated artifact manifest header"

def CacheManifest.parseWith (hashFn : String → String) (text : String) :
    Except String CacheManifest := do
  if text.isEmpty then
    throw "empty artifact manifest"
  if text.contains '\r' || text.contains (Char.ofNat 0) then
    throw "unsupported CR or NUL byte in artifact manifest"
  unless text.endsWith "\n" do
    throw "artifact manifest must end with a newline"
  let lines := (text.splitOn "\n").dropLast
  CacheManifest.parseLinesWithCheck isSha256Hex hashFn checkManifestCompletenessFast lines

def CacheManifest.parse (text : String) : Except String CacheManifest :=
  CacheManifest.parseWith sha256String text

@[expose] def checkKeyCompatibility (expected actual : CacheKeyInfo) (expectedKey actualKey : String) :
    Except String Unit := do
  unless actual.package == expected.package do
    throw s!"cache bundle package {actual.package} differs from target {expected.package}"
  unless actual.platform == expected.platform do
    throw s!"cache bundle platform {actual.platform} differs from host {expected.platform}"
  unless actual.hasLlvm == expected.hasLlvm do
    throw s!"cache bundle llvm={actual.hasLlvm} differs from host llvm={expected.hasLlvm}"
  unless actual.toolchainSha256 == expected.toolchainSha256 do
    throw "cache bundle lean-toolchain SHA-256 differs from workspace"
  unless actual.configSha256 == expected.configSha256 do
    throw "cache bundle lakefile SHA-256 differs from workspace"
  unless actual.manifestSha256 == expected.manifestSha256 do
    throw "cache bundle lake-manifest.json SHA-256 differs from workspace"
  unless actual.sourcesSha256 == expected.sourcesSha256 do
    throw "cache bundle tracked source SHA-256 differs from workspace"
  unless actual.depsSha256 == expected.depsSha256 do
    throw "cache bundle local workspace dependency SHA-256 differs from workspace"
  unless actualKey == expectedKey do
    throw s!"cache bundle content_key {actualKey} differs from workspace {expectedKey}"

@[expose] def validateTargetLocalPathDep (target : CacheTarget) (dirName relDir : String) :
    Except String AcornModuleInventory.WorkspacePackage :=
  match AcornModuleInventory.localWorkspacePackageByDir? dirName with
  | none => .error s!"unlisted local workspace dependency: {dirName}"
  | some depPkg =>
    let expected := target.expectedDepRelDir depPkg
    if relDir != expected then
      .error s!"local workspace dependency {dirName} path {relDir} differs from expected {expected}"
    else if depPkg.dirName == target.name then
      .error s!"local workspace package {target.name} cannot depend on itself"
    else
      .ok depPkg

@[expose] def validateSubpackageManifestLayout (target : CacheTarget)
    (version rawPkgName packagesDir lakeDir : String)
    (rawEntries : List AcornArtifacts.RawManifestEntry) :
    Except String (List AcornModuleInventory.WorkspacePackage) :=
  if version != "1.3.0" then
    .error s!"unsupported lake-manifest.json version {version} in {target.name}"
  else if lakeDir != ".lake" then
    .error s!"unsupported lakeDir {lakeDir} in {target.name}"
  else if packagesDir != target.expectedPackagesDir then
    .error s!"unexpected packagesDir {packagesDir} in {target.name} (expected {target.expectedPackagesDir})"
  else if AcornArtifacts.unescapePkgName rawPkgName != target.name then
    .error s!"manifest package name {rawPkgName} disagrees with target {target.name}"
  else
    match AcornArtifacts.validateManifestEntries (validateTargetLocalPathDep target) rawEntries with
    | .error err => .error s!"{err} in {target.name}"
    | .ok pairs => .ok (pairs.filterMap Prod.snd)

structure WorkspaceMemberKey where
  package : String
  contentKey : String
  deriving BEq, DecidableEq, Repr

structure WorkspaceKeyInfo where
  scope : CacheScope
  platform : String
  hasLlvm : Bool
  toolchainSha256 : String
  memberKeys : List WorkspaceMemberKey
  deriving BEq, DecidableEq, Repr

@[expose] def WorkspaceKeyInfo.headerLines (w : WorkspaceKeyInfo) : List String :=
  let llvmStr := if w.hasLlvm then "true" else "false"
  [
    "schema " ++ workspaceSchemaVersion,
    "scope " ++ w.scope.name,
    "platform " ++ w.platform,
    "llvm " ++ llvmStr,
    "toolchain_sha256 " ++ w.toolchainSha256
  ] ++ w.memberKeys.map fun m => "member_key " ++ m.package ++ " " ++ m.contentKey

@[expose] def WorkspaceKeyInfo.preimage (w : WorkspaceKeyInfo) : String :=
  intercalateStrings "\n" w.headerLines ++ "\n"

def WorkspaceKeyInfo.workspaceKey (w : WorkspaceKeyInfo) : String :=
  sha256String w.preimage

structure WorkspaceMemberEntry where
  package : String
  contentKey : String
  manifestSha256 : String
  fileCount : Nat
  totalBytes : Nat
  deriving BEq, DecidableEq, Repr

structure WorkspaceIndex where
  scope : CacheScope
  platform : String
  hasLlvm : Bool
  toolchainSha256 : String
  workspaceKey : String
  members : List WorkspaceMemberEntry
  deriving BEq, DecidableEq, Repr

@[expose] def WorkspaceIndex.keyInfo (idx : WorkspaceIndex) : WorkspaceKeyInfo :=
  {
    scope := idx.scope
    platform := idx.platform
    hasLlvm := idx.hasLlvm
    toolchainSha256 := idx.toolchainSha256
    memberKeys := idx.members.map fun m => { package := m.package, contentKey := m.contentKey }
  }

@[expose] def WorkspaceIndex.renderLines (idx : WorkspaceIndex) : List String :=
  let llvmStr := if idx.hasLlvm then "true" else "false"
  [
    "schema " ++ workspaceSchemaVersion,
    "scope " ++ idx.scope.name,
    "platform " ++ idx.platform,
    "llvm " ++ llvmStr,
    "toolchain_sha256 " ++ idx.toolchainSha256,
    "workspace_key " ++ idx.workspaceKey
  ] ++ idx.members.map fun m =>
    "member " ++ m.package ++ " " ++ m.contentKey ++ " " ++ m.manifestSha256 ++ " " ++
      natToDecimal m.fileCount ++ " " ++ natToDecimal m.totalBytes

def WorkspaceIndex.render (idx : WorkspaceIndex) : String :=
  String.intercalate "\n" idx.renderLines ++ "\n"

@[expose] def parseWorkspaceMemberLineWith (checkHex : String → Bool) (line : String) :
    Except String WorkspaceMemberEntry :=
  match splitCharChars ' ' line.toList [] with
  | ["member", pkg, key, manSha, countStr, bytesStr] => do
    unless (CacheTarget.ofName? pkg).isSome do
      throw s!"unadmitted workspace cache package: {pkg}"
    unless checkHex key do
      throw s!"malformed workspace member content_key for {pkg}: {key}"
    unless checkHex manSha do
      throw s!"malformed workspace member manifest_sha256 for {pkg}: {manSha}"
    let some fileCount := parseNatDecimal countStr
      | throw s!"malformed workspace member file count for {pkg}: {countStr}"
    let some totalBytes := parseNatDecimal bytesStr
      | throw s!"malformed workspace member byte count for {pkg}: {bytesStr}"
    if fileCount == 0 then
      throw s!"workspace member {pkg} must record at least one file"
    return { package := pkg, contentKey := key, manifestSha256 := manSha, fileCount, totalBytes }
  | _ => .error s!"malformed workspace index member line: {line}"

@[expose] def WorkspaceIndex.parseLinesWithCheck (checkHex : String → Bool)
    (hashFn : String → String) (lines : List String) : Except String WorkspaceIndex := do
  match lines with
  | lSchema :: lScope :: lPlat :: lLlvm :: lTc :: lKey :: memberLines =>
    let schema ← expectHeaderPair "schema" lSchema
    unless schema == workspaceSchemaVersion do
      throw s!"unsupported workspace index schema: {schema}"
    let scopeRaw ← expectHeaderPair "scope" lScope
    let some scope := CacheScope.ofName? scopeRaw
      | throw s!"unsupported workspace cache scope: {scopeRaw}"
    let platform ← expectHeaderPair "platform" lPlat
    unless isSafePlatform platform do
      throw s!"malformed platform in workspace index: {platform}"
    let llvmRaw ← expectHeaderPair "llvm" lLlvm
    let hasLlvm ← match llvmRaw with
      | "true" => pure true
      | "false" => pure false
      | _ => throw s!"malformed llvm flag in workspace index: {llvmRaw}"
    let toolchainSha256 ← expectHexHeaderWith checkHex "toolchain_sha256" lTc
    let workspaceKey ← expectHexHeaderWith checkHex "workspace_key" lKey
    let mut membersRev : List WorkspaceMemberEntry := []
    for line in memberLines do
      let entry ← parseWorkspaceMemberLineWith checkHex line
      membersRev := entry :: membersRev
    let members := membersRev.reverse
    unless members.map (·.package) == scope.packageNames do
      throw s!"workspace index members {members.map (·.package)} disagree with scope {scope.name}"
    let idx : WorkspaceIndex := {
      scope, platform, hasLlvm, toolchainSha256, workspaceKey, members
    }
    let expectedKey := hashFn idx.keyInfo.preimage
    unless workspaceKey == expectedKey do
      throw s!"workspace_key mismatch: recorded {workspaceKey}, expected {expectedKey}"
    return idx
  | _ => throw "truncated workspace index header"

def WorkspaceIndex.parseWith (hashFn : String → String) (text : String) :
    Except String WorkspaceIndex := do
  if text.isEmpty then
    throw "empty workspace index"
  if text.contains '\r' || text.contains (Char.ofNat 0) then
    throw "unsupported CR or NUL byte in workspace index"
  unless text.endsWith "\n" do
    throw "workspace index must end with a newline"
  let lines := (text.splitOn "\n").dropLast
  WorkspaceIndex.parseLinesWithCheck isSha256Hex hashFn lines

def WorkspaceIndex.parse (text : String) : Except String WorkspaceIndex :=
  WorkspaceIndex.parseWith sha256String text

private def stripNewline (text : String) : String :=
  (text.dropEndWhile fun c => c == '\n' || c == '\r').toString

private def verifiedRepoRoot : IO System.FilePath := do
  let topOut ← IO.Process.output {
    cmd := "git", args := #["--no-optional-locks", "-C", ".", "rev-parse", "--show-toplevel"],
    stdin := .null }
  unless topOut.exitCode == 0 do
    throw (IO.userError s!"artifact-cache: git rev-parse --show-toplevel failed: {topOut.stderr}")
  let prefixOut ← IO.Process.output {
    cmd := "git", args := #["--no-optional-locks", "-C", ".", "rev-parse", "--show-prefix"],
    stdin := .null }
  unless prefixOut.exitCode == 0 && stripNewline prefixOut.stdout == "lean/" do
    throw (IO.userError "artifact-cache: must run from repository lean/ directory")
  let realRoot ← IO.FS.realPath (stripNewline topOut.stdout)
  let realLean ← IO.FS.realPath "."
  unless realLean == realRoot / "lean" do
    throw (IO.userError "artifact-cache: git root mismatch for lean/")
  return realRoot

private def detectPlatform : IO String := do
  let osOut ← IO.Process.output { cmd := "uname", args := #["-s"], stdin := .null }
  let archOut ← IO.Process.output { cmd := "uname", args := #["-m"], stdin := .null }
  unless osOut.exitCode == 0 && archOut.exitCode == 0 do
    throw (IO.userError "artifact-cache: failed to detect host platform via uname")
  let plat := s!"{stripNewline osOut.stdout}-{stripNewline archOut.stdout}"
  unless isSafePlatform plat do
    throw (IO.userError s!"artifact-cache: unsupported host platform: {plat}")
  return plat

private def sha256Files (paths : Array System.FilePath) : IO (Array (System.FilePath × String)) := do
  if paths.isEmpty then return #[]
  for path in paths do
    if path.toString.contains '\n' || path.toString.contains '\r' ||
        path.toString.contains (Char.ofNat 0) then
      throw (IO.userError s!"artifact-cache: unsupported control char in hashed path: {path}")
  let mut out : Array (System.FilePath × String) := #[]
  let maxBatch := 500
  let maxBytes := 128000
  let mut start := 0
  while start < paths.size do
    let mut stop := start
    let mut totalBytes := 0
    while stop < paths.size && stop - start < maxBatch do
      let nextBytes := totalBytes + paths[stop]!.toString.utf8ByteSize + 1
      if stop > start && nextBytes > maxBytes then break
      totalBytes := nextBytes
      stop := stop + 1
    let chunk := paths.extract start stop
    let procOut ← IO.Process.output {
      cmd := "openssl", args := #["dgst", "-sha256", "-r"] ++ chunk.map (·.toString),
      stdin := .null }
    let lines := (procOut.stdout.splitOn "\n").toArray
    unless procOut.exitCode == 0 && lines.size == chunk.size + 1 && lines.back? == some "" do
      throw (IO.userError s!"artifact-cache: openssl SHA-256 failed: {procOut.stderr}")
    for h : i in [:chunk.size] do
      let path := chunk[i]
      let some line := lines[i]?
        | throw (IO.userError "artifact-cache: missing openssl SHA-256 output line")
      let digest := String.ofList (line.toList.take 64)
      unless isSha256Hex digest && line == digest ++ " *" ++ path.toString do
        throw (IO.userError s!"artifact-cache: malformed openssl SHA-256 output for {path}")
      out := out.push (path, digest)
    start := stop
  return out

private def sha256File (path : System.FilePath) : IO String := do
  let #[(_, digest)] ← sha256Files #[path]
    | throw (IO.userError s!"artifact-cache: failed to hash {path}")
  return digest

private def walkRegularFiles : Nat → System.FilePath → System.FilePath → List String →
    Array (String × System.FilePath × Nat) → IO (Array (String × System.FilePath × Nat))
  | 0, dir, _, _, _ =>
    throw (IO.userError s!"artifact-cache: directory nesting depth exceeded under {dir}")
  | fuel + 1, dir, realDir, relPrefix, acc => do
    let entries ← dir.readDir
    let mut out := acc
    for entry in entries do
      let name := entry.fileName
      let path := dir / name
      let entryMeta ← path.symlinkMetadata
      let relParts := relPrefix ++ [name]
      match entryMeta.type with
      | .file =>
        let realPath ← IO.FS.realPath path
        unless realPath == realDir / name do
          throw (IO.userError s!"artifact-cache: file {path} resolves outside {realDir}")
        out := out.push (String.intercalate "/" relParts, realPath, entryMeta.byteSize.toNat)
      | .dir =>
        let realSub ← IO.FS.realPath path
        unless realSub == realDir / name do
          throw (IO.userError s!"artifact-cache: directory {path} resolves outside {realDir}")
        out ← walkRegularFiles fuel path realSub relParts out
      | _ =>
        throw (IO.userError s!"artifact-cache: refusing symlink or non-regular entry: {path}")
    return out

private def admitTargetDir (realRepoRoot : System.FilePath) (target : CacheTarget) :
    IO System.FilePath := do
  match target with
  | .rootAcorn =>
    AcornArtifacts.ensureRegularDir "."
    let realDir ← IO.FS.realPath "."
    unless realDir == realRepoRoot / "lean" do
      throw (IO.userError "artifact-cache: lean/ resolves outside repository")
    if (← AcornArtifacts.symlinkMetadata? ".lake/package-overrides.json").isSome then
      throw (IO.userError "artifact-cache: unbound lean/.lake/package-overrides.json")
    return realDir
  | .localWorkspace wp =>
    let packagesDir : System.FilePath := "../packages"
    AcornArtifacts.ensureRegularDir packagesDir
    let realPackages ← IO.FS.realPath packagesDir
    unless realPackages == realRepoRoot / "packages" do
      throw (IO.userError "artifact-cache: ../packages resolves outside repository")
    let pkgDir : System.FilePath := wp.relFromLean
    AcornArtifacts.ensureRegularDir pkgDir
    let realPkg ← IO.FS.realPath pkgDir
    unless realPkg == realPackages / wp.dirName do
      throw (IO.userError s!"artifact-cache: {pkgDir} resolves outside {realPackages}")
    if (← AcornArtifacts.symlinkMetadata? (pkgDir / ".git")).isSome then
      throw (IO.userError s!"artifact-cache: local workspace package {pkgDir} contains nested .git")
    if (← AcornArtifacts.symlinkMetadata? (pkgDir / ".lake" / "package-overrides.json")).isSome then
      throw (IO.userError s!"artifact-cache: unbound {pkgDir}/.lake/package-overrides.json")
    return realPkg

private def hashPackageTrackedSources (pkgDir : System.FilePath) (tracked : Array String) :
    IO String := do
  let mut srcRels : Array String := #[]
  for rel in tracked do
    let p := System.FilePath.mk rel
    if p.extension == some "lean" || p.extension == some "c" || p.extension == some "h" then
      srcRels := srcRels.push rel
  srcRels := srcRels.qsort (· < ·)
  if srcRels.isEmpty then
    throw (IO.userError s!"artifact-cache: no tracked .lean/.c/.h sources under {pkgDir}")
  let paths := srcRels.map fun rel => pkgDir / System.FilePath.mk rel
  let hashes ← sha256Files paths
  let mut inventory := ""
  for h : i in [:srcRels.size] do
    let (_, digest) := hashes[i]!
    inventory := inventory ++ digest ++ "  " ++ srcRels[i] ++ "\n"
  return sha256String inventory

private def discoverTargetLocalPathDeps (target : CacheTarget) (manifestText : String) :
    IO (Array AcornModuleInventory.WorkspacePackage) := do
  let lock ← IO.ofExcept (Json.parse manifestText)
  let version ← IO.ofExcept (lock.getObjValAs? String "version")
  let rawPkgName ← IO.ofExcept (lock.getObjValAs? String "name")
  let packagesDir ← IO.ofExcept (lock.getObjValAs? String "packagesDir")
  let lakeDir ← IO.ofExcept (lock.getObjValAs? String "lakeDir")
  let packages ← IO.ofExcept (lock.getObjValAs? (Array Json) "packages")
  let mut rawEntriesRev : List AcornArtifacts.RawManifestEntry := []
  for entry in packages do
    let parsed ← IO.ofExcept (AcornArtifacts.parseRawManifestEntry entry)
    rawEntriesRev := parsed :: rawEntriesRev
  let localDeps ← IO.ofExcept ((validateSubpackageManifestLayout target version rawPkgName
    packagesDir lakeDir rawEntriesRev.reverse).mapError
      fun err => IO.userError s!"artifact-cache: {err}")
  return localDeps.toArray.qsort (fun a b => a.dirName < b.dirName)

private def computeDepsDigest (realRepoRoot : System.FilePath)
    (deps : Array AcornModuleInventory.WorkspacePackage) (requireClean : Bool) : IO String := do
  if deps.isEmpty then
    return sha256String ""
  let mut inventory := ""
  for depPkg in deps do
    let depTarget := CacheTarget.localWorkspace depPkg
    let depDir ← admitTargetDir realRepoRoot depTarget
    let depTracked ← AcornTrackedFiles.listTracked depDir depTarget.repoPrefix requireClean
    for fixed in #["lean-toolchain", "lakefile.toml", "lake-manifest.json"] do
      unless depTracked.contains fixed do
        throw (IO.userError
          s!"artifact-cache: dependency {depPkg.dirName} missing tracked {fixed}")
      let d ← sha256File (depDir / fixed)
      inventory := inventory ++ depPkg.dirName ++ "/" ++ fixed ++ " " ++ d ++ "\n"
    let depManifestText ← IO.FS.readFile (depDir / "lake-manifest.json")
    discard (discoverTargetLocalPathDeps depTarget depManifestText)
    let depSrc ← hashPackageTrackedSources depDir depTracked
    inventory := inventory ++ depPkg.dirName ++ "/sources " ++ depSrc ++ "\n"
  return sha256String inventory

def computeKeyInfo (target : CacheTarget) (requireClean : Bool) :
    IO (System.FilePath × Array String × CacheKeyInfo) := do
  let realRepoRoot ← verifiedRepoRoot
  let pkgDir ← admitTargetDir realRepoRoot target
  let tracked ← AcornTrackedFiles.listTracked pkgDir target.repoPrefix requireClean
  let tcFile := "lean-toolchain"
  let cfgFile := target.configFile
  let manFile := target.manifestFile
  for fixed in #[tcFile, cfgFile, manFile] do
    unless tracked.contains fixed do
      throw (IO.userError s!"artifact-cache: {target.name} missing tracked {fixed}")
  let toolchainSha256 ← sha256File (pkgDir / tcFile)
  match target with
  | .localWorkspace _ =>
    let rootTcSha ← sha256File (realRepoRoot / "lean" / "lean-toolchain")
    unless toolchainSha256 == rootTcSha do
      throw (IO.userError
        s!"artifact-cache: {target.name}/lean-toolchain differs from lean/lean-toolchain")
  | .rootAcorn => pure ()
  let configSha256 ← sha256File (pkgDir / cfgFile)
  let manifestSha256 ← sha256File (pkgDir / manFile)
  let sourcesSha256 ← hashPackageTrackedSources pkgDir tracked
  let manifestText ← IO.FS.readFile (pkgDir / manFile)
  let localDeps ← discoverTargetLocalPathDeps target manifestText
  let depsSha256 ← computeDepsDigest realRepoRoot localDeps requireClean
  let platform ← detectPlatform
  let hasLlvm := Lean.Internal.hasLLVMBackend ()
  let keyInfo : CacheKeyInfo := {
    package := target.name
    platform
    hasLlvm
    toolchainSha256
    configSha256
    manifestSha256
    sourcesSha256
    depsSha256
  }
  return (pkgDir, tracked, keyInfo)

private def isInsideOrEqual (parent child : System.FilePath) : Bool :=
  let p := parent.toString
  let c := child.toString
  c == p || c.startsWith (p ++ "/")

private def resolveNearestExisting : Nat → System.FilePath → List String → IO System.FilePath
  | 0, path, _ =>
    throw (IO.userError s!"artifact-cache: bundle path nesting depth exceeded: {path}")
  | fuel + 1, cur, tail => do
    if (← AcornArtifacts.symlinkMetadata? cur).isSome then
      let realBase ← IO.FS.realPath cur
      return tail.foldl (fun acc seg => acc / System.FilePath.mk seg) realBase
    else
      match cur.parent, cur.fileName with
      | some p, some name =>
        if p == cur then
          throw (IO.userError s!"artifact-cache: cannot resolve root of bundle path: {cur}")
        if name == "." || name == ".." then
          throw (IO.userError s!"artifact-cache: bundle path contains relative segment {name}")
        resolveNearestExisting fuel p (name :: tail)
      | _, _ =>
        throw (IO.userError s!"artifact-cache: cannot resolve ancestor of bundle path: {cur}")

private def requireValidBundlePath (bundleDir : System.FilePath) : IO Unit :=
  IO.ofExcept ((validateBundlePath bundleDir.toString).mapError
    fun err => IO.userError s!"artifact-cache: {err}")

private def ensureBundleOutsideRepo (realRepoRoot bundleDir : System.FilePath) : IO Unit := do
  requireValidBundlePath bundleDir
  let absCand ← if bundleDir.isAbsolute then
      pure bundleDir
    else
      pure ((← IO.currentDir) / bundleDir)
  let resolved ← resolveNearestExisting 128 absCand []
  if isInsideOrEqual realRepoRoot absCand || isInsideOrEqual realRepoRoot resolved then
    throw (IO.userError s!"artifact-cache: refusing bundle path inside Git repository: {bundleDir}")

private def ensureParentDirsNoSymlink (baseDir : System.FilePath) (relDirs : List String) :
    IO Unit := do
  let mut cur := baseDir
  for seg in relDirs do
    cur := cur / seg
    match ← AcornArtifacts.symlinkMetadata? cur with
    | none => IO.FS.createDir cur
    | some m =>
      unless m.type == .dir do
        throw (IO.userError s!"artifact-cache: refusing symlink or non-directory ancestor: {cur}")

private def copyRegularChecked (src dst : System.FilePath) : IO Unit := do
  let srcMeta ← src.symlinkMetadata
  unless srcMeta.type == .file do
    throw (IO.userError s!"artifact-cache: refusing non-regular copy source: {src}")
  if (← AcornArtifacts.symlinkMetadata? dst).isSome then
    throw (IO.userError s!"artifact-cache: refusing to overwrite existing path: {dst}")
  let bytes ← IO.FS.readBinFile src
  IO.FS.writeBinFile dst bytes

private def trackedModuleRelSet (tracked : Array String) : Std.HashSet String := Id.run do
  let mut out : Std.HashSet String := {}
  for rel in tracked do
    if rel.endsWith ".lean" && rel != "lakefile.lean" then
      out := out.insert (rel.dropEnd 5).toString
  return out

def packBundle (target : CacheTarget) (bundleDir : System.FilePath) : IO Unit := do
  requireValidBundlePath bundleDir
  let realRepoRoot ← verifiedRepoRoot
  ensureBundleOutsideRepo realRepoRoot bundleDir
  match ← AcornArtifacts.symlinkMetadata? bundleDir with
  | some m =>
    unless m.type == .dir do
      throw (IO.userError s!"artifact-cache: bundle path is not a regular directory: {bundleDir}")
    let existing ← bundleDir.readDir
    unless existing.isEmpty do
      throw (IO.userError
        s!"artifact-cache: refusing to overwrite non-empty immutable bundle directory: {bundleDir}")
  | none => pure ()
  let (pkgDir, tracked, keyInfo) ← computeKeyInfo target true
  let libDir ← AcornArtifacts.ensureNoSymlinkChain pkgDir [".lake", "build", "lib", "lean"] true
  let irDir ← AcornArtifacts.ensureNoSymlinkChain pkgDir [".lake", "build", "ir"] true
  let realLib ← IO.FS.realPath libDir
  let realIr ← IO.FS.realPath irDir
  let libFiles ← walkRegularFiles 32 libDir realLib ["lib", "lean"] #[]
  let irFiles ← walkRegularFiles 32 irDir realIr ["ir"] #[]
  let trackedMods := trackedModuleRelSet tracked
  let mut selected : Array (String × System.FilePath × Nat) := #[]
  for (rel, realPath, byteSize) in libFiles ++ irFiles do
    let parsed ← match admitArtifactRelPath rel with
      | .ok p => pure p
      | .error err =>
        throw (IO.userError s!"artifact-cache: unadmitted build artifact under {pkgDir}: {err}")
    unless trackedMods.contains parsed.moduleRel do
      throw (IO.userError
        s!"artifact-cache: refusing to pack untracked build artifact {rel} in {target.name}")
    selected := selected.push (rel, realPath, byteSize)
  selected := selected.qsort fun a b => strLt a.1 b.1
  if selected.isEmpty then
    throw (IO.userError s!"artifact-cache: no compiled artifacts found under {pkgDir}/.lake/build")
  let hashes ← sha256Files (selected.map fun x => x.2.1)
  let mut entries : Array ManifestEntry := #[]
  let mut totalBytes : Nat := 0
  for h : i in [:selected.size] do
    let (rel, _, byteSize) := selected[i]
    let (_, digest) := hashes[i]!
    entries := entries.push { sha256 := digest, sizeBytes := byteSize, relPath := rel }
    totalBytes := totalBytes + byteSize
  let entriesList := entries.toList
  IO.ofExcept ((checkManifestCompletenessFast keyInfo.hasLlvm entriesList).mapError
    fun err => IO.userError s!"artifact-cache: {err}")
  let contentKey := keyInfo.contentKey
  let manifest : CacheManifest := { keyInfo, contentKey, entries := entriesList }
  let rendered := manifest.render
  match CacheManifest.parse rendered with
  | .ok parsedBack =>
    unless parsedBack == manifest do
      throw (IO.userError "artifact-cache: rendered manifest failed self-parse round-trip")
  | .error err =>
    throw (IO.userError s!"artifact-cache: rendered manifest failed self-parse: {err}")
  let existedBefore := (← AcornArtifacts.symlinkMetadata? bundleDir).isSome
  if !existedBefore then
    IO.FS.createDirAll bundleDir
  let mut createdFiles := false
  let mut wroteManifest := false
  try
    AcornArtifacts.ensureRegularDir bundleDir
    let filesRoot := bundleDir / "files"
    IO.FS.createDir filesRoot
    createdFiles := true
    for (rel, realPath, _) in selected do
      let parsed ← IO.ofExcept (admitArtifactRelPath rel)
      let segs := parsed.segments
      ensureParentDirsNoSymlink filesRoot segs.dropLast
      copyRegularChecked realPath (filesRoot / rel)
    let manifestPath := bundleDir / "manifest.txt"
    if (← AcornArtifacts.symlinkMetadata? manifestPath).isSome then
      throw (IO.userError s!"artifact-cache: refusing to overwrite existing path: {manifestPath}")
    wroteManifest := true
    IO.FS.writeFile manifestPath rendered
    let manifestSha ← sha256File manifestPath
    unless manifestSha == sha256String rendered do
      throw (IO.userError "artifact-cache: SHA-256 disagreement between internal and openssl on manifest.txt")
    IO.println s!"artifact-cache: packed {entries.size} files ({totalBytes} bytes) for {target.name} into {bundleDir}"
    IO.println s!"content_key={contentKey}"
    IO.println s!"manifest_sha256={manifestSha}"
  catch err =>
    if !existedBefore then
      try IO.FS.removeDirAll bundleDir catch _ => pure ()
    else
      if wroteManifest then
        try IO.FS.removeFile (bundleDir / "manifest.txt") catch _ => pure ()
      if createdFiles then
        try IO.FS.removeDirAll (bundleDir / "files") catch _ => pure ()
    throw err

def verifyBundle (bundleDir : System.FilePath) (expectedManifestSha? expectedContentKey? : Option String) :
    IO (CacheManifest × String × Nat) := do
  requireValidBundlePath bundleDir
  if let some exp := expectedManifestSha? then
    unless isSha256Hex exp do
      throw (IO.userError s!"artifact-cache: malformed --expected-manifest-sha256: {exp}")
  if let some expKey := expectedContentKey? then
    unless isSha256Hex expKey do
      throw (IO.userError s!"artifact-cache: malformed --expected-content-key: {expKey}")
  AcornArtifacts.ensureRegularDir bundleDir
  let realBundle ← IO.FS.realPath bundleDir
  let topEntries ← bundleDir.readDir
  let mut topNames : Array String := #[]
  for entry in topEntries do
    topNames := topNames.push entry.fileName
  topNames := topNames.qsort (· < ·)
  unless topNames == #["files", "manifest.txt"] do
    throw (IO.userError
      s!"artifact-cache: bundle {bundleDir} root must contain exactly manifest.txt and files/ (found {topNames.toList})")
  let manifestPath ← AcornArtifacts.ensureNoSymlinkChain bundleDir ["manifest.txt"] false
  let filesRoot ← AcornArtifacts.ensureNoSymlinkChain bundleDir ["files"] true
  let realFiles ← IO.FS.realPath filesRoot
  unless realFiles == realBundle / "files" do
    throw (IO.userError s!"artifact-cache: bundle files directory resolves outside {bundleDir}")
  let actualManifestSha ← sha256File manifestPath
  if let some exp := expectedManifestSha? then
    unless actualManifestSha == exp do
      throw (IO.userError
        s!"artifact-cache: manifest.txt SHA-256 mismatch (got {actualManifestSha}, expected {exp})")
  let text ← IO.FS.readFile manifestPath
  unless actualManifestSha == sha256String text do
    throw (IO.userError "artifact-cache: SHA-256 mismatch between file bytes and parsed UTF-8 text")
  let manifest ← IO.ofExcept ((CacheManifest.parse text).mapError
    fun err => IO.userError s!"artifact-cache: invalid manifest.txt: {err}")
  if let some expKey := expectedContentKey? then
    unless manifest.contentKey == expKey do
      throw (IO.userError
        s!"artifact-cache: content_key mismatch (got {manifest.contentKey}, expected {expKey})")
  let diskFiles := (← walkRegularFiles 32 filesRoot realFiles [] #[]).qsort (fun a b => strLt a.1 b.1)
  let manifestArr := manifest.entries.toArray
  unless diskFiles.size == manifestArr.size do
    throw (IO.userError
      s!"artifact-cache: bundle file count mismatch (disk={diskFiles.size}, manifest={manifestArr.size})")
  let mut diskPaths : Array System.FilePath := #[]
  let mut totalBytes : Nat := 0
  for h : i in [:manifestArr.size] do
    let entry := manifestArr[i]
    let (diskRel, diskReal, diskSize) := diskFiles[i]!
    unless diskRel == entry.relPath do
      throw (IO.userError
        s!"artifact-cache: bundle file inventory differs from manifest (disk={diskRel}, manifest={entry.relPath})")
    unless diskSize == entry.sizeBytes do
      throw (IO.userError
        s!"artifact-cache: byte size mismatch for {entry.relPath} (disk={diskSize}, manifest={entry.sizeBytes})")
    diskPaths := diskPaths.push diskReal
    totalBytes := totalBytes + diskSize
  let actualHashes ← sha256Files diskPaths
  for h : i in [:manifestArr.size] do
    let entry := manifestArr[i]
    let (_, actualSha) := actualHashes[i]!
    unless actualSha == entry.sha256 do
      throw (IO.userError
        s!"artifact-cache: SHA-256 mismatch for {entry.relPath} (disk={actualSha}, manifest={entry.sha256})")
  return (manifest, actualManifestSha, totalBytes)

private def ensureContainedBuildSubdir (pkgDir realPkg : System.FilePath) (parts : List String) :
    IO System.FilePath := do
  let mut cur := pkgDir
  let mut expectedReal := realPkg
  for part in parts do
    cur := cur / part
    expectedReal := expectedReal / part
    match ← AcornArtifacts.symlinkMetadata? cur with
    | none => IO.FS.createDir cur
    | some m =>
      unless m.type == .dir do
        throw (IO.userError s!"artifact-cache: refusing symlink or non-directory path: {cur}")
    let actualReal ← IO.FS.realPath cur
    unless actualReal == expectedReal do
      throw (IO.userError s!"artifact-cache: directory {cur} resolves outside {realPkg}")
  return cur

private structure PreparedRestore where
  target : CacheTarget
  pkgDir : System.FilePath
  buildDir : System.FilePath
  buildLibDir : System.FilePath
  stageDir : System.FilePath
  dstLibLean : System.FilePath
  dstIr : System.FilePath
  oldLibLean : System.FilePath
  oldIr : System.FilePath
  hadLib : Bool
  hadIr : Bool
  manifest : CacheManifest
  actualManifestSha : String
  liveKey : String
  totalBytes : Nat

private structure SwappedRestore where
  prep : PreparedRestore
  movedOldLib : Bool
  movedOldIr : Bool
  installedLib : Bool
  installedIr : Bool

private def cleanupPreparedStage (prep : PreparedRestore) : IO Unit := do
  if (← AcornArtifacts.symlinkMetadata? prep.stageDir).isSome then
    try IO.FS.removeDirAll prep.stageDir catch _ => pure ()

private def rollbackSwappedRestore (sw : SwappedRestore) : IO Unit := do
  if sw.installedIr then
    try IO.FS.removeDirAll sw.prep.dstIr catch _ => pure ()
  if sw.installedLib then
    try IO.FS.removeDirAll sw.prep.dstLibLean catch _ => pure ()
  if sw.movedOldIr then
    try IO.FS.rename sw.prep.oldIr sw.prep.dstIr catch _ => pure ()
  if sw.movedOldLib then
    try IO.FS.rename sw.prep.oldLibLean sw.prep.dstLibLean catch _ => pure ()

private def finalizeSwappedRestore (sw : SwappedRestore) : IO Unit := do
  if sw.movedOldLib then
    IO.FS.removeDirAll sw.prep.oldLibLean
  if sw.movedOldIr then
    IO.FS.removeDirAll sw.prep.oldIr

private def prepareVerifiedRestore (target : CacheTarget) (bundleDir : System.FilePath)
    (manifest : CacheManifest) (actualManifestSha : String) (totalBytes : Nat) :
    IO PreparedRestore := do
  let (pkgDir, tracked, liveKeyInfo) ← computeKeyInfo target false
  let liveKey := liveKeyInfo.contentKey
  IO.ofExcept ((checkKeyCompatibility liveKeyInfo manifest.keyInfo liveKey manifest.contentKey).mapError
    fun err => IO.userError s!"artifact-cache: {err}")
  let trackedMods := trackedModuleRelSet tracked
  for entry in manifest.entries do
    let parsed ← IO.ofExcept ((admitArtifactRelPath entry.relPath).mapError
      fun err => IO.userError s!"artifact-cache: {err}")
    unless trackedMods.contains parsed.moduleRel do
      throw (IO.userError
        s!"artifact-cache: refusing to restore untracked build artifact {entry.relPath} into {target.name}")
  let realPkg ← IO.FS.realPath pkgDir
  let lakeDir ← ensureContainedBuildSubdir pkgDir realPkg [".lake"]
  let buildDir ← ensureContainedBuildSubdir pkgDir realPkg [".lake", "build"]
  let buildLibDir ← ensureContainedBuildSubdir pkgDir realPkg [".lake", "build", "lib"]
  let dstLibLean := buildLibDir / "lean"
  let dstIr := buildDir / "ir"
  let pid ← IO.Process.getPID
  let oldLibLean := buildLibDir / s!".lean.old.{pid}"
  let oldIr := buildDir / s!".ir.old.{pid}"
  let hadLib ← match ← AcornArtifacts.symlinkMetadata? dstLibLean with
    | none => pure false
    | some m =>
      unless m.type == .dir do
        throw (IO.userError s!"artifact-cache: refusing non-directory {dstLibLean}")
      pure true
  let hadIr ← match ← AcornArtifacts.symlinkMetadata? dstIr with
    | none => pure false
    | some m =>
      unless m.type == .dir do
        throw (IO.userError s!"artifact-cache: refusing non-directory {dstIr}")
      pure true
  if (← AcornArtifacts.symlinkMetadata? oldLibLean).isSome then
    throw (IO.userError s!"artifact-cache: backup directory already exists: {oldLibLean}")
  if (← AcornArtifacts.symlinkMetadata? oldIr).isSome then
    throw (IO.userError s!"artifact-cache: backup directory already exists: {oldIr}")
  let stageDir := lakeDir / s!".artifact-cache-stage.{pid}"
  if (← AcornArtifacts.symlinkMetadata? stageDir).isSome then
    throw (IO.userError s!"artifact-cache: staging directory already exists: {stageDir}")
  IO.FS.createDir stageDir
  try
    IO.FS.createDir (stageDir / "lib")
    IO.FS.createDir (stageDir / "lib" / "lean")
    IO.FS.createDir (stageDir / "ir")
    let filesRoot := bundleDir / "files"
    let mut stagedPaths : Array System.FilePath := #[]
    for entry in manifest.entries do
      let parsed ← IO.ofExcept (admitArtifactRelPath entry.relPath)
      let segs := parsed.segments
      ensureParentDirsNoSymlink stageDir segs.dropLast
      let dst := stageDir / entry.relPath
      copyRegularChecked (filesRoot / entry.relPath) dst
      stagedPaths := stagedPaths.push dst
    let stagedHashes ← sha256Files stagedPaths
    let manifestArr := manifest.entries.toArray
    for h : i in [:manifestArr.size] do
      let entry := manifestArr[i]
      let (stagedPath, stagedSha) := stagedHashes[i]!
      let stMeta ← stagedPath.symlinkMetadata
      unless stMeta.type == .file && stMeta.byteSize.toNat == entry.sizeBytes &&
          stagedSha == entry.sha256 do
        throw (IO.userError s!"artifact-cache: staged verification failed for {entry.relPath}")
    return {
      target, pkgDir, buildDir, buildLibDir, stageDir, dstLibLean, dstIr,
      oldLibLean, oldIr, hadLib, hadIr, manifest, actualManifestSha, liveKey, totalBytes
    }
  catch err =>
    if (← AcornArtifacts.symlinkMetadata? stageDir).isSome then
      try IO.FS.removeDirAll stageDir catch _ => pure ()
    throw err

private def swapPreparedRestore (prep : PreparedRestore) : IO SwappedRestore := do
  let mut movedOldLib := false
  let mut movedOldIr := false
  let mut installedLib := false
  let mut installedIr := false
  try
    if prep.hadLib then
      IO.FS.rename prep.dstLibLean prep.oldLibLean
      movedOldLib := true
    if prep.hadIr then
      IO.FS.rename prep.dstIr prep.oldIr
      movedOldIr := true
    IO.FS.rename (prep.stageDir / "lib" / "lean") prep.dstLibLean
    installedLib := true
    IO.FS.rename (prep.stageDir / "ir") prep.dstIr
    installedIr := true
    return { prep, movedOldLib, movedOldIr, installedLib, installedIr }
  catch err =>
    rollbackSwappedRestore { prep, movedOldLib, movedOldIr, installedLib, installedIr }
    throw err

def restoreBundle (target : CacheTarget) (bundleDir : System.FilePath) (expectedManifestSha : String) :
    IO Unit := do
  requireValidBundlePath bundleDir
  unless isSha256Hex expectedManifestSha do
    throw (IO.userError s!"artifact-cache: restore requires a 64-hex --expected-manifest-sha256")
  let (manifest, actualManifestSha, totalBytes) ←
    verifyBundle bundleDir (some expectedManifestSha) none
  let prep ← prepareVerifiedRestore target bundleDir manifest actualManifestSha totalBytes
  try
    let sw ← swapPreparedRestore prep
    finalizeSwappedRestore sw
  finally
    cleanupPreparedStage prep
  IO.println (s!"artifact-cache: restored {prep.manifest.entries.length} files ({prep.totalBytes} bytes) " ++
    s!"for {prep.target.name} into {prep.buildDir} (content_key={prep.liveKey}, manifest_sha256={prep.actualManifestSha})")

private def scopeTargets (scope : CacheScope) : IO (Array CacheTarget) := do
  let mut out : Array CacheTarget := #[]
  for pkgName in scope.packageNames do
    let some target := CacheTarget.ofName? pkgName
      | throw (IO.userError s!"artifact-cache: unknown scope member {pkgName}")
    out := out.push target
  return out

def computeWorkspaceKeyInfo (scope : CacheScope) (requireClean : Bool) : IO WorkspaceKeyInfo := do
  let targets ← scopeTargets scope
  let mut platform? : Option String := none
  let mut hasLlvm? : Option Bool := none
  let mut toolchain? : Option String := none
  let mut memberKeysRev : List WorkspaceMemberKey := []
  for target in targets do
    let (_, _, info) ← computeKeyInfo target requireClean
    match platform? with
    | none => platform? := some info.platform
    | some p =>
      unless p == info.platform do
        throw (IO.userError s!"artifact-cache: inconsistent host platform for {target.name}")
    match hasLlvm? with
    | none => hasLlvm? := some info.hasLlvm
    | some l =>
      unless l == info.hasLlvm do
        throw (IO.userError s!"artifact-cache: inconsistent LLVM backend flag for {target.name}")
    match toolchain? with
    | none => toolchain? := some info.toolchainSha256
    | some tc =>
      unless tc == info.toolchainSha256 do
        throw (IO.userError s!"artifact-cache: inconsistent lean-toolchain SHA-256 for {target.name}")
    memberKeysRev := { package := target.name, contentKey := info.contentKey } :: memberKeysRev
  let some platform := platform?
    | throw (IO.userError "artifact-cache: empty workspace cache scope")
  let some hasLlvm := hasLlvm?
    | throw (IO.userError "artifact-cache: empty workspace cache scope")
  let some toolchainSha256 := toolchain?
    | throw (IO.userError "artifact-cache: empty workspace cache scope")
  return {
    scope, platform, hasLlvm, toolchainSha256, memberKeys := memberKeysRev.reverse
  }

def packWorkspaceBundle (scope : CacheScope) (bundleDir : System.FilePath) : IO Unit := do
  requireValidBundlePath bundleDir
  let realRepoRoot ← verifiedRepoRoot
  ensureBundleOutsideRepo realRepoRoot bundleDir
  match ← AcornArtifacts.symlinkMetadata? bundleDir with
  | some m =>
    unless m.type == .dir do
      throw (IO.userError s!"artifact-cache: bundle path is not a regular directory: {bundleDir}")
    let existing ← bundleDir.readDir
    unless existing.isEmpty do
      throw (IO.userError
        s!"artifact-cache: refusing to overwrite non-empty immutable bundle directory: {bundleDir}")
  | none => pure ()
  let targets ← scopeTargets scope
  let wsKeyInfo ← computeWorkspaceKeyInfo scope true
  let existedBefore := (← AcornArtifacts.symlinkMetadata? bundleDir).isSome
  if !existedBefore then
    IO.FS.createDirAll bundleDir
  let mut createdPackages := false
  let mut wroteIndex := false
  try
    AcornArtifacts.ensureRegularDir bundleDir
    let packagesRoot := bundleDir / "packages"
    IO.FS.createDir packagesRoot
    createdPackages := true
    let mut membersRev : List WorkspaceMemberEntry := []
    let mut grandFiles : Nat := 0
    let mut grandBytes : Nat := 0
    for target in targets do
      let pkgBundleDir := packagesRoot / target.name
      packBundle target pkgBundleDir
      let (manifest, manifestSha, totalBytes) ← verifyBundle pkgBundleDir none none
      membersRev := {
        package := target.name
        contentKey := manifest.contentKey
        manifestSha256 := manifestSha
        fileCount := manifest.entries.length
        totalBytes
      } :: membersRev
      grandFiles := grandFiles + manifest.entries.length
      grandBytes := grandBytes + totalBytes
    let index : WorkspaceIndex := {
      scope := wsKeyInfo.scope
      platform := wsKeyInfo.platform
      hasLlvm := wsKeyInfo.hasLlvm
      toolchainSha256 := wsKeyInfo.toolchainSha256
      workspaceKey := wsKeyInfo.workspaceKey
      members := membersRev.reverse
    }
    let rendered := index.render
    match WorkspaceIndex.parse rendered with
    | .ok parsedBack =>
      unless parsedBack == index do
        throw (IO.userError "artifact-cache: rendered workspace-index.txt failed self-parse round-trip")
    | .error err =>
      throw (IO.userError s!"artifact-cache: rendered workspace-index.txt failed self-parse: {err}")
    let indexPath := bundleDir / "workspace-index.txt"
    if (← AcornArtifacts.symlinkMetadata? indexPath).isSome then
      throw (IO.userError s!"artifact-cache: refusing to overwrite existing path: {indexPath}")
    wroteIndex := true
    IO.FS.writeFile indexPath rendered
    let indexSha ← sha256File indexPath
    unless indexSha == sha256String rendered do
      throw (IO.userError
        "artifact-cache: SHA-256 disagreement between internal and openssl on workspace-index.txt")
    IO.println (s!"artifact-cache: packed workspace scope={scope.name} ({targets.size} packages, " ++
      s!"{grandFiles} files, {grandBytes} bytes) into {bundleDir}")
    IO.println s!"workspace_key={index.workspaceKey}"
    IO.println s!"index_sha256={indexSha}"
  catch err =>
    if !existedBefore then
      try IO.FS.removeDirAll bundleDir catch _ => pure ()
    else
      if wroteIndex then
        try IO.FS.removeFile (bundleDir / "workspace-index.txt") catch _ => pure ()
      if createdPackages then
        try IO.FS.removeDirAll (bundleDir / "packages") catch _ => pure ()
    throw err

def verifyWorkspaceBundle (bundleDir : System.FilePath)
    (expectedIndexSha? expectedWorkspaceKey? : Option String) :
    IO (WorkspaceIndex × String × Array (CacheTarget × System.FilePath × CacheManifest × String × Nat)) := do
  requireValidBundlePath bundleDir
  if let some exp := expectedIndexSha? then
    unless isSha256Hex exp do
      throw (IO.userError s!"artifact-cache: malformed --expected-index-sha256: {exp}")
  if let some expKey := expectedWorkspaceKey? then
    unless isSha256Hex expKey do
      throw (IO.userError s!"artifact-cache: malformed --expected-workspace-key: {expKey}")
  AcornArtifacts.ensureRegularDir bundleDir
  let realBundle ← IO.FS.realPath bundleDir
  let topEntries ← bundleDir.readDir
  let mut topNames : Array String := #[]
  for entry in topEntries do
    topNames := topNames.push entry.fileName
  topNames := topNames.qsort (· < ·)
  unless topNames == #["packages", "workspace-index.txt"] do
    throw (IO.userError
      s!"artifact-cache: workspace bundle {bundleDir} root must contain exactly packages/ and workspace-index.txt (found {topNames.toList})")
  let indexPath ← AcornArtifacts.ensureNoSymlinkChain bundleDir ["workspace-index.txt"] false
  let packagesRoot ← AcornArtifacts.ensureNoSymlinkChain bundleDir ["packages"] true
  let realPackages ← IO.FS.realPath packagesRoot
  unless realPackages == realBundle / "packages" do
    throw (IO.userError s!"artifact-cache: workspace bundle packages/ resolves outside {bundleDir}")
  let actualIndexSha ← sha256File indexPath
  if let some exp := expectedIndexSha? then
    unless actualIndexSha == exp do
      throw (IO.userError
        s!"artifact-cache: workspace-index.txt SHA-256 mismatch (got {actualIndexSha}, expected {exp})")
  let text ← IO.FS.readFile indexPath
  unless actualIndexSha == sha256String text do
    throw (IO.userError
      "artifact-cache: SHA-256 mismatch between workspace-index.txt bytes and parsed UTF-8 text")
  let index ← IO.ofExcept ((WorkspaceIndex.parse text).mapError
    fun err => IO.userError s!"artifact-cache: invalid workspace-index.txt: {err}")
  if let some expKey := expectedWorkspaceKey? then
    unless index.workspaceKey == expKey do
      throw (IO.userError
        s!"artifact-cache: workspace_key mismatch (got {index.workspaceKey}, expected {expKey})")
  let pkgEntries ← packagesRoot.readDir
  let mut pkgDirNames : Array String := #[]
  for entry in pkgEntries do
    pkgDirNames := pkgDirNames.push entry.fileName
  pkgDirNames := pkgDirNames.qsort (· < ·)
  let expectedPkgNames := index.scope.packageNames.toArray.qsort (· < ·)
  unless pkgDirNames == expectedPkgNames do
    throw (IO.userError
      s!"artifact-cache: workspace bundle packages/ inventory {pkgDirNames.toList} differs from scope {index.scope.name}")
  let mut verifiedMembers :
      Array (CacheTarget × System.FilePath × CacheManifest × String × Nat) := #[]
  for member in index.members do
    let some target := CacheTarget.ofName? member.package
      | throw (IO.userError s!"artifact-cache: unadmitted workspace member {member.package}")
    let pkgBundleDir ← AcornArtifacts.ensureNoSymlinkChain packagesRoot [member.package] true
    let realPkgBundle ← IO.FS.realPath pkgBundleDir
    unless realPkgBundle == realPackages / member.package do
      throw (IO.userError
        s!"artifact-cache: workspace member {member.package} resolves outside {packagesRoot}")
    let (manifest, manifestSha, totalBytes) ←
      verifyBundle pkgBundleDir (some member.manifestSha256) (some member.contentKey)
    unless manifest.keyInfo.package == member.package do
      throw (IO.userError
        s!"artifact-cache: workspace member {member.package} manifest names {manifest.keyInfo.package}")
    unless manifest.keyInfo.platform == index.platform &&
        manifest.keyInfo.hasLlvm == index.hasLlvm &&
        manifest.keyInfo.toolchainSha256 == index.toolchainSha256 do
      throw (IO.userError
        s!"artifact-cache: workspace member {member.package} environment disagrees with workspace-index.txt")
    unless manifest.entries.length == member.fileCount && totalBytes == member.totalBytes do
      throw (IO.userError
        s!"artifact-cache: workspace member {member.package} file/byte count disagrees with workspace-index.txt")
    verifiedMembers := verifiedMembers.push (target, pkgBundleDir, manifest, manifestSha, totalBytes)
  return (index, actualIndexSha, verifiedMembers)

def restoreWorkspaceBundle (scope : CacheScope) (bundleDir : System.FilePath)
    (expectedIndexSha : String) : IO Unit := do
  requireValidBundlePath bundleDir
  unless isSha256Hex expectedIndexSha do
    throw (IO.userError
      "artifact-cache: restore-workspace requires a 64-hex --expected-index-sha256")
  let (index, actualIndexSha, verifiedMembers) ←
    verifyWorkspaceBundle bundleDir (some expectedIndexSha) none
  unless index.scope == scope do
    throw (IO.userError
      s!"artifact-cache: workspace bundle scope {index.scope.name} differs from requested {scope.name}")
  let liveWsKey ← computeWorkspaceKeyInfo scope false
  unless liveWsKey.platform == index.platform &&
      liveWsKey.hasLlvm == index.hasLlvm &&
      liveWsKey.toolchainSha256 == index.toolchainSha256 &&
      liveWsKey.workspaceKey == index.workspaceKey do
    throw (IO.userError
      s!"artifact-cache: workspace bundle workspace_key {index.workspaceKey} differs from live workspace {liveWsKey.workspaceKey}")
  let mut prepared : Array PreparedRestore := #[]
  try
    for (target, pkgBundleDir, manifest, manifestSha, totalBytes) in verifiedMembers do
      let prep ← prepareVerifiedRestore target pkgBundleDir manifest manifestSha totalBytes
      prepared := prepared.push prep
    let mut swapped : Array SwappedRestore := #[]
    try
      for prep in prepared do
        let sw ← swapPreparedRestore prep
        swapped := swapped.push sw
    catch err =>
      for sw in swapped.reverse do
        rollbackSwappedRestore sw
      throw err
    for sw in swapped do
      finalizeSwappedRestore sw
  finally
    for prep in prepared do
      cleanupPreparedStage prep
  let totalFiles := prepared.foldl (fun acc p => acc + p.manifest.entries.length) 0
  let totalBytes := prepared.foldl (fun acc p => acc + p.totalBytes) 0
  IO.println (s!"artifact-cache: restored workspace scope={scope.name} ({prepared.size} packages, " ++
    s!"{totalFiles} files, {totalBytes} bytes, workspace_key={index.workspaceKey}, index_sha256={actualIndexSha})")

private structure ParsedCli where
  package? : Option String := none
  scope? : Option String := none
  bundle? : Option String := none
  expectedManifestSha? : Option String := none
  expectedContentKey? : Option String := none
  expectedIndexSha? : Option String := none
  expectedWorkspaceKey? : Option String := none

private def parseFlags : List String → ParsedCli → Except String ParsedCli
  | [], acc => .ok acc
  | "--package" :: v :: rest, acc =>
    if acc.package?.isSome then .error "duplicate --package option"
    else parseFlags rest { acc with package? := some v }
  | "--scope" :: v :: rest, acc =>
    if acc.scope?.isSome then .error "duplicate --scope option"
    else parseFlags rest { acc with scope? := some v }
  | "--bundle" :: v :: rest, acc =>
    if acc.bundle?.isSome then .error "duplicate --bundle option"
    else parseFlags rest { acc with bundle? := some v }
  | "--expected-manifest-sha256" :: v :: rest, acc =>
    if acc.expectedManifestSha?.isSome then .error "duplicate --expected-manifest-sha256 option"
    else parseFlags rest { acc with expectedManifestSha? := some v }
  | "--expected-content-key" :: v :: rest, acc =>
    if acc.expectedContentKey?.isSome then .error "duplicate --expected-content-key option"
    else parseFlags rest { acc with expectedContentKey? := some v }
  | "--expected-index-sha256" :: v :: rest, acc =>
    if acc.expectedIndexSha?.isSome then .error "duplicate --expected-index-sha256 option"
    else parseFlags rest { acc with expectedIndexSha? := some v }
  | "--expected-workspace-key" :: v :: rest, acc =>
    if acc.expectedWorkspaceKey?.isSome then .error "duplicate --expected-workspace-key option"
    else parseFlags rest { acc with expectedWorkspaceKey? := some v }
  | flag :: _, _ => .error s!"unsupported or incomplete option: {flag}"

private def requireTarget (pkg? : Option String) : IO CacheTarget := do
  let some name := pkg?
    | throw (IO.userError "artifact-cache: missing required --package <name>")
  let some target := CacheTarget.ofName? name
    | throw (IO.userError
        s!"artifact-cache: unsupported package {name} (expected acorn or local packages/* member)")
  return target

private def requireScope (scope? : Option String) : IO CacheScope := do
  let some name := scope?
    | throw (IO.userError "artifact-cache: missing required --scope <layer01|all>")
  let some scope := CacheScope.ofName? name
    | throw (IO.userError s!"artifact-cache: unsupported scope {name} (expected layer01 or all)")
  return scope

private def requireBundle (bundle? : Option String) : IO System.FilePath := do
  let some path := bundle?
    | throw (IO.userError "artifact-cache: missing required --bundle <dir>")
  let bundleDir : System.FilePath := path
  requireValidBundlePath bundleDir
  return bundleDir

def run (args : List String) : IO Unit := do
  unless sha256VectorsHold do
    throw (IO.userError "artifact-cache: internal SHA-256 self-check failed")
  match args with
  | "key" :: rest =>
    let cli ← IO.ofExcept ((parseFlags rest {}).mapError IO.userError)
    unless cli.scope?.isNone && cli.bundle?.isNone && cli.expectedManifestSha?.isNone &&
        cli.expectedContentKey?.isNone && cli.expectedIndexSha?.isNone &&
        cli.expectedWorkspaceKey?.isNone do
      throw (IO.userError "usage: acorn-gates artifact-cache key --package <name>")
    let target ← requireTarget cli.package?
    let (_, _, info) ← computeKeyInfo target false
    IO.print info.preimage
    IO.println s!"content_key {info.contentKey}"
  | "pack" :: rest =>
    let cli ← IO.ofExcept ((parseFlags rest {}).mapError IO.userError)
    unless cli.scope?.isNone && cli.expectedManifestSha?.isNone && cli.expectedContentKey?.isNone &&
        cli.expectedIndexSha?.isNone && cli.expectedWorkspaceKey?.isNone do
      throw (IO.userError "usage: acorn-gates artifact-cache pack --package <name> --bundle <dir>")
    let target ← requireTarget cli.package?
    let bundleDir ← requireBundle cli.bundle?
    packBundle target bundleDir
  | "verify" :: rest =>
    let cli ← IO.ofExcept ((parseFlags rest {}).mapError IO.userError)
    unless cli.package?.isNone && cli.scope?.isNone && cli.expectedIndexSha?.isNone &&
        cli.expectedWorkspaceKey?.isNone do
      throw (IO.userError
        "usage: acorn-gates artifact-cache verify --bundle <dir> [--expected-manifest-sha256 <sha>] [--expected-content-key <key>]")
    let bundleDir ← requireBundle cli.bundle?
    let (manifest, manifestSha, totalBytes) ←
      verifyBundle bundleDir cli.expectedManifestSha? cli.expectedContentKey?
    IO.println (s!"artifact-cache: verified {manifest.entries.length} files ({totalBytes} bytes) " ++
      s!"for {manifest.keyInfo.package} (content_key={manifest.contentKey}, manifest_sha256={manifestSha})")
  | "restore" :: rest =>
    let cli ← IO.ofExcept ((parseFlags rest {}).mapError IO.userError)
    unless cli.scope?.isNone && cli.expectedContentKey?.isNone && cli.expectedIndexSha?.isNone &&
        cli.expectedWorkspaceKey?.isNone do
      throw (IO.userError
        "usage: acorn-gates artifact-cache restore --package <name> --bundle <dir> --expected-manifest-sha256 <sha>")
    let target ← requireTarget cli.package?
    let bundleDir ← requireBundle cli.bundle?
    let some expectedSha := cli.expectedManifestSha?
      | throw (IO.userError "artifact-cache: restore requires --expected-manifest-sha256 <64hex>")
    restoreBundle target bundleDir expectedSha
  | "workspace-key" :: rest =>
    let cli ← IO.ofExcept ((parseFlags rest {}).mapError IO.userError)
    unless cli.package?.isNone && cli.bundle?.isNone && cli.expectedManifestSha?.isNone &&
        cli.expectedContentKey?.isNone && cli.expectedIndexSha?.isNone &&
        cli.expectedWorkspaceKey?.isNone do
      throw (IO.userError "usage: acorn-gates artifact-cache workspace-key --scope <layer01|all>")
    let scope ← requireScope cli.scope?
    let info ← computeWorkspaceKeyInfo scope false
    IO.print info.preimage
    IO.println s!"workspace_key {info.workspaceKey}"
  | "pack-workspace" :: rest =>
    let cli ← IO.ofExcept ((parseFlags rest {}).mapError IO.userError)
    unless cli.package?.isNone && cli.expectedManifestSha?.isNone &&
        cli.expectedContentKey?.isNone && cli.expectedIndexSha?.isNone &&
        cli.expectedWorkspaceKey?.isNone do
      throw (IO.userError
        "usage: acorn-gates artifact-cache pack-workspace --scope <layer01|all> --bundle <dir>")
    let scope ← requireScope cli.scope?
    let bundleDir ← requireBundle cli.bundle?
    packWorkspaceBundle scope bundleDir
  | "verify-workspace" :: rest =>
    let cli ← IO.ofExcept ((parseFlags rest {}).mapError IO.userError)
    unless cli.package?.isNone && cli.scope?.isNone && cli.expectedManifestSha?.isNone &&
        cli.expectedContentKey?.isNone do
      throw (IO.userError
        "usage: acorn-gates artifact-cache verify-workspace --bundle <dir> [--expected-index-sha256 <sha>] [--expected-workspace-key <key>]")
    let bundleDir ← requireBundle cli.bundle?
    let (index, indexSha, members) ←
      verifyWorkspaceBundle bundleDir cli.expectedIndexSha? cli.expectedWorkspaceKey?
    let totalFiles := members.foldl (fun acc m => acc + m.2.2.1.entries.length) 0
    let totalBytes := members.foldl (fun acc m => acc + m.2.2.2.2) 0
    IO.println (s!"artifact-cache: verified workspace scope={index.scope.name} " ++
      s!"({members.size} packages, {totalFiles} files, {totalBytes} bytes, " ++
      s!"workspace_key={index.workspaceKey}, index_sha256={indexSha})")
  | "restore-workspace" :: rest =>
    let cli ← IO.ofExcept ((parseFlags rest {}).mapError IO.userError)
    unless cli.package?.isNone && cli.expectedManifestSha?.isNone &&
        cli.expectedContentKey?.isNone && cli.expectedWorkspaceKey?.isNone do
      throw (IO.userError
        "usage: acorn-gates artifact-cache restore-workspace --scope <layer01|all> --bundle <dir> --expected-index-sha256 <sha>")
    let scope ← requireScope cli.scope?
    let bundleDir ← requireBundle cli.bundle?
    let some expectedSha := cli.expectedIndexSha?
      | throw (IO.userError
          "artifact-cache: restore-workspace requires --expected-index-sha256 <64hex>")
    restoreWorkspaceBundle scope bundleDir expectedSha
  | _ =>
    throw (IO.userError
      "usage: acorn-gates artifact-cache (key|pack|verify|restore|workspace-key|pack-workspace|verify-workspace|restore-workspace) ...")

private theorem selfCheck_cacheTargets :
    (CacheTarget.ofName? "acorn").map (·.configFile) = some "lakefile.lean" ∧
    (CacheTarget.ofName? "acorn-contracts-exec").map (·.configFile) = some "lakefile.toml" ∧
    (CacheTarget.ofName? "acorn-contracts-verif").map (·.repoPrefix) =
      some "packages/acorn-contracts-verif/" ∧
    (CacheTarget.ofName? "acorn-worlds").map (·.relFromLean) = some "../packages/acorn-worlds" ∧
    (CacheTarget.ofName? "acorn-primitives").map (·.name) = some "acorn-primitives" ∧
    (CacheTarget.ofName? "mathlib").isNone = true ∧
    (CacheTarget.ofName? "../evil").isNone = true ∧
    (validateTargetLocalPathDep .rootAcorn "acorn-primitives" "../packages/acorn-primitives").isOk = true ∧
    (validateTargetLocalPathDep .rootAcorn "acorn-primitives" "../acorn-primitives").isOk = false ∧
    (match CacheTarget.ofName? "acorn-primitives" with
      | some t => (validateTargetLocalPathDep t "acorn-contracts-exec" "../acorn-contracts-exec").isOk
      | none => false) = true ∧
    (match CacheTarget.ofName? "acorn-primitives" with
      | some t => (validateTargetLocalPathDep t "acorn-primitives" "../acorn-primitives").isOk
      | none => false) = false ∧
    (match CacheTarget.ofName? "acorn-primitives" with
      | some t => (validateTargetLocalPathDep t "acorn-contracts-exec" "/tmp/evil").isOk
      | none => false) = false := by
  decide

private theorem selfCheck_admitArtifactRelPath_allow :
    (admitArtifactRelPath "lib/lean/A/M.olean").isOk = true ∧
    (admitArtifactRelPath "lib/lean/A/M.olean.server").isOk = true ∧
    (admitArtifactRelPath "lib/lean/A/M.olean.private").isOk = true ∧
    (admitArtifactRelPath "lib/lean/A/M.olean.hash").isOk = true ∧
    (admitArtifactRelPath "lib/lean/A/M.ir.sig").isOk = true ∧
    (admitArtifactRelPath "lib/lean/A/M.ir").isOk = true ∧
    (admitArtifactRelPath "lib/lean/A/M.ilean").isOk = true ∧
    (admitArtifactRelPath "lib/lean/A/M.trace").isOk = true ∧
    (admitArtifactRelPath "ir/A/M.c").isOk = true ∧
    (admitArtifactRelPath "ir/A/M.bc").isOk = true ∧
    (admitArtifactRelPath "ir/A/M.c.o.export").isOk = true ∧
    (admitArtifactRelPath "ir/A/M.c.o.export.trace").isOk = true ∧
    (admitArtifactRelPath "ir/A/M.setup.json").isOk = true := by
  decide

private theorem selfCheck_admitArtifactRelPath_refuse :
    (admitArtifactRelPath "ir/A/M.bc.o").isOk = false ∧
    (admitArtifactRelPath "ir/A/M.bc.o.trace").isOk = false ∧
    (admitArtifactRelPath "ir/A/M.evil.trace").isOk = false ∧
    (admitArtifactRelPath "../lib/lean/A/M.olean").isOk = false ∧
    (admitArtifactRelPath "lib/lean/../A/M.olean").isOk = false ∧
    (admitArtifactRelPath "/lib/lean/A/M.olean").isOk = false ∧
    (admitArtifactRelPath "lib/lean/.hidden/M.olean").isOk = false ∧
    (admitArtifactRelPath "lib/lean/A/.olean").isOk = false ∧
    (admitArtifactRelPath "lib/lean/A/M.sh").isOk = false ∧
    (admitArtifactRelPath "bin/acorn-core").isOk = false ∧
    (admitArtifactRelPath "lib/lean/A\\M.olean").isOk = false := by
  decide

private theorem selfCheck_sha256HexAndNat :
    isSha256Hex "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef" = true ∧
    isSha256Hex "0123456789ABCDEF0123456789abcdef0123456789abcdef0123456789abcdef" = false ∧
    isSha256Hex "0123456789abcdef" = false ∧
    isSafePlatform "Darwin-arm64" = true ∧
    isSafePlatform "Linux-x86_64" = true ∧
    isSafePlatform "../evil" = false ∧
    natToDecimal 0 = "0" ∧
    natToDecimal 4096 = "4096" ∧
    parseNatDecimal "4096" = some 4096 ∧
    parseNatDecimal "-1" = none := by
  decide

private theorem selfCheck_manifestRoundTrip :
    let h0 := "a0"
    let h1 := "b1"
    let check2 : String → Bool := fun s => s.length == 2
    let fakeHash : String → String := fun _ => h1
    let noComp : Bool → List ManifestEntry → Except String Unit := fun _ _ => .ok ()
    let keyInfo : CacheKeyInfo := {
      package := "acorn-primitives"
      platform := "D-a"
      hasLlvm := false
      toolchainSha256 := h0
      configSha256 := h0
      manifestSha256 := h0
      sourcesSha256 := h0
      depsSha256 := h0
    }
    let entries : List ManifestEntry := [
      { sha256 := h0, sizeBytes := 1, relPath := "ir/A.c" },
      { sha256 := h0, sizeBytes := 2, relPath := "lib/lean/A.olean" }
    ]
    let good : CacheManifest := { keyInfo, contentKey := h1, entries }
    (CacheManifest.parseLinesWithCheck check2 fakeHash noComp good.renderLines).toOption = some good ∧
    (checkKeyCompatibility keyInfo keyInfo h1 h1).isOk = true ∧
    (checkKeyCompatibility keyInfo { keyInfo with platform := "L-x" } h1 h1).isOk = false ∧
    (checkKeyCompatibility keyInfo { keyInfo with sourcesSha256 := h1 } h1 h1).isOk = false := by
  decide

private theorem selfCheck_manifestParseRefusals :
    let h0 := "a0"
    let h1 := "b1"
    let check2 : String → Bool := fun s => s.length == 2
    let fakeHash : String → String := fun _ => h1
    let noComp : Bool → List ManifestEntry → Except String Unit := fun _ _ => .ok ()
    let keyInfo : CacheKeyInfo := {
      package := "acorn-primitives"
      platform := "D-a"
      hasLlvm := false
      toolchainSha256 := h0
      configSha256 := h0
      manifestSha256 := h0
      sourcesSha256 := h0
      depsSha256 := h0
    }
    let entries : List ManifestEntry := [
      { sha256 := h0, sizeBytes := 1, relPath := "ir/A.c" },
      { sha256 := h0, sizeBytes := 2, relPath := "lib/lean/A.olean" }
    ]
    let good : CacheManifest := { keyInfo, contentKey := h1, entries }
    let badKey : CacheManifest := { good with contentKey := h0 }
    let badPkg : CacheManifest := { good with keyInfo := { keyInfo with package := "mathlib" } }
    (CacheManifest.parseLinesWithCheck check2 fakeHash noComp badKey.renderLines).isOk = false ∧
    (CacheManifest.parseLinesWithCheck check2 fakeHash noComp badPkg.renderLines).isOk = false ∧
    (CacheManifest.parseLinesWithCheck check2 fakeHash noComp (good.renderLines.take 5)).isOk = false := by
  decide

private theorem selfCheck_manifestCompleteness_missing :
    let h0 := "a0"
    let check2 : String → Bool := fun s => s.length == 2
    let checkComp (hasLlvm : Bool) (es : List ManifestEntry) :=
      let ps := es.map (·.relPath)
      checkManifestCompletenessUsing check2 hasLlvm es (fun p => ps.contains p)
    let completeEntries : List ManifestEntry := [
      { sha256 := h0, sizeBytes := 1, relPath := "ir/A.c" },
      { sha256 := h0, sizeBytes := 2, relPath := "ir/A.c.o.export" },
      { sha256 := h0, sizeBytes := 3, relPath := "ir/A.c.o.export.trace" },
      { sha256 := h0, sizeBytes := 4, relPath := "lib/lean/A.ilean" },
      { sha256 := h0, sizeBytes := 5, relPath := "lib/lean/A.ir" },
      { sha256 := h0, sizeBytes := 6, relPath := "lib/lean/A.ir.sig" },
      { sha256 := h0, sizeBytes := 7, relPath := "lib/lean/A.olean" },
      { sha256 := h0, sizeBytes := 8, relPath := "lib/lean/A.olean.private" },
      { sha256 := h0, sizeBytes := 9, relPath := "lib/lean/A.olean.server" },
      { sha256 := h0, sizeBytes := 1, relPath := "lib/lean/A.trace" }
    ]
    let missingServer := completeEntries.filter (·.relPath != "lib/lean/A.olean.server")
    let missingTrace := completeEntries.filter (·.relPath != "ir/A.c.o.export.trace")
    (checkComp false completeEntries).isOk = true ∧
    (checkComp false completeEntries.reverse).isOk = false ∧
    (checkComp false missingServer).isOk = false ∧
    (checkComp false missingTrace).isOk = false ∧
    (checkComp true completeEntries).isOk = false := by
  decide

private theorem selfCheck_manifestCompleteness_orphans :
    let h0 := "a0"
    let check2 : String → Bool := fun s => s.length == 2
    let checkComp (hasLlvm : Bool) (es : List ManifestEntry) :=
      let ps := es.map (·.relPath)
      checkManifestCompletenessUsing check2 hasLlvm es (fun p => ps.contains p)
    let completeEntries : List ManifestEntry := [
      { sha256 := h0, sizeBytes := 1, relPath := "ir/A.c" },
      { sha256 := h0, sizeBytes := 2, relPath := "ir/A.c.o.export" },
      { sha256 := h0, sizeBytes := 3, relPath := "ir/A.c.o.export.trace" },
      { sha256 := h0, sizeBytes := 4, relPath := "lib/lean/A.ilean" },
      { sha256 := h0, sizeBytes := 5, relPath := "lib/lean/A.ir" },
      { sha256 := h0, sizeBytes := 6, relPath := "lib/lean/A.ir.sig" },
      { sha256 := h0, sizeBytes := 7, relPath := "lib/lean/A.olean" },
      { sha256 := h0, sizeBytes := 8, relPath := "lib/lean/A.olean.private" },
      { sha256 := h0, sizeBytes := 9, relPath := "lib/lean/A.olean.server" },
      { sha256 := h0, sizeBytes := 1, relPath := "lib/lean/A.trace" }
    ]
    let orphanTrace := completeEntries ++ [{ sha256 := h0, sizeBytes := 5, relPath := "lib/lean/B.trace" }]
    let orphanIrC := completeEntries.take 3 ++
      [{ sha256 := h0, sizeBytes := 1, relPath := "ir/B.c" }] ++ completeEntries.drop 3
    let orphanIrSetup := completeEntries.take 3 ++
      [{ sha256 := h0, sizeBytes := 1, relPath := "ir/B.setup.json" }] ++ completeEntries.drop 3
    (checkComp false orphanTrace).isOk = false ∧
    (checkComp false orphanIrC).isOk = false ∧
    (checkComp false orphanIrSetup).isOk = false := by
  decide

private theorem selfCheck_manifestCompleteness_llvm :
    let h0 := "a0"
    let check2 : String → Bool := fun s => s.length == 2
    let checkComp (hasLlvm : Bool) (es : List ManifestEntry) :=
      let ps := es.map (·.relPath)
      checkManifestCompletenessUsing check2 hasLlvm es (fun p => ps.contains p)
    let completeEntries : List ManifestEntry := [
      { sha256 := h0, sizeBytes := 1, relPath := "ir/A.c" },
      { sha256 := h0, sizeBytes := 2, relPath := "ir/A.c.o.export" },
      { sha256 := h0, sizeBytes := 3, relPath := "ir/A.c.o.export.trace" },
      { sha256 := h0, sizeBytes := 4, relPath := "lib/lean/A.ilean" },
      { sha256 := h0, sizeBytes := 5, relPath := "lib/lean/A.ir" },
      { sha256 := h0, sizeBytes := 6, relPath := "lib/lean/A.ir.sig" },
      { sha256 := h0, sizeBytes := 7, relPath := "lib/lean/A.olean" },
      { sha256 := h0, sizeBytes := 8, relPath := "lib/lean/A.olean.private" },
      { sha256 := h0, sizeBytes := 9, relPath := "lib/lean/A.olean.server" },
      { sha256 := h0, sizeBytes := 1, relPath := "lib/lean/A.trace" }
    ]
    let unexpectedBc := [{ sha256 := h0, sizeBytes := 1, relPath := "ir/A.bc" }] ++ completeEntries
    let unexpectedBcHash := [{ sha256 := h0, sizeBytes := 1, relPath := "ir/A.bc.hash" }] ++ completeEntries
    let llvmGood := [
      { sha256 := h0, sizeBytes := 1, relPath := "ir/A.bc" },
      { sha256 := h0, sizeBytes := 2, relPath := "ir/A.bc.hash" }
    ] ++ completeEntries
    (checkComp false unexpectedBc).isOk = false ∧
    (checkComp false unexpectedBcHash).isOk = false ∧
    (checkComp true llvmGood).isOk = true := by
  decide

private theorem selfCheck_subpackageManifestLayout :
    let rev40 := "8e4ca6a38246fffc122cbfeabb409945ddd23959"
    let goodExecPath : AcornArtifacts.RawManifestEntry := {
      rawName := "«acorn-contracts-exec»"
      entryType := "path"
      dir? := some "../acorn-contracts-exec"
      copy? := some false
      configFile := "lakefile.toml"
      manifestFile := "lake-manifest.json"
      subDirIsNull := true
    }
    let goodGit : AcornArtifacts.RawManifestEntry := {
      rawName := "regula"
      entryType := "git"
      rev? := some rev40
      configFile := "lakefile.toml"
      manifestFile := "lake-manifest.json"
      subDirIsNull := true
    }
    let primTarget := CacheTarget.ofName? "acorn-primitives"
    let execTarget := CacheTarget.ofName? "acorn-contracts-exec"
    (match execTarget with
      | some t => (validateSubpackageManifestLayout t "1.3.0" "«acorn-contracts-exec»" ".lake/packages" ".lake" []).isOk
      | none => false) = true ∧
    (match primTarget with
      | some t =>
        (validateSubpackageManifestLayout t "1.3.0" "«acorn-primitives»" "../../lean/.lake/packages" ".lake"
          [goodExecPath, goodGit]).isOk
      | none => false) = true ∧
    (match primTarget with
      | some t =>
        (validateSubpackageManifestLayout t "1.2.0" "«acorn-primitives»" "../../lean/.lake/packages" ".lake"
          [goodExecPath]).isOk
      | none => false) = false ∧
    (match primTarget with
      | some t =>
        (validateSubpackageManifestLayout t "1.3.0" "«acorn-primitives»" ".lake/packages" ".lake"
          [goodExecPath]).isOk
      | none => false) = false ∧
    (match primTarget with
      | some t =>
        (validateSubpackageManifestLayout t "1.3.0" "«acorn-worlds»" "../../lean/.lake/packages" ".lake"
          [goodExecPath]).isOk
      | none => false) = false ∧
    (match primTarget with
      | some t =>
        (validateSubpackageManifestLayout t "1.3.0" "«acorn-primitives»" "../../lean/.lake/packages" ".lake"
          [{ goodExecPath with copy? := some true }]).isOk
      | none => false) = false ∧
    (match primTarget with
      | some t =>
        (validateSubpackageManifestLayout t "1.3.0" "«acorn-primitives»" "../../lean/.lake/packages" ".lake"
          [{ goodGit with rev? := some "not-a-sha" }]).isOk
      | none => false) = false ∧
    (match primTarget with
      | some t =>
        (validateSubpackageManifestLayout t "1.3.0" "«acorn-primitives»" "../../lean/.lake/packages" ".lake"
          [{ goodGit with subDirIsNull := false }]).isOk
      | none => false) = false ∧
    (match primTarget with
      | some t =>
        (validateSubpackageManifestLayout t "1.3.0" "«acorn-primitives»" "../../lean/.lake/packages" ".lake"
          [goodExecPath, goodExecPath]).isOk
      | none => false) = false := by
  decide

private theorem localWorkspacePackageByDir_some_spec (dirName : String)
    (depPkg : AcornModuleInventory.WorkspacePackage)
    (h : AcornModuleInventory.localWorkspacePackageByDir? dirName = some depPkg) :
    depPkg ∈ AcornModuleInventory.localWorkspacePackages ∧ depPkg.dirName = dirName := by
  unfold AcornModuleInventory.localWorkspacePackageByDir? at h
  have hBeq := List.find?_some h
  exact ⟨List.mem_of_find?_eq_some h, beq_iff_eq.mp hBeq⟩

theorem validateTargetLocalPathDep_iff (target : CacheTarget)
    (dirName relDir : String) (depPkg : AcornModuleInventory.WorkspacePackage) :
    validateTargetLocalPathDep target dirName relDir = .ok depPkg ↔
      AcornModuleInventory.localWorkspacePackageByDir? dirName = some depPkg ∧
      relDir = target.expectedDepRelDir depPkg ∧
      depPkg.dirName ≠ target.name := by
  unfold validateTargetLocalPathDep
  constructor
  · intro h
    cases hwp : AcornModuleInventory.localWorkspacePackageByDir? dirName with
    | none => simp [hwp] at h
    | some found =>
      simp only [hwp] at h
      by_cases hrel : (relDir != target.expectedDepRelDir found) = true
      · simp [hrel] at h
      · by_cases hself : (found.dirName == target.name) = true
        · simp [hrel, hself] at h
        · simp only [hrel, hself, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at h
          subst h
          have hRelEq : relDir = target.expectedDepRelDir found := by
            cases heq : (relDir == target.expectedDepRelDir found) with
            | true => exact beq_iff_eq.mp heq
            | false => simp [bne, heq] at hrel
          have hSelfNe : found.dirName ≠ target.name := by
            intro hEq
            simp [hEq] at hself
          exact ⟨rfl, hRelEq, hSelfNe⟩
  · rintro ⟨hwp, hrel, hself⟩
    have hSelfFalse : (depPkg.dirName == target.name) = false := by
      cases hc : (depPkg.dirName == target.name) with
      | false => rfl
      | true => exact False.elim (hself (beq_iff_eq.mp hc))
    simp [hwp, hrel, hSelfFalse]

private theorem filterMap_snd_dirName_sublist
    (pairs : List (AcornArtifacts.LockedPackageSpec × Option AcornModuleInventory.WorkspacePackage))
    (hMatch : ∀ p ∈ pairs, ∀ dep, p.2 = some dep → dep.dirName = p.1.dirName) :
    ((pairs.filterMap Prod.snd).map (·.dirName)).Sublist (pairs.map (fun p => p.1.dirName)) := by
  induction pairs with
  | nil => exact List.Sublist.slnil
  | cons p rest ih =>
    have ih' := ih (fun q hq => hMatch q (List.mem_cons_of_mem p hq))
    cases h2 : p.2 with
    | none =>
      simpa [List.filterMap, h2] using List.Sublist.cons p.1.dirName ih'
    | some dep =>
      have hEq : dep.dirName = p.1.dirName := hMatch p List.mem_cons_self dep h2
      simpa [List.filterMap, h2, hEq] using List.Sublist.cons_cons p.1.dirName ih'

theorem validateSubpackageManifestLayout_ok_invariants (target : CacheTarget)
    (version rawPkgName packagesDir lakeDir : String)
    (rawEntries : List AcornArtifacts.RawManifestEntry)
    (deps : List AcornModuleInventory.WorkspacePackage) :
    validateSubpackageManifestLayout target version rawPkgName packagesDir lakeDir rawEntries =
        .ok deps →
      version = "1.3.0" ∧
      lakeDir = ".lake" ∧
      packagesDir = target.expectedPackagesDir ∧
      AcornArtifacts.unescapePkgName rawPkgName = target.name ∧
      (rawEntries.map (fun e => AcornArtifacts.unescapePkgName e.rawName)).Nodup ∧
      (deps.map (·.dirName)).Nodup ∧
      (∀ entry ∈ rawEntries,
        AcornArtifacts.isSafeComponent (AcornArtifacts.unescapePkgName entry.rawName) = true ∧
        AcornArtifacts.isSafeComponent entry.configFile = true ∧
        AcornArtifacts.isSafeComponent entry.manifestFile = true ∧
        entry.subDirIsNull = true ∧
        ((entry.entryType = "git" ∧
            entry.dir? = none ∧
            entry.copy? = none ∧
            ∃ rev, entry.rev? = some rev ∧ AcornArtifacts.isHex40 rev = true) ∨
         (entry.entryType = "path" ∧
            entry.rev? = none ∧
            entry.configFile = "lakefile.toml" ∧
            entry.manifestFile = "lake-manifest.json" ∧
            entry.copy? ≠ some true ∧
            ∃ relDir depPkg,
              entry.dir? = some relDir ∧
              AcornModuleInventory.localWorkspacePackageByDir?
                (AcornArtifacts.unescapePkgName entry.rawName) = some depPkg ∧
              relDir = target.expectedDepRelDir depPkg ∧
              depPkg.dirName ≠ target.name ∧
              depPkg ∈ deps))) ∧
      (∀ depPkg ∈ deps,
        depPkg ∈ AcornModuleInventory.localWorkspacePackages ∧
        AcornModuleInventory.localWorkspacePackageByDir? depPkg.dirName = some depPkg ∧
        depPkg.dirName ≠ target.name ∧
        ∃ entry ∈ rawEntries,
          AcornArtifacts.unescapePkgName entry.rawName = depPkg.dirName ∧
          entry.entryType = "path" ∧
          entry.dir? = some (target.expectedDepRelDir depPkg) ∧
          entry.rev? = none ∧
          entry.configFile = "lakefile.toml" ∧
          entry.manifestFile = "lake-manifest.json" ∧
          entry.copy? ≠ some true ∧
          entry.subDirIsNull = true) := by
  unfold validateSubpackageManifestLayout
  intro h
  by_cases hv : (version != "1.3.0") = true
  · simp [hv] at h
  · by_cases hl : (lakeDir != ".lake") = true
    · simp [hv, hl] at h
    · by_cases hp : (packagesDir != target.expectedPackagesDir) = true
      · simp [hv, hl, hp] at h
      · by_cases hn : (AcornArtifacts.unescapePkgName rawPkgName != target.name) = true
        · simp [hv, hl, hp, hn] at h
        · simp only [hv, hl, hp, hn, Bool.false_eq_true, ↓reduceIte] at h
          have hvEq : version = "1.3.0" := by
            cases heq : (version == "1.3.0") with
            | true => exact beq_iff_eq.mp heq
            | false => simp [bne, heq] at hv
          have hlEq : lakeDir = ".lake" := by
            cases heq : (lakeDir == ".lake") with
            | true => exact beq_iff_eq.mp heq
            | false => simp [bne, heq] at hl
          have hpEq : packagesDir = target.expectedPackagesDir := by
            cases heq : (packagesDir == target.expectedPackagesDir) with
            | true => exact beq_iff_eq.mp heq
            | false => simp [bne, heq] at hp
          have hnEq : AcornArtifacts.unescapePkgName rawPkgName = target.name := by
            cases heq : (AcornArtifacts.unescapePkgName rawPkgName == target.name) with
            | true => exact beq_iff_eq.mp heq
            | false => simp [bne, heq] at hn
          cases hEnt : AcornArtifacts.validateManifestEntries (validateTargetLocalPathDep target) rawEntries with
          | error err => simp [hEnt] at h
          | ok pairs =>
            simp only [hEnt, Except.ok.injEq] at h
            rcases (AcornArtifacts.validateManifestEntries_iff
              (validateTargetLocalPathDep target) rawEntries pairs).mp hEnt with ⟨hForall, hNodup⟩
            have hMapDir :=
              AcornArtifacts.validateManifestEntries_map_dirName (validateTargetLocalPathDep target) hForall
            have hPairMatch : ∀ p ∈ pairs, ∀ dep, p.2 = some dep → dep.dirName = p.1.dirName := by
              intro p hpMem dep hpSnd
              rcases hForall.forall_mem_right p hpMem with ⟨entry, _, hAdmit⟩
              rcases hAdmit with ⟨_, _, _, _, _, hDn, _, _, hKind⟩
              rcases hKind with ⟨_, _, _, hNone, _⟩ | ⟨_, _, _, _, _, relDir, localVal, _, hVal, _, hSome⟩
              · rw [hNone] at hpSnd
                cases hpSnd
              · rw [hSome] at hpSnd
                injection hpSnd with hDepEq
                subst hDepEq
                rcases (validateTargetLocalPathDep_iff target _ relDir localVal).mp hVal with ⟨hWp, _, _⟩
                have hSpec := localWorkspacePackageByDir_some_spec _ localVal hWp
                rw [hDn]
                exact hSpec.2
            have hDepsDirNodup : (deps.map (·.dirName)).Nodup := by
              rw [← h]
              have hSub := filterMap_snd_dirName_sublist pairs hPairMatch
              have hPairsNodup : (pairs.map (fun p => p.1.dirName)).Nodup := by
                rw [hMapDir]
                exact hNodup
              exact hPairsNodup.sublist hSub
            refine ⟨hvEq, hlEq, hpEq, hnEq, hNodup, hDepsDirNodup, ?_, ?_⟩
            · intro entry hMem
              rcases hForall.forall_mem_left entry hMem with ⟨pair, hPairMem, hAdmit⟩
              rcases hAdmit with ⟨hDirS, hCfgS, hManS, hSub, _, _, _, _, hKind⟩
              refine ⟨hDirS, hCfgS, hManS, hSub, ?_⟩
              rcases hKind with
                ⟨hGit, hDirN, hCopyN, _, rev, hRev, hHex, _⟩ |
                ⟨hPath, hRevN, hCfgEq, hManEq, hCopyNe, relDir, depPkg, hDirSome, hVal, _, hLocSome⟩
              · exact Or.inl ⟨hGit, hDirN, hCopyN, rev, hRev, hHex⟩
              · rcases (validateTargetLocalPathDep_iff target _ relDir depPkg).mp hVal with
                  ⟨hWp, hRel, hSelf⟩
                have hDepIn : depPkg ∈ deps := by
                  rw [← h]
                  exact List.mem_filterMap.mpr ⟨pair, hPairMem, hLocSome⟩
                exact Or.inr ⟨hPath, hRevN, hCfgEq, hManEq, hCopyNe, relDir, depPkg,
                  hDirSome, hWp, hRel, hSelf, hDepIn⟩
            · intro depPkg hDepMem
              rw [← h] at hDepMem
              rcases List.mem_filterMap.mp hDepMem with ⟨pair, hPairMem, hPairSnd⟩
              rcases hForall.forall_mem_right pair hPairMem with
                ⟨entry, hEntryMem, hAdmit⟩
              rcases hAdmit with ⟨_, _, _, hSub, _, _, _, _, hKind⟩
              rcases hKind with
                ⟨_, _, _, hNone, _⟩ |
                ⟨hPath, hRevN, hCfgEq, hManEq, hCopyNe, relDir, localVal, hDirSome, hVal, _, hLocSome⟩
              · rw [hNone] at hPairSnd
                cases hPairSnd
              · rw [hLocSome] at hPairSnd
                injection hPairSnd with hEq
                subst hEq
                rcases (validateTargetLocalPathDep_iff target _ relDir localVal).mp hVal with
                  ⟨hWp, hRel, hSelf⟩
                have hSpec := localWorkspacePackageByDir_some_spec _ localVal hWp
                refine ⟨hSpec.1, ?_, hSelf, entry, hEntryMem, hSpec.2.symm, hPath, ?_,
                  hRevN, hCfgEq, hManEq, hCopyNe, hSub⟩
                · rw [hSpec.2]
                  exact hWp
                · rw [← hRel]
                  exact hDirSome

private theorem selfCheck_workspaceIndexRoundTrip :
    let h0 := "a0"
    let h1 := "b1"
    let check2 : String → Bool := fun s => s.length == 2
    let fakeHash : String → String := fun _ => h1
    let members01 : List WorkspaceMemberEntry := [
      { package := "acorn-contracts-exec", contentKey := h0, manifestSha256 := h0, fileCount := 1, totalBytes := 1 },
      { package := "acorn-contracts-verif", contentKey := h0, manifestSha256 := h0, fileCount := 1, totalBytes := 1 },
      { package := "acorn-worlds", contentKey := h0, manifestSha256 := h0, fileCount := 1, totalBytes := 1 },
      { package := "acorn-primitives", contentKey := h0, manifestSha256 := h0, fileCount := 1, totalBytes := 1 }
    ]
    let good : WorkspaceIndex := {
      scope := .layer01
      platform := "D-a"
      hasLlvm := false
      toolchainSha256 := h0
      workspaceKey := h1
      members := members01
    }
    (WorkspaceIndex.parseLinesWithCheck check2 fakeHash good.renderLines).toOption = some good := by
  decide

private theorem selfCheck_workspaceIndexRefusals :
    let h0 := "a0"
    let h1 := "b1"
    let check2 : String → Bool := fun s => s.length == 2
    let fakeHash : String → String := fun _ => h1
    let members01 : List WorkspaceMemberEntry := [
      { package := "acorn-contracts-exec", contentKey := h0, manifestSha256 := h0, fileCount := 1, totalBytes := 1 },
      { package := "acorn-contracts-verif", contentKey := h0, manifestSha256 := h0, fileCount := 1, totalBytes := 1 },
      { package := "acorn-worlds", contentKey := h0, manifestSha256 := h0, fileCount := 1, totalBytes := 1 },
      { package := "acorn-primitives", contentKey := h0, manifestSha256 := h0, fileCount := 1, totalBytes := 1 }
    ]
    let good : WorkspaceIndex := {
      scope := .layer01
      platform := "D-a"
      hasLlvm := false
      toolchainSha256 := h0
      workspaceKey := h1
      members := members01
    }
    let badKey : WorkspaceIndex := { good with workspaceKey := h0 }
    let wrongOrder : WorkspaceIndex := { good with members := members01.reverse }
    let missingMember : WorkspaceIndex := { good with members := members01.dropLast }
    let zeroFiles : WorkspaceIndex :=
      { good with
          members := match members01 with
            | m0 :: ms => { m0 with fileCount := 0 } :: ms
            | [] => [] }
    let wrongScope : WorkspaceIndex := { good with scope := .all }
    (WorkspaceIndex.parseLinesWithCheck check2 fakeHash badKey.renderLines).isOk = false ∧
    (WorkspaceIndex.parseLinesWithCheck check2 fakeHash wrongOrder.renderLines).isOk = false ∧
    (WorkspaceIndex.parseLinesWithCheck check2 fakeHash missingMember.renderLines).isOk = false ∧
    (WorkspaceIndex.parseLinesWithCheck check2 fakeHash zeroFiles.renderLines).isOk = false ∧
    (WorkspaceIndex.parseLinesWithCheck check2 fakeHash wrongScope.renderLines).isOk = false ∧
    (WorkspaceIndex.parseLinesWithCheck check2 fakeHash (good.renderLines.take 4)).isOk = false := by
  decide

private theorem validateBundlePath_ok_invariants (raw : String) :
    validateBundlePath raw = .ok () →
      raw.toList ≠ [] ∧
      raw.toList.any (fun c => c == '\n' || c == '\r' || c == Char.ofNat 0) = false ∧
      raw.toList.getLast? ≠ some '/' ∧
      (splitCharChars '/' raw.toList []).getLast? ≠ some "." ∧
      (splitCharChars '/' raw.toList []).getLast? ≠ some ".." := by
  unfold validateBundlePath
  intro h
  by_cases h1 : raw.toList.isEmpty = true
  · simp [h1] at h
  · by_cases h2 : raw.toList.any (fun c => c == '\n' || c == '\r' || c == Char.ofNat 0) = true
    · simp [h1, h2] at h
    · by_cases h3 : raw.toList.getLast? = some '/'
      · simp [h1, h2, h3] at h
      · have hne : raw.toList ≠ [] := by
          intro he
          simp [he] at h1
        have h2f : raw.toList.any (fun c => c == '\n' || c == '\r' || c == Char.ofNat 0) = false := by
          cases hc : raw.toList.any (fun c => c == '\n' || c == '\r' || c == Char.ofNat 0) <;>
            simp_all
        simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at h
        refine ⟨hne, h2f, h3, ?_, ?_⟩
        · intro hdot
          simp [hdot] at h
        · intro hddot
          simp [hddot] at h

end AcornArtifactCache
