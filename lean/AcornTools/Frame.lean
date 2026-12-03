module

public import Lean
import AcornTools.ModuleInventory
import AcornTools.TrackedFiles
public import AcornTools.Artifacts

public section

namespace AcornFrameCheck

open Lean

def roundConstants : Array UInt32 := #[
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2]

def initialHash : Array UInt32 := #[
  0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19]

def rotateRight (word : UInt32) (count : UInt32) : UInt32 :=
  (word >>> count) ||| (word <<< (32 - count))

def padded (message : ByteArray) : ByteArray := Id.run do
  let mut out := message.push 0x80
  while out.size % 64 != 56 do
    out := out.push 0
  let bits : UInt64 := message.size.toUInt64 * 8
  for shift in [56, 48, 40, 32, 24, 16, 8, 0] do
    out := out.push (bits >>> shift.toUInt64).toUInt8
  return out

def compress (hash : Array UInt32) (data : ByteArray) (offset : Nat) : Array UInt32 := Id.run do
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
    let first := h + big1 + choice + roundConstants[index]! + schedule[index]!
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

def hexWord (word : UInt32) : String :=
  let digits := (Nat.toDigits 16 word.toNat)
  String.ofList (List.replicate (8 - digits.length) '0' ++ digits)

def sha256 (text : String) : String := Id.run do
  let data := padded text.toUTF8
  let mut hash := initialHash
  for block in [0:data.size / 64] do
    hash := compress hash data (64 * block)
  return String.join (hash.toList.map hexWord)

def vectorsHold : Bool :=
  sha256 "" == "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855" &&
    sha256 "abc" == "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad" &&
    sha256 "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq" ==
      "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"

def externalInfraPackages : List Name := AcornArtifacts.proofOnlyPackages

def isOwnedPackage (pkgName? homePkg? : Option Name) : Bool :=
  match pkgName? with
  | none => true
  | some pkg =>
    (match homePkg? with
    | some h => AcornArtifacts.nameEq h pkg
    | none => false) ||
    !externalInfraPackages.any (AcornArtifacts.nameEq pkg)

def ownModuleIn (admitted : AcornArtifacts.AdmittedClosure) (homeModule mod : Name) : Bool :=
  if AcornArtifacts.isToolchainPrefix mod then false
  else
    let homePkg? := (admitted.verified.find? homeModule).bind (·.pkgName?)
    match admitted.verified.find? mod with
    | some info => isOwnedPackage info.pkgName? homePkg?
    | none => false

def owned (admitted : AcornArtifacts.AdmittedClosure) (homeModule : Name)
    (env : Environment) (name : Name) : Bool :=
  match env.getModuleIdxFor? name with
  | some index => ownModuleIn admitted homeModule env.header.moduleNames[index.toNat]!
  | none => false

def named (info : ConstantInfo) : Array Name :=
  let inType := info.type.getUsedConstants
  match info with
  | .defnInfo value => inType ++ value.value.getUsedConstants
  | .opaqueInfo value => inType ++ value.value.getUsedConstants
  | .inductInfo value => inType ++ value.ctors.toArray
  | _ => inType

def declText (info : ConstantInfo) : String :=
  let kind := match info with
    | .defnInfo _ => "def"
    | .thmInfo _ => "theorem"
    | .opaqueInfo _ => "opaque"
    | .axiomInfo _ => "axiom"
    | .inductInfo _ => "inductive"
    | .ctorInfo _ => "constructor"
    | .recInfo _ => "recursor"
    | .quotInfo _ => "quotient"
  let body := match info with
    | .defnInfo value => value.value.dbgToString
    | .opaqueInfo value => value.value.dbgToString
    | .inductInfo value => toString value.ctors
    | _ => ""
  s!"{kind}\n{info.levelParams}\n{info.type.dbgToString}\n{body}"

partial def frame (admitted : AcornArtifacts.AdmittedClosure) (homeModule : Name)
    (env : Environment) (free stop : NameSet) (target : Name) :
    Std.HashMap Name String := Id.run do
  let mut pinned : Std.HashMap Name String := {}
  let mut seen : NameSet := {}
  let mut work : Array Name := #[target]
  while h : 0 < work.size do
    let name := work[work.size - 1]
    work := work.pop
    if seen.contains name then continue
    seen := seen.insert name
    if free.contains name || !owned admitted homeModule env name then continue
    let some info := env.find? name | continue
    pinned := pinned.insert name (sha256 (declText info))
    unless stop.contains name do
      work := work ++ named info
  return pinned

structure Pin where
  target : Name
  home : Name
  free : Array Name := #[]
  stop : Array Name := #[]
  pins : Array (Name × String) := #[]

def Pin.text (pin : Pin) : String :=
  let sorted := pin.pins.qsort fun left right => left.1.toString < right.1.toString
  String.intercalate "\n"
    ([s!"target {pin.target}", s!"module {pin.home}"] ++
      pin.free.toList.map (s!"free {·}") ++ pin.stop.toList.map (s!"stop {·}") ++
      sorted.toList.map (fun entry => s!"pin {entry.2} {entry.1}")) ++ "\n"

def isSha256Hex (value : String) : Bool :=
  value.length == 64 && value.toList.all (fun c => c.isDigit || ('a' ≤ c && c ≤ 'f'))

def Pin.parse (text : String) : Except String Pin := do
  let mut target : Option Name := none
  let mut home : Option Name := none
  let mut pin : Pin := { target := .anonymous, home := .anonymous }
  for line in (text.splitOn "\n").filter (!·.isEmpty) do
    match line.splitOn " " with
    | ["target", name] =>
      if target.isSome then throw "two target lines"
      if name.isEmpty then throw "empty target name"
      target := some name.toName
    | ["module", name] =>
      if home.isSome then throw "two module lines"
      if name.isEmpty then throw "empty module name"
      home := some name.toName
    | ["free", name] =>
      if name.isEmpty then throw "empty free name"
      pin := { pin with free := pin.free.push name.toName }
    | ["stop", name] =>
      if name.isEmpty then throw "empty stop name"
      pin := { pin with stop := pin.stop.push name.toName }
    | ["pin", digest, name] =>
      unless isSha256Hex digest do
        throw s!"malformed pin digest: {digest}"
      if name.isEmpty then throw "empty pinned declaration name"
      pin := { pin with pins := pin.pins.push (name.toName, digest) }
    | _ => throw s!"a line that is none of the five statements: {line}"
  match target, home with
  | some found, some declaring => return { pin with target := found, home := declaring }
  | _, _ => throw "no target line or no module line"

def current (module : Name) (requireClean : Bool := true) : IO AcornArtifacts.AdmittedClosure := do
  let allModules ← AcornModuleInventory.allTrackedModules (requireClean := requireClean)
  AcornArtifacts.admitClosure allModules module requireClean

def imported (module : Name) (requireClean : Bool := true) :
    IO (AcornArtifacts.AdmittedClosure × Environment) := do
  let admitted ← current module requireClean
  let env ← AcornArtifacts.importAdmitted admitted #[{ module, importAll := true }] {}
    (leakEnv := false) (loadExts := false) (checkLakeOutputs := true)
  return (admitted, env)

def computed (pin : Pin) (requireClean : Bool := true) : IO (Std.HashMap Name String) := do
  let (admitted, env) ← imported pin.home requireClean
  unless (env.find? pin.target).isSome do
    throw (IO.userError s!"{pin.home} declares no {pin.target}")
  let result := frame admitted pin.home env
    (pin.free.foldl (·.insert ·) {}) (pin.stop.foldl (·.insert ·) {}) pin.target
  if result.isEmpty then
    throw (IO.userError s!"{pin.home}: target {pin.target} resolved to an empty frame")
  return result

def verify (file : System.FilePath) : IO Bool := do
  let pin ← IO.ofExcept ((Pin.parse (← IO.FS.readFile file)).mapError
    fun error => IO.userError s!"{file}: {error}")
  if pin.pins.isEmpty then
    throw (IO.userError s!"{file}: empty pin list")
  let now ← computed pin
  let mut same := true
  let mut pinned : NameSet := {}
  for (name, digest) in pin.pins do
    if pinned.contains name then
      throw (IO.userError s!"{file}: duplicate pin for {name}")
    pinned := pinned.insert name
    match now[name]? with
    | none =>
      same := false
      IO.println s!"frame: {pin.target}: {name} is pinned and no longer part of the frame"
    | some current =>
      unless current == digest do
        same := false
        IO.println s!"frame: {pin.target}: {name} has changed"
  for (name, _) in now.toArray.qsort (fun left right => left.1.toString < right.1.toString) do
    unless pinned.contains name do
      same := false
      IO.println s!"frame: {pin.target}: {name} is part of the frame and not pinned"
  let verdict := if same then "unchanged" else "CHANGED"
  IO.println s!"frame: {pin.target}: {pin.pins.size} declarations pinned by {file}, \
    {now.size} in the frame, {verdict}"
  return same

private def hasPrefix (s pfx : String) : Bool :=
  pfx.toList.isPrefixOf s.toList

private def hasSuffix (s sfx : String) : Bool :=
  sfx.toList.isSuffixOf s.toList

private def dropPrefixChars (s pfx : String) : String :=
  String.ofList (s.toList.drop pfx.toList.length)

def classifyTargetEntries (prefixPath : String) (tracked : List String) :
    Except String (Bool × List String) := do
  let mut sawTarget := false
  let mut frames : List String := []
  for rel in tracked do
    if hasPrefix rel prefixPath then
      sawTarget := true
      let name := dropPrefixChars rel prefixPath
      if name.isEmpty || name.toList.contains '/' then
        throw s!"{prefixPath}{name} is neither a regular file ending in .lean \
          nor a regular file ending in .frame"
      if hasSuffix name ".frame" then
        frames := name :: frames
      else unless hasSuffix name ".lean" do
        throw s!"{prefixPath}{name} is neither a regular file ending in .lean \
          nor a regular file ending in .frame"
  return (sawTarget, frames.reverse)

def checkTargetDirEntries (prefixPath : String) (trackedEntries diskEntries : List String) :
    Except String Unit := do
  for name in diskEntries do
    if name.isEmpty || name.toList.contains '/' || name == "." || name == ".." then
      throw s!"{prefixPath}{name} is neither a regular file ending in .lean \
        nor a regular file ending in .frame"
    unless hasSuffix name ".lean" || hasSuffix name ".frame" do
      throw s!"{prefixPath}{name} is neither a regular file ending in .lean \
        nor a regular file ending in .frame"
    unless trackedEntries.contains (prefixPath ++ name) do
      throw s!"{prefixPath}{name} is an untracked file under {prefixPath}"

private def stripNewline (text : String) : String :=
  (text.dropEndWhile fun c => c == '\n' || c == '\r').toString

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

def verificationRootSegment (wp : AcornModuleInventory.WorkspacePackage) : String :=
  match wp.tier with
  | .contractsVerif => "AcornContractsVerif"
  | _ => "AcornVerif"

private def scanPackagePinFiles (pkgDir : System.FilePath) (expectedPrefix : String)
    (rootSeg : String) (pinDirBase : System.FilePath) : IO (Bool × Array System.FilePath) := do
  let prefixPath := s!"{rootSeg}/Targets/"
  let tracked ← AcornTrackedFiles.listTracked pkgDir expectedPrefix
  let (sawTarget, frameNames) ← IO.ofExcept (classifyTargetEntries prefixPath tracked.toList)
  let targetsDir := pkgDir / rootSeg / "Targets"
  if (← AcornArtifacts.symlinkMetadata? targetsDir).isSome then
    let checkedDir ← AcornArtifacts.ensureNoSymlinkChain pkgDir [rootSeg, "Targets"] true
    let entries ← checkedDir.readDir
    let mut diskNames : List String := []
    for entry in entries do
      let entryName := entry.fileName
      let entryMeta ← (checkedDir / entryName).symlinkMetadata
      unless entryMeta.type == .file do
        throw (IO.userError
          s!"{targetsDir / entryName} is neither a regular file ending in .lean \
            nor a regular file ending in .frame")
      diskNames := entryName :: diskNames
    IO.ofExcept (checkTargetDirEntries prefixPath tracked.toList diskNames.reverse)
  let mut files : Array System.FilePath := #[]
  for name in frameNames do
    files := files.push (pinDirBase / name)
  return (sawTarget, files)

def pinFiles : IO (Array System.FilePath) := do
  let (rootSaw, rootFiles) ← scanPackagePinFiles "." "lean/" "AcornVerif" ("AcornVerif" / "Targets")
  let mut sawTarget := rootSaw
  let mut files := rootFiles
  if let some pkgsMeta ← AcornArtifacts.symlinkMetadata? "../packages" then
    unless pkgsMeta.type == .dir do
      throw (IO.userError "non-directory local workspace root: ../packages")
    let realRoot ← verifiedRepoRoot
    let realPackages ← IO.FS.realPath "../packages"
    unless realPackages == realRoot / "packages" do
      throw (IO.userError "../packages resolves outside repository")
    for wp in AcornModuleInventory.localVerificationPackages do
      let wpDir : System.FilePath := wp.relFromLean
      if let some wpMeta ← AcornArtifacts.symlinkMetadata? wpDir then
        unless wpMeta.type == .dir do
          throw (IO.userError s!"non-directory local verification package: {wpDir}")
        let realWp ← IO.FS.realPath wpDir
        unless realWp == realPackages / wp.dirName do
          throw (IO.userError s!"local verification package {wpDir} resolves outside {realPackages}")
        if (← AcornArtifacts.symlinkMetadata? (wpDir / ".git")).isSome then
          throw (IO.userError s!"local verification package {wpDir} must not contain nested .git")
        let rootSeg := verificationRootSegment wp
        let (wpSaw, wpFiles) ←
          scanPackagePinFiles wpDir wp.repoPrefix rootSeg (wpDir / rootSeg / "Targets")
        if wpSaw then sawTarget := true
        files := files ++ wpFiles
  unless sawTarget do
    throw (IO.userError "no tracked files under AcornVerif/Targets")
  return files.qsort (·.toString < ·.toString)

def namesAfter (keyword : String) : List String → Array Name
  | key :: name :: rest =>
    (if key == keyword then #[name.toName] else #[]) ++ namesAfter keyword rest
  | _ => #[]

def run (args : List String) : IO UInt32 := do
  unless vectorsHold do
    IO.eprintln "frame-check: this program's SHA-256 does not meet its test vectors"
    return 1
  try
    match args with
    | [] =>
      let (sysroot, _) ← AcornArtifacts.admitSysroot true
      initSearchPath sysroot
      let files ← pinFiles
      if files.isEmpty then
        IO.eprintln "frame-check: no pin file under AcornVerif/Targets"
        return 1
      let mut same := true
      for file in files do
        unless ← verify file do same := false
      if same then
        IO.println s!"frame: every pinned frame is unchanged ({files.size} pin files)"
        return 0
      IO.println "frame: a pinned frame has changed"
      return 1
    | "print" :: declaring :: target :: rest =>
      unless rest.length % 2 == 0 && rest.zipIdx.all (fun (word, index) =>
          index % 2 == 1 || word == "free" || word == "stop") do
        IO.eprintln "usage: frame-check print <module> <target> [free <name>]... [stop <name>]..."
        return 2
      let (sysroot, _) ← AcornArtifacts.admitSysroot false
      initSearchPath sysroot
      let pin : Pin :=
        ⟨target.toName, declaring.toName, namesAfter "free" rest, namesAfter "stop" rest, #[]⟩
      let now ← computed pin (requireClean := false)
      let filled : Pin := ⟨pin.target, pin.home, pin.free, pin.stop, now.toArray⟩
      IO.print filled.text
      return 0
    | _ =>
      IO.eprintln "usage: frame-check [print <module> <target> [free <name>]... [stop <name>]...]"
      return 2
  catch error =>
    IO.eprintln s!"frame-check: {error}"
    return 1

private theorem selfCheck_isOwnedPackage :
    isOwnedPackage none none = true ∧
    isOwnedPackage (some `«acorn-contracts») none = true ∧
    isOwnedPackage (some `«acorn-contracts-exec») none = true ∧
    isOwnedPackage (some `«acorn-contracts-verif») none = true ∧
    isOwnedPackage (some `«acorn-worlds») none = true ∧
    isOwnedPackage (some `«acorn-primitives») none = true ∧
    isOwnedPackage (some `mathlib) none = false ∧
    isOwnedPackage (some `«lean-intent») none = false ∧
    isOwnedPackage (some `regula) none = false ∧
    isOwnedPackage (some `mathlib) (some `mathlib) = true :=
  ⟨rfl, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

private theorem selfCheck_targetPinDiscovery :
    let pfx := "AcornVerif/Targets/"
    let digest := "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef"
    (classifyTargetEntries pfx
      ["AcornVerif/Targets/LearnedStateAcorn.lean",
       "AcornVerif/Targets/LearnedStateAcorn.frame",
       "AcornVerif/Kernel.lean"]).toOption = some (true, ["LearnedStateAcorn.frame"]) ∧
    (classifyTargetEntries pfx ["AcornVerif/Targets/Sub/Bad.frame"]).isOk = false ∧
    (classifyTargetEntries pfx ["AcornVerif/Targets/Bad.txt"]).isOk = false ∧
    (checkTargetDirEntries pfx
      ["AcornVerif/Targets/LearnedStateAcorn.lean", "AcornVerif/Targets/LearnedStateAcorn.frame"]
      ["LearnedStateAcorn.lean", "LearnedStateAcorn.frame"]).isOk = true ∧
    (checkTargetDirEntries pfx
      ["AcornVerif/Targets/LearnedStateAcorn.lean"]
      ["LearnedStateAcorn.lean", "Untracked.frame"]).isOk = false ∧
    (checkTargetDirEntries pfx
      ["AcornVerif/Targets/LearnedStateAcorn.lean"]
      ["LearnedStateAcorn.lean", "Extra.txt"]).isOk = false ∧
    (classifyTargetEntries "AcornContractsVerif/Targets/"
      ["AcornContractsVerif/Targets/TrackBRung.lean",
       "AcornContractsVerif/Targets/TrackBRung.frame",
       "AcornContractsVerif/Kernel.lean"]).toOption = some (true, ["TrackBRung.frame"]) ∧
    isSha256Hex digest = true ∧
    isSha256Hex "0123456789ABCDEF0123456789abcdef0123456789abcdef0123456789abcdef" = false ∧
    isSha256Hex "short" = false := by
  decide

end AcornFrameCheck

def main (args : List String) : IO UInt32 :=
  AcornFrameCheck.run args
