module

public import Lean.Data.Name
import Lean.Data.NameMap.Basic
import Lean.Data.Json.Parser
import Lean.Data.Json.FromToJson.Basic
import Std.Data.HashSet.Basic
import AcornTools.ModuleInventory
import AcornTools.Native.Routes
import AcornTools.Native.Resources
import AcornTools.TrackedFiles

namespace AcornNativeAudit
open Lean

public def require (condition : Bool) (message : String) : IO Unit :=
  unless condition do throw (IO.userError s!"native boundary: {message}")

public def read (path : System.FilePath) : IO String := do
  let entryMeta ← path.symlinkMetadata
  unless entryMeta.type == .file do
    throw (IO.userError s!"native boundary: non-regular file {path}")
  IO.FS.readFile path

public def functionBody (source symbol : String) : Option String := do
  let marker := if symbol.startsWith "_init_" then "static " else "LEAN_EXPORT "
  let start ← (source.splitOn "\n").find? fun line =>
    line.startsWith marker && (line.splitOn (symbol ++ "(")).length > 1 && line.endsWith "{"
  let after : String ← (source.splitOn start)[1]?
  let mut depth := 1
  let mut body := ""
  for c in after.toList do
    if c == '{' then depth := depth + 1
    else if c == '}' then
      depth := depth - 1
      if depth == 0 then return body
    body := body.push c
  none

public def orderedCalls (source symbol : String) (calls : Array String) : IO Unit := do
  let some body := functionBody source symbol
    | throw (IO.userError s!"missing compiled definition {symbol}")
  let mut remaining := body
  for call in calls do
    let parts := remaining.splitOn (call ++ "(")
    require (parts.length > 1) s!"{symbol} lacks ordered call {call}"
    remaining := String.intercalate (call ++ "(") parts.tail

public def orderedClosures (source symbol : String) (closures : Array String) : IO Unit := do
  let some body := functionBody source symbol
    | throw (IO.userError s!"missing compiled definition {symbol}")
  let mut remaining := body
  for closure in closures do
    let token := "lean_alloc_closure((void*)(" ++ closure ++ "),"
    let parts := remaining.splitOn token
    require (parts.length > 1) s!"{symbol} lacks ordered closure {closure}"
    remaining := String.intercalate token parts.tail

public def selfTailJump (source symbol : String) : IO Unit := do
  let some body := functionBody source symbol
    | throw (IO.userError s!"missing compiled definition {symbol}")
  require ((body.splitOn "_start:").length > 1) s!"{symbol} lacks _start label"
  require ((body.splitOn "goto _start;").length > 1) s!"{symbol} lacks self tail-jump goto _start"
  require ((body.splitOn (symbol ++ "(")).length == 1) s!"{symbol} contains recursive self-call"

private def hasPrefix (s pfx : String) : Bool :=
  pfx.toList.isPrefixOf s.toList

private def hasSuffix (s sfx : String) : Bool :=
  sfx.toList.isSuffixOf s.toList

private def toLowerAscii (s : String) : String :=
  String.ofList (s.toList.map fun c =>
    if 'A' ≤ c && c ≤ 'Z' then Char.ofNat (c.toNat + 32) else c)

private def containsSubstrAux (sub : List Char) : List Char → Bool
  | [] => sub.isEmpty
  | c :: rest => sub.isPrefixOf (c :: rest) || containsSubstrAux sub rest

private def containsSubstr (s sub : String) : Bool :=
  containsSubstrAux sub.toList s.toList

private def splitCharsBy (isSep : Char → Bool) : List Char → List Char → List String
  | [], cur => if cur.isEmpty then [] else [String.ofList cur.reverse]
  | c :: rest, cur =>
    if isSep c then
      if cur.isEmpty then splitCharsBy isSep rest []
      else String.ofList cur.reverse :: splitCharsBy isSep rest []
    else
      splitCharsBy isSep rest (c :: cur)

private def splitCharKeepEmpty (sep : Char) : List Char → List Char → List String
  | [], cur => [String.ofList cur.reverse]
  | c :: rest, cur =>
    if c == sep then
      String.ofList cur.reverse :: splitCharKeepEmpty sep rest []
    else
      splitCharKeepEmpty sep rest (c :: cur)

private def nameEq : Name → Name → Bool
  | .anonymous, .anonymous => true
  | .str p1 s1, .str p2 s2 => s1 == s2 && nameEq p1 p2
  | .num p1 n1, .num p2 n2 => n1 == n2 && nameEq p1 p2
  | _, _ => false

public def primitiveAllowed (owner : Name) (token : String) : Bool :=
  ["lean_float_of_bits", "lean_float_to_bits", "lean_float_add", "lean_float_sub",
    "lean_float_mul", "lean_float_div", "lean_float_once", "lean_float32_of_bits",
    "lean_float32_to_bits", "lean_float32_add", "lean_float32_sub", "lean_float32_mul",
    "lean_float32_div", "lean_float32_once", "lean_float32_to_float", "lean_float32_to_uint8",
    "lean_float_to_float32", "lean_uint64_to_float", "lean_uint64_to_float32"].contains token ||
  (nameEq owner `Acorn.Host.Endurance &&
    ["lean_float_decLt", "lean_float_decLe", "lean_float32_isnan", "lean_float32_isinf",
      "lean_float32_of_nat", "lean_float_of_nat"].contains token) ||
  (nameEq owner `Acorn.Host.Viewer.BrowserMath &&
    ["lean_float_of_nat", "lean_float_isnan", "lean_float_isinf", "lean_float_decLt",
      "lean_float_negate", "lean_float_beq"].contains token)

private def formatName : Name → String
  | .anonymous => ""
  | .str .anonymous seg => seg
  | .str parent seg => formatName parent ++ "." ++ seg
  | .num .anonymous n => toString n
  | .num parent n => formatName parent ++ "." ++ toString n

public def checkPrimitives (owner : Name) (source : String) : Except String Unit := do
  let tokens := splitCharsBy (fun c => !c.isAlphanum && c != '_') source.toList []
  for token in tokens do
    if hasPrefix token "lean_float" || containsSubstr token "_to_float" then
      unless primitiveAllowed owner token do
        throw s!"{formatName owner}: unreviewed native primitive {token}"

public def primitives (owner : Name) (source : String) : IO Unit :=
  match checkPrimitives owner source with
  | .ok () => pure ()
  | .error msg => throw (IO.userError s!"native boundary: {msg}")

public def forbiddenFloatArgument (argument : String) : Bool :=
  let lower := toLowerAscii argument
  ["-ffast-math", "-ofast", "-ffp-contract=fast", "-ffp-contract=on",
    "-funsafe-math-optimizations", "-ffinite-math-only", "-fassociative-math",
    "-freciprocal-math", "-fno-signed-zeros", "-fno-trapping-math",
    "-frounding-math=off", "-fexcess-precision=fast"].contains lower ||
  hasPrefix lower "-ffp-contract=fast" ||
  hasPrefix lower "-mrecip"

public def allowedArgument (argument : String) : Bool :=
  !forbiddenFloatArgument argument &&
  !argument.toList.any (fun c => c == '\'' || c == '"' || c == '\\' ||
    c == '\n' || c == '\r' || c == Char.ofNat 0) &&
  (hasPrefix argument "/" || ["-c", "-o", "-I", "-isystem", "--sysroot",
    "-fstack-clash-protection", "-fPIC", "-ffp-contract=off", "-fno-fast-math",
    "-fdata-sections", "-ffunction-sections", "-fvisibility=hidden",
    "-Wno-unused-command-line-argument", "-nostdinc", "-O3", "-DNDEBUG",
    "-DLEAN_EXPORTING"].contains argument)

private def collectOutputsAfterO : List String → List String
  | "-o" :: out :: rest => out :: collectOutputsAfterO rest
  | _ :: rest => collectOutputsAfterO rest
  | [] => []

private def collectCInputs : List String → List String
  | "-o" :: _ :: rest => collectCInputs rest
  | "-I" :: _ :: rest => collectCInputs rest
  | "-isystem" :: _ :: rest => collectCInputs rest
  | "--sysroot" :: _ :: rest => collectCInputs rest
  | arg :: rest =>
    if hasSuffix arg ".c" then arg :: collectCInputs rest else collectCInputs rest
  | [] => []

public def checkCommandArgs (requireNoFastMath : Bool)
    (expectedCSuffix? expectedOSuffix? : Option String) (args : List String) : Except String Unit := do
  let compiler :: arguments := args
    | throw "empty native compiler command"
  unless hasSuffix compiler "/clang" &&
      !compiler.toList.any (fun c => c == '\'' || c == '"' || c == '\\' ||
        c == '\n' || c == '\r' || c == Char.ofNat 0) do
    throw s!"unreviewed native compiler {compiler}"
  for argument in arguments do
    if forbiddenFloatArgument argument then
      throw s!"forbidden floating-point compiler flag {argument}"
    unless allowedArgument argument do
      throw s!"unreviewed native argument {argument}"
  let required := if requireNoFastMath then
      ["-c", "-ffp-contract=off", "-fno-fast-math"]
    else
      ["-c", "-ffp-contract=off"]
  for flag in required do
    unless arguments.contains flag do
      throw s!"native command lacks {flag}"
  if let some outSuffix := expectedOSuffix? then
    match collectOutputsAfterO arguments with
    | [actualOut] =>
      unless hasSuffix actualOut outSuffix do
        throw s!"native command output {actualOut} does not match expected {outSuffix}"
    | [] => throw "native command lacks -o output argument"
    | _ => throw "native command specifies multiple -o outputs"
  if let some cSuffix := expectedCSuffix? then
    match collectCInputs arguments with
    | [actualC] =>
      unless hasSuffix actualC cSuffix do
        throw s!"native command input {actualC} does not match expected {cSuffix}"
    | [] => throw s!"native command lacks C source input matching {cSuffix}"
    | _ => throw "native command specifies multiple C source inputs"

public def checkCompileLogMessages (requireNoFastMath : Bool)
    (expectedCSuffix? expectedOSuffix? : Option String)
    (messages : List String) : Except String Unit := do
  let mut commands := 0
  for message in messages do
    if hasPrefix message ".> " then
      let args := splitCharsBy Char.isWhitespace (message.toList.drop 3) []
      checkCommandArgs requireNoFastMath expectedCSuffix? expectedOSuffix? args
      commands := commands + 1
  unless commands == 1 do
    throw s!"expected one compilation command, found {commands}"

public def compileFlags (text : String) (requireNoFastMath : Bool := true)
    (expectedCSuffix? expectedOSuffix? : Option String := none) : IO Unit := do
  let trace ← IO.ofExcept (Json.parse text)
  let log ← IO.ofExcept (trace.getObjValAs? (Array Json) "log")
  let mut messages : List String := []
  for entry in log do
    let message ← IO.ofExcept (entry.getObjValAs? String "message")
    messages := message :: messages
  match checkCompileLogMessages requireNoFastMath expectedCSuffix? expectedOSuffix? messages.reverse with
  | .ok () => pure ()
  | .error msg => throw (IO.userError s!"native boundary: {msg}")

public structure LockedPackageSpec where
  rawName : String
  dirName : String
  rev : String
  configFile : String
  manifestFile : String
  deriving BEq

public structure LockedPackage where
  name : Name
  dirName : String
  rev : String
  pkgDir : System.FilePath
  lakeDir : String
  irDir : System.FilePath

public structure ManifestLock where
  rootPkgName : String
  lakeDir : String
  packagesDir : String
  deps : Array LockedPackage

private def isSafeComponent (value : String) : Bool :=
  let cs := value.toList
  !cs.isEmpty && value != "." && value != ".." &&
    cs.all (fun c => c.isAlphanum || c == '-' || c == '_' || c == '.')

private def isHex40 (value : String) : Bool :=
  let cs := value.toList
  cs.length == 40 && cs.all (fun c => c.isDigit || ('a' ≤ c && c ≤ 'f'))

private def stripNewline (text : String) : String :=
  (text.dropEndWhile fun c => c == '\n' || c == '\r').toString

private def cleanRelParts (raw : String) : Except String (List String) := do
  let cs := raw.toList
  if cs.isEmpty || hasPrefix raw "/" || hasSuffix raw "/" ||
      cs.any (fun c => c == '\n' || c == '\r' || c == Char.ofNat 0 || c == '\\') then
    throw s!"unsupported relative path: {raw}"
  let parts := splitCharKeepEmpty '/' cs []
  for part in parts do
    if part.isEmpty || part == "." || part == ".." then
      throw s!"unsupported relative path component in {raw}"
  return parts

private def cleanSegments (raw : String) (expectAbs : Bool) : Except String (List String) := do
  if raw.isEmpty || raw.contains '\n' || raw.contains '\r' ||
      raw.contains (Char.ofNat 0) || raw.contains '\\' then
    throw s!"unsupported path: {raw}"
  let body ← if expectAbs then
      if raw.startsWith "/" then pure (raw.drop 1).toString
      else throw s!"expected absolute path: {raw}"
    else
      if !raw.startsWith "/" then pure raw
      else throw s!"expected relative path: {raw}"
  if body.isEmpty then
    return []
  let mut segs : Array String := #[]
  for seg in body.splitOn "/" do
    if seg.isEmpty || seg == ".." then
      throw s!"unsupported path component in {raw}"
    if seg != "." then
      segs := segs.push seg
  return segs.toList

private def stripPrefixParts : List String → List String → Option (List String)
  | [], rest => some rest
  | p :: ps, f :: fs => if p == f then stripPrefixParts ps fs else none
  | _ :: _, [] => none

private def moduleComponents? : Name → Option (List String)
  | .anonymous => some []
  | .str parent seg => do
    if seg.isEmpty || seg == "." || seg == ".." ||
        seg.contains '/' || seg.contains ':' || seg.contains '«' || seg.contains '»' ||
        seg.contains '\n' || seg.contains '\r' || seg.contains (Char.ofNat 0) then
      none
    let rest ← moduleComponents? parent
    return rest ++ [seg]
  | .num _ _ => none

private def moduleFileParts? (parts : List String) (ext : String) : Option (List String) := do
  let leaf ← parts.getLast?
  return parts.dropLast ++ [s!"{leaf}.{ext}"]

private def requestText (mod : Name) : Option String :=
  let text := mod.toString
  if !mod.isAnonymous && (moduleComponents? mod).isSome &&
      !text.toList.any (fun c => c == ':' || c == '/') &&
      text.toName == mod then some text
  else none

private def symlinkMetadata? (path : System.FilePath) : IO (Option IO.FS.Metadata) :=
  try some <$> path.symlinkMetadata catch error =>
    if error matches .noFileOrDirectory .. then pure none else throw error

private def ensureRegularDir (path : System.FilePath) : IO Unit := do
  let entryMeta ← path.symlinkMetadata
  unless entryMeta.type == .dir do
    throw (IO.userError s!"native boundary: non-directory path {path}")

private def ensureNoSymlinkChain (root : System.FilePath) (parts : List String)
    (isLeafDir : Bool := false) : IO System.FilePath := do
  ensureRegularDir root
  let mut cur := root
  for part in parts.dropLast do
    if part.isEmpty || part == "." || part == ".." then
      throw (IO.userError s!"native boundary: unsupported path component {root}/{part}")
    cur := cur / part
    ensureRegularDir cur
  let some leaf := parts.getLast?
    | throw (IO.userError s!"native boundary: empty relative path under {root}")
  if leaf.isEmpty || leaf == "." || leaf == ".." then
    throw (IO.userError s!"native boundary: unsupported path component {root}/{leaf}")
  cur := cur / leaf
  let leafMeta ← cur.symlinkMetadata
  let expected := if isLeafDir then IO.FS.FileType.dir else .file
  unless leafMeta.type == expected do
    throw (IO.userError s!"native boundary: non-regular path {cur}")
  return cur

private def relativePartsUnder (ownerDir realOwner candidate : System.FilePath) :
    IO (List String) := do
  let realOwnerParts ← IO.ofExcept (cleanSegments realOwner.toString true)
  let relParts? : Option (List String) ←
    if ownerDir.isAbsolute then
      if !candidate.isAbsolute then
        throw (IO.userError s!"native boundary: path {candidate} must be absolute under {ownerDir}")
      let candParts ← IO.ofExcept (cleanSegments candidate.toString true)
      let ownerParts ← IO.ofExcept (cleanSegments ownerDir.toString true)
      pure (stripPrefixParts ownerParts candParts <|> stripPrefixParts realOwnerParts candParts)
    else if !candidate.isAbsolute then
      let candParts ← IO.ofExcept (cleanSegments candidate.toString false)
      let ownerParts ← IO.ofExcept (cleanSegments ownerDir.toString false)
      pure (stripPrefixParts ownerParts candParts)
    else
      let candParts ← IO.ofExcept (cleanSegments candidate.toString true)
      let logicalOwner := (← IO.currentDir) / ownerDir
      let logicalParts? ←
        if (← IO.FS.realPath logicalOwner) == realOwner then
          pure (some (← IO.ofExcept (cleanSegments logicalOwner.toString true)))
        else
          pure none
      pure (stripPrefixParts realOwnerParts candParts <|>
        (logicalParts?.bind fun lp => stripPrefixParts lp candParts))
  let some relParts := relParts?
    | throw (IO.userError s!"native boundary: path {candidate} is lexically outside {ownerDir}")
  if relParts.isEmpty then
    throw (IO.userError s!"native boundary: path {candidate} names directory {ownerDir} itself")
  return relParts

private def ensureContainedRegular (ownerDir candidate : System.FilePath)
    (expectedRel? : Option (List String) := none) : IO (List String × System.FilePath) := do
  let realOwner ← IO.FS.realPath ownerDir
  let relParts ← relativePartsUnder ownerDir realOwner candidate
  if let some expectedRel := expectedRel? then
    unless relParts == expectedRel do
      throw (IO.userError s!"native boundary: path {candidate} has relative path \
        {String.intercalate "/" relParts}, expected {String.intercalate "/" expectedRel}")
  let verified ← ensureNoSymlinkChain ownerDir relParts false
  let relStr := String.intercalate "/" relParts
  let realVerified ← IO.FS.realPath verified
  unless realVerified == realOwner / relStr do
    throw (IO.userError s!"native boundary: canonical path {realVerified} disagrees with {ownerDir}/{relStr}")
  let realCand ← IO.FS.realPath candidate
  unless realCand == realVerified do
    throw (IO.userError s!"native boundary: path mismatch for {candidate}: expected {verified}")
  return (relParts, realVerified)

public def validateManifestLayout (version rootPkgName packagesDir lakeDir : String)
    (rawEntries : List (String × String × String × String × String × Bool)) :
    Except String (List LockedPackageSpec) := do
  unless version == "1.3.0" do
    throw s!"unsupported lake-manifest.json version: {version}"
  unless isSafeComponent rootPkgName do
    throw s!"unsafe root package name in lake-manifest.json: {rootPkgName}"
  let _ ← cleanRelParts lakeDir
  let _ ← cleanRelParts packagesDir
  if rawEntries.isEmpty then
    throw "empty locked dependency inventory in lake-manifest.json"
  let mut seenDirs : List String := []
  let mut specs : List LockedPackageSpec := []
  for (rawName, entryType, rev, configFile, manifestFile, subDirIsNull) in rawEntries do
    let nameChars := rawName.toList
    let dirName :=
      if hasPrefix rawName "«" && hasSuffix rawName "»" && nameChars.length ≥ 2 then
        String.ofList ((nameChars.drop 1).dropLast)
      else
        rawName
    unless isSafeComponent dirName && !seenDirs.contains dirName do
      throw s!"duplicate or unsafe locked dependency name: {rawName}"
    unless entryType == "git" do
      throw s!"unsupported locked dependency type for {rawName}: {entryType}"
    unless isHex40 rev do
      throw s!"invalid locked revision for {rawName}: {rev}"
    unless subDirIsNull do
      throw s!"unsupported subDir for locked dependency {rawName}"
    unless isSafeComponent configFile && isSafeComponent manifestFile do
      throw s!"unsafe config or manifest filename for locked dependency {rawName}"
    seenDirs := dirName :: seenDirs
    specs := { rawName, dirName, rev, configFile, manifestFile } :: specs
  return specs.reverse

private def runDepGit (depDir : System.FilePath) (args : Array String) : IO IO.Process.Output :=
  IO.Process.output {
    cmd := "git",
    args := #["--no-replace-objects", "--no-optional-locks", "-C", depDir.toString] ++ args,
    env := #[("GIT_NO_REPLACE_OBJECTS", some "1")],
    stdin := .null }

private def isHexOid (value : String) : Bool :=
  let cs := value.toList
  (cs.length == 40 || cs.length == 64) &&
    cs.all (fun c => c.isDigit || ('a' ≤ c && c ≤ 'f'))

private def checkDepRawDiff (depDir : System.FilePath) (configFile manifestFile : String) :
    List String → IO Unit
  | [] => pure ()
  | header :: path :: rest => do
    unless header.startsWith ":" do
      throw (IO.userError s!"native boundary: malformed git diff header in {depDir}: {header}")
    let [oldMode, newMode, oldOid, _, status] := ((header.drop 1).toString).splitOn " "
      | throw (IO.userError s!"native boundary: malformed git diff metadata in {depDir}: {header}")
    unless oldMode == "120000" && newMode == "100644" && status == "T" && isHexOid oldOid &&
        path != configFile && path != manifestFile && !path.endsWith ".lean" do
      throw (IO.userError s!"native boundary: dependency checkout {depDir} working tree differs from locked revision at {path}")
    let parts ← AcornTrackedFiles.checkComponents path
    discard (ensureNoSymlinkChain depDir parts false)
    let hashOut ← runDepGit depDir #["hash-object", "--", path]
    unless hashOut.exitCode == 0 && stripNewline hashOut.stdout == oldOid do
      throw (IO.userError s!"native boundary: dependency checkout {depDir} materialized entry {path} differs from locked revision")
    checkDepRawDiff depDir configFile manifestFile rest
  | _ => throw (IO.userError s!"native boundary: malformed git diff output in {depDir}")

private def verifyLockedDepGit (depDir realDep : System.FilePath)
    (rev configFile manifestFile : String) : IO Unit := do
  let topOut ← runDepGit depDir #["rev-parse", "--show-toplevel"]
  unless topOut.exitCode == 0 do
    throw (IO.userError s!"native boundary: git rev-parse failed in {depDir}: {topOut.stderr}")
  let prefixOut ← runDepGit depDir #["rev-parse", "--show-prefix"]
  unless prefixOut.exitCode == 0 && (stripNewline prefixOut.stdout).isEmpty do
    throw (IO.userError s!"native boundary: dependency checkout {depDir} is not a Git repository root")
  unless (← IO.FS.realPath (stripNewline topOut.stdout)) == realDep do
    throw (IO.userError s!"native boundary: dependency checkout {depDir} Git root mismatch")
  let revOut ← runDepGit depDir #["rev-parse", "--verify", "-q", "HEAD"]
  unless revOut.exitCode == 0 && stripNewline revOut.stdout == rev do
    throw (IO.userError s!"native boundary: dependency checkout {depDir} HEAD differs from locked {rev}")
  let commitOut ← runDepGit depDir #["rev-parse", "--verify", "-q", rev ++ "^{commit}"]
  unless commitOut.exitCode == 0 && stripNewline commitOut.stdout == rev do
    throw (IO.userError s!"native boundary: dependency checkout {depDir} lacks locked commit {rev}")
  let cachedOut ← runDepGit depDir
    #["diff-index", "--cached", "--quiet", "--ignore-submodules=none", rev, "--"]
  unless cachedOut.exitCode == 0 do
    throw (IO.userError s!"native boundary: dependency checkout {depDir} has staged changes against {rev}")
  let flagOut ← runDepGit depDir #["-c", "core.quotePath=false", "ls-files", "-v", "-z"]
  unless flagOut.exitCode == 0 do
    throw (IO.userError s!"native boundary: git ls-files -v failed in {depDir}: {flagOut.stderr}")
  let flagRecords := (flagOut.stdout.splitOn (String.singleton (Char.ofNat 0))).filter (!·.isEmpty)
  if flagRecords.isEmpty then
    throw (IO.userError s!"native boundary: git ls-files -v returned no tracked files in {depDir}")
  for record in flagRecords do
    unless record.startsWith "H " do
      throw (IO.userError s!"native boundary: dependency checkout {depDir} has non-clean Git index flag: {record}")
  let untrackedOut ← runDepGit depDir
    #["-c", "core.quotePath=false", "ls-files", "--others", "--exclude-standard", "-z"]
  unless untrackedOut.exitCode == 0 && untrackedOut.stdout.isEmpty do
    throw (IO.userError s!"native boundary: dependency checkout {depDir} contains untracked files")
  let wtOut ← runDepGit depDir
    #["-c", "core.symlinks=true", "-c", "core.fsmonitor=false",
      "diff", "--raw", "-z", "--no-abbrev", "--no-renames", "--no-ext-diff", "--no-textconv",
      "--ignore-submodules=none", rev, "--"]
  unless wtOut.exitCode == 0 do
    throw (IO.userError s!"native boundary: git diff failed in {depDir}: {wtOut.stderr}")
  unless wtOut.stdout.isEmpty do
    let tokens := wtOut.stdout.splitOn (String.singleton (Char.ofNat 0))
    unless tokens.getLast? == some "" do
      throw (IO.userError s!"native boundary: unterminated git diff output in {depDir}")
    checkDepRawDiff depDir configFile manifestFile tokens.dropLast

private def readDepLakeDir (depDir : System.FilePath) (manifestFile : String) : IO String := do
  let manifestPath ← ensureNoSymlinkChain depDir [manifestFile] false
  let parsed ← IO.ofExcept (Json.parse (← IO.FS.readFile manifestPath))
  match parsed.getObjVal? "lakeDir" with
  | .ok val =>
    let depLakeDir ← IO.ofExcept val.getStr?
    discard (IO.ofExcept (cleanRelParts depLakeDir))
    return depLakeDir
  | .error _ => return ".lake"

private def admitManifest : IO ManifestLock := do
  AcornTrackedFiles.ensureTrackedRegular "." "lean/" "Bootstrap.lean" true
  AcornTrackedFiles.ensureTrackedRegular "." "lean/" "lakefile.lean" true
  AcornTrackedFiles.ensureTrackedRegular "." "lean/" "lake-manifest.json" true
  AcornTrackedFiles.ensureTrackedRegular "." "lean/" "lean-toolchain" true
  let lock ← IO.ofExcept (Json.parse (← IO.FS.readFile "lake-manifest.json"))
  let version ← IO.ofExcept (lock.getObjValAs? String "version")
  let rootPkgRaw ← IO.ofExcept (lock.getObjValAs? String "name")
  let rootPkgName := rootPkgRaw.toName.toString (escape := false)
  let packagesDir ← IO.ofExcept (lock.getObjValAs? String "packagesDir")
  let lakeDir ← IO.ofExcept (lock.getObjValAs? String "lakeDir")
  let packages ← IO.ofExcept (lock.getObjValAs? (Array Json) "packages")
  let mut rawEntries : List (String × String × String × String × String × Bool) := []
  for entry in packages do
    let name ← IO.ofExcept (entry.getObjValAs? String "name")
    let entryType ← IO.ofExcept (entry.getObjValAs? String "type")
    let rev ← IO.ofExcept (entry.getObjValAs? String "rev")
    let configFile ← IO.ofExcept (entry.getObjValAs? String "configFile")
    let manifestFile ← IO.ofExcept (entry.getObjValAs? String "manifestFile")
    let subDir ← IO.ofExcept (entry.getObjVal? "subDir")
    rawEntries := (name, entryType, rev, configFile, manifestFile, subDir == Json.null) :: rawEntries
  let specs ← IO.ofExcept (validateManifestLayout version rootPkgName packagesDir lakeDir rawEntries.reverse)
  let lakeParts ← IO.ofExcept (cleanRelParts lakeDir)
  let pkgDirParts ← IO.ofExcept (cleanRelParts packagesDir)
  let verifiedLake ← ensureNoSymlinkChain "." lakeParts true
  let verifiedPkgs ← ensureNoSymlinkChain "." pkgDirParts true
  let realRoot ← IO.FS.realPath "."
  let realLake ← IO.FS.realPath verifiedLake
  let realPkgs ← IO.FS.realPath verifiedPkgs
  unless realLake == realRoot / lakeDir do
    throw (IO.userError s!"native boundary: {lakeDir} resolves outside workspace")
  unless realPkgs == realRoot / packagesDir do
    throw (IO.userError s!"native boundary: {packagesDir} resolves outside workspace")
  if (← symlinkMetadata? (verifiedLake / "package-overrides.json")).isSome then
    throw (IO.userError "native boundary: unbound package-overrides.json; remove ambient override")
  let mut seenNames : Array Name := #[]
  let mut deps : Array LockedPackage := #[]
  for spec in specs do
    let decoded := spec.rawName.toName
    let dirName := decoded.toString (escape := false)
    unless dirName == spec.dirName && !seenNames.contains decoded do
      throw (IO.userError s!"native boundary: inconsistent or duplicate locked dependency {spec.rawName}")
    seenNames := seenNames.push decoded
    let depDir : System.FilePath := System.FilePath.mk packagesDir / dirName
    ensureRegularDir depDir
    let realDep ← IO.FS.realPath depDir
    unless realDep == realPkgs / dirName do
      throw (IO.userError s!"native boundary: dependency {depDir} resolves outside {packagesDir}")
    if let some gm ← symlinkMetadata? (depDir / ".git") then
      unless gm.type == .dir || gm.type == .file do
        throw (IO.userError s!"native boundary: non-regular .git in {depDir}")
      verifyLockedDepGit depDir realDep spec.rev spec.configFile spec.manifestFile
    discard (ensureNoSymlinkChain depDir [spec.configFile] false)
    let depLakeDir ← readDepLakeDir depDir spec.manifestFile
    let irDir := depDir / depLakeDir / "build" / "ir"
    deps := deps.push { name := decoded, dirName, rev := spec.rev, pkgDir := depDir, lakeDir := depLakeDir, irDir }
  return { rootPkgName, lakeDir, packagesDir, deps }

private def queryLakeBatch (contextLabel : String) (specs : Array String) : IO (Array Json) := do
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
      throw (IO.userError s!"native boundary: {contextLabel}: Lake reports missing or stale \
        native artifacts (status {output.exitCode}): {(output.stdout ++ output.stderr).trimAscii}")
    let lines := output.stdout.splitOn "\n"
    unless lines.length == chunk.size + 1 && lines.getLast? == some "" do
      throw (IO.userError s!"native boundary: {contextLabel}: Lake query answer count mismatch")
    for line in lines.dropLast do
      if line.isEmpty then
        throw (IO.userError s!"native boundary: {contextLabel}: empty JSON line from Lake query")
      results := results.push (← IO.ofExcept (Json.parse line))
    start := stop
  return results

private def requireLakeString (label : String) (json : Json) : IO String :=
  IO.ofExcept ((json.getStr?).mapError fun e => s!"native boundary: {label}: malformed Lake path: {e}")

private def parseTransImports (label : String) (json : Json) : IO (Array Name) := do
  let arr ← IO.ofExcept ((json.getArr?).mapError fun e =>
    s!"native boundary: {label}: malformed Lake transImports: {e}")
  let mut mods : Array Name := #[]
  for item in arr do
    let s ← IO.ofExcept ((item.getStr?).mapError fun e =>
      s!"native boundary: {label}: malformed Lake transImports entry: {e}")
    let mod := s.toName
    unless requestText mod == some s do
      throw (IO.userError s!"native boundary: {label}: unsupported transitive import name {s}")
    mods := mods.push mod
  return mods

public def forbiddenRuntimePackage (dirName : String) : Bool :=
  ["floatlib", "lean-intent", "mathlib", "regula"].contains (toLowerAscii dirName)

private def verifyIrBundle (pkgDir : System.FilePath) (lakeDir : String) (mod : Name)
    (answeredC answeredObj : System.FilePath) :
    IO (System.FilePath × System.FilePath × System.FilePath × String × String) := do
  let some parts := moduleComponents? mod
    | throw (IO.userError s!"native boundary: invalid module path components for {mod}")
  let some cParts := moduleFileParts? parts "c"
    | throw (IO.userError s!"native boundary: empty module path for {mod}")
  let some objParts := moduleFileParts? parts "c.o.export"
    | throw (IO.userError s!"native boundary: empty module path for {mod}")
  let some traceParts := moduleFileParts? parts "c.o.export.trace"
    | throw (IO.userError s!"native boundary: empty module path for {mod}")
  let lakeParts ← IO.ofExcept (cleanRelParts lakeDir)
  let irPrefix := lakeParts ++ ["build", "ir"]
  let (_, realC) ← ensureContainedRegular pkgDir answeredC (some (irPrefix ++ cParts))
  let (_, realObj) ← ensureContainedRegular pkgDir answeredObj (some (irPrefix ++ objParts))
  let traceCand : System.FilePath := answeredObj.toString ++ ".trace"
  let (_, realTrace) ← ensureContainedRegular pkgDir traceCand (some (irPrefix ++ traceParts))
  if let some bcParts := moduleFileParts? parts "bc.o" then
    let bcPath := pkgDir / String.intercalate "/" (irPrefix ++ bcParts)
    if (← symlinkMetadata? bcPath).isSome then
      throw (IO.userError s!"native boundary: unreviewed LLVM bitcode artifact for {mod}: {bcPath}")
  if let some bcTraceParts := moduleFileParts? parts "bc.o.trace" then
    let bcTracePath := pkgDir / String.intercalate "/" (irPrefix ++ bcTraceParts)
    if (← symlinkMetadata? bcTracePath).isSome then
      throw (IO.userError s!"native boundary: unreviewed LLVM bitcode trace for {mod}: {bcTracePath}")
  let cSuffix := "/" ++ String.intercalate "/" cParts
  let objSuffix := "/" ++ String.intercalate "/" objParts
  return (realC, realObj, realTrace, cSuffix, objSuffix)

private def findOwningPackage (deps : Array LockedPackage) (candidate : System.FilePath) :
    IO (Option LockedPackage) := do
  for dep in deps do
    let ok ← try
      discard (relativePartsUnder dep.pkgDir (← IO.FS.realPath dep.pkgDir) candidate)
      pure true
    catch _ => pure false
    if ok then
      return some dep
  return none

private def walkIrFiles : Nat → System.FilePath → System.FilePath → List String →
    Array (List String × System.FilePath) → IO (Array (List String × System.FilePath))
  | 0, dir, _, _, _ =>
    throw (IO.userError s!"native boundary: IR directory nesting depth exceeded under {dir}")
  | fuel + 1, dir, realDir, relPrefix, acc => do
    let entries ← dir.readDir
    let mut out := acc
    for entry in entries do
      let name := entry.fileName
      let path := dir / name
      let entryMeta ← path.symlinkMetadata
      let rel := relPrefix ++ [name]
      match entryMeta.type with
      | .file =>
        let realPath ← IO.FS.realPath path
        unless realPath == realDir / name do
          throw (IO.userError s!"native boundary: IR file {path} resolves outside {realDir}")
        out := out.push (rel, realPath)
      | .dir =>
        let realSub ← IO.FS.realPath path
        unless realSub == realDir / name do
          throw (IO.userError s!"native boundary: IR directory {path} resolves outside {realDir}")
        out ← walkIrFiles fuel path realSub rel out
      | _ =>
        throw (IO.userError s!"native boundary: non-regular entry in IR directory: {path}")
    return out

private def moduleFromRelC (relParts : List String) : Except String Name := do
  let some last := relParts.getLast?
    | throw "empty IR relative path"
  unless last.endsWith ".c" && last.length > 2 do
    throw s!"unexpected C filename {last}"
  let stem := (last.dropEnd 2).toString
  let modParts := relParts.dropLast ++ [stem]
  if modParts.any (·.isEmpty) then
    throw s!"empty module segment in {String.intercalate "/" relParts}"
  return modParts.foldl Name.str .anonymous

private def auditLockedPackages (manifest : ManifestLock)
    (strictAuditedTraces : Std.HashSet String) : IO Nat := do
  let mut auditedUpstream := 0
  for dep in manifest.deps do
    let some irMeta ← symlinkMetadata? dep.irDir | continue
    unless irMeta.type == .dir do
      throw (IO.userError s!"native boundary: non-directory IR path in {dep.dirName}: {dep.irDir}")
    let lakeParts ← IO.ofExcept (cleanRelParts dep.lakeDir)
    discard (ensureNoSymlinkChain dep.pkgDir (lakeParts ++ ["build", "ir"]) true)
    let realDep ← IO.FS.realPath dep.pkgDir
    let realIr ← IO.FS.realPath dep.irDir
    unless realIr == realDep / dep.lakeDir / "build" / "ir" do
      throw (IO.userError s!"native boundary: IR directory {dep.irDir} resolves outside {dep.pkgDir}")
    let files ← walkIrFiles 32 dep.irDir realIr [] #[]
    let mut regularByRel : Std.HashSet String := {}
    for (relParts, _) in files do
      regularByRel := regularByRel.insert (String.intercalate "/" relParts)
    for (relParts, realPath) in files do
      let rel := String.intercalate "/" relParts
      if rel.endsWith ".bc.o" || rel.endsWith ".bc.o.trace" then
        throw (IO.userError s!"native boundary: unreviewed LLVM bitcode artifact in {dep.dirName}: {rel}")
      if rel.endsWith ".c.o.export" || rel.endsWith ".c.o.noexport" then
        let traceRel := rel ++ ".trace"
        unless regularByRel.contains traceRel do
          throw (IO.userError s!"native boundary: compiled object lacks compile trace in {dep.dirName}: {rel}")
        let cRel := if rel.endsWith ".c.o.export" then
            (rel.dropEnd ".o.export".length).toString
          else
            (rel.dropEnd ".o.noexport".length).toString
        unless regularByRel.contains cRel do
          throw (IO.userError s!"native boundary: compiled object lacks C source in {dep.dirName}: {rel}")
      if rel.endsWith ".c.o.export.trace" || rel.endsWith ".c.o.noexport.trace" then
        let objRel := (rel.dropEnd ".trace".length).toString
        let cRel := if rel.endsWith ".c.o.export.trace" then
            (rel.dropEnd ".o.export.trace".length).toString
          else
            (rel.dropEnd ".o.noexport.trace".length).toString
        unless regularByRel.contains objRel do
          throw (IO.userError s!"native boundary: compile trace lacks object file in {dep.dirName}: {rel}")
        unless regularByRel.contains cRel do
          throw (IO.userError s!"native boundary: compile trace lacks C source in {dep.dirName}: {rel}")
        if strictAuditedTraces.contains realPath.toString then
          continue
        let cParts := cRel.splitOn "/"
        let modName ← IO.ofExcept (moduleFromRelC cParts)
        let cReal := realIr / cRel
        compileFlags (← read realPath) (requireNoFastMath := false)
          (expectedCSuffix? := some ("/" ++ cRel)) (expectedOSuffix? := some ("/" ++ objRel))
        primitives modName (← read cReal)
        auditedUpstream := auditedUpstream + 1
  return auditedUpstream

private def routeModule (irCPaths : NameMap System.FilePath) (owner : String) : Name :=
  let direct := (owner.splitOn "/").foldl Name.str .anonymous
  if irCPaths.contains direct then direct
  else
    let full := if owner.startsWith "Entry/" then owner else "Acorn/" ++ owner
    (full.splitOn "/").foldl Name.str .anonymous

private def readIrC (irCPaths : NameMap System.FilePath) (mod : Name) : IO String := do
  let some path := irCPaths.find? mod
    | throw (IO.userError s!"native boundary: missing verified C artifact for {mod}")
  read path

public unsafe def audit : IO Unit := do
  let manifest ← admitManifest
  let allRootModules ← AcornModuleInventory.allModules
  let modules ← AcornModuleInventory.projectModules
  let nativeModules := modules.filter AcornModuleInventory.nativeModule
  require (!nativeModules.isEmpty) "empty admitted native module inventory"
  let mut rootSpecs : Array String := #[]
  for mod in nativeModules do
    let some text := requestText mod
      | throw (IO.userError s!"native boundary: unsupported module name {mod}")
    rootSpecs := rootSpecs.push s!"@/+{text}:transImports"
    rootSpecs := rootSpecs.push s!"@/+{text}:c"
    rootSpecs := rootSpecs.push s!"@/+{text}:c.o.export"
  let rootAnswers ← queryLakeBatch "root native modules" rootSpecs
  let mut irCPaths : NameMap System.FilePath := {}
  let mut strictAuditedTraces : Std.HashSet String := {}
  let mut externalSeen : NameSet := {}
  let mut externalNativeMods : Array Name := #[]
  for h : i in [:nativeModules.size] do
    let owner := nativeModules[i]
    let base := 3 * i
    let trans ← parseTransImports owner.toString rootAnswers[base]!
    let cAns ← requireLakeString s!"{owner}:c" rootAnswers[base + 1]!
    let objAns ← requireLakeString s!"{owner}:c.o.export" rootAnswers[base + 2]!
    let (realC, _, realTrace, cSuffix, objSuffix) ←
      verifyIrBundle "." manifest.lakeDir owner cAns objAns
    irCPaths := irCPaths.insert owner realC
    strictAuditedTraces := strictAuditedTraces.insert realTrace.toString
    primitives owner (← read realC)
    compileFlags (← read realTrace) (requireNoFastMath := true)
      (expectedCSuffix? := some cSuffix) (expectedOSuffix? := some objSuffix)
    for imp in trans do
      if allRootModules.contains imp then
        require (nativeModules.contains imp)
          s!"native module {owner} transitively imports non-native root module {imp}"
      else if !externalSeen.contains imp then
        externalSeen := externalSeen.insert imp
        externalNativeMods := externalNativeMods.push imp
  if !externalNativeMods.isEmpty then
    let mut extSpecs : Array String := #[]
    for imp in externalNativeMods do
      let some text := requestText imp
        | throw (IO.userError s!"native boundary: unsupported transitive module name {imp}")
      extSpecs := extSpecs.push s!"+{text}:c"
      extSpecs := extSpecs.push s!"+{text}:c.o.export"
    let extAnswers ← queryLakeBatch "transitive native dependencies" extSpecs
    for h : i in [:externalNativeMods.size] do
      let imp := externalNativeMods[i]
      let base := 2 * i
      let cAns ← requireLakeString s!"{imp}:c" extAnswers[base]!
      let objAns ← requireLakeString s!"{imp}:c.o.export" extAnswers[base + 1]!
      let some dep ← findOwningPackage manifest.deps cAns
        | throw (IO.userError s!"native boundary: transitive native module {imp} resolves outside manifest-locked packages")
      require (!forbiddenRuntimePackage dep.dirName)
        s!"native closure leaks forbidden proof/tooling package {dep.dirName} via {imp}"
      let (realC, _, realTrace, cSuffix, objSuffix) ←
        verifyIrBundle dep.pkgDir dep.lakeDir imp cAns objAns
      irCPaths := irCPaths.insert imp realC
      strictAuditedTraces := strictAuditedTraces.insert realTrace.toString
      primitives imp (← read realC)
      compileFlags (← read realTrace) (requireNoFastMath := true)
        (expectedCSuffix? := some cSuffix) (expectedOSuffix? := some objSuffix)
  let auditedUpstream ← auditLockedPackages manifest strictAuditedTraces
  require (auditedUpstream + externalNativeMods.size > 0)
    "empty upstream locked package native audit scope"
  let closureModules := nativeModules ++ externalNativeMods
  require (!AcornNativeRoutes.routes.isEmpty) "empty reviewed call route inventory"
  for (owner, symbol, calls) in AcornNativeRoutes.routes do
    let mod := routeModule irCPaths owner
    require (closureModules.contains mod) s!"route owner {mod} is not an admitted native module"
    orderedCalls (← readIrC irCPaths mod) symbol calls
  for (owner, symbol, closures) in AcornNativeRoutes.closures do
    let mod := routeModule irCPaths owner
    require (closureModules.contains mod) s!"closure owner {mod} is not an admitted native module"
    orderedClosures (← readIrC irCPaths mod) symbol closures
  for (owner, symbol) in AcornNativeRoutes.selfTailJumps do
    let mod := routeModule irCPaths owner
    require (closureModules.contains mod) s!"tail-jump owner {mod} is not an admitted native module"
    selfTailJump (← readIrC irCPaths mod) symbol
  AcornNativeResourceAudit.audit closureModules irCPaths
  IO.println s!"native boundary: {nativeModules.size} root modules, {externalNativeMods.size} transitive native deps, {auditedUpstream} locked upstream objects, {AcornNativeRoutes.routes.size} reviewed call routes; flags and primitives admitted"

private theorem forbiddenFloatArgument_rejects_fp_contract_fast :
    forbiddenFloatArgument "-ffp-contract=fast" = true := by decide

private theorem forbiddenFloatArgument_rejects_fast_math :
    forbiddenFloatArgument "-ffast-math" = true := by decide

private theorem forbiddenFloatArgument_rejects_ofast :
    forbiddenFloatArgument "-Ofast" = true := by decide

private theorem allowedArgument_rejects_fp_contract_fast :
    allowedArgument "-ffp-contract=fast" = false := by decide

private theorem allowedArgument_rejects_fast_math :
    allowedArgument "-ffast-math" = false := by decide

private theorem allowedArgument_admits_strict_flags :
    allowedArgument "-ffp-contract=off" = true &&
      allowedArgument "-fno-fast-math" = true &&
      allowedArgument "-fPIC" = true := by decide

private theorem checkCommandArgs_rejects_fp_contract_fast :
    (checkCommandArgs false (some "/P/F.c") (some "/P/F.c.o.export")
      ["/clang", "-c", "-o", "/P/F.c.o.export", "/P/F.c",
        "-ffp-contract=off", "-ffp-contract=fast"]).isOk = false := by decide

private theorem checkCommandArgs_rejects_fast_math :
    (checkCommandArgs true (some "/A/M.c") (some "/A/M.c.o.export")
      ["/clang", "-c", "-o", "/A/M.c.o.export", "/A/M.c",
        "-ffp-contract=off", "-fno-fast-math", "-ffast-math"]).isOk = false := by decide

private theorem checkCommandArgs_rejects_missing_no_fast_math_strict :
    (checkCommandArgs true (some "/A/M.c") (some "/A/M.c.o.export")
      ["/clang", "-c", "-o", "/A/M.c.o.export", "/A/M.c", "-ffp-contract=off"]).isOk = false := by decide

private theorem checkCommandArgs_rejects_missing_fp_contract_off_upstream :
    (checkCommandArgs false (some "/P/F.c") (some "/P/F.c.o.export")
      ["/clang", "-c", "-o", "/P/F.c.o.export", "/P/F.c", "-O3"]).isOk = false := by decide

private theorem checkCommandArgs_rejects_non_clang :
    (checkCommandArgs true (some "/A/M.c") (some "/A/M.c.o.export")
      ["/bin/gcc", "-c", "-o", "/A/M.c.o.export", "/A/M.c",
        "-ffp-contract=off", "-fno-fast-math"]).isOk = false := by decide

private theorem checkCommandArgs_rejects_swapped_trace_target :
    (checkCommandArgs true (some "/A/M.c") (some "/A/M.c.o.export")
      ["/clang", "-c", "-o", "/A/N.c.o.export", "/A/N.c",
        "-ffp-contract=off", "-fno-fast-math"]).isOk = false := by decide

private theorem checkCommandArgs_rejects_duplicate_output :
    (checkCommandArgs true (some "/A/M.c") (some "/A/M.c.o.export")
      ["/clang", "-c", "-o", "/A/M.c.o.export", "-o", "/tmp/x.o", "/A/M.c",
        "-ffp-contract=off", "-fno-fast-math"]).isOk = false := by decide

private theorem checkCommandArgs_rejects_multiple_c_inputs :
    (checkCommandArgs true (some "/A/M.c") (some "/A/M.c.o.export")
      ["/clang", "-c", "-o", "/A/M.c.o.export", "/A/M.c", "/tmp/evil.c",
        "-ffp-contract=off", "-fno-fast-math"]).isOk = false := by decide

private theorem checkCommandArgs_accepts_valid_upstream :
    (checkCommandArgs false (some "/R/A.c") (some "/R/A.c.o.export")
      ["/clang", "-c", "-o", "/R/A.c.o.export", "/R/A.c",
        "-ffp-contract=off", "-O3", "-DNDEBUG", "-DLEAN_EXPORTING"]).isOk = true := by decide

private theorem checkCompileLogMessages_rejects_empty_log :
    (checkCompileLogMessages false none none []).isOk = false := by decide

private theorem checkCompileLogMessages_rejects_two_commands :
    (checkCompileLogMessages false none none
      [".> /clang -c -ffp-contract=off", ".> /clang -c -ffp-contract=off"]).isOk = false := by decide

private theorem checkCompileLogMessages_accepts_one_command :
    (checkCompileLogMessages false none none
      [".> /clang -c -ffp-contract=off"]).isOk = true := by decide

private theorem checkPrimitives_rejects_unchecked_float :
    (checkPrimitives `External.Mod "x = lean_float_sin(y);").isOk = false := by decide

private theorem checkPrimitives_rejects_unchecked_to_float :
    (checkPrimitives `External.Mod "x = lean_uint32_to_float(y);").isOk = false := by decide

private theorem checkPrimitives_rejects_endurance_only_on_other :
    (checkPrimitives `Acorn.Arithmetic "x = lean_float_decLt(a, b);").isOk = false := by decide

private theorem checkPrimitives_admits_reviewed_float_add :
    (checkPrimitives `External.Mod "x = lean_float_add(a, b);").isOk = true := by decide

private theorem validateManifestLayout_rejects_empty_packages :
    (validateManifestLayout "1.3.0" "acorn" ".lake/packages" ".lake" []).isOk = false := by decide

private theorem validateManifestLayout_rejects_path_dep :
    (validateManifestLayout "1.3.0" "acorn" ".lake/packages" ".lake"
      [("dep", "path", "0123456789abcdef0123456789abcdef01234567", "lakefile.lean", "lake-manifest.json", true)]).isOk = false := by decide

private theorem validateManifestLayout_rejects_bad_rev :
    (validateManifestLayout "1.3.0" "acorn" ".lake/packages" ".lake"
      [("dep", "git", "not-a-sha", "lakefile.lean", "lake-manifest.json", true)]).isOk = false := by decide

private theorem validateManifestLayout_rejects_subdir :
    (validateManifestLayout "1.3.0" "acorn" ".lake/packages" ".lake"
      [("dep", "git", "0123456789abcdef0123456789abcdef01234567", "lakefile.lean", "lake-manifest.json", false)]).isOk = false := by decide

private theorem validateManifestLayout_accepts_escaped_pkg_name :
    (validateManifestLayout "1.3.0" "other-pkg" ".lake/packages" ".lake"
      [("«lean-intent»", "git", "0123456789abcdef0123456789abcdef01234567", "lakefile.toml", "lake-manifest.json", true)]).isOk = true := by decide

private theorem forbiddenRuntimePackage_blocks_proof_pkgs :
    forbiddenRuntimePackage "floatlib" = true &&
      forbiddenRuntimePackage "lean-intent" = true &&
      forbiddenRuntimePackage "mathlib" = true &&
      forbiddenRuntimePackage "regula" = true &&
      forbiddenRuntimePackage "acorn-primitives" = false := by decide

end AcornNativeAudit

public unsafe def main (args : List String) : IO UInt32 := do
  unless args.isEmpty do
    IO.eprintln "usage: native-audit"
    return 1
  try
    AcornNativeAudit.audit
    return 0
  catch error =>
    IO.eprintln s!"native-audit: {error}"
    return 1
