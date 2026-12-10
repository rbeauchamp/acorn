module

public import Lean.Data.Name
import Lean.Data.NameMap.Basic
import Lean.Data.Json.Parser
import Lean.Data.Json.FromToJson.Basic
import Std.Data.HashSet.Basic
import AcornTools.Artifacts
import AcornTools.ModuleInventory
import AcornTools.Native.IRCheck
import AcornTools.Native.Routes
import AcornTools.Native.Resources
import AcornTools.Native.RuntimeResources

namespace AcornNativeAudit
open Lean

public def require (condition : Bool) (message : String) : IO Unit :=
  unless condition do throw (IO.userError s!"native boundary: {message}")

public def read (path : System.FilePath) : IO String := do
  let entryMeta ← path.symlinkMetadata
  unless entryMeta.type == .file do
    throw (IO.userError s!"native boundary: non-regular file {path}")
  IO.FS.readFile path

private def hasPrefix (s pfx : String) : Bool :=
  pfx.toList.isPrefixOf s.toList

private def hasSuffix (s sfx : String) : Bool :=
  sfx.toList.isSuffixOf s.toList

private def toLowerAscii (s : String) : String :=
  String.ofList (s.toList.map fun c =>
    if 'A' ≤ c && c ≤ 'Z' then Char.ofNat (c.toNat + 32) else c)

private def splitCharsBy (isSep : Char → Bool) : List Char → List Char → List String
  | [], cur => if cur.isEmpty then [] else [String.ofList cur.reverse]
  | c :: rest, cur =>
    if isSep c then
      if cur.isEmpty then splitCharsBy isSep rest []
      else String.ofList cur.reverse :: splitCharsBy isSep rest []
    else
      splitCharsBy isSep rest (c :: cur)

public def primitiveAllowed (owner : Name) (token : String) : Bool :=
  ["lean_float_of_bits", "lean_float_to_bits", "lean_float_add", "lean_float_sub",
    "lean_float_mul", "lean_float_div", "lean_float_once", "lean_float32_of_bits",
    "lean_float32_to_bits", "lean_float32_add", "lean_float32_sub", "lean_float32_mul",
    "lean_float32_div", "lean_float32_once", "lean_float32_to_float", "lean_float32_to_uint8",
    "lean_float_to_float32", "lean_uint64_to_float", "lean_uint64_to_float32"].contains token ||
  (AcornArtifacts.nameEq owner `Acorn.Host.Endurance &&
    ["lean_float_decLt", "lean_float_decLe", "lean_float32_isnan", "lean_float32_isinf",
      "lean_float32_of_nat", "lean_float_of_nat"].contains token) ||
  (AcornArtifacts.nameEq owner `Acorn.Host.Viewer.BrowserMath &&
    ["lean_float_of_nat", "lean_float_isnan", "lean_float_isinf", "lean_float_decLt",
      "lean_float_negate", "lean_float_beq"].contains token)

private def formatName : Name → String
  | .anonymous => ""
  | .str .anonymous seg => seg
  | .str parent seg => formatName parent ++ "." ++ seg
  | .num .anonymous n => toString n
  | .num parent n => formatName parent ++ "." ++ toString n

private def leanFloatBytes : ByteArray := "lean_float".toByteArray
private def toFloatBytes : ByteArray := "_to_float".toByteArray

private def isAsciiTokByte (b : UInt8) : Bool :=
  ('a'.toUInt8 ≤ b && b ≤ 'z'.toUInt8) ||
  ('A'.toUInt8 ≤ b && b ≤ 'Z'.toUInt8) ||
  ('0'.toUInt8 ≤ b && b ≤ '9'.toUInt8) ||
  b == '_'.toUInt8

private def bytesMatchAtAux (bs pat : ByteArray) (pos : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | rem + 1, k =>
    if hk : k < pat.size then
      if hp : pos + k < bs.size then
        if bs[pos + k] == pat[k] then bytesMatchAtAux bs pat pos rem (k + 1) else false
      else false
    else true

private def sliceContainsBytesAux (bs pat : ByteArray) (stop : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | rem + 1, i =>
    if i + pat.size ≤ stop then
      if bytesMatchAtAux bs pat i pat.size 0 then true
      else sliceContainsBytesAux bs pat stop rem (i + 1)
    else false

private def sliceContainsBytes (bs pat : ByteArray) (start stop : Nat) : Bool :=
  !pat.isEmpty && stop ≤ bs.size && pat.size ≤ stop - start &&
    sliceContainsBytesAux bs pat stop (stop - start - pat.size + 1) start

private def isFloatPrimitiveSlice (bs : ByteArray) (st en : Nat) : Bool :=
  en ≤ bs.size &&
    ((leanFloatBytes.size ≤ en - st &&
        bytesMatchAtAux bs leanFloatBytes st leanFloatBytes.size 0) ||
      sliceContainsBytes bs toFloatBytes st en)

private def isFloatPrimitiveToken (tok : String) : Bool :=
  let bs := tok.toByteArray
  isFloatPrimitiveSlice bs 0 bs.size

private def sliceToString (bs : ByteArray) (st en : Nat) : String :=
  (String.fromUTF8? (bs.extract st en)).getD ""

private def foldIdentSpansAux {α : Type} (s : String) (bs : ByteArray)
    (f : α → Nat → Nat → α) : Nat → Nat → Option Nat → α → α
  | 0, _, _, acc => acc
  | fuel + 1, i, tokStart, acc =>
    if h : i < bs.size then
      let b := bs[i]
      if b < 128 then
        if isAsciiTokByte b then
          let nextStart := match tokStart with | some _ => tokStart | none => some i
          foldIdentSpansAux s bs f fuel (i + 1) nextStart acc
        else
          match tokStart with
          | some st => foldIdentSpansAux s bs f fuel (i + 1) none (f acc st i)
          | none => foldIdentSpansAux s bs f fuel (i + 1) none acc
      else
        let c := String.Pos.Raw.get s ⟨i⟩
        let nextPos := String.Pos.Raw.next s ⟨i⟩
        let nextI := max (i + 1) nextPos.byteIdx
        if c.isAlphanum || c == '_' then
          let nextStart := match tokStart with | some _ => tokStart | none => some i
          foldIdentSpansAux s bs f fuel nextI nextStart acc
        else
          match tokStart with
          | some st => foldIdentSpansAux s bs f fuel nextI none (f acc st i)
          | none => foldIdentSpansAux s bs f fuel nextI none acc
    else
      match tokStart with
      | some st => f acc st bs.size
      | none => acc

private def checkIdentSpansAux (s : String) (bs : ByteArray)
    (f : Nat → Nat → Except String Unit) : Nat → Nat → Option Nat → Except String Unit
  | 0, _, _ => .ok ()
  | fuel + 1, i, tokStart =>
    if h : i < bs.size then
      let b := bs[i]
      if b < 128 then
        if isAsciiTokByte b then
          let nextStart := match tokStart with | some _ => tokStart | none => some i
          checkIdentSpansAux s bs f fuel (i + 1) nextStart
        else
          match tokStart with
          | some st =>
            match f st i with
            | .ok () => checkIdentSpansAux s bs f fuel (i + 1) none
            | .error msg => .error msg
          | none => checkIdentSpansAux s bs f fuel (i + 1) none
      else
        let c := String.Pos.Raw.get s ⟨i⟩
        let nextPos := String.Pos.Raw.next s ⟨i⟩
        let nextI := max (i + 1) nextPos.byteIdx
        if c.isAlphanum || c == '_' then
          let nextStart := match tokStart with | some _ => tokStart | none => some i
          checkIdentSpansAux s bs f fuel nextI nextStart
        else
          match tokStart with
          | some st =>
            match f st i with
            | .ok () => checkIdentSpansAux s bs f fuel nextI none
            | .error msg => .error msg
          | none => checkIdentSpansAux s bs f fuel nextI none
    else
      match tokStart with
      | some st => f st bs.size
      | none => .ok ()

private def scanIdentTokens (source : String) : List String :=
  let bs := source.toByteArray
  (foldIdentSpansAux source bs (fun acc st en => sliceToString bs st en :: acc)
    (bs.size + 1) 0 none []).reverse

public def checkPrimitives (owner : Name) (source : String) : Except String Unit :=
  let bs := source.toByteArray
  checkIdentSpansAux source bs
    (fun st en =>
      if isFloatPrimitiveSlice bs st en then
        match String.fromUTF8? (bs.extract st en) with
        | some token =>
          if primitiveAllowed owner token then .ok ()
          else .error s!"{formatName owner}: unreviewed native primitive {token}"
        | none => .ok ()
      else .ok ())
    (bs.size + 1) 0 none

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

private def verifyIrBundle (pkgDir : System.FilePath) (mod : Name)
    (answeredC answeredObj : System.FilePath) :
    IO (System.FilePath × System.FilePath × System.FilePath × String × String) := do
  let some parts := AcornArtifacts.moduleComponents? mod
    | throw (IO.userError s!"native boundary: invalid module path components for {mod}")
  let some cParts := AcornArtifacts.moduleFileParts? parts "c"
    | throw (IO.userError s!"native boundary: empty module path for {mod}")
  let some objParts := AcornArtifacts.moduleFileParts? parts "c.o.export"
    | throw (IO.userError s!"native boundary: empty module path for {mod}")
  let realC ← AcornArtifacts.ensureContainedIrArtifact pkgDir parts "c" answeredC
  let realObj ← AcornArtifacts.ensureContainedIrArtifact pkgDir parts "c.o.export" answeredObj
  let traceCand : System.FilePath := answeredObj.toString ++ ".trace"
  let realTrace ← AcornArtifacts.ensureContainedIrArtifact pkgDir parts "c.o.export.trace" traceCand
  let irPrefix := [".lake", "build", "ir"]
  if let some bcParts := AcornArtifacts.moduleFileParts? parts "bc.o" then
    let bcPath := pkgDir / String.intercalate "/" (irPrefix ++ bcParts)
    if (← AcornArtifacts.symlinkMetadata? bcPath).isSome then
      throw (IO.userError s!"native boundary: unreviewed LLVM bitcode artifact for {mod}: {bcPath}")
  if let some bcTraceParts := AcornArtifacts.moduleFileParts? parts "bc.o.trace" then
    let bcTracePath := pkgDir / String.intercalate "/" (irPrefix ++ bcTraceParts)
    if (← AcornArtifacts.symlinkMetadata? bcTracePath).isSome then
      throw (IO.userError s!"native boundary: unreviewed LLVM bitcode trace for {mod}: {bcTracePath}")
  let cSuffix := "/" ++ String.intercalate "/" cParts
  let objSuffix := "/" ++ String.intercalate "/" objParts
  return (realC, realObj, realTrace, cSuffix, objSuffix)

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

public def localDepTraceAllowed (isLocalExec isStrictAudited : Bool) (modName : Name)
    (hostApps : Bool) : Except String Bool := do
  if isStrictAudited then
    return true
  if isLocalExec && AcornModuleInventory.nativeModule modName &&
      (hostApps || !AcornModuleInventory.isDeferredHostAppModule modName) then
    throw s!"local executing module {formatName modName} bypassed strict native audit"
  return false

private def isLocalExecutingDep (dep : AcornArtifacts.LockedDep) : Bool :=
  dep.isLocalWorkspace &&
    (AcornModuleInventory.localWorkspacePackageByDir? dep.dirName).any (·.tier.isExecuting)

private def runParallelOrdered {α β : Type} (items : Array α)
    (maxWorkers : Nat) (f : α → IO β) : IO (Array β) := do
  if items.size ≤ 1 || maxWorkers ≤ 1 then
    items.mapM f
  else
    let workers := min maxWorkers items.size
    let mut tasks :
        Array (Task (Except IO.Error (Except (Nat × IO.Error) (Array (Nat × β))))) := #[]
    for w in [:workers] do
      tasks := tasks.push <| ← IO.asTask do
        let mut acc : Array (Nat × β) := #[]
        let mut i := w
        while i < items.size do
          if h : i < items.size then
            try
              let val ← f items[i]
              acc := acc.push (i, val)
            catch err =>
              return .error (i, err)
          i := i + workers
        return .ok acc
    let mut bestErr? : Option (Nat × IO.Error) := none
    let mut slots : Array (Option β) := Array.replicate items.size none
    for task in tasks do
      match task.get with
      | .error taskErr =>
        if bestErr?.isNone then bestErr? := some (items.size, taskErr)
      | .ok (.error (idx, err)) =>
        match bestErr? with
        | none => bestErr? := some (idx, err)
        | some (bestIdx, _) =>
          if idx < bestIdx then bestErr? := some (idx, err)
      | .ok (.ok pairs) =>
        for (idx, val) in pairs do
          slots := slots.setIfInBounds idx (some val)
    if let some (_, err) := bestErr? then throw err
    let mut out : Array β := Array.mkEmpty items.size
    for slot in slots do
      match slot with
      | some val => out := out.push val
      | none => throw (IO.userError "native boundary: missing parallel worker result")
    return out

private def discoverLocalExecutingNativeModules (ctx : AcornArtifacts.GuardContext)
    (allRootSet : NameSet) (hostApps : Bool) : IO (Array Name × NameMap Name) := do
  let declaredLocalDirs := (ctx.deps.filter (·.isLocalWorkspace)).toList.map (·.dirName)
  if let some pkgsMeta ← AcornArtifacts.symlinkMetadata? "../packages" then
    unless pkgsMeta.type == .dir do
      throw (IO.userError "native boundary: non-directory local workspace root ../packages")
    let realRoot ← IO.FS.realPath ".."
    let realPackages ← IO.FS.realPath "../packages"
    unless realPackages == realRoot / "packages" do
      throw (IO.userError "native boundary: ../packages resolves outside repository")
    for wp in AcornModuleInventory.localExecutingPackages do
      let wpDir : System.FilePath := wp.relFromLean
      if let some wpMeta ← AcornArtifacts.symlinkMetadata? wpDir then
        unless wpMeta.type == .dir do
          throw (IO.userError s!"native boundary: non-directory local package {wpDir}")
        let realWp ← IO.FS.realPath wpDir
        unless realWp == realPackages / wp.dirName do
          throw (IO.userError s!"native boundary: local package {wpDir} resolves outside {realPackages}")
        if (← AcornArtifacts.symlinkMetadata? (wpDir / ".git")).isSome then
          throw (IO.userError s!"native boundary: local package {wpDir} must not contain nested .git")
        unless declaredLocalDirs.contains wp.dirName do
          throw (IO.userError
            (s!"native boundary: local executing package packages/{wp.dirName} " ++
              "is absent from lake-manifest.json"))
  let mut localDeps :
      Array (AcornArtifacts.LockedDep × AcornModuleInventory.WorkspacePackage) := #[]
  for dep in ctx.deps do
    if dep.isLocalWorkspace then
      let some wp := AcornModuleInventory.localWorkspacePackageByDir? dep.dirName
        | throw (IO.userError s!"native boundary: unlisted local workspace package {dep.dirName}")
      if wp.tier.isExecuting then
        localDeps := localDeps.push (dep, wp)
  let pkgTasks ← localDeps.mapM fun (dep, wp) =>
    IO.asTask (prio := .dedicated) do
      let pkgMods ← AcornModuleInventory.localPackageModules wp true
      return (dep, pkgMods)
  let mut seeded : Array Name := #[]
  let mut seededOwners : NameMap Name := {}
  let mut firstErr? : Option IO.Error := none
  let mut resolved : Array (AcornArtifacts.LockedDep × Array Name) := #[]
  for task in pkgTasks do
    match task.get with
    | .ok pair => resolved := resolved.push pair
    | .error err =>
      if firstErr?.isNone then firstErr? := some err
  if let some err := firstErr? then throw err
  for (dep, pkgMods) in resolved do
    for mod in pkgMods do
      if allRootSet.contains mod then
        throw (IO.userError
          s!"native boundary: local executing module {mod} collides with root module")
      if AcornModuleInventory.nativeModule mod &&
          (hostApps || !AcornModuleInventory.isDeferredHostAppModule mod) then
        if seededOwners.contains mod then
          throw (IO.userError s!"native boundary: duplicate local executing module {mod}")
        seededOwners := seededOwners.insert mod dep.name
        seeded := seeded.push mod
  return (seeded, seededOwners)

private structure UpstreamCheckItem where
  isLocalExec : Bool
  modName : Name
  realPath : System.FilePath
  cReal : System.FilePath
  cRel : String
  objRel : String

private def collectDepUpstreamItems (dep : AcornArtifacts.LockedDep)
    (strictAuditedTraces : Std.HashSet String) (hostApps : Bool) :
    IO (Array UpstreamCheckItem) := do
  let isLocalExec := isLocalExecutingDep dep
  let depIrDir := dep.pkgDir / ".lake" / "build" / "ir"
  let some irMeta ← AcornArtifacts.symlinkMetadata? depIrDir | return #[]
  unless irMeta.type == .dir do
    throw (IO.userError s!"native boundary: non-directory IR path in {dep.dirName}: {depIrDir}")
  discard (AcornArtifacts.ensureNoSymlinkChain dep.pkgDir [".lake", "build", "ir"] true)
  let realDep ← IO.FS.realPath dep.pkgDir
  let realIr ← IO.FS.realPath depIrDir
  unless realIr == realDep / ".lake" / "build" / "ir" do
    throw (IO.userError s!"native boundary: IR directory {depIrDir} resolves outside {dep.pkgDir}")
  let files ← walkIrFiles 32 depIrDir realIr [] #[]
  let mut regularByRel : Std.HashSet String := {}
  for (relParts, _) in files do
    regularByRel := regularByRel.insert (String.intercalate "/" relParts)
  let mut items : Array UpstreamCheckItem := #[]
  for (relParts, realPath) in files do
    let rel := String.intercalate "/" relParts
    if rel.endsWith ".bc.o" || rel.endsWith ".bc.o.trace" then
      let msg := s!"native boundary: unreviewed LLVM bitcode artifact in {dep.dirName}: {rel}"
      throw (IO.userError msg)
    if rel.endsWith ".c.o.export" || rel.endsWith ".c.o.noexport" then
      let traceRel := rel ++ ".trace"
      unless regularByRel.contains traceRel do
        let msg := s!"native boundary: compiled object lacks compile trace in {dep.dirName}: {rel}"
        throw (IO.userError msg)
      let cRel := if rel.endsWith ".c.o.export" then
          (rel.dropEnd ".o.export".length).toString
        else
          (rel.dropEnd ".o.noexport".length).toString
      unless regularByRel.contains cRel do
        let msg := s!"native boundary: compiled object lacks C source in {dep.dirName}: {rel}"
        throw (IO.userError msg)
    if rel.endsWith ".c.o.export.trace" || rel.endsWith ".c.o.noexport.trace" then
      let objRel := (rel.dropEnd ".trace".length).toString
      let cRel := if rel.endsWith ".c.o.export.trace" then
          (rel.dropEnd ".o.export.trace".length).toString
        else
          (rel.dropEnd ".o.noexport.trace".length).toString
      unless regularByRel.contains objRel do
        let msg := s!"native boundary: compile trace lacks object file in {dep.dirName}: {rel}"
        throw (IO.userError msg)
      unless regularByRel.contains cRel do
        let msg := s!"native boundary: compile trace lacks C source in {dep.dirName}: {rel}"
        throw (IO.userError msg)
      let cParts := cRel.splitOn "/"
      let modName ← IO.ofExcept (moduleFromRelC cParts)
      let alreadyStrict ← IO.ofExcept
        ((localDepTraceAllowed isLocalExec (strictAuditedTraces.contains realPath.toString)
            modName hostApps).mapError
          fun msg => s!"native boundary: {msg} in {dep.dirName}")
      if alreadyStrict then
        continue
      items := items.push {
        isLocalExec, modName, realPath,
        cReal := realIr / cRel, cRel, objRel
      }
  return items

private def auditLockedPackages (deps : Array AcornArtifacts.LockedDep)
    (strictAuditedTraces : Std.HashSet String) (hostApps : Bool) : IO Nat := do
  let perDep ← runParallelOrdered deps 8 fun dep =>
    collectDepUpstreamItems dep strictAuditedTraces hostApps
  let mut allItems : Array UpstreamCheckItem := #[]
  for arr in perDep do
    allItems := allItems ++ arr
  discard <| runParallelOrdered allItems 8 fun item => do
    compileFlags (← read item.realPath) (requireNoFastMath := item.isLocalExec)
      (expectedCSuffix? := some ("/" ++ item.cRel))
      (expectedOSuffix? := some ("/" ++ item.objRel))
    primitives item.modName (← read item.cReal)
  return allItems.size

private structure VerifiedNativeUnit where
  mod : Name
  isRoot : Bool
  depName? : Option Name
  realC : System.FilePath
  realTrace : System.FilePath
  cSource : String
  trans : Array (Name × String)
  deriving Inhabited

private def verifyNativeBatchItem (ctx : AcornArtifacts.GuardContext)
    (seededDepOwners : NameMap Name) (mod : Name) (isRoot : Bool)
    (transJson cJson objJson : Json) : IO VerifiedNativeUnit := do
  let trans ← AcornArtifacts.parseTransImports mod.toString transJson
  let cAns ← AcornArtifacts.requireLakeString s!"{mod}:c" cJson
  let objAns ← AcornArtifacts.requireLakeString s!"{mod}:c.o.export" objJson
  if isRoot then
    let (realC, _, realTrace, cSuffix, objSuffix) ← verifyIrBundle "." mod cAns objAns
    let cSource ← read realC
    primitives mod cSource
    compileFlags (← read realTrace) (requireNoFastMath := true)
      (expectedCSuffix? := some cSuffix) (expectedOSuffix? := some objSuffix)
    return { mod, isRoot := true, depName? := none, realC, realTrace, cSource, trans }
  else
    let some dep ← AcornArtifacts.findOwningDep ctx.deps cAns
      | throw (IO.userError
          (s!"native boundary: transitive native module {mod} " ++
            "resolves outside manifest-locked packages"))
    if let some expectedDep := seededDepOwners.find? mod then
      require (dep.name == expectedDep)
        s!"local executing module {mod} resolved to {dep.name}, expected {expectedDep}"
    require (AcornArtifacts.execPackageImportAllowed (some dep.name) mod)
      s!"native closure leaks forbidden proof/tooling package {dep.dirName} or module {mod}"
    let (realC, _, realTrace, cSuffix, objSuffix) ← verifyIrBundle dep.pkgDir mod cAns objAns
    let cSource ← read realC
    primitives mod cSource
    compileFlags (← read realTrace) (requireNoFastMath := true)
      (expectedCSuffix? := some cSuffix) (expectedOSuffix? := some objSuffix)
    return { mod, isRoot := false, depName? := some dep.name, realC, realTrace, cSource, trans }

public unsafe def audit (hostApps : Bool := false) : IO Unit := do
  let allRootModules ← AcornModuleInventory.allTrackedModules
  let ctx ← AcornArtifacts.newGuardContext allRootModules true (some "acorn")
  Lean.initSearchPath ctx.sysroot
  let allRootSet : NameSet := allRootModules.foldl (fun acc m => acc.insert m) {}
  let modules := (allRootModules.filter (!AcornModuleInventory.isArchiveModule ·)).filter
    (!AcornModuleInventory.isToolingModule ·)
  let nativeModules := modules.filter fun mod =>
    AcornModuleInventory.nativeModule mod &&
      (hostApps || !AcornModuleInventory.isDeferredHostAppModule mod)
  require (!nativeModules.isEmpty) "empty admitted native module inventory"
  let nativeSet : NameSet := nativeModules.foldl (fun acc m => acc.insert m) {}
  let (seededLocalMods, seededDepOwners) ←
    discoverLocalExecutingNativeModules ctx allRootSet hostApps
  let mut initialItems : Array (Name × Bool) := #[]
  let mut initialSpecs : Array String := #[]
  for mod in nativeModules do
    require (AcornArtifacts.execPackageImportAllowed none mod)
      s!"root native module {mod} is proof/tooling-only"
    let some text := AcornArtifacts.requestText mod
      | throw (IO.userError s!"native boundary: unsupported module name {mod}")
    initialItems := initialItems.push (mod, true)
    initialSpecs := initialSpecs.push s!"@/+{text}:transImports"
    initialSpecs := initialSpecs.push s!"@/+{text}:c"
    initialSpecs := initialSpecs.push s!"@/+{text}:c.o.export"
  let mut externalSeen : NameSet := {}
  for mod in seededLocalMods do
    if !externalSeen.contains mod then
      let some text := AcornArtifacts.requestText mod
        | throw (IO.userError s!"native boundary: unsupported transitive module name {mod}")
      externalSeen := externalSeen.insert mod
      initialItems := initialItems.push (mod, false)
      initialSpecs := initialSpecs.push s!"+{text}:transImports"
      initialSpecs := initialSpecs.push s!"+{text}:c"
      initialSpecs := initialSpecs.push s!"+{text}:c.o.export"
  let (localExecDeps, nonLocalDeps) := ctx.deps.partition isLocalExecutingDep
  let localExecDepNames : NameSet := localExecDeps.foldl (fun acc d => acc.insert d.name) {}
  let seedClosure := nativeModules ++ seededLocalMods
  let seedSet : NameSet := seedClosure.foldl (fun acc m => acc.insert m) {}
  let origSearchPath ← searchPathRef.get
  let loadNativeEnv (admitted : AcornArtifacts.AdmittedClosure) (mods : Array Name)
      (modSet : NameSet) :
      IO (Array Name × Array Name × Environment × NameMap ImportState × NameSet) := do
    let loadModules := mods.filter fun mod =>
      !(`Entry).isPrefixOf mod || AcornArtifacts.nameEq mod `Entry.Forever
    let entryModules := mods.filter fun mod =>
      (`Entry).isPrefixOf mod && !AcornArtifacts.nameEq mod `Entry.Forever
    require (!loadModules.isEmpty) "empty admitted IR environment module set"
    require (loadModules.contains `Entry.Forever) "Entry.Forever absent from admitted IR modules"
    let entrySet : NameSet := entryModules.foldl (fun acc m => acc.insert m) {}
    let mut entryDepSeen : NameSet := {}
    let mut entryDeps : Array Import := #[]
    for entryMod in entryModules do
      let imps ← AcornArtifacts.readVerifiedImports admitted entryMod
      for imp in imps do
        if !entrySet.contains imp.module && !entryDepSeen.contains imp.module then
          entryDepSeen := entryDepSeen.insert imp.module
          entryDeps := entryDeps.push { module := imp.module, importAll := true }
    let arts := admitted.importArtifactsMap
    let loadImports := loadModules.map fun mod => { module := mod, importAll := true : Import }
    let (commonState, entryStates) ← try
      searchPathRef.set []
      let (_, entryBase) ← (importModulesCore entryDeps (arts := arts)).run
      let (_, commonState) ← (importModulesCore loadImports (arts := arts)).run entryBase
      let mut entryStates : NameMap ImportState := {}
      for entryMod in entryModules do
        let imps := #[{ module := entryMod, importAll := true : Import }]
        let (_, st) ← (importModulesCore imps (arts := arts)).run entryBase
        entryStates := entryStates.insert entryMod st
      pure (commonState, entryStates)
    finally
      searchPathRef.set origSearchPath
    let common ← finalizeImport commonState loadImports {} (leakEnv := true) (loadExts := false)
    let verifiedCache ← IO.mkRef ({} : NameSet)
    AcornArtifacts.verifyLoadedEnvAll admitted loadModules common true
      modSet.contains (some verifiedCache)
    let verifiedSnap ← verifiedCache.get
    return (loadModules, entryModules, common, entryStates, verifiedSnap)
  let (resourceLines, runtimeLines, auditedUpstream, externalNativeMods) ← withImporting do
    let queryTask ← IO.asTask (prio := .dedicated)
      (AcornArtifacts.queryLakeBatch "native boundary: root native modules" initialSpecs)
    let nonLocalTask ← IO.asTask (prio := .dedicated)
      (auditLockedPackages nonLocalDeps {} hostApps)
    let seedPrep : Except IO.Error
        (AcornArtifacts.AdmittedClosure × Array Name × Array Name ×
          Environment × NameMap ImportState × NameSet) ← try
      let seedAdmitted ← AcornArtifacts.admitBuildClosure ctx seedClosure
        (requireModule := fun _ => true) (includeDeps := true) (includeExternalDeps := false)
      let (lm, em, cm, es, vs) ← loadNativeEnv seedAdmitted seedClosure seedSet
      pure (.ok (seedAdmitted, lm, em, cm, es, vs))
    catch err =>
      pure (.error err)
    let initialAnswers ← match queryTask.get with
      | .ok ans => pure ans
      | .error err =>
        let _ := nonLocalTask.get
        throw err
    let initialIndices : Array Nat := Array.range initialItems.size
    let initialVerified ← try
      runParallelOrdered initialIndices 8 fun i =>
        let (mod, isRoot) := initialItems[i]!
        let base := 3 * i
        verifyNativeBatchItem ctx seededDepOwners mod isRoot
          initialAnswers[base]! initialAnswers[base + 1]! initialAnswers[base + 2]!
    catch err =>
      let _ := nonLocalTask.get
      throw err
    let mut irCPaths : NameMap System.FilePath := {}
    let mut cSources : NameMap String := {}
    let mut strictAuditedTraces : Std.HashSet String := {}
    let mut externalSeen := externalSeen
    let mut pendingExternal : Array Name := #[]
    let mut externalNativeMods : Array Name := #[]
    let mut externalDepOwners : NameMap Name := {}
    try
      for unit in initialVerified do
        irCPaths := irCPaths.insert unit.mod unit.realC
        cSources := cSources.insert unit.mod unit.cSource
        strictAuditedTraces := strictAuditedTraces.insert unit.realTrace.toString
        if let some depName := unit.depName? then
          externalDepOwners := externalDepOwners.insert unit.mod depName
          externalNativeMods := externalNativeMods.push unit.mod
        for (imp, _) in unit.trans do
          if allRootSet.contains imp then
            let kind := if unit.isRoot then "native" else "external native"
            require (nativeSet.contains imp)
              s!"{kind} module {unit.mod} transitively imports non-native root module {imp}"
          else if !externalSeen.contains imp then
            externalSeen := externalSeen.insert imp
            pendingExternal := pendingExternal.push imp
      while !pendingExternal.isEmpty do
        let batch := pendingExternal
        pendingExternal := #[]
        let mut extSpecs : Array String := #[]
        for imp in batch do
          let some text := AcornArtifacts.requestText imp
            | throw (IO.userError s!"native boundary: unsupported transitive module name {imp}")
          extSpecs := extSpecs.push s!"+{text}:transImports"
          extSpecs := extSpecs.push s!"+{text}:c"
          extSpecs := extSpecs.push s!"+{text}:c.o.export"
        let extAnswers ←
          AcornArtifacts.queryLakeBatch "native boundary: transitive native dependencies" extSpecs
        let batchIndices : Array Nat := Array.range batch.size
        let verifiedBatch ← runParallelOrdered batchIndices 8 fun i =>
          let imp := batch[i]!
          let base := 3 * i
          verifyNativeBatchItem ctx seededDepOwners imp false
            extAnswers[base]! extAnswers[base + 1]! extAnswers[base + 2]!
        for unit in verifiedBatch do
          irCPaths := irCPaths.insert unit.mod unit.realC
          cSources := cSources.insert unit.mod unit.cSource
          strictAuditedTraces := strictAuditedTraces.insert unit.realTrace.toString
          if let some depName := unit.depName? then
            externalDepOwners := externalDepOwners.insert unit.mod depName
            externalNativeMods := externalNativeMods.push unit.mod
          for (tImp, _) in unit.trans do
            if allRootSet.contains tImp then
              let msg :=
                s!"external native module {unit.mod} transitively imports " ++
                  s!"non-native root module {tImp}"
              require (nativeSet.contains tImp) msg
            else if !externalSeen.contains tImp then
              externalSeen := externalSeen.insert tImp
              pendingExternal := pendingExternal.push tImp
    catch err =>
      let _ := nonLocalTask.get
      throw err
    let allExternalLocal := externalNativeMods.all fun m =>
      match externalDepOwners.find? m with
      | some d => localExecDepNames.contains d
      | none => false
    let upstreamTask ← IO.asTask (prio := .dedicated) do
      if allExternalLocal then
        let localCount ← auditLockedPackages localExecDeps strictAuditedTraces hostApps
        let nonLocalCount ← match nonLocalTask.get with
          | .ok n => pure n
          | .error err => throw err
        return localCount + nonLocalCount
      else
        let _ := nonLocalTask.get
        auditLockedPackages ctx.deps strictAuditedTraces hostApps
    let closureModules := nativeModules ++ externalNativeMods
    let closureSet : NameSet := closureModules.foldl (fun acc m => acc.insert m) {}
    let cIndexTask ← IO.asTask (prio := .dedicated) do
      let pairs ← runParallelOrdered closureModules 8 fun mod => do
        let some src := cSources.find? mod
          | throw (IO.userError s!"native boundary: missing cached C source for {mod}")
        return (mod, AcornNativeIRCheck.indexCFunctions src)
      return pairs.foldl (fun acc (m, idx) => acc.insert m idx)
        ({} : NameMap AcornNativeIRCheck.CFunctionIndex)
    let joinEarly : IO Unit := do
      let _ := upstreamTask.get
      let _ := cIndexTask.get
    let (admitted, loadModules, entryModules, common, entryStates, verifiedSnap) ← try
      let seedMatches := closureModules.size == seedClosure.size &&
        closureModules.all seedSet.contains
      let (admitted, lm, em, cm, es, vs) ← if seedMatches then
          match seedPrep with
          | .ok v => pure v
          | .error err => throw err
        else
          let adm ← AcornArtifacts.admitBuildClosure ctx closureModules
            (requireModule := fun _ => true) (includeDeps := true)
          let (lm, em, cm, es, vs) ← loadNativeEnv adm closureModules closureSet
          pure (adm, lm, em, cm, es, vs)
      for mod in closureModules do
        let some info := admitted.verified.find? mod
          | let msg := s!"native boundary: module {mod} absent from admitted build closure"
            throw (IO.userError msg)
        require (AcornArtifacts.execPackageImportAllowed info.pkgName? mod)
          s!"native closure module {mod} violates proof/tooling package boundary"
        if nativeSet.contains mod then
          require info.pkgName?.isNone
            s!"root native module {mod} has unexpected dependency ownership"
        else
          let msg :=
            s!"external native module {mod} package ownership disagrees " ++
              "between IR and build library"
          require (info.pkgName? == externalDepOwners.find? mod) msg
      IO.ofExcept (AcornModuleInventory.checkShardsCoveredPure `AcornTools.Native.Routes
        allRootModules.toList AcornNativeRoutes.registeredShards.toList)
      IO.ofExcept (AcornModuleInventory.checkShardsCoveredPure `AcornTools.Native.Resources
        allRootModules.toList AcornNativeResourceAudit.registeredShards.toList)
      require (!AcornNativeRoutes.routes.isEmpty) "empty reviewed call route inventory"
      require (!AcornNativeRoutes.closures.isEmpty) "empty reviewed closure inventory"
      require (!AcornNativeRoutes.selfTailJumps.isEmpty) "empty reviewed self tail-jump inventory"
      pure (admitted, lm, em, cm, es, vs)
    catch err =>
      joinEarly
      throw err
    let checkEnvAdmitted (label : String) (required : Array Name) (env : Environment) :
        IO Unit := do
      for mod in required do
        unless (env.getModuleIdx? mod).isSome do
          let msg := s!"native boundary: admitted {label} module {mod} did not enter environment"
          throw (IO.userError msg)
      for entry in env.header.modules do
        let mod := entry.module
        if (`Init).isPrefixOf mod || (`Std).isPrefixOf mod then
          unless admitted.coreArtifacts.contains mod do
            let msg := s!"native boundary: standard module {mod} is absent from admitted sysroot"
            throw (IO.userError msg)
        else
          unless closureSet.contains mod do
            let msg := s!"native boundary: unadmitted module {mod} entered compiled environment"
            throw (IO.userError msg)
          let some info := admitted.verified.find? mod
            | throw (IO.userError
                s!"native boundary: module {mod} is absent from admitted build closure")
          unless AcornArtifacts.execPackageImportAllowed info.pkgName? mod do
            let msg := s!"native boundary: proof/tooling module {mod} entered compiled environment"
            throw (IO.userError msg)
    try
      checkEnvAdmitted "shared" loadModules common
    catch err =>
      joinEarly
      throw err
    let cIndexes ← match cIndexTask.get with
      | .ok idx => pure idx
      | .error err =>
        let _ := upstreamTask.get
        throw err
    let irCheckTask ← IO.asTask (prio := .dedicated)
      (AcornNativeIRCheck.auditSpecsWith common closureModules irCPaths cIndexes
        AcornNativeRoutes.routes AcornNativeRoutes.closures AcornNativeRoutes.selfTailJumps)
    let resourcesTask ← IO.asTask (prio := .dedicated)
      (AcornNativeResourceAudit.auditLoadedWith common closureModules irCPaths cSources)
    let withEntryEnv (entryMod : Name)
        (k : Environment → IO AcornNativeRuntimeResources.AuditState) :
        IO AcornNativeRuntimeResources.AuditState := do
      let some state := entryStates.find? entryMod
        | throw (IO.userError s!"native boundary: missing preloaded state for entry {entryMod}")
      let imps := #[{ module := entryMod, importAll := true : Import }]
      let entryEnv ← finalizeImport state imps {} (leakEnv := false) (loadExts := false)
      let localCache ← IO.mkRef verifiedSnap
      AcornArtifacts.verifyLoadedEnv admitted entryMod entryEnv true
        closureSet.contains (some localCache)
      checkEnvAdmitted "entry" #[entryMod] entryEnv
      k entryEnv
    let runtimeLines ← try
      AcornNativeRuntimeResources.auditLoadedWith common loadModules entryModules
        nativeModules externalNativeMods externalDepOwners irCPaths cSources cIndexes
        withEntryEnv hostApps
    catch err =>
      let _ := irCheckTask.get
      let _ := resourcesTask.get
      let _ := upstreamTask.get
      throw err
    match irCheckTask.get with
    | .ok () => pure ()
    | .error err =>
      let _ := resourcesTask.get
      let _ := upstreamTask.get
      throw err
    let resourceLines ← match resourcesTask.get with
      | .ok ls => pure ls
      | .error err =>
        let _ := upstreamTask.get
        throw err
    let auditedUpstream ← match upstreamTask.get with
      | .ok n => pure n
      | .error err => throw err
    pure (resourceLines, runtimeLines, auditedUpstream, externalNativeMods)
  require (auditedUpstream + externalNativeMods.size > 0)
    "empty upstream locked package native audit scope"
  for line in resourceLines do IO.println line
  for line in runtimeLines do IO.println line
  IO.println (s!"native boundary: {nativeModules.size} root modules, " ++
    s!"{externalNativeMods.size} transitive native deps, " ++
    s!"{auditedUpstream} locked upstream objects, " ++
    s!"{AcornNativeRoutes.routes.size} reviewed call routes; flags and primitives admitted")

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

private theorem execPackageImportAllowed_blocks_proof_pkgs_and_prefixes :
    AcornArtifacts.execPackageImportAllowed (some `«lean-intent») `AcornPrimitives.M = false ∧
    AcornArtifacts.execPackageImportAllowed (some `mathlib) `AcornPrimitives.M = false ∧
    AcornArtifacts.execPackageImportAllowed (some `regula) `AcornPrimitives.M = false ∧
    AcornArtifacts.execPackageImportAllowed (some `aesop) `AcornPrimitives.M = false ∧
    AcornArtifacts.execPackageImportAllowed (some `batteries) `AcornPrimitives.M = false ∧
    AcornArtifacts.execPackageImportAllowed (some `Qq) `AcornPrimitives.M = false ∧
    AcornArtifacts.execPackageImportAllowed (some `plausible) `AcornPrimitives.M = false ∧
    AcornArtifacts.execPackageImportAllowed (some `LeanSearchClient) `AcornPrimitives.M = false ∧
    AcornArtifacts.execPackageImportAllowed (some `importGraph) `AcornPrimitives.M = false ∧
    AcornArtifacts.execPackageImportAllowed (some `proofwidgets) `AcornPrimitives.M = false ∧
    AcornArtifacts.execPackageImportAllowed (some `Cli) `AcornPrimitives.M = false ∧
    AcornArtifacts.execPackageImportAllowed (some `«acorn-contracts-verif») `AcornContracts.Kernel = false ∧
    AcornArtifacts.execPackageImportAllowed (some `acorn_contracts_verif) `AcornContracts.Kernel = false ∧
    AcornArtifacts.execPackageImportAllowed (some `AcornContractsVerif) `AcornContracts.Kernel = false ∧
    AcornArtifacts.execPackageImportAllowed (some `«acorn-primitives») `LeanIntent.Confirmation = false ∧
    AcornArtifacts.execPackageImportAllowed (some `«acorn-primitives») `Mathlib.Data.Nat.Basic = false ∧
    AcornArtifacts.execPackageImportAllowed (some `«acorn-primitives») `Regula.Contract = false ∧
    AcornArtifacts.execPackageImportAllowed (some `«acorn-primitives») `Aesop.Frontend.Tactic = false ∧
    AcornArtifacts.execPackageImportAllowed (some `«acorn-primitives») `Batteries.Data.List.Basic = false ∧
    AcornArtifacts.execPackageImportAllowed (some `«acorn-primitives») `Qq.Macro = false ∧
    AcornArtifacts.execPackageImportAllowed (some `«acorn-primitives») `Plausible.Testable = false ∧
    AcornArtifacts.execPackageImportAllowed (some `«acorn-primitives») `LeanSearchClient.Basic = false ∧
    AcornArtifacts.execPackageImportAllowed (some `«acorn-primitives») `ImportGraph.RequiredModules = false ∧
    AcornArtifacts.execPackageImportAllowed (some `«acorn-primitives») `ProofWidgets.Component.Basic = false ∧
    AcornArtifacts.execPackageImportAllowed (some `«acorn-primitives») `Cli.Basic = false ∧
    AcornArtifacts.execPackageImportAllowed (some `«acorn-primitives») `AcornVerif.Kernel = false ∧
    AcornArtifacts.execPackageImportAllowed (some `«acorn-primitives») `Lean.Data.Json = false ∧
    AcornArtifacts.execPackageImportAllowed (some `«acorn-primitives») `Lake.CLI.Main = false ∧
    AcornArtifacts.execPackageImportAllowed (some `«acorn-primitives») `AcornContractsVerif.Kernel = false ∧
    AcornArtifacts.execPackageImportAllowed (some `«acorn-primitives») `AcornPrimitives.SwiftTd = true ∧
    AcornArtifacts.execPackageImportAllowed (some `«acorn-contracts-exec») `AcornContracts.Kernel = true := by
  decide

private theorem selfCheck_localDepTraceAllowed :
    (localDepTraceAllowed true true `Acorn.Wire.Conformance false).toOption = some true ∧
    (localDepTraceAllowed true false `Acorn.Wire.Conformance false).isOk = false ∧
    (localDepTraceAllowed true false `Acorn.SwiftTd false).isOk = false ∧
    (localDepTraceAllowed true false `Acorn.Host.WorldState true).isOk = false ∧
    (localDepTraceAllowed true false `Acorn.Host.Certificate.Decisions false).toOption = some false ∧
    (localDepTraceAllowed false false `Batteries.Data.List.Basic false).toOption = some false ∧
    (localDepTraceAllowed false true `Batteries.Data.List.Basic false).toOption = some true := by
  decide

private theorem fromUTF8?_some_toByteArray {a : ByteArray} {tok : String}
    (h : String.fromUTF8? a = some tok) : tok.toByteArray = a := by
  unfold String.fromUTF8? at h
  split at h
  · injection h with hEq
    rw [← hEq]
    rfl
  · cases h

private theorem bytesMatchAtAux_eq_true_iff (bs pat : ByteArray) (pos : Nat) :
    ∀ rem k, k + rem = pat.size → (hFit : pos + pat.size ≤ bs.size) →
      (bytesMatchAtAux bs pat pos rem k = true ↔
        ∀ j, k ≤ j → (hj : j < pat.size) → bs[pos + j]'(by omega) = pat[j]'hj)
  | 0, k, hSum, _ => by
    simp only [bytesMatchAtAux, true_iff]
    intro j hLe hj; omega
  | rem + 1, k, hSum, hFit => by
    have hk : k < pat.size := by omega
    have hp : pos + k < bs.size := by omega
    unfold bytesMatchAtAux
    simp only [hk, hp, ↓reduceDIte]
    by_cases hEq : bs[pos + k] == pat[k]
    · simp only [hEq, ↓reduceIte]
      rw [bytesMatchAtAux_eq_true_iff bs pat pos rem (k + 1) (by omega) hFit]
      have hByte : bs[pos + k] = pat[k] := beq_iff_eq.mp hEq
      constructor
      · intro hRest j hLe hj
        by_cases hjk : j = k
        · subst hjk; exact hByte
        · exact hRest j (by omega) hj
      · intro hAll j hLe hj; exact hAll j (by omega) hj
    · simp only [hEq, Bool.false_eq_true, ↓reduceIte, false_iff]
      intro hAll
      exact hEq (beq_iff_eq.mpr (hAll k (Nat.le_refl k) hk))

private theorem sliceContainsBytesAux_eq_true_iff (bs pat : ByteArray) (stop : Nat)
    (hStop : stop ≤ bs.size) :
    ∀ rem start, start + pat.size + rem = stop + 1 →
      (sliceContainsBytesAux bs pat stop rem start = true ↔
        ∃ p, start ≤ p ∧ p + pat.size ≤ stop ∧
          bytesMatchAtAux bs pat p pat.size 0 = true)
  | 0, start, hSum => by
    simp only [sliceContainsBytesAux, Bool.false_eq_true, false_iff, not_exists, not_and]
    intro p hLo hHi; omega
  | rem + 1, start, hSum => by
    have hFit : start + pat.size ≤ stop := by omega
    unfold sliceContainsBytesAux
    simp only [hFit, ↓reduceIte]
    by_cases hHit : bytesMatchAtAux bs pat start pat.size 0 = true
    · simp only [hHit, ↓reduceIte, true_iff]
      exact ⟨start, Nat.le_refl _, hFit, hHit⟩
    · simp only [hHit, Bool.false_eq_true, ↓reduceIte]
      rw [sliceContainsBytesAux_eq_true_iff bs pat stop hStop rem (start + 1) (by omega)]
      constructor
      · rintro ⟨p, hLo, hHi, hM⟩; exact ⟨p, by omega, hHi, hM⟩
      · rintro ⟨p, hLo, hHi, hM⟩
        by_cases hEq : p = start
        · subst hEq; exact False.elim (hHit hM)
        · exact ⟨p, by omega, hHi, hM⟩

private theorem isFloatPrimitiveSlice_eq_of_some {bs : ByteArray} {st en : Nat} {tok : String}
    (hEn : en ≤ bs.size) (hSome : String.fromUTF8? (bs.extract st en) = some tok) :
    isFloatPrimitiveSlice bs st en = isFloatPrimitiveToken tok := by
  have hBytes : tok.toByteArray = bs.extract st en := fromUTF8?_some_toByteArray hSome
  have hSz : tok.toByteArray.size = en - st := by
    rw [hBytes, ByteArray.size_extract, Nat.min_eq_left hEn]
  unfold isFloatPrimitiveToken isFloatPrimitiveSlice
  simp only [hEn, hSz, Nat.le_refl, Nat.sub_zero, decide_true, Bool.true_and]
  have hPfx :
      (decide (leanFloatBytes.size ≤ en - st) &&
        bytesMatchAtAux bs leanFloatBytes st leanFloatBytes.size 0) =
      (decide (leanFloatBytes.size ≤ en - st) &&
        bytesMatchAtAux tok.toByteArray leanFloatBytes 0 leanFloatBytes.size 0) := by
    by_cases hFit : leanFloatBytes.size ≤ en - st
    · have hFloatPos : 0 < leanFloatBytes.size := by decide
      simp only [hFit, decide_true, Bool.true_and]
      rw [Bool.eq_iff_iff,
        bytesMatchAtAux_eq_true_iff bs leanFloatBytes st leanFloatBytes.size 0
          (by omega) (by omega),
        bytesMatchAtAux_eq_true_iff tok.toByteArray leanFloatBytes 0 leanFloatBytes.size 0
          (by omega) (by omega)]
      constructor <;> intro h j h0 hj
      · have h1 := h j h0 hj
        simpa [hBytes, ByteArray.getElem_extract, Nat.zero_add] using h1
      · have h1 := h j h0 hj
        simpa [hBytes, ByteArray.getElem_extract, Nat.zero_add] using h1
    · simp [hFit]
  have hSub :
      sliceContainsBytes bs toFloatBytes st en =
      sliceContainsBytes tok.toByteArray toFloatBytes 0 (en - st) := by
    unfold sliceContainsBytes
    simp only [hEn, hSz, Nat.le_refl, Nat.sub_zero, decide_true]
    by_cases hNonEmpty : (!toFloatBytes.isEmpty) = true
    · simp only [hNonEmpty, Bool.true_and]
      by_cases hFit : toFloatBytes.size ≤ en - st
      · have hToPos : 0 < toFloatBytes.size := by decide
        simp only [hFit, decide_true, Bool.true_and]
        rw [Bool.eq_iff_iff,
          sliceContainsBytesAux_eq_true_iff bs toFloatBytes en hEn _ _ (by omega),
          sliceContainsBytesAux_eq_true_iff tok.toByteArray toFloatBytes (en - st)
            (by omega) _ _ (by omega)]
        constructor
        · rintro ⟨p, hLo, hHi, hM⟩
          refine ⟨p - st, Nat.zero_le _, by omega, ?_⟩
          rw [bytesMatchAtAux_eq_true_iff _ _ _ _ _ (by omega) (by omega)]
          have hAll := (bytesMatchAtAux_eq_true_iff _ _ _ _ _ (by omega) (by omega)).mp hM
          intro j h0 hj
          have hIdx : st + (p - st + j) = p + j := by omega
          simpa [hBytes, ByteArray.getElem_extract, hIdx] using hAll j h0 hj
        · rintro ⟨q, _, hHi, hM⟩
          refine ⟨st + q, by omega, by omega, ?_⟩
          rw [bytesMatchAtAux_eq_true_iff _ _ _ _ _ (by omega) (by omega)]
          have hAll := (bytesMatchAtAux_eq_true_iff _ _ _ _ _ (by omega) (by omega)).mp hM
          intro j h0 hj
          have hByte := hAll j h0 hj
          simpa [hBytes, ByteArray.getElem_extract, Nat.add_assoc] using hByte
      · simp [hFit]
    · simp [hNonEmpty]
  rw [hPfx, hSub]

private theorem foldIdentSpansAux_mem_acc (s : String) (bs : ByteArray) (x : String) :
    ∀ fuel i tokStart (revToks : List String),
      x ∈ revToks →
      x ∈ foldIdentSpansAux s bs (fun xs st en => sliceToString bs st en :: xs)
        fuel i tokStart revToks
  | 0, _, _, _, hx => hx
  | fuel + 1, i, tokStart, revToks, hx => by
    unfold foldIdentSpansAux
    dsimp only
    split
    · split
      · split
        · exact foldIdentSpansAux_mem_acc s bs x fuel _ _ revToks hx
        · cases tokStart with
          | none => exact foldIdentSpansAux_mem_acc s bs x fuel _ _ revToks hx
          | some st =>
            exact foldIdentSpansAux_mem_acc s bs x fuel _ _
              (sliceToString bs st i :: revToks) (List.Mem.tail _ hx)
      · split
        · exact foldIdentSpansAux_mem_acc s bs x fuel _ _ revToks hx
        · cases tokStart with
          | none => exact foldIdentSpansAux_mem_acc s bs x fuel _ _ revToks hx
          | some st =>
            exact foldIdentSpansAux_mem_acc s bs x fuel _ _
              (sliceToString bs st i :: revToks) (List.Mem.tail _ hx)
    · cases tokStart with
      | none => exact hx
      | some st => exact List.Mem.tail _ hx

private theorem checkIdentSpansAux_ok_iff (s : String) (bs : ByteArray)
    (f : Nat → Nat → Except String Unit) (g : String → Except String Unit)
    (hStep : ∀ st en, en ≤ bs.size → f st en = g (sliceToString bs st en)) :
    ∀ fuel i tokStart (revToks : List String),
      (∀ tok ∈ revToks, g tok = .ok ()) →
      (checkIdentSpansAux s bs f fuel i tokStart = .ok () ↔
        ∀ tok ∈ (foldIdentSpansAux s bs (fun xs st en => sliceToString bs st en :: xs)
          fuel i tokStart revToks).reverse, g tok = .ok ())
  | 0, _, _, revToks, hRev => by
    simp only [checkIdentSpansAux, foldIdentSpansAux, List.mem_reverse, true_iff]
    exact hRev
  | fuel + 1, i, tokStart, revToks, hRev => by
    unfold checkIdentSpansAux foldIdentSpansAux
    dsimp only
    split
    · rename_i hi
      split
      · split
        · exact checkIdentSpansAux_ok_iff s bs f g hStep fuel _ _ revToks hRev
        · cases tokStart with
          | none => exact checkIdentSpansAux_ok_iff s bs f g hStep fuel _ _ revToks hRev
          | some st =>
            dsimp only
            cases hCall : f st i with
            | ok u =>
              cases u
              dsimp only
              have hTok : g (sliceToString bs st i) = .ok () := by
                rw [← hStep st i (Nat.le_of_lt hi)]; exact hCall
              apply checkIdentSpansAux_ok_iff s bs f g hStep fuel _ _
                (sliceToString bs st i :: revToks)
              intro tok hMem
              cases hMem with
              | head => exact hTok
              | tail _ hTail => exact hRev tok hTail
            | error err =>
              dsimp only
              simp only [reduceCtorEq, false_iff]
              intro hAll
              have hIn : sliceToString bs st i ∈
                  (foldIdentSpansAux s bs (fun xs st en => sliceToString bs st en :: xs)
                    fuel (i + 1) none (sliceToString bs st i :: revToks)).reverse := by
                rw [List.mem_reverse]
                exact foldIdentSpansAux_mem_acc s bs _ _ _ _ _ (List.Mem.head _)
              have hOk := hAll _ hIn
              rw [← hStep st i (Nat.le_of_lt hi), hCall] at hOk
              cases hOk
      · split
        · exact checkIdentSpansAux_ok_iff s bs f g hStep fuel _ _ revToks hRev
        · cases tokStart with
          | none => exact checkIdentSpansAux_ok_iff s bs f g hStep fuel _ _ revToks hRev
          | some st =>
            dsimp only
            cases hCall : f st i with
            | ok u =>
              cases u
              dsimp only
              have hTok : g (sliceToString bs st i) = .ok () := by
                rw [← hStep st i (Nat.le_of_lt hi)]; exact hCall
              apply checkIdentSpansAux_ok_iff s bs f g hStep fuel _ _
                (sliceToString bs st i :: revToks)
              intro tok hMem
              cases hMem with
              | head => exact hTok
              | tail _ hTail => exact hRev tok hTail
            | error err =>
              dsimp only
              simp only [reduceCtorEq, false_iff]
              intro hAll
              have hIn : sliceToString bs st i ∈
                  (foldIdentSpansAux s bs (fun xs st en => sliceToString bs st en :: xs)
                    fuel (max (i + 1) (String.Pos.Raw.next s ⟨i⟩).byteIdx) none
                    (sliceToString bs st i :: revToks)).reverse := by
                rw [List.mem_reverse]
                exact foldIdentSpansAux_mem_acc s bs _ _ _ _ _ (List.Mem.head _)
              have hOk := hAll _ hIn
              rw [← hStep st i (Nat.le_of_lt hi), hCall] at hOk
              cases hOk
    · cases tokStart with
      | none =>
        dsimp only
        simp only [List.mem_reverse, true_iff]
        exact hRev
      | some st =>
        dsimp only
        simp only [List.mem_reverse, List.mem_cons, forall_eq_or_imp,
          hStep st bs.size (Nat.le_refl _)]
        constructor
        · intro hF; exact ⟨hF, hRev⟩
        · intro hAll; exact hAll.1

private theorem checkPrimitives_ok_iff (owner : Name) (source : String) :
    checkPrimitives owner source = .ok () ↔
      ∀ tok ∈ scanIdentTokens source,
        isFloatPrimitiveToken tok = true → primitiveAllowed owner tok = true := by
  unfold checkPrimitives scanIdentTokens
  let g : String → Except String Unit := fun tok =>
    if isFloatPrimitiveToken tok then
      if primitiveAllowed owner tok then .ok ()
      else .error s!"{formatName owner}: unreviewed native primitive {tok}"
    else .ok ()
  have hStep : ∀ st en, en ≤ source.toByteArray.size →
      (if isFloatPrimitiveSlice source.toByteArray st en then
        match String.fromUTF8? (source.toByteArray.extract st en) with
        | some token =>
          if primitiveAllowed owner token then .ok ()
          else .error s!"{formatName owner}: unreviewed native primitive {token}"
        | none => .ok ()
      else .ok ()) = g (sliceToString source.toByteArray st en) := by
    intro st en hEn
    dsimp only [g, sliceToString]
    cases hOpt : String.fromUTF8? (source.toByteArray.extract st en) with
    | none =>
      have hF : isFloatPrimitiveToken "" = false := by decide
      simp [hF]
    | some tok =>
      rw [Option.getD_some, isFloatPrimitiveSlice_eq_of_some hEn hOpt]
  rw [checkIdentSpansAux_ok_iff source source.toByteArray _ g hStep
    (source.toByteArray.size + 1) 0 none [] (by intro _ h; cases h)]
  constructor
  · intro h tok hMem hFloat
    have hG := h tok hMem
    simp only [g, hFloat, ↓reduceIte] at hG
    cases hAllow : primitiveAllowed owner tok with
    | true => rfl
    | false => rw [hAllow] at hG; cases hG
  · intro h tok hMem
    simp only [g]
    cases hFloat : isFloatPrimitiveToken tok with
    | false => rfl
    | true => simp [h tok hMem hFloat]

end AcornNativeAudit

public unsafe def main (args : List String) : IO UInt32 := do
  let hostApps ← match args with
    | [] => pure false
    | ["host-apps"] => pure true
    | _ =>
      IO.eprintln "usage: native-audit [host-apps]"
      return 1
  try
    AcornNativeAudit.audit hostApps
    return 0
  catch error =>
    IO.eprintln s!"native-audit: {error}"
    return 1
