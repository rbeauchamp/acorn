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

private def discoverLocalExecutingNativeModules (ctx : AcornArtifacts.GuardContext)
    (allRootModules : Array Name) (hostApps : Bool) : IO (Array Name × NameMap Name) := do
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
            s!"native boundary: local executing package packages/{wp.dirName} is absent from lake-manifest.json")
  let mut seeded : Array Name := #[]
  let mut seededOwners : NameMap Name := {}
  for dep in ctx.deps do
    if dep.isLocalWorkspace then
      let some wp := AcornModuleInventory.localWorkspacePackageByDir? dep.dirName
        | throw (IO.userError s!"native boundary: unlisted local workspace package {dep.dirName}")
      if wp.tier.isExecuting then
        let pkgMods ← AcornModuleInventory.localPackageModules wp true
        for mod in pkgMods do
          if allRootModules.contains mod then
            throw (IO.userError s!"native boundary: local executing module {mod} collides with root module")
          if AcornModuleInventory.nativeModule mod &&
              (hostApps || !AcornModuleInventory.isDeferredHostAppModule mod) then
            if seededOwners.contains mod then
              throw (IO.userError s!"native boundary: duplicate local executing module {mod}")
            seededOwners := seededOwners.insert mod dep.name
            seeded := seeded.push mod
  return (seeded, seededOwners)

private def auditLockedPackages (deps : Array AcornArtifacts.LockedDep)
    (strictAuditedTraces : Std.HashSet String) (hostApps : Bool) : IO Nat := do
  let mut auditedUpstream := 0
  for dep in deps do
    let isLocalExec := isLocalExecutingDep dep
    let depIrDir := dep.pkgDir / ".lake" / "build" / "ir"
    let some irMeta ← AcornArtifacts.symlinkMetadata? depIrDir | continue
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
        let cParts := cRel.splitOn "/"
        let modName ← IO.ofExcept (moduleFromRelC cParts)
        let alreadyStrict ← IO.ofExcept
          ((localDepTraceAllowed isLocalExec (strictAuditedTraces.contains realPath.toString)
              modName hostApps).mapError
            fun msg => s!"native boundary: {msg} in {dep.dirName}")
        if alreadyStrict then
          continue
        let cReal := realIr / cRel
        compileFlags (← read realPath) (requireNoFastMath := isLocalExec)
          (expectedCSuffix? := some ("/" ++ cRel)) (expectedOSuffix? := some ("/" ++ objRel))
        primitives modName (← read cReal)
        auditedUpstream := auditedUpstream + 1
  return auditedUpstream

public unsafe def audit (hostApps : Bool := false) : IO Unit := do
  let allRootModules ← AcornModuleInventory.allTrackedModules
  let ctx ← AcornArtifacts.newGuardContext allRootModules true (some "acorn")
  Lean.initSearchPath ctx.sysroot
  let modules ← AcornModuleInventory.projectModules
  let nativeModules := modules.filter fun mod =>
    AcornModuleInventory.nativeModule mod &&
      (hostApps || !AcornModuleInventory.isDeferredHostAppModule mod)
  require (!nativeModules.isEmpty) "empty admitted native module inventory"
  let mut rootSpecs : Array String := #[]
  for mod in nativeModules do
    require (AcornArtifacts.execPackageImportAllowed none mod)
      s!"root native module {mod} is proof/tooling-only"
    let some text := AcornArtifacts.requestText mod
      | throw (IO.userError s!"native boundary: unsupported module name {mod}")
    rootSpecs := rootSpecs.push s!"@/+{text}:transImports"
    rootSpecs := rootSpecs.push s!"@/+{text}:c"
    rootSpecs := rootSpecs.push s!"@/+{text}:c.o.export"
  let rootAnswers ← AcornArtifacts.queryLakeBatch "native boundary: root native modules" rootSpecs
  let mut irCPaths : NameMap System.FilePath := {}
  let mut strictAuditedTraces : Std.HashSet String := {}
  let mut externalSeen : NameSet := {}
  let mut pendingExternal : Array Name := #[]
  for h : i in [:nativeModules.size] do
    let owner := nativeModules[i]
    let base := 3 * i
    let trans ← AcornArtifacts.parseTransImports owner.toString rootAnswers[base]!
    let cAns ← AcornArtifacts.requireLakeString s!"{owner}:c" rootAnswers[base + 1]!
    let objAns ← AcornArtifacts.requireLakeString s!"{owner}:c.o.export" rootAnswers[base + 2]!
    let (realC, _, realTrace, cSuffix, objSuffix) ←
      verifyIrBundle "." owner cAns objAns
    irCPaths := irCPaths.insert owner realC
    strictAuditedTraces := strictAuditedTraces.insert realTrace.toString
    primitives owner (← read realC)
    compileFlags (← read realTrace) (requireNoFastMath := true)
      (expectedCSuffix? := some cSuffix) (expectedOSuffix? := some objSuffix)
    for (imp, _) in trans do
      if allRootModules.contains imp then
        require (nativeModules.contains imp)
          s!"native module {owner} transitively imports non-native root module {imp}"
      else if !externalSeen.contains imp then
        externalSeen := externalSeen.insert imp
        pendingExternal := pendingExternal.push imp
  let (seededLocalMods, seededDepOwners) ←
    discoverLocalExecutingNativeModules ctx allRootModules hostApps
  for mod in seededLocalMods do
    if !externalSeen.contains mod then
      externalSeen := externalSeen.insert mod
      pendingExternal := pendingExternal.push mod
  let mut externalNativeMods : Array Name := #[]
  let mut externalDepOwners : NameMap Name := {}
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
    let extAnswers ← AcornArtifacts.queryLakeBatch "native boundary: transitive native dependencies" extSpecs
    for h : i in [:batch.size] do
      let imp := batch[i]
      let base := 3 * i
      let trans ← AcornArtifacts.parseTransImports imp.toString extAnswers[base]!
      let cAns ← AcornArtifacts.requireLakeString s!"{imp}:c" extAnswers[base + 1]!
      let objAns ← AcornArtifacts.requireLakeString s!"{imp}:c.o.export" extAnswers[base + 2]!
      let some dep ← AcornArtifacts.findOwningDep ctx.deps cAns
        | throw (IO.userError s!"native boundary: transitive native module {imp} resolves outside manifest-locked packages")
      if let some expectedDep := seededDepOwners.find? imp then
        require (dep.name == expectedDep)
          s!"local executing module {imp} resolved to {dep.name}, expected {expectedDep}"
      require (AcornArtifacts.execPackageImportAllowed (some dep.name) imp)
        s!"native closure leaks forbidden proof/tooling package {dep.dirName} or module {imp}"
      let (realC, _, realTrace, cSuffix, objSuffix) ←
        verifyIrBundle dep.pkgDir imp cAns objAns
      irCPaths := irCPaths.insert imp realC
      externalDepOwners := externalDepOwners.insert imp dep.name
      strictAuditedTraces := strictAuditedTraces.insert realTrace.toString
      externalNativeMods := externalNativeMods.push imp
      primitives imp (← read realC)
      compileFlags (← read realTrace) (requireNoFastMath := true)
        (expectedCSuffix? := some cSuffix) (expectedOSuffix? := some objSuffix)
      for (tImp, _) in trans do
        if allRootModules.contains tImp then
          require (nativeModules.contains tImp)
            s!"external native module {imp} transitively imports non-native root module {tImp}"
        else if !externalSeen.contains tImp then
          externalSeen := externalSeen.insert tImp
          pendingExternal := pendingExternal.push tImp
  let auditedUpstream ← auditLockedPackages ctx.deps strictAuditedTraces hostApps
  require (auditedUpstream + externalNativeMods.size > 0)
    "empty upstream locked package native audit scope"
  let closureModules := nativeModules ++ externalNativeMods
  let admitted ← AcornArtifacts.admitBuildClosure ctx closureModules
    (requireModule := fun _ => true) (includeDeps := true)
  for mod in closureModules do
    let some info := admitted.verified.find? mod
      | throw (IO.userError s!"native boundary: module {mod} absent from admitted build closure")
    require (AcornArtifacts.execPackageImportAllowed info.pkgName? mod)
      s!"native closure module {mod} violates proof/tooling package boundary"
    if nativeModules.contains mod then
      require info.pkgName?.isNone
        s!"root native module {mod} has unexpected dependency ownership"
    else
      require (info.pkgName? == externalDepOwners.find? mod)
        s!"external native module {mod} package ownership disagrees between IR and build library"
  IO.ofExcept (AcornModuleInventory.checkShardsCoveredPure `AcornTools.Native.Routes
    allRootModules.toList AcornNativeRoutes.registeredShards.toList)
  IO.ofExcept (AcornModuleInventory.checkShardsCoveredPure `AcornTools.Native.Resources
    allRootModules.toList AcornNativeResourceAudit.registeredShards.toList)
  require (!AcornNativeRoutes.routes.isEmpty) "empty reviewed call route inventory"
  require (!AcornNativeRoutes.closures.isEmpty) "empty reviewed closure inventory"
  require (!AcornNativeRoutes.selfTailJumps.isEmpty) "empty reviewed self tail-jump inventory"
  let loadModules := closureModules.filter fun mod =>
    !(`Entry).isPrefixOf mod || AcornArtifacts.nameEq mod `Entry.Forever
  let entryModules := closureModules.filter fun mod =>
    (`Entry).isPrefixOf mod && !AcornArtifacts.nameEq mod `Entry.Forever
  require (!loadModules.isEmpty) "empty admitted IR environment module set"
  require (loadModules.contains `Entry.Forever) "Entry.Forever absent from admitted IR modules"
  let checkEnvAdmitted (label : String) (required : Array Name) (env : Environment) : IO Unit := do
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
        unless closureModules.contains mod do
          let msg := s!"native boundary: unadmitted module {mod} entered compiled environment"
          throw (IO.userError msg)
        let some info := admitted.verified.find? mod
          | throw (IO.userError
              s!"native boundary: module {mod} is absent from admitted build closure")
        unless AcornArtifacts.execPackageImportAllowed info.pkgName? mod do
          let msg := s!"native boundary: proof/tooling module {mod} entered compiled environment"
          throw (IO.userError msg)
  let verifiedCache ← IO.mkRef ({} : NameSet)
  let imports := loadModules.map fun mod => { module := mod, importAll := true : Import }
  AcornArtifacts.withAdmittedImportModules admitted imports {}
    (checkLakeOutputs := true)
    (requireObj := fun mod => closureModules.contains mod)
    (verifiedCache? := some verifiedCache)
    fun env => do
      checkEnvAdmitted "shared" loadModules env
      AcornNativeIRCheck.auditSpecs env closureModules irCPaths
        AcornNativeRoutes.routes AcornNativeRoutes.closures AcornNativeRoutes.selfTailJumps
      AcornNativeResourceAudit.auditLoaded env closureModules irCPaths
      let withEntryEnv (entryMod : Name)
          (k : Environment → IO AcornNativeRuntimeResources.AuditState) :
          IO AcornNativeRuntimeResources.AuditState :=
        AcornArtifacts.withAdmittedImportModules admitted
          #[{ module := entryMod, importAll := true : Import }] {}
          (checkLakeOutputs := true)
          (requireObj := fun mod => closureModules.contains mod)
          (verifiedCache? := some verifiedCache)
          fun entryEnv => do
            checkEnvAdmitted "entry" #[entryMod] entryEnv
            k entryEnv
      AcornNativeRuntimeResources.auditLoaded env loadModules entryModules
        nativeModules externalNativeMods externalDepOwners irCPaths withEntryEnv hostApps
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
