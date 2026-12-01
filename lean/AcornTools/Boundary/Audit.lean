module

public import Lean
public import AcornTools.ModuleInventory
import AcornTools.Ownership
import AcornTools.Boundary.Departures
import AcornTools.TrackedFiles
public import AcornTools.Artifacts

public section

namespace AcornBoundaryAudit
open Lean

private abbrev nameIn : List Name → Name → Bool := AcornArtifacts.nameIn

private abbrev hasPrefixIn : List Name → Name → Bool := AcornArtifacts.hasPrefixIn

def compositionRoots : Array Name :=
  #[`Acorn, `Acorn.SwiftTdDriver, `Acorn.FeatureDriver, `Acorn.WorldDriver, `Acorn.ControlDriver,
    `Acorn.TemporalDriver, `Acorn.AgentDriver]

def registry (name : Name) : Bool :=
  AcornModuleInventory.isDecisionRegistry name

def entry (name : Name) : Bool := AcornArtifacts.nameIsPrefixOf `Entry name

def governed (name : Name) : Bool := (AcornArtifacts.nameIsPrefixOf `Acorn name ||
  AcornArtifacts.nameIsPrefixOf `NativeApp name || entry name) && !registry name

def proofOwner (name : Name) : Bool := AcornArtifacts.nameIsPrefixOf `AcornVerif name

def archiveOwner (name : Name) : Bool := AcornModuleInventory.isArchiveModule name

def nativeBootstrap (name : Name) : Bool :=
  AcornArtifacts.nameIsPrefixOf `NativeApp name || entry name

def quarantined (name : Name) : Bool :=
  AcornArtifacts.nameIsPrefixOf `Acorn.Host name || AcornArtifacts.nameIsPrefixOf `Acorn.Handcrafted name

def learned (name : Name) : Bool :=
  AcornArtifacts.nameIsPrefixOf `Acorn name && !quarantined name && !nameIn compositionRoots.toList name

def gridOwners : Array Name :=
  #[`Acorn.Handcrafted.Observation, `Acorn.Handcrafted.Cumulants, `Acorn.Handcrafted.GridWorld]

def microduckOwners : Array Name := #[`Acorn.Handcrafted.Microduck]

def worldOwners : Array Name := gridOwners ++ microduckOwners

def worldIndependent (name : Name) : Bool :=
  AcornArtifacts.nameIsPrefixOf `Acorn.Handcrafted name && !nameIn worldOwners.toList name

def isProofContracts (name : Name) : Bool :=
  AcornModuleInventory.isProofDecisionRegistry name

def leanIntentBridge : Name := `AcornVerif.LeanIntentBridge

def generatorOnly (name : Name) : Bool :=
  nameIn [`Acorn.Host.Certificate, `Acorn.Host.CertificateSearch, `Acorn.Host.CertificateDriver] name

def generatorExcluded (imported : Name) : Bool :=
  AcornArtifacts.nameIsPrefixOf `Acorn.Handcrafted imported ||
    nameIn [`Acorn.Host.Runner, `Acorn.Host.Baseline] imported

def wireTransportOwner (name : Name) : Bool :=
  AcornArtifacts.nameIsPrefixOf `Acorn.Host.Wire name

def wireSandboxOwner (name : Name) : Bool :=
  wireTransportOwner name || AcornArtifacts.nameEq name `Entry.WireAgent

def wireAllowedIoNames : List Name := [
  `IO,
  `IO.Error,
  `IO.Error.userError,
  `IO.userError,
  `IO.Error.toString,
  `IO.Error.instToString,
  `IO.RealWorld,
  `IO.instMonad,
  `IO.getStdin,
  `IO.getStdout,
  `IO.getStderr,
  `IO.FS.Stream,
  `IO.FS.Stream.read,
  `IO.FS.Stream.write,
  `IO.FS.Stream.flush,
  `EIO,
  `EIO.instMonad,
  `EIO.instMonadExceptOf,
  `EIO.instMonadFinally,
  `EIO.toBaseIO,
  `EIO.tryCatch,
  `EIO.catchExceptions,
  `BaseIO,
  `BaseIO.toIO
]

def proofOnlyPackages : List Name := AcornArtifacts.proofOnlyPackages

def isProofOnlyPackage (pkg : Name) : Bool := AcornArtifacts.isProofOnlyPackage pkg

def proofOnlyModulePrefixes : List Name := AcornArtifacts.proofOnlyModulePrefixes

def isProofOnlyModule (mod : Name) : Bool := AcornArtifacts.isProofOnlyModule mod

def execPackageImportAllowed (pkgName? : Option Name) (mod : Name) : Bool :=
  AcornArtifacts.execPackageImportAllowed pkgName? mod

def importAllowed (owner imported : Name) : Bool :=
  if AcornArtifacts.nameIsPrefixOf `Init imported then true
  else if AcornModuleInventory.isDecisionRegistry imported then false
  else if AcornModuleInventory.isProofDecisionRegistry imported then false
  else if AcornModuleInventory.isDecisionRegistry owner then
    AcornArtifacts.nameIsPrefixOf `Acorn imported ||
      nameIn [`Regula.Contract, `Regula.Decision] imported
  else if generatorOnly owner && generatorExcluded imported then false
  else if proofOwner owner then
    !nameIn [`Mathlib, `Mathlib.Tactic] imported &&
      (hasPrefixIn [`Acorn, `AcornVerif, `Mathlib, `Lean, `Std] imported ||
        (AcornArtifacts.nameEq owner leanIntentBridge &&
          AcornArtifacts.nameIsPrefixOf `LeanIntent imported) ||
        (isProofContracts owner &&
          AcornArtifacts.nameEq imported `Regula.Contract))
  else if archiveOwner owner then
    !nameIn [`Mathlib, `Mathlib.Tactic] imported &&
      hasPrefixIn [`Acorn, `AcornVerif, `AcornRung1Archive, `Mathlib, `Lean, `Std] imported
  else if AcornArtifacts.nameEq owner `Entry.WireAgent then
    AcornArtifacts.nameEq imported `Entry.Forever ||
      AcornArtifacts.nameEq imported `Acorn.Host.Forever ||
      wireTransportOwner imported ||
      learned imported ||
      worldIndependent imported
  else if nativeBootstrap owner then
    AcornArtifacts.nameIsPrefixOf `NativeApp imported ||
      AcornArtifacts.nameIsPrefixOf `Acorn imported ||
      AcornArtifacts.nameIsPrefixOf `Std imported ||
      (entry owner && AcornArtifacts.nameEq imported `Entry.Forever)
  else if wireTransportOwner owner then
    AcornArtifacts.nameEq imported `Acorn.Host.Forever ||
      wireTransportOwner imported ||
      learned imported ||
      worldIndependent imported
  else if AcornArtifacts.nameEq owner `Acorn.Constants then false
  else if AcornArtifacts.nameIsPrefixOf `Std imported then
    AcornArtifacts.nameIsPrefixOf `Acorn.Host owner || nameIn compositionRoots.toList owner
  else if !AcornArtifacts.nameIsPrefixOf `Acorn imported then false
  else if learned owner then learned imported
  else if worldIndependent owner then learned imported || worldIndependent imported
  else true

def reject {α : Type} (owner : Name) (reason : String) : IO α :=
  throw (IO.userError s!"Lean boundary {owner}: {reason}")

def allowedAttributes : Array Name :=
  #[`simp, `inline, `noinline, `reducible, `irreducible, `expose, `no_expose]

def allowedOptions : Array Name := #[`maxRecDepth, `maxHeartbeats, `exponentiation.threshold]

def processOwners : Array Name := #[`Acorn.Host.Checkpoint.IO, `Acorn.Host.Control,
  `Acorn.Host.Viewer.RunDirectory, `Acorn.Host.Viewer.ProcessOwner,
  `Acorn.Host.Telemetry.NativeResources, `Acorn.Host.Microduck.Transport, `NativeApp.Viewer]

def capabilityAllowed (owner dependency : Name) : Bool :=
  if wireSandboxOwner owner then
    if hasPrefixIn [`IO, `BaseIO, `EIO, `System] dependency then
      nameIn wireAllowedIoNames dependency
    else true
  else if AcornArtifacts.nameEq owner `Acorn.Host.Viewer.ProcessOwner &&
      AcornArtifacts.nameIsPrefixOf `IO.Process.Child.kill dependency then false
  else if AcornArtifacts.nameIsPrefixOf `IO.Process dependency then nameIn processOwners.toList owner
  else if (AcornArtifacts.nameIsPrefixOf `Acorn.Host.Viewer owner ||
        AcornArtifacts.nameIsPrefixOf `Acorn.Host.Telemetry owner) &&
      !AcornArtifacts.nameEq owner `Acorn.Host.Viewer.RunDirectory &&
      hasPrefixIn [`IO.FS.writeFile, `IO.FS.writeBinFile, `IO.FS.createDir, `IO.FS.createDirAll,
        `IO.FS.removeFile, `IO.FS.removeDir, `IO.FS.removeDirAll, `IO.FS.rename,
        `IO.FS.Handle.mk, `IO.FS.withFile, `IO.FS.createTempFile, `IO.FS.createTempDir,
        `IO.setAccessRights] dependency then false
  else if (AcornArtifacts.nameIsPrefixOf `Acorn.Host.Viewer owner ||
        AcornArtifacts.nameIsPrefixOf `Acorn.Host.Telemetry owner) &&
      hasPrefixIn [`IO.FS.Handle.write, `IO.FS.Handle.putStr, `IO.FS.Handle.putStrLn,
        `IO.FS.Handle.truncate] dependency then
    AcornArtifacts.nameEq owner `Acorn.Host.Viewer.RunDirectory ||
      AcornArtifacts.nameEq owner `Acorn.Host.Viewer.ProcessOwner
  else if learned owner then
    !hasPrefixIn [`IO, `BaseIO, `EIO] dependency
  else true

def forbiddenWords : Array String := #["unsafe", "partial", "meta", "axiom", "sorry", "admit",
  "native_decide", "run_tac", "run_elab", "by_elab", "extern", "implemented_by", "csimp",
  "simproc", "builtin_simproc", "elab", "macro", "initialize", "builtin_initialize", "_unsafe_rec"]

def forbiddenAtom (owner : Name) (word : String) : Bool :=
  forbiddenWords.toList.contains word ||
    (!proofOwner owner && !archiveOwner owner && word == "noncomputable")

def isAtomicIdent : Syntax → Bool
  | .ident _ _ (.str .anonymous s) _ => !s.isEmpty
  | _ => false

def isEmptyOptNode : Syntax → Bool
  | .node _ k args => AcornArtifacts.nameEq k nullKind && args.isEmpty
  | _ => false

def admitAttribute (attr : Syntax) : Except String Unit :=
  match attr with
  | .node _ kind args =>
    if AcornArtifacts.nameEq kind ``Parser.Attr.simple then
      match args.toList with
      | [.ident _ _ attributeName _, optArg] =>
        if !nameIn allowedAttributes.toList attributeName then
          .error s!"unreviewed attribute {attributeName}"
        else if !isEmptyOptNode optArg then
          .error s!"attribute arguments require review: {attributeName}"
        else
          .ok ()
      | _ => .error s!"malformed simple attribute syntax {kind}"
    else if AcornArtifacts.nameEq kind ``Parser.Attr.specialize then
      match args.toList with
      | [.atom _ "specialize", .node _ specArgsKind specArgs] =>
        if !AcornArtifacts.nameEq specArgsKind nullKind then
          .error "malformed specialize attribute arguments"
        else if specArgs.toList.all isAtomicIdent then
          .ok ()
        else
          .error "specialize attribute accepts only atomic identifier arguments"
      | _ => .error "malformed specialize attribute syntax"
    else
      .error s!"unreviewed attribute syntax {kind}"
  | _ => .error "malformed attribute syntax"

def admitAttributeInstance (attrInst : Syntax) : Except String Unit :=
  match attrInst with
  | .node _ _ args =>
    match args.toList with
    | [attrKind, attr] =>
      let isSpec := match attr with
        | .node _ k _ => AcornArtifacts.nameEq k ``Parser.Attr.specialize
        | _ => false
      let specKindOk :=
        if !isSpec then true
        else match attrKind with
          | .node _ akKind akArgs =>
            AcornArtifacts.nameEq akKind ``Parser.Term.attrKind &&
              match akArgs.toList with
              | [inner] => isEmptyOptNode inner
              | _ => false
          | _ => false
      if !specKindOk then
        .error "scoped or local specialize attribute is forbidden"
      else
        admitAttribute attr
    | _ => .error "malformed attribute instance syntax"
  | _ => .error "malformed attribute instance syntax"

def toolingMetaImportAllowed (owner imported : Name) : Bool :=
  AcornArtifacts.nameEq owner `AcornTools.AxiomPins.Core &&
    nameIn [`Lean.Elab.Command, `Lean.Util.CollectAxioms] imported

def importAllAllowed (owner imported : Name) : Bool :=
  AcornArtifacts.nameIsPrefixOf `Init imported ||
    (AcornArtifacts.nameEq imported `Regula.Contract &&
      (AcornModuleInventory.isDecisionRegistry owner || isProofContracts owner))

def admitModuleHeader (owner : Name) (isModule : Bool)
    (imports : List Import) (isTooling : Bool) : Except String Unit := do
  unless isModule do
    throw "source file must use Lean 4 module header"
  for imported in imports do
    if imported.isMeta && !(isTooling && toolingMetaImportAllowed owner imported.module) then
      throw s!"meta import is forbidden: {imported.module}"
    if imported.importAll && !importAllAllowed owner imported.module then
      throw s!"import all is forbidden: {imported.module}"

partial def inspectSyntax (owner : Name) (nodeSyntax : Syntax) : IO Unit := do
  let kind := nodeSyntax.getKind
  if kind == ``Parser.Command.docComment || kind == ``Parser.Command.moduleDoc ||
      kind == `str || kind == `char then return
  match nodeSyntax with
  | .atom _ word =>
    if forbiddenAtom owner word then reject owner s!"forbidden syntax capability {word}"
  | .ident _ _ name _ =>
    if name.components.any (fun part => part != `admit && forbiddenWords.toList.contains part.toString) then
      reject owner s!"forbidden syntax identifier {name}"
  | .node _ kind children =>
    if kind == ``Parser.Term.attrInstance then
      match admitAttributeInstance nodeSyntax with
      | .ok () => pure ()
      | .error reason => reject owner reason
    for child in children do inspectSyntax owner child
  | .missing => reject owner "missing syntax node"

partial def inspectCommand (owner : Name) (command : Syntax) : IO Unit := do
  let kind := command.getKind
  if kind == ``Parser.Command.in then
    unless command.getArgs.size == 3 do reject owner "unexpected scoped-command shape"
    inspectCommand owner command[0]
    inspectCommand owner command[2]
  else if kind == ``Parser.Command.mutual then
    unless command.getArgs.size == 3 do reject owner "unexpected mutual-command shape"
    for declaration in command[1].getArgs do inspectCommand owner declaration
  else if kind == ``Parser.Command.set_option then
    let option := command[1].getId
    unless nameIn allowedOptions.toList option || (proofOwner owner && option == `linter.hashCommand) do
      reject owner s!"unreviewed option {option}"
  else if proofOwner owner && kind == `Lean.guardMsgsCmd then
    let some nested := command.getArgs.back?
      | reject owner "empty message guard"
    unless #[``Parser.Command.printAxioms, ``Parser.Command.declaration].contains nested.getKind do
      reject owner "message guards may only inspect axioms or compiler-refusal declarations"
    inspectCommand owner nested
    inspectSyntax owner command
  else if proofOwner owner && kind == ``Parser.Command.printAxioms then
    inspectSyntax owner command
  else if #[``Parser.Command.declaration, ``Parser.Command.namespace, ``Parser.Command.end,
      ``Parser.Command.section, ``Parser.Command.open, ``Parser.Command.variable,
      ``Parser.Command.moduleDoc, ``Parser.Command.eoi].contains kind then
    inspectSyntax owner command
  else reject owner s!"unreviewed command {kind}"

def checkOrigin (root : System.FilePath) (name : Name) : IO Unit := do
  try
    discard (AcornArtifacts.verifyOriginAllArtifacts root name)
  catch error =>
    reject name s!"artifact origin verification failed under {root}: {error}"

def inspectModuleHeader (owner : Name) (isTooling : Bool) : IO Unit := do
  let path : System.FilePath := owner.toString.replace "." "/" ++ ".lean"
  let source ← IO.FS.readFile path
  let context := Parser.mkInputContext source path.toString
  let (header, _, initialMessages) ← Parser.parseHeader context
  if initialMessages.hasErrors then reject owner "header parse failed"
  let rawImports := (Elab.headerToImports header (includeInit := false)).toList
  match admitModuleHeader owner (Elab.HeaderSyntax.isModule header) rawImports isTooling with
  | .ok () => pure ()
  | .error reason => reject owner reason

def inspectModuleHeaders (modules : Array Name)
    (isTooling : Name → Bool := AcornModuleInventory.isToolingModule) : IO Unit := do
  for mod in modules do
    inspectModuleHeader mod (isTooling mod)

def hasCommentChars : List Char → Bool
  | '-' :: '-' :: _ => true
  | '/' :: '-' :: _ => true
  | _ :: rest => hasCommentChars rest
  | [] => false

def hasCommentInTrivia (text : String) : Bool :=
  hasCommentChars text.toList

def sourceInfoHasComment : SourceInfo → Bool
  | .original leading _ trailing _ =>
    hasCommentInTrivia leading.toString || hasCommentInTrivia trailing.toString
  | _ => false

mutual
def syntaxHasComment : Syntax → Bool
  | .missing => false
  | .atom info _ => sourceInfoHasComment info
  | .ident info _ _ _ => sourceInfoHasComment info
  | .node info kind args =>
    AcornArtifacts.nameEq kind ``Parser.Command.docComment ||
      AcornArtifacts.nameEq kind ``Parser.Command.moduleDoc ||
      sourceInfoHasComment info ||
      syntaxListHasComment args.toList

def syntaxListHasComment : List Syntax → Bool
  | [] => false
  | child :: rest => syntaxHasComment child || syntaxListHasComment rest
end

private def inspectArchiveNoComments (owner : Name) (stx : Syntax) : IO Unit := do
  if syntaxHasComment stx then
    reject owner "comment is forbidden in archived proof module"

def inspectFileNoComments (parserEnv : Environment) (owner : Name) : IO Unit := do
  let path : System.FilePath := owner.toString.replace "." "/" ++ ".lean"
  let source ← IO.FS.readFile path
  let context := Parser.mkInputContext source path.toString
  let (header, initial, initialMessages) ← Parser.parseHeader context
  if initialMessages.hasErrors then reject owner "header parse failed"
  if syntaxHasComment header.raw then
    reject owner "comment is forbidden in deferred host-app source"
  let mut state := initial
  let mut messages := initialMessages
  repeat
    let (command, next, log) :=
      Parser.parseCommand context { env := parserEnv, options := {} } state messages
    if log.hasErrors then
      for message in log.toList do IO.eprintln (← message.toString)
      reject owner "deferred host-app source does not parse under the trusted parser"
    if syntaxHasComment command then
      reject owner "comment is forbidden in deferred host-app source"
    if command.isOfKind ``Parser.Command.eoi then break
    unless state.pos < next.pos do reject owner "parser made no progress"
    state := next
    messages := log

def inspectSource (parserEnv : Environment) (admitted : AcornArtifacts.AdmittedClosure)
    (owners : Array Name) (owner : Name) : IO Unit := do
  let deferred := AcornModuleInventory.isDeferredHostAppModule owner
  let path : System.FilePath := owner.toString.replace "." "/" ++ ".lean"
  let source ← IO.FS.readFile path
  let context := Parser.mkInputContext source path.toString
  let (header, initial, initialMessages) ← Parser.parseHeader context
  if initialMessages.hasErrors then reject owner "header parse failed"
  if archiveOwner owner then inspectArchiveNoComments owner header.raw
  if deferred && syntaxHasComment header.raw then
    reject owner "comment is forbidden in deferred host-app source"
  let rawImports := (Elab.headerToImports header (includeInit := false)).toList
  match admitModuleHeader owner (Elab.HeaderSyntax.isModule header) rawImports false with
  | .ok () => pure ()
  | .error reason => reject owner reason
  for imported in Elab.headerToImports header do
    unless importAllowed owner imported.module do
      reject owner s!"unreviewed import {imported.module}"
    if !proofOwner owner && !archiveOwner owner && (`Std).isPrefixOf imported.module &&
        !(#[`Std.Data.TreeMap.Lemmas, `Std.Sync.Mutex].contains imported.module) &&
        !(owner == `Acorn.Host.Viewer.HttpServer && imported.module == `Std.Http.Server) &&
        !(owner == `Acorn.Host.Telemetry.NativeContext &&
          imported.module == `Std.Time.DateTime.Timestamp) then
      reject owner s!"unreviewed direct standard import {imported.module}"
    if (`Init).isPrefixOf imported.module || (`Std).isPrefixOf imported.module then
      unless admitted.coreArtifacts.contains imported.module do
        reject owner s!"standard import {imported.module} is absent from admitted sysroot"
      checkOrigin admitted.ctx.sysrootLib imported.module
    if governed imported.module && !owners.contains imported.module then
      reject owner s!"import has no admitted regular source: {imported.module}"
  let mut state := initial
  let mut messages := initialMessages
  repeat
    let (command, next, log) := Parser.parseCommand context { env := parserEnv, options := {} } state messages
    if log.hasErrors then
      for message in log.toList do IO.eprintln (← message.toString)
      reject owner "source does not parse under the trusted parser"
    if archiveOwner owner then inspectArchiveNoComments owner command
    if deferred && syntaxHasComment command then
      reject owner "comment is forbidden in deferred host-app source"
    inspectCommand owner command
    if command.isOfKind ``Parser.Command.eoi then break
    unless state.pos < next.pos do reject owner "parser made no progress"
    state := next
    messages := log

def sources (owners : Array Name) (proofs : Bool := false) : IO Unit := do
  let allModules ← AcornModuleInventory.allTrackedModules
  let ctx ← AcornArtifacts.newGuardContext allModules true
  let parserModules := if proofs then #[`Mathlib.Tactic.FieldSimp,
    `Mathlib.Tactic.FinCases, `Mathlib.Tactic.Linarith, `Mathlib.Tactic.LinearCombination,
    `Mathlib.Tactic.NormNum, `Mathlib.Tactic.Positivity, `Mathlib.Tactic.Ring,
    `Mathlib.Tactic.SplitIfs, `Mathlib.Tactic.Convert, `Mathlib.Order.Filter.Defs,
    `Mathlib.Topology.Algebra.InfiniteSum.Defs, `Mathlib.Analysis.Normed.Group.Defs,
    `Aesop.Frontend.Tactic] else #[`Lean]
  let admitted ← AcornArtifacts.admitBuildClosure ctx parserModules
    (requireModule := fun _ => false) (includeDeps := proofs)
  let parserEnv ← AcornArtifacts.importAdmitted admitted
    (parserModules.map fun name => { module := name }) {}
    (leakEnv := true) (loadExts := true) (checkLakeOutputs := proofs)
  let projectAdmitted ← AcornModuleInventory.projectModules
  for owner in owners do inspectSource parserEnv admitted projectAdmitted owner
  if !proofs then
    for toolMod in allModules.filter AcornModuleInventory.isHostAppToolingModule do
      inspectFileNoComments parserEnv toolMod

def declarationOwner (env : Environment) (name : Name) : IO Name := do
  let some index := env.getModuleIdxFor? name
    | throw (IO.userError s!"Lean boundary: declaration {name} has no owning module")
  let some imported := env.header.modules[index.toNat]?
    | throw (IO.userError s!"Lean boundary: declaration {name} has an invalid owning module")
  return imported.module

def artifactImports (admitted : AcornArtifacts.AdmittedClosure) (env : Environment)
    (owners : Array Name) : IO (NameMap (Array Name)) := do
  unless env.header.modules.size == env.header.moduleData.size do
    reject Name.anonymous "module inventory and metadata differ"
  let mut imports : NameMap (Array Name) := {}
  for index in [:env.header.modules.size] do
    let name := env.header.modules[index]!.module
    if (`Init).isPrefixOf name || (`Std).isPrefixOf name then
      unless admitted.coreArtifacts.contains name do
        reject name "standard artifact import is absent from admitted sysroot"
    else if owners.contains name then
      match admitted.verified.find? name with
      | some info =>
        unless info.pkgName?.isNone && !isProofOnlyModule name do
          reject name "root governed artifact has unexpected package ownership"
      | none =>
        reject name "governed artifact is absent from admitted build closure"
    else if let some info := admitted.verified.find? name then
      match info.pkgName? with
      | none =>
        reject name "non-governed root module entered executing artifact closure"
      | some depPkg =>
        unless execPackageImportAllowed (some depPkg) name do
          reject name s!"executing artifact import leaks proof/verification package {depPkg}"
    else
      reject name "artifact import is outside admitted sources, locked executing packages, and the pinned Init/Std library"
    let some data := env.header.moduleData[index]?
      | reject name "missing module metadata"
    imports := imports.insert name (data.imports.map (·.module))
  return imports

def checkImports (imports : NameMap (Array Name)) (owner : Name) : IO Unit := do
  let mut pending := #[owner]
  let mut seen : NameSet := {}
  while !pending.isEmpty do
    let some name := pending.back? | reject owner "lost import closure work item"
    pending := pending.pop
    if seen.contains name then continue
    seen := seen.insert name
    unless name == owner || importAllowed owner name do
      reject owner s!"transitive import crosses the boundary: {name}"
    let some dependencies := imports.find? name | reject owner s!"missing import metadata {name}"
    pending := pending ++ dependencies

def inspectDeclarations (env : Environment) (owners : Array Name) : IO Unit := do
  let selected := owners.foldl (fun selected owner => selected.insert owner) ({} : NameSet)
  for (name, info) in env.constants do
    let owner ← declarationOwner env name
    if !selected.contains owner then continue
    for dependency in info.getUsedConstantsAsSet do
      unless capabilityAllowed owner dependency do
        reject owner s!"{name} uses unowned native capability {dependency}"
      let dependencyOwner ← declarationOwner env dependency
      unless dependencyOwner == owner || importAllowed owner dependencyOwner do
        reject owner s!"{name} references {dependency} owned by {dependencyOwner}"

def flushOLeanCache (library : System.FilePath) : IO Unit :=
  AcornArtifacts.flushOLeanCache library

unsafe def compiled (owners : Array Name) : IO Unit := do
  let allModules ← AcornModuleInventory.allTrackedModules
  let ctx ← AcornArtifacts.newGuardContext allModules true
  let admitted ← AcornArtifacts.admitBuildClosure ctx owners
    (requireModule := fun _ => true) (includeDeps := true)
  let inspect (env : Environment) (selected : Array Name) : IO Unit := do
    let imports ← artifactImports admitted env owners
    for owner in selected do
      unless (env.getModuleIdx? owner).isSome do
        reject owner "compiled module did not enter the environment"
      checkImports imports owner
    inspectDeclarations env selected
  let shared := owners.filter fun owner => !AcornOwnership.executables.any (·.2 == owner)
  let included ← AcornArtifacts.withAdmittedImportModules admitted
    (shared.map fun owner => { module := owner, importAll := true }) {}
    fun common => do
      let included := owners.filter fun owner => (common.getModuleIdx? owner).isSome
      inspect common included
      AcornDepartureAudit.check common owners
      pure included
  for owner in owners do
    if included.contains owner then continue
    AcornArtifacts.withAdmittedImportModules admitted #[{ module := owner, importAll := true }] {}
      fun env => inspect env #[owner]

unsafe def command (args : List String) : IO UInt32 := do
  unless [["source"], ["compiled"], ["compiled-host-apps"], ["proof-source"]].contains args do
    IO.eprintln "usage: lean-boundary-audit (source|compiled|compiled-host-apps|proof-source)"
    return 1
  let (sysroot, _) ← AcornArtifacts.admitSysroot true
  Lean.initSearchPath sysroot
  let proofs := args == ["proof-source"]
  let projectMods ← AcornModuleInventory.projectModules
  let allOwners ←
    if proofs then
      pure (projectMods.filter (fun name => proofOwner name || registry name) ++
        (← AcornModuleInventory.archiveModules))
    else
      pure (projectMods.filter governed)
  let owners := if args == ["compiled"] then
      allOwners.filter (!AcornModuleInventory.isDeferredHostAppModule ·)
    else
      allOwners
  if args == ["source"] then
    inspectModuleHeaders (← AcornModuleInventory.allTrackedModules)
  if args == ["compiled"] || args == ["compiled-host-apps"] then
    AcornBoundaryAudit.compiled owners
  Lean.enableInitializersExecution
  AcornBoundaryAudit.sources owners proofs
  IO.println s!"lean-boundary-audit: {owners.size} modules admitted ({args.headD ""})"
  return 0

private def mkTestAttrKind (kindTok? : Option String) : Syntax :=
  let inner := match kindTok? with
    | none => .node .none nullKind #[]
    | some tok => .node .none nullKind #[.atom .none tok]
  .node .none ``Parser.Term.attrKind #[inner]

private def mkTestSimpleAttr (attrName : Name) (arg? : Option Syntax) : Syntax :=
  let opt := match arg? with
    | none => .node .none nullKind #[]
    | some arg => .node .none nullKind #[arg]
  .node .none ``Parser.Attr.simple #[.ident .none "".toRawSubstring attrName [], opt]

private def mkTestSpecializeAttr (args : Array Syntax) : Syntax :=
  .node .none ``Parser.Attr.specialize #[.atom .none "specialize", .node .none nullKind args]

private def mkTestAttrInst (kindTok? : Option String) (attr : Syntax) : Syntax :=
  .node .none ``Parser.Term.attrInstance #[mkTestAttrKind kindTok?, attr]

private def mkTestIdent (n : Name) : Syntax :=
  .ident .none "".toRawSubstring n []

private def mkTestNumLit (s : String) : Syntax :=
  .node .none numLitKind #[.atom .none s]

private theorem selfCheck_specialize_admitted :
    (admitAttributeInstance (mkTestAttrInst none (mkTestSpecializeAttr #[]))).isOk = true ∧
    (admitAttributeInstance (mkTestAttrInst none (mkTestSpecializeAttr #[mkTestIdent `ops]))).isOk = true ∧
    (admitAttributeInstance (mkTestAttrInst none (mkTestSpecializeAttr #[mkTestIdent `ops, mkTestIdent `cfg]))).isOk = true ∧
    (admitAttributeInstance (mkTestAttrInst none (mkTestSimpleAttr `inline none))).isOk = true ∧
    (admitAttributeInstance (mkTestAttrInst none (mkTestSimpleAttr `expose none))).isOk = true ∧
    (admitAttributeInstance (mkTestAttrInst none (mkTestSimpleAttr `no_expose none))).isOk = true := by
  decide

private theorem selfCheck_attribute_escapes_refused :
    (admitAttributeInstance (mkTestAttrInst none (mkTestSpecializeAttr #[mkTestNumLit "1"]))).isOk = false ∧
    (admitAttributeInstance (mkTestAttrInst none (mkTestSpecializeAttr #[mkTestIdent `ops, mkTestNumLit "2"]))).isOk = false ∧
    (admitAttributeInstance (mkTestAttrInst none (mkTestSpecializeAttr #[mkTestIdent `Foo.ops]))).isOk = false ∧
    (admitAttributeInstance (mkTestAttrInst (some "local") (mkTestSpecializeAttr #[mkTestIdent `ops]))).isOk = false ∧
    (admitAttributeInstance (mkTestAttrInst (some "scoped") (mkTestSpecializeAttr #[mkTestIdent `ops]))).isOk = false ∧
    (admitAttributeInstance (mkTestAttrInst none (mkTestSimpleAttr `inline (some (mkTestIdent `foo))))).isOk = false ∧
    (admitAttributeInstance (mkTestAttrInst none (mkTestSimpleAttr `simp (some (mkTestIdent `high))))).isOk = false ∧
    (admitAttributeInstance (mkTestAttrInst none (mkTestSimpleAttr `expose (some (mkTestIdent `foo))))).isOk = false ∧
    (admitAttributeInstance (mkTestAttrInst none (mkTestSimpleAttr `implemented_by none))).isOk = false ∧
    (admitAttributeInstance (mkTestAttrInst none (mkTestSimpleAttr `csimp none))).isOk = false ∧
    (admitAttributeInstance (mkTestAttrInst none (.node .none ``Parser.Attr.extern #[]))).isOk = false := by
  decide

private theorem selfCheck_module_header_gate :
    (admitModuleHeader `Acorn.State false [] false).isOk = false ∧
    (admitModuleHeader `Acorn.State true [{ module := `Acorn.Cost, isMeta := true }] false).isOk = false ∧
    (admitModuleHeader `Acorn.State true [{ module := `Acorn.Cost, importAll := true }] false).isOk = false ∧
    (admitModuleHeader `AcornVerif.Kernel true [{ module := `Mathlib.Data.Nat.Basic, importAll := true }] false).isOk = false ∧
    (admitModuleHeader `AcornTools.Frame true [{ module := `Lean.Elab.Command, isMeta := true }] true).isOk = false ∧
    (admitModuleHeader `AcornTools.Frame true [{ module := `AcornTools.AxiomPins.Core, isMeta := true }] true).isOk = false ∧
    (admitModuleHeader `AcornTools.AxiomPinsExtra true [{ module := `Lean.Elab.Command, isMeta := true }] true).isOk = false ∧
    (admitModuleHeader `AcornTools.AxiomPins.Core true [{ module := `Mathlib.Tactic.Ring, isMeta := true }] true).isOk = false ∧
    (admitModuleHeader `AcornTools.AxiomPins true [{ module := `Lean.Elab.Command, isMeta := true }] true).isOk = false ∧
    (admitModuleHeader `AcornTools.AxiomPins.Core true [{ module := `Lean.Elab.Command, isMeta := true }, { module := `Lean.Util.CollectAxioms, isMeta := true }] true).isOk = true ∧
    (admitModuleHeader `AcornTools.AxiomPins.Core true [{ module := `AcornTools.AxiomPins.Core, isMeta := true }] true).isOk = false ∧
    (admitModuleHeader `AcornTools.AxiomPins.Host true [{ module := `AcornTools.AxiomPins.Core, isMeta := true }] true).isOk = false ∧
    (admitModuleHeader `AcornTools.AxiomPins.Host true [{ module := `Lean.Elab.Command, isMeta := true }] true).isOk = false ∧
    (admitModuleHeader `AcornTools.AxiomPins.Core true [{ module := `Lean.Elab.Command, isMeta := true }] false).isOk = false ∧
    (admitModuleHeader `Acorn.Conversion true [{ module := `Init.Data.UInt.Log2, importAll := true }] false).isOk = true ∧
    (admitModuleHeader `Acorn.Decisions true [{ module := `Regula.Contract, importAll := true }] false).isOk = true ∧
    (admitModuleHeader `Acorn.Host.Viewer.Decisions true [{ module := `Regula.Contract, importAll := true }] false).isOk = true ∧
    (admitModuleHeader `Acorn.Host.Viewer.Decisions true [{ module := `Regula.Decision, importAll := true }] false).isOk = false ∧
    (admitModuleHeader `Acorn.Decisions.Helper true [{ module := `Regula.Contract, importAll := true }] false).isOk = false ∧
    (admitModuleHeader `AcornVerif.Decisions true [{ module := `Regula.Contract, importAll := true }] false).isOk = true ∧
    (admitModuleHeader `AcornVerif.Agreement.Decisions true [{ module := `Regula.Contract, importAll := true }] false).isOk = true ∧
    (admitModuleHeader `AcornVerif.Intent.Decisions true [{ module := `Regula.Contract, importAll := true }] false).isOk = false := by
  decide

private theorem selfCheck_decision_and_tooling_inventory :
    AcornModuleInventory.isDecisionRegistry `Acorn.Decisions = true ∧
    AcornModuleInventory.isDecisionRegistry `Acorn.Core.Decisions = true ∧
    AcornModuleInventory.isDecisionRegistry `Acorn.Host.Viewer.Decisions = true ∧
    AcornModuleInventory.isDecisionRegistry `Acorn.Decisions.Helper = false ∧
    AcornModuleInventory.isDecisionRegistry `Acorn.Decisions.Decisions = false ∧
    AcornModuleInventory.isDecisionRegistry `AcornVerif.Decisions = false ∧
    AcornModuleInventory.isDecisionRegistry `NativeApp.Decisions = false ∧
    AcornModuleInventory.isDecisionRegistry `Decisions = false ∧
    AcornModuleInventory.isProofDecisionRegistry `AcornVerif.Decisions = true ∧
    AcornModuleInventory.isProofDecisionRegistry `AcornVerif.Agreement.Decisions = true ∧
    AcornModuleInventory.isProofDecisionRegistry `AcornVerif.CurrentWorld.Decisions = true ∧
    AcornModuleInventory.isProofDecisionRegistry `AcornVerif.Intent.Decisions = false ∧
    AcornModuleInventory.isProofDecisionRegistry `AcornVerif.Intent.Sub.Decisions = false ∧
    AcornModuleInventory.isProofDecisionRegistry `AcornVerif.Decisions.Helper = false ∧
    AcornModuleInventory.isProofDecisionRegistry `AcornVerif.Decisions.Decisions = false ∧
    AcornModuleInventory.isProofDecisionRegistry `Acorn.Decisions = false ∧
    AcornModuleInventory.isToolingModule `Bootstrap = true ∧
    AcornModuleInventory.isToolingModule `Bootstrap.Extra = false ∧
    AcornModuleInventory.isToolingModule `AcornTools = true ∧
    AcornModuleInventory.isToolingModule `AcornTools.Gate = true ∧
    AcornModuleInventory.isToolingModule `AcornTools.AxiomPins.Core = true ∧
    AcornModuleInventory.isToolingModule `AcornToolsExtra = false ∧
    AcornModuleInventory.isToolingModule `Acorn.State = false ∧
    AcornModuleInventory.isToolingModule `Entry.AcornCore = false ∧
    AcornModuleInventory.nativeModule `Acorn.State = true ∧
    AcornModuleInventory.nativeModule `Acorn.Decisions = false ∧
    AcornModuleInventory.nativeModule `Acorn.Host.Viewer.Decisions = false ∧
    AcornModuleInventory.nativeModule `NativeApp.Core = true ∧
    AcornModuleInventory.nativeModule `Entry.AcornCore = true ∧
    AcornModuleInventory.nativeModule `AcornVerif.Kernel = false ∧
    AcornModuleInventory.isArchiveModule `AcornRung1Archive.CurrentMultiStep = true ∧
    AcornModuleInventory.isArchiveModule `AcornVerif.Kernel = false ∧
    AcornModuleInventory.nativeModule `AcornRung1Archive.CurrentMultiStep = false := by
  decide

private theorem selfCheck_package_and_proof_isolation :
    execPackageImportAllowed (some `«lean-intent») `LeanIntent.Confirmation = false ∧
    execPackageImportAllowed (some `mathlib) `Mathlib.Data.Nat.Basic = false ∧
    execPackageImportAllowed (some `regula) `Regula.Contract = false ∧
    execPackageImportAllowed (some `«acorn-contracts-verif») `AcornContracts.Kernel = false ∧
    execPackageImportAllowed (some `«acorn-contracts-exec») `AcornVerif.Kernel = false ∧
    execPackageImportAllowed (some `«acorn-contracts-exec») `AcornContractsVerif.Kernel = false ∧
    execPackageImportAllowed (some `«acorn-contracts-exec») `AcornContracts.Kernel = true ∧
    execPackageImportAllowed (some `«acorn-primitives») `AcornPrimitives.SwiftTd = true ∧
    execPackageImportAllowed none `Init.Prelude = true ∧
    importAllowed `Acorn.State `LeanIntent.Confirmation = false ∧
    importAllowed `Acorn.State `AcornVerif.Kernel = false ∧
    importAllowed `AcornVerif.Kernel `LeanIntent.Confirmation = false ∧
    importAllowed `AcornVerif.LeanIntentBridge `LeanIntent.Confirmation = true ∧
    importAllowed `Acorn.Decisions `Acorn.Agreement = true ∧
    importAllowed `Acorn.Host.Viewer.Decisions `Acorn.Host.Viewer.Line = true ∧
    importAllowed `Acorn.Host.Viewer.Decisions `Regula.Contract = true ∧
    importAllowed `Acorn.Host.Viewer.Decisions `Regula.Decision = true ∧
    importAllowed `Acorn.Host.Viewer.Decisions `Acorn.Core.Decisions = false ∧
    importAllowed `Acorn.State `Acorn.Host.Viewer.Decisions = false ∧
    importAllowed `AcornVerif.Kernel `Acorn.Host.Viewer.Decisions = false ∧
    importAllowed `AcornVerif.Decisions `Regula.Contract = true ∧
    importAllowed `AcornVerif.Agreement.Decisions `Regula.Contract = true ∧
    importAllowed `AcornVerif.Agreement.Decisions `Regula.Decision = false ∧
    importAllowed `AcornVerif.Kernel `AcornVerif.Agreement.Decisions = false ∧
    importAllowed `AcornVerif.Agreement.Decisions `AcornVerif.CurrentWorld.Decisions = false ∧
    importAllowed `AcornVerif.Intent.Implementations `AcornVerif.Intent.Decisions = true ∧
    importAllowed `AcornVerif.Intent.Decisions `Regula.Contract = false ∧
    execPackageImportAllowed (some `«acorn-contracts-exec»)
      `AcornRung1Archive.CurrentMultiStep = false ∧
    importAllowed `Acorn.State `AcornRung1Archive.CurrentMultiStep = false ∧
    importAllowed `AcornVerif.Kernel `AcornRung1Archive.CurrentMultiStep = false ∧
    importAllowed `AcornRung1Archive.CurrentMultiStep `AcornVerif.Kernel = true ∧
    importAllowed `AcornRung1Archive.CurrentMultiStep `AcornRung1Archive.CurrentColdStart = true ∧
    importAllowed `AcornRung1Archive.CurrentMultiStep `Mathlib = false ∧
    importAllowed `AcornRung1Archive.CurrentMultiStep `LeanIntent.Confirmation = false := by
  decide

private theorem selfCheck_noncomputable_refusal :
    forbiddenAtom `Acorn.State "noncomputable" = true ∧
    forbiddenAtom `NativeApp.Core "noncomputable" = true ∧
    forbiddenAtom `Entry.AcornCore "noncomputable" = true ∧
    forbiddenAtom `AcornVerif.Exploration "noncomputable" = false ∧
    forbiddenAtom `AcornVerif.Exploration "unsafe" = true ∧
    forbiddenAtom `AcornRung1Archive.CurrentMultiStep "noncomputable" = false ∧
    forbiddenAtom `AcornRung1Archive.CurrentMultiStep "sorry" = true ∧
    forbiddenAtom `Acorn.State "extern" = true := by
  decide

private theorem selfCheck_array_exports :
    (gridOwners : Array Name).toList.length = 3 ∧
    (microduckOwners : Array Name).toList.length = 1 ∧
    (worldOwners : Array Name).toList.length = 4 ∧
    (compositionRoots : Array Name).toList.length = 7 ∧
    (allowedAttributes : Array Name).toList.length = 7 ∧
    (allowedOptions : Array Name).toList.length = 3 ∧
    (processOwners : Array Name).toList.length = 7 ∧
    (forbiddenWords : Array String).toList.length = 20 ∧
    worldIndependent `Acorn.Handcrafted.Agent = true ∧
    worldIndependent `Acorn.Handcrafted.Microduck = false ∧
    worldIndependent `Acorn.Handcrafted.GridWorld = false := by
  decide

private theorem selfCheck_deferred_host_apps :
    AcornModuleInventory.isDeferredHostAppModule `Acorn.Host.Viewer.ServerFrame = true ∧
    AcornModuleInventory.isDeferredHostAppModule `Acorn.Host.Viewer.Options = true ∧
    AcornModuleInventory.isDeferredHostAppModule `NativeApp.Viewer = true ∧
    AcornModuleInventory.isDeferredHostAppModule `NativeApp.Assets = true ∧
    AcornModuleInventory.isDeferredHostAppModule `Entry.AcornViewer = true ∧
    AcornModuleInventory.isDeferredHostAppModule `Entry.MicroduckHost = true ∧
    AcornModuleInventory.isDeferredHostAppModule `Acorn.Host.Microduck.Session = true ∧
    AcornModuleInventory.isDeferredHostAppModule `Acorn.Host.Microduck.Wire = false ∧
    AcornModuleInventory.isDeferredHostAppModule `AcornTools.AxiomPins.Viewer = true ∧
    AcornModuleInventory.isDeferredHostAppModule `AcornTools.ViewerAudit = true ∧
    AcornModuleInventory.isDeferredHostAppModule `AcornTools.Corpus.Browser = true ∧
    AcornModuleInventory.isDeferredHostAppModule `AcornTools.RegulaHostApps = true ∧
    AcornModuleInventory.isDeferredHostAppModule `Acorn.Host.Telemetry.CoreTelemetry = false ∧
    AcornModuleInventory.isDeferredHostAppModule `Acorn.Host.ZeroJs = false ∧
    AcornModuleInventory.isDeferredHostAppModule `Acorn.Host.Microduck.Bridge = false ∧
    AcornModuleInventory.isDeferredHostAppModule `Acorn.Handcrafted.Microduck = false ∧
    AcornModuleInventory.isDeferredHostAppModule `NativeApp.Core = false ∧
    AcornModuleInventory.isDeferredHostAppModule `Entry.AcornCore = false ∧
    capabilityAllowed `Acorn.Host.Telemetry.CoreTelemetry `IO.FS.writeFile = false ∧
    capabilityAllowed `Acorn.Host.Telemetry.NativeResources `IO.Process.output = true := by
  decide

private theorem selfCheck_deferred_no_comments :
    hasCommentInTrivia "-- line comment\n" = true ∧
    hasCommentInTrivia "  /- block comment -/ " = true ∧
    hasCommentInTrivia "/-- doc comment -/" = true ∧
    hasCommentInTrivia "/-! module doc -/" = true ∧
    hasCommentInTrivia "  \n\t  " = false ∧
    sourceInfoHasComment .none = false ∧
    sourceInfoHasComment (.synthetic 0 0 false) = false ∧
    syntaxHasComment (.node .none ``Parser.Command.docComment #[]) = true ∧
    syntaxHasComment (.node .none ``Parser.Command.moduleDoc #[]) = true ∧
    syntaxHasComment (.node .none nullKind #[.node .none ``Parser.Command.docComment #[]]) = true ∧
    syntaxHasComment (.atom .none "\"--string-literal\"") = false := by
  decide

private theorem selfCheck_wire_capability_lockdown :
    wireSandboxOwner `Acorn.Host.Wire.Transport = true ∧
    wireSandboxOwner `Entry.WireAgent = true ∧
    !nameIn processOwners.toList `Acorn.Host.Wire.Transport = true ∧
    !nameIn processOwners.toList `Entry.WireAgent = true ∧
    capabilityAllowed `Acorn.Host.Wire.Transport `IO.getStdin = true ∧
    capabilityAllowed `Acorn.Host.Wire.Transport `IO.getStdout = true ∧
    capabilityAllowed `Acorn.Host.Wire.Transport `IO.getStderr = true ∧
    capabilityAllowed `Acorn.Host.Wire.Transport `IO.FS.Stream.read = true ∧
    capabilityAllowed `Acorn.Host.Wire.Transport `IO.FS.Stream.write = true ∧
    capabilityAllowed `Acorn.Host.Wire.Transport `IO.FS.Stream.flush = true ∧
    capabilityAllowed `Acorn.Host.Wire.Transport `IO.Process.spawn = false ∧
    capabilityAllowed `Acorn.Host.Wire.Transport `IO.Process.output = false ∧
    capabilityAllowed `Entry.WireAgent `IO.Process.spawn = false ∧
    capabilityAllowed `Acorn.Host.Wire.Transport `IO.FS.Handle.mk = false ∧
    capabilityAllowed `Acorn.Host.Wire.Transport `IO.FS.readFile = false ∧
    capabilityAllowed `Acorn.Host.Wire.Transport `IO.FS.readBinFile = false ∧
    capabilityAllowed `Acorn.Host.Wire.Transport `IO.FS.writeFile = false ∧
    capabilityAllowed `Acorn.Host.Wire.Transport `IO.FS.writeBinFile = false ∧
    capabilityAllowed `Acorn.Host.Wire.Transport `IO.FS.withFile = false ∧
    capabilityAllowed `Acorn.Host.Wire.Transport `IO.FS.createDir = false ∧
    capabilityAllowed `Acorn.Host.Wire.Transport `IO.FS.createDirAll = false ∧
    capabilityAllowed `Acorn.Host.Wire.Transport `IO.FS.removeFile = false ∧
    capabilityAllowed `Acorn.Host.Wire.Transport `IO.FS.removeDir = false ∧
    capabilityAllowed `Acorn.Host.Wire.Transport `IO.FS.removeDirAll = false ∧
    capabilityAllowed `Acorn.Host.Wire.Transport `IO.FS.rename = false ∧
    capabilityAllowed `Acorn.Host.Wire.Transport `IO.FS.createTempFile = false ∧
    capabilityAllowed `Acorn.Host.Wire.Transport `IO.FS.createTempDir = false ∧
    capabilityAllowed `Acorn.Host.Wire.Transport `System.FilePath.readDir = false ∧
    capabilityAllowed `Acorn.Host.Wire.Transport `IO.setAccessRights = false ∧
    capabilityAllowed `Acorn.Host.Wire.Transport `IO.getEnv = false ∧
    capabilityAllowed `Acorn.Host.Wire.Transport `IO.monoNanosNow = false ∧
    capabilityAllowed `Acorn.Host.Wire.Transport `IO.monoMsNow = false ∧
    capabilityAllowed `Entry.WireAgent `IO.FS.readFile = false ∧
    capabilityAllowed `Entry.WireAgent `IO.getEnv = false ∧
    capabilityAllowed `Entry.WireAgent `IO.monoNanosNow = false ∧
    importAllowed `Acorn.Host.Wire.Transport `Acorn.Wire.Session = true ∧
    importAllowed `Acorn.Host.Wire.Transport `Acorn.Host.Forever = true ∧
    importAllowed `Acorn.Host.Wire.Transport `Acorn.Handcrafted.Agent = true ∧
    importAllowed `Acorn.Host.Wire.Transport `Acorn.Host.Checkpoint.IO = false ∧
    importAllowed `Acorn.Host.Wire.Transport `Acorn.Host.Microduck.Transport = false ∧
    importAllowed `Acorn.Host.Wire.Transport `Acorn.Host.Runner = false ∧
    importAllowed `Acorn.Host.Wire.Transport `Acorn.Handcrafted.GridWorld = false ∧
    importAllowed `Acorn.Host.Wire.Transport `Std.Sync.Mutex = false ∧
    importAllowed `Entry.WireAgent `Acorn.Host.Wire.Transport = true ∧
    importAllowed `Entry.WireAgent `Entry.Forever = true ∧
    importAllowed `Entry.WireAgent `Acorn.Host.Checkpoint.IO = false ∧
    learned `Acorn.Wire.Protocol = true ∧
    learned `Acorn.Wire.Codec = true ∧
    learned `Acorn.Wire.Session = true ∧
    learned `Acorn.Wire.Conformance = true := by
  decide

end AcornBoundaryAudit
