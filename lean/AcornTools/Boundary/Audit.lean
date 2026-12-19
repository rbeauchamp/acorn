module

public import AcornTools.ModuleInventory
import AcornTools.Ownership
import AcornTools.Boundary.Departures
import Std.Data.HashSet.Lemmas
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

def executingPrefix (name : Name) : Bool :=
  hasPrefixIn [`Acorn, `AcornContracts, `AcornWorlds, `AcornPrimitives, `AcornCandidate,
    `AcornAgentV2] name

def isAgentV2Module (name : Name) : Bool :=
  AcornArtifacts.nameIsPrefixOf `AcornAgentV2 name

def isCandidateEntry (name : Name) : Bool :=
  AcornArtifacts.nameIsPrefixOf `Entry.Candidate name

def isCandidateModule (name : Name) : Bool :=
  AcornModuleInventory.rootModuleTier? name == some .candidateExec && !isCandidateEntry name

def isCandidateOwner (pkg? : Option Name) (name : Name) : Bool :=
  AcornModuleInventory.moduleTier? pkg? name == some .candidateExec ||
    isCandidateModule name

def governed (name : Name) : Bool :=
  (executingPrefix name ||
    AcornArtifacts.nameIsPrefixOf `NativeApp name || entry name) && !registry name

def proofOwner (name : Name) : Bool :=
  hasPrefixIn [`AcornVerif, `AcornContractsVerif] name

def archiveOwner (name : Name) : Bool := AcornModuleInventory.isArchiveModule name

def nativeBootstrap (name : Name) : Bool :=
  AcornArtifacts.nameIsPrefixOf `NativeApp name || entry name

def quarantined (name : Name) : Bool :=
  AcornArtifacts.nameIsPrefixOf `Acorn.Host name || AcornArtifacts.nameIsPrefixOf `Acorn.Handcrafted name

def learned (name : Name) : Bool :=
  (AcornArtifacts.nameIsPrefixOf `Acorn name ||
    AcornArtifacts.nameIsPrefixOf `AcornContracts name ||
    AcornArtifacts.nameIsPrefixOf `AcornPrimitives name) &&
    !quarantined name && !nameIn compositionRoots.toList name && !isCandidateModule name

def isPureTier : AcornModuleInventory.WorkspacePackageTier → Bool
  | .contractsExec | .primitivesExec | .candidateExec => true
  | _ => false

def isRootPkg? : Option Name → Bool
  | none => true
  | some pkg => AcornArtifacts.nameEq pkg `acorn

def tierImportAllowed :
    AcornModuleInventory.WorkspacePackageTier →
      AcornModuleInventory.WorkspacePackageTier → Bool
  | .contractsExec, .contractsExec => true
  | .contractsExec, _ => false
  | .primitivesExec, .contractsExec | .primitivesExec, .primitivesExec => true
  | .primitivesExec, _ => false
  | .worldsExec, .contractsExec | .worldsExec, .worldsExec => true
  | .worldsExec, _ => false
  | .candidateExec, .contractsExec
  | .candidateExec, .primitivesExec
  | .candidateExec, .worldsExec
  | .candidateExec, .candidateExec => true
  | .candidateExec, _ => false
  | .baselineExec, .contractsExec
  | .baselineExec, .primitivesExec
  | .baselineExec, .worldsExec
  | .baselineExec, .baselineExec => true
  | .baselineExec, _ => false
  | .contractsVerif, .contractsExec | .contractsVerif, .contractsVerif => true
  | .contractsVerif, _ => false
  | .baselineVerif, .tooling => false
  | .baselineVerif, _ => true
  | .tooling, _ => true

def gridOwners : Array Name :=
  #[`Acorn.Handcrafted.Observation, `Acorn.Handcrafted.Cumulants, `Acorn.Handcrafted.GridWorld]

def microduckOwners : Array Name := #[`Acorn.Handcrafted.Microduck]

def worldOwners : Array Name := gridOwners ++ microduckOwners

def worldIndependent (name : Name) : Bool :=
  AcornArtifacts.nameIsPrefixOf `Acorn.Handcrafted name && !nameIn worldOwners.toList name

def isProofContracts (name : Name) : Bool :=
  AcornModuleInventory.isProofDecisionRegistry name

def leanIntentBridge : Name := `AcornContractsVerif.LeanIntentBridge

def generatorOnly (name : Name) : Bool :=
  nameIn [`AcornWorlds.Certificate, `AcornWorlds.CertificateSearch, `AcornWorlds.CertificateDriver] name

def candidateWorld (name : Name) : Bool :=
  AcornArtifacts.nameIsPrefixOf `AcornWorlds name &&
    !AcornArtifacts.nameEq name `AcornWorlds &&
    !AcornArtifacts.nameIsPrefixOf `AcornWorlds.CertificateDriver name

def generatorExcluded (imported : Name) : Bool :=
  AcornArtifacts.nameIsPrefixOf `Acorn.Handcrafted imported ||
    nameIn [`Acorn.Host.Runner, `Acorn.Host.Baseline] imported

def wireTransportOwner (name : Name) : Bool :=
  AcornArtifacts.nameIsPrefixOf `Acorn.Host.Wire name

def wireSandboxOwner (name : Name) : Bool :=
  wireTransportOwner name || AcornArtifacts.nameEq name `Entry.WireAgent

def wireForeverOwner (name : Name) : Bool :=
  AcornArtifacts.nameEq name `Entry.Forever || AcornArtifacts.nameEq name `Acorn.Host.Forever

def restrictedCapabilityModulePrefixes : List Name := [
  `Init.System,
  `Init.Util,
  `Init.Task,
  `Init.ShareCommon,
  `Init.Control.StateRef,
  `Init.Data.Random,
  `Init.Meta
]

def restrictedCapabilityNamePrefixes : List Name := [
  `IO,
  `BaseIO,
  `EIO,
  `System,
  `Task,
  `Internal,
  `Runtime,
  `ST,
  `EST,
  `StateRefT',
  `ShareCommon,
  `panic,
  `panicCore
]

def isRestrictedCapability (dependencyOwner dependency : Name) : Bool :=
  hasPrefixIn restrictedCapabilityModulePrefixes dependencyOwner ||
    hasPrefixIn restrictedCapabilityNamePrefixes dependency

def wireMonadIoNames : List Name := [
  `IO,
  `IO.Error,
  `EIO,
  `instMonadEIO,
  `instMonadExceptOfEIO,
  `instMonadLiftBaseIOEIO,
  `BaseIO
]

def wireStreamIoNames : List Name := [
  `IO.getStdin,
  `IO.getStdout,
  `IO.getStderr,
  `IO.FS.Stream,
  `IO.FS.Stream.read,
  `IO.FS.Stream.write,
  `IO.FS.Stream.flush
]

def wireAllowedIoNames : List Name :=
  wireMonadIoNames ++ wireStreamIoNames

def wireCapabilityAllowed (dependencyOwner dependency : Name) : Bool :=
  if isRestrictedCapability dependencyOwner dependency then
    nameIn wireAllowedIoNames dependency
  else true

def wireForeverCapabilityAllowed (dependencyOwner dependency : Name) : Bool :=
  if isRestrictedCapability dependencyOwner dependency then
    nameIn wireMonadIoNames dependency
  else true

def pureCapabilityAllowed (dependencyOwner dependency : Name) : Bool :=
  !isRestrictedCapability dependencyOwner dependency

def wireClosureCapabilityAllowed (owner dependencyOwner dependency : Name) : Bool :=
  if wireSandboxOwner owner then
    wireCapabilityAllowed dependencyOwner dependency
  else if wireForeverOwner owner then
    wireForeverCapabilityAllowed dependencyOwner dependency
  else
    pureCapabilityAllowed dependencyOwner dependency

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
    executingPrefix imported ||
      nameIn [`Regula.Contract, `Regula.Decision] imported
  else if generatorOnly owner && generatorExcluded imported then false
  else if proofOwner owner then
    !nameIn [`Mathlib, `Mathlib.Tactic] imported &&
      (executingPrefix imported ||
        proofOwner imported ||
        hasPrefixIn [`Mathlib, `Lean, `Std] imported ||
        (AcornArtifacts.nameEq owner leanIntentBridge &&
          AcornArtifacts.nameIsPrefixOf `LeanIntent imported) ||
        (isProofContracts owner &&
          AcornArtifacts.nameEq imported `Regula.Contract))
  else if archiveOwner owner then
    !nameIn [`Mathlib, `Mathlib.Tactic] imported &&
      (executingPrefix imported ||
        proofOwner imported ||
        hasPrefixIn [`AcornRung1Archive, `Mathlib, `Lean, `Std] imported)
  else if AcornArtifacts.nameEq owner `Entry.WireAgent then
    AcornArtifacts.nameEq imported `Entry.Forever ||
      AcornArtifacts.nameEq imported `Acorn.Host.Forever ||
      wireTransportOwner imported ||
      learned imported ||
      worldIndependent imported ||
      isAgentV2Module imported
  else if AcornArtifacts.nameEq owner `Entry.Forever then
    AcornArtifacts.nameEq imported `Acorn.Host.Forever
  else if AcornArtifacts.nameEq owner `Acorn.Host.Forever then
    false
  else if isCandidateEntry owner then
    AcornArtifacts.nameEq imported `Entry.Forever ||
      AcornArtifacts.nameEq imported `Acorn.Host.Forever ||
      isCandidateModule imported ||
      learned imported ||
      nameIn worldOwners.toList imported ||
      candidateWorld imported
  else if nativeBootstrap owner then
    !isCandidateModule imported &&
      (AcornArtifacts.nameIsPrefixOf `NativeApp imported ||
        executingPrefix imported ||
        AcornArtifacts.nameIsPrefixOf `Std imported ||
        (entry owner && AcornArtifacts.nameEq imported `Entry.Forever))
  else if wireTransportOwner owner then
    AcornArtifacts.nameEq imported `Acorn.Host.Forever ||
      wireTransportOwner imported ||
      learned imported ||
      worldIndependent imported
  else if AcornArtifacts.nameEq owner `Acorn.Constants ||
      AcornArtifacts.nameEq owner `AcornContracts.Constants then false
  else if AcornArtifacts.nameIsPrefixOf `Std imported then
    AcornArtifacts.nameIsPrefixOf `Acorn.Host owner ||
      AcornArtifacts.nameIsPrefixOf `AcornWorlds owner ||
      nameIn compositionRoots.toList owner
  else if !executingPrefix imported then false
  else if isCandidateModule owner then
    isCandidateModule imported || learned imported ||
      nameIn worldOwners.toList imported ||
      candidateWorld imported
  else if isCandidateModule imported then false
  else if AcornArtifacts.nameIsPrefixOf `AcornContracts owner then
    AcornArtifacts.nameIsPrefixOf `AcornContracts imported && !quarantined imported
  else if AcornArtifacts.nameIsPrefixOf `AcornPrimitives owner then
    (AcornArtifacts.nameIsPrefixOf `AcornContracts imported ||
      AcornArtifacts.nameIsPrefixOf `AcornPrimitives imported) && !quarantined imported
  else if learned owner then learned imported
  else if worldIndependent owner then learned imported || worldIndependent imported
  else true

def importAllowedFor (ownerPkg? : Option Name) (owner : Name)
    (importedPkg? : Option Name) (imported : Name) : Bool :=
  if !importAllowed owner imported then false
  else if AcornArtifacts.nameIsPrefixOf `Init imported then true
  else if AcornModuleInventory.isDecisionRegistry owner then
    match AcornModuleInventory.moduleTier? ownerPkg? owner,
        AcornModuleInventory.moduleTier? importedPkg? imported with
    | some ownerTier, some importedTier =>
      if (ownerTier == .contractsExec || ownerTier == .primitivesExec) &&
          nameIn [`Regula.Contract, `Regula.Decision] imported then false
      else tierImportAllowed ownerTier importedTier
    | some ownerTier, none =>
      ownerTier != .contractsExec && ownerTier != .primitivesExec &&
        nameIn [`Regula.Contract, `Regula.Decision] imported
    | none, _ => false
  else
    match AcornModuleInventory.moduleTier? ownerPkg? owner with
    | none => false
    | some ownerTier =>
      let pureExecOk :=
        if ownerTier == .contractsExec || ownerTier == .primitivesExec then
          !quarantined owner && !nativeBootstrap owner &&
            !quarantined imported && !nativeBootstrap imported &&
            !AcornArtifacts.nameIsPrefixOf `Std imported &&
            !isProofOnlyModule imported &&
            !isCandidateOwner importedPkg? imported
        else true
      if !pureExecOk then false
      else
        match AcornModuleInventory.moduleTier? importedPkg? imported with
        | some importedTier =>
          if importedTier == .candidateExec then
            !isCandidateEntry imported &&
              (isCandidateEntry owner || ownerTier == .candidateExec ||
                ownerTier == .baselineVerif || ownerTier == .tooling ||
                (AcornArtifacts.nameEq owner `Entry.WireAgent && isAgentV2Module imported))
          else if ownerTier == .candidateExec && importedTier == .baselineExec &&
              isRootPkg? importedPkg? then
            learned imported || nameIn worldOwners.toList imported ||
              (isCandidateEntry owner &&
                (AcornArtifacts.nameEq imported `Entry.Forever ||
                  AcornArtifacts.nameEq imported `Acorn.Host.Forever))
          else
            tierImportAllowed ownerTier importedTier
        | none =>
          if ownerTier.isExecuting then
            !isPureTier ownerTier &&
              execPackageImportAllowed importedPkg? imported
          else
            true

def reject {α : Type} (owner : Name) (reason : String) : IO α :=
  throw (IO.userError s!"Lean boundary {owner}: {reason}")

def allowedAttributes : Array Name :=
  #[`simp, `inline, `noinline, `reducible, `irreducible, `expose, `no_expose]

def allowedOptions : Array Name := #[`maxRecDepth, `maxHeartbeats, `exponentiation.threshold]

def processOwners : Array Name := #[`Acorn.Host.Checkpoint.IO, `Acorn.Host.Control,
  `Acorn.Host.Viewer.RunDirectory, `Acorn.Host.Viewer.ProcessOwner,
  `Acorn.Host.Telemetry.NativeResources, `Acorn.Host.Microduck.Transport, `NativeApp.Viewer]

def viewerTelemetryOwner (owner : Name) : Bool :=
  AcornArtifacts.nameIsPrefixOf `Acorn.Host.Viewer owner ||
    AcornArtifacts.nameIsPrefixOf `Acorn.Host.Telemetry owner

def viewerTelemetryFsPrefixes : List Name := [
  `IO.FS,
  `IO.Prim,
  `IO.setAccessRights
]

def viewerTelemetryExplicitFsPrefixes : List Name := [
  `IO.FS,
  `IO.Prim.FS,
  `IO.Prim.Handle,
  `IO.setAccessRights,
  `IO.Prim.setAccessRights
]

def viewerTelemetryAllowedFsNames : List Name := [
  `IO.FS.Stream,
  `IO.FS.Stream.read,
  `IO.FS.Stream.putStr,
  `IO.FS.Stream.flush,
  `IO.FS.Stream.ofHandle,
  `IO.FS.Handle,
  `IO.FS.Handle.read,
  `IO.FS.Metadata,
  `IO.FS.Metadata.type
]

def viewerProcessOwnerExtraFsNames : List Name := [
  `IO.FS.Handle.write,
  `IO.FS.Handle.flush,
  `IO.FS.Handle.putStr,
  `IO.FS.Handle.putStrLn,
  `IO.FS.Handle.truncate
]

def viewerProcessOwnerAllowedFsNames : List Name :=
  viewerTelemetryAllowedFsNames ++ viewerProcessOwnerExtraFsNames

def viewerTelemetryFsAllowed (owner dependency : Name) : Bool :=
  if AcornArtifacts.nameEq owner `Acorn.Host.Viewer.RunDirectory then
    true
  else if hasPrefixIn viewerTelemetryFsPrefixes dependency then
    if AcornArtifacts.nameEq owner `Acorn.Host.Viewer.ProcessOwner then
      nameIn viewerProcessOwnerAllowedFsNames dependency
    else
      nameIn viewerTelemetryAllowedFsNames dependency
  else
    true

def capabilityAllowed (owner dependencyOwner dependency : Name) : Bool :=
  if wireSandboxOwner owner then
    wireCapabilityAllowed dependencyOwner dependency
  else if wireForeverOwner owner then
    wireForeverCapabilityAllowed dependencyOwner dependency
  else if learned owner || worldIndependent owner || isCandidateModule owner then
    pureCapabilityAllowed dependencyOwner dependency
  else if AcornArtifacts.nameEq owner `Acorn.Host.Viewer.ProcessOwner &&
      AcornArtifacts.nameIsPrefixOf `IO.Process.Child.kill dependency then false
  else if AcornArtifacts.nameIsPrefixOf `IO.Process dependency then nameIn processOwners.toList owner
  else if viewerTelemetryOwner owner then
    viewerTelemetryFsAllowed owner dependency
  else true

def capabilityAllowedFor (ownerPkg? : Option Name)
    (owner dependencyOwner dependency : Name) : Bool :=
  match AcornModuleInventory.moduleTier? ownerPkg? owner with
  | some tier =>
    if isPureTier tier then
      pureCapabilityAllowed dependencyOwner dependency
    else
      capabilityAllowed owner dependencyOwner dependency
  | none =>
    capabilityAllowed owner dependencyOwner dependency

def forbiddenWords : Array String := #["unsafe", "partial", "meta", "axiom", "sorry", "admit",
  "native_decide", "run_tac", "run_elab", "by_elab", "extern", "implemented_by", "csimp",
  "simproc", "builtin_simproc", "elab", "macro", "initialize", "builtin_initialize", "_unsafe_rec"]

def isProofOwnerFor (ownerPkg? : Option Name) (owner : Name) : Bool :=
  match AcornModuleInventory.moduleTier? ownerPkg? owner with
  | some tier => tier.isVerification || archiveOwner owner
  | none => proofOwner owner || archiveOwner owner

def forbiddenAtom (owner : Name) (word : String) : Bool :=
  forbiddenWords.toList.contains word ||
    (!proofOwner owner && !archiveOwner owner && word == "noncomputable")

def forbiddenAtomFor (ownerPkg? : Option Name) (owner : Name) (word : String) : Bool :=
  forbiddenWords.toList.contains word ||
    (!isProofOwnerFor ownerPkg? owner && word == "noncomputable")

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

def maxPrimitivesModuleLines : Nat := 1500

def countLinesChars (acc : Nat) (hasTail : Bool) : List Char → Nat
  | [] => if hasTail then acc + 1 else acc
  | '\n' :: rest => countLinesChars (acc + 1) false rest
  | _ :: rest => countLinesChars acc true rest

def sourceLineCount (source : String) : Nat :=
  countLinesChars 0 false source.toList

def admitPrimitivesModuleLines (source : String) : Except String Unit :=
  let count := sourceLineCount source
  if count ≤ maxPrimitivesModuleLines then
    .ok ()
  else
    .error s!"primitives module exceeds {maxPrimitivesModuleLines}-line cap ({count} lines)"

def admitPrimitivesModuleName (mod : Name) : Except String Unit :=
  if AcornArtifacts.nameEq mod `AcornPrimitives then
    .error "root module AcornPrimitives is forbidden in primitives package"
  else if AcornArtifacts.nameIsPrefixOf `AcornPrimitives mod then
    .ok ()
  else
    .error s!"primitives package module must live under AcornPrimitives.*: {mod}"

def admitPrimitivesSection (command : Syntax) : Except String Unit :=
  match command with
  | .node _ kind args =>
    if !AcornArtifacts.nameEq kind ``Parser.Command.section then
      .ok ()
    else
      match args.toList with
      | [header, _, _] =>
        match header with
        | .node _ headerKind headerArgs =>
          if !AcornArtifacts.nameEq headerKind ``Parser.Command.sectionHeader then
            .error s!"unexpected section header syntax {headerKind}"
          else
            match headerArgs.toList with
            | [exposeOpt, _, _, _] =>
              if isEmptyOptNode exposeOpt then
                .ok ()
              else
                .error "blanket @[expose] section is forbidden in primitives package"
            | _ => .error "malformed section header syntax"
        | _ => .error "malformed section header syntax"
      | _ => .error "malformed section syntax"
  | _ => .ok ()

structure AuditedModule where
  name : Name
  pkgName? : Option Name
  pkgDir : System.FilePath
  deriving Inhabited

private def forbiddenWordSet : Std.HashSet String :=
  forbiddenWords.foldl (fun acc w => acc.insert w)
    (Std.HashSet.emptyWithCapacity forbiddenWords.size)

private def isAllowedCommandKindFast (kind : Name) : Bool :=
  kind == ``Parser.Command.declaration || kind == ``Parser.Command.namespace ||
    kind == ``Parser.Command.end || kind == ``Parser.Command.section ||
    kind == ``Parser.Command.open || kind == ``Parser.Command.variable ||
    kind == ``Parser.Command.moduleDoc || kind == ``Parser.Command.eoi

private def hasForbiddenComponent : Name → Bool
  | .anonymous => false
  | .str p s => (s != "admit" && forbiddenWordSet.contains s) || hasForbiddenComponent p
  | .num p _ => hasForbiddenComponent p

private partial def inspectSyntaxFast (forbidNoncomputable : Bool) (owner : Name)
    (nodeSyntax : Syntax) : IO Unit := do
  let kind := nodeSyntax.getKind
  if kind == ``Parser.Command.docComment || kind == ``Parser.Command.moduleDoc ||
      kind == `str || kind == `char then return
  match nodeSyntax with
  | .atom _ word =>
    if forbiddenWordSet.contains word || (forbidNoncomputable && word == "noncomputable") then
      reject owner s!"forbidden syntax capability {word}"
  | .ident _ _ name _ =>
    if hasForbiddenComponent name then
      reject owner s!"forbidden syntax identifier {name}"
  | .node _ kind children =>
    if kind == ``Parser.Term.attrInstance then
      match admitAttributeInstance nodeSyntax with
      | .ok () => pure ()
      | .error reason => reject owner reason
    for child in children do inspectSyntaxFast forbidNoncomputable owner child
  | .missing => reject owner "missing syntax node"

partial def inspectSyntaxFor (ownerPkg? : Option Name) (owner : Name) (nodeSyntax : Syntax) :
    IO Unit :=
  inspectSyntaxFast (!isProofOwnerFor ownerPkg? owner) owner nodeSyntax

def inspectSyntax (owner : Name) (nodeSyntax : Syntax) : IO Unit :=
  inspectSyntaxFor none owner nodeSyntax

private partial def inspectCommandFast (isProof isPrimitives forbidNoncomputable : Bool)
    (owner : Name) (command : Syntax) : IO Unit := do
  let kind := command.getKind
  if kind == ``Parser.Command.in then
    unless command.getArgs.size == 3 do reject owner "unexpected scoped-command shape"
    inspectCommandFast isProof isPrimitives forbidNoncomputable owner command[0]
    inspectCommandFast isProof isPrimitives forbidNoncomputable owner command[2]
  else if kind == ``Parser.Command.mutual then
    unless command.getArgs.size == 3 do reject owner "unexpected mutual-command shape"
    for declaration in command[1].getArgs do
      inspectCommandFast isProof isPrimitives forbidNoncomputable owner declaration
  else if kind == ``Parser.Command.set_option then
    let option := command[1].getId
    unless allowedOptions.contains option || (isProof && option == `linter.hashCommand) do
      reject owner s!"unreviewed option {option}"
  else if isProof && kind == `Lean.guardMsgsCmd then
    let some nested := command.getArgs.back?
      | reject owner "empty message guard"
    unless nested.getKind == ``Parser.Command.printAxioms ||
        nested.getKind == ``Parser.Command.declaration do
      reject owner "message guards may only inspect axioms or compiler-refusal declarations"
    inspectCommandFast isProof isPrimitives forbidNoncomputable owner nested
    inspectSyntaxFast forbidNoncomputable owner command
  else if isProof && kind == ``Parser.Command.printAxioms then
    inspectSyntaxFast forbidNoncomputable owner command
  else if isAllowedCommandKindFast kind then
    if isPrimitives then
      match admitPrimitivesSection command with
      | .ok () => pure ()
      | .error reason => reject owner reason
    inspectSyntaxFast forbidNoncomputable owner command
  else reject owner s!"unreviewed command {kind}"

partial def inspectCommandFor (ownerPkg? : Option Name) (owner : Name) (command : Syntax) :
    IO Unit :=
  let isProofOwner := isProofOwnerFor ownerPkg? owner
  let isProof := isProofOwner && !archiveOwner owner
  let isPrimitives := AcornModuleInventory.moduleTier? ownerPkg? owner == some .primitivesExec
  inspectCommandFast isProof isPrimitives (!isProofOwner) owner command

def inspectCommand (owner : Name) (command : Syntax) : IO Unit :=
  inspectCommandFor none owner command

private def runParallelOrdered {α β : Type} [Inhabited β] (items : Array α)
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
    let mut out : Array β := Array.replicate items.size default
    for task in tasks do
      match task.get with
      | .error taskErr =>
        if bestErr?.isNone then
          bestErr? := some (items.size, taskErr)
      | .ok (.error (idx, err)) =>
        match bestErr? with
        | none => bestErr? := some (idx, err)
        | some (bestIdx, _) =>
          if idx < bestIdx then
            bestErr? := some (idx, err)
      | .ok (.ok pairs) =>
        for (idx, val) in pairs do
          out := out.setIfInBounds idx val
    if let some (_, err) := bestErr? then
      throw err
    return out

def checkOrigin (root : System.FilePath) (name : Name) : IO Unit := do
  try
    discard (AcornArtifacts.verifyOriginAllArtifacts root name)
  catch error =>
    reject name s!"artifact origin verification failed under {root}: {error}"

def inspectModuleHeaderAt (pkgDir : System.FilePath) (owner : Name) (isTooling : Bool) :
    IO Unit := do
  let path : System.FilePath := pkgDir / (owner.toString.replace "." "/" ++ ".lean")
  let source ← IO.FS.readFile path
  let context := Parser.mkInputContext source path.toString
  let (header, _, initialMessages) ← Parser.parseHeader context
  if initialMessages.hasErrors then reject owner "header parse failed"
  let rawImports := (Elab.headerToImports header (includeInit := false)).toList
  match admitModuleHeader owner (Elab.HeaderSyntax.isModule header) rawImports isTooling with
  | .ok () => pure ()
  | .error reason => reject owner reason

def inspectModuleHeader (owner : Name) (isTooling : Bool) : IO Unit :=
  inspectModuleHeaderAt "." owner isTooling

def inspectModuleHeaders (modules : Array Name)
    (isTooling : Name → Bool := AcornModuleInventory.isToolingModule) : IO Unit := do
  discard <| runParallelOrdered modules 8 fun mod =>
    inspectModuleHeader mod (isTooling mod)

private def hasCommentBytesAux (bs : ByteArray) (stop : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | fuel + 1, i =>
    if _h1 : i + 1 < stop then
      if h2 : i + 1 < bs.size then
        let b := bs[i]'(Nat.lt_of_succ_lt h2)
        if (b == '-'.toUInt8 || b == '/'.toUInt8) && bs[i + 1] == '-'.toUInt8 then
          true
        else
          hasCommentBytesAux bs stop fuel (i + 1)
      else
        false
    else
      false

def hasCommentInSubstring (sub : Substring.Raw) : Bool :=
  let bs := sub.str.toByteArray
  let start := sub.startPos.byteIdx
  let stop := min sub.stopPos.byteIdx bs.size
  hasCommentBytesAux bs stop (stop - start) start

def hasCommentInTrivia (text : String) : Bool :=
  hasCommentInSubstring text.toRawSubstring

def sourceInfoHasComment : SourceInfo → Bool
  | .original leading _ trailing _ =>
    hasCommentInSubstring leading || hasCommentInSubstring trailing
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

private def inspectFileNoCommentsBuffered (parserEnv : Environment) (owner : Name) :
    IO (Array String × Option IO.Error) := do
  try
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
        let mut errs : Array String := #[]
        for message in log.toList do errs := errs.push (← message.toString)
        let msg :=
          s!"Lean boundary {owner}: deferred host-app source " ++
            "does not parse under the trusted parser"
        return (errs, some (IO.userError msg))
      if syntaxHasComment command then
        reject owner "comment is forbidden in deferred host-app source"
      if command.isOfKind ``Parser.Command.eoi then break
      unless state.pos < next.pos do reject owner "parser made no progress"
      state := next
      messages := log
    return (#[], none)
  catch err =>
    return (#[], some err)

def inspectFileNoComments (parserEnv : Environment) (owner : Name) : IO Unit := do
  let (errs, err?) ← inspectFileNoCommentsBuffered parserEnv owner
  for msg in errs do IO.eprintln msg
  if let some err := err? then throw err

private structure SourceInspectOutcome where
  sysrootImports : Array Name := #[]
  stderrLines : Array String := #[]
  error? : Option IO.Error := none
  deriving Inhabited

private def inspectSourceAtCore (parserEnv : Environment)
    (admitted : AcornArtifacts.AdmittedClosure)
    (pkgOf : NameMap (Option Name)) (mod : AuditedModule) : IO SourceInspectOutcome := do
  let owner := mod.name
  let ownerPkg? := mod.pkgName?
  let deferred := AcornModuleInventory.isDeferredHostAppModule owner
  let archived := archiveOwner owner
  let isProofOwner := isProofOwnerFor ownerPkg? owner
  let isProof := isProofOwner && !archived
  let isPrimitives := AcornModuleInventory.moduleTier? ownerPkg? owner == some .primitivesExec
  let mut sysrootImports : Array Name := #[]
  try
    let path : System.FilePath := mod.pkgDir / (owner.toString.replace "." "/" ++ ".lean")
    let source ← IO.FS.readFile path
    if isPrimitives then
      match admitPrimitivesModuleName owner with
      | .ok () => pure ()
      | .error reason => reject owner reason
      match admitPrimitivesModuleLines source with
      | .ok () => pure ()
      | .error reason => reject owner reason
    let context := Parser.mkInputContext source path.toString
    let (header, initial, initialMessages) ← Parser.parseHeader context
    if initialMessages.hasErrors then reject owner "header parse failed"
    if archived then inspectArchiveNoComments owner header.raw
    if deferred && syntaxHasComment header.raw then
      reject owner "comment is forbidden in deferred host-app source"
    let rawImports := (Elab.headerToImports header (includeInit := false)).toList
    match admitModuleHeader owner (Elab.HeaderSyntax.isModule header) rawImports false with
    | .ok () => pure ()
    | .error reason => reject owner reason
    for imported in Elab.headerToImports header do
      let impPkg? := pkgOf.getD imported.module none
      unless importAllowedFor ownerPkg? owner impPkg? imported.module do
        reject owner s!"unreviewed import {imported.module}"
      if !isProofOwner && (`Std).isPrefixOf imported.module &&
          !(#[`Std.Data.TreeMap.Lemmas, `Std.Sync.Mutex].contains imported.module) &&
          !(owner == `Acorn.Host.Viewer.HttpServer && imported.module == `Std.Http.Server) &&
          !(owner == `Acorn.Host.Telemetry.NativeContext &&
            imported.module == `Std.Time.DateTime.Timestamp) then
        reject owner s!"unreviewed direct standard import {imported.module}"
      if (`Init).isPrefixOf imported.module || (`Std).isPrefixOf imported.module then
        unless admitted.coreArtifacts.contains imported.module do
          reject owner s!"standard import {imported.module} is absent from admitted sysroot"
        sysrootImports := sysrootImports.push imported.module
      if governed imported.module && !pkgOf.contains imported.module then
        reject owner s!"import has no admitted regular source: {imported.module}"
    let mut state := initial
    let mut messages := initialMessages
    repeat
      let (command, next, log) :=
        Parser.parseCommand context { env := parserEnv, options := {} } state messages
      if log.hasErrors then
        let mut errs : Array String := #[]
        for message in log.toList do errs := errs.push (← message.toString)
        return {
          sysrootImports
          stderrLines := errs
          error? := some (IO.userError
            s!"Lean boundary {owner}: source does not parse under the trusted parser")
        }
      if archived then inspectArchiveNoComments owner command
      if deferred && syntaxHasComment command then
        reject owner "comment is forbidden in deferred host-app source"
      inspectCommandFast isProof isPrimitives (!isProofOwner) owner command
      if command.isOfKind ``Parser.Command.eoi then break
      unless state.pos < next.pos do reject owner "parser made no progress"
      state := next
      messages := log
    return { sysrootImports }
  catch err =>
    return { sysrootImports, error? := some err }

def inspectSourceAt (parserEnv : Environment) (admitted : AcornArtifacts.AdmittedClosure)
    (pkgOf : NameMap (Option Name)) (mod : AuditedModule) : IO Unit := do
  let outcome ← inspectSourceAtCore parserEnv admitted pkgOf mod
  for imp in outcome.sysrootImports do
    checkOrigin admitted.ctx.sysrootLib imp
  for line in outcome.stderrLines do IO.eprintln line
  if let some err := outcome.error? then throw err

def inspectSource (parserEnv : Environment) (admitted : AcornArtifacts.AdmittedClosure)
    (owners : Array Name) (owner : Name) : IO Unit := do
  let pkgOf := owners.foldl (fun acc m => acc.insert m none) ({} : NameMap (Option Name))
  inspectSourceAt parserEnv admitted pkgOf { name := owner, pkgName? := none, pkgDir := "." }

def discoverLocalWorkspaceModules (ctx : AcornArtifacts.GuardContext) (rootTracked : Array Name) :
    IO (Array AuditedModule × Array AuditedModule × Array AuditedModule × Array AuditedModule) := do
  let declaredLocalDirs := (ctx.deps.filter (·.isLocalWorkspace)).toList.map (·.dirName)
  if let some pkgsMeta ← AcornArtifacts.symlinkMetadata? "../packages" then
    unless pkgsMeta.type == .dir do
      throw (IO.userError "Lean boundary: non-directory local workspace root ../packages")
    let realRoot ← IO.FS.realPath ".."
    let realPackages ← IO.FS.realPath "../packages"
    unless realPackages == realRoot / "packages" do
      throw (IO.userError "Lean boundary: ../packages resolves outside repository")
    for wp in AcornModuleInventory.localWorkspacePackages do
      let wpDir : System.FilePath := wp.relFromLean
      if let some wpMeta ← AcornArtifacts.symlinkMetadata? wpDir then
        unless wpMeta.type == .dir do
          throw (IO.userError s!"Lean boundary: non-directory local package {wpDir}")
        let realWp ← IO.FS.realPath wpDir
        unless realWp == realPackages / wp.dirName do
          throw (IO.userError s!"Lean boundary: local package {wpDir} resolves outside {realPackages}")
        if (← AcornArtifacts.symlinkMetadata? (wpDir / ".git")).isSome then
          throw (IO.userError s!"Lean boundary: local package {wpDir} must not contain nested .git")
        unless declaredLocalDirs.contains wp.dirName do
          throw (IO.userError
            (s!"Lean boundary: local package packages/{wp.dirName} " ++
              "is absent from lake-manifest.json"))
  let mut localDeps :
      Array (AcornArtifacts.LockedDep × AcornModuleInventory.WorkspacePackage) := #[]
  for dep in ctx.deps do
    if dep.isLocalWorkspace then
      let some wp := AcornModuleInventory.localWorkspacePackageByDir? dep.dirName
        | throw (IO.userError s!"Lean boundary: unlisted local workspace package {dep.dirName}")
      localDeps := localDeps.push (dep, wp)
  let pkgTasks ← localDeps.mapM fun (dep, wp) =>
    IO.asTask (prio := .dedicated) do
      let pkgMods ← AcornModuleInventory.localPackageModules wp true
      return (dep, wp, pkgMods)
  let pkgResults := pkgTasks.map Task.get
  let rootTrackedSet : NameSet := rootTracked.foldl (fun acc m => acc.insert m) {}
  let mut localExec : Array AuditedModule := #[]
  let mut localVerif : Array AuditedModule := #[]
  let mut localRegistry : Array AuditedModule := #[]
  let mut localAll : Array AuditedModule := #[]
  let mut seen : NameSet := {}
  for res in pkgResults do
    let (dep, wp, pkgMods) ← match res with
      | .ok v => pure v
      | .error e => throw e
    for mod in pkgMods do
      if rootTrackedSet.contains mod || seen.contains mod then
        reject mod s!"local workspace module collides across packages ({dep.dirName})"
      if AcornModuleInventory.isToolingModule mod || archiveOwner mod then
        reject mod s!"unsupported tooling or archive module in {dep.dirName}"
      seen := seen.insert mod
      let entry : AuditedModule := { name := mod, pkgName? := some dep.name, pkgDir := dep.pkgDir }
      localAll := localAll.push entry
      if wp.tier.isExecuting then
        if wp.tier == .primitivesExec then
          match admitPrimitivesModuleName mod with
          | .ok () => pure ()
          | .error reason => reject mod reason
        if registry mod then
          localRegistry := localRegistry.push entry
        else
          unless governed mod && !proofOwner mod do
            reject mod s!"non-executing module in local executing package {dep.dirName}"
          if (wp.tier == .contractsExec || wp.tier == .primitivesExec) &&
              (quarantined mod || nativeBootstrap mod) then
            reject mod s!"quarantined or bootstrap module forbidden in pure package {dep.dirName}"
          localExec := localExec.push entry
      else if wp.tier.isVerification then
        unless proofOwner mod do
          reject mod s!"non-verification module in local verification package {dep.dirName}"
        localVerif := localVerif.push entry
      else
        reject mod s!"unsupported package tier for {dep.dirName}"
  return (localExec, localVerif, localRegistry, localAll)

private def parserModulesFor (proofs : Bool) : Array Name :=
  if proofs then #[`Mathlib.Tactic.FieldSimp,
    `Mathlib.Tactic.FinCases, `Mathlib.Tactic.Linarith, `Mathlib.Tactic.LinearCombination,
    `Mathlib.Tactic.NormNum, `Mathlib.Tactic.Positivity, `Mathlib.Tactic.Ring,
    `Mathlib.Tactic.SplitIfs, `Mathlib.Tactic.Convert, `Mathlib.Order.Filter.Defs,
    `Mathlib.Topology.Algebra.InfiniteSum.Defs, `Mathlib.Analysis.Normed.Group.Defs,
    `Aesop.Frontend.Tactic] else #[`Lean]

private def loadParserEnv (ctx : AcornArtifacts.GuardContext) (proofs : Bool)
    (preAdmitted? : Option AcornArtifacts.AdmittedClosure := none) :
    IO (AcornArtifacts.AdmittedClosure × Environment) := do
  let parserModules := parserModulesFor proofs
  let admitted ← match preAdmitted? with
    | some pre =>
      for pm in parserModules do
        unless pre.verified.contains pm || pre.coreArtifacts.contains pm do
          throw (IO.userError s!"required module {pm} is absent from admitted build artifacts")
      pure pre
    | none =>
      AcornArtifacts.admitBuildClosure ctx parserModules
        (requireModule := fun _ => false) (includeDeps := proofs)
  let parserEnv ← AcornArtifacts.importAdmitted admitted
    (parserModules.map fun name => { module := name }) {}
    (leakEnv := true) (loadExts := true) (checkLakeOutputs := proofs)
  return (admitted, parserEnv)

private def sourcesWithParserEnv (admitted : AcornArtifacts.AdmittedClosure)
    (parserEnv : Environment) (allModules : Array Name)
    (owners : Array AuditedModule) (pkgOf : NameMap (Option Name))
    (proofs : Bool := false) : IO Unit := do
  let sized : Array (Nat × Nat) ← owners.mapIdxM fun idx mod => do
    let path : System.FilePath := mod.pkgDir / (mod.name.toString.replace "." "/" ++ ".lean")
    let sz ← try
      pure (← path.metadata).byteSize.toNat
    catch _ =>
      pure 0
    return (idx, sz)
  let orderedIdxs := (sized.qsort fun a b => a.2 > b.2).map Prod.fst
  let scheduledOutcomes ← runParallelOrdered orderedIdxs 12 fun origIdx =>
    inspectSourceAtCore parserEnv admitted pkgOf owners[origIdx]!
  let mut outcomes : Array SourceInspectOutcome := Array.replicate owners.size default
  for k in [:orderedIdxs.size] do
    outcomes := outcomes.setIfInBounds orderedIdxs[k]! scheduledOutcomes[k]!
  let mut checkedOrigins : NameSet := {}
  for i in [:owners.size] do
    let outcome := outcomes[i]!
    for imp in outcome.sysrootImports do
      if !checkedOrigins.contains imp then
        checkOrigin admitted.ctx.sysrootLib imp
        checkedOrigins := checkedOrigins.insert imp
    for line in outcome.stderrLines do IO.eprintln line
    if let some err := outcome.error? then throw err
  if !proofs then
    let toolMods := allModules.filter AcornModuleInventory.isHostAppToolingModule
    let toolOutcomes ← runParallelOrdered toolMods 4 fun toolMod =>
      inspectFileNoCommentsBuffered parserEnv toolMod
    for (errs, err?) in toolOutcomes do
      for msg in errs do IO.eprintln msg
      if let some err := err? then throw err

private def sourcesWithAdmitted (ctx : AcornArtifacts.GuardContext) (allModules : Array Name)
    (owners : Array AuditedModule) (pkgOf : NameMap (Option Name))
    (proofs : Bool := false) (preAdmitted? : Option AcornArtifacts.AdmittedClosure := none) :
    IO Unit := do
  let (admitted, parserEnv) ← loadParserEnv ctx proofs preAdmitted?
  sourcesWithParserEnv admitted parserEnv allModules owners pkgOf proofs

def sourcesWith (ctx : AcornArtifacts.GuardContext) (allModules : Array Name)
    (owners : Array AuditedModule) (pkgOf : NameMap (Option Name))
    (proofs : Bool := false) : IO Unit :=
  sourcesWithAdmitted ctx allModules owners pkgOf proofs none

def sources (owners : Array Name) (proofs : Bool := false) : IO Unit := do
  let allModules ← AcornModuleInventory.allTrackedModules
  let ctx ← AcornArtifacts.newGuardContext allModules true (some "acorn")
  let projectAdmitted := (allModules.filter (!AcornModuleInventory.isArchiveModule ·)).filter
    (!AcornModuleInventory.isToolingModule ·)
  let pkgOf := projectAdmitted.foldl (fun acc m => acc.insert m none) ({} : NameMap (Option Name))
  let audited := owners.map fun m => { name := m, pkgName? := none, pkgDir := "." : AuditedModule }
  sourcesWith ctx allModules audited pkgOf proofs

def declarationOwner (env : Environment) (name : Name) : IO Name := do
  let some index := env.constants.map₁.findConstModIdxCached? name
    | throw (IO.userError s!"Lean boundary: declaration {name} has no owning module")
  let some imported := env.header.modules[index]?
    | throw (IO.userError s!"Lean boundary: declaration {name} has an invalid owning module")
  return imported.module

def artifactImportsWith (admitted : AcornArtifacts.AdmittedClosure) (env : Environment)
    (ownerPkgs : NameMap (Option Name)) : IO (NameMap (Array Name)) := do
  unless env.header.modules.size == env.header.moduleData.size do
    reject Name.anonymous "module inventory and metadata differ"
  let mut imports : NameMap (Array Name) := {}
  for index in [:env.header.modules.size] do
    let name := env.header.modules[index]!.module
    if (`Init).isPrefixOf name || (`Std).isPrefixOf name then
      unless admitted.coreArtifacts.contains name do
        reject name "standard artifact import is absent from admitted sysroot"
    else if let some expectedPkg? := ownerPkgs.find? name then
      match admitted.verified.find? name with
      | some info =>
        unless info.pkgName? == expectedPkg? && !isProofOnlyModule name &&
            execPackageImportAllowed info.pkgName? name do
          reject name "governed artifact has unexpected package ownership"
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
      reject name
        ("artifact import is outside admitted sources, locked executing packages, " ++
          "and the pinned Init/Std library")
    let some data := env.header.moduleData[index]?
      | reject name "missing module metadata"
    imports := imports.insert name (data.imports.map (·.module))
  return imports

def artifactImports (admitted : AcornArtifacts.AdmittedClosure) (env : Environment)
    (owners : Array Name) : IO (NameMap (Array Name)) :=
  let ownerPkgs := owners.foldl (fun acc m => acc.insert m none) ({} : NameMap (Option Name))
  artifactImportsWith admitted env ownerPkgs

def checkImportsWith (pkgOf : NameMap (Option Name)) (imports : NameMap (Array Name))
    (owner : Name) : IO NameSet := do
  let ownerPkg? := pkgOf.getD owner none
  let mut pending := #[owner]
  let mut seen : NameSet := {}
  while !pending.isEmpty do
    let some name := pending.back? | reject owner "lost import closure work item"
    pending := pending.pop
    if seen.contains name then continue
    seen := seen.insert name
    unless name == owner || importAllowedFor ownerPkg? owner (pkgOf.getD name none) name do
      reject owner s!"transitive import crosses the boundary: {name}"
    let some dependencies := imports.find? name | reject owner s!"missing import metadata {name}"
    pending := pending ++ dependencies
  return seen

def checkImports (imports : NameMap (Array Name)) (owner : Name) : IO NameSet :=
  checkImportsWith {} imports owner

private def inspectOneDecl (pkgOf : NameMap (Option Name)) (env : Environment)
    (selected wireClosure : NameSet) (name : Name) (info : ConstantInfo) : IO Unit := do
  let owner ← declarationOwner env name
  let inSelected := selected.contains owner
  let inWireClosure := wireClosure.contains owner
  if !inSelected && !inWireClosure then return
  let ownerPkg? := pkgOf.getD owner none
  for dependency in info.getUsedConstantsAsSet do
    let dependencyOwner ← declarationOwner env dependency
    if inSelected then
      unless capabilityAllowedFor ownerPkg? owner dependencyOwner dependency do
        reject owner
          s!"{name} uses unowned native capability {dependency} (owned by {dependencyOwner})"
      unless dependencyOwner == owner ||
          importAllowedFor ownerPkg? owner (pkgOf.getD dependencyOwner none) dependencyOwner do
        reject owner s!"{name} references {dependency} owned by {dependencyOwner}"
    if inWireClosure then
      unless wireClosureCapabilityAllowed owner dependencyOwner dependency do
        reject owner
          (s!"{name} in wire sandbox closure uses forbidden capability " ++
            s!"{dependency} (owned by {dependencyOwner})")

def inspectDeclarationsWith (pkgOf : NameMap (Option Name)) (env : Environment)
    (owners : Array Name) (wireClosure : NameSet := {}) : IO Unit := do
  let selected := owners.foldl (fun selected owner => selected.insert owner) ({} : NameSet)
  let needsCore := owners.any (fun m => (`Init).isPrefixOf m || (`Std).isPrefixOf m) ||
    wireClosure.any (fun m => (`Init).isPrefixOf m || (`Std).isPrefixOf m)
  let singleLastOwner? : Option Nat :=
    if !needsCore && wireClosure.isEmpty && owners.size == 1 &&
        env.header.modules.size > 0 then
      let lastIdx := env.header.modules.size - 1
      if env.header.modules[lastIdx]!.module == owners[0]! then some lastIdx else none
    else none
  let modIdxs : Array Nat := match singleLastOwner? with
    | some idx => #[idx]
    | none => Id.run do
      let mut idxs : Array Nat := #[]
      for i in [:env.header.modules.size] do
        let m := env.header.modules[i]!.module
        if needsCore || (!(`Init).isPrefixOf m && !(`Std).isPrefixOf m) then
          idxs := idxs.push i
      return idxs
  discard <| runParallelOrdered modIdxs 8 fun idx => do
    let some data := env.header.moduleData[idx]? | return
    for name in data.constNames do
      if let some info := env.find? name then
        inspectOneDecl pkgOf env selected wireClosure name info

def inspectDeclarations (env : Environment) (owners : Array Name)
    (wireClosure : NameSet := {}) : IO Unit :=
  inspectDeclarationsWith {} env owners wireClosure

def flushOLeanCache (library : System.FilePath) : IO Unit :=
  AcornArtifacts.flushOLeanCache library

private unsafe def compiledWithReturning (ctx : AcornArtifacts.GuardContext)
    (owners : Array AuditedModule) (basePkgOf : NameMap (Option Name)) :
    IO AcornArtifacts.AdmittedClosure := do
  let ownerNames := owners.map (·.name)
  let ownerPkgs := owners.foldl
    (fun acc m => acc.insert m.name m.pkgName?) ({} : NameMap (Option Name))
  let admitted ← AcornArtifacts.admitBuildClosure ctx ownerNames
    (requireModule := fun _ => true) (includeDeps := true) (includeExternalDeps := false)
  let pkgOf := admitted.verified.foldl
    (fun acc mod info => acc.insert mod info.pkgName?) basePkgOf
  let inspect (env : Environment) (selected : Array Name) : IO Unit := do
    let imports ← artifactImportsWith admitted env ownerPkgs
    let mut wireClosure : NameSet := {}
    for owner in selected do
      unless (env.getModuleIdx? owner).isSome do
        reject owner "compiled module did not enter the environment"
      let closure ← checkImportsWith pkgOf imports owner
      if wireSandboxOwner owner then
        for mod in closure do
          if !AcornArtifacts.nameIsPrefixOf `Init mod then
            wireClosure := wireClosure.insert mod
    inspectDeclarationsWith pkgOf env selected wireClosure
  let rootOwnerNames := (owners.filter (·.pkgName?.isNone)).map (·.name)
  let exeSet : NameSet := AcornOwnership.executables.foldl (fun acc e => acc.insert e.2) {}
  let (entries, shared) := ownerNames.partition exeSet.contains
  let mut entryDepSeen : NameSet := {}
  let mut entryDeps : Array Import := #[]
  for entryOwner in entries do
    let imps ← AcornArtifacts.readVerifiedImports admitted entryOwner
    for imp in imps do
      if !exeSet.contains imp.module && !entryDepSeen.contains imp.module then
        entryDepSeen := entryDepSeen.insert imp.module
        entryDeps := entryDeps.push { module := imp.module, importAll := true }
  let arts := admitted.importArtifactsMap
  let origSearchPath ← searchPathRef.get
  let verifiedCache ← IO.mkRef ({} : NameSet)
  withImporting do
    let (commonState, entryStates) ← try
      searchPathRef.set []
      let (_, entryBase) ← (importModulesCore entryDeps (arts := arts)).run
      let sharedImports := shared.map fun owner => { module := owner, importAll := true : Import }
      let (_, commonState) ← (importModulesCore sharedImports (arts := arts)).run entryBase
      let mut entryStates : Array (Name × ImportState) := Array.mkEmpty entries.size
      for owner in ownerNames do
        if exeSet.contains owner then
          let imps := #[{ module := owner, importAll := true : Import }]
          let (_, state) ← (importModulesCore imps (arts := arts)).run entryBase
          entryStates := entryStates.push (owner, state)
      pure (commonState, entryStates)
    finally
      searchPathRef.set origSearchPath
    let sharedImports := shared.map fun owner => { module := owner, importAll := true : Import }
    let common ← finalizeImport commonState sharedImports {} (leakEnv := true) (loadExts := false)
    AcornArtifacts.verifyLoadedEnvAll admitted shared common true (fun _ => false)
      (some verifiedCache)
    let verifiedSnap ← verifiedCache.get
    let included := ownerNames.filter fun owner => (common.getModuleIdx? owner).isSome
    let includedSet : NameSet := included.foldl (fun acc m => acc.insert m) {}
    let missingEntries := entryStates.filter fun (owner, _) => !includedSet.contains owner
    let depTask ← IO.asTask (prio := .dedicated)
      (AcornDepartureAudit.checkWith ctx.allModules ctx.deps common rootOwnerNames ownerNames)
    let entriesTask ← IO.asTask (prio := .dedicated) do
      discard <| runParallelOrdered missingEntries 6 fun (owner, state) => do
        let imps := #[{ module := owner, importAll := true : Import }]
        let env ← finalizeImport state imps {} (leakEnv := false) (loadExts := false)
        let localCache ← IO.mkRef verifiedSnap
        AcornArtifacts.verifyLoadedEnv admitted owner env true (fun _ => false) (some localCache)
        inspect env #[owner]
    try
      inspect common included
    catch err =>
      let _ := depTask.get
      let _ := entriesTask.get
      throw err
    match depTask.get with
    | .ok () => pure ()
    | .error err =>
      let _ := entriesTask.get
      throw err
    match entriesTask.get with
    | .ok () => pure ()
    | .error err => throw err
  return admitted

unsafe def compiledWith (ctx : AcornArtifacts.GuardContext) (owners : Array AuditedModule)
    (basePkgOf : NameMap (Option Name)) : IO Unit :=
  discard (compiledWithReturning ctx owners basePkgOf)

unsafe def compiled (owners : Array Name) : IO Unit := do
  let allModules ← AcornModuleInventory.allTrackedModules
  let ctx ← AcornArtifacts.newGuardContext allModules true (some "acorn")
  let audited := owners.map fun m => { name := m, pkgName? := none, pkgDir := "." : AuditedModule }
  let pkgOf := allModules.foldl (fun acc m => acc.insert m none) ({} : NameMap (Option Name))
  compiledWith ctx audited pkgOf

unsafe def command (args : List String) : IO UInt32 := do
  unless [["source"], ["compiled"], ["compiled-host-apps"], ["proof-source"]].contains args do
    IO.eprintln "usage: lean-boundary-audit (source|compiled|compiled-host-apps|proof-source)"
    return 1
  let allTracked ← AcornModuleInventory.allTrackedModules
  let ctx ← AcornArtifacts.newGuardContext allTracked true (some "acorn")
  Lean.initSearchPath ctx.sysroot
  let proofs := args == ["proof-source"]
  let projectMods := (allTracked.filter (!AcornModuleInventory.isArchiveModule ·)).filter
    (!AcornModuleInventory.isToolingModule ·)
  let archiveMods := allTracked.filter AcornModuleInventory.isArchiveModule
  let isCompiled := args == ["compiled"] || args == ["compiled-host-apps"]
  let discoverTask ← IO.asTask (prio := .dedicated) do
    let localRes ← discoverLocalWorkspaceModules ctx allTracked
    if args == ["source"] then
      let rootHeaders := allTracked.map fun m =>
        (System.FilePath.mk ".", m, AcornModuleInventory.isToolingModule m)
      let headerTargets : Array (System.FilePath × Name × Bool) :=
        rootHeaders ++ localRes.2.2.2.map (fun entry => (entry.pkgDir, entry.name, false))
      discard <| runParallelOrdered headerTargets 8 fun (pkgDir, mod, isTool) =>
        inspectModuleHeaderAt pkgDir mod isTool
    return localRes
  let preloadedParser? ← if !isCompiled then do
      try
        Lean.enableInitializersExecution
        some <$> loadParserEnv ctx proofs none
      catch err =>
        match discoverTask.get with
        | .error discErr => throw discErr
        | .ok _ => throw err
    else
      pure none
  let (localExec, localVerif, localRegistry, localAll) ← match discoverTask.get with
    | .ok v => pure v
    | .error err => throw err
  let mut pkgOf : NameMap (Option Name) := {}
  for mod in projectMods do
    pkgOf := pkgOf.insert mod none
  for mod in archiveMods do
    pkgOf := pkgOf.insert mod none
  for entry in localAll do
    pkgOf := pkgOf.insert entry.name entry.pkgName?
  let allOwners : Array AuditedModule :=
    if proofs then
      (projectMods.filter (fun name => proofOwner name || registry name) ++ archiveMods).map
        (fun name => { name, pkgName? := none, pkgDir := "." }) ++
        localVerif ++ localRegistry
    else
      (projectMods.filter governed).map
        (fun name => { name, pkgName? := none, pkgDir := "." }) ++
        localExec
  let owners := if args == ["compiled"] then
      allOwners.filter fun m => !AcornModuleInventory.isDeferredHostAppModule m.name
    else
      allOwners
  match preloadedParser? with
  | some (admitted, parserEnv) =>
    sourcesWithParserEnv admitted parserEnv allTracked owners pkgOf proofs
  | none =>
    let preAdmitted ← AcornBoundaryAudit.compiledWithReturning ctx owners pkgOf
    Lean.enableInitializersExecution
    AcornBoundaryAudit.sourcesWithAdmitted ctx allTracked owners pkgOf proofs (some preAdmitted)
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
    importAllowed `AcornVerif.LeanIntentBridge `LeanIntent.Confirmation = false ∧
    importAllowed `AcornContractsVerif.LeanIntentBridge `LeanIntent.Confirmation = true ∧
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
    capabilityAllowed `Acorn.Host.Telemetry.CoreTelemetry `Init.System.IO `IO.FS.writeFile = false ∧
    capabilityAllowed `Acorn.Host.Telemetry.CoreTelemetry `Init.System.IO `IO.FS.renameIfNew = false ∧
    capabilityAllowed `Acorn.Host.Viewer.HttpServer `Init.System.IO `IO.FS.renameIfNew = false ∧
    capabilityAllowed `Acorn.Host.Viewer.RunDirectory `Init.System.IO `IO.FS.renameIfNew = true ∧
    capabilityAllowed `Acorn.Host.Telemetry.NativeResources `Init.System.IO `IO.Process.output = true := by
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

def wireForbiddenPrefixes : List Name := [
  `IO.Process,
  `IO.FS.Handle,
  `IO.FS.readFile,
  `IO.FS.readBinFile,
  `IO.FS.writeFile,
  `IO.FS.writeBinFile,
  `IO.FS.withFile,
  `IO.FS.createDir,
  `IO.FS.createDirAll,
  `IO.FS.removeFile,
  `IO.FS.removeDir,
  `IO.FS.removeDirAll,
  `IO.FS.rename,
  `IO.FS.renameIfNew,
  `IO.FS.hardLink,
  `IO.FS.createTempFile,
  `IO.FS.createTempDir,
  `IO.FS.withTempFile,
  `IO.FS.withTempDir,
  `IO.setAccessRights,
  `IO.Prim.setAccessRights,
  `IO.getEnv,
  `IO.monoNanosNow,
  `IO.monoMsNow,
  `IO.getRandomBytes,
  `IO.asTask,
  `IO.setStdin,
  `IO.setStdout,
  `IO.setStderr,
  `IO.rand,
  `IO.setRandSeed,
  `IO.stdGenRef,
  `IO.Promise,
  `IO.CancelToken,
  `System,
  `Task,
  `Internal,
  `Runtime,
  `ST,
  `EST,
  `StateRefT',
  `ShareCommon,
  `panic,
  `panicCore
]

private theorem nameEq_iff : ∀ a b : Name, AcornArtifacts.nameEq a b = true ↔ a = b
  | .anonymous, .anonymous => by simp [AcornArtifacts.nameEq, AcornModuleInventory.nameEq]
  | .str p1 s1, .str p2 s2 => by
    simp only [AcornArtifacts.nameEq, AcornModuleInventory.nameEq, Bool.and_eq_true, beq_iff_eq,
      Name.str.injEq]
    constructor
    · intro ⟨hs, hp⟩; exact ⟨(nameEq_iff p1 p2).mp hp, hs⟩
    · intro ⟨hp, hs⟩; exact ⟨hs, (nameEq_iff p1 p2).mpr hp⟩
  | .num p1 n1, .num p2 n2 => by
    simp only [AcornArtifacts.nameEq, AcornModuleInventory.nameEq, Bool.and_eq_true, beq_iff_eq,
      Name.num.injEq]
    constructor
    · intro ⟨hn, hp⟩; exact ⟨(nameEq_iff p1 p2).mp hp, hn⟩
    · intro ⟨hp, hn⟩; exact ⟨hn, (nameEq_iff p1 p2).mpr hp⟩
  | .anonymous, .str _ _ | .anonymous, .num _ _
  | .str _ _, .anonymous | .str _ _, .num _ _
  | .num _ _, .anonymous | .num _ _, .str _ _ => by
    simp [AcornArtifacts.nameEq, AcornModuleInventory.nameEq]

private theorem nameIsPrefixOf_trans (p q : Name) :
    ∀ n : Name, AcornArtifacts.nameIsPrefixOf p q = true →
      AcornArtifacts.nameIsPrefixOf q n = true →
      AcornArtifacts.nameIsPrefixOf p n = true
  | .anonymous, hpq, hqn => by
    have hq : q = .anonymous := (nameEq_iff q .anonymous).mp hqn
    subst hq
    exact hpq
  | .str parent s, hpq, hqn => by
    simp only [AcornArtifacts.nameIsPrefixOf, AcornModuleInventory.nameIsPrefixOf,
      Bool.or_eq_true] at hqn ⊢
    rcases hqn with hEq | hRec
    · have hq : q = .str parent s := (nameEq_iff q _).mp hEq
      subst hq
      simpa [AcornArtifacts.nameIsPrefixOf, AcornModuleInventory.nameIsPrefixOf] using hpq
    · exact Or.inr (nameIsPrefixOf_trans p q parent hpq hRec)
  | .num parent k, hpq, hqn => by
    simp only [AcornArtifacts.nameIsPrefixOf, AcornModuleInventory.nameIsPrefixOf,
      Bool.or_eq_true] at hqn ⊢
    rcases hqn with hEq | hRec
    · have hq : q = .num parent k := (nameEq_iff q _).mp hEq
      subst hq
      simpa [AcornArtifacts.nameIsPrefixOf, AcornModuleInventory.nameIsPrefixOf] using hpq
    · exact Or.inr (nameIsPrefixOf_trans p q parent hpq hRec)

private theorem nameIsPrefixOf_disjoint (p q : Name)
    (hPQ : AcornArtifacts.nameIsPrefixOf p q = false)
    (hQP : AcornArtifacts.nameIsPrefixOf q p = false) :
    ∀ n : Name, AcornArtifacts.nameIsPrefixOf p n = true →
      AcornArtifacts.nameIsPrefixOf q n = false
  | .anonymous, hpn => by
    have hp : p = .anonymous := (nameEq_iff p .anonymous).mp hpn
    subst hp
    have hAnon : AcornArtifacts.nameIsPrefixOf .anonymous q = true := by
      clear hPQ hQP
      induction q with
      | anonymous => rfl
      | str parent s ih =>
        simp [AcornArtifacts.nameIsPrefixOf, AcornModuleInventory.nameIsPrefixOf, ih]
      | num parent k ih =>
        simp [AcornArtifacts.nameIsPrefixOf, AcornModuleInventory.nameIsPrefixOf, ih]
    rw [hAnon] at hPQ
    contradiction
  | .str parent s, hpn => by
    simp only [AcornArtifacts.nameIsPrefixOf, AcornModuleInventory.nameIsPrefixOf,
      Bool.or_eq_true] at hpn
    rcases hpn with hEq | hRec
    · have hp : p = .str parent s := (nameEq_iff p _).mp hEq
      subst hp
      exact hQP
    · have hRecQ := nameIsPrefixOf_disjoint p q hPQ hQP parent hRec
      simp only [AcornArtifacts.nameIsPrefixOf, AcornModuleInventory.nameIsPrefixOf,
        Bool.or_eq_false_iff]
      refine ⟨?_, hRecQ⟩
      cases hEqQ : AcornArtifacts.nameEq q (.str parent s) with
      | false => exact hEqQ
      | true =>
        have hq : q = .str parent s := (nameEq_iff q _).mp hEqQ
        subst hq
        simp only [AcornArtifacts.nameIsPrefixOf, AcornModuleInventory.nameIsPrefixOf,
          Bool.or_eq_false_iff] at hPQ
        rw [hRec] at hPQ
        cases hPQ.2
  | .num parent k, hpn => by
    simp only [AcornArtifacts.nameIsPrefixOf, AcornModuleInventory.nameIsPrefixOf,
      Bool.or_eq_true] at hpn
    rcases hpn with hEq | hRec
    · have hp : p = .num parent k := (nameEq_iff p _).mp hEq
      subst hp
      exact hQP
    · have hRecQ := nameIsPrefixOf_disjoint p q hPQ hQP parent hRec
      simp only [AcornArtifacts.nameIsPrefixOf, AcornModuleInventory.nameIsPrefixOf,
        Bool.or_eq_false_iff]
      refine ⟨?_, hRecQ⟩
      cases hEqQ : AcornArtifacts.nameEq q (.num parent k) with
      | false => exact hEqQ
      | true =>
        have hq : q = .num parent k := (nameEq_iff q _).mp hEqQ
        subst hq
        simp only [AcornArtifacts.nameIsPrefixOf, AcornModuleInventory.nameIsPrefixOf,
          Bool.or_eq_false_iff] at hPQ
        rw [hRec] at hPQ
        cases hPQ.2

private theorem nameIn_iff (xs : List Name) (n : Name) :
    nameIn xs n = true ↔ n ∈ xs := by
  induction xs with
  | nil => simp [nameIn, AcornArtifacts.nameIn]
  | cons x rest ih =>
    simp only [nameIn, AcornArtifacts.nameIn] at ih ⊢
    simp only [List.any_cons, Bool.or_eq_true, List.mem_cons, nameEq_iff, ih]

private theorem hasPrefixIn_iff (xs : List Name) (n : Name) :
    hasPrefixIn xs n = true ↔ ∃ p ∈ xs, AcornArtifacts.nameIsPrefixOf p n = true := by
  induction xs with
  | nil => simp [hasPrefixIn, AcornArtifacts.hasPrefixIn]
  | cons x rest ih =>
    simp only [hasPrefixIn, AcornArtifacts.hasPrefixIn] at ih ⊢
    simp only [List.any_cons, Bool.or_eq_true, List.mem_cons, exists_eq_or_imp, ih]

private theorem nameIn_all {xs : List Name} {P : Name → Bool}
    (hAll : xs.all P = true) (d : Name) (hMem : nameIn xs d = true) :
    P d = true :=
  List.all_eq_true.mp hAll d ((nameIn_iff xs d).mp hMem)

private theorem wireCapabilityAllowed_closed (dependencyOwner dependency : Name)
    (hRestr : isRestrictedCapability dependencyOwner dependency = true)
    (hAllow : wireCapabilityAllowed dependencyOwner dependency = true) :
    nameIn wireAllowedIoNames dependency = true := by
  unfold wireCapabilityAllowed at hAllow
  simp only [hRestr, ↓reduceIte] at hAllow
  exact hAllow

private theorem wireForeverCapabilityAllowed_closed (dependencyOwner dependency : Name)
    (hRestr : isRestrictedCapability dependencyOwner dependency = true)
    (hAllow : wireForeverCapabilityAllowed dependencyOwner dependency = true) :
    nameIn wireMonadIoNames dependency = true := by
  unfold wireForeverCapabilityAllowed at hAllow
  simp only [hRestr, ↓reduceIte] at hAllow
  exact hAllow

private theorem wireMonadIoNames_subset_allowed (dependency : Name)
    (hMem : nameIn wireMonadIoNames dependency = true) :
    nameIn wireAllowedIoNames dependency = true :=
  nameIn_all (by decide : wireMonadIoNames.all (nameIn wireAllowedIoNames) = true) dependency hMem

private theorem wireClosureCapabilityAllowed_closed (owner dependencyOwner dependency : Name)
    (hAllow : wireClosureCapabilityAllowed owner dependencyOwner dependency = true)
    (hRestr : isRestrictedCapability dependencyOwner dependency = true) :
    nameIn wireAllowedIoNames dependency = true := by
  unfold wireClosureCapabilityAllowed at hAllow
  split at hAllow
  · exact wireCapabilityAllowed_closed dependencyOwner dependency hRestr hAllow
  · split at hAllow
    · exact wireMonadIoNames_subset_allowed dependency
        (wireForeverCapabilityAllowed_closed dependencyOwner dependency hRestr hAllow)
    · simp [pureCapabilityAllowed, hRestr] at hAllow

private theorem wireClosureCapabilityAllowed_forever_closed (owner dependencyOwner dependency : Name)
    (hForever : wireForeverOwner owner = true)
    (hAllow : wireClosureCapabilityAllowed owner dependencyOwner dependency = true)
    (hRestr : isRestrictedCapability dependencyOwner dependency = true) :
    nameIn wireMonadIoNames dependency = true := by
  have hNotSandbox : wireSandboxOwner owner = false := by
    simp only [wireForeverOwner, Bool.or_eq_true, nameEq_iff] at hForever
    rcases hForever with rfl | rfl <;> decide
  unfold wireClosureCapabilityAllowed at hAllow
  simp only [hNotSandbox, Bool.false_eq_true, ↓reduceIte, hForever] at hAllow
  exact wireForeverCapabilityAllowed_closed dependencyOwner dependency hRestr hAllow

private theorem wireClosureCapabilityAllowed_nonSandbox_pure (owner dependencyOwner dependency : Name)
    (hNotSandbox : wireSandboxOwner owner = false)
    (hNotForever : wireForeverOwner owner = false)
    (hAllow : wireClosureCapabilityAllowed owner dependencyOwner dependency = true) :
    isRestrictedCapability dependencyOwner dependency = false := by
  unfold wireClosureCapabilityAllowed at hAllow
  simp only [hNotSandbox, hNotForever, Bool.false_eq_true, ↓reduceIte, pureCapabilityAllowed,
    Bool.not_eq_true'] at hAllow
  exact hAllow

private theorem capabilityAllowed_wireSandbox_closed (owner dependencyOwner dependency : Name)
    (hSandbox : wireSandboxOwner owner = true)
    (hAllow : capabilityAllowed owner dependencyOwner dependency = true)
    (hRestr : isRestrictedCapability dependencyOwner dependency = true) :
    nameIn wireAllowedIoNames dependency = true := by
  unfold capabilityAllowed at hAllow
  simp only [hSandbox, ↓reduceIte] at hAllow
  exact wireCapabilityAllowed_closed dependencyOwner dependency hRestr hAllow

private theorem capabilityAllowed_wireForever_closed (owner dependencyOwner dependency : Name)
    (hForever : wireForeverOwner owner = true)
    (hAllow : capabilityAllowed owner dependencyOwner dependency = true)
    (hRestr : isRestrictedCapability dependencyOwner dependency = true) :
    nameIn wireMonadIoNames dependency = true := by
  have hNotSandbox : wireSandboxOwner owner = false := by
    simp only [wireForeverOwner, Bool.or_eq_true, nameEq_iff] at hForever
    rcases hForever with rfl | rfl <;> decide
  unfold capabilityAllowed at hAllow
  simp only [hNotSandbox, Bool.false_eq_true, ↓reduceIte, hForever] at hAllow
  exact wireForeverCapabilityAllowed_closed dependencyOwner dependency hRestr hAllow

private theorem pure_not_wireSandbox (owner : Name)
    (hPure : learned owner = true ∨ worldIndependent owner = true) :
    wireSandboxOwner owner = false := by
  have hNotWireAgent : AcornArtifacts.nameEq owner `Entry.WireAgent = false := by
    cases hEq : AcornArtifacts.nameEq owner `Entry.WireAgent with
    | false => rfl
    | true =>
      have h : owner = `Entry.WireAgent := (nameEq_iff owner `Entry.WireAgent).mp hEq
      subst h
      rcases hPure with hL | hW
      · cases (by decide : learned `Entry.WireAgent = false).symm.trans hL
      · cases (by decide : worldIndependent `Entry.WireAgent = false).symm.trans hW
  have hNotTransport : wireTransportOwner owner = false := by
    rcases hPure with hL | hW
    · simp only [learned, Bool.and_eq_true, Bool.not_eq_true', quarantined,
        Bool.or_eq_false_iff] at hL
      cases hTr : wireTransportOwner owner with
      | false => rfl
      | true =>
        have hHost := nameIsPrefixOf_trans `Acorn.Host `Acorn.Host.Wire owner (by decide) hTr
        rw [hL.1.1.2.1] at hHost
        contradiction
    · simp only [worldIndependent, Bool.and_eq_true] at hW
      exact nameIsPrefixOf_disjoint `Acorn.Handcrafted `Acorn.Host.Wire
        (by decide) (by decide) owner hW.1
  simp [wireSandboxOwner, hNotTransport, hNotWireAgent]

private theorem pure_not_wireForever (owner : Name)
    (hPure : learned owner = true ∨ worldIndependent owner = true) :
    wireForeverOwner owner = false := by
  cases hFor : wireForeverOwner owner with
  | false => rfl
  | true =>
    simp only [wireForeverOwner, Bool.or_eq_true, nameEq_iff] at hFor
    rcases hFor with rfl | rfl
    · rcases hPure with hL | hW
      · cases (by decide : learned `Entry.Forever = false).symm.trans hL
      · cases (by decide : worldIndependent `Entry.Forever = false).symm.trans hW
    · rcases hPure with hL | hW
      · cases (by decide : learned `Acorn.Host.Forever = false).symm.trans hL
      · cases (by decide : worldIndependent `Acorn.Host.Forever = false).symm.trans hW

private theorem capabilityAllowed_pure_forbids_restricted (owner dependencyOwner dependency : Name)
    (hPure : learned owner = true ∨ worldIndependent owner = true)
    (hAllow : capabilityAllowed owner dependencyOwner dependency = true) :
    isRestrictedCapability dependencyOwner dependency = false := by
  have hNotSandbox := pure_not_wireSandbox owner hPure
  have hNotForever := pure_not_wireForever owner hPure
  have hPureBool : (learned owner || worldIndependent owner || isCandidateModule owner) = true := by
    rcases hPure with hL | hW
    · simp [hL]
    · simp [hW]
  unfold capabilityAllowed at hAllow
  simp only [hNotSandbox, hNotForever, Bool.false_eq_true, ↓reduceIte, hPureBool,
    pureCapabilityAllowed, Bool.not_eq_true'] at hAllow
  exact hAllow

private theorem wireForbiddenPrefixes_restricted (dependencyOwner dependency : Name)
    (hForb : hasPrefixIn wireForbiddenPrefixes dependency = true) :
    isRestrictedCapability dependencyOwner dependency = true := by
  obtain ⟨p, hpMem, hpPref⟩ := (hasPrefixIn_iff wireForbiddenPrefixes dependency).mp hForb
  have hAll : wireForbiddenPrefixes.all (hasPrefixIn restrictedCapabilityNamePrefixes) = true := by
    decide
  have hP := List.all_eq_true.mp hAll p hpMem
  obtain ⟨q, hqMem, hqPref⟩ := (hasPrefixIn_iff restrictedCapabilityNamePrefixes p).mp hP
  have hDepPref := nameIsPrefixOf_trans q p dependency hqPref hpPref
  have hName : hasPrefixIn restrictedCapabilityNamePrefixes dependency = true :=
    (hasPrefixIn_iff restrictedCapabilityNamePrefixes dependency).mpr ⟨q, hqMem, hDepPref⟩
  simp [isRestrictedCapability, hName]

private theorem wireClosureCapabilityAllowed_forbids_os_families
    (owner dependencyOwner dependency : Name)
    (hForb : hasPrefixIn wireForbiddenPrefixes dependency = true) :
    wireClosureCapabilityAllowed owner dependencyOwner dependency = false := by
  cases hAllow : wireClosureCapabilityAllowed owner dependencyOwner dependency with
  | false => rfl
  | true =>
    have hRestr := wireForbiddenPrefixes_restricted dependencyOwner dependency hForb
    have hIn := wireClosureCapabilityAllowed_closed owner dependencyOwner dependency hAllow hRestr
    have hNoForb := nameIn_all
      (by decide : wireAllowedIoNames.all (fun n => !hasPrefixIn wireForbiddenPrefixes n) = true)
      dependency hIn
    simp [hForb] at hNoForb

private theorem wireClosureCapabilityAllowed_forbids_unlisted_restricted_module
    (owner dependencyOwner dependency : Name)
    (hMod : hasPrefixIn restrictedCapabilityModulePrefixes dependencyOwner = true)
    (hNotAllowed : nameIn wireAllowedIoNames dependency = false) :
    wireClosureCapabilityAllowed owner dependencyOwner dependency = false := by
  cases hAllow : wireClosureCapabilityAllowed owner dependencyOwner dependency with
  | false => rfl
  | true =>
    have hRestr : isRestrictedCapability dependencyOwner dependency = true := by
      simp [isRestrictedCapability, hMod]
    have hIn := wireClosureCapabilityAllowed_closed owner dependencyOwner dependency hAllow hRestr
    rw [hNotAllowed] at hIn
    contradiction

private theorem wireMonadIoNames_forbids_streams (dependency : Name)
    (hMem : nameIn wireMonadIoNames dependency = true) :
    hasPrefixIn [`IO.FS, `IO.getStdin, `IO.getStdout, `IO.getStderr] dependency = false := by
  have hNo := nameIn_all
    (by decide : wireMonadIoNames.all (fun n =>
      !hasPrefixIn [`IO.FS, `IO.getStdin, `IO.getStdout, `IO.getStderr] n) = true)
    dependency hMem
  simp only [Bool.not_eq_true'] at hNo
  exact hNo

private theorem importAllowed_wireAgent_closed (imported : Name)
    (hAllow : importAllowed `Entry.WireAgent imported = true) :
    AcornArtifacts.nameIsPrefixOf `Init imported = true ∨
      wireSandboxOwner imported = true ∨
      wireForeverOwner imported = true ∨
      learned imported = true ∨
      worldIndependent imported = true ∨
      isAgentV2Module imported = true := by
  cases hInit : AcornArtifacts.nameIsPrefixOf `Init imported with
  | true => exact Or.inl rfl
  | false =>
    cases hDR : AcornModuleInventory.isDecisionRegistry imported with
    | true =>
      unfold importAllowed at hAllow
      rw [hInit, hDR] at hAllow
      simp only [Bool.false_eq_true, ↓reduceIte] at hAllow
    | false =>
      cases hPDR : AcornModuleInventory.isProofDecisionRegistry imported with
      | true =>
        unfold importAllowed at hAllow
        rw [hInit, hDR, hPDR] at hAllow
        simp only [Bool.false_eq_true, ↓reduceIte] at hAllow
      | false =>
        have hDec : AcornModuleInventory.isDecisionRegistry `Entry.WireAgent = false := by decide
        have hGen : generatorOnly `Entry.WireAgent = false := by decide
        have hPrf : proofOwner `Entry.WireAgent = false := by decide
        have hArc : archiveOwner `Entry.WireAgent = false := by decide
        have hSelf : AcornArtifacts.nameEq `Entry.WireAgent `Entry.WireAgent = true := by decide
        unfold importAllowed at hAllow
        rw [hInit, hDR, hPDR, hDec, hGen, hPrf, hArc, hSelf] at hAllow
        simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true] at hAllow
        rcases hAllow with ((((hEF | hHF) | hTr) | hL) | hW) | hV2
        · exact Or.inr (Or.inr (Or.inl (by simp [wireForeverOwner, hEF])))
        · exact Or.inr (Or.inr (Or.inl (by simp [wireForeverOwner, hHF])))
        · exact Or.inr (Or.inl (by simp [wireSandboxOwner, hTr]))
        · exact Or.inr (Or.inr (Or.inr (Or.inl hL)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hW))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hV2))))

private theorem importAllowed_wireTransport_closed (owner imported : Name)
    (hTr : wireTransportOwner owner = true)
    (hNotDec : AcornModuleInventory.isDecisionRegistry owner = false)
    (hAllow : importAllowed owner imported = true) :
    AcornArtifacts.nameIsPrefixOf `Init imported = true ∨
      wireTransportOwner imported = true ∨
      AcornArtifacts.nameEq imported `Acorn.Host.Forever = true ∨
      learned imported = true ∨
      worldIndependent imported = true := by
  have hNotGen : generatorOnly owner = false := by
    cases hGen : generatorOnly owner with
    | false => rfl
    | true =>
      have hIn := (nameIn_iff _ owner).mp hGen
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hIn
      rcases hIn with rfl | rfl | rfl <;> cases (by decide : wireTransportOwner _ = false).symm.trans hTr
  have hNotPrf : proofOwner owner = false := by
    have h1 := nameIsPrefixOf_disjoint `Acorn.Host.Wire `AcornVerif (by decide) (by decide) owner hTr
    have h2 := nameIsPrefixOf_disjoint `Acorn.Host.Wire `AcornContractsVerif (by decide) (by decide) owner hTr
    simp [proofOwner, hasPrefixIn, AcornArtifacts.hasPrefixIn, h1, h2]
  have hNotArc : archiveOwner owner = false :=
    nameIsPrefixOf_disjoint `Acorn.Host.Wire `AcornRung1Archive (by decide) (by decide) owner hTr
  have hNotWA : AcornArtifacts.nameEq owner `Entry.WireAgent = false := by
    cases hEq : AcornArtifacts.nameEq owner `Entry.WireAgent with
    | false => rfl
    | true =>
      have h := (nameEq_iff owner `Entry.WireAgent).mp hEq
      subst h
      cases (by decide : wireTransportOwner `Entry.WireAgent = false).symm.trans hTr
  have hNotEF : AcornArtifacts.nameEq owner `Entry.Forever = false := by
    cases hEq : AcornArtifacts.nameEq owner `Entry.Forever with
    | false => rfl
    | true =>
      have h := (nameEq_iff owner `Entry.Forever).mp hEq
      subst h
      cases (by decide : wireTransportOwner `Entry.Forever = false).symm.trans hTr
  have hNotHF : AcornArtifacts.nameEq owner `Acorn.Host.Forever = false := by
    cases hEq : AcornArtifacts.nameEq owner `Acorn.Host.Forever with
    | false => rfl
    | true =>
      have h := (nameEq_iff owner `Acorn.Host.Forever).mp hEq
      subst h
      cases (by decide : wireTransportOwner `Acorn.Host.Forever = false).symm.trans hTr
  have hNotCandEntry : isCandidateEntry owner = false :=
    nameIsPrefixOf_disjoint `Acorn.Host.Wire `Entry.Candidate (by decide) (by decide) owner hTr
  have hNotBoot : nativeBootstrap owner = false := by
    have h1 := nameIsPrefixOf_disjoint `Acorn.Host.Wire `NativeApp (by decide) (by decide) owner hTr
    have h2 := nameIsPrefixOf_disjoint `Acorn.Host.Wire `Entry (by decide) (by decide) owner hTr
    simp [nativeBootstrap, entry, h1, h2]
  cases hInit : AcornArtifacts.nameIsPrefixOf `Init imported with
  | true => exact Or.inl rfl
  | false =>
    cases hDR : AcornModuleInventory.isDecisionRegistry imported with
    | true =>
      unfold importAllowed at hAllow
      rw [hInit, hDR] at hAllow
      simp only [Bool.false_eq_true, ↓reduceIte] at hAllow
    | false =>
      cases hPDR : AcornModuleInventory.isProofDecisionRegistry imported with
      | true =>
        unfold importAllowed at hAllow
        rw [hInit, hDR, hPDR] at hAllow
        simp only [Bool.false_eq_true, ↓reduceIte] at hAllow
      | false =>
        unfold importAllowed at hAllow
        rw [hInit, hDR, hPDR, hNotDec, hNotGen, hNotPrf, hNotArc, hNotWA, hNotEF, hNotHF,
          hNotCandEntry, hNotBoot, hTr] at hAllow
        simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true] at hAllow
        rcases hAllow with ((hHF | hTrImp) | hL) | hW
        · exact Or.inr (Or.inr (Or.inl hHF))
        · exact Or.inr (Or.inl hTrImp)
        · exact Or.inr (Or.inr (Or.inr (Or.inl hL)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr hW)))

private theorem importAllowed_wireForever_closed (owner imported : Name)
    (hForever : wireForeverOwner owner = true)
    (hAllow : importAllowed owner imported = true) :
    AcornArtifacts.nameIsPrefixOf `Init imported = true ∨
      AcornArtifacts.nameEq imported `Acorn.Host.Forever = true := by
  simp only [wireForeverOwner, Bool.or_eq_true, nameEq_iff] at hForever
  cases hInit : AcornArtifacts.nameIsPrefixOf `Init imported with
  | true => exact Or.inl rfl
  | false =>
    cases hDR : AcornModuleInventory.isDecisionRegistry imported with
    | true =>
      unfold importAllowed at hAllow
      rw [hInit, hDR] at hAllow
      simp only [Bool.false_eq_true, ↓reduceIte] at hAllow
    | false =>
      cases hPDR : AcornModuleInventory.isProofDecisionRegistry imported with
      | true =>
        unfold importAllowed at hAllow
        rw [hInit, hDR, hPDR] at hAllow
        simp only [Bool.false_eq_true, ↓reduceIte] at hAllow
      | false =>
        rcases hForever with rfl | rfl
        · have hDec : AcornModuleInventory.isDecisionRegistry `Entry.Forever = false := by decide
          have hGen : generatorOnly `Entry.Forever = false := by decide
          have hPrf : proofOwner `Entry.Forever = false := by decide
          have hArc : archiveOwner `Entry.Forever = false := by decide
          have hWA : AcornArtifacts.nameEq `Entry.Forever `Entry.WireAgent = false := by decide
          have hSelf : AcornArtifacts.nameEq `Entry.Forever `Entry.Forever = true := by decide
          unfold importAllowed at hAllow
          rw [hInit, hDR, hPDR, hDec, hGen, hPrf, hArc, hWA, hSelf] at hAllow
          simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hAllow
          exact Or.inr hAllow
        · have hDec : AcornModuleInventory.isDecisionRegistry `Acorn.Host.Forever = false := by decide
          have hGen : generatorOnly `Acorn.Host.Forever = false := by decide
          have hPrf : proofOwner `Acorn.Host.Forever = false := by decide
          have hArc : archiveOwner `Acorn.Host.Forever = false := by decide
          have hWA : AcornArtifacts.nameEq `Acorn.Host.Forever `Entry.WireAgent = false := by decide
          have hEF : AcornArtifacts.nameEq `Acorn.Host.Forever `Entry.Forever = false := by decide
          have hSelf : AcornArtifacts.nameEq `Acorn.Host.Forever `Acorn.Host.Forever = true := by decide
          unfold importAllowed at hAllow
          rw [hInit, hDR, hPDR, hDec, hGen, hPrf, hArc, hWA, hEF, hSelf] at hAllow
          simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hAllow

private theorem capabilityAllowedFor_pureTier_forbids_restricted
    (ownerPkg? : Option Name) (owner dependencyOwner dependency : Name)
    (tier : AcornModuleInventory.WorkspacePackageTier)
    (hTier : AcornModuleInventory.moduleTier? ownerPkg? owner = some tier)
    (hPure : isPureTier tier = true)
    (hAllow : capabilityAllowedFor ownerPkg? owner dependencyOwner dependency = true) :
    isRestrictedCapability dependencyOwner dependency = false := by
  unfold capabilityAllowedFor at hAllow
  rw [hTier] at hAllow
  simp only [hPure, ↓reduceIte, pureCapabilityAllowed, Bool.not_eq_true'] at hAllow
  exact hAllow

private theorem importAllowedFor_baseline_forbids_candidate
    (ownerPkg? : Option Name) (owner : Name)
    (candPkg? : Option Name) (cand : Name)
    (hBase : AcornModuleInventory.moduleTier? ownerPkg? owner = some .baselineExec)
    (hNotCandEntry : isCandidateEntry owner = false)
    (hNotWireAgent : AcornArtifacts.nameEq owner `Entry.WireAgent = false)
    (hNotDec : AcornModuleInventory.isDecisionRegistry owner = false)
    (hCand : AcornModuleInventory.moduleTier? candPkg? cand = some .candidateExec)
    (hNotInit : AcornArtifacts.nameIsPrefixOf `Init cand = false) :
    importAllowedFor ownerPkg? owner candPkg? cand = false := by
  unfold importAllowedFor
  cases hImp : importAllowed owner cand with
  | false => simp
  | true =>
    simp [hNotInit, hNotDec, hBase, hCand, hNotCandEntry, hNotWireAgent]

private theorem isCandidateModule_prefix (owner : Name)
    (hCand : isCandidateModule owner = true) :
    AcornArtifacts.nameIsPrefixOf `AcornCandidate owner = true ∨
      AcornArtifacts.nameIsPrefixOf `Acorn.Candidate owner = true ∨
      AcornArtifacts.nameIsPrefixOf `AcornAgentV2 owner = true := by
  unfold isCandidateModule at hCand
  rw [Bool.and_eq_true, Bool.not_eq_true'] at hCand
  obtain ⟨hTier, hNotEntry⟩ := hCand
  unfold AcornModuleInventory.rootModuleTier? at hTier
  split at hTier
  · simp at hTier
  · split at hTier
    · simp at hTier
    · split at hTier
      · simp at hTier
      · split at hTier
        · simp at hTier
        · split at hTier
          · simp at hTier
          · split at hTier
            · rename_i hOr
              simp only [isCandidateEntry, AcornArtifacts.nameIsPrefixOf] at hNotEntry
              simp only [Bool.or_eq_true] at hOr
              rcases hOr with ((h1 | h2) | h3) | h4
              · exact Or.inl h1
              · exact Or.inr (Or.inl h2)
              · rw [hNotEntry] at h3
                contradiction
              · exact Or.inr (Or.inr h4)
            · split at hTier
              · simp at hTier
              · split at hTier <;> simp at hTier

private theorem candidateWorld_forbids_certificateDriver (imported : Name)
    (hDriver : AcornArtifacts.nameIsPrefixOf `AcornWorlds.CertificateDriver imported = true) :
    candidateWorld imported = false := by
  simp [candidateWorld, hDriver]

private theorem importAllowed_candidate_forbids_certificateDriver (owner imported : Name)
    (hCand : isCandidateModule owner = true ∨ isCandidateEntry owner = true)
    (hNotDec : AcornModuleInventory.isDecisionRegistry owner = false)
    (hDriver : AcornArtifacts.nameIsPrefixOf `AcornWorlds.CertificateDriver imported = true) :
    importAllowed owner imported = false := by
  have hNotInit : AcornArtifacts.nameIsPrefixOf `Init imported = false :=
    nameIsPrefixOf_disjoint `AcornWorlds.CertificateDriver `Init (by decide) (by decide) imported hDriver
  have hNotEFImp : AcornArtifacts.nameEq imported `Entry.Forever = false := by
    cases hEq : AcornArtifacts.nameEq imported `Entry.Forever with
    | false => rfl
    | true =>
      have h := (nameEq_iff imported `Entry.Forever).mp hEq
      subst h
      cases (by decide : AcornArtifacts.nameIsPrefixOf `AcornWorlds.CertificateDriver `Entry.Forever = false).symm.trans hDriver
  have hNotHFImp : AcornArtifacts.nameEq imported `Acorn.Host.Forever = false := by
    cases hEq : AcornArtifacts.nameEq imported `Acorn.Host.Forever with
    | false => rfl
    | true =>
      have h := (nameEq_iff imported `Acorn.Host.Forever).mp hEq
      subst h
      cases (by decide : AcornArtifacts.nameIsPrefixOf `AcornWorlds.CertificateDriver `Acorn.Host.Forever = false).symm.trans hDriver
  have hNotCandImp : isCandidateModule imported = false := by
    cases hC : isCandidateModule imported with
    | false => rfl
    | true =>
      rcases isCandidateModule_prefix imported hC with h1 | h2 | h3
      · have hNo := nameIsPrefixOf_disjoint `AcornWorlds.CertificateDriver `AcornCandidate
          (by decide) (by decide) imported hDriver
        rw [hNo] at h1
        contradiction
      · have hNo := nameIsPrefixOf_disjoint `AcornWorlds.CertificateDriver `Acorn.Candidate
          (by decide) (by decide) imported hDriver
        rw [hNo] at h2
        contradiction
      · have hNo := nameIsPrefixOf_disjoint `AcornWorlds.CertificateDriver `AcornAgentV2
          (by decide) (by decide) imported hDriver
        rw [hNo] at h3
        contradiction
  have hNotLearnedImp : learned imported = false := by
    have h1 := nameIsPrefixOf_disjoint `AcornWorlds.CertificateDriver `Acorn (by decide) (by decide) imported hDriver
    have h2 := nameIsPrefixOf_disjoint `AcornWorlds.CertificateDriver `AcornContracts (by decide) (by decide) imported hDriver
    have h3 := nameIsPrefixOf_disjoint `AcornWorlds.CertificateDriver `AcornPrimitives (by decide) (by decide) imported hDriver
    simp [learned, h1, h2, h3]
  have hNotWorldOwnerImp : nameIn worldOwners.toList imported = false := by
    cases hMem : nameIn worldOwners.toList imported with
    | false => rfl
    | true =>
      have hIn := (nameIn_iff worldOwners.toList imported).mp hMem
      simp only [worldOwners, gridOwners, microduckOwners, Array.toList_append, List.mem_append,
        List.mem_cons, List.not_mem_nil, or_false] at hIn
      rcases hIn with (rfl | rfl | rfl) | rfl <;>
        cases (by decide : AcornArtifacts.nameIsPrefixOf `AcornWorlds.CertificateDriver _ = false).symm.trans hDriver
  have hNotCandWorldImp : candidateWorld imported = false :=
    candidateWorld_forbids_certificateDriver imported hDriver
  have hNotStdImp : AcornArtifacts.nameIsPrefixOf `Std imported = false :=
    nameIsPrefixOf_disjoint `AcornWorlds.CertificateDriver `Std (by decide) (by decide) imported hDriver
  have hPrefix :
      AcornArtifacts.nameIsPrefixOf `AcornCandidate owner = true ∨
        AcornArtifacts.nameIsPrefixOf `Acorn.Candidate owner = true ∨
        AcornArtifacts.nameIsPrefixOf `AcornAgentV2 owner = true ∨
        AcornArtifacts.nameIsPrefixOf `Entry.Candidate owner = true := by
    rcases hCand with hMod | hEntry
    · rcases isCandidateModule_prefix owner hMod with h1 | h2 | h3
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (Or.inl h3))
    · exact Or.inr (Or.inr (Or.inr hEntry))
  have hNotPrf : proofOwner owner = false := by
    rcases hPrefix with h1 | h2 | h3 | h4
    · have a := nameIsPrefixOf_disjoint `AcornCandidate `AcornVerif (by decide) (by decide) owner h1
      have b := nameIsPrefixOf_disjoint `AcornCandidate `AcornContractsVerif (by decide) (by decide) owner h1
      simp [proofOwner, hasPrefixIn, AcornArtifacts.hasPrefixIn, a, b]
    · have a := nameIsPrefixOf_disjoint `Acorn.Candidate `AcornVerif (by decide) (by decide) owner h2
      have b := nameIsPrefixOf_disjoint `Acorn.Candidate `AcornContractsVerif (by decide) (by decide) owner h2
      simp [proofOwner, hasPrefixIn, AcornArtifacts.hasPrefixIn, a, b]
    · have a := nameIsPrefixOf_disjoint `AcornAgentV2 `AcornVerif (by decide) (by decide) owner h3
      have b := nameIsPrefixOf_disjoint `AcornAgentV2 `AcornContractsVerif (by decide) (by decide) owner h3
      simp [proofOwner, hasPrefixIn, AcornArtifacts.hasPrefixIn, a, b]
    · have a := nameIsPrefixOf_disjoint `Entry.Candidate `AcornVerif (by decide) (by decide) owner h4
      have b := nameIsPrefixOf_disjoint `Entry.Candidate `AcornContractsVerif (by decide) (by decide) owner h4
      simp [proofOwner, hasPrefixIn, AcornArtifacts.hasPrefixIn, a, b]
  have hNotArc : archiveOwner owner = false := by
    rcases hPrefix with h1 | h2 | h3 | h4
    · exact nameIsPrefixOf_disjoint `AcornCandidate `AcornRung1Archive (by decide) (by decide) owner h1
    · exact nameIsPrefixOf_disjoint `Acorn.Candidate `AcornRung1Archive (by decide) (by decide) owner h2
    · exact nameIsPrefixOf_disjoint `AcornAgentV2 `AcornRung1Archive (by decide) (by decide) owner h3
    · exact nameIsPrefixOf_disjoint `Entry.Candidate `AcornRung1Archive (by decide) (by decide) owner h4
  have hNotWA : AcornArtifacts.nameEq owner `Entry.WireAgent = false := by
    cases hEq : AcornArtifacts.nameEq owner `Entry.WireAgent with
    | false => rfl
    | true =>
      have h := (nameEq_iff owner `Entry.WireAgent).mp hEq
      subst h
      rcases hPrefix with h1 | h2 | h3 | h4
      · cases (by decide : AcornArtifacts.nameIsPrefixOf `AcornCandidate `Entry.WireAgent = false).symm.trans h1
      · cases (by decide : AcornArtifacts.nameIsPrefixOf `Acorn.Candidate `Entry.WireAgent = false).symm.trans h2
      · cases (by decide : AcornArtifacts.nameIsPrefixOf `AcornAgentV2 `Entry.WireAgent = false).symm.trans h3
      · cases (by decide : AcornArtifacts.nameIsPrefixOf `Entry.Candidate `Entry.WireAgent = false).symm.trans h4
  have hNotEF : AcornArtifacts.nameEq owner `Entry.Forever = false := by
    cases hEq : AcornArtifacts.nameEq owner `Entry.Forever with
    | false => rfl
    | true =>
      have h := (nameEq_iff owner `Entry.Forever).mp hEq
      subst h
      rcases hPrefix with h1 | h2 | h3 | h4
      · cases (by decide : AcornArtifacts.nameIsPrefixOf `AcornCandidate `Entry.Forever = false).symm.trans h1
      · cases (by decide : AcornArtifacts.nameIsPrefixOf `Acorn.Candidate `Entry.Forever = false).symm.trans h2
      · cases (by decide : AcornArtifacts.nameIsPrefixOf `AcornAgentV2 `Entry.Forever = false).symm.trans h3
      · cases (by decide : AcornArtifacts.nameIsPrefixOf `Entry.Candidate `Entry.Forever = false).symm.trans h4
  have hNotHF : AcornArtifacts.nameEq owner `Acorn.Host.Forever = false := by
    cases hEq : AcornArtifacts.nameEq owner `Acorn.Host.Forever with
    | false => rfl
    | true =>
      have h := (nameEq_iff owner `Acorn.Host.Forever).mp hEq
      subst h
      rcases hPrefix with h1 | h2 | h3 | h4
      · cases (by decide : AcornArtifacts.nameIsPrefixOf `AcornCandidate `Acorn.Host.Forever = false).symm.trans h1
      · cases (by decide : AcornArtifacts.nameIsPrefixOf `Acorn.Candidate `Acorn.Host.Forever = false).symm.trans h2
      · cases (by decide : AcornArtifacts.nameIsPrefixOf `AcornAgentV2 `Acorn.Host.Forever = false).symm.trans h3
      · cases (by decide : AcornArtifacts.nameIsPrefixOf `Entry.Candidate `Acorn.Host.Forever = false).symm.trans h4
  have hNotGen : generatorOnly owner = false := by
    cases hGen : generatorOnly owner with
    | false => rfl
    | true =>
      have hIn := (nameIn_iff _ owner).mp hGen
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hIn
      rcases hIn with rfl | rfl | rfl <;>
        rcases hPrefix with h1 | h2 | h3 | h4
      · cases (by decide : AcornArtifacts.nameIsPrefixOf `AcornCandidate `AcornWorlds.Certificate = false).symm.trans h1
      · cases (by decide : AcornArtifacts.nameIsPrefixOf `Acorn.Candidate `AcornWorlds.Certificate = false).symm.trans h2
      · cases (by decide : AcornArtifacts.nameIsPrefixOf `AcornAgentV2 `AcornWorlds.Certificate = false).symm.trans h3
      · cases (by decide : AcornArtifacts.nameIsPrefixOf `Entry.Candidate `AcornWorlds.Certificate = false).symm.trans h4
      · cases (by decide : AcornArtifacts.nameIsPrefixOf `AcornCandidate `AcornWorlds.CertificateSearch = false).symm.trans h1
      · cases (by decide : AcornArtifacts.nameIsPrefixOf `Acorn.Candidate `AcornWorlds.CertificateSearch = false).symm.trans h2
      · cases (by decide : AcornArtifacts.nameIsPrefixOf `AcornAgentV2 `AcornWorlds.CertificateSearch = false).symm.trans h3
      · cases (by decide : AcornArtifacts.nameIsPrefixOf `Entry.Candidate `AcornWorlds.CertificateSearch = false).symm.trans h4
      · cases (by decide : AcornArtifacts.nameIsPrefixOf `AcornCandidate `AcornWorlds.CertificateDriver = false).symm.trans h1
      · cases (by decide : AcornArtifacts.nameIsPrefixOf `Acorn.Candidate `AcornWorlds.CertificateDriver = false).symm.trans h2
      · cases (by decide : AcornArtifacts.nameIsPrefixOf `AcornAgentV2 `AcornWorlds.CertificateDriver = false).symm.trans h3
      · cases (by decide : AcornArtifacts.nameIsPrefixOf `Entry.Candidate `AcornWorlds.CertificateDriver = false).symm.trans h4
  cases hDR : AcornModuleInventory.isDecisionRegistry imported with
  | true =>
    unfold importAllowed
    rw [hNotInit, hDR]
    rfl
  | false =>
    cases hPDR : AcornModuleInventory.isProofDecisionRegistry imported with
    | true =>
      unfold importAllowed
      rw [hNotInit, hDR, hPDR]
      rfl
    | false =>
      cases hEntry : isCandidateEntry owner with
      | true =>
        unfold importAllowed
        rw [hNotInit, hDR, hPDR, hNotDec, hNotGen, hNotPrf, hNotArc, hNotWA, hNotEF, hNotHF, hEntry]
        simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, hNotEFImp, hNotHFImp, hNotCandImp,
          hNotLearnedImp, hNotWorldOwnerImp, hNotCandWorldImp, Bool.or_self]
      | false =>
        have hMod : isCandidateModule owner = true := by
          rcases hCand with hM | hE
          · exact hM
          · rw [hEntry] at hE
            contradiction
        have hModPrefix := isCandidateModule_prefix owner hMod
        have hNotBoot : nativeBootstrap owner = false := by
          rcases hModPrefix with h1 | h2 | h3
          · have a := nameIsPrefixOf_disjoint `AcornCandidate `NativeApp (by decide) (by decide) owner h1
            have b := nameIsPrefixOf_disjoint `AcornCandidate `Entry (by decide) (by decide) owner h1
            simp [nativeBootstrap, entry, a, b]
          · have a := nameIsPrefixOf_disjoint `Acorn.Candidate `NativeApp (by decide) (by decide) owner h2
            have b := nameIsPrefixOf_disjoint `Acorn.Candidate `Entry (by decide) (by decide) owner h2
            simp [nativeBootstrap, entry, a, b]
          · have a := nameIsPrefixOf_disjoint `AcornAgentV2 `NativeApp (by decide) (by decide) owner h3
            have b := nameIsPrefixOf_disjoint `AcornAgentV2 `Entry (by decide) (by decide) owner h3
            simp [nativeBootstrap, entry, a, b]
        have hNotTr : wireTransportOwner owner = false := by
          rcases hModPrefix with h1 | h2 | h3
          · exact nameIsPrefixOf_disjoint `AcornCandidate `Acorn.Host.Wire (by decide) (by decide) owner h1
          · exact nameIsPrefixOf_disjoint `Acorn.Candidate `Acorn.Host.Wire (by decide) (by decide) owner h2
          · exact nameIsPrefixOf_disjoint `AcornAgentV2 `Acorn.Host.Wire (by decide) (by decide) owner h3
        have hNotC1 : AcornArtifacts.nameEq owner `Acorn.Constants = false := by
          cases hEq : AcornArtifacts.nameEq owner `Acorn.Constants with
          | false => rfl
          | true =>
            have h := (nameEq_iff owner `Acorn.Constants).mp hEq
            subst h
            rcases hModPrefix with h1 | h2 | h3
            · cases (by decide : AcornArtifacts.nameIsPrefixOf `AcornCandidate `Acorn.Constants = false).symm.trans h1
            · cases (by decide : AcornArtifacts.nameIsPrefixOf `Acorn.Candidate `Acorn.Constants = false).symm.trans h2
            · cases (by decide : AcornArtifacts.nameIsPrefixOf `AcornAgentV2 `Acorn.Constants = false).symm.trans h3
        have hNotC2 : AcornArtifacts.nameEq owner `AcornContracts.Constants = false := by
          cases hEq : AcornArtifacts.nameEq owner `AcornContracts.Constants with
          | false => rfl
          | true =>
            have h := (nameEq_iff owner `AcornContracts.Constants).mp hEq
            subst h
            rcases hModPrefix with h1 | h2 | h3
            · cases (by decide : AcornArtifacts.nameIsPrefixOf `AcornCandidate `AcornContracts.Constants = false).symm.trans h1
            · cases (by decide : AcornArtifacts.nameIsPrefixOf `Acorn.Candidate `AcornContracts.Constants = false).symm.trans h2
            · cases (by decide : AcornArtifacts.nameIsPrefixOf `AcornAgentV2 `AcornContracts.Constants = false).symm.trans h3
        have hExecImp : executingPrefix imported = true := by
          have hW := nameIsPrefixOf_trans `AcornWorlds `AcornWorlds.CertificateDriver imported (by decide) hDriver
          simp [executingPrefix, hasPrefixIn, AcornArtifacts.hasPrefixIn, hW]
        unfold importAllowed
        rw [hNotInit, hDR, hPDR, hNotDec, hNotGen, hNotPrf, hNotArc, hNotWA, hNotEF, hNotHF, hEntry,
          hNotBoot, hNotTr, hNotC1, hNotC2, hNotStdImp, hExecImp, hMod]
        simp only [Bool.false_and, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          hNotCandImp, hNotLearnedImp, hNotWorldOwnerImp, hNotCandWorldImp, Bool.or_self]

private theorem importAllowedFor_candidate_forbids_certificateDriver
    (ownerPkg? : Option Name) (owner : Name)
    (importedPkg? : Option Name) (imported : Name)
    (hCand : isCandidateModule owner = true ∨ isCandidateEntry owner = true)
    (hNotDec : AcornModuleInventory.isDecisionRegistry owner = false)
    (hDriver : AcornArtifacts.nameIsPrefixOf `AcornWorlds.CertificateDriver imported = true) :
    importAllowedFor ownerPkg? owner importedPkg? imported = false := by
  unfold importAllowedFor
  rw [importAllowed_candidate_forbids_certificateDriver owner imported hCand hNotDec hDriver]
  rfl

private theorem selfCheck_package_tier_isolation_and_c4_baseline_isolation :
    capabilityAllowedFor (some `«acorn-contracts-exec») `Acorn.Interface `Init.System.IO `IO = false ∧
    capabilityAllowedFor (some `«acorn-contracts-exec») `Acorn.Interface `Init.System.IO `BaseIO = false ∧
    capabilityAllowedFor (some `«acorn-contracts-exec») `Acorn.Interface `Init.System.IO `EIO = false ∧
    capabilityAllowedFor (some `«acorn-contracts-exec») `Acorn.Host.Sneaky `Init.System.IO `IO.getStdin = false ∧
    capabilityAllowedFor (some `«acorn-primitives») `Acorn.SwiftTd `Init.System.IO `IO = false ∧
    capabilityAllowedFor (some `«acorn-primitives») `Acorn.SwiftTd `Init.System.IO `BaseIO = false ∧
    capabilityAllowedFor (some `«acorn-primitives») `Acorn.SwiftTd `Init.System.IO `EIO = false ∧
    capabilityAllowedFor (some `«acorn-candidate») `AcornCandidate.V2 `Init.System.IO `IO = false ∧
    capabilityAllowedFor none `Acorn.Candidate.V2 `Init.System.IO `IO = false ∧
    capabilityAllowedFor none `Entry.Candidate.V2 `Init.System.IO `IO = false ∧
    capabilityAllowedFor none `Entry.Candidate.V2 `Init.System.IO `IO.Process.output = false ∧
    capabilityAllowedFor none `Acorn.Host.Wire.Transport `Init.System.IO `IO.getStdin = true ∧
    capabilityAllowedFor none `Acorn.Host.Wire.Transport `Init.System.IO `IO.Process.output = false ∧
    forbiddenAtomFor (some `«acorn-contracts-exec») `Acorn.Interface "noncomputable" = true ∧
    forbiddenAtomFor (some `«acorn-contracts-exec») `Acorn.Interface "unsafe" = true ∧
    forbiddenAtomFor (some `«acorn-contracts-exec») `Acorn.Interface "partial" = true ∧
    forbiddenAtomFor (some `«acorn-primitives») `Acorn.SwiftTd "noncomputable" = true ∧
    forbiddenAtomFor (some `«acorn-primitives») `Acorn.SwiftTd "unsafe" = true ∧
    forbiddenAtomFor (some `«acorn-primitives») `Acorn.SwiftTd "partial" = true ∧
    forbiddenAtomFor (some `«acorn-contracts-verif») `AcornVerif.Kernel "noncomputable" = false ∧
    forbiddenAtomFor (some `«acorn-contracts-verif») `AcornVerif.Kernel "unsafe" = true ∧
    importAllowedFor (some `«acorn-contracts-exec») `Acorn.Interface (some `«acorn-contracts-exec») `Acorn.Encoding = true ∧
    importAllowedFor (some `«acorn-contracts-exec») `Acorn.Interface (some `«acorn-primitives») `Acorn.SwiftTd = false ∧
    importAllowedFor (some `«acorn-contracts-exec») `Acorn.Interface (some `«acorn-worlds») `Acorn.Host.WorldState = false ∧
    importAllowedFor (some `«acorn-contracts-exec») `Acorn.Interface none `Acorn.Host.Runner = false ∧
    importAllowedFor (some `«acorn-contracts-exec») `Acorn.Interface none `Acorn.Handcrafted.Agent = false ∧
    importAllowedFor (some `«acorn-contracts-exec») `Acorn.Interface (some `«acorn-contracts-verif») `AcornVerif.Kernel = false ∧
    importAllowedFor (some `«acorn-contracts-exec») `Acorn.Interface (some `mathlib) `Mathlib.Data.Nat.Basic = false ∧
    importAllowedFor (some `«acorn-contracts-exec») `Acorn.Host.Sneaky none `Std.Sync.Mutex = false ∧
    importAllowedFor (some `«acorn-primitives») `Acorn.SwiftTd (some `«acorn-contracts-exec») `Acorn.Encoding = true ∧
    importAllowedFor (some `«acorn-primitives») `Acorn.SwiftTd (some `«acorn-primitives») `Acorn.State = true ∧
    importAllowedFor (some `«acorn-primitives») `Acorn.SwiftTd (some `«acorn-worlds») `Acorn.Host.WorldState = false ∧
    importAllowedFor (some `«acorn-primitives») `Acorn.SwiftTd none `Acorn.Host.Runner = false ∧
    importAllowedFor (some `«acorn-primitives») `Acorn.SwiftTd none `Acorn.Handcrafted.Agent = false ∧
    importAllowedFor (some `«acorn-primitives») `Acorn.SwiftTd (some `«acorn-contracts-verif») `AcornVerif.Kernel = false ∧
    importAllowedFor (some `«acorn-primitives») `Acorn.SwiftTd (some `mathlib) `Mathlib.Data.Nat.Basic = false ∧
    importAllowedFor (some `«acorn-worlds») `Acorn.Host.WorldState (some `«acorn-contracts-exec») `Acorn.Interface = true ∧
    importAllowedFor (some `«acorn-worlds») `Acorn.Host.WorldState none `Std.Data.TreeMap.Lemmas = true ∧
    importAllowedFor (some `«acorn-worlds») `Acorn.Host.WorldState (some `«acorn-primitives») `Acorn.SwiftTd = false ∧
    importAllowedFor (some `«acorn-contracts-verif») `AcornVerif.Kernel (some `«acorn-contracts-exec») `Acorn.Interface = true ∧
    importAllowedFor (some `«acorn-contracts-verif») `AcornVerif.Kernel none `Acorn.Handcrafted.Agent = false ∧
    importAllowed `Acorn.Handcrafted.Agent `Acorn.Candidate.V2 = false ∧
    importAllowed `Acorn.Handcrafted.Agent `AcornCandidate.V2 = false ∧
    importAllowed `Acorn.Handcrafted.GridWorld `Acorn.Candidate.V2 = false ∧
    importAllowed `Acorn.Host.Runner `Acorn.Candidate.V2 = false ∧
    importAllowed `Acorn.SwiftTd `Acorn.Candidate.V2 = false ∧
    importAllowed `NativeApp.Core `Acorn.Candidate.V2 = false ∧
    importAllowed `Entry.AcornCore `Acorn.Candidate.V2 = false ∧
    importAllowed `Entry.WireAgent `Acorn.Candidate.V2 = false ∧
    importAllowed `Acorn.Host.Wire.Transport `Acorn.Candidate.V2 = false ∧
    importAllowedFor none `Acorn.Handcrafted.Agent (some `«acorn-candidate») `Acorn.HiddenCandidate = false ∧
    importAllowedFor (some `«acorn-baseline») `Acorn.Handcrafted.Agent (some `«acorn-candidate») `AcornCandidate.V2 = false ∧
    importAllowedFor none `Acorn.Candidate.V2 (some `«acorn-contracts-exec») `Acorn.Interface = true ∧
    importAllowedFor none `Acorn.Candidate.V2 (some `«acorn-primitives») `Acorn.SwiftTd = true ∧
    importAllowedFor none `Acorn.Candidate.V2 none `Acorn.SwiftTd = true ∧
    importAllowedFor none `Acorn.Candidate.V2 none `Acorn.Handcrafted.Agent = false ∧
    importAllowedFor (some `«acorn-candidate») `AcornCandidate.V2 (some `«acorn-baseline») `Acorn.Handcrafted.Agent = false ∧
    importAllowedFor none `Entry.Candidate.V2 none `Acorn.Candidate.V2 = true ∧
    importAllowedFor none `Entry.Candidate.V2 (some `«acorn-candidate») `AcornCandidate.V2 = true ∧
    importAllowedFor none `Entry.Candidate.V2 none `Entry.Forever = true ∧
    importAllowedFor none `Entry.Candidate.V2 none `Acorn.Host.Forever = true ∧
    importAllowedFor none `Entry.Candidate.V2 none `Acorn.Handcrafted.Agent = false ∧
    importAllowedFor none `Acorn.Candidate.V2 none `Entry.Candidate.V2 = false ∧
    importAllowedFor none `Acorn.Handcrafted.Agent none `Entry.Candidate.V2 = false := by
  decide

private theorem selfCheck_agentV2_boundary :
    capabilityAllowedFor (some `«acorn-agent-v2») `AcornAgentV2.Step `Init.System.IO `IO = false ∧
    importAllowed `Acorn.Host.Wire.Transport `AcornAgentV2.Step = false ∧
    importAllowed `Entry.WireAgent `AcornAgentV2.Step = true ∧
    importAllowedFor none `Entry.WireAgent (some `«acorn-agent-v2») `AcornAgentV2.Step = true ∧
    importAllowedFor none `Acorn.Host.Wire.Transport (some `«acorn-agent-v2») `AcornAgentV2.Step = false ∧
    importAllowed `Acorn.Handcrafted.Agent `AcornAgentV2.Step = false ∧
    importAllowed `Entry.AcornCore `AcornAgentV2.Step = false ∧
    importAllowedFor (some `«acorn-agent-v2») `AcornAgentV2.Step (some `«acorn-primitives») `AcornPrimitives.DiagonalRtu = true ∧
    importAllowedFor (some `«acorn-agent-v2») `AcornAgentV2.Step none `Acorn.Handcrafted.Agent = false := by
  decide

private theorem admitPrimitivesModuleLines_ok_iff (source : String) :
    (admitPrimitivesModuleLines source).isOk = true ↔
      sourceLineCount source ≤ maxPrimitivesModuleLines := by
  unfold admitPrimitivesModuleLines
  dsimp only
  split <;> simp [Except.isOk, Except.toBool, *]

private theorem admitPrimitivesModuleName_ok_iff (mod : Name) :
    (admitPrimitivesModuleName mod).isOk = true ↔
      AcornArtifacts.nameIsPrefixOf `AcornPrimitives mod = true ∧ mod ≠ `AcornPrimitives := by
  unfold admitPrimitivesModuleName
  cases hEq : AcornArtifacts.nameEq mod `AcornPrimitives with
  | true =>
    have hMod : mod = `AcornPrimitives := (nameEq_iff mod `AcornPrimitives).mp hEq
    subst hMod
    simp [Except.isOk, Except.toBool]
  | false =>
    have hNe : mod ≠ `AcornPrimitives := by
      intro hMod
      subst hMod
      have hT : AcornArtifacts.nameEq `AcornPrimitives `AcornPrimitives = true :=
        (nameEq_iff `AcornPrimitives `AcornPrimitives).mpr rfl
      rw [hT] at hEq
      contradiction
    cases hPref : AcornArtifacts.nameIsPrefixOf `AcornPrimitives mod with
    | true => simp [Except.isOk, Except.toBool, hNe]
    | false => simp [Except.isOk, Except.toBool]

private theorem countLinesChars_eq (acc : Nat) (hasTail : Bool) (cs : List Char) :
    countLinesChars acc hasTail cs =
      acc + cs.count '\n' +
        match cs.getLast? with
        | none => if hasTail then 1 else 0
        | some c => if c == '\n' then 0 else 1 := by
  induction cs generalizing acc hasTail with
  | nil =>
    cases hasTail <;> simp [countLinesChars]
  | cons c rest ih =>
    cases rest with
    | nil =>
      by_cases hc : c = '\n'
      · subst hc
        simp [countLinesChars]
      · have hne : (c == '\n') = false := beq_false_of_ne hc
        simp [countLinesChars, hc, hne]
    | cons d tail =>
      by_cases hc : c = '\n'
      · subst hc
        have hih := ih (acc + 1) false
        cases hLast : (d :: tail).getLast? with
        | none => exact absurd (List.getLast?_eq_none_iff.mp hLast) (List.cons_ne_nil d tail)
        | some last =>
          simp only [countLinesChars, hih, List.count_cons, beq_self_eq_true, ↓reduceIte,
            List.getLast?_cons_cons, hLast]
          omega
      · have hne : (c == '\n') = false := beq_false_of_ne hc
        have hih := ih acc true
        cases hLast : (d :: tail).getLast? with
        | none => exact absurd (List.getLast?_eq_none_iff.mp hLast) (List.cons_ne_nil d tail)
        | some last =>
          simp only [countLinesChars, hih, List.count_cons, hne, Bool.false_eq_true, ↓reduceIte,
            Nat.add_zero, List.getLast?_cons_cons, hLast]

private theorem sourceLineCount_eq (source : String) :
    sourceLineCount source =
      source.toList.count '\n' +
        match source.toList.getLast? with
        | none => 0
        | some c => if c == '\n' then 0 else 1 := by
  simpa [sourceLineCount] using countLinesChars_eq 0 false source.toList

private theorem sourceLineCount_eq_zero_iff (source : String) :
    sourceLineCount source = 0 ↔ source.toList = [] := by
  rw [sourceLineCount_eq]
  cases h : source.toList with
  | nil => simp
  | cons c rest =>
    cases hLast : (c :: rest).getLast? with
    | none =>
      exact absurd (List.getLast?_eq_none_iff.mp hLast) (List.cons_ne_nil c rest)
    | some last =>
      by_cases hnl : last = '\n'
      · subst hnl
        have hMem : '\n' ∈ c :: rest := List.mem_of_getLast? hLast
        have hPos : 0 < (c :: rest).count '\n' := List.count_pos_iff.mpr hMem
        simp only [beq_self_eq_true, ↓reduceIte, Nat.add_zero, reduceCtorEq, iff_false]
        omega
      · have hne : (last == '\n') = false := beq_false_of_ne hnl
        simp [hne]

private theorem isEmptyOptNode_iff (stx : Syntax) :
    isEmptyOptNode stx = true ↔ ∃ info, stx = .node info nullKind #[] := by
  cases stx with
  | missing => simp [isEmptyOptNode]
  | atom _ _ => simp [isEmptyOptNode]
  | ident _ _ _ _ => simp [isEmptyOptNode]
  | node info k args =>
    cases args with
    | mk l =>
      cases l with
      | nil =>
        change (AcornArtifacts.nameEq k nullKind && (#[] : Array Syntax).isEmpty) = true ↔
          ∃ info', Syntax.node info k #[] = Syntax.node info' nullKind #[]
        simp [nameEq_iff]
      | cons a as =>
        simp [isEmptyOptNode, Array.isEmpty]

private theorem admitPrimitivesSection_nonSection_ok (command : Syntax)
    (hNon : ∀ info args, command ≠ .node info ``Parser.Command.section args) :
    admitPrimitivesSection command = .ok () := by
  cases command with
  | missing => rfl
  | atom _ _ => rfl
  | ident _ _ _ _ => rfl
  | node info kind args =>
    have hNe : kind ≠ ``Parser.Command.section := by
      intro hk
      subst hk
      exact hNon info args rfl
    have hEqF : AcornArtifacts.nameEq kind ``Parser.Command.section = false := by
      cases h : AcornArtifacts.nameEq kind ``Parser.Command.section with
      | false => rfl
      | true => exact absurd ((nameEq_iff kind ``Parser.Command.section).mp h) hNe
    simp [admitPrimitivesSection, hEqF]

private theorem admitPrimitivesSection_section_ok_iff (info : SourceInfo) (args : Array Syntax) :
    (admitPrimitivesSection (.node info ``Parser.Command.section args)).isOk = true ↔
      ∃ headerInfo headerArgs kw nameOpt exposeOpt a1 a2 a3,
        args.toList = [.node headerInfo ``Parser.Command.sectionHeader headerArgs, kw, nameOpt] ∧
        headerArgs.toList = [exposeOpt, a1, a2, a3] ∧
        isEmptyOptNode exposeOpt = true := by
  unfold admitPrimitivesSection
  have hSec : AcornArtifacts.nameEq ``Parser.Command.section ``Parser.Command.section = true :=
    (nameEq_iff _ _).mpr rfl
  simp only [hSec, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  cases hArgs : args.toList with
  | nil => simp [Except.isOk, Except.toBool]
  | cons header rest1 =>
    cases rest1 with
    | nil => simp [Except.isOk, Except.toBool]
    | cons kw rest2 =>
      cases rest2 with
      | nil => simp [Except.isOk, Except.toBool]
      | cons nameOpt rest3 =>
        cases rest3 with
        | cons _ _ => simp [Except.isOk, Except.toBool]
        | nil =>
          cases header with
          | missing => simp [Except.isOk, Except.toBool]
          | atom _ _ => simp [Except.isOk, Except.toBool]
          | ident _ _ _ _ => simp [Except.isOk, Except.toBool]
          | node headerInfo headerKind headerArgs =>
            cases hHK : AcornArtifacts.nameEq headerKind ``Parser.Command.sectionHeader with
            | false =>
              have hNe : headerKind ≠ ``Parser.Command.sectionHeader := by
                intro hk
                subst hk
                have hT : AcornArtifacts.nameEq ``Parser.Command.sectionHeader
                    ``Parser.Command.sectionHeader = true := (nameEq_iff _ _).mpr rfl
                rw [hT] at hHK
                contradiction
              simp [hHK, Except.isOk, Except.toBool, hNe]
            | true =>
              have hEq : headerKind = ``Parser.Command.sectionHeader := (nameEq_iff _ _).mp hHK
              subst hEq
              cases hHArgs : headerArgs.toList with
              | nil => simp [hHK, hHArgs, Except.isOk, Except.toBool]
              | cons exposeOpt hr1 =>
                cases hr1 with
                | nil => simp [hHK, hHArgs, Except.isOk, Except.toBool]
                | cons a1 hr2 =>
                  cases hr2 with
                  | nil => simp [hHK, hHArgs, Except.isOk, Except.toBool]
                  | cons a2 hr3 =>
                    cases hr3 with
                    | nil => simp [hHK, hHArgs, Except.isOk, Except.toBool]
                    | cons a3 hr4 =>
                      cases hr4 with
                      | cons _ _ => simp [hHK, hHArgs, Except.isOk, Except.toBool]
                      | nil =>
                        cases hEmpty : isEmptyOptNode exposeOpt with
                        | true =>
                          simp [hHK, hHArgs, hEmpty, Except.isOk, Except.toBool]
                          exact ⟨headerInfo, headerArgs, ⟨rfl, rfl⟩, exposeOpt,
                            ⟨a1, a2, a3, hHArgs⟩, hEmpty⟩
                        | false =>
                          simp [hHK, hHArgs, hEmpty, Except.isOk, Except.toBool]
                          rintro _ _ _ _ rfl _ _ _
                          exact hEmpty

private theorem admitPrimitivesSection_wellFormed_ok_iff
    (info headerInfo : SourceInfo)
    (exposeOpt pubOpt noncompOpt metaOpt kw nameOpt : Syntax) :
    (admitPrimitivesSection (.node info ``Parser.Command.section #[
      .node headerInfo ``Parser.Command.sectionHeader #[exposeOpt, pubOpt, noncompOpt, metaOpt],
      kw, nameOpt])).isOk = true ↔
      isEmptyOptNode exposeOpt = true := by
  rw [admitPrimitivesSection_section_ok_iff]
  constructor
  · rintro ⟨_, _, _, _, _, _, _, _, hA, hHA, hEmpty⟩
    cases hA
    cases hHA
    exact hEmpty
  · intro hEmpty
    exact ⟨headerInfo, #[exposeOpt, pubOpt, noncompOpt, metaOpt], kw, nameOpt,
      exposeOpt, pubOpt, noncompOpt, metaOpt, rfl, rfl, hEmpty⟩

private theorem admitPrimitivesSection_rejects_nonempty_expose
    (info headerInfo : SourceInfo)
    (exposeOpt pubOpt noncompOpt metaOpt kw nameOpt : Syntax)
    (hNonEmpty : isEmptyOptNode exposeOpt = false) :
    (admitPrimitivesSection (.node info ``Parser.Command.section #[
      .node headerInfo ``Parser.Command.sectionHeader #[exposeOpt, pubOpt, noncompOpt, metaOpt],
      kw, nameOpt])).isOk = false := by
  cases hOk : (admitPrimitivesSection (.node info ``Parser.Command.section #[
      .node headerInfo ``Parser.Command.sectionHeader #[exposeOpt, pubOpt, noncompOpt, metaOpt],
      kw, nameOpt])).isOk with
  | false => rfl
  | true =>
    have hE := (admitPrimitivesSection_wellFormed_ok_iff info headerInfo
      exposeOpt pubOpt noncompOpt metaOpt kw nameOpt).mp hOk
    rw [hNonEmpty] at hE
    contradiction

private theorem hasPrefixIn_disjoint_of_prefix (p : Name) (qs : List Name)
    (hDisj : qs.all (fun q => !AcornArtifacts.nameIsPrefixOf p q &&
      !AcornArtifacts.nameIsPrefixOf q p) = true)
    (n : Name) (hpn : AcornArtifacts.nameIsPrefixOf p n = true) :
    hasPrefixIn qs n = false := by
  cases h : hasPrefixIn qs n with
  | false => rfl
  | true =>
    obtain ⟨q, hqMem, hqPref⟩ := (hasPrefixIn_iff qs n).mp h
    have hq := List.all_eq_true.mp hDisj q hqMem
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hq
    have hF := nameIsPrefixOf_disjoint p q hq.1 hq.2 n hpn
    rw [hF] at hqPref
    contradiction

private theorem nameIn_false_of_prefix (p : Name) (xs : List Name)
    (hNo : xs.all (fun x => !AcornArtifacts.nameIsPrefixOf p x) = true)
    (n : Name) (hpn : AcornArtifacts.nameIsPrefixOf p n = true) :
    nameIn xs n = false := by
  cases h : nameIn xs n with
  | false => rfl
  | true =>
    have hx := nameIn_all hNo n h
    simp [hpn] at hx

private theorem nameEq_false_of_prefix (p target : Name)
    (hNo : AcornArtifacts.nameIsPrefixOf p target = false)
    (n : Name) (hpn : AcornArtifacts.nameIsPrefixOf p n = true) :
    AcornArtifacts.nameEq n target = false := by
  cases h : AcornArtifacts.nameEq n target with
  | false => rfl
  | true =>
    have hEq := (nameEq_iff n target).mp h
    subst hEq
    rw [hNo] at hpn
    contradiction

private theorem hasDecisionParent_prefix (root : String) :
    ∀ n : Name, AcornModuleInventory.hasDecisionParent root n = true →
      AcornArtifacts.nameIsPrefixOf (.str .anonymous root) n = true
  | .anonymous, h => by simp [AcornModuleInventory.hasDecisionParent] at h
  | .num _ _, h => by simp [AcornModuleInventory.hasDecisionParent] at h
  | .str .anonymous seg, h => by
    simp only [AcornModuleInventory.hasDecisionParent, beq_iff_eq] at h
    subst h
    simp [AcornArtifacts.nameIsPrefixOf, AcornModuleInventory.nameIsPrefixOf,
      AcornModuleInventory.nameEq]
  | .str (.str p s') seg, h => by
    simp only [AcornModuleInventory.hasDecisionParent, Bool.and_eq_true] at h
    have ih := hasDecisionParent_prefix root (.str p s') h.2
    change (AcornModuleInventory.nameEq (.str .anonymous root) (.str (.str p s') seg) ||
      AcornArtifacts.nameIsPrefixOf (.str .anonymous root) (.str p s')) = true
    simp [ih]
  | .str (.num _ _) _, h => by simp [AcornModuleInventory.hasDecisionParent] at h

private theorem isProofDecisionRegistry_prefix (n : Name)
    (h : AcornModuleInventory.isProofDecisionRegistry n = true) :
    AcornArtifacts.nameIsPrefixOf `AcornVerif n = true ∨
      AcornArtifacts.nameIsPrefixOf `AcornContractsVerif n = true := by
  cases n with
  | anonymous => simp [AcornModuleInventory.isProofDecisionRegistry] at h
  | num _ _ => simp [AcornModuleInventory.isProofDecisionRegistry] at h
  | str parent seg =>
    by_cases hDec : seg = "Decisions"
    · subst hDec
      simp only [AcornModuleInventory.isProofDecisionRegistry, Bool.and_eq_true,
        List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true] at h
      rcases h.1 with h1 | h2
      · left
        have hp := hasDecisionParent_prefix "AcornVerif" parent h1
        simp [AcornArtifacts.nameIsPrefixOf, AcornModuleInventory.nameIsPrefixOf, hp]
      · right
        have hp := hasDecisionParent_prefix "AcornContractsVerif" parent h2
        simp [AcornArtifacts.nameIsPrefixOf, AcornModuleInventory.nameIsPrefixOf, hp]
    · unfold AcornModuleInventory.isProofDecisionRegistry at h
      split at h
      · rename_i p' heq
        cases heq
        exact absurd rfl hDec
      · cases h

private theorem rootSegString_of_prefix (s : String) :
    ∀ n : Name, AcornArtifacts.nameIsPrefixOf (.str .anonymous s) n = true →
      AcornArtifacts.rootSegString n = s
  | .anonymous, h => by
    simp [AcornArtifacts.nameIsPrefixOf, AcornModuleInventory.nameIsPrefixOf,
      AcornModuleInventory.nameEq] at h
  | .str .anonymous seg, h => by
    simp only [AcornArtifacts.nameIsPrefixOf, AcornModuleInventory.nameIsPrefixOf,
      AcornModuleInventory.nameEq, Bool.and_true, Bool.or_false, beq_iff_eq] at h
    simpa [AcornArtifacts.rootSegString] using h.symm
  | .str (.str p t) _, h => by
    simp only [AcornArtifacts.nameIsPrefixOf, AcornModuleInventory.nameIsPrefixOf,
      AcornModuleInventory.nameEq, Bool.and_false, Bool.false_or] at h
    simpa [AcornArtifacts.rootSegString] using rootSegString_of_prefix s (.str p t) h
  | .str (.num p k) _, h => by
    simp only [AcornArtifacts.nameIsPrefixOf, AcornModuleInventory.nameIsPrefixOf,
      AcornModuleInventory.nameEq, Bool.and_false, Bool.false_or] at h
    simpa [AcornArtifacts.rootSegString] using rootSegString_of_prefix s (.num p k) h
  | .num p _, h => by
    simp only [AcornArtifacts.nameIsPrefixOf, AcornModuleInventory.nameIsPrefixOf,
      AcornModuleInventory.nameEq, Bool.false_or] at h
    simpa [AcornArtifacts.rootSegString] using rootSegString_of_prefix s p h

private theorem isProofOnlyModule_false_of_contracts_or_primitives (imported : Name)
    (hImp : AcornArtifacts.nameIsPrefixOf `AcornContracts imported = true ∨
      AcornArtifacts.nameIsPrefixOf `AcornPrimitives imported = true) :
    isProofOnlyModule imported = false := by
  unfold isProofOnlyModule AcornArtifacts.isProofOnlyModule
  rcases hImp with hC | hP
  · have hRoot := rootSegString_of_prefix "AcornContracts" imported hC
    have hNoPref := hasPrefixIn_disjoint_of_prefix `AcornContracts
      AcornArtifacts.proofOnlyModulePrefixes (by decide) imported hC
    have hEnd : AcornArtifacts.endsWithChars "AcornContracts".toList "Verif".toList = false := by
      decide
    rw [hRoot]
    exact Bool.or_eq_false_iff.mpr ⟨hNoPref, hEnd⟩
  · have hRoot := rootSegString_of_prefix "AcornPrimitives" imported hP
    have hNoPref := hasPrefixIn_disjoint_of_prefix `AcornPrimitives
      AcornArtifacts.proofOnlyModulePrefixes (by decide) imported hP
    have hEnd : AcornArtifacts.endsWithChars "AcornPrimitives".toList "Verif".toList = false := by
      decide
    rw [hRoot]
    exact Bool.or_eq_false_iff.mpr ⟨hNoPref, hEnd⟩

private theorem importAllowed_primitives_iff (owner imported : Name)
    (hOwner : AcornArtifacts.nameIsPrefixOf `AcornPrimitives owner = true)
    (hNotDec : AcornModuleInventory.isDecisionRegistry owner = false) :
    importAllowed owner imported = true ↔
      AcornArtifacts.nameIsPrefixOf `Init imported = true ∨
        (AcornModuleInventory.isDecisionRegistry imported = false ∧
          (AcornArtifacts.nameIsPrefixOf `AcornContracts imported = true ∨
            AcornArtifacts.nameIsPrefixOf `AcornPrimitives imported = true)) := by
  have hNotGen : generatorOnly owner = false :=
    nameIn_false_of_prefix `AcornPrimitives
      [`AcornWorlds.Certificate, `AcornWorlds.CertificateSearch, `AcornWorlds.CertificateDriver]
      (by decide) owner hOwner
  have hNotPrf : proofOwner owner = false :=
    hasPrefixIn_disjoint_of_prefix `AcornPrimitives [`AcornVerif, `AcornContractsVerif]
      (by decide) owner hOwner
  have hNotArc : archiveOwner owner = false :=
    nameIsPrefixOf_disjoint `AcornPrimitives `AcornRung1Archive (by decide) (by decide) owner hOwner
  have hNotWA : AcornArtifacts.nameEq owner `Entry.WireAgent = false :=
    nameEq_false_of_prefix `AcornPrimitives `Entry.WireAgent (by decide) owner hOwner
  have hNotEF : AcornArtifacts.nameEq owner `Entry.Forever = false :=
    nameEq_false_of_prefix `AcornPrimitives `Entry.Forever (by decide) owner hOwner
  have hNotHF : AcornArtifacts.nameEq owner `Acorn.Host.Forever = false :=
    nameEq_false_of_prefix `AcornPrimitives `Acorn.Host.Forever (by decide) owner hOwner
  have hNotCandEntry : isCandidateEntry owner = false :=
    nameIsPrefixOf_disjoint `AcornPrimitives `Entry.Candidate (by decide) (by decide) owner hOwner
  have hNotBoot : nativeBootstrap owner = false := by
    have h1 := nameIsPrefixOf_disjoint `AcornPrimitives `NativeApp (by decide) (by decide) owner hOwner
    have h2 := nameIsPrefixOf_disjoint `AcornPrimitives `Entry (by decide) (by decide) owner hOwner
    simp [nativeBootstrap, entry, h1, h2]
  have hNotTr : wireTransportOwner owner = false :=
    nameIsPrefixOf_disjoint `AcornPrimitives `Acorn.Host.Wire (by decide) (by decide) owner hOwner
  have hNotC1 : AcornArtifacts.nameEq owner `Acorn.Constants = false :=
    nameEq_false_of_prefix `AcornPrimitives `Acorn.Constants (by decide) owner hOwner
  have hNotC2 : AcornArtifacts.nameEq owner `AcornContracts.Constants = false :=
    nameEq_false_of_prefix `AcornPrimitives `AcornContracts.Constants (by decide) owner hOwner
  have hNotHost : AcornArtifacts.nameIsPrefixOf `Acorn.Host owner = false :=
    nameIsPrefixOf_disjoint `AcornPrimitives `Acorn.Host (by decide) (by decide) owner hOwner
  have hNotWorlds : AcornArtifacts.nameIsPrefixOf `AcornWorlds owner = false :=
    nameIsPrefixOf_disjoint `AcornPrimitives `AcornWorlds (by decide) (by decide) owner hOwner
  have hNotComp : nameIn compositionRoots.toList owner = false :=
    nameIn_false_of_prefix `AcornPrimitives compositionRoots.toList (by decide) owner hOwner
  have hNotCandMod : isCandidateModule owner = false := by
    cases hC : isCandidateModule owner with
    | false => rfl
    | true =>
      rcases isCandidateModule_prefix owner hC with h1 | h2 | h3
      · have hNo := nameIsPrefixOf_disjoint `AcornPrimitives `AcornCandidate
          (by decide) (by decide) owner hOwner
        rw [hNo] at h1; contradiction
      · have hNo := nameIsPrefixOf_disjoint `AcornPrimitives `Acorn.Candidate
          (by decide) (by decide) owner hOwner
        rw [hNo] at h2; contradiction
      · have hNo := nameIsPrefixOf_disjoint `AcornPrimitives `AcornAgentV2
          (by decide) (by decide) owner hOwner
        rw [hNo] at h3; contradiction
  have hNotContracts : AcornArtifacts.nameIsPrefixOf `AcornContracts owner = false :=
    nameIsPrefixOf_disjoint `AcornPrimitives `AcornContracts (by decide) (by decide) owner hOwner
  cases hInit : AcornArtifacts.nameIsPrefixOf `Init imported with
  | true =>
    unfold importAllowed
    simp [hInit]
  | false =>
    cases hDR : AcornModuleInventory.isDecisionRegistry imported with
    | true =>
      unfold importAllowed
      simp [hInit, hDR]
    | false =>
      cases hPDR : AcornModuleInventory.isProofDecisionRegistry imported with
      | true =>
        unfold importAllowed
        simp only [hInit, hDR, hPDR, Bool.false_eq_true, ↓reduceIte, false_or, true_and,
          false_iff, not_or]
        rcases isProofDecisionRegistry_prefix imported hPDR with hV | hCV
        · exact ⟨by
            intro hC
            have hNo := nameIsPrefixOf_disjoint `AcornVerif `AcornContracts
              (by decide) (by decide) imported hV
            rw [hNo] at hC; contradiction,
          by
            intro hP
            have hNo := nameIsPrefixOf_disjoint `AcornVerif `AcornPrimitives
              (by decide) (by decide) imported hV
            rw [hNo] at hP; contradiction⟩
        · exact ⟨by
            intro hC
            have hNo := nameIsPrefixOf_disjoint `AcornContractsVerif `AcornContracts
              (by decide) (by decide) imported hCV
            rw [hNo] at hC; contradiction,
          by
            intro hP
            have hNo := nameIsPrefixOf_disjoint `AcornContractsVerif `AcornPrimitives
              (by decide) (by decide) imported hCV
            rw [hNo] at hP; contradiction⟩
      | false =>
        cases hStd : AcornArtifacts.nameIsPrefixOf `Std imported with
        | true =>
          unfold importAllowed
          rw [hInit, hDR, hPDR, hNotDec, hNotGen, hNotPrf, hNotArc, hNotWA, hNotEF, hNotHF,
            hNotCandEntry, hNotBoot, hNotTr, hNotC1, hNotC2, hStd]
          have hNoC := nameIsPrefixOf_disjoint `Std `AcornContracts (by decide) (by decide) imported hStd
          have hNoP := nameIsPrefixOf_disjoint `Std `AcornPrimitives (by decide) (by decide) imported hStd
          simp [hNotHost, hNotWorlds, hNotComp, hNoC, hNoP]
        | false =>
          cases hExec : executingPrefix imported with
          | false =>
            unfold importAllowed
            rw [hInit, hDR, hPDR, hNotDec, hNotGen, hNotPrf, hNotArc, hNotWA, hNotEF, hNotHF,
              hNotCandEntry, hNotBoot, hNotTr, hNotC1, hNotC2, hStd, hExec]
            simp only [Bool.false_and, Bool.or_self, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
              false_or, true_and, false_iff, not_or]
            exact ⟨by
              intro hC
              have hE : executingPrefix imported = true := by
                simp [executingPrefix, hasPrefixIn, AcornArtifacts.hasPrefixIn, hC]
              rw [hE] at hExec; contradiction,
            by
              intro hP
              have hE : executingPrefix imported = true := by
                simp [executingPrefix, hasPrefixIn, AcornArtifacts.hasPrefixIn, hP]
              rw [hE] at hExec; contradiction⟩
          | true =>
            cases hCandImp : isCandidateModule imported with
            | true =>
              unfold importAllowed
              rw [hInit, hDR, hPDR, hNotDec, hNotGen, hNotPrf, hNotArc, hNotWA, hNotEF, hNotHF,
                hNotCandEntry, hNotBoot, hNotTr, hNotC1, hNotC2, hStd, hExec, hNotCandMod, hCandImp]
              simp only [Bool.false_and, Bool.or_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                false_or, true_and, false_iff, not_or]
              rcases isCandidateModule_prefix imported hCandImp with h1 | h2 | h3
              · exact ⟨by
                  intro hC
                  have hNo := nameIsPrefixOf_disjoint `AcornCandidate `AcornContracts
                    (by decide) (by decide) imported h1
                  rw [hNo] at hC; contradiction,
                by
                  intro hP
                  have hNo := nameIsPrefixOf_disjoint `AcornCandidate `AcornPrimitives
                    (by decide) (by decide) imported h1
                  rw [hNo] at hP; contradiction⟩
              · exact ⟨by
                  intro hC
                  have hNo := nameIsPrefixOf_disjoint `Acorn.Candidate `AcornContracts
                    (by decide) (by decide) imported h2
                  rw [hNo] at hC; contradiction,
                by
                  intro hP
                  have hNo := nameIsPrefixOf_disjoint `Acorn.Candidate `AcornPrimitives
                    (by decide) (by decide) imported h2
                  rw [hNo] at hP; contradiction⟩
              · exact ⟨by
                  intro hC
                  have hNo := nameIsPrefixOf_disjoint `AcornAgentV2 `AcornContracts
                    (by decide) (by decide) imported h3
                  rw [hNo] at hC; contradiction,
                by
                  intro hP
                  have hNo := nameIsPrefixOf_disjoint `AcornAgentV2 `AcornPrimitives
                    (by decide) (by decide) imported h3
                  rw [hNo] at hP; contradiction⟩
            | false =>
              unfold importAllowed
              rw [hInit, hDR, hPDR, hNotDec, hNotGen, hNotPrf, hNotArc, hNotWA, hNotEF, hNotHF,
                hNotCandEntry, hNotBoot, hNotTr, hNotC1, hNotC2, hStd, hExec, hNotCandMod,
                hCandImp, hNotContracts, hOwner]
              simp only [Bool.false_and, Bool.or_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', false_or, true_and]
              constructor
              · intro h
                exact h.1
              · intro hNs
                refine ⟨hNs, ?_⟩
                rcases hNs with hC | hP
                · have h1 := nameIsPrefixOf_disjoint `AcornContracts `Acorn.Host
                    (by decide) (by decide) imported hC
                  have h2 := nameIsPrefixOf_disjoint `AcornContracts `Acorn.Handcrafted
                    (by decide) (by decide) imported hC
                  simp [quarantined, h1, h2]
                · have h1 := nameIsPrefixOf_disjoint `AcornPrimitives `Acorn.Host
                    (by decide) (by decide) imported hP
                  have h2 := nameIsPrefixOf_disjoint `AcornPrimitives `Acorn.Handcrafted
                    (by decide) (by decide) imported hP
                  simp [quarantined, h1, h2]

private theorem moduleTier?_primitives_owner (owner : Name)
    (hOwner : AcornArtifacts.nameIsPrefixOf `AcornPrimitives owner = true) :
    AcornModuleInventory.moduleTier? (some `«acorn-primitives») owner = some .primitivesExec := by
  have hNotBoot : AcornArtifacts.nameEq owner `Bootstrap = false :=
    nameEq_false_of_prefix `AcornPrimitives `Bootstrap (by decide) owner hOwner
  have hNotTools : AcornArtifacts.nameIsPrefixOf `AcornTools owner = false :=
    nameIsPrefixOf_disjoint `AcornPrimitives `AcornTools (by decide) (by decide) owner hOwner
  have hNotTooling : AcornModuleInventory.isToolingModule owner = false := by
    simp [AcornModuleInventory.isToolingModule, hNotBoot, hNotTools,
      AcornArtifacts.nameEq, AcornArtifacts.nameIsPrefixOf] at *
  simp [AcornModuleInventory.moduleTier?, hNotTooling,
    AcornModuleInventory.workspacePackageTier?, AcornModuleInventory.nameEq]

private theorem importAllowedFor_primitives_iff
    (owner : Name) (importedPkg? : Option Name) (imported : Name)
    (hOwner : AcornArtifacts.nameIsPrefixOf `AcornPrimitives owner = true)
    (hNotDec : AcornModuleInventory.isDecisionRegistry owner = false) :
    importAllowedFor (some `«acorn-primitives») owner importedPkg? imported = true ↔
      AcornArtifacts.nameIsPrefixOf `Init imported = true ∨
        (AcornModuleInventory.isDecisionRegistry imported = false ∧
          (AcornArtifacts.nameIsPrefixOf `AcornContracts imported = true ∨
            AcornArtifacts.nameIsPrefixOf `AcornPrimitives imported = true) ∧
          (AcornModuleInventory.moduleTier? importedPkg? imported = some .contractsExec ∨
            AcornModuleInventory.moduleTier? importedPkg? imported = some .primitivesExec)) := by
  cases hImp : importAllowed owner imported with
  | false =>
    unfold importAllowedFor
    rw [hImp]
    simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true, false_iff]
    intro hRhs
    have hAllow : importAllowed owner imported = true := by
      apply (importAllowed_primitives_iff owner imported hOwner hNotDec).mpr
      rcases hRhs with hInit | ⟨hDR, hNs, _⟩
      · exact Or.inl hInit
      · exact Or.inr ⟨hDR, hNs⟩
    rw [hAllow] at hImp
    contradiction
  | true =>
    cases hInit : AcornArtifacts.nameIsPrefixOf `Init imported with
    | true =>
      unfold importAllowedFor
      simp [hImp, hInit]
    | false =>
      have hAllowRhs := (importAllowed_primitives_iff owner imported hOwner hNotDec).mp hImp
      rcases hAllowRhs with hInitT | ⟨hDRImp, hNs⟩
      · rw [hInit] at hInitT
        contradiction
      · have hOwnerTier := moduleTier?_primitives_owner owner hOwner
        have hNotQuarOwner : quarantined owner = false := by
          have h1 := nameIsPrefixOf_disjoint `AcornPrimitives `Acorn.Host
            (by decide) (by decide) owner hOwner
          have h2 := nameIsPrefixOf_disjoint `AcornPrimitives `Acorn.Handcrafted
            (by decide) (by decide) owner hOwner
          simp [quarantined, h1, h2]
        have hNotBootOwner : nativeBootstrap owner = false := by
          have h1 := nameIsPrefixOf_disjoint `AcornPrimitives `NativeApp
            (by decide) (by decide) owner hOwner
          have h2 := nameIsPrefixOf_disjoint `AcornPrimitives `Entry
            (by decide) (by decide) owner hOwner
          simp [nativeBootstrap, entry, h1, h2]
        have hNotQuarImp : quarantined imported = false := by
          rcases hNs with hC | hP
          · have h1 := nameIsPrefixOf_disjoint `AcornContracts `Acorn.Host
              (by decide) (by decide) imported hC
            have h2 := nameIsPrefixOf_disjoint `AcornContracts `Acorn.Handcrafted
              (by decide) (by decide) imported hC
            simp [quarantined, h1, h2]
          · have h1 := nameIsPrefixOf_disjoint `AcornPrimitives `Acorn.Host
              (by decide) (by decide) imported hP
            have h2 := nameIsPrefixOf_disjoint `AcornPrimitives `Acorn.Handcrafted
              (by decide) (by decide) imported hP
            simp [quarantined, h1, h2]
        have hNotBootImp : nativeBootstrap imported = false := by
          rcases hNs with hC | hP
          · have h1 := nameIsPrefixOf_disjoint `AcornContracts `NativeApp
              (by decide) (by decide) imported hC
            have h2 := nameIsPrefixOf_disjoint `AcornContracts `Entry
              (by decide) (by decide) imported hC
            simp [nativeBootstrap, entry, h1, h2]
          · have h1 := nameIsPrefixOf_disjoint `AcornPrimitives `NativeApp
              (by decide) (by decide) imported hP
            have h2 := nameIsPrefixOf_disjoint `AcornPrimitives `Entry
              (by decide) (by decide) imported hP
            simp [nativeBootstrap, entry, h1, h2]
        have hNotStdImp : AcornArtifacts.nameIsPrefixOf `Std imported = false := by
          rcases hNs with hC | hP
          · exact nameIsPrefixOf_disjoint `AcornContracts `Std (by decide) (by decide) imported hC
          · exact nameIsPrefixOf_disjoint `AcornPrimitives `Std (by decide) (by decide) imported hP
        have hNotProofImp : isProofOnlyModule imported = false :=
          isProofOnlyModule_false_of_contracts_or_primitives imported hNs
        have hNotCandImp : isCandidateModule imported = false := by
          cases hC : isCandidateModule imported with
          | false => rfl
          | true =>
            rcases isCandidateModule_prefix imported hC with h1 | h2 | h3
            · rcases hNs with hCon | hPr
              · have hNo := nameIsPrefixOf_disjoint `AcornContracts `AcornCandidate
                  (by decide) (by decide) imported hCon
                rw [hNo] at h1; contradiction
              · have hNo := nameIsPrefixOf_disjoint `AcornPrimitives `AcornCandidate
                  (by decide) (by decide) imported hPr
                rw [hNo] at h1; contradiction
            · rcases hNs with hCon | hPr
              · have hNo := nameIsPrefixOf_disjoint `AcornContracts `Acorn.Candidate
                  (by decide) (by decide) imported hCon
                rw [hNo] at h2; contradiction
              · have hNo := nameIsPrefixOf_disjoint `AcornPrimitives `Acorn.Candidate
                  (by decide) (by decide) imported hPr
                rw [hNo] at h2; contradiction
            · rcases hNs with hCon | hPr
              · have hNo := nameIsPrefixOf_disjoint `AcornContracts `AcornAgentV2
                  (by decide) (by decide) imported hCon
                rw [hNo] at h3; contradiction
              · have hNo := nameIsPrefixOf_disjoint `AcornPrimitives `AcornAgentV2
                  (by decide) (by decide) imported hPr
                rw [hNo] at h3; contradiction
        unfold importAllowedFor
        rw [hImp, hInit, hNotDec, hOwnerTier]
        cases hTierImp : AcornModuleInventory.moduleTier? importedPkg? imported with
        | none =>
          simp [isCandidateOwner, hTierImp, hNotQuarOwner, hNotBootOwner, hNotQuarImp,
            hNotBootImp, hNotStdImp, hNotProofImp, hNotCandImp, isPureTier,
            AcornModuleInventory.WorkspacePackageTier.isExecuting]
        | some t =>
          cases t <;>
            simp [isCandidateOwner, hTierImp, hNotQuarOwner, hNotBootOwner, hNotQuarImp,
              hNotBootImp, hNotStdImp, hNotProofImp, hNotCandImp, tierImportAllowed, hDRImp, hNs]

private theorem importAllowedFor_primitives_decision_iff
    (owner : Name) (importedPkg? : Option Name) (imported : Name)
    (hOwner : AcornArtifacts.nameIsPrefixOf `AcornPrimitives owner = true)
    (hDec : AcornModuleInventory.isDecisionRegistry owner = true) :
    importAllowedFor (some `«acorn-primitives») owner importedPkg? imported = true ↔
      AcornArtifacts.nameIsPrefixOf `Init imported = true ∨
        (AcornModuleInventory.isDecisionRegistry imported = false ∧
          AcornModuleInventory.isProofDecisionRegistry imported = false ∧
          executingPrefix imported = true ∧
          (AcornModuleInventory.moduleTier? importedPkg? imported = some .contractsExec ∨
            AcornModuleInventory.moduleTier? importedPkg? imported = some .primitivesExec)) := by
  have hOwnerTier := moduleTier?_primitives_owner owner hOwner
  cases hInit : AcornArtifacts.nameIsPrefixOf `Init imported with
  | true =>
    have hImp : importAllowed owner imported = true := by
      unfold importAllowed
      simp [hInit]
    unfold importAllowedFor
    simp [hImp, hInit]
  | false =>
    cases hDR : AcornModuleInventory.isDecisionRegistry imported with
    | true =>
      have hImp : importAllowed owner imported = false := by
        unfold importAllowed
        simp [hInit, hDR]
      unfold importAllowedFor
      simp [hImp]
    | false =>
      cases hPDR : AcornModuleInventory.isProofDecisionRegistry imported with
      | true =>
        have hImp : importAllowed owner imported = false := by
          unfold importAllowed
          simp [hInit, hDR, hPDR]
        unfold importAllowedFor
        simp [hImp]
      | false =>
        have hImpEq : importAllowed owner imported =
            (executingPrefix imported || nameIn [`Regula.Contract, `Regula.Decision] imported) := by
          unfold importAllowed
          simp [hInit, hDR, hPDR, hDec]
        cases hExec : executingPrefix imported with
        | false =>
          cases hReg : nameIn [`Regula.Contract, `Regula.Decision] imported with
          | false =>
            have hImp : importAllowed owner imported = false := by
              rw [hImpEq, hExec, hReg]; rfl
            unfold importAllowedFor
            simp [hImp]
          | true =>
            have hImp : importAllowed owner imported = true := by
              rw [hImpEq, hExec, hReg]; rfl
            unfold importAllowedFor
            rw [hImp, hInit, hDec, hOwnerTier]
            cases AcornModuleInventory.moduleTier? importedPkg? imported <;>
              simp [hReg]
        | true =>
          have hImp : importAllowed owner imported = true := by
            rw [hImpEq, hExec]; rfl
          have hNotReg : nameIn [`Regula.Contract, `Regula.Decision] imported = false := by
            cases hR : nameIn [`Regula.Contract, `Regula.Decision] imported with
            | false => rfl
            | true =>
              have hMem := (nameIn_iff _ imported).mp hR
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
              rcases hMem with rfl | rfl <;> exact absurd hExec (by decide)
          unfold importAllowedFor
          rw [hImp, hInit, hDec, hOwnerTier]
          cases AcornModuleInventory.moduleTier? importedPkg? imported with
          | none => simp
          | some t =>
            cases t <;> simp [tierImportAllowed, hNotReg]

private theorem importAllowedFor_primitives_admits_init
    (owner : Name) (importedPkg? : Option Name) (imported : Name)
    (hOwner : AcornArtifacts.nameIsPrefixOf `AcornPrimitives owner = true)
    (hInit : AcornArtifacts.nameIsPrefixOf `Init imported = true) :
    importAllowedFor (some `«acorn-primitives») owner importedPkg? imported = true := by
  cases hDec : AcornModuleInventory.isDecisionRegistry owner with
  | false =>
    exact (importAllowedFor_primitives_iff owner importedPkg? imported hOwner hDec).mpr
      (Or.inl hInit)
  | true =>
    exact (importAllowedFor_primitives_decision_iff owner importedPkg? imported hOwner hDec).mpr
      (Or.inl hInit)

private theorem importAllowedFor_primitives_admits_contracts
    (owner imported : Name)
    (hOwner : AcornArtifacts.nameIsPrefixOf `AcornPrimitives owner = true)
    (hImp : AcornArtifacts.nameIsPrefixOf `AcornContracts imported = true)
    (hImpNotDec : AcornModuleInventory.isDecisionRegistry imported = false) :
    importAllowedFor (some `«acorn-primitives») owner
      (some `«acorn-contracts-exec») imported = true := by
  have hNotBoot : AcornArtifacts.nameEq imported `Bootstrap = false :=
    nameEq_false_of_prefix `AcornContracts `Bootstrap (by decide) imported hImp
  have hNotTools : AcornArtifacts.nameIsPrefixOf `AcornTools imported = false :=
    nameIsPrefixOf_disjoint `AcornContracts `AcornTools (by decide) (by decide) imported hImp
  have hNotTooling : AcornModuleInventory.isToolingModule imported = false := by
    simp [AcornModuleInventory.isToolingModule, hNotBoot, hNotTools,
      AcornArtifacts.nameEq, AcornArtifacts.nameIsPrefixOf] at *
  have hTier : AcornModuleInventory.moduleTier? (some `«acorn-contracts-exec») imported =
      some .contractsExec := by
    simp [AcornModuleInventory.moduleTier?, hNotTooling,
      AcornModuleInventory.workspacePackageTier?, AcornModuleInventory.nameEq]
  cases hDec : AcornModuleInventory.isDecisionRegistry owner with
  | false =>
    exact (importAllowedFor_primitives_iff owner (some `«acorn-contracts-exec») imported
      hOwner hDec).mpr (Or.inr ⟨hImpNotDec, Or.inl hImp, Or.inl hTier⟩)
  | true =>
    have hPDR : AcornModuleInventory.isProofDecisionRegistry imported = false := by
      cases hP : AcornModuleInventory.isProofDecisionRegistry imported with
      | false => rfl
      | true =>
        rcases isProofDecisionRegistry_prefix imported hP with hV | hCV
        · have hNo := nameIsPrefixOf_disjoint `AcornContracts `AcornVerif
            (by decide) (by decide) imported hImp
          rw [hNo] at hV; contradiction
        · have hNo := nameIsPrefixOf_disjoint `AcornContracts `AcornContractsVerif
            (by decide) (by decide) imported hImp
          rw [hNo] at hCV; contradiction
    have hExec : executingPrefix imported = true := by
      unfold executingPrefix
      exact (hasPrefixIn_iff _ imported).mpr ⟨`AcornContracts, by simp, hImp⟩
    exact (importAllowedFor_primitives_decision_iff owner (some `«acorn-contracts-exec») imported
      hOwner hDec).mpr (Or.inr ⟨hImpNotDec, hPDR, hExec, Or.inl hTier⟩)

private theorem importAllowedFor_primitives_admits_self
    (owner imported : Name)
    (hOwner : AcornArtifacts.nameIsPrefixOf `AcornPrimitives owner = true)
    (hImp : AcornArtifacts.nameIsPrefixOf `AcornPrimitives imported = true)
    (hImpNotDec : AcornModuleInventory.isDecisionRegistry imported = false) :
    importAllowedFor (some `«acorn-primitives») owner
      (some `«acorn-primitives») imported = true := by
  cases hDec : AcornModuleInventory.isDecisionRegistry owner with
  | false =>
    exact (importAllowedFor_primitives_iff owner (some `«acorn-primitives») imported hOwner hDec).mpr
      (Or.inr ⟨hImpNotDec, Or.inr hImp, Or.inr (moduleTier?_primitives_owner imported hImp)⟩)
  | true =>
    have hPDR : AcornModuleInventory.isProofDecisionRegistry imported = false := by
      cases hP : AcornModuleInventory.isProofDecisionRegistry imported with
      | false => rfl
      | true =>
        rcases isProofDecisionRegistry_prefix imported hP with hV | hCV
        · have hNo := nameIsPrefixOf_disjoint `AcornPrimitives `AcornVerif
            (by decide) (by decide) imported hImp
          rw [hNo] at hV; contradiction
        · have hNo := nameIsPrefixOf_disjoint `AcornPrimitives `AcornContractsVerif
            (by decide) (by decide) imported hImp
          rw [hNo] at hCV; contradiction
    have hExec : executingPrefix imported = true := by
      unfold executingPrefix
      exact (hasPrefixIn_iff _ imported).mpr ⟨`AcornPrimitives, by simp, hImp⟩
    exact (importAllowedFor_primitives_decision_iff owner (some `«acorn-primitives») imported
      hOwner hDec).mpr
      (Or.inr ⟨hImpNotDec, hPDR, hExec, Or.inr (moduleTier?_primitives_owner imported hImp)⟩)

private theorem importAllowedFor_primitives_tier_or_init
    (owner : Name) (importedPkg? : Option Name) (imported : Name)
    (hOwner : AcornArtifacts.nameIsPrefixOf `AcornPrimitives owner = true)
    (hAllow : importAllowedFor (some `«acorn-primitives») owner importedPkg? imported = true) :
    AcornArtifacts.nameIsPrefixOf `Init imported = true ∨
      AcornModuleInventory.moduleTier? importedPkg? imported = some .contractsExec ∨
      AcornModuleInventory.moduleTier? importedPkg? imported = some .primitivesExec := by
  cases hDec : AcornModuleInventory.isDecisionRegistry owner with
  | false =>
    rcases (importAllowedFor_primitives_iff owner importedPkg? imported hOwner hDec).mp hAllow with
      hInit | ⟨_, _, hT⟩
    · exact Or.inl hInit
    · exact Or.inr hT
  | true =>
    rcases (importAllowedFor_primitives_decision_iff owner importedPkg? imported hOwner hDec).mp
        hAllow with hInit | ⟨_, _, _, hT⟩
    · exact Or.inl hInit
    · exact Or.inr hT

private theorem importAllowedFor_primitives_rejects_none_tier
    (owner : Name) (importedPkg? : Option Name) (imported : Name)
    (hOwner : AcornArtifacts.nameIsPrefixOf `AcornPrimitives owner = true)
    (hNotInit : AcornArtifacts.nameIsPrefixOf `Init imported = false)
    (hTier : AcornModuleInventory.moduleTier? importedPkg? imported = none) :
    importAllowedFor (some `«acorn-primitives») owner importedPkg? imported = false := by
  cases hAllow : importAllowedFor (some `«acorn-primitives») owner importedPkg? imported with
  | false => rfl
  | true =>
    rcases importAllowedFor_primitives_tier_or_init owner importedPkg? imported hOwner hAllow with
      hInit | hC | hP
    · rw [hNotInit] at hInit; contradiction
    · rw [hTier] at hC; cases hC
    · rw [hTier] at hP; cases hP

private theorem importAllowedFor_primitives_rejects_regula
    (owner : Name) (importedPkg? : Option Name) (imported : Name)
    (hOwner : AcornArtifacts.nameIsPrefixOf `AcornPrimitives owner = true)
    (hReg : imported = `Regula.Contract ∨ imported = `Regula.Decision) :
    importAllowedFor (some `«acorn-primitives») owner importedPkg? imported = false := by
  cases hAllow : importAllowedFor (some `«acorn-primitives») owner importedPkg? imported with
  | false => rfl
  | true =>
    cases hDec : AcornModuleInventory.isDecisionRegistry owner with
    | false =>
      rcases (importAllowedFor_primitives_iff owner importedPkg? imported hOwner hDec).mp hAllow with
        hInit | ⟨_, hNs, _⟩
      · rcases hReg with rfl | rfl <;> exact absurd hInit (by decide)
      · rcases hNs with hC | hP
        · rcases hReg with rfl | rfl <;> exact absurd hC (by decide)
        · rcases hReg with rfl | rfl <;> exact absurd hP (by decide)
    | true =>
      rcases (importAllowedFor_primitives_decision_iff owner importedPkg? imported hOwner hDec).mp
          hAllow with hInit | ⟨_, _, hExec, _⟩
      · rcases hReg with rfl | rfl <;> exact absurd hInit (by decide)
      · rcases hReg with rfl | rfl <;> exact absurd hExec (by decide)

private theorem importAllowedFor_primitives_rejects_other_tiers
    (owner : Name) (importedPkg? : Option Name) (imported : Name)
    (tier : AcornModuleInventory.WorkspacePackageTier)
    (hOwner : AcornArtifacts.nameIsPrefixOf `AcornPrimitives owner = true)
    (hNotInit : AcornArtifacts.nameIsPrefixOf `Init imported = false)
    (hTier : AcornModuleInventory.moduleTier? importedPkg? imported = some tier)
    (hNotContracts : tier ≠ .contractsExec)
    (hNotPrims : tier ≠ .primitivesExec) :
    importAllowedFor (some `«acorn-primitives») owner importedPkg? imported = false := by
  cases hAllow : importAllowedFor (some `«acorn-primitives») owner importedPkg? imported with
  | false => rfl
  | true =>
    rcases importAllowedFor_primitives_tier_or_init owner importedPkg? imported hOwner hAllow with
      hInit | hC | hP
    · rw [hNotInit] at hInit; contradiction
    · rw [hTier] at hC
      cases hC
      exact absurd rfl hNotContracts
    · rw [hTier] at hP
      cases hP
      exact absurd rfl hNotPrims

private theorem importAllowedFor_primitives_rejects_other_packages
    (owner pkg imported : Name)
    (hOwner : AcornArtifacts.nameIsPrefixOf `AcornPrimitives owner = true)
    (hNotInit : AcornArtifacts.nameIsPrefixOf `Init imported = false)
    (hNotContractsPkg : pkg ≠ `«acorn-contracts-exec»)
    (hNotPrimsPkg : pkg ≠ `«acorn-primitives»)
    (hNotAcornPkg : pkg ≠ `acorn) :
    importAllowedFor (some `«acorn-primitives») owner (some pkg) imported = false := by
  cases hAllow : importAllowedFor (some `«acorn-primitives») owner (some pkg) imported with
  | false => rfl
  | true =>
    have hRhs := importAllowedFor_primitives_tier_or_init owner (some pkg) imported hOwner hAllow
    rcases hRhs with hInit | hT
    · rw [hNotInit] at hInit; contradiction
    · have hNeAcorn : AcornModuleInventory.nameEq pkg `acorn = false := by
        cases h : AcornModuleInventory.nameEq pkg `acorn with
        | false => rfl
        | true => exact absurd ((nameEq_iff pkg `acorn).mp h) hNotAcornPkg
      have hNeCon : AcornModuleInventory.nameEq pkg `«acorn-contracts-exec» = false := by
        cases h : AcornModuleInventory.nameEq pkg `«acorn-contracts-exec» with
        | false => rfl
        | true => exact absurd ((nameEq_iff pkg `«acorn-contracts-exec»).mp h) hNotContractsPkg
      have hNePr : AcornModuleInventory.nameEq pkg `«acorn-primitives» = false := by
        cases h : AcornModuleInventory.nameEq pkg `«acorn-primitives» with
        | false => rfl
        | true => exact absurd ((nameEq_iff pkg `«acorn-primitives»).mp h) hNotPrimsPkg
      have hNotExecTier :
          AcornModuleInventory.moduleTier? (some pkg) imported ≠ some .contractsExec ∧
          AcornModuleInventory.moduleTier? (some pkg) imported ≠ some .primitivesExec := by
        unfold AcornModuleInventory.moduleTier?
        cases AcornModuleInventory.isToolingModule imported
        · simp only [Bool.false_eq_true, ↓reduceIte, hNeAcorn]
          unfold AcornModuleInventory.workspacePackageTier?
          simp only [hNeCon, hNePr, Bool.false_eq_true, ↓reduceIte]
          cases AcornModuleInventory.nameEq pkg `«acorn-contracts-verif» <;>
            cases AcornModuleInventory.nameEq pkg `«acorn-worlds» <;>
            cases AcornModuleInventory.nameEq pkg `«acorn-agent-v2» <;>
            cases AcornModuleInventory.nameEq pkg `«acorn-candidate» <;>
            cases AcornModuleInventory.nameEq pkg `«acorn-baseline» <;>
            simp [hNeAcorn]
        · simp
      rcases hT with hC | hP
      · exact absurd hC hNotExecTier.1
      · exact absurd hP hNotExecTier.2

private theorem importAllowedFor_primitives_rejects_other_namespaces
    (owner : Name) (importedPkg? : Option Name) (imported : Name)
    (hOwner : AcornArtifacts.nameIsPrefixOf `AcornPrimitives owner = true)
    (hNotDec : AcornModuleInventory.isDecisionRegistry owner = false)
    (hNotInit : AcornArtifacts.nameIsPrefixOf `Init imported = false)
    (hNotContracts : AcornArtifacts.nameIsPrefixOf `AcornContracts imported = false)
    (hNotPrims : AcornArtifacts.nameIsPrefixOf `AcornPrimitives imported = false) :
    importAllowedFor (some `«acorn-primitives») owner importedPkg? imported = false := by
  cases hAllow : importAllowedFor (some `«acorn-primitives») owner importedPkg? imported with
  | false => rfl
  | true =>
    have hRhs := (importAllowedFor_primitives_iff owner importedPkg? imported hOwner hNotDec).mp hAllow
    rcases hRhs with hInit | ⟨_, hNs, _⟩
    · rw [hNotInit] at hInit; contradiction
    · rcases hNs with hC | hP
      · rw [hNotContracts] at hC; contradiction
      · rw [hNotPrims] at hP; contradiction

private theorem listFoldInsert_contains (xs : List String) (s : Std.HashSet String)
    (w : String) :
    (xs.foldl (fun acc x => acc.insert x) s).contains w = (s.contains w || xs.contains w) := by
  induction xs generalizing s with
  | nil => simp
  | cons x rest ih =>
    rw [List.foldl_cons, ih, Std.HashSet.contains_insert]
    simp only [List.contains_cons, Bool.or_left_comm, Bool.or_assoc]
    rw [BEq.comm]

private theorem forbiddenWordSet_contains (word : String) :
    forbiddenWordSet.contains word = forbiddenWords.toList.contains word := by
  unfold forbiddenWordSet
  rw [← Array.foldl_toList, listFoldInsert_contains, Std.HashSet.contains_emptyWithCapacity,
    Bool.false_or]

private theorem hasCommentBytesAux_eq_true_iff (bs : ByteArray) (stop : Nat)
    (hStop : stop ≤ bs.size) :
    ∀ fuel start, stop - start ≤ fuel →
      (hasCommentBytesAux bs stop fuel start = true ↔
        ∃ (i : Nat), start ≤ i ∧ ∃ (hHi : i + 1 < stop),
          (bs[i]'(by omega) = '-'.toUInt8 ∨ bs[i]'(by omega) = '/'.toUInt8) ∧
          bs[i + 1]'(by omega) = '-'.toUInt8)
  | 0, start, hFuel => by
    simp only [hasCommentBytesAux, Bool.false_eq_true, false_iff, not_exists, not_and]
    intro i hLe hHi
    omega
  | fuel + 1, start, hFuel => by
    unfold hasCommentBytesAux
    by_cases h1 : start + 1 < stop
    · have h2 : start + 1 < bs.size := Nat.lt_of_lt_of_le h1 hStop
      simp only [h1, h2, ↓reduceDIte]
      by_cases hHit :
          ((bs[start]'(Nat.lt_of_succ_lt h2) == '-'.toUInt8 ||
            bs[start]'(Nat.lt_of_succ_lt h2) == '/'.toUInt8) &&
            bs[start + 1] == '-'.toUInt8) = true
      · simp only [hHit, ↓reduceIte, true_iff]
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hHit
        exact ⟨start, Nat.le_refl _, h1, hHit.1, hHit.2⟩
      · simp only [hHit, Bool.false_eq_true, ↓reduceIte]
        rw [hasCommentBytesAux_eq_true_iff bs stop hStop fuel (start + 1) (by omega)]
        constructor
        · rintro ⟨i, hLe, hLt, hFirst, hSecond⟩
          exact ⟨i, by omega, hLt, hFirst, hSecond⟩
        · rintro ⟨i, hLe, hLt, hFirst, hSecond⟩
          by_cases hEq : i = start
          · subst hEq
            have hT :
                ((bs[i]'(Nat.lt_of_succ_lt h2) == '-'.toUInt8 ||
                  bs[i]'(Nat.lt_of_succ_lt h2) == '/'.toUInt8) &&
                  bs[i + 1] == '-'.toUInt8) = true := by
              simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
              exact ⟨hFirst, hSecond⟩
            exact False.elim (hHit hT)
          · exact ⟨i, by omega, hLt, hFirst, hSecond⟩
    · simp only [h1, ↓reduceDIte, Bool.false_eq_true, false_iff, not_exists, not_and]
      intro i hLe hHi
      omega

private theorem hasCommentInSubstring_eq_true_iff (sub : Substring.Raw) :
    hasCommentInSubstring sub = true ↔
      ∃ (i : Nat), sub.startPos.byteIdx ≤ i ∧
        ∃ (hHi : i + 1 < min sub.stopPos.byteIdx sub.str.toByteArray.size),
          (sub.str.toByteArray[i]'(by omega) = '-'.toUInt8 ∨
            sub.str.toByteArray[i]'(by omega) = '/'.toUInt8) ∧
          sub.str.toByteArray[i + 1]'(by omega) = '-'.toUInt8 :=
  hasCommentBytesAux_eq_true_iff sub.str.toByteArray
    (min sub.stopPos.byteIdx sub.str.toByteArray.size) (Nat.min_le_right _ _)
    (min sub.stopPos.byteIdx sub.str.toByteArray.size - sub.startPos.byteIdx)
    sub.startPos.byteIdx (Nat.le_refl _)

def viewerTelemetryForbiddenFsPrefixes : List Name := [
  `IO.FS.writeFile,
  `IO.FS.writeBinFile,
  `IO.FS.createDir,
  `IO.FS.createDirAll,
  `IO.FS.removeFile,
  `IO.FS.removeDir,
  `IO.FS.removeDirAll,
  `IO.FS.rename,
  `IO.FS.renameIfNew,
  `IO.FS.hardLink,
  `IO.FS.Handle.mk,
  `IO.FS.Handle.lock,
  `IO.FS.Handle.tryLock,
  `IO.FS.Handle.unlock,
  `IO.FS.Handle.rewind,
  `IO.FS.withFile,
  `IO.FS.createTempFile,
  `IO.FS.createTempDir,
  `IO.FS.withTempFile,
  `IO.FS.withTempDir,
  `IO.setAccessRights,
  `IO.Prim.FS,
  `IO.Prim.Handle,
  `IO.Prim.setAccessRights
]

private theorem viewerTelemetryOwner_not_wireSandbox (owner : Name)
    (hVT : viewerTelemetryOwner owner = true) :
    wireSandboxOwner owner = false := by
  simp only [viewerTelemetryOwner, Bool.or_eq_true] at hVT
  have hNotTr : wireTransportOwner owner = false := by
    rcases hVT with hV | hT
    · exact nameIsPrefixOf_disjoint `Acorn.Host.Viewer `Acorn.Host.Wire
        (by decide) (by decide) owner hV
    · exact nameIsPrefixOf_disjoint `Acorn.Host.Telemetry `Acorn.Host.Wire
        (by decide) (by decide) owner hT
  have hNotWA : AcornArtifacts.nameEq owner `Entry.WireAgent = false := by
    rcases hVT with hV | hT
    · exact nameEq_false_of_prefix `Acorn.Host.Viewer `Entry.WireAgent (by decide) owner hV
    · exact nameEq_false_of_prefix `Acorn.Host.Telemetry `Entry.WireAgent (by decide) owner hT
  simp [wireSandboxOwner, hNotTr, hNotWA]

private theorem viewerTelemetryOwner_not_wireForever (owner : Name)
    (hVT : viewerTelemetryOwner owner = true) :
    wireForeverOwner owner = false := by
  simp only [viewerTelemetryOwner, Bool.or_eq_true] at hVT
  have hNotEF : AcornArtifacts.nameEq owner `Entry.Forever = false := by
    rcases hVT with hV | hT
    · exact nameEq_false_of_prefix `Acorn.Host.Viewer `Entry.Forever (by decide) owner hV
    · exact nameEq_false_of_prefix `Acorn.Host.Telemetry `Entry.Forever (by decide) owner hT
  have hNotHF : AcornArtifacts.nameEq owner `Acorn.Host.Forever = false := by
    rcases hVT with hV | hT
    · exact nameEq_false_of_prefix `Acorn.Host.Viewer `Acorn.Host.Forever (by decide) owner hV
    · exact nameEq_false_of_prefix `Acorn.Host.Telemetry `Acorn.Host.Forever (by decide) owner hT
  simp [wireForeverOwner, hNotEF, hNotHF]

private theorem viewerTelemetryOwner_not_pure (owner : Name)
    (hVT : viewerTelemetryOwner owner = true) :
    (learned owner || worldIndependent owner || isCandidateModule owner) = false := by
  have hHost : AcornArtifacts.nameIsPrefixOf `Acorn.Host owner = true := by
    simp only [viewerTelemetryOwner, Bool.or_eq_true] at hVT
    rcases hVT with hV | hT
    · exact nameIsPrefixOf_trans `Acorn.Host `Acorn.Host.Viewer owner (by decide) hV
    · exact nameIsPrefixOf_trans `Acorn.Host `Acorn.Host.Telemetry owner (by decide) hT
  have hNotLearned : learned owner = false := by
    simp [learned, quarantined, hHost]
  have hNotWI : worldIndependent owner = false := by
    have hNo := nameIsPrefixOf_disjoint `Acorn.Host `Acorn.Handcrafted
      (by decide) (by decide) owner hHost
    simp [worldIndependent, hNo]
  have hNotCand : isCandidateModule owner = false := by
    cases hC : isCandidateModule owner with
    | false => rfl
    | true =>
      rcases isCandidateModule_prefix owner hC with h1 | h2 | h3
      · have hNo := nameIsPrefixOf_disjoint `Acorn.Host `AcornCandidate
          (by decide) (by decide) owner hHost
        rw [hNo] at h1; contradiction
      · have hNo := nameIsPrefixOf_disjoint `Acorn.Host `Acorn.Candidate
          (by decide) (by decide) owner hHost
        rw [hNo] at h2; contradiction
      · have hNo := nameIsPrefixOf_disjoint `Acorn.Host `AcornAgentV2
          (by decide) (by decide) owner hHost
        rw [hNo] at h3; contradiction
  simp [hNotLearned, hNotWI, hNotCand]

private theorem viewerTelemetryFsPrefixes_not_process (dependency : Name)
    (hFs : hasPrefixIn viewerTelemetryFsPrefixes dependency = true) :
    AcornArtifacts.nameIsPrefixOf `IO.Process dependency = false := by
  obtain ⟨p, hpMem, hpPref⟩ := (hasPrefixIn_iff viewerTelemetryFsPrefixes dependency).mp hFs
  simp only [viewerTelemetryFsPrefixes, List.mem_cons, List.not_mem_nil, or_false] at hpMem
  rcases hpMem with rfl | rfl | rfl
  · exact nameIsPrefixOf_disjoint `IO.FS `IO.Process (by decide) (by decide) dependency hpPref
  · exact nameIsPrefixOf_disjoint `IO.Prim `IO.Process (by decide) (by decide) dependency hpPref
  · exact nameIsPrefixOf_disjoint `IO.setAccessRights `IO.Process (by decide) (by decide) dependency hpPref

private theorem viewerTelemetryExplicitFsPrefixes_sub (dependency : Name)
    (hExp : hasPrefixIn viewerTelemetryExplicitFsPrefixes dependency = true) :
    hasPrefixIn viewerTelemetryFsPrefixes dependency = true := by
  obtain ⟨p, hpMem, hpPref⟩ := (hasPrefixIn_iff viewerTelemetryExplicitFsPrefixes dependency).mp hExp
  have hAll : viewerTelemetryExplicitFsPrefixes.all (hasPrefixIn viewerTelemetryFsPrefixes) = true := by
    decide
  obtain ⟨q, hqMem, hqPref⟩ := (hasPrefixIn_iff viewerTelemetryFsPrefixes p).mp
    (List.all_eq_true.mp hAll p hpMem)
  exact (hasPrefixIn_iff viewerTelemetryFsPrefixes dependency).mpr
    ⟨q, hqMem, nameIsPrefixOf_trans q p dependency hqPref hpPref⟩

private theorem viewerTelemetryForbiddenFsPrefixes_sub (dependency : Name)
    (hForb : hasPrefixIn viewerTelemetryForbiddenFsPrefixes dependency = true) :
    hasPrefixIn viewerTelemetryFsPrefixes dependency = true := by
  obtain ⟨p, hpMem, hpPref⟩ := (hasPrefixIn_iff viewerTelemetryForbiddenFsPrefixes dependency).mp hForb
  have hAll : viewerTelemetryForbiddenFsPrefixes.all (hasPrefixIn viewerTelemetryFsPrefixes) = true := by
    decide
  obtain ⟨q, hqMem, hqPref⟩ := (hasPrefixIn_iff viewerTelemetryFsPrefixes p).mp
    (List.all_eq_true.mp hAll p hpMem)
  exact (hasPrefixIn_iff viewerTelemetryFsPrefixes dependency).mpr
    ⟨q, hqMem, nameIsPrefixOf_trans q p dependency hqPref hpPref⟩

private theorem viewerTelemetryFsPrefixes_restricted (dependencyOwner dependency : Name)
    (hFs : hasPrefixIn viewerTelemetryFsPrefixes dependency = true) :
    isRestrictedCapability dependencyOwner dependency = true := by
  obtain ⟨p, hpMem, hpPref⟩ := (hasPrefixIn_iff viewerTelemetryFsPrefixes dependency).mp hFs
  have hAll : viewerTelemetryFsPrefixes.all (hasPrefixIn restrictedCapabilityNamePrefixes) = true := by
    decide
  obtain ⟨q, hqMem, hqPref⟩ := (hasPrefixIn_iff restrictedCapabilityNamePrefixes p).mp
    (List.all_eq_true.mp hAll p hpMem)
  have hName : hasPrefixIn restrictedCapabilityNamePrefixes dependency = true :=
    (hasPrefixIn_iff restrictedCapabilityNamePrefixes dependency).mpr
      ⟨q, hqMem, nameIsPrefixOf_trans q p dependency hqPref hpPref⟩
  simp [isRestrictedCapability, hName]

private theorem capabilityAllowed_viewerTelemetry_fs_eq (owner dependencyOwner dependency : Name)
    (hVT : viewerTelemetryOwner owner = true)
    (hFs : hasPrefixIn viewerTelemetryFsPrefixes dependency = true) :
    capabilityAllowed owner dependencyOwner dependency = viewerTelemetryFsAllowed owner dependency := by
  have hNotSandbox := viewerTelemetryOwner_not_wireSandbox owner hVT
  have hNotForever := viewerTelemetryOwner_not_wireForever owner hVT
  have hNotPure := viewerTelemetryOwner_not_pure owner hVT
  have hNotProc := viewerTelemetryFsPrefixes_not_process dependency hFs
  have hNotKill : AcornArtifacts.nameIsPrefixOf `IO.Process.Child.kill dependency = false := by
    cases hK : AcornArtifacts.nameIsPrefixOf `IO.Process.Child.kill dependency with
    | false => rfl
    | true =>
      have hP := nameIsPrefixOf_trans `IO.Process `IO.Process.Child.kill dependency (by decide) hK
      rw [hNotProc] at hP
      contradiction
  unfold capabilityAllowed
  simp [hNotSandbox, hNotForever, hNotPure, hNotKill, hNotProc, hVT]

private theorem capabilityAllowed_viewerTelemetry_nonRunDir_closed
    (owner dependencyOwner dependency : Name)
    (hVT : viewerTelemetryOwner owner = true)
    (hNotRunDir : owner ≠ `Acorn.Host.Viewer.RunDirectory)
    (hFs : hasPrefixIn viewerTelemetryFsPrefixes dependency = true)
    (hAllow : capabilityAllowed owner dependencyOwner dependency = true) :
    (owner = `Acorn.Host.Viewer.ProcessOwner ∧
      nameIn viewerProcessOwnerAllowedFsNames dependency = true) ∨
      (owner ≠ `Acorn.Host.Viewer.ProcessOwner ∧
        nameIn viewerTelemetryAllowedFsNames dependency = true) := by
  rw [capabilityAllowed_viewerTelemetry_fs_eq owner dependencyOwner dependency hVT hFs] at hAllow
  have hNeRD : AcornArtifacts.nameEq owner `Acorn.Host.Viewer.RunDirectory = false := by
    cases h : AcornArtifacts.nameEq owner `Acorn.Host.Viewer.RunDirectory with
    | false => rfl
    | true => exact absurd ((nameEq_iff owner `Acorn.Host.Viewer.RunDirectory).mp h) hNotRunDir
  unfold viewerTelemetryFsAllowed at hAllow
  simp only [hNeRD, Bool.false_eq_true, ↓reduceIte, hFs] at hAllow
  cases hPO : AcornArtifacts.nameEq owner `Acorn.Host.Viewer.ProcessOwner with
  | true =>
    simp only [hPO, ↓reduceIte] at hAllow
    exact Or.inl ⟨(nameEq_iff owner `Acorn.Host.Viewer.ProcessOwner).mp hPO, hAllow⟩
  | false =>
    simp only [hPO, Bool.false_eq_true, ↓reduceIte] at hAllow
    refine Or.inr ⟨?_, hAllow⟩
    intro hEq
    have hT := (nameEq_iff owner `Acorn.Host.Viewer.ProcessOwner).mpr hEq
    rw [hT] at hPO
    contradiction

private theorem capabilityAllowed_viewerTelemetry_nonRunDir_explicit_closed
    (owner dependencyOwner dependency : Name)
    (hVT : viewerTelemetryOwner owner = true)
    (hNotRunDir : owner ≠ `Acorn.Host.Viewer.RunDirectory)
    (hExp : hasPrefixIn viewerTelemetryExplicitFsPrefixes dependency = true)
    (hAllow : capabilityAllowed owner dependencyOwner dependency = true) :
    (owner = `Acorn.Host.Viewer.ProcessOwner ∧
      nameIn viewerProcessOwnerAllowedFsNames dependency = true) ∨
      (owner ≠ `Acorn.Host.Viewer.ProcessOwner ∧
        nameIn viewerTelemetryAllowedFsNames dependency = true) :=
  capabilityAllowed_viewerTelemetry_nonRunDir_closed owner dependencyOwner dependency
    hVT hNotRunDir (viewerTelemetryExplicitFsPrefixes_sub dependency hExp) hAllow

private theorem capabilityAllowed_viewerTelemetry_nonProcessOwner_closed
    (owner dependencyOwner dependency : Name)
    (hVT : viewerTelemetryOwner owner = true)
    (hNotRunDir : owner ≠ `Acorn.Host.Viewer.RunDirectory)
    (hNotProcOwner : owner ≠ `Acorn.Host.Viewer.ProcessOwner)
    (hFs : hasPrefixIn viewerTelemetryFsPrefixes dependency = true)
    (hAllow : capabilityAllowed owner dependencyOwner dependency = true) :
    nameIn viewerTelemetryAllowedFsNames dependency = true := by
  rcases capabilityAllowed_viewerTelemetry_nonRunDir_closed
      owner dependencyOwner dependency hVT hNotRunDir hFs hAllow with ⟨hEq, _⟩ | ⟨_, hIn⟩
  · exact absurd hEq hNotProcOwner
  · exact hIn

private theorem capabilityAllowed_viewerTelemetry_nonRunDir_forbids_mutations
    (owner dependencyOwner dependency : Name)
    (hVT : viewerTelemetryOwner owner = true)
    (hNotRunDir : owner ≠ `Acorn.Host.Viewer.RunDirectory)
    (hForb : hasPrefixIn viewerTelemetryForbiddenFsPrefixes dependency = true) :
    capabilityAllowed owner dependencyOwner dependency = false := by
  have hFs := viewerTelemetryForbiddenFsPrefixes_sub dependency hForb
  rw [capabilityAllowed_viewerTelemetry_fs_eq owner dependencyOwner dependency hVT hFs]
  have hNeRD : AcornArtifacts.nameEq owner `Acorn.Host.Viewer.RunDirectory = false := by
    cases h : AcornArtifacts.nameEq owner `Acorn.Host.Viewer.RunDirectory with
    | false => rfl
    | true => exact absurd ((nameEq_iff owner `Acorn.Host.Viewer.RunDirectory).mp h) hNotRunDir
  have hNoAllowed : nameIn viewerTelemetryAllowedFsNames dependency = false := by
    cases hIn : nameIn viewerTelemetryAllowedFsNames dependency with
    | false => rfl
    | true =>
      have hNo := nameIn_all
        (by decide : viewerTelemetryAllowedFsNames.all
          (fun n => !hasPrefixIn viewerTelemetryForbiddenFsPrefixes n) = true)
        dependency hIn
      simp [hForb] at hNo
  have hNoProcAllowed : nameIn viewerProcessOwnerAllowedFsNames dependency = false := by
    cases hIn : nameIn viewerProcessOwnerAllowedFsNames dependency with
    | false => rfl
    | true =>
      have hNo := nameIn_all
        (by decide : viewerProcessOwnerAllowedFsNames.all
          (fun n => !hasPrefixIn viewerTelemetryForbiddenFsPrefixes n) = true)
        dependency hIn
      simp [hForb] at hNo
  unfold viewerTelemetryFsAllowed
  simp only [hNeRD, Bool.false_eq_true, ↓reduceIte, hFs]
  split <;> assumption

private theorem capabilityAllowed_viewerTelemetry_nonProcessOwner_forbids_handleWrites
    (owner dependencyOwner dependency : Name)
    (hVT : viewerTelemetryOwner owner = true)
    (hNotRunDir : owner ≠ `Acorn.Host.Viewer.RunDirectory)
    (hNotProcOwner : owner ≠ `Acorn.Host.Viewer.ProcessOwner)
    (hWrite : hasPrefixIn viewerProcessOwnerExtraFsNames dependency = true) :
    capabilityAllowed owner dependencyOwner dependency = false := by
  have hFs : hasPrefixIn viewerTelemetryFsPrefixes dependency = true := by
    obtain ⟨p, hpMem, hpPref⟩ := (hasPrefixIn_iff viewerProcessOwnerExtraFsNames dependency).mp hWrite
    have hAll : viewerProcessOwnerExtraFsNames.all (hasPrefixIn viewerTelemetryFsPrefixes) = true := by
      decide
    obtain ⟨q, hqMem, hqPref⟩ := (hasPrefixIn_iff viewerTelemetryFsPrefixes p).mp
      (List.all_eq_true.mp hAll p hpMem)
    exact (hasPrefixIn_iff viewerTelemetryFsPrefixes dependency).mpr
      ⟨q, hqMem, nameIsPrefixOf_trans q p dependency hqPref hpPref⟩
  cases hAllow : capabilityAllowed owner dependencyOwner dependency with
  | false => rfl
  | true =>
    have hIn := capabilityAllowed_viewerTelemetry_nonProcessOwner_closed
      owner dependencyOwner dependency hVT hNotRunDir hNotProcOwner hFs hAllow
    have hNo := nameIn_all
      (by decide : viewerTelemetryAllowedFsNames.all
        (fun n => !hasPrefixIn viewerProcessOwnerExtraFsNames n) = true)
      dependency hIn
    simp [hWrite] at hNo

private theorem capabilityAllowedFor_viewerTelemetry_nonRunDir_closed
    (ownerPkg? : Option Name) (owner dependencyOwner dependency : Name)
    (hVT : viewerTelemetryOwner owner = true)
    (hNotRunDir : owner ≠ `Acorn.Host.Viewer.RunDirectory)
    (hFs : hasPrefixIn viewerTelemetryFsPrefixes dependency = true)
    (hAllow : capabilityAllowedFor ownerPkg? owner dependencyOwner dependency = true) :
    (owner = `Acorn.Host.Viewer.ProcessOwner ∧
      nameIn viewerProcessOwnerAllowedFsNames dependency = true) ∨
      (owner ≠ `Acorn.Host.Viewer.ProcessOwner ∧
        nameIn viewerTelemetryAllowedFsNames dependency = true) := by
  unfold capabilityAllowedFor at hAllow
  split at hAllow
  · rename_i tier _
    cases hPure : isPureTier tier with
    | true =>
      simp only [hPure, ↓reduceIte, pureCapabilityAllowed, Bool.not_eq_true'] at hAllow
      rw [viewerTelemetryFsPrefixes_restricted dependencyOwner dependency hFs] at hAllow
      contradiction
    | false =>
      simp only [hPure, Bool.false_eq_true, ↓reduceIte] at hAllow
      exact capabilityAllowed_viewerTelemetry_nonRunDir_closed
        owner dependencyOwner dependency hVT hNotRunDir hFs hAllow
  · exact capabilityAllowed_viewerTelemetry_nonRunDir_closed
      owner dependencyOwner dependency hVT hNotRunDir hFs hAllow

private theorem selfCheck_viewer_telemetry_fs_allowlist :
    ([`Acorn.Host.Viewer.HttpServer, `Acorn.Host.Telemetry.CoreTelemetry,
      `Acorn.Host.Viewer.ProcessOwner, `Acorn.Host.Viewer.RunDirectory.Sub].all (fun owner =>
      [`IO.FS.renameIfNew, `IO.FS.hardLink, `IO.FS.withTempFile, `IO.FS.withTempDir,
        `IO.Prim.setAccessRights, `IO.Prim.FS.write, `IO.Prim.Handle.mk, `IO.setAccessRights,
        `IO.FS.Handle.mk, `IO.FS.Handle.lock, `IO.FS.readFile, `IO.FS.realPath,
        `IO.FS.Stream.ofBuffer, `IO.FS.withIsolatedStreams].all (fun dep =>
        !capabilityAllowed owner `Init.System.IO dep))) = true ∧
    ([`Acorn.Host.Viewer.HttpServer, `Acorn.Host.Viewer.MapCodec,
      `Acorn.Host.Telemetry.CoreTelemetry].all (fun owner =>
      viewerProcessOwnerExtraFsNames.all (fun dep =>
        !capabilityAllowed owner `Init.System.IO dep))) = true ∧
    ([`Acorn.Host.Viewer.ProcessOwner, `Acorn.Host.Viewer.RunDirectory].all (fun owner =>
      viewerProcessOwnerExtraFsNames.all (fun dep =>
        capabilityAllowed owner `Init.System.IO dep))) = true ∧
    ([`Acorn.Host.Telemetry.CoreTelemetry, `Acorn.Host.Telemetry.Line,
      `Acorn.Host.Viewer.MapCodec, `Acorn.Host.Viewer.PipePump,
      `Acorn.Host.Viewer.ProcessOwner].all (fun owner =>
      viewerTelemetryAllowedFsNames.all (fun dep =>
        capabilityAllowed owner `Init.System.IO dep))) = true ∧
    ([`IO.FS.renameIfNew, `IO.FS.hardLink, `IO.FS.withTempFile, `IO.FS.withTempDir,
      `IO.Prim.setAccessRights, `IO.setAccessRights, `IO.FS.Handle.mk].all (fun dep =>
      capabilityAllowed `Acorn.Host.Viewer.RunDirectory `Init.System.IO dep)) = true ∧
    ([`IO.FS.renameIfNew, `IO.FS.hardLink, `IO.FS.withTempFile, `IO.FS.withTempDir,
      `IO.Prim.setAccessRights].all (fun dep =>
      !wireClosureCapabilityAllowed `Acorn.Host.Wire.Transport `Init.System.IO dep)) = true := by
  decide

end AcornBoundaryAudit
