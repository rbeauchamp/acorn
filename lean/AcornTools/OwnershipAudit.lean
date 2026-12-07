module

public import AcornTools.ModuleInventory
public import AcornTools.Ownership
import AcornTools.OwnershipSource
import AcornTools.Theorems
import AcornTools.Corpus.Audit
public import AcornTools.Artifacts

public section

namespace AcornOwnershipAudit
open Lean

def ownerOf (env : Environment) (name : Name) : IO Name := do
  let some index := env.getModuleIdxFor? name
    | throw (IO.userError s!"{name}: no compiled declaration owner")
  let some imported := env.header.modules[index.toNat]?
    | throw (IO.userError s!"{name}: invalid compiled owner index")
  return imported.module

def executionClosure (env : Environment) (maintained : Array Name) (imports : NameSet) :
    IO NameSet := do
  let mut pending := #[`main]
  let mut seen : NameSet := {}
  while !pending.isEmpty do
    let some name := pending.back? | throw (IO.userError "lost IR work item")
    pending := pending.pop
    if seen.contains name then continue
    seen := seen.insert name
    let owner ← ownerOf env name
    require (imports.contains owner) s!"{name}: IR reference outside entry import closure: {owner}"
    unless maintained.contains owner do continue
    let some declaration := IR.findEnvDecl env name
      | throw (IO.userError s!"{owner}: missing compiler IR for {name}")
    require (!declaration.isExtern) s!"{owner}: external replacement for {name}"
    require declaration.getInfo.sorryDep?.isNone s!"{owner}: admitted hole in compiled {name}"
    pending := pending ++ IR.collectUsedDecls env [declaration]
  return seen

def entryContract (env : Environment) (maintained : Array Name) (owner : Name)
    (imports : NameSet) : IO Unit := do
  let contracts := AcornOwnership.entryUses.filter (·.1 == owner)
  require (contracts.size == 1) s!"{owner}: missing or duplicate entry contract"
  let some (_, required) := contracts[0]? | throw (IO.userError "entry contract disappeared")
  require (!required.isEmpty) s!"{owner}: empty execution contract"
  let reachable ← executionClosure env maintained imports
  let missing := required.filter (!reachable.contains ·)
  require missing.isEmpty s!"{owner}: native main no longer reaches {missing}"

def isContractOwner (owner : Name) : Bool :=
  AcornModuleInventory.isDecisionRegistry owner ||
    AcornModuleInventory.isProofDecisionRegistry owner

@[expose] def isExecutingMaintained (pkg? : Option Name) (mod : Name) : Bool :=
  !AcornModuleInventory.isDecisionRegistry mod &&
    match AcornModuleInventory.moduleTier? pkg? mod with
    | some tier => tier.isExecuting
    | none => false

@[expose] def mergeWorkspaceModules (rootMods : List Name)
    (localGroups : List (Name × List Name)) : Except String (List (Name × Option Name)) := do
  let mut seen : List Name := []
  let mut out : List (Name × Option Name) := []
  for mod in rootMods do
    if AcornArtifacts.nameIn seen mod then
      throw s!"duplicate root workspace module: {mod}"
    seen := mod :: seen
    out := (mod, none) :: out
  for (pkgName, mods) in localGroups do
    for mod in mods do
      if AcornArtifacts.nameIn seen mod then
        throw s!"duplicate or colliding workspace module {mod} in {pkgName}"
      seen := mod :: seen
      out := (mod, some pkgName) :: out
  return out.reverse

def decisionLibrary (owner : Name) : Name :=
  if AcornModuleInventory.isViewerProjectModule owner then `AcornViewer
  else if AcornModuleInventory.isMicroduckProjectModule owner then `AcornMicroduck
  else `Acorn

def anchor (env : Environment) (maintained : Array Name)
    (proofOwner theoremName implementation : Name) : IO Unit := do
  let some (.thmInfo theoremInfo) := env.find? theoremName
    | throw (IO.userError s!"missing required theorem {theoremName}")
  require ((← ownerOf env theoremName) == proofOwner) s!"{theoremName}: wrong proof owner"
  let some implementationInfo := env.find? implementation
    | throw (IO.userError s!"{theoremName}: missing execution owner {implementation}")
  require (!implementationInfo.isUnsafe && !implementationInfo.isPartial)
    s!"{implementation}: unreviewed execution replacement"
  let implementationOwner ← ownerOf env implementation
  require (maintained.contains implementationOwner)
    s!"{implementation}: execution owner is not maintained"
  if isContractOwner proofOwner then
    require (decisionLibrary proofOwner == decisionLibrary implementationOwner)
      s!"{theoremName}: decision registry {proofOwner} ({decisionLibrary proofOwner}) and {implementation} ({implementationOwner}, {decisionLibrary implementationOwner}) belong to different libraries"
  require (theoremInfo.type.getUsedConstantsAsSet.contains implementation)
    s!"{theoremName}: statement no longer refers to {implementation}"

def decisionKinds : Array Name :=
  #[`Regula.Decides, `Regula.DecidesSoundly, `Regula.DecidesCompletely]

def binderInfos : Expr → List BinderInfo
  | .mdata _ type => binderInfos type
  | .forallE _ _ body binder => binder :: binderInfos body
  | _ => []

def appliesKind (env : Environment) (condition : Expr) : Bool := Id.run do
  let (body, bound) := match condition.consumeMData with
    | .lam _ _ body _ => (body.consumeMData, true)
    | condition => (condition, false)
  let .const kind _ := body.getAppFn | return false
  unless decisionKinds.contains kind do return false
  let some info := env.find? kind | return false
  let binders := binderInfos info.type
  unless binders.getLast?.any (·.isExplicit) do return false
  let args := body.getAppArgs
  if bound then
    return args.size == binders.length && args.back?.any (·.hasLooseBVar 0)
  else
    return args.size + 1 == binders.length

def decidableResult : Expr → Bool
  | .mdata _ type => decidableResult type
  | .forallE _ _ body _ => decidableResult body
  | type => #[`Decidable, `DecidableEq, `DecidablePred, `DecidableRel].contains
      type.getAppFn.constName

def returnHeadName : Expr → Option Name
  | .mdata _ type => returnHeadName type
  | .forallE _ _ body _ => returnHeadName body
  | type => type.getAppFn.constName?

def stripBindersAux (stack : List (Option Expr)) : Expr → List (Option Expr) × Expr
  | .mdata _ body => stripBindersAux stack body
  | .lam _ _ body _ => stripBindersAux (none :: stack) body
  | .letE _ _ val body _ => stripBindersAux (some val :: stack) body
  | e => (stack, e)

def resolveLetHead : Nat → List (Option Expr) → Expr → Option Name
  | 0, _, _ => none
  | fuel + 1, stack, e =>
    match e.consumeMData.getAppFn with
    | .const n _ => some n
    | .bvar idx =>
      match stack[idx]? with
      | some (some val) => resolveLetHead fuel (stack.drop (idx + 1)) val
      | _ => none
    | _ => none

def allowedBoundedCtorModules : Array Name := #[
  `AcornContracts.Codec,
  `AcornContracts.Format,
  `AcornContracts.Envelope,
  `AcornContracts.Wire.Codec
]

def isEnvelopeSpecProducer (info : ConstantInfo) : Bool :=
  match info with
  | .defnInfo v =>
    returnHeadName v.type == some `Acorn.Checkpoint.EnvelopeSpec ||
      v.value.getUsedConstantsAsSet.contains `Acorn.Checkpoint.EnvelopeSpec.mk
  | .opaqueInfo v =>
    returnHeadName v.type == some `Acorn.Checkpoint.EnvelopeSpec ||
      v.value.getUsedConstantsAsSet.contains `Acorn.Checkpoint.EnvelopeSpec.mk
  | .axiomInfo v =>
    returnHeadName v.type == some `Acorn.Checkpoint.EnvelopeSpec
  | _ => false

def forgedBoundedViolation (info : ConstantInfo) : Option Name :=
  match info with
  | .defnInfo v =>
    let used := v.value.getUsedConstantsAsSet
    if used.contains `Acorn.Checkpoint.Format.BoundedExact.mk then
      some `Acorn.Checkpoint.Format.BoundedExact.mk
    else if used.contains `Acorn.Checkpoint.Codec.BoundedCanonical.mk then
      some `Acorn.Checkpoint.Codec.BoundedCanonical.mk
    else
      none
  | .opaqueInfo v =>
    let used := v.value.getUsedConstantsAsSet
    if used.contains `Acorn.Checkpoint.Format.BoundedExact.mk then
      some `Acorn.Checkpoint.Format.BoundedExact.mk
    else if used.contains `Acorn.Checkpoint.Codec.BoundedCanonical.mk then
      some `Acorn.Checkpoint.Codec.BoundedCanonical.mk
    else
      none
  | .axiomInfo v =>
    match returnHeadName v.type with
    | some `Acorn.Checkpoint.Format.BoundedExact =>
      some `Acorn.Checkpoint.Format.BoundedExact
    | some `Acorn.Checkpoint.Codec.BoundedCanonical =>
      some `Acorn.Checkpoint.Codec.BoundedCanonical
    | _ => none
  | _ => none

def auditEnvelopeSpecs (env : Environment) (maintainedExecuting : Array Name) : IO Nat := do
  let mut discovered : Array (Name × Name) := #[]
  for (name, info) in env.constants do
    let owner ← ownerOf env name
    unless maintainedExecuting.contains owner do continue
    if owner != `AcornContracts.Envelope && isEnvelopeSpecProducer info then
      discovered := discovered.push (owner, name)
    if !allowedBoundedCtorModules.contains owner then
      if let some badCtor := forgedBoundedViolation info then
        throw (IO.userError
          s!"envelope-spec audit: forbidden direct constructor {badCtor} in {owner}.{name}")
  require (!discovered.isEmpty) "envelope-spec audit: no EnvelopeSpec declarations discovered"
  for (owner, name) in discovered do
    require (AcornOwnership.envelopeSpecs.any fun (o, s, _) => o == owner && s == name)
      s!"envelope-spec audit: unregistered EnvelopeSpec declaration {name} in {owner}"
  for (owner, specDecl, boundedDecl) in AcornOwnership.envelopeSpecs do
    require (discovered.any fun (o, s) => o == owner && s == specDecl)
      s!"envelope-spec audit: missing or stale EnvelopeSpec registration {specDecl} in {owner}"
    let some (.defnInfo boundedInfo) := env.find? boundedDecl
      | throw (IO.userError
          s!"envelope-spec audit: missing layout-bound witness {boundedDecl} for {specDecl}")
    require ((← ownerOf env boundedDecl) == owner)
      s!"envelope-spec audit: {boundedDecl} owner mismatch (expected {owner})"
    require (boundedInfo.safety == .safe)
      s!"envelope-spec audit: non-safe witness {boundedDecl} for {specDecl}"
    require (returnHeadName boundedInfo.type == some `Acorn.Checkpoint.Format.BoundedExact)
      s!"envelope-spec audit: {boundedDecl} does not return Format.BoundedExact"
    let (stack, body) := stripBindersAux [] boundedInfo.value
    let body := body.consumeMData
    require (body.getAppFn.constName? == some `Acorn.Checkpoint.taggedFormat_boundedExact)
      s!"envelope-spec audit: {boundedDecl} body does not return taggedFormat_boundedExact"
    let args := body.getAppArgs
    require (args.size == 6)
      s!"envelope-spec audit: {boundedDecl} unexpected taggedFormat_boundedExact arity {args.size}"
    require (resolveLetHead (stack.length + 1) stack (args[1]!) == some specDecl)
      s!"envelope-spec audit: {boundedDecl} binds wrong EnvelopeSpec (expected {specDecl})"
  return AcornOwnership.envelopeSpecs.size

def auditEntryEnvelopeSpecs (env : Environment) (owner : Name) : IO Unit := do
  for (name, info) in env.constants do
    if (← ownerOf env name) != owner then continue
    if isEnvelopeSpecProducer info then
      throw (IO.userError
        s!"envelope-spec audit: EnvelopeSpec declaration {name} is forbidden in entry {owner}")
    if !allowedBoundedCtorModules.contains owner then
      if let some badCtor := forgedBoundedViolation info then
        throw (IO.userError
          s!"envelope-spec audit: forbidden direct constructor {badCtor} in entry {owner}.{name}")

def wholeFunction (env : Environment) (subject : Expr) : Option Name := do
  let subject := subject.consumeMData
  let .const function _ := subject.getAppFn | none
  let mut type := (← env.find? function).type
  for _ in subject.getAppArgs do
    let .forallE _ _ body binder := type.consumeMData | none
    guard !binder.isExplicit
    type := body
  return function

def registrations (env : Environment) (maintainedExecuting : Array Name)
    (workspaceModules : Array Name) : IO Nat := do
  let mut registered : Array Name := #[]
  let mut contracted : NameSet := {}
  for (name, info) in env.constants do
    let .thmInfo theoremInfo := info | continue
    let type := theoremInfo.type.consumeMData
    let head := type.getAppFn
    let isRegistration := head.isConstOf `Regula.RegisteredDecision
    let isContract := head.isConstOf `Regula.ExecutableContract
    unless isRegistration || isContract do continue
    let owner ← ownerOf env name
    if isRegistration then
      require (AcornModuleInventory.isDecisionRegistry owner && workspaceModules.contains owner)
        s!"{name}: a registration outside an admitted Acorn decision registry ({owner})"
      let some function := (type.getArgD 1 default).consumeMData.getAppFn.constName?
        | throw (IO.userError s!"{name}: registers no named function")
      let functionOwner ← ownerOf env function
      require (maintainedExecuting.contains functionOwner)
        s!"{name}: registry {owner} registers {function} from non-maintained owner {functionOwner}"
      require (decisionLibrary owner == decisionLibrary functionOwner)
        s!"{name}: registry {owner} ({decisionLibrary owner}) registers {function} from {functionOwner} ({decisionLibrary functionOwner})"
      registered := registered.push function
    else if isContractOwner owner && workspaceModules.contains owner &&
        appliesKind env (type.getArgD 2 default) then
      if let some function := wholeFunction env (type.getArgD 1 default) then
        let functionOwner ← ownerOf env function
        require (maintainedExecuting.contains functionOwner)
          s!"{name}: contract owner {owner} contracts {function} from non-maintained owner {functionOwner}"
        require (decisionLibrary owner == decisionLibrary functionOwner)
          s!"{name}: contract owner {owner} ({decisionLibrary owner}) contracts {function} from {functionOwner} ({decisionLibrary functionOwner})"
        contracted := contracted.insert function
  require (!registered.isEmpty) "the decision registry registers no function"
  for function in registered do
    let some info := env.find? function
      | throw (IO.userError s!"{function}: registered, and absent from the environment")
    unless decidableResult info.type || contracted.contains function do
      throw (IO.userError
        s!"{function}: registered with no contract that applies a decision kind to it")
  return registered.size

def discoverLocalWorkspaceGroups (ctx : AcornArtifacts.GuardContext) :
    IO (List (Name × List Name)) := do
  let declaredLocalDirs := (ctx.deps.filter (·.isLocalWorkspace)).toList.map (·.dirName)
  if let some pkgsMeta ← AcornArtifacts.symlinkMetadata? "../packages" then
    unless pkgsMeta.type == .dir do
      throw (IO.userError "ownership: non-directory local workspace root ../packages")
    let realRoot ← IO.FS.realPath ".."
    let realPackages ← IO.FS.realPath "../packages"
    unless realPackages == realRoot / "packages" do
      throw (IO.userError "ownership: ../packages resolves outside repository")
    for wp in AcornModuleInventory.localWorkspacePackages do
      let wpDir : System.FilePath := wp.relFromLean
      if let some wpMeta ← AcornArtifacts.symlinkMetadata? wpDir then
        unless wpMeta.type == .dir do
          throw (IO.userError s!"ownership: non-directory local package {wpDir}")
        let realWp ← IO.FS.realPath wpDir
        unless realWp == realPackages / wp.dirName do
          throw (IO.userError s!"ownership: local package {wpDir} resolves outside {realPackages}")
        if (← AcornArtifacts.symlinkMetadata? (wpDir / ".git")).isSome then
          throw (IO.userError s!"ownership: local package {wpDir} must not contain nested .git")
        unless declaredLocalDirs.contains wp.dirName do
          throw (IO.userError
            s!"ownership: local package packages/{wp.dirName} is absent from lake-manifest.json")
  let mut groups : List (Name × List Name) := []
  for dep in ctx.deps do
    if dep.isLocalWorkspace then
      let some wp := AcornModuleInventory.localWorkspacePackageByDir? dep.dirName
        | throw (IO.userError s!"ownership: unlisted local workspace package {dep.dirName}")
      let pkgMods ← AcornModuleInventory.localPackageModules wp true
      for mod in pkgMods do
        if AcornModuleInventory.isToolingModule mod || AcornModuleInventory.isArchiveModule mod then
          throw (IO.userError s!"ownership: unsupported tooling or archive module {mod} in {dep.dirName}")
      groups := (dep.name, pkgMods.toList) :: groups
  return groups.reverse

def importClosure (env : Environment) (root : Name) : IO NameSet := do
  let mut seen : NameSet := {}
  let mut pending := #[root]
  while !pending.isEmpty do
    let some owner := pending.back? | throw (IO.userError "lost import work item")
    pending := pending.pop
    if seen.contains owner then continue
    seen := seen.insert owner
    let some index := env.getModuleIdx? owner
      | throw (IO.userError s!"{owner}: missing compiled import owner")
    let some data := env.header.moduleData[index.toNat]?
      | throw (IO.userError s!"{owner}: missing compiled import data")
    pending := pending ++ data.imports.map (·.module)
  return seen

unsafe def compiled (complete : Bool := false) (hostApps : Bool := false) : IO Unit := do
  let allModules ← sources
  IO.ofExcept (AcornModuleInventory.checkShardsCoveredPure `AcornTools.Ownership
    allModules.toList AcornOwnership.registeredShards)
  let targetsTask ← IO.asTask (prio := .dedicated) (targets allModules)
  let corpusPrepTask? ← if complete then
    some <$> IO.asTask (prio := .dedicated) (AcornCorpus.prepare false "..")
  else
    pure none
  let joinPrep : IO Unit := do
    if let some t := corpusPrepTask? then
      let _ := t.get
  let (allEntries, allWorkspaceModules, activeTagged, ctx) ← try
    let (sysroot, _) ← AcornArtifacts.admitSysroot true
    initSearchPath sysroot
    let allTracked ← AcornModuleInventory.allTrackedModules
    let ctx ← AcornArtifacts.newGuardContext allTracked true (some "acorn")
    let localGroups ← discoverLocalWorkspaceGroups ctx
    let allTrackedTagged ← IO.ofExcept
      ((mergeWorkspaceModules allTracked.toList localGroups).mapError
        fun msg => s!"ownership: {msg}")
    let allTagged : Array (Name × Option Name) :=
      (allTrackedTagged.filter fun (m, _) => !AcornModuleInventory.isArchiveModule m).toArray
    let allWorkspaceModules := allTagged.map Prod.fst
    for (proofOwner, _, _) in AcornOwnership.anchors do
      require (allWorkspaceModules.contains proofOwner) s!"stale proof owner {proofOwner}"
    let allEntries ← IO.ofExcept targetsTask.get
    for (owner, _) in AcornOwnership.entryUses do
      require (allEntries.any (·.2 == owner)) s!"stale entry contract {owner}"
    let activeTagged := if hostApps then allTagged
      else allTagged.filter fun (m, _) => !AcornModuleInventory.isDeferredHostAppModule m
    pure (allEntries, allWorkspaceModules, activeTagged, ctx)
  catch error =>
    let _ := targetsTask.get
    joinPrep
    throw error
  let modules := activeTagged.map Prod.fst
  let maintainedExecuting :=
    (activeTagged.filter fun (m, pkg?) => isExecutingMaintained pkg? m).map Prod.fst
  let entries := if hostApps then allEntries
    else allEntries.filter fun entry => !AcornModuleInventory.isDeferredHostAppModule entry.2
  let activeAnchors := if hostApps then AcornOwnership.anchors
    else AcornOwnership.anchors.filter fun entry =>
      !AcornModuleInventory.isDeferredHostAppModule entry.1
  let (admitted, dependencies) ← try
    let admitted ← AcornArtifacts.admitBuildClosure ctx modules (fun _ => true) true
    let mut dependencies : Array Import := #[]
    for (_, owner) in entries do
      let entryImports ← AcornArtifacts.readVerifiedImports admitted owner
      dependencies := dependencies ++ entryImports.map fun imp =>
        { imp with importAll := true, isMeta := true }
    pure (admitted, dependencies)
  catch error =>
    joinPrep
    throw error
  let arts := admitted.importArtifactsMap
  let origSearchPath ← searchPathRef.get
  let countTheorems := complete || hostApps
  let requireObj := if countTheorems then AcornModuleInventory.nativeModule else fun _ => false
  let verifiedCache ← IO.mkRef ({} : NameSet)
  withImporting do
    let (base, common) ← try
      let (_, base) ← try
        searchPathRef.set []
        (importModulesCore dependencies (arts := arts)).run
      finally
        searchPathRef.set origSearchPath
      let shared := modules.filter fun owner => !entries.any (·.2 == owner)
      let commonImports := shared.map fun owner =>
        { module := owner, importAll := true, isMeta := true : Import }
      let (_, commonState) ← try
        searchPathRef.set []
        (importModulesCore commonImports (arts := arts)).run base
      finally
        searchPathRef.set origSearchPath
      if countTheorems then enableInitializersExecution
      let common ← finalizeImport commonState commonImports {} (leakEnv := true)
        (loadExts := countTheorems)
      AcornArtifacts.verifyLoadedEnvAll admitted shared common true requireObj (some verifiedCache)
      pure (base, common)
    catch error =>
      joinPrep
      throw error
    let regTask ← IO.asTask (prio := .dedicated)
      (registrations common maintainedExecuting modules)
    let envSpecTask ← IO.asTask (prio := .dedicated)
      (auditEnvelopeSpecs common maintainedExecuting)
    let corpusDocTask? ← match corpusPrepTask? with
      | some prepTask =>
        some <$> IO.asTask (prio := .dedicated) do
          let prepared ← IO.ofExcept prepTask.get
          AcornCorpus.verifyPrepared prepared allWorkspaceModules (some common) ".."
      | none => pure none
    let joinBackground : IO Unit := do
      let _ := regTask.get
      let _ := envSpecTask.get
      if let some t := corpusDocTask? then
        let _ := t.get
    let projects := modules.filter (!AcornModuleInventory.isToolingModule ·)
    let included := projects.filter fun owner => (common.getModuleIdx? owner).isSome
    let (counts, counted) ← try
      let mut entryCounts : AcornTheoremCount.Counts := {}
      let mut counted := included
      for owner in modules do
        let isEntry := entries.any (·.2 == owner)
        let inspect (env : Environment) : IO Unit := do
          require ((env.getModuleIdx? owner).isSome) s!"{owner}: module absent from compiled environment"
          let ownsMain ← match env.find? `main with
            | some _ => do pure ((← ownerOf env `main) == owner)
            | none => pure false
          require (ownsMain == (isEntry || owner == `Bootstrap))
            s!"{owner}: compiled main and executable inventory disagree"
          if isEntry then
            let entryMaintained :=
              if AcornModuleInventory.isToolingModule owner then modules else maintainedExecuting
            entryContract env entryMaintained owner (← importClosure env owner)
            auditEntryEnvelopeSpecs env owner
          for (proofOwner, theoremName, implementation) in activeAnchors do
            if proofOwner == owner then
              anchor env maintainedExecuting proofOwner theoremName implementation
        if isEntry then
          let imports := #[{ module := owner, importAll := true, isMeta := true : Import }]
          let (_, state) ← try
            searchPathRef.set []
            (importModulesCore imports (arts := arts)).run base
          finally
            searchPathRef.set origSearchPath
          let env ← finalizeImport state imports {} (leakEnv := false) (loadExts := false)
          AcornArtifacts.verifyLoadedEnv admitted owner env true requireObj (some verifiedCache)
          inspect env
          if countTheorems && projects.contains owner && !counted.contains owner then
            let extra ← AcornTheoremCount.countEnvironment env #[owner]
            entryCounts := entryCounts.add extra
            counted := counted.push owner
        else
          inspect common
      let counts ← if countTheorems then do
          let commonCounts ← AcornTheoremCount.countEnvironment common included
          pure (commonCounts.add entryCounts)
        else
          pure entryCounts
      pure (counts, counted)
    catch error =>
      joinBackground
      throw error
    let registered ← try
      IO.ofExcept regTask.get
    catch error =>
      let _ := envSpecTask.get
      if let some t := corpusDocTask? then
        let _ := t.get
      throw error
    let boundEnvelopes ← try
      IO.ofExcept envSpecTask.get
    catch error =>
      if let some t := corpusDocTask? then
        let _ := t.get
      throw error
    IO.println (s!"ownership: {modules.size} maintained modules, {entries.size} native entries, " ++
      s!"{activeAnchors.size} required execution/proof links, " ++
      s!"{registered} registered decisions, {boundEnvelopes} layout-bound envelope specs")
    if countTheorems then
      try
        require (projects.all counted.contains && counted.size == projects.size)
          "incomplete or duplicate theorem-owner admission"
      catch error =>
        if let some t := corpusDocTask? then
          let _ := t.get
        throw error
      counts.report
    if let some docTask := corpusDocTask? then
      IO.ofExcept docTask.get
      IO.println "corpus: language, document references and prior-art qualifications admitted"

private theorem selfCheck_ownership_shards :
    (AcornModuleInventory.checkShardsCoveredPure `AcornTools.Ownership
      ([`Acorn.State, `AcornTools.Ownership] ++ AcornOwnership.registeredShards)
      AcornOwnership.registeredShards).isOk = true ∧
    (AcornModuleInventory.checkShardsCoveredPure `AcornTools.Ownership
      (AcornOwnership.registeredShards ++ [`AcornTools.Ownership.Extra])
      AcornOwnership.registeredShards).isOk = false ∧
    (AcornModuleInventory.checkShardsCoveredPure `AcornTools.Ownership
      (AcornOwnership.registeredShards.drop 1)
      AcornOwnership.registeredShards).isOk = false ∧
    (AcornModuleInventory.checkShardsCoveredPure `AcornTools.Ownership
      [`Acorn.State, `AcornTools.Ownership]
      AcornOwnership.registeredShards).isOk = false ∧
    (AcornModuleInventory.checkShardsCoveredPure `AcornTools.Ownership
      AcornOwnership.registeredShards
      (`AcornTools.Ownership.Core :: AcornOwnership.registeredShards)).isOk = false ∧
    AcornModuleInventory.isShardUnder `AcornTools.Ownership `AcornTools.Ownership = false ∧
    AcornModuleInventory.isShardUnder `AcornTools.Ownership `AcornTools.Ownership.Core = true ∧
    AcornOwnership.registeredShards.length = 9 := by
  decide

private theorem selfCheck_multiPackage_ownership :
    isExecutingMaintained none `Acorn.State = true ∧
    isExecutingMaintained none `NativeApp.Core = true ∧
    isExecutingMaintained none `Entry.WireAgent = true ∧
    isExecutingMaintained none `AcornDocument = true ∧
    isExecutingMaintained (some `«acorn-contracts-exec») `Acorn.Interface = true ∧
    isExecutingMaintained (some `«acorn-worlds») `Acorn.Host.WorldState = true ∧
    isExecutingMaintained (some `«acorn-primitives») `Acorn.SwiftTd = true ∧
    isExecutingMaintained (some `«acorn-candidate») `AcornCandidate.V2 = true ∧
    isExecutingMaintained (some `«acorn-contracts-verif») `AcornVerif.Kernel = false ∧
    isExecutingMaintained none `AcornVerif.Kernel = false ∧
    isExecutingMaintained none `Acorn.Core.Decisions = false ∧
    isExecutingMaintained (some `«acorn-primitives») `AcornPrimitives.Decisions = false ∧
    isExecutingMaintained none `AcornTools.Gate = false ∧
    isExecutingMaintained (some `mathlib) `Mathlib.Data.Nat.Basic = false ∧
    isContractOwner `AcornContracts.Decisions = true ∧
    isContractOwner `AcornWorlds.Decisions = true ∧
    isContractOwner `AcornPrimitives.Decisions = true ∧
    isContractOwner `AcornContractsVerif.Decisions = true ∧
    AcornModuleInventory.nameEq (decisionLibrary `AcornContracts.Decisions) `Acorn = true ∧
    AcornModuleInventory.nameEq (decisionLibrary `AcornWorlds.Decisions) `Acorn = true ∧
    AcornModuleInventory.nameEq (decisionLibrary `AcornPrimitives.Decisions) `Acorn = true ∧
    AcornModuleInventory.nameEq (decisionLibrary `Acorn.Host.Viewer.Decisions) `AcornViewer = true ∧
    AcornModuleInventory.nameEq (decisionLibrary `Acorn.Host.Microduck.Decisions) `AcornMicroduck = true ∧
    (mergeWorkspaceModules [`Acorn.Handcrafted.Agent]
      [(`«acorn-contracts-exec», [`Acorn.Interface]),
       (`«acorn-worlds», [`Acorn.Host.WorldState]),
       (`«acorn-primitives», [`Acorn.SwiftTd])]).isOk = true ∧
    (mergeWorkspaceModules [`Acorn.Interface]
      [(`«acorn-contracts-exec», [`Acorn.Interface])]).isOk = false := by
  decide

end AcornOwnershipAudit

unsafe def main (args : List String) : IO UInt32 := do
  try
    match args with
    | ["source"] =>
      let modules ← AcornOwnershipAudit.sources
      IO.ofExcept (AcornModuleInventory.checkShardsCoveredPure `AcornTools.Ownership
        modules.toList AcornOwnership.registeredShards)
      discard (AcornOwnershipAudit.targets modules)
      IO.println "ownership: source modules and Lake entries admitted"
    | ["compiled"] => AcornOwnershipAudit.compiled
    | ["complete"] => AcornOwnershipAudit.compiled true
    | ["host-apps"] => AcornOwnershipAudit.compiled false true
    | _ => throw (IO.userError "usage: ownership-audit (source|compiled|complete|host-apps)")
    return 0
  catch error =>
    IO.eprintln s!"ownership-audit: {error}"
    return 1
