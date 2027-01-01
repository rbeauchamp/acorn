module

public import Lean.Environment
public import Lean.Data.NameMap.Basic
public import AcornTools.Native.IRCheck
public import AcornTools.Native.RuntimeResources.Metrics
public import AcornTools.Native.RuntimeResources.CEmit
public import AcornTools.Native.RuntimeResources.StaticConsts
public import AcornTools.Native.RuntimeResources.CRuntime
public import AcornTools.Native.RuntimeResources.Policy
public import AcornTools.Native.RuntimeResources.Costed
public import AcornTools.Native.RuntimeResources.CostedIR
public import Std.Data.TreeMap.Basic
import AcornTools.Artifacts

namespace AcornNativeRuntimeResources
open Lean Lean.IR AcornNativeIRCheck

private def readVerifiedC (irCPaths : NameMap System.FilePath) (mod : Name) : IO String := do
  let some path := irCPaths.find? mod
    | throw (IO.userError s!"runtime resource: missing verified C artifact for {mod}")
  let entryMeta ← path.symlinkMetadata
  unless entryMeta.type == .file do
    throw (IO.userError s!"runtime resource: non-regular C artifact for {mod}: {path}")
  IO.FS.readFile path

public structure AuditState where
  auditedModules : NameSet := {}
  entryModulesAudited : Nat := 0
  cSources : NameMap String := {}
  cIndexes : NameMap CFunctionIndex := {}
  cStaticConsts : NameMap (Std.TreeMap String StaticConstCounts compare) := {}
  modDecls : NameMap (Array Decl) := {}
  contractsStats : BucketStats := {}
  worldsStats : BucketStats := {}
  primitivesStats : BucketStats := {}
  candidateStats : BucketStats := {}
  baselineStats : BucketStats := {}
  cVerifiedDecls : Nat := 0
  cStaticVerifiedDecls : Nat := 0
  cVerifyErrors : Array String := #[]
  costedChecked : Nat := 0
  auditedCostedDecls : Std.TreeMap Name Name nameCmp := {}
  costedIRSummary : CostedIRSummary := {}

private def bumpBucketModule (st : AuditState) (bucket : ExecPackageBucket) : AuditState :=
  let bump (bs : BucketStats) : BucketStats := { bs with modules := bs.modules + 1 }
  match bucket with
  | .contractsExec => { st with contractsStats := bump st.contractsStats }
  | .worldsExec => { st with worldsStats := bump st.worldsStats }
  | .primitivesExec => { st with primitivesStats := bump st.primitivesStats }
  | .candidateExec => { st with candidateStats := bump st.candidateStats }
  | .baselineExec => { st with baselineStats := bump st.baselineStats }

private def recordBucketDecl (st : AuditState) (bucket : ExecPackageBucket)
    (name : Name) (m : IRMetrics) (callees : List Name) (trackGraph : Bool) : AuditState :=
  match bucket with
  | .contractsExec =>
    { st with contractsStats := updateBucketStats st.contractsStats name m callees trackGraph }
  | .worldsExec =>
    { st with worldsStats := updateBucketStats st.worldsStats name m callees trackGraph }
  | .primitivesExec =>
    { st with primitivesStats := updateBucketStats st.primitivesStats name m callees trackGraph }
  | .candidateExec =>
    { st with candidateStats := updateBucketStats st.candidateStats name m callees trackGraph }
  | .baselineExec =>
    { st with baselineStats := updateBucketStats st.baselineStats name m callees trackGraph }

private def runtimeCDefinitionSymbol (env : Environment) (modIdx : ModuleIdx)
    (decl : Decl) : Except String String := do
  let sym ← cDefinitionSymbol env modIdx decl
  if AcornArtifacts.nameEq decl.name `main && !decl.params.isEmpty then
    return "_lean_main"
  else
    return sym

private structure ModuleAuditPiece where
  mod : Name
  bucket : ExecPackageBucket
  cSource : String
  cIndex : CFunctionIndex
  staticConsts : Std.TreeMap String StaticConstCounts compare
  decls : Array Decl
  stats : BucketStats
  cVerifiedDecls : Nat
  cStaticVerifiedDecls : Nat
  cVerifyErrors : Array String

private def mergePieceIntoState (st0 : AuditState) (p : ModuleAuditPiece) : IO AuditState := do
  if st0.auditedModules.contains p.mod then
    throw (IO.userError s!"runtime resource: duplicate audit of executing module {p.mod}")
  let mut errs := st0.cVerifyErrors
  for e in p.cVerifyErrors do
    if errs.size < 20 then errs := errs.push e
  let st : AuditState := {
    st0 with
    auditedModules := st0.auditedModules.insert p.mod
    cSources := st0.cSources.insert p.mod p.cSource
    cIndexes := st0.cIndexes.insert p.mod p.cIndex
    cStaticConsts := st0.cStaticConsts.insert p.mod p.staticConsts
    modDecls := st0.modDecls.insert p.mod p.decls
    cVerifiedDecls := st0.cVerifiedDecls + p.cVerifiedDecls
    cStaticVerifiedDecls := st0.cStaticVerifiedDecls + p.cStaticVerifiedDecls
    cVerifyErrors := errs
  }
  match p.bucket with
  | .contractsExec =>
    return { st with contractsStats := mergeBucketStats st.contractsStats p.stats }
  | .worldsExec => return { st with worldsStats := mergeBucketStats st.worldsStats p.stats }
  | .primitivesExec =>
    return { st with primitivesStats := mergeBucketStats st.primitivesStats p.stats }
  | .candidateExec =>
    return { st with candidateStats := mergeBucketStats st.candidateStats p.stats }
  | .baselineExec => return { st with baselineStats := mergeBucketStats st.baselineStats p.stats }

private def auditOneSharedModulePiece (env : Environment) (mod : Name) (isRoot : Bool)
    (pkgOwner? : Option Name) (irCPaths : NameMap System.FilePath)
    (preSources : NameMap String) (preIndexes : NameMap CFunctionIndex) :
    IO ModuleAuditPiece := do
  unless (env.getModuleIdx? mod).isSome do
    throw (IO.userError s!"runtime resource: executing module {mod} did not enter IR environment")
  let bucket ← IO.ofExcept (classifyBucket isRoot pkgOwner? mod)
  let cSource ← match preSources.find? mod with
    | some src => pure src
    | none => readVerifiedC irCPaths mod
  IO.ofExcept (checkModuleCRuntimeIndexed bucket mod cSource)
  let cIndex := match preIndexes.find? mod with
    | some idx => idx
    | none => indexCFunctions cSource
  let staticConsts := indexCStaticConsts cSource
  let (modIdx, decls) ← IO.ofExcept (moduleIRDecls env mod)
  let mut stats : BucketStats := { modules := 1 }
  let mut cVerifiedDecls := 0
  let mut cStaticVerifiedDecls := 0
  let mut cVerifyErrors : Array String := #[]
  for decl in decls do
    match decl with
    | .extern name .. =>
      throw (IO.userError s!"runtime resource: unreviewed extern declaration {name} in {mod}")
    | .fdecl name params _ body _ =>
      let m ← IO.ofExcept (extractFnMetrics name body)
      let callees := collectDirectCalls body
      let irStatic := extractStaticCounts body
      let cSym ← IO.ofExcept (runtimeCDefinitionSymbol env modIdx decl)
      let stem := Lean.getSymbolStem env name
      match lookupCFunctionBody cIndex cSym with
      | some cBody =>
        cVerifiedDecls := cVerifiedDecls + 1
        if let .error msg := checkCEmitCorrespondence cSym irStatic (countCEmit cBody) then
          if cVerifyErrors.size < 20 then
            cVerifyErrors := cVerifyErrors.push (formatName mod ++ ": " ++ msg)
      | none =>
        let dupFn := hasDuplicateCFn cIndex cSym
        match checkMissingCFunctionEmit cSym stem params.isEmpty irStatic dupFn staticConsts with
        | .ok true => cStaticVerifiedDecls := cStaticVerifiedDecls + 1
        | .ok false => pure ()
        | .error msg =>
          if cVerifyErrors.size < 20 then
            let errLine := formatName mod ++ " (" ++ formatName name ++ "): " ++ msg
            cVerifyErrors := cVerifyErrors.push errLine
      stats := updateBucketStats stats name m callees true
  return {
    mod, bucket, cSource, cIndex, staticConsts, decls, stats,
    cVerifiedDecls, cStaticVerifiedDecls, cVerifyErrors
  }

private def auditOneModuleInEnv (env : Environment) (admittedSet : NameSet)
    (mod : Name) (isRoot : Bool)
    (pkgOwner? : Option Name) (irCPaths : NameMap System.FilePath)
    (isolatedEntry : Bool) (st0 : AuditState)
    (preSources : NameMap String := {}) (preIndexes : NameMap CFunctionIndex := {}) :
    IO (AuditState × ExecPackageBucket) := do
  if st0.auditedModules.contains mod then
    throw (IO.userError s!"runtime resource: duplicate audit of executing module {mod}")
  unless (env.getModuleIdx? mod).isSome do
    throw (IO.userError s!"runtime resource: executing module {mod} did not enter IR environment")
  let bucket ← IO.ofExcept (classifyBucket isRoot pkgOwner? mod)
  let cSource ← match preSources.find? mod with
    | some src => pure src
    | none => readVerifiedC irCPaths mod
  IO.ofExcept (checkModuleCRuntimeIndexed bucket mod cSource)
  let cIndex := match preIndexes.find? mod with
    | some idx => idx
    | none => indexCFunctions cSource
  let staticConsts := indexCStaticConsts cSource
  let (modIdx, decls) ← IO.ofExcept (moduleIRDecls env mod)
  let mut st := bumpBucketModule st0 bucket
  st := {
    st with
    auditedModules := st.auditedModules.insert mod
    cSources := if isolatedEntry then st.cSources else st.cSources.insert mod cSource
    cIndexes := if isolatedEntry then st.cIndexes else st.cIndexes.insert mod cIndex
    cStaticConsts := if isolatedEntry then st.cStaticConsts else st.cStaticConsts.insert mod staticConsts
    modDecls := if isolatedEntry then st.modDecls else st.modDecls.insert mod decls
  }
  let mut entryNodes : Array Name := #[]
  let mut entryAdj : NameMap (List Name) := {}
  for decl in decls do
    match decl with
    | .extern name .. =>
      throw (IO.userError s!"runtime resource: unreviewed extern declaration {name} in {mod}")
    | .fdecl name params _ body _ =>
      let m ← IO.ofExcept (extractFnMetrics name body)
      let callees := collectDirectCalls body
      let irStatic := extractStaticCounts body
      let cSym ← IO.ofExcept (runtimeCDefinitionSymbol env modIdx decl)
      let stem := Lean.getSymbolStem env name
      match lookupCFunctionBody cIndex cSym with
      | some cBody =>
        st := { st with cVerifiedDecls := st.cVerifiedDecls + 1 }
        if let .error msg := checkCEmitCorrespondence cSym irStatic (countCEmit cBody) then
          if st.cVerifyErrors.size < 20 then
            st := { st with cVerifyErrors := st.cVerifyErrors.push (formatName mod ++ ": " ++ msg) }
      | none =>
        let dupFn := hasDuplicateCFn cIndex cSym
        match checkMissingCFunctionEmit cSym stem params.isEmpty irStatic dupFn staticConsts with
        | .ok true =>
          st := { st with cStaticVerifiedDecls := st.cStaticVerifiedDecls + 1 }
        | .ok false => pure ()
        | .error msg =>
          if st.cVerifyErrors.size < 20 then
            let errLine := formatName mod ++ " (" ++ formatName name ++ "): " ++ msg
            st := { st with cVerifyErrors := st.cVerifyErrors.push errLine }
      st := recordBucketDecl st bucket name m callees (!isolatedEntry)
      if isolatedEntry then
        entryNodes := entryNodes.push name
        entryAdj := entryAdj.insert name callees
  if isolatedEntry then
    let _ ← checkMutualSCCs bucket entryNodes entryAdj
    let report ← auditCostedClosedSubset env #[(mod, bucket)]
    let modInEnv (m : Name) : Bool := (env.getModuleIdx? m).isSome
    let entryCIndexes := (st.cIndexes.filter fun m _ => modInEnv m).insert mod cIndex
    let entryCStaticConsts :=
      (st.cStaticConsts.filter fun m _ => modInEnv m).insert mod staticConsts
    let entryModDecls := (st.modDecls.filter fun m _ => modInEnv m).insert mod decls
    let irLookup :=
      buildEnvCostedIRLookup env admittedSet entryCIndexes entryCStaticConsts entryModDecls
    if irLookup.isInlineCompiledPrimitive `Thunk.fn ||
        !irLookup.hasForbiddenCustomLowering `Thunk.fn ||
        !irLookup.hasForbiddenCustomLowering `Thunk.fn._boxed ||
        !irLookup.hasForbiddenCustomLowering `Thunk.fn._redArg ||
        irLookup.hasForbiddenCustomLowering `Prod.fst ||
        !isEnvRegisteredMatcher env `cond.match_1 ||
        isEnvRegisteredMatcher env `Prod.fst then
      throw (IO.userError
        "runtime resource: CostedIR csimp/suffix/matcher self-check failed")
    let loadedAuditedCosted := st.auditedCostedDecls.foldl (init := {}) fun acc d m =>
      if modInEnv m then acc.insert d m else acc
    let irSummary ← IO.ofExcept (verifyCostedReportIR irLookup report
      (extraAuditedCosted := loadedAuditedCosted))
    st := {
      st with
      entryModulesAudited := st.entryModulesAudited + 1
      costedChecked := st.costedChecked + report.totalAuditedDecls
      costedIRSummary := CostedIRSummary.merge st.costedIRSummary irSummary
    }
  return (st, bucket)

public def auditLoadedWith (env : Environment) (loadModules entryModules : Array Name)
    (nativeModules externalNativeMods : Array Name)
    (externalDepOwners : NameMap Name) (irCPaths : NameMap System.FilePath)
    (preSources : NameMap String) (preIndexes : NameMap CFunctionIndex)
    (withEntryEnv : Name → (Environment → IO AuditState) → IO AuditState)
    (hostApps : Bool := false) : IO (Array String) := do
  let closureModules := nativeModules ++ externalNativeMods
  let admittedSet : NameSet := closureModules.foldl (fun acc m => acc.insert m) {}
  let nativeSet : NameSet := nativeModules.foldl (fun acc m => acc.insert m) {}
  let mut sharedModuleBuckets : Array (Name × ExecPackageBucket) := #[]
  for mod in loadModules do
    let isRoot := nativeSet.contains mod
    let bucket ← IO.ofExcept (classifyBucket isRoot (externalDepOwners.find? mod) mod)
    sharedModuleBuckets := sharedModuleBuckets.push (mod, bucket)
  let costedTask ← IO.asTask (prio := .dedicated)
    (auditCostedClosedSubset env sharedModuleBuckets)
  let workers := min 8 (max 1 loadModules.size)
  let mut modTasks : Array (Task (Except IO.Error
      (Except (Nat × IO.Error) (Array (Nat × ModuleAuditPiece))))) := #[]
  for w in [:workers] do
    modTasks := modTasks.push <| ← IO.asTask do
      let mut acc : Array (Nat × ModuleAuditPiece) := #[]
      let mut i := w
      while i < loadModules.size do
        if h : i < loadModules.size then
          let mod := loadModules[i]
          let isRoot := nativeSet.contains mod
          try
            let piece ← auditOneSharedModulePiece env mod isRoot
              (externalDepOwners.find? mod) irCPaths preSources preIndexes
            acc := acc.push (i, piece)
          catch err =>
            return .error (i, err)
        i := i + workers
      return .ok acc
  let mut piecesOpt : Array (Option ModuleAuditPiece) := Array.replicate loadModules.size none
  let mut bestModErr? : Option (Nat × IO.Error) := none
  for task in modTasks do
    match task.get with
    | .error err =>
      if bestModErr?.isNone then bestModErr? := some (loadModules.size, err)
    | .ok (.error (idx, err)) =>
      match bestModErr? with
      | none => bestModErr? := some (idx, err)
      | some (bestIdx, _) =>
        if idx < bestIdx then bestModErr? := some (idx, err)
    | .ok (.ok pairs) =>
      for (idx, piece) in pairs do
        piecesOpt := piecesOpt.setIfInBounds idx (some piece)
  if let some (_, err) := bestModErr? then
    let _ := costedTask.get
    throw err
  let mut st : AuditState := {}
  for pieceOpt in piecesOpt do
    let some piece := pieceOpt
      | do
        let _ := costedTask.get
        throw (IO.userError "runtime resource: missing parallel module audit result")
    try
      st ← mergePieceIntoState st piece
    catch err =>
      let _ := costedTask.get
      throw err
  let sharedCosted ← match costedTask.get with
    | .ok rep => pure rep
    | .error err => throw err
  let sharedIRLookup :=
    buildEnvCostedIRLookup env admittedSet st.cIndexes st.cStaticConsts st.modDecls
  if sharedIRLookup.isInlineCompiledPrimitive `Thunk.fn ||
      !sharedIRLookup.hasForbiddenCustomLowering `Thunk.fn ||
      !sharedIRLookup.hasForbiddenCustomLowering `Thunk.fn._boxed ||
      !sharedIRLookup.hasForbiddenCustomLowering `Thunk.fn._redArg ||
      sharedIRLookup.hasForbiddenCustomLowering `Prod.fst ||
      !isEnvRegisteredMatcher env `cond.match_1 ||
      isEnvRegisteredMatcher env `Prod.fst then
    throw (IO.userError
      "runtime resource: CostedIR csimp/suffix/matcher self-check failed")
  let sharedIRSummary ← IO.ofExcept (verifyCostedReportIR sharedIRLookup sharedCosted)
  let sharedAuditedCosted := collectAuditedCostedDecls sharedCosted {}
  st := {
    st with
    costedChecked := st.costedChecked + sharedCosted.totalAuditedDecls
    auditedCostedDecls := sharedAuditedCosted
    costedIRSummary := CostedIRSummary.merge st.costedIRSummary sharedIRSummary
  }
  if codecRoots.isEmpty then
    throw (IO.userError "runtime resource: empty Layer 0A codec audit inventory")
  let cIndexesSnap := st.cIndexes
  let codecWorkers := min 8 codecRoots.size
  let mut codecTasks : Array (Task (Array (Nat × Option String))) := #[]
  for w in [:codecWorkers] do
    codecTasks := codecTasks.push <| Task.spawn fun _ => Id.run do
      let mut acc : Array (Nat × Option String) := #[]
      let mut i := w
      while i < codecRoots.size do
        if h : i < codecRoots.size then
          let spec := codecRoots[i]
          let res : Except String Unit := do
            unless admittedSet.contains spec.owner do
              throw s!"{spec.owner}: codec owner is not admitted"
            let (modIdx, decl) ← resolveSubjectDecl env spec.owner spec.subject
            let .fdecl name _ _ body _ := decl
              | throw s!"{decl.name}: codec is extern, not fdecl"
            let some cIndex := cIndexesSnap.find? spec.owner
              | throw s!"{spec.owner}: missing C function index"
            let cSym ← cDefinitionSymbol env modIdx decl
            let some cBody := lookupCFunctionBody cIndex cSym
              | throw s!"{name}: emitted C lacks {cSym}"
            let irStatic := extractStaticCounts body
            let cCounts := countCEmit cBody
            checkCEmitCorrespondence cSym irStatic cCounts
            let metrics ← match spec.kind with
              | .transitive =>
                extractTransitiveCodecAux env admittedSet 128 [] name
              | .boundedLoop requireTailCall => do
                let m ← extractFnMetrics name body
                unless m.selfTailCalls + m.selfNonTailCalls > 0 do
                  throw s!"{name}: bounded loop lacks self-recursion"
                if requireTailCall then
                  checkSelfTailJumpIR name body
                  checkSelfTailJumpBody cSym cBody
                pure m
              | .boundaryEntry =>
                extractFnMetrics name body
            checkBudget (formatName name) metrics spec.budget
          acc := acc.push (i, match res with | .ok () => none | .error msg => some msg)
        i := i + codecWorkers
      return acc
  let mut codecErrByIdx : Array (Option String) := Array.replicate codecRoots.size none
  for task in codecTasks do
    for (idx, err?) in task.get do
      codecErrByIdx := codecErrByIdx.setIfInBounds idx err?
  let mut codecErrors : Array String := #[]
  for err? in codecErrByIdx do
    if let some msg := err? then codecErrors := codecErrors.push msg
  unless codecErrors.isEmpty do
    throw (IO.userError
      ("runtime resource: codec audit failures:\n  " ++
        String.intercalate "\n  " codecErrors.toList))
  for entryMod in entryModules do
    let isRoot := nativeSet.contains entryMod
    st ← withEntryEnv entryMod fun entryEnv => do
      let (st', _) ← auditOneModuleInEnv entryEnv admittedSet entryMod isRoot
        (externalDepOwners.find? entryMod) irCPaths true st preSources preIndexes
      return st'
  for mod in closureModules do
    unless st.auditedModules.contains mod do
      throw (IO.userError s!"runtime resource: executing module {mod} was never audited")
  unless st.auditedModules.size == closureModules.size do
    let msg := s!"runtime resource: audited module count ({st.auditedModules.size}) " ++
      s!"disagrees with executing closure ({closureModules.size})"
    throw (IO.userError msg)
  unless st.cVerifyErrors.isEmpty do
    throw (IO.userError
      ("runtime resource: universal IR-to-C emission mismatches:\n  " ++
        String.intercalate "\n  " st.cVerifyErrors.toList))
  unless st.contractsStats.modules > 0 do
    throw (IO.userError "runtime resource: missing acorn-contracts-exec executing package")
  unless st.worldsStats.modules > 0 do
    throw (IO.userError "runtime resource: missing acorn-worlds executing package")
  unless st.primitivesStats.modules > 0 do
    throw (IO.userError "runtime resource: missing acorn-primitives executing package")
  unless st.baselineStats.modules > 0 do
    throw (IO.userError "runtime resource: missing root acorn executing package")
  let allBuckets : List (ExecPackageBucket × BucketStats) := [
    (.contractsExec, st.contractsStats),
    (.worldsExec, st.worldsStats),
    (.primitivesExec, st.primitivesStats),
    (.candidateExec, st.candidateStats),
    (.baselineExec, st.baselineStats)
  ]
  let mut lines : Array String := #[]
  for (bucket, bst) in allBuckets do
    if bst.modules == 0 then continue
    let reviewedCount ← checkMutualSCCs bucket bst.nodes bst.adj
    lines := lines.push (s!"runtime resource ({bucket.label}): {bst.modules} modules, " ++
      s!"{bst.decls} IR decls, maxFn(ops={bst.maxFnIrOps}, objs={bst.maxFnHeapObjects}, " ++
      s!"bytes={bst.maxFnHeapBytes}, closures={bst.maxFnClosureAllocs}, " ++
      s!"apply={bst.maxFnIndirectCalls}, box={bst.maxFnBoxAllocs}), " ++
      s!"total(ops={bst.totalIrOps}, objs={bst.totalHeapObjects}, bytes={bst.totalHeapBytes}), " ++
      s!"selfLoops={bst.selfLoops}, reviewedMutualCycles={reviewedCount}")
    IO.ofExcept (checkBucketBudget bucket bst (packageBudgetFor bucket hostApps))
  unless st.costedChecked > 0 do
    throw (IO.userError "runtime resource: zero executing declarations audited under CostedWith policy")
  unless st.costedIRSummary.costedDeclsVerified > 0 do
    throw (IO.userError
      "runtime resource: zero executing CostedWith declarations verified for IR/C correspondence")
  lines := lines.push (s!"runtime resource (CostedWith IR/C): " ++
    s!"{st.costedIRSummary.costedDeclsVerified} CostedWith decls " ++
    s!"({st.costedIRSummary.costedVariantsVerified} compiled IR variants/specializations), " ++
    s!"{st.costedIRSummary.opHelpersVerified} op-helper edges verified C-backed " ++
    s!"({st.costedIRSummary.ratchetedSelfTailEdges} legacy bounded self-tail, " ++
    s!"{st.costedIRSummary.ratchetedLinearEdges} legacy linear ratchet; 0 unreviewed cycles), " ++
    s!"maxOpHelper(ops={st.costedIRSummary.maxOpIrOps}, objs={st.costedIRSummary.maxOpHeapObjects}, " ++
    s!"bytes={st.costedIRSummary.maxOpHeapBytes}, closures={st.costedIRSummary.maxOpClosureAllocs}, " ++
    s!"apply={st.costedIRSummary.maxOpIndirectCalls}, box={st.costedIRSummary.maxOpBoxAllocs})")
  lines := lines.push (s!"runtime resource: {st.auditedModules.size} executing modules " ++
    s!"({st.entryModulesAudited} entries individually loaded), " ++
    s!"{st.cVerifiedDecls} IR-to-C fns + {st.cStaticVerifiedDecls} static consts verified, " ++
    s!"{codecRoots.size} codec/wire IR+C roots admitted, " ++
    s!"{st.costedChecked} executing decls audited under closed-subset CostedWith policy")
  return lines

public def auditLoaded (env : Environment) (loadModules entryModules : Array Name)
    (nativeModules externalNativeMods : Array Name)
    (externalDepOwners : NameMap Name) (irCPaths : NameMap System.FilePath)
    (withEntryEnv : Name → (Environment → IO AuditState) → IO AuditState)
    (hostApps : Bool := false) : IO Unit := do
  let lines ← auditLoadedWith env loadModules entryModules nativeModules externalNativeMods
    externalDepOwners irCPaths {} {} withEntryEnv hostApps
  for line in lines do
    IO.println line

end AcornNativeRuntimeResources
