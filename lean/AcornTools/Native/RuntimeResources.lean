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
import AcornTools.Native.RuntimeResources.CostedSelfCheckCore
import AcornTools.Native.RuntimeResources.CostedSelfCheckHardening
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
  contractsStats : BucketStats := {}
  worldsStats : BucketStats := {}
  primitivesStats : BucketStats := {}
  candidateStats : BucketStats := {}
  baselineStats : BucketStats := {}
  cVerifiedDecls : Nat := 0
  cStaticVerifiedDecls : Nat := 0
  cVerifyErrors : Array String := #[]
  costedChecked : Nat := 0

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
    mod, bucket, cSource, cIndex, stats,
    cVerifiedDecls, cStaticVerifiedDecls, cVerifyErrors
  }

private def auditOneModuleInEnv (env : Environment) (mod : Name) (isRoot : Bool)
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
    cSources := st.cSources.insert mod cSource
    cIndexes := st.cIndexes.insert mod cIndex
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
    let checked ← auditCostedClosedSubset env #[(mod, bucket)]
    st := {
      st with
      entryModulesAudited := st.entryModulesAudited + 1
      costedChecked := st.costedChecked + checked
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
    | .ok n => pure n
    | .error err => throw err
  st := { st with costedChecked := st.costedChecked + sharedCosted }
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
      let (st', _) ← auditOneModuleInEnv entryEnv entryMod isRoot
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

private theorem selfCheck_costedPure_and_scc_refusal :
    let type0 := Lean.Expr.sort (.succ .zero)
    let eMk := Lean.Expr.const `Acorn.CostedWith.mk []
    let ePrivMk := Lean.Expr.const (mkPrivName `AcornContracts.Cost `Acorn.CostedWith.mk) []
    let ePureMkCosted := Lean.Expr.app (.app (.const `Pure.mk []) (.const `Acorn.Costed [])) (.bvar 0)
    let ePureMkAlias := Lean.Expr.app (.app (.const `Pure.mk []) (.const `Test.MyCosted [])) (.bvar 0)
    let ePureMkPoly := Lean.Expr.app (.app (.const `Pure.mk []) (.bvar 0)) (.bvar 1)
    let ePureMkTrans := Lean.Expr.app (.app (.const `Pure.mk [])
      (.app (.app (.const `StateT []) (.const `Nat [])) (.const `Test.MyCosted []))) (.bvar 0)
    let ePureMkOpt := Lean.Expr.app (.app (.const `Pure.mk []) (.const `Option [])) (.bvar 0)
    let eInstEscape := Lean.Expr.app (.const `Test.polyHelper [])
      (.app (.const `Acorn.CostedWith.instPure []) (.const `Acorn.Site []))
    let eDirectPureInst := Lean.Expr.app (.app (.app (.app (.const `Pure.pure [])
      (.app (.const `Acorn.CostedWith []) (.const `Acorn.Site [])))
      (.app (.const `Acorn.CostedWith.instPure []) (.const `Acorn.Site [])))
      (.const `Nat [])) (.bvar 0)
    let eCandPure := Lean.Expr.app (.app (.app (.const `Acorn.CostedWith.pure [])
      (.const `Acorn.Site [])) (.const `Nat [])) (.bvar 0)
    let eCandPureAlias := Lean.Expr.app (.app (.app (.const `Pure.pure [])
      (.const `Test.MyCosted [])) (.bvar 0)) (.bvar 1)
    let eCandPurePoly := Lean.Expr.app (.app (.app (.const `Pure.pure [])
      (.bvar 2)) (.bvar 1)) (.bvar 0)
    let eCandPureOpt := Lean.Expr.app (.app (.app (.const `Pure.pure [])
      (.const `Test.MyOpt [])) (.bvar 1)) (.bvar 0)
    let ePureMkCycle := Lean.Expr.app (.app (.const `Pure.mk []) (.const `Test.Cycle [])) (.bvar 0)
    let fWrapCosted := Lean.Expr.app (.const `Test.Wrap []) (.const `Acorn.Costed [])
    let fWrapOptCosted := Lean.Expr.app (.const `Test.WrapOpt []) (.const `Acorn.Costed [])
    let fWrapCustom := Lean.Expr.app (.const `Test.Wrap []) (.const `Test.Custom [])
    let fEtaIdCustom := Lean.Expr.lam `α type0
      (.app (.const `Id []) (.app (.const `Test.Custom []) (.bvar 0))) .default
    let fEtaStateCustom := Lean.Expr.lam `α type0
      (.app (.app (.app (.const `StateT []) (.const `Nat [])) (.const `Option []))
        (.app (.const `Test.Custom []) (.bvar 0))) .default
    let fEtaLooseBVar := Lean.Expr.lam `α type0
      (.app (.app (.const `Except []) (.bvar 0)) (.bvar 0)) .default
    let fNestedLam := Lean.Expr.lam `α type0
      (.lam `β type0 (.app (.const `Option []) (.bvar 0)) .default) .default
    let fEtaExcept := Lean.Expr.lam `α type0
      (.app (.app (.const `Except []) (.const `String [])) (.bvar 0)) .default
    let ePureMkWrapCosted := Lean.Expr.app (.app (.const `Pure.mk []) fWrapCosted) (.bvar 0)
    let eCandPureWrapCosted := Lean.Expr.app (.app (.app (.const `Pure.pure [])
      fWrapCosted) (.bvar 1)) (.bvar 0)
    let ePureMkWrapOptCosted := Lean.Expr.app (.app (.const `Pure.mk []) fWrapOptCosted) (.bvar 0)
    let ePureMkWrapCustom := Lean.Expr.app (.app (.const `Pure.mk []) fWrapCustom) (.bvar 0)
    let ePureMkEtaIdCustom := Lean.Expr.app (.app (.const `Pure.mk []) fEtaIdCustom) (.bvar 0)
    let eCandPureEtaIdCustom := Lean.Expr.app (.app (.app (.const `Pure.pure [])
      fEtaIdCustom) (.bvar 1)) (.bvar 0)
    let ePureMkEtaStateCustom := Lean.Expr.app (.app (.const `Pure.mk []) fEtaStateCustom) (.bvar 0)
    let ePureMkEtaLooseBVar := Lean.Expr.app (.app (.const `Pure.mk []) fEtaLooseBVar) (.bvar 0)
    let ePureMkNestedLam := Lean.Expr.app (.app (.const `Pure.mk []) fNestedLam) (.bvar 0)
    let ePureMkEtaExcept := Lean.Expr.app (.app (.const `Pure.mk []) fEtaExcept) (.bvar 0)
    let eCandPureEtaExcept := Lean.Expr.app (.app (.app (.const `Pure.pure [])
      fEtaExcept) (.bvar 1)) (.bvar 0)
    (checkCostedExprClosedSubset syntheticCostedLookup .baselineExec `Test.a eMk).isOk = false ∧
    (checkCostedExprClosedSubset syntheticCostedLookup .baselineExec `Test.b ePrivMk).isOk = false ∧
    (checkCostedExprClosedSubset syntheticCostedLookup .baselineExec `Test.c ePureMkCosted).isOk = false ∧
    (checkCostedExprClosedSubset syntheticCostedLookup .baselineExec `Test.d ePureMkAlias).isOk = false ∧
    (checkCostedExprClosedSubset syntheticCostedLookup .baselineExec `Test.e ePureMkPoly).isOk = false ∧
    (checkCostedExprClosedSubset syntheticCostedLookup .baselineExec `Test.f ePureMkTrans).isOk = false ∧
    (checkCostedExprClosedSubset syntheticCostedLookup .baselineExec `Test.g ePureMkCycle).isOk = false ∧
    (checkCostedExprClosedSubset syntheticCostedLookup .baselineExec `Test.h ePureMkOpt).isOk = true ∧
    (checkCostedExprClosedSubset syntheticCostedLookup .baselineExec `Test.i eInstEscape).isOk = false ∧
    (checkCostedExprClosedSubset syntheticCostedLookup .baselineExec `Test.j eDirectPureInst).isOk = true ∧
    (checkCostedExprClosedSubset syntheticCostedLookup .baselineExec `Test.k eCandPure).isOk = true ∧
    (checkCostedExprClosedSubset syntheticCostedLookup .candidateExec `Test.l eDirectPureInst).isOk = false ∧
    (checkCostedExprClosedSubset syntheticCostedLookup .candidateExec `Test.m eCandPure).isOk = false ∧
    (checkCostedExprClosedSubset syntheticCostedLookup .candidateExec `Test.n eCandPureAlias).isOk = false ∧
    (checkCostedExprClosedSubset syntheticCostedLookup .candidateExec `Test.o eCandPurePoly).isOk = false ∧
    (checkCostedExprClosedSubset syntheticCostedLookup .candidateExec `Test.p eCandPureOpt).isOk = true ∧
    (checkCostedExprClosedSubset syntheticCostedLookup .baselineExec `Test.q ePureMkWrapCosted).isOk = false ∧
    (checkCostedExprClosedSubset syntheticCostedLookup .candidateExec `Test.r eCandPureWrapCosted).isOk = false ∧
    (checkCostedExprClosedSubset syntheticCostedLookup .baselineExec `Test.s ePureMkWrapOptCosted).isOk = false ∧
    (checkCostedExprClosedSubset syntheticCostedLookup .baselineExec `Test.t ePureMkWrapCustom).isOk = false ∧
    (checkCostedExprClosedSubset syntheticCostedLookup .baselineExec `Test.u ePureMkEtaIdCustom).isOk = false ∧
    (checkCostedExprClosedSubset syntheticCostedLookup .candidateExec `Test.v eCandPureEtaIdCustom).isOk = false ∧
    (checkCostedExprClosedSubset syntheticCostedLookup .baselineExec `Test.w ePureMkEtaStateCustom).isOk = false ∧
    (checkCostedExprClosedSubset syntheticCostedLookup .baselineExec `Test.x ePureMkEtaLooseBVar).isOk = false ∧
    (checkCostedExprClosedSubset syntheticCostedLookup .baselineExec `Test.y ePureMkNestedLam).isOk = false ∧
    (checkCostedExprClosedSubset syntheticCostedLookup .baselineExec `Test.z ePureMkEtaExcept).isOk = true ∧
    (checkCostedExprClosedSubset syntheticCostedLookup .candidateExec `Test.aa eCandPureEtaExcept).isOk = true ∧
    (findMutualRecursionSCCsIdx 2 #[[1], [0]]).size = 1 ∧
    (findMutualRecursionSCCsIdx 2 #[[1], []]).size = 0 ∧
    isReviewedMutualSCC .contractsExec #[
      mkPrivName `AcornContracts.Json `Acorn.Json.fields,
      mkPrivName `AcornContracts.Json `Acorn.Json.value,
      mkPrivName `AcornContracts.Json `Acorn.Json.elements] = true ∧
    isReviewedMutualSCC .contractsExec #[
      mkPrivName `AcornContracts.Json `Acorn.Json.fields,
      mkPrivName `AcornContracts.Json `Acorn.Json.value] = false ∧
    isReviewedMutualSCC .candidateExec #[
      mkPrivName `AcornContracts.Json `Acorn.Json.fields,
      mkPrivName `AcornContracts.Json `Acorn.Json.value,
      mkPrivName `AcornContracts.Json `Acorn.Json.elements] = false ∧
    (classifyBucket true none `AcornCandidate.V2).toOption = some .candidateExec ∧
    (classifyBucket true none `Acorn.Candidate.V2).toOption = some .candidateExec ∧
    (classifyBucket true none `Entry.Candidate.V2).toOption = some .candidateExec ∧
    isPureCRuntimeModule .candidateExec `Entry.Candidate.V2 = true ∧
    (classifyBucket true none `Entry.WireAgent).toOption = some .baselineExec ∧
    (classifyBucket true none `AcornContracts.Codec).toOption = some .contractsExec ∧
    (classifyBucket true none `Acorn.SwiftTd).toOption = some .baselineExec ∧
    (classifyBucket true none `AcornVerif.Kernel).isOk = false ∧
    (classifyBucket true (some `«acorn-worlds») `AcornWorlds.Action).isOk = false ∧
    (classifyBucket false (some `«acorn-contracts-exec») `AcornContracts.Codec).toOption =
      some .contractsExec ∧
    (classifyBucket false (some `acorn) `Acorn.SwiftTd).isOk = false ∧
    (classifyBucket false (some `«unknown-pkg») `Foo).isOk = false ∧
    (classifyBucket false none `Acorn.State).isOk = false := by
  obtain ⟨hC1, hC2, hC3, hC4, hC5, hC6, hC7, hC8, hC9, hC10, hC11, hC12, hC13, hC14,
    hC15, hC16, hC17, hC18, hC19, hC20, hC21, hC22, hC23, hC24, hC25, hC26, hC27⟩ :=
    selfCheck_costed_closedSubset
  obtain ⟨hS1, hS2, hS3, hS4, hS5⟩ := selfCheck_scc_refusal
  obtain ⟨hB1, hB2, hB3, hB4, hB5, hB6, hB7, hB8, hB9, hB10, hB11, hB12⟩ :=
    selfCheck_classifyBucket
  exact ⟨hC1, hC2, hC3, hC4, hC5, hC6, hC7, hC8, hC9, hC10, hC11, hC12, hC13, hC14,
    hC15, hC16, hC17, hC18, hC19, hC20, hC21, hC22, hC23, hC24, hC25, hC26, hC27,
    hS1, hS2, hS3, hS4, hS5,
    hB1, hB2, hB3, isPureCRuntimeModule_candidate_entry,
    hB4, hB5, hB6, hB7, hB8, hB9, hB10, hB11, hB12⟩

private theorem selfCheck_costed_hardening_wired : True :=
  (fun _ => trivial) selfCheck_costed_v1_functor_and_existential

end AcornNativeRuntimeResources
