module

public import Lean.Environment
public import AcornTools.Native.RuntimeResources.Metrics
import AcornTools.Artifacts

namespace AcornNativeRuntimeResources
open Lean

private def userNameOf : Name → Name
  | .str (.num _ _) s => .str .anonymous s
  | .str p s =>
    match userNameOf p with
    | .anonymous => .str .anonymous s
    | p' => .str p' s
  | _ => .anonymous

private def matchesLogicalName (c target : Name) : Bool :=
  AcornArtifacts.nameEq c target || AcornArtifacts.nameEq (userNameOf c) target

public def isCostedTypeName (c : Name) : Bool :=
  matchesLogicalName c `Acorn.CostedWith || matchesLogicalName c `Acorn.Costed

public def isCostedMkName (c : Name) : Bool :=
  matchesLogicalName c `Acorn.CostedWith.mk || matchesLogicalName c `Acorn.Costed.mk

public def isCostedPureName (c : Name) : Bool :=
  matchesLogicalName c `Acorn.CostedWith.pure || matchesLogicalName c `Acorn.Costed.pure

public def isCostedInstPureName (c : Name) : Bool :=
  matchesLogicalName c `Acorn.CostedWith.instPure

public def safeNonCostedBaseFunctorArities : List (Name × Nat) := [
  (`Option, 0), (`Id, 0), (`IO, 0), (`List, 0), (`Array, 0), (`Task, 0), (`BaseIO, 0),
  (`Std.Internal.IO.Async.Async, 0),
  (`Except, 1), (`EIO, 1), (`StateM, 1), (`Std.Internal.IO.Async.EAsync, 1),
  (`EST, 2), (`EStateM, 2)
]

public def safeNonCostedBaseFunctors : List Name :=
  safeNonCostedBaseFunctorArities.map Prod.fst

public def safeNonCostedTransformerFunctors : List Name := [
  `ExceptT, `StateT, `ReaderT
]

private def safeNonCostedBaseFunctorArity? (c : Name) : Option Nat :=
  (safeNonCostedBaseFunctorArities.find? fun (n, _) => AcornArtifacts.nameEq n c).map Prod.snd

private def appHeadAndArgsAux : Lean.Expr → List Lean.Expr → Lean.Expr × List Lean.Expr
  | .mdata _ inner, acc => appHeadAndArgsAux inner acc
  | .app fn arg, acc => appHeadAndArgsAux fn (arg :: acc)
  | head, acc => (head, acc)

private def appHeadAndArgs (e : Lean.Expr) : Lean.Expr × List Lean.Expr :=
  appHeadAndArgsAux e []

private def stripMData : Lean.Expr → Lean.Expr
  | .mdata _ inner => stripMData inner
  | e => e

private def exprHasLooseBVar (idx : Nat) : Lean.Expr → Bool
  | .bvar i => i == idx
  | .mdata _ inner => exprHasLooseBVar idx inner
  | .proj _ _ s => exprHasLooseBVar idx s
  | .app fn arg => exprHasLooseBVar idx fn || exprHasLooseBVar idx arg
  | .lam _ ty body _ => exprHasLooseBVar idx ty || exprHasLooseBVar (idx + 1) body
  | .forallE _ ty body _ => exprHasLooseBVar idx ty || exprHasLooseBVar (idx + 1) body
  | .letE _ ty val body _ =>
    exprHasLooseBVar idx ty || exprHasLooseBVar idx val || exprHasLooseBVar (idx + 1) body
  | _ => false

private def peelEtaFunctor? (e : Lean.Expr) : Option Lean.Expr :=
  match stripMData e with
  | .lam _ _ body _ =>
    match stripMData body with
    | .app fn arg =>
      match stripMData arg with
      | .bvar 0 => if exprHasLooseBVar 0 fn then none else some fn
      | _ => none
    | _ => none
  | other => some other

private def exprMentionsCostedConst (lookupDef? : Name → Option Lean.Expr) :
    Nat → List Name → Lean.Expr → Bool
  | 0, _, _ => true
  | fuel + 1, visited, e =>
    match e with
    | .mdata _ inner => exprMentionsCostedConst lookupDef? fuel visited inner
    | .const c _ =>
      if isCostedTypeName c || isCostedMkName c || isCostedPureName c || isCostedInstPureName c then
        true
      else if visited.any (AcornArtifacts.nameEq · c) then false
      else
        match lookupDef? c with
        | some body => exprMentionsCostedConst lookupDef? fuel (c :: visited) body
        | none => false
    | .app fn arg =>
      exprMentionsCostedConst lookupDef? fuel visited fn ||
      exprMentionsCostedConst lookupDef? fuel visited arg
    | .lam _ ty body _ =>
      exprMentionsCostedConst lookupDef? fuel visited ty ||
      exprMentionsCostedConst lookupDef? fuel visited body
    | .forallE _ ty body _ =>
      exprMentionsCostedConst lookupDef? fuel visited ty ||
      exprMentionsCostedConst lookupDef? fuel visited body
    | .letE _ ty val body _ =>
      exprMentionsCostedConst lookupDef? fuel visited ty ||
      exprMentionsCostedConst lookupDef? fuel visited val ||
      exprMentionsCostedConst lookupDef? fuel visited body
    | .proj _ _ s => exprMentionsCostedConst lookupDef? fuel visited s
    | _ => false

private def functorIsSafeNonCostedAux (lookupDef? : Name → Option Lean.Expr) :
    Nat → List Name → Lean.Expr → Bool
  | 0, _, _ => false
  | fuel + 1, visited, e =>
    if exprMentionsCostedConst lookupDef? 32 [] e then false
    else
      match peelEtaFunctor? e with
      | none => false
      | some core =>
        let (head, args) := appHeadAndArgs core
        match head with
        | .const c _ =>
          match safeNonCostedBaseFunctorArity? c with
          | some expectedArity => args.length == expectedArity
          | none =>
            if safeNonCostedTransformerFunctors.any (AcornArtifacts.nameEq · c) then
              match args with
              | [_, innerM] => functorIsSafeNonCostedAux lookupDef? fuel visited innerM
              | _ => false
            else if !args.isEmpty || visited.any (AcornArtifacts.nameEq · c) then false
            else
              match lookupDef? c with
              | some body => functorIsSafeNonCostedAux lookupDef? fuel (c :: visited) body
              | none => false
        | _ => false

public def functorIsSafeNonCosted (lookupDef? : Name → Option Lean.Expr) (e : Lean.Expr) : Bool :=
  functorIsSafeNonCostedAux lookupDef? 32 [] e

private def checkCostedExprAux (lookupDef? : Name → Option Lean.Expr)
    (bucket : ExecPackageBucket) (declName : Name)
    (allowBarePureHead allowDirectInstPure : Bool) : Lean.Expr → Except String Unit
  | .bvar _ | .fvar _ | .mvar _ | .sort _ | .lit _ => .ok ()
  | .mdata _ inner =>
    checkCostedExprAux lookupDef? bucket declName allowBarePureHead allowDirectInstPure inner
  | .proj _ _ s =>
    checkCostedExprAux lookupDef? bucket declName false false s
  | .lam _ ty body _ => do
    checkCostedExprAux lookupDef? bucket declName false false ty
    checkCostedExprAux lookupDef? bucket declName false false body
  | .forallE _ ty body _ => do
    checkCostedExprAux lookupDef? bucket declName false false ty
    checkCostedExprAux lookupDef? bucket declName false false body
  | .letE _ ty val body _ => do
    checkCostedExprAux lookupDef? bucket declName false false ty
    checkCostedExprAux lookupDef? bucket declName false false val
    checkCostedExprAux lookupDef? bucket declName false false body
  | .const c _ => do
    if isCostedMkName c then
      throw (formatName declName ++ ": forbidden direct CostedWith.mk/Costed.mk constructor reference")
    if AcornArtifacts.nameEq c `Pure.mk && !allowBarePureHead then
      throw (formatName declName ++ ": forbidden bare Pure.mk reference outside allowlisted functor")
    if isCostedInstPureName c then
      if bucket == .candidateExec || !allowDirectInstPure then
        throw (formatName declName ++ ": forbidden Acorn.CostedWith.instPure escape")
    if bucket == .candidateExec then
      if isCostedPureName c then
        throw (formatName declName ++ ": forbidden CostedWith.pure/Costed.pure in candidate module")
      if AcornArtifacts.nameEq c `Pure.pure && !allowBarePureHead then
        throw (formatName declName ++ ": forbidden bare Pure.pure in candidate module")
  | .app fn arg => do
    let (head, args) := appHeadAndArgs (.app fn arg)
    match head with
    | .const c _ =>
      if AcornArtifacts.nameEq c `Pure.mk then
        match args with
        | f :: _ =>
          unless functorIsSafeNonCosted lookupDef? f do
            throw (formatName declName ++
              ": forbidden Pure.mk targeting CostedWith or non-allowlisted functor")
        | [] =>
          throw (formatName declName ++ ": forbidden bare Pure.mk")
      else if AcornArtifacts.nameEq c `Pure.pure && bucket == .candidateExec then
        match args with
        | f :: _ =>
          unless functorIsSafeNonCosted lookupDef? f do
            throw (formatName declName ++
              ": forbidden Pure.pure targeting CostedWith or non-allowlisted functor in candidate module")
        | [] =>
          throw (formatName declName ++ ": forbidden bare Pure.pure in candidate module")
    | _ => pure ()
    let headIsPureOrMk := match head with
      | .const c _ => AcornArtifacts.nameEq c `Pure.mk || AcornArtifacts.nameEq c `Pure.pure
      | _ => false
    let argIsDirectInstPure :=
      bucket != .candidateExec &&
      (match head with | .const c _ => AcornArtifacts.nameEq c `Pure.pure | _ => false) &&
      args.length == 2
    let fnAllowInst := allowDirectInstPure &&
      (match head with | .const c _ => isCostedInstPureName c | _ => false)
    checkCostedExprAux lookupDef? bucket declName headIsPureOrMk fnAllowInst fn
    checkCostedExprAux lookupDef? bucket declName false argIsDirectInstPure arg

public def checkCostedExprClosedSubset (lookupDef? : Name → Option Lean.Expr)
    (bucket : ExecPackageBucket) (declName : Name) (e : Lean.Expr) : Except String Unit :=
  checkCostedExprAux lookupDef? bucket declName false false e

private def auditCostedOneModule (lookupDef? : Name → Option Lean.Expr) (env : Environment)
    (mod : Name) (bucket : ExecPackageBucket) : Except String Nat := do
  if AcornArtifacts.nameEq mod `AcornContracts.Cost then return 0
  let some modIdx := env.getModuleIdx? mod
    | throw s!"runtime resource: missing module index for {mod}"
  let some mdata := env.header.moduleData[modIdx.toNat]?
    | throw s!"runtime resource: missing module data for {mod}"
  let mut auditedDecls := 0
  for info in mdata.constants do
    match info with
    | .defnInfo dinfo =>
      auditedDecls := auditedDecls + 1
      checkCostedExprClosedSubset lookupDef? bucket dinfo.name dinfo.value
    | .opaqueInfo oinfo =>
      auditedDecls := auditedDecls + 1
      checkCostedExprClosedSubset lookupDef? bucket oinfo.name oinfo.value
    | _ => continue
  return auditedDecls

public def auditCostedClosedSubset (env : Environment)
    (loadedModuleBuckets : Array (Name × ExecPackageBucket)) : IO Nat := do
  let lookupDef? : Name → Option Lean.Expr := fun n =>
    match env.find? n with
    | some (.defnInfo di) => some di.value
    | _ => none
  if loadedModuleBuckets.size ≤ 1 then
    let mut total := 0
    for (mod, bucket) in loadedModuleBuckets do
      total := total + (← IO.ofExcept (auditCostedOneModule lookupDef? env mod bucket))
    return total
  let workers := min 8 loadedModuleBuckets.size
  let mut tasks : Array (Task (Except (Nat × String) Nat)) := #[]
  for w in [:workers] do
    tasks := tasks.push <| Task.spawn fun _ => Id.run do
      let mut sum := 0
      let mut i := w
      while i < loadedModuleBuckets.size do
        if h : i < loadedModuleBuckets.size then
          let (mod, bucket) := loadedModuleBuckets[i]
          match auditCostedOneModule lookupDef? env mod bucket with
          | .ok n => sum := sum + n
          | .error msg => return .error (i, msg)
        i := i + workers
      return .ok sum
  let mut total := 0
  let mut bestErr? : Option (Nat × String) := none
  for task in tasks do
    match task.get with
    | .ok n => total := total + n
    | .error (idx, msg) =>
      match bestErr? with
      | none => bestErr? := some (idx, msg)
      | some (bestIdx, _) =>
        if idx < bestIdx then bestErr? := some (idx, msg)
  if let some (_, msg) := bestErr? then
    throw (IO.userError msg)
  return total

public def syntheticCostedLookup (n : Name) : Option Lean.Expr :=
  let type0 := Lean.Expr.sort (.succ .zero)
  let typeArrow := Lean.Expr.forallE `α type0 type0 .default
  if AcornArtifacts.nameEq n `Test.MyCosted then some (.const `Acorn.Costed [])
  else if AcornArtifacts.nameEq n `Test.MyOpt then some (.const `Option [])
  else if AcornArtifacts.nameEq n `Test.Cycle then some (.const `Test.Cycle [])
  else if AcornArtifacts.nameEq n `Test.Wrap then
    some (.lam `f typeArrow
      (.lam `α type0 (.app (.const `Id []) (.app (.bvar 1) (.bvar 0))) .default) .default)
  else if AcornArtifacts.nameEq n `Test.WrapOpt then
    some (.lam `f typeArrow
      (.lam `α type0 (.app (.const `Option []) (.app (.bvar 1) (.bvar 0))) .default) .default)
  else none

public theorem selfCheck_costed_closedSubset :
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
    let eCandPure := Lean.Expr.app (.const `Acorn.CostedWith.pure []) (.bvar 0)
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
    (checkCostedExprClosedSubset syntheticCostedLookup .candidateExec `Test.aa eCandPureEtaExcept).isOk = true := by
  decide

end AcornNativeRuntimeResources
