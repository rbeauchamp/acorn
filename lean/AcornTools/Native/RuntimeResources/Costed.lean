module

public import Lean.Environment
public import AcornTools.Artifacts
public import AcornTools.Native.RuntimeResources.Metrics
public import AcornTools.Native.RuntimeResources.CostedAllowlist
public import AcornTools.Native.RuntimeResources.CostedCheck
import Lean.Meta.InferType
import AcornTools.ModuleInventory

namespace AcornNativeRuntimeResources
open Lean

@[expose] public def infDepth : Nat := 1000000

@[expose] public def typeCostedMode (fuelDefault checkExistential : Bool) : UInt8 :=
  (if fuelDefault then 2 else 0) + (if checkExistential then 1 else 0)

private structure WorkerCtx where
  env : Environment
  execModIdxMask : Array Bool
  importedCSimp : CSimpTargetSet

private structure WorkerCache where
  typeDef : Std.HashMap Name (Option Lean.Expr) := {}
  typeDefPoly : Std.HashMap (Name × List Level) (Option Lean.Expr) := {}
  inductInfo : Std.HashMap Name (Option InductLookup) := {}
  inductInfoPoly : Std.HashMap (Name × List Level) (Option InductLookup) := {}
  ctorInfo : Std.HashMap Name (Option (Nat × Nat × List Lean.Expr)) := {}
  ctorInfoPoly : Std.HashMap (Name × List Level) (Option (Nat × Nat × List Lean.Expr)) := {}
  casesOnInfo : Std.HashMap Name (Option (Nat × Nat)) := {}
  opHelper : Std.HashMap Name (Option Lean.Expr) := {}
  opHelperPoly : Std.HashMap (Name × List Level) (Option Lean.Expr) := {}
  recElim : Std.HashMap Name Bool := {}
  allowedExt : Std.HashMap Name Bool := {}
  recMotiveIdxs : Std.HashMap Name (Option (List Nat)) := {}
  argSpec : Std.HashMap Name DeclArgSpec := {}
  isPropClosed : Std.HashMap Lean.Expr Bool := {}
  whnfDeep : Std.HashMap (Nat × Lean.Expr) Lean.Expr := {}
  typeCosted : Std.HashMap (UInt8 × Lean.Expr) Bool := {}
  nonPropSort : Std.HashMap Lean.Expr Bool := {}
  sortGeTwoTypeDef : Std.HashMap Lean.Expr Bool := {}
  declRetMeta : Std.HashMap Lean.Expr (Bool × Bool) := {}
  isTypeOrCont : Std.HashMap Lean.Expr Bool := {}
  isTypeDefTy : Std.HashMap Lean.Expr Bool := {}
  sortGeTwo : Std.HashMap Lean.Expr Bool := {}
  functorSafe : Std.HashMap Lean.Expr Bool := {}

private def constLevelParamsEmpty (env : Environment) (n : Name) : Bool :=
  match env.find? n with
  | some info => info.levelParams.isEmpty
  | none => true

private def envDefTypeAndValue? (env : Environment) (n : Name) (us : List Level) :
    Option (Lean.Expr × Lean.Expr) :=
  match env.find? n with
  | some (.defnInfo di) =>
    some (substLevelParams di.levelParams us di.type, substLevelParams di.levelParams us di.value)
  | some (.opaqueInfo oi) =>
    some (substLevelParams oi.levelParams us oi.type, substLevelParams oi.levelParams us oi.value)
  | _ => none

private def lookupCtorArityUncached (env : Environment) (n : Name) : Option (Nat × Nat) :=
  match env.find? n with
  | some (.ctorInfo ci) => some (ci.numParams, ci.numFields)
  | _ => none

private def isPropDeclTypeM (cacheRef : IO.Ref WorkerCache) (ty : Lean.Expr) : Meta.MetaM Bool := do
  let retTy := forallReturnType ty
  let key := if !retTy.hasLooseBVars && !retTy.hasFVar && !retTy.hasMVar then retTy else ty
  let canCache := !key.hasLooseBVars && !key.hasFVar && !key.hasMVar
  if canCache then
    if let some res := (← cacheRef.get).isPropClosed.get? key then
      return res
  let saved ← Meta.saveState
  let res? ← Core.withCurrHeartbeats <| tryCatchRuntimeEx (do
    let r ← Meta.isProp key
    return some r) (fun _ => do
    saved.restore
    return none)
  match res? with
  | some res =>
    if canCache then
      cacheRef.modify fun c => { c with isPropClosed := c.isPropClosed.insert key res }
    return res
  | none => return false

private def extractCtorFields (numParams : Nat) (ctorTy : Lean.Expr) : List Lean.Expr :=
  let rec dropParams : Nat → Lean.Expr → Lean.Expr
    | 0, e => stripMData e
    | k + 1, e =>
      match stripMData e with
      | .forallE _ _ body _ => dropParams k body
      | other => other
  let rec collectFields : Nat → Lean.Expr → List Lean.Expr → List Lean.Expr
    | 0, _, fs => fs.reverse
    | fuel + 1, e, fs =>
      match stripMData e with
      | .forallE _ dom body _ =>
        collectFields fuel body (dom :: fs)
      | .letE _ _ val body _ =>
        collectFields fuel (substBVarsAt 1 [val] true 0 body) fs
      | _ => fs.reverse
  collectFields 256 (dropParams numParams ctorTy) []

private def extractParamTypes (numParams : Nat) (indTy : Lean.Expr) : List Lean.Expr :=
  let rec go : Nat → Nat → Lean.Expr → List Lean.Expr → List Lean.Expr
    | _, 0, _, acc => acc.reverse
    | 0, _, _, acc => acc.reverse
    | fuel + 1, k + 1, e, acc =>
      match stripMData e with
      | .forallE _ dom body _ => go fuel k body (dom :: acc)
      | .letE _ _ val body _ => go fuel (k + 1) (substBVarsAt 1 [val] true 0 body) acc
      | _ => acc.reverse
  go 256 numParams indTy []

private def lookupInductInfoUncached (env : Environment) (n : Name) (us : List Level) :
    Option InductLookup :=
  match env.find? n with
  | some (.inductInfo iv) =>
    let ivType := substLevelParams iv.levelParams us iv.type
    let isRec := iv.isRec || iv.isNested || iv.all.length > 1
    if exprIsProp (forallReturnType ivType) then
      some (.induct true isRec iv.numParams [] [])
    else
      let paramTypes := extractParamTypes iv.numParams ivType
      let ctorFields := iv.ctors.foldl (fun acc ctorName =>
        match env.find? ctorName with
        | some (.ctorInfo ci) =>
          let ciType := substLevelParams ci.levelParams us ci.type
          extractCtorFields iv.numParams ciType :: acc
        | _ => acc) []
      some (.induct false isRec iv.numParams paramTypes ctorFields)
  | some info =>
    let infoType := substLevelParams info.levelParams us info.type
    if exprIsProp (forallReturnType infoType) then some .propHead else some .nonInduct
  | none => none

private def lookupTypeDefUncached (env : Environment) (n : Name) (us : List Level) :
    Option Lean.Expr :=
  lookupTypeDefWith (envDefTypeAndValue? env) (lookupInductInfoUncached env)
    (lookupCtorArityUncached env) env.isProjectionFn n us

private def lookupCtorInfoUncached (env : Environment) (n : Name) (us : List Level) :
    Option (Nat × Nat × List Lean.Expr) :=
  match env.find? n with
  | some (.ctorInfo ci) =>
    let ciType := substLevelParams ci.levelParams us ci.type
    let fields := extractCtorFields ci.numParams ciType
    if fields.length == ci.numFields then some (ci.numParams, ci.numFields, fields) else none
  | _ => none

private def lookupCasesOnInfoUncached (env : Environment) (n : Name) : Option (Nat × Nat) :=
  if Lean.isCasesOnRecursor env n then
    match env.find? n.getPrefix with
    | some (.inductInfo iv) =>
      if iv.all.length == 1 then some (iv.numParams + iv.numIndices + 2, iv.ctors.length)
      else none
    | _ => none
  else none

private def lookupOpHelperUncached (ctx : WorkerCtx) (isRecElim : Bool) (n : Name)
    (us : List Level) : Option Lean.Expr :=
  let hasCSimp := hasCSimpReplacementWith ctx.importedCSimp ctx.env
  match ctx.env.constants.map₁.findConstModIdxCached? n with
  | some modIdx =>
    if ctx.execModIdxMask[modIdx]?.getD false &&
        !Lean.isCasesOnRecursor ctx.env n && !Lean.isNoConfusion ctx.env n && !isRecElim &&
        !hasForbiddenIntraClosureLoweringWith hasCSimp ctx.env n then
      match ctx.env.find? n with
      | some (.defnInfo di) => some (substLevelParams di.levelParams us di.value)
      | some (.opaqueInfo oi) => some (substLevelParams oi.levelParams us oi.value)
      | _ => none
    else none
  | none => none

private def lookupInductFromSnap (env : Environment) (snap : WorkerCache)
    (m : Name) (mus : List Level) : Option InductLookup :=
  match snap.inductInfo.get? m with
  | some x => x
  | none =>
    match snap.inductInfoPoly.get? (m, mus) with
    | some x => x
    | none => lookupInductInfoUncached env m mus

private def forallHasNoHighSortDomM (ctx : WorkerCtx) (cacheRef : IO.Ref WorkerCache) :
    Nat → Lean.Expr → IO Bool
  | 0, _ => pure false
  | fuel + 1, e => do
    match stripMData e with
    | .forallE _ dom body _ =>
      let isClosed := !dom.hasLooseBVars && !dom.hasFVar && !dom.hasMVar
      let domHigh ←
        if isClosed then
          match (← cacheRef.get).sortGeTwo.get? dom with
          | some b => pure b
          | none =>
            let snap ← cacheRef.get
            let b := exprMentionsSortGeTwoAux (envDefTypeAndValue? ctx.env)
              (lookupInductFromSnap ctx.env snap)
              (lookupCtorArityUncached ctx.env) ctx.env.isProjectionFn 15 [] dom
            cacheRef.modify fun c => { c with sortGeTwo := c.sortGeTwo.insert dom b }
            pure b
        else
          let snap ← cacheRef.get
          pure (exprMentionsSortGeTwoAux (envDefTypeAndValue? ctx.env)
            (lookupInductFromSnap ctx.env snap)
            (lookupCtorArityUncached ctx.env) ctx.env.isProjectionFn 15 [] dom)
      if domHigh then pure false
      else forallHasNoHighSortDomM ctx cacheRef fuel body
    | _ => pure true

private def computeTypeDefResultM (ctx : WorkerCtx) (cacheRef : IO.Ref WorkerCache)
    (n : Name) (ty val : Lean.Expr) : IO (Option Lean.Expr) := do
  if exprIsProp (forallReturnType ty) then
    pure none
  else if ctx.env.isProjectionFn n && !isCostedValName n then
    pure (some val)
  else do
    let retTy := forallReturnType ty
    let useRetKey ←
      if !retTy.hasLooseBVars && !retTy.hasFVar && !retTy.hasMVar then
        forallHasNoHighSortDomM ctx cacheRef 64 ty
      else
        pure false
    let key := if useRetKey then retTy else ty
    let canCache := !key.hasLooseBVars && !key.hasFVar && !key.hasMVar
    let isTypeDef ←
      if canCache then
        match (← cacheRef.get).isTypeDefTy.get? key with
        | some b => pure b
        | none =>
          let snap ← cacheRef.get
          let b := isTypeOrContainerDefType (envDefTypeAndValue? ctx.env)
            (lookupInductFromSnap ctx.env snap)
            (lookupCtorArityUncached ctx.env) ctx.env.isProjectionFn key
          cacheRef.modify fun c => { c with isTypeDefTy := c.isTypeDefTy.insert key b }
          pure b
      else
        let snap ← cacheRef.get
        pure (isTypeOrContainerDefType (envDefTypeAndValue? ctx.env)
          (lookupInductFromSnap ctx.env snap)
          (lookupCtorArityUncached ctx.env) ctx.env.isProjectionFn ty)
    pure (if isTypeDef then some val else none)

private def lookupTypeDefM (ctx : WorkerCtx) (cacheRef : IO.Ref WorkerCache)
    (n : Name) (us : List Level) : IO (Option Lean.Expr) := do
  let cache ← cacheRef.get
  if let some v := cache.typeDef.get? n then
    return v
  if let some v := cache.typeDefPoly.get? (n, us) then
    return v
  let (isMono, v) ← match ctx.env.find? n with
    | some (.defnInfo di) =>
      let isMono := di.levelParams.isEmpty
      let ty := substLevelParams di.levelParams us di.type
      let val := substLevelParams di.levelParams us di.value
      let res ← computeTypeDefResultM ctx cacheRef n ty val
      pure (isMono, res)
    | some (.opaqueInfo oi) =>
      let isMono := oi.levelParams.isEmpty
      let ty := substLevelParams oi.levelParams us oi.type
      let val := substLevelParams oi.levelParams us oi.value
      let res ← computeTypeDefResultM ctx cacheRef n ty val
      pure (isMono, res)
    | _ => pure (true, none)
  if isMono then
    cacheRef.modify fun c => { c with typeDef := c.typeDef.insert n v }
  else
    cacheRef.modify fun c => { c with typeDefPoly := c.typeDefPoly.insert (n, us) v }
  return v

private def lookupInductInfoM (ctx : WorkerCtx) (cacheRef : IO.Ref WorkerCache)
    (n : Name) (us : List Level) : IO (Option InductLookup) := do
  let cache ← cacheRef.get
  if let some v := cache.inductInfo.get? n then
    return v
  if let some v := cache.inductInfoPoly.get? (n, us) then
    return v
  let isMono := constLevelParamsEmpty ctx.env n
  let v := lookupInductInfoUncached ctx.env n us
  if isMono then
    cacheRef.modify fun c => { c with inductInfo := c.inductInfo.insert n v }
  else
    cacheRef.modify fun c => { c with inductInfoPoly := c.inductInfoPoly.insert (n, us) v }
  return v

private def lookupCtorInfoM (ctx : WorkerCtx) (cacheRef : IO.Ref WorkerCache)
    (n : Name) (us : List Level) : IO (Option (Nat × Nat × List Lean.Expr)) := do
  let cache ← cacheRef.get
  if let some v := cache.ctorInfo.get? n then
    return v
  if let some v := cache.ctorInfoPoly.get? (n, us) then
    return v
  let isMono := constLevelParamsEmpty ctx.env n
  let v := lookupCtorInfoUncached ctx.env n us
  if isMono then
    cacheRef.modify fun c => { c with ctorInfo := c.ctorInfo.insert n v }
  else
    cacheRef.modify fun c => { c with ctorInfoPoly := c.ctorInfoPoly.insert (n, us) v }
  return v

private def lookupCasesOnInfoM (ctx : WorkerCtx) (cacheRef : IO.Ref WorkerCache) (n : Name) :
    IO (Option (Nat × Nat)) := do
  if let some v := (← cacheRef.get).casesOnInfo.get? n then
    return v
  let v := lookupCasesOnInfoUncached ctx.env n
  cacheRef.modify fun c => { c with casesOnInfo := c.casesOnInfo.insert n v }
  return v

private def isRecElimM (ctx : WorkerCtx) (cacheRef : IO.Ref WorkerCache) (n : Name) : IO Bool := do
  if let some v := (← cacheRef.get).recElim.get? n then
    return v
  let v := isEnvKernelRecursionEliminator ctx.env n
  cacheRef.modify fun c => { c with recElim := c.recElim.insert n v }
  return v

private def isAllowedExtM (ctx : WorkerCtx) (cacheRef : IO.Ref WorkerCache) (n : Name) :
    IO Bool := do
  if let some v := (← cacheRef.get).allowedExt.get? n then
    return v
  let v := isAllowedEnvExternalWith (hasCSimpReplacementWith ctx.importedCSimp ctx.env) ctx.env n
  cacheRef.modify fun c => { c with allowedExt := c.allowedExt.insert n v }
  return v

private def recMotiveIdxsM (ctx : WorkerCtx) (cacheRef : IO.Ref WorkerCache) (n : Name) :
    IO (Option (List Nat)) := do
  if let some v := (← cacheRef.get).recMotiveIdxs.get? n then
    return v
  let v := envRecMotiveIdxs? ctx.env n
  cacheRef.modify fun c => { c with recMotiveIdxs := c.recMotiveIdxs.insert n v }
  return v

private def lookupOpHelperM (ctx : WorkerCtx) (cacheRef : IO.Ref WorkerCache)
    (n : Name) (us : List Level) : IO (Option Lean.Expr) := do
  let cache ← cacheRef.get
  if let some v := cache.opHelper.get? n then
    return v
  if let some v := cache.opHelperPoly.get? (n, us) then
    return v
  let recE ← isRecElimM ctx cacheRef n
  let isMono := constLevelParamsEmpty ctx.env n
  let v := lookupOpHelperUncached ctx recE n us
  if isMono then
    cacheRef.modify fun c => { c with opHelper := c.opHelper.insert n v }
  else
    cacheRef.modify fun c => { c with opHelperPoly := c.opHelperPoly.insert (n, us) v }
  return v

private def reduceProjStackM (ctx : WorkerCtx) (cacheRef : IO.Ref WorkerCache) :
    Nat → List ProjStackFrame → Lean.Expr → IO (Option Lean.Expr)
  | 0, _, _ => pure none
  | fuel + 1, stack, e => do
    match finishProjStack? e stack with
    | some doneExpr => pure (some doneExpr)
    | none =>
      match stripMData e with
      | .letE _ _ val body _ =>
        reduceProjStackM ctx cacheRef fuel stack (substBVarsAt 1 [val] true 0 body)
      | .proj structName idx s =>
        reduceProjStackM ctx cacheRef fuel (.proj structName idx :: stack) s
      | core =>
        let (head, args) := appHeadAndArgs core
        let stack' := pushProjApp args stack
        match head with
        | .const c us =>
          match lookupCtorArityUncached ctx.env c with
          | some (numParams, numFields) =>
            let (ctorArgs, restAfterArgs) :=
              match stack' with
              | .app a :: rest => (a, rest)
              | other => ([], other)
            match restAfterArgs with
            | .proj structName idx :: restStack =>
              if AcornArtifacts.nameEq c.getPrefix structName &&
                  idx < numFields && ctorArgs.length == numParams + numFields then
                match ctorArgs[numParams + idx]? with
                | some fieldExpr =>
                  reduceProjStackM ctx cacheRef fuel restStack fieldExpr
                | none => pure none
              else pure none
            | _ => pure none
          | none =>
            match ← lookupTypeDefM ctx cacheRef c us with
            | some body =>
              let (callArgs, restStack) :=
                match stack' with
                | .app a :: rest => (a, rest)
                | other => ([], other)
              let (k, inner) := peelMaxLams callArgs.length body
              let inst := if k == 0 then inner else substBVarsAt k (callArgs.take k) true 0 inner
              let nextStack := pushProjApp (callArgs.drop k) restStack
              reduceProjStackM ctx cacheRef fuel nextStack inst
            | none => pure none
        | .lam _ _ _ _ =>
          match stack' with
          | .app callArgs :: restStack =>
            if callArgs.isEmpty then pure none
            else
              let (k, inner) := peelMaxLams callArgs.length head
              let inst := substBVarsAt k (callArgs.take k) true 0 inner
              let nextStack := pushProjApp (callArgs.drop k) restStack
              reduceProjStackM ctx cacheRef fuel nextStack inst
          | _ => pure none
        | .letE _ _ val body _ =>
          let inst := substBVarsAt 1 [val] true 0 body
          reduceProjStackM ctx cacheRef fuel stack' inst
        | .proj structName idx s =>
          reduceProjStackM ctx cacheRef fuel (.proj structName idx :: stack') s
        | _ => pure none

private def reduceProjFieldM (ctx : WorkerCtx) (cacheRef : IO.Ref WorkerCache)
    (fuel : Nat) (structName : Name) (idx : Nat)
    (s : Lean.Expr) (extraArgs : List Lean.Expr := []) : IO (Option Lean.Expr) :=
  let initStack :=
    if extraArgs.isEmpty then [ProjStackFrame.proj structName idx]
    else [ProjStackFrame.proj structName idx, ProjStackFrame.app extraArgs]
  reduceProjStackM ctx cacheRef fuel initStack s

private def stripLeadingBindersFast : Lean.Expr → Lean.Expr
  | .mdata _ inner => stripLeadingBindersFast inner
  | .forallE _ _ body _ | .lam _ _ body _ => stripLeadingBindersFast body
  | other => other

private def peelForallsAndLamsHighSortWithM
    (domIsHighSortM : Lean.Expr → IO (Bool × Bool))
    (highSortVars : List Nat) (fuelCap : Bool) :
    Lean.Expr → IO (List Nat × Lean.Expr × Bool)
  | .mdata _ inner =>
    peelForallsAndLamsHighSortWithM domIsHighSortM highSortVars fuelCap inner
  | .forallE _ dom body _ | .lam _ dom body _ => do
    let (domIsHigh, domFc) ←
      if exprHasAnyBVar highSortVars dom then pure (true, false)
      else domIsHighSortM dom
    let shifted := if highSortVars.isEmpty then [] else highSortVars.map (· + 1)
    let nextHigh := if domIsHigh then 0 :: shifted else shifted
    peelForallsAndLamsHighSortWithM domIsHighSortM nextHigh (fuelCap || domFc) body
  | other => pure (highSortVars, other, fuelCap)

private def exprMentionsSortM (ctx : WorkerCtx) (cacheRef : IO.Ref WorkerCache)
    (requireGeTwo : Bool) :
    Nat → List (Name × Nat) → List Nat → Lean.Expr → IO (Bool × Nat × Bool)
  | 0, _, _, _ => pure (true, infDepth, true)
  | fuel + 1, visited, highSortVars, e => do
    let canMemo := !e.hasLooseBVars && !e.hasFVar && !e.hasMVar && highSortVars.isEmpty
    if canMemo then
      let cache ← cacheRef.get
      let cached? :=
        if requireGeTwo then cache.sortGeTwoTypeDef.get? e
        else cache.nonPropSort.get? e
      if let some b := cached? then
        return (b, infDepth, false)
    let myDepth := visited.length
    let (highSortVars', stripped, peelFc) ←
      match stripMData e with
      | .forallE _ _ _ _ | .lam _ _ _ _ =>
        let fastInner := stripLeadingBindersFast e
        if !fastInner.hasLooseBVars then
          pure ([], fastInner, false)
        else
          peelForallsAndLamsHighSortWithM
            (fun dom => do
              let (r, _, f) ← exprMentionsSortM ctx cacheRef true fuel [] [] dom
              pure (r, f))
            highSortVars false e
      | other => pure (highSortVars, other, false)
    let (res, minD, bodyFc) ← match stripped with
      | .sort l =>
        if requireGeTwo then pure (levelGeTwo l, infDepth, false)
        else pure (!levelIsZero l, infDepth, false)
      | .letE _ _ val body _ =>
        exprMentionsSortM ctx cacheRef requireGeTwo fuel visited highSortVars'
          (substBVarsAt 1 [val] true 0 body)
      | core =>
        let (head, args) := appHeadAndArgs core
        match head with
        | .const c us =>
          if isKnownNonCostedPropOrBoolHead c || isKnownSmallScalarTypeName c then
            pure (false, infDepth, false)
          else if AcornArtifacts.nameEq c `Subtype || AcornArtifacts.nameEq c `Vector then
            match args with
            | a :: _ => exprMentionsSortM ctx cacheRef requireGeTwo fuel visited highSortVars' a
            | [] => pure (false, infDepth, false)
          else
            match subtypeValSortResultAt? requireGeTwo c args with
            | some b => pure (b, infDepth, false)
            | none =>
              match ← lookupTypeDefM ctx cacheRef c us with
              | some body =>
                let (k, inner) := peelMaxLams args.length body
                let inst := if k == 0 then inner else substBVarsAt k (args.take k) true 0 inner
                let reduced := (args.drop k).foldl Lean.Expr.app inst
                let nextHigh := if args.isEmpty then [] else highSortVars'
                exprMentionsSortM ctx cacheRef requireGeTwo fuel visited nextHigh reduced
              | none =>
                match ← lookupInductInfoM ctx cacheRef c us with
                | some .propHead => pure (false, infDepth, false)
                | some (.induct isProp isRec numParams _ ctorFields) =>
                  if isProp then
                    pure (false, infDepth, false)
                  else do
                    let mut hit := false
                    let mut hitFc := false
                    let mut minD := infDepth
                    let mut fc := false
                    for a in args do
                      let (r, d, f) ←
                        exprMentionsSortM ctx cacheRef requireGeTwo fuel visited highSortVars' a
                      if r then hit := true; hitFc := f; break
                      if d < minD then minD := d
                      if f then fc := true
                    if hit then
                      pure (true, infDepth, hitFc)
                    else
                      match (if isRec then
                          (visited.find? fun (n, _) => AcornArtifacts.nameEq n c).map Prod.snd
                        else none) with
                      | some d => pure (false, min minD d, fc)
                      | none =>
                        let paramArgs := args.take numParams
                        let visited' := if isRec then (c, myDepth) :: visited else visited
                        for fields in ctorFields do
                          let mut j := 0
                          for fTy in fields do
                            let instTy :=
                              if numParams == 0 || paramArgs.isEmpty then fTy
                              else substBVarsAt numParams paramArgs false j fTy
                            let nextHigh :=
                              if numParams == 0 || paramArgs.length < numParams then []
                              else if j == 0 then highSortVars'
                              else highSortVars'.map (· + j)
                            let (r, d, f) ←
                              exprMentionsSortM ctx cacheRef requireGeTwo fuel visited' nextHigh
                                instTy
                            if r then hit := true; hitFc := f; break
                            if d < minD then minD := d
                            if f then fc := true
                            j := j + 1
                          if hit then break
                        if hit then pure (true, infDepth, hitFc)
                        else pure (false, minD, fc)
                | _ => do
                  let mut hit := false
                  let mut hitFc := false
                  let mut minD := infDepth
                  let mut fc := false
                  for a in args do
                    let (r, d, f) ←
                      exprMentionsSortM ctx cacheRef requireGeTwo fuel visited highSortVars' a
                    if r then hit := true; hitFc := f; break
                    if d < minD then minD := d
                    if f then fc := true
                  if hit then pure (true, infDepth, hitFc) else pure (false, minD, fc)
        | .lam _ _ _ _ =>
          if args.isEmpty then pure (false, infDepth, false)
          else
            let (k, inner) := peelMaxLams args.length head
            let inst := substBVarsAt k (args.take k) true 0 inner
            let reduced := (args.drop k).foldl Lean.Expr.app inst
            exprMentionsSortM ctx cacheRef requireGeTwo fuel visited highSortVars' reduced
        | .letE _ _ val body _ =>
          let inst := substBVarsAt 1 [val] true 0 body
          exprMentionsSortM ctx cacheRef requireGeTwo fuel visited highSortVars'
            (args.foldl Lean.Expr.app inst)
        | .proj structName idx s => do
          match ← reduceProjFieldM ctx cacheRef fuel structName idx s args with
          | some fieldExpr =>
            exprMentionsSortM ctx cacheRef requireGeTwo fuel visited highSortVars' fieldExpr
          | none =>
            let (r0, d0, f0) ←
              exprMentionsSortM ctx cacheRef requireGeTwo fuel visited highSortVars' s
            if r0 then pure (true, infDepth, f0)
            else
              let mut hit := false
              let mut hitFc := false
              let mut minD := d0
              let mut fc := f0
              for a in args do
                let (r, d, f) ←
                  exprMentionsSortM ctx cacheRef requireGeTwo fuel visited highSortVars' a
                if r then hit := true; hitFc := f; break
                if d < minD then minD := d
                if f then fc := true
              if hit then pure (true, infDepth, hitFc) else pure (false, minD, fc)
        | .bvar i =>
          if highSortVars'.any (· == i) then
            pure (true, infDepth, false)
          else do
            let mut hit := false
            let mut hitFc := false
            let mut minD := infDepth
            let mut fc := false
            for a in args do
              let (r, d, f) ←
                exprMentionsSortM ctx cacheRef requireGeTwo fuel visited highSortVars' a
              if r then hit := true; hitFc := f; break
              if d < minD then minD := d
              if f then fc := true
            if hit then pure (true, infDepth, hitFc) else pure (false, minD, fc)
        | .fvar _ => do
          let mut hit := false
          let mut hitFc := false
          let mut minD := infDepth
          let mut fc := false
          for a in args do
            let (r, d, f) ←
              exprMentionsSortM ctx cacheRef requireGeTwo fuel visited highSortVars' a
            if r then hit := true; hitFc := f; break
            if d < minD then minD := d
            if f then fc := true
          if hit then pure (true, infDepth, hitFc) else pure (false, minD, fc)
        | _ => pure (false, infDepth, false)
    let fuelCap := bodyFc || peelFc
    if res then
      if canMemo && !fuelCap then
        if requireGeTwo then
          cacheRef.modify fun c => { c with sortGeTwoTypeDef := c.sortGeTwoTypeDef.insert e true }
        else
          cacheRef.modify fun c => { c with nonPropSort := c.nonPropSort.insert e true }
      return (true, infDepth, fuelCap)
    else if canMemo && !fuelCap && myDepth ≤ minD then
      if requireGeTwo then
        cacheRef.modify fun c => { c with sortGeTwoTypeDef := c.sortGeTwoTypeDef.insert e false }
      else
        cacheRef.modify fun c => { c with nonPropSort := c.nonPropSort.insert e false }
      return (false, infDepth, false)
    else
      return (false, minD, fuelCap)

private def exprMentionsNonPropSortM (ctx : WorkerCtx) (cacheRef : IO.Ref WorkerCache)
    (fuel : Nat) (visited : List (Name × Nat)) (e : Lean.Expr) : IO (Bool × Nat × Bool) :=
  exprMentionsSortM ctx cacheRef false fuel visited [] e

private def isTypeOrTypeContainerM (cacheRef : IO.Ref WorkerCache) (aTy : Lean.Expr) :
    Meta.MetaM Bool := do
  let isClosed := !aTy.hasFVar && !aTy.hasMVar && !aTy.hasLooseBVars
  if isClosed then
    if let some res := (← cacheRef.get).isTypeOrCont.get? aTy then
      return res
  let res ← Meta.withTransparency .all do
    if ← Meta.isTypeFormerType aTy then
      return true
    let sort ← try Meta.whnf (← Meta.inferType aTy) catch _ => pure (.sort .zero)
    match sort with
    | .sort l => return levelGeTwo l
    | _ => return false
  if isClosed then
    cacheRef.modify fun c => { c with isTypeOrCont := c.isTypeOrCont.insert aTy res }
  return res

private def whnfTypeDeepM (cacheRef : IO.Ref WorkerCache) :
    Nat → Lean.Expr → Meta.MetaM Lean.Expr
  | 0, e => pure e
  | fuel + 1, e => do
    let isClosed := !e.hasFVar && !e.hasMVar && !e.hasLooseBVars
    if isClosed then
      if let some cached := (← cacheRef.get).whnfDeep.get? (fuel + 1, e) then
        return cached
    let e' ← Meta.withTransparency .all (Meta.whnf e)
    let res ← match e' with
      | .forallE n dom body bi =>
        let dom' ← whnfTypeDeepM cacheRef fuel dom
        Meta.withLocalDecl n bi dom' fun fvar => do
          let body' ← whnfTypeDeepM cacheRef fuel (body.instantiate1 fvar)
          Meta.mkForallFVars #[fvar] body'
      | .lam n dom body bi =>
        let dom' ← whnfTypeDeepM cacheRef fuel dom
        Meta.withLocalDecl n bi dom' fun fvar => do
          let body' ← whnfTypeDeepM cacheRef fuel (body.instantiate1 fvar)
          Meta.mkLambdaFVars #[fvar] body'
      | .app _ _ =>
        e'.withApp fun head args => do
          let head' ← match head with
            | .proj _ _ _ => whnfTypeDeepM cacheRef fuel head
            | _ => pure head
          let args' ← args.mapM fun a => do
            let aTy ← try Meta.inferType a catch _ => pure (.const `Nat [])
            if ← isTypeOrTypeContainerM cacheRef aTy then
              whnfTypeDeepM cacheRef fuel a
            else
              pure a
          let res := mkAppN head' args'
          if head' == head then
            pure res
          else
            let resRed ← Meta.withTransparency .all (Meta.whnf res)
            if resRed == res then pure res else whnfTypeDeepM cacheRef fuel resRed
      | .proj structName idx s => do
        let s' ← whnfTypeDeepM cacheRef fuel s
        let proj' := Lean.Expr.proj structName idx s'
        let projRed ← Meta.withTransparency .all (Meta.whnf proj')
        if projRed == proj' then pure proj' else whnfTypeDeepM cacheRef fuel projRed
      | _ => pure e'
    if isClosed then
      cacheRef.modify fun c => { c with whnfDeep := c.whnfDeep.insert (fuel + 1, e) res }
    return res

@[expose, inline] public def evalOrListCore {m : Type → Type} [Monad m]
    (step : Lean.Expr → m (Bool × Nat × Bool)) :
    Nat → Bool → List Lean.Expr → m (Bool × Nat × Bool)
  | minD, fc, [] => pure (false, minD, fc)
  | minD, fc, x :: xs => do
    let (r, d, f) ← step x
    if r then pure (true, infDepth, f)
    else evalOrListCore step (if d < minD then d else minD) (fc || f) xs

@[expose, inline] public def evalParamMaskCore {m : Type → Type} [Monad m]
    (step : Lean.Expr → m (Bool × Nat × Bool)) :
    Nat → Bool → Bool → List Bool → List Lean.Expr → m (List Bool × Nat × Bool × Bool)
  | minD, fc, paramFc, maskRev, [] => pure (maskRev.reverse, minD, fc, paramFc)
  | minD, fc, paramFc, maskRev, pa :: pas => do
    let (pr, pd, pf) ← step pa
    let minD' := if !pr && pd < minD then pd else minD
    evalParamMaskCore step minD' (fc || pf) (paramFc || pf) (pr :: maskRev) pas

@[expose, inline] public def evalCtorFieldsCore {m : Type → Type} [Monad m]
    (step : List Nat → Lean.Expr → m (Bool × Nat × Bool))
    (exprMentionsNonPropSort : Nat → Lean.Expr → m (Bool × Nat × Bool))
    (fuelDefault checkExistential : Bool) (numParams : Nat)
    (paramArgs effectiveParamArgs : List Lean.Expr) (existTypeVars : List Nat)
    (foFc paramFc : Bool) (totalFields : Nat) :
    Nat → List Nat → Bool → Nat → Bool → List Lean.Expr → m (Bool × Bool × Nat × Bool)
  | _, _, _, minD, fc, [] => pure (false, false, minD, fc)
  | j, ctorTypeIdxs, sortFcAny, minD, fc, fTy :: fTys => do
    let instTy :=
      if numParams == 0 || effectiveParamArgs.isEmpty then fTy
      else substBVarsAt numParams effectiveParamArgs false j fTy
    let fieldExistVars :=
      if fuelDefault then
        let localExist :=
          if checkExistential then ctorTypeIdxs.map fun p => j - 1 - p
          else []
        localExist ++
          (if j == 0 then existTypeVars else existTypeVars.map (· + j))
      else []
    let (fr, fd, ff) ← step fieldExistVars instTy
    if fr then
      pure (true, ff || sortFcAny || paramFc || foFc, infDepth, fc)
    else
      let minD' := if fd < minD then fd else minD
      let fc' := fc || ff
      if fuelDefault && checkExistential && j + 1 < totalFields then
        let sortInstTy :=
          if numParams == 0 || paramArgs.isEmpty then fTy
          else substBVarsAt numParams paramArgs false j fTy
        let (hasSort, _, sortFc) ← exprMentionsNonPropSort 32 sortInstTy
        let ctorTypeIdxs' :=
          if hasSort then j :: ctorTypeIdxs else ctorTypeIdxs
        evalCtorFieldsCore step exprMentionsNonPropSort fuelDefault checkExistential numParams
          paramArgs effectiveParamArgs existTypeVars foFc paramFc totalFields (j + 1)
          ctorTypeIdxs' (sortFcAny || sortFc) minD' (fc' || sortFc) fTys
      else
        evalCtorFieldsCore step exprMentionsNonPropSort fuelDefault checkExistential numParams
          paramArgs effectiveParamArgs existTypeVars foFc paramFc totalFields (j + 1)
          ctorTypeIdxs sortFcAny minD' fc' fTys

@[expose, inline] public def evalCtorsCore {m : Type → Type} [Monad m]
    (step : List Nat → Lean.Expr → m (Bool × Nat × Bool))
    (exprMentionsNonPropSort : Nat → Lean.Expr → m (Bool × Nat × Bool))
    (fuelDefault checkExistential : Bool) (numParams : Nat)
    (paramArgs effectiveParamArgs : List Lean.Expr) (existTypeVars : List Nat)
    (foFc paramFc : Bool) :
    Nat → Bool → List (List Lean.Expr) → m (Bool × Nat × Bool)
  | minD, fc, [] => pure (false, minD, fc)
  | minD, fc, fields :: restCtors => do
    let (hit, hitFc, minD', fc') ←
      evalCtorFieldsCore step exprMentionsNonPropSort fuelDefault checkExistential numParams
        paramArgs effectiveParamArgs existTypeVars foFc paramFc fields.length 0 [] false minD fc
        fields
    if hit then pure (true, infDepth, hitFc)
    else
      evalCtorsCore step exprMentionsNonPropSort fuelDefault checkExistential numParams
        paramArgs effectiveParamArgs existTypeVars foFc paramFc minD' fc' restCtors

@[expose, specialize] public def typeReturnsCostedMemoCore {m : Type → Type} [Monad m]
    (isClosed : Lean.Expr → Bool)
    (getMemo : UInt8 × Lean.Expr → m (Option Bool))
    (setMemo : UInt8 × Lean.Expr → Bool → m Unit)
    (lookupTypeDef : Name → List Level → m (Option Lean.Expr))
    (lookupInductInfo : Name → List Level → m (Option InductLookup))
    (reduceProjField : Nat → Name → Nat → Lean.Expr → List Lean.Expr → m (Option Lean.Expr))
    (exprMentionsNonPropSort : Nat → Lean.Expr → m (Bool × Nat × Bool))
    (fuelDefault checkExistential : Bool) :
    Nat → Nat → List (Name × List Bool × Nat) → List Nat → Lean.Expr →
    m (Bool × Nat × Bool)
  | _, 0, _, _, _ => pure (fuelDefault, infDepth, true)
  | unfoldFuel, walkFuel + 1, visited, existTypeVars, e => do
    let mode := typeCostedMode fuelDefault checkExistential
    let canMemo := isClosed e && existTypeVars.isEmpty
    if canMemo then
      if let some b ← getMemo (mode, e) then
        return (b, infDepth, false)
    let myDepth := visited.length
    let stepNext (uF : Nat) (vis : List (Name × List Bool × Nat)) (exV : List Nat)
        (x : Lean.Expr) : m (Bool × Nat × Bool) :=
      typeReturnsCostedMemoCore isClosed getMemo setMemo lookupTypeDef lookupInductInfo
        reduceProjField exprMentionsNonPropSort fuelDefault checkExistential uF walkFuel vis exV x
    let (res, minD, fuelCap) ← match stripMData e with
      | .forallE _ _ body _ =>
        let exist' := if existTypeVars.isEmpty then [] else existTypeVars.map (· + 1)
        stepNext unfoldFuel visited exist' body
      | .lam _ _ body _ =>
        let exist' := if existTypeVars.isEmpty then [] else existTypeVars.map (· + 1)
        stepNext unfoldFuel visited exist' body
      | .letE _ _ val body _ =>
        if unfoldFuel == 0 then pure (fuelDefault, infDepth, true)
        else
          stepNext (unfoldFuel - 1) visited existTypeVars (substBVarsAt 1 [val] true 0 body)
      | core =>
        let (head, args) := appHeadAndArgs core
        match head with
        | .const c us =>
          if isCostedTypeName c then pure (true, infDepth, false)
          else if isKnownNonCostedPropOrBoolHead c || isKnownSmallScalarTypeName c then
            pure (false, infDepth, false)
          else if AcornArtifacts.nameEq c `Subtype || AcornArtifacts.nameEq c `Vector then
            match args with
            | a :: _ => stepNext unfoldFuel visited existTypeVars a
            | [] => pure (false, infDepth, false)
          else
            match ← lookupTypeDef c us with
            | some body =>
              if unfoldFuel == 0 then pure (fuelDefault, infDepth, true)
              else
                let (k, inner) := peelMaxLams args.length body
                let inst := if k == 0 then inner else substBVarsAt k (args.take k) true 0 inner
                let reduced := (args.drop k).foldl Lean.Expr.app inst
                stepNext (unfoldFuel - 1) visited existTypeVars reduced
            | none =>
              match ← lookupInductInfo c us with
              | some .propHead => pure (false, infDepth, false)
              | some .nonInduct =>
                if fuelDefault then
                  evalOrListCore (stepNext unfoldFuel visited existTypeVars) infDepth false args
                else if AcornArtifacts.nameEq c `PSigma.casesOn ||
                    AcornArtifacts.nameEq c `Sigma.casesOn ||
                    AcornArtifacts.nameEq c `Prod.casesOn ||
                    AcornArtifacts.nameEq c `PProd.casesOn then
                  match args[4]? with
                  | some branch => stepNext unfoldFuel visited existTypeVars branch
                  | none => pure (false, infDepth, false)
                else if AcornArtifacts.nameEq c `ite || AcornArtifacts.nameEq c `dite then
                  match args[3]?, args[4]? with
                  | some tBranch, some fBranch => do
                    let (rt, dt, ft) ← stepNext unfoldFuel visited existTypeVars tBranch
                    if !rt then pure (false, dt, ft)
                    else
                      let (rf, df, ff) ← stepNext unfoldFuel visited existTypeVars fBranch
                      if rf then pure (true, infDepth, ft || ff)
                      else pure (false, df, ft || ff)
                  | _, _ => pure (false, infDepth, false)
                else pure (false, infDepth, false)
              | some (.induct isProp isRec numParams paramTypes ctorFields) =>
                if isProp then pure (false, infDepth, false)
                else do
                  let paramArgs := args.take numParams
                  let indexArgs := args.drop numParams
                  let (foOk, foFc) ←
                    if isRec then
                      recInductParamsFirstOrderCore lookupTypeDef reduceProjField
                        exprMentionsNonPropSort numParams paramTypes paramArgs
                    else pure (true, false)
                  if !foOk then
                    pure (true, infDepth, foFc)
                  else
                    let (idxHit, idxMinD, idxFc) ←
                      if fuelDefault then
                        evalOrListCore (stepNext unfoldFuel visited existTypeVars) infDepth foFc
                          indexArgs
                      else pure (false, infDepth, foFc)
                    if idxHit then
                      pure (true, infDepth, idxFc)
                    else
                      let (paramMask, minD0, fc0, paramFc) ←
                        if numParams != 0 && !paramArgs.isEmpty then
                          evalParamMaskCore (stepNext unfoldFuel visited existTypeVars)
                            idxMinD idxFc false [] paramArgs
                        else pure ([], idxMinD, idxFc, false)
                      match (if isRec then
                          (visited.find? fun (n, m, _) =>
                            AcornArtifacts.nameEq n c && m == paramMask).map (·.2.2)
                        else none) with
                      | some d => pure (false, min minD0 d, fc0)
                      | none =>
                        if unfoldFuel == 0 then pure (fuelDefault, infDepth, true)
                        else
                          let visited' := if isRec then (c, paramMask, myDepth) :: visited else visited
                          let effectiveParamArgs : List Lean.Expr :=
                            if numParams == 0 || paramArgs.isEmpty then []
                            else
                              (paramArgs.zip paramMask).map fun (pa, pr) =>
                                if pr then .const `Acorn.Costed [] else pa
                          evalCtorsCore (stepNext (unfoldFuel - 1) visited')
                            exprMentionsNonPropSort fuelDefault checkExistential numParams
                            paramArgs effectiveParamArgs existTypeVars foFc paramFc minD0 fc0
                            ctorFields
              | none =>
                evalOrListCore (stepNext unfoldFuel visited existTypeVars) infDepth false args
        | .lam _ _ _ _ =>
          if args.isEmpty then pure (false, infDepth, false)
          else if unfoldFuel == 0 then pure (fuelDefault, infDepth, true)
          else
            let (k, inner) := peelMaxLams args.length head
            let inst := substBVarsAt k (args.take k) true 0 inner
            let reduced := (args.drop k).foldl Lean.Expr.app inst
            stepNext (unfoldFuel - 1) visited existTypeVars reduced
        | .letE _ _ val body _ =>
          if unfoldFuel == 0 then pure (fuelDefault, infDepth, true)
          else
            let inst := substBVarsAt 1 [val] true 0 body
            let reduced := args.foldl Lean.Expr.app inst
            stepNext (unfoldFuel - 1) visited existTypeVars reduced
        | .proj structName idx s => do
          match ← reduceProjField unfoldFuel structName idx s args with
          | some fieldExpr =>
            if unfoldFuel == 0 then pure (fuelDefault, infDepth, true)
            else stepNext (unfoldFuel - 1) visited existTypeVars fieldExpr
          | none =>
            if !fuelDefault then pure (false, infDepth, false)
            else do
              let (rs, ds, fs) ← stepNext unfoldFuel visited existTypeVars s
              if rs then pure (true, infDepth, fs)
              else evalOrListCore (stepNext unfoldFuel visited existTypeVars) ds fs args
        | .bvar i =>
          if !fuelDefault then pure (false, infDepth, false)
          else if existTypeVars.any (· == i) then pure (true, infDepth, false)
          else evalOrListCore (stepNext unfoldFuel visited existTypeVars) infDepth false args
        | .fvar _ =>
          if !fuelDefault then pure (false, infDepth, false)
          else evalOrListCore (stepNext unfoldFuel visited existTypeVars) infDepth false args
        | _ => pure (false, infDepth, false)
    if res then
      if canMemo && !fuelCap then
        setMemo (mode, e) true
      return (true, infDepth, fuelCap)
    else if canMemo && !fuelCap && myDepth ≤ minD then
      setMemo (mode, e) false
      return (false, infDepth, false)
    else
      return (false, minD, fuelCap)

private def typeReturnsCostedM (ctx : WorkerCtx) (cacheRef : IO.Ref WorkerCache)
    (fuelDefault checkExistential : Bool)
    (unfoldFuel walkFuel : Nat) (visited : List (Name × List Bool × Nat))
    (existTypeVars : List Nat) (e : Lean.Expr) : IO (Bool × Nat × Bool) :=
  typeReturnsCostedMemoCore
    (fun x => !x.hasLooseBVars && !x.hasFVar && !x.hasMVar)
    (fun k => do return (← cacheRef.get).typeCosted.get? k)
    (fun k v => cacheRef.modify fun c => { c with typeCosted := c.typeCosted.insert k v })
    (lookupTypeDefM ctx cacheRef)
    (lookupInductInfoM ctx cacheRef)
    (fun fuel sName idx s extra => reduceProjFieldM ctx cacheRef fuel sName idx s extra)
    (fun f x => exprMentionsNonPropSortM ctx cacheRef f [] x)
    fuelDefault checkExistential unfoldFuel walkFuel visited existTypeVars e

private def isNonPropSortExprM (ctx : WorkerCtx) (cacheRef : IO.Ref WorkerCache) :
    Nat → Lean.Expr → IO Bool
  | 0, _ => pure false
  | fuel + 1, e => do
    let core := stripMData (forallReturnType e)
    match core with
    | .sort l => pure (!levelIsZero l)
    | .lam _ _ body _ => isNonPropSortExprM ctx cacheRef fuel body
    | .letE _ _ val body _ =>
      isNonPropSortExprM ctx cacheRef fuel (substBVarsAt 1 [val] true 0 body)
    | _ =>
      let (head, args) := appHeadAndArgs core
      match head with
      | .lam _ _ _ _ =>
        if args.isEmpty then pure false
        else
          let (k, inner) := peelMaxLams args.length head
          let inst := substBVarsAt k (args.take k) true 0 inner
          let reduced := (args.drop k).foldl Lean.Expr.app inst
          isNonPropSortExprM ctx cacheRef fuel reduced
      | .const c us =>
        match ← lookupTypeDefM ctx cacheRef c us with
        | some body =>
          let (k, inner) := peelMaxLams args.length body
          let inst := if k == 0 then inner else substBVarsAt k (args.take k) true 0 inner
          let reduced := (args.drop k).foldl Lean.Expr.app inst
          isNonPropSortExprM ctx cacheRef fuel reduced
        | none => pure false
      | _ => pure false

@[expose, specialize] public def witnessTypeMayReturnCostedMemoCore {m : Type → Type} [Monad m]
    (isClosed : Lean.Expr → Bool)
    (getMemo : UInt8 × Lean.Expr → m (Option Bool))
    (setMemo : UInt8 × Lean.Expr → Bool → m Unit)
    (lookupTypeDef : Name → List Level → m (Option Lean.Expr))
    (lookupInductInfo : Name → List Level → m (Option InductLookup))
    (reduceProjField : Nat → Name → Nat → Lean.Expr → List Lean.Expr → m (Option Lean.Expr))
    (exprMentionsNonPropSort : Nat → Lean.Expr → m (Bool × Nat × Bool)) :
    Nat → List Nat → Lean.Expr → m Bool
  | 0, _, _ => pure true
  | fuel + 1, existVars, e => do
    match stripMData e with
    | .sort l => pure (!levelIsZero l)
    | .forallE _ dom body _ =>
      let domHasSort ←
        if exprHasAnyBVar existVars dom then pure true
        else do pure (← exprMentionsNonPropSort 32 dom).1
      let shifted := if existVars.isEmpty then [] else existVars.map (· + 1)
      let exist' := if domHasSort then 0 :: shifted else shifted
      witnessTypeMayReturnCostedMemoCore isClosed getMemo setMemo lookupTypeDef lookupInductInfo
        reduceProjField exprMentionsNonPropSort fuel exist' body
    | .lam _ dom body _ =>
      let domHasSort ←
        if exprHasAnyBVar existVars dom then pure true
        else do pure (← exprMentionsNonPropSort 32 dom).1
      let shifted := if existVars.isEmpty then [] else existVars.map (· + 1)
      let exist' := if domHasSort then 0 :: shifted else shifted
      witnessTypeMayReturnCostedMemoCore isClosed getMemo setMemo lookupTypeDef lookupInductInfo
        reduceProjField exprMentionsNonPropSort fuel exist' body
    | .letE _ _ val body _ =>
      witnessTypeMayReturnCostedMemoCore isClosed getMemo setMemo lookupTypeDef lookupInductInfo
        reduceProjField exprMentionsNonPropSort fuel existVars (substBVarsAt 1 [val] true 0 body)
    | core =>
      let (head, args) := appHeadAndArgs core
      match head with
      | .const c us =>
        if isCostedTypeName c then pure true
        else if isKnownNonCostedPropOrBoolHead c || isKnownSmallScalarTypeName c then pure false
        else
          match ← lookupTypeDef c us with
          | some body =>
            let (k, inner) := peelMaxLams args.length body
            let inst := if k == 0 then inner else substBVarsAt k (args.take k) true 0 inner
            let reduced := (args.drop k).foldl Lean.Expr.app inst
            witnessTypeMayReturnCostedMemoCore isClosed getMemo setMemo lookupTypeDef
              lookupInductInfo reduceProjField exprMentionsNonPropSort fuel existVars reduced
          | none =>
            match ← lookupInductInfo c us with
            | some .propHead => pure false
            | some (.induct _ _ _ _ _) =>
              pure (← typeReturnsCostedMemoCore isClosed getMemo setMemo lookupTypeDef
                lookupInductInfo reduceProjField exprMentionsNonPropSort true true 32 2048 []
                existVars core).1
            | _ => pure true
      | .lam _ _ _ _ =>
        if args.isEmpty then pure true
        else
          let (k, inner) := peelMaxLams args.length head
          let inst := substBVarsAt k (args.take k) true 0 inner
          let reduced := (args.drop k).foldl Lean.Expr.app inst
          witnessTypeMayReturnCostedMemoCore isClosed getMemo setMemo lookupTypeDef lookupInductInfo
            reduceProjField exprMentionsNonPropSort fuel existVars reduced
      | .letE _ _ val body _ =>
        let inst := substBVarsAt 1 [val] true 0 body
        witnessTypeMayReturnCostedMemoCore isClosed getMemo setMemo lookupTypeDef lookupInductInfo
          reduceProjField exprMentionsNonPropSort fuel existVars (args.foldl Lean.Expr.app inst)
      | _ => pure true

private def witnessTypeMayReturnCostedM (ctx : WorkerCtx) (cacheRef : IO.Ref WorkerCache)
    (fuel : Nat) (existVars : List Nat) (e : Lean.Expr) : IO Bool :=
  witnessTypeMayReturnCostedMemoCore
    (fun x => !x.hasLooseBVars && !x.hasFVar && !x.hasMVar)
    (fun k => do return (← cacheRef.get).typeCosted.get? k)
    (fun k v => cacheRef.modify fun c => { c with typeCosted := c.typeCosted.insert k v })
    (lookupTypeDefM ctx cacheRef)
    (lookupInductInfoM ctx cacheRef)
    (fun fuel sName idx s extra => reduceProjFieldM ctx cacheRef fuel sName idx s extra)
    (fun f x => exprMentionsNonPropSortM ctx cacheRef f [] x)
    fuel existVars e

private def existentialBodyMayPackCostedM (ctx : WorkerCtx) (cacheRef : IO.Ref WorkerCache) :
    Nat → List Name → List ExistLocal → Lean.Expr → IO Bool
  | 0, _, _, _ => pure true
  | fuel + 1, visited, localEnv, e => do
    match stripMData e with
    | .lam _ dom body _ =>
      let existVars := existVarsOfLocalEnv localEnv
      let domHasSort ←
        if exprHasAnyBVar existVars dom then pure true
        else do pure (← exprMentionsNonPropSortM ctx cacheRef 32 [] dom).1
      existentialBodyMayPackCostedM ctx cacheRef fuel visited (.param domHasSort :: localEnv) body
    | .letE _ ty val body _ =>
      let existVars := existVarsOfLocalEnv localEnv
      let tyHasSort ←
        if exprHasAnyBVar existVars ty then pure true
        else do pure (← exprMentionsNonPropSortM ctx cacheRef 32 [] ty).1
      existentialBodyMayPackCostedM ctx cacheRef fuel visited
        (.bound tyHasSort val localEnv :: localEnv) body
    | .bvar idx =>
      match localEnv.drop idx with
      | .bound _ boundVal boundEnv :: _ =>
        existentialBodyMayPackCostedM ctx cacheRef fuel visited boundEnv boundVal
      | _ => pure true
    | core =>
      let (head, args) := appHeadAndArgs core
      match head with
      | .const c us =>
        match ← lookupCtorInfoM ctx cacheRef c us with
        | some (numParams, numFields, fieldTys) =>
          if args.length != numParams + numFields || fieldTys.length != numFields then
            pure true
          else
            let paramArgs := args.take numParams
            let fieldArgs := args.drop numParams
            let existVars := existVarsOfLocalEnv localEnv
            let mut j := 0
            for fTy in fieldTys do
              let some fArg := fieldArgs[j]? | return true
              let envArgs := paramArgs ++ fieldArgs.take j
              let instTy :=
                if envArgs.isEmpty then fTy
                else substBVarsAt envArgs.length envArgs false 0 fTy
              if ← isNonPropSortExprM ctx cacheRef 16 instTy then
                if ← witnessTypeMayReturnCostedM ctx cacheRef 32 existVars fArg then
                  return true
              else if (← typeReturnsCostedM ctx cacheRef true false 32 2048 [] existVars instTy).1 then
                return true
              else if (← typeReturnsCostedM ctx cacheRef true true 32 2048 [] existVars instTy).1 then
                if ← existentialBodyMayPackCostedM ctx cacheRef fuel visited localEnv fArg then
                  return true
              else if (← exprMentionsNonPropSortM ctx cacheRef 32 [] instTy).1 then
                return true
              j := j + 1
            return false
        | none =>
          if AcornArtifacts.nameEq c `ite || AcornArtifacts.nameEq c `dite then
            match args with
            | [_, _, _, tBranch, fBranch] => do
              if ← existentialBodyMayPackCostedM ctx cacheRef fuel visited localEnv tBranch then
                return true
              existentialBodyMayPackCostedM ctx cacheRef fuel visited localEnv fBranch
            | _ => pure true
          else if AcornArtifacts.nameEq c `cond then
            match args with
            | [_, _, tBranch, fBranch] => do
              if ← existentialBodyMayPackCostedM ctx cacheRef fuel visited localEnv tBranch then
                return true
              existentialBodyMayPackCostedM ctx cacheRef fuel visited localEnv fBranch
            | _ => pure true
          else
            match ← lookupCasesOnInfoM ctx cacheRef c with
            | some (minorStart, numMinors) =>
              if args.length != minorStart + numMinors then
                pure true
              else do
                for branch in (args.drop minorStart).take numMinors do
                  if ← existentialBodyMayPackCostedM ctx cacheRef fuel visited localEnv branch then
                    return true
                return false
            | none =>
              if visited.any (AcornArtifacts.nameEq · c) then
                pure true
              else
                match ← lookupOpHelperM ctx cacheRef c us with
                | some body =>
                  let (k, inner) := peelMaxLams args.length body
                  let inst := if k == 0 then inner else substBVarsAt k (args.take k) true 0 inner
                  let reduced := (args.drop k).foldl Lean.Expr.app inst
                  let nextEnv := if args.isEmpty then [] else localEnv
                  existentialBodyMayPackCostedM ctx cacheRef fuel (c :: visited) nextEnv reduced
                | none => pure true
      | _ => pure true

private def exprMentionsCostedConstM (ctx : WorkerCtx) (cacheRef : IO.Ref WorkerCache) :
    Nat → Nat → List Name → Lean.Expr → IO Bool
  | _, 0, _, _ => pure true
  | unfoldFuel, walkFuel + 1, visited, e => do
    match e with
    | .mdata _ inner => exprMentionsCostedConstM ctx cacheRef unfoldFuel walkFuel visited inner
    | .const c us =>
      if isCostedTypeName c || isCostedMkName c || isCostedPureName c || isCostedInstPureName c then
        pure true
      else if visited.any (AcornArtifacts.nameEq · c) then pure false
      else
        match ← lookupTypeDefM ctx cacheRef c us with
        | some body =>
          if unfoldFuel == 0 then pure true
          else exprMentionsCostedConstM ctx cacheRef (unfoldFuel - 1) walkFuel (c :: visited) body
        | none => pure false
    | .app fn arg => do
      if ← exprMentionsCostedConstM ctx cacheRef unfoldFuel walkFuel visited fn then pure true
      else exprMentionsCostedConstM ctx cacheRef unfoldFuel walkFuel visited arg
    | .lam _ ty body _ => do
      if ← exprMentionsCostedConstM ctx cacheRef unfoldFuel walkFuel visited ty then pure true
      else exprMentionsCostedConstM ctx cacheRef unfoldFuel walkFuel visited body
    | .forallE _ ty body _ => do
      if ← exprMentionsCostedConstM ctx cacheRef unfoldFuel walkFuel visited ty then pure true
      else exprMentionsCostedConstM ctx cacheRef unfoldFuel walkFuel visited body
    | .letE _ ty val body _ => do
      if ← exprMentionsCostedConstM ctx cacheRef unfoldFuel walkFuel visited ty then pure true
      else if ← exprMentionsCostedConstM ctx cacheRef unfoldFuel walkFuel visited val then pure true
      else exprMentionsCostedConstM ctx cacheRef unfoldFuel walkFuel visited body
    | .proj _ _ s => exprMentionsCostedConstM ctx cacheRef unfoldFuel walkFuel visited s
    | _ => pure false

private def functorIsSafeNonCostedAuxM (ctx : WorkerCtx) (cacheRef : IO.Ref WorkerCache) :
    Nat → List Name → Lean.Expr → IO Bool
  | 0, _, _ => pure false
  | fuel + 1, visited, e => do
    if ← exprMentionsCostedConstM ctx cacheRef 32 2048 [] e then
      return false
    match peelEtaFunctor? e with
    | none => return false
    | some core =>
      let (head, args) := appHeadAndArgs core
      match head with
      | .const c us =>
        match safeNonCostedBaseFunctorArity? c with
        | some expectedArity => return args.length == expectedArity
        | none =>
          match safeNonCostedTransformerFunctorArity? c with
          | some expectedArity =>
            if args.length == expectedArity then
              match args[expectedArity - 1]? with
              | some innerM => functorIsSafeNonCostedAuxM ctx cacheRef fuel visited innerM
              | none => return false
            else return false
          | none =>
            if visited.any (AcornArtifacts.nameEq · c) then return false
            else
              match ← lookupTypeDefM ctx cacheRef c us with
              | some body =>
                let (k, inner) := peelMaxLams args.length body
                let inst := if k == 0 then inner else substBVarsAt k (args.take k) true 0 inner
                let reduced := (args.drop k).foldl Lean.Expr.app inst
                functorIsSafeNonCostedAuxM ctx cacheRef fuel (c :: visited) reduced
              | none => return false
      | _ => return false

private def functorIsSafeNonCostedM (ctx : WorkerCtx) (cacheRef : IO.Ref WorkerCache)
    (e : Lean.Expr) : IO Bool := do
  let isClosed := !e.hasLooseBVars && !e.hasFVar && !e.hasMVar
  if isClosed then
    if let some b := (← cacheRef.get).functorSafe.get? e then
      return b
  let res ← functorIsSafeNonCostedAuxM ctx cacheRef 32 [] e
  if isClosed then
    cacheRef.modify fun c => { c with functorSafe := c.functorSafe.insert e res }
  return res

private def computeDeclArgSpecM (ctx : WorkerCtx) (cacheRef : IO.Ref WorkerCache)
    (c : Name) : Meta.MetaM DeclArgSpec := do
  if let some s := (← cacheRef.get).argSpec.get? c then
    return s
  let res ←
    if let some s := erasedCastArgSpec? c then
      pure s
    else
      match ctx.env.find? c with
      | none => pure ⟨false, false, false, []⟩
      | some (.thmInfo _) => pure ⟨true, false, false, []⟩
      | some info =>
        let saved ← Meta.saveState
        let res? ← Core.withCurrHeartbeats <| tryCatchRuntimeEx (do
          Meta.forallTelescope info.type fun xs body => do
            let retProp ← Meta.isProp body
            let retIsPropType := body.isProp
            if retProp then
              return some ⟨true, retIsPropType, false, []⟩
            let bodyRed ← whnfTypeDeepM cacheRef 12 body
            let retReturnsCosted :=
              (← typeReturnsCostedM ctx cacheRef false false 32 2048 [] [] bodyRed).1
            let mut typeFormerFVars : Array (FVarId × Nat) := #[]
            let mut roles : Array ArgRole := Array.mkEmpty xs.size
            for i in [:xs.size] do
              if h : i < xs.size then
                let x := xs[i]
                let ty ← Meta.inferType x
                let isP ← Meta.withTransparency .all (Meta.isProp ty)
                let isTF ← Meta.withTransparency .all (Meta.isTypeFormerType ty)
                let isNonPropTF ←
                  if !isTF then pure false
                  else
                    Meta.withTransparency .all do
                      Meta.forallTelescopeReducing ty fun _ ret => do
                        let r ← Meta.whnf ret
                        pure (r.isSort && !r.isProp)
                if isNonPropTF then
                  typeFormerFVars := typeFormerFVars.push (x.fvarId!, i)
                if isP || isTF then
                  roles := roles.push .erased
                else
                  let tyRed ← whnfTypeDeepM cacheRef 12 ty
                  if (← typeReturnsCostedM ctx cacheRef false false 32 2048 [] [] tyRed).1 then
                    roles := roles.push .costed
                  else
                    let snap ← cacheRef.get
                    let lookupTypeDef? (n : Name) (us : List Level) : Option Lean.Expr :=
                      match snap.typeDef.get? n with
                      | some v => v
                      | none =>
                        match snap.typeDefPoly.get? (n, us) with
                        | some v => v
                        | none => lookupTypeDefUncached ctx.env n us
                    let lookupInduct? := lookupInductFromSnap ctx.env snap
                    let lookupCasesOn? (n : Name) : Option (Nat × Nat) :=
                      match snap.casesOnInfo.get? n with
                      | some v => v
                      | none => lookupCasesOnInfoUncached ctx.env n
                    let polyIdxs := collectTypeParamIdxsAux lookupTypeDef? lookupInduct?
                      (lookupCtorArityUncached ctx.env) lookupCasesOn? typeFormerFVars.toList 32 []
                      (forallReturnType tyRed) []
                    if polyIdxs.isEmpty then
                      roles := roles.push .value
                    else
                      roles := roles.push (.polyParams polyIdxs)
            return some ⟨false, retIsPropType, retReturnsCosted, roles.toList⟩) (fun _ => do
          saved.restore
          return none)
        match res? with
        | some s =>
          cacheRef.modify fun cache => { cache with argSpec := cache.argSpec.insert c s }
          return s
        | none => return ⟨false, false, false, []⟩
  cacheRef.modify fun cache => { cache with argSpec := cache.argSpec.insert c res }
  return res

private def collectDirectExprConsts : Lean.Expr → Std.HashSet Name → Std.HashSet Name
  | .const c _, acc => acc.insert c
  | .app fn arg, acc => collectDirectExprConsts arg (collectDirectExprConsts fn acc)
  | .lam _ ty body _, acc => collectDirectExprConsts body (collectDirectExprConsts ty acc)
  | .forallE _ ty body _, acc => collectDirectExprConsts body (collectDirectExprConsts ty acc)
  | .letE _ ty val body _, acc =>
    collectDirectExprConsts body (collectDirectExprConsts val (collectDirectExprConsts ty acc))
  | .mdata _ inner, acc => collectDirectExprConsts inner acc
  | .proj _ _ s, acc => collectDirectExprConsts s acc
  | _, acc => acc

private def collectExprConstsTransitiveM (ctx : WorkerCtx) (cacheRef : IO.Ref WorkerCache)
    (e : Lean.Expr) : IO (Std.HashSet Name) := do
  let mut all : Std.HashSet Name := collectDirectExprConsts e {}
  let mut frontier : List Name := all.toList
  let mut expanded : Std.HashSet Name := {}
  for _ in [:16] do
    if frontier.isEmpty then break
    let mut nextFrontier : List Name := []
    for c in frontier do
      if !expanded.contains c then
        expanded := expanded.insert c
        match ← lookupOpHelperM ctx cacheRef c [] with
        | some body =>
          let found := collectDirectExprConsts body {}
          for d in found do
            if !all.contains d then
              all := all.insert d
              nextFrontier := d :: nextFrontier
        | none => pure ()
    frontier := nextFrontier
  return all

private def buildArgSpecMapM (ctx : WorkerCtx) (cacheRef : IO.Ref WorkerCache)
    (e : Lean.Expr) : Meta.MetaM Unit := do
  let consts ← collectExprConstsTransitiveM ctx cacheRef e
  for c in consts do
    discard (computeDeclArgSpecM ctx cacheRef c)
    discard (isRecElimM ctx cacheRef c)
    discard (isAllowedExtM ctx cacheRef c)
    discard (recMotiveIdxsM ctx cacheRef c)
    if constLevelParamsEmpty ctx.env c then
      discard (lookupTypeDefM ctx cacheRef c [])
      discard (lookupOpHelperM ctx cacheRef c [])

private def computeDeclRetMetaM (ctx : WorkerCtx) (cacheRef : IO.Ref WorkerCache)
    (closedRet : Bool) (retTy ty : Lean.Expr) : Meta.MetaM (Option (Bool × Bool)) := do
  if (← typeReturnsCostedM ctx cacheRef true false 32 2048 [] [] retTy).1 then
    return some (true, false)
  let rawExist := (← typeReturnsCostedM ctx cacheRef true true 32 2048 [] [] retTy).1
  let saved ← Meta.saveState
  Core.withCurrHeartbeats <| tryCatchRuntimeEx (do
    let targetTy := if closedRet then retTy else ty
    Meta.forallTelescope targetTy fun _ body => do
      if ← Meta.isProp body then
        return some (false, false)
      let bodyRed ← whnfTypeDeepM cacheRef 12 body
      let cBody ←
        if body == retTy then pure false
        else do pure (← typeReturnsCostedM ctx cacheRef true false 32 2048 [] [] body).1
      let cRed ←
        if cBody then pure true
        else if bodyRed == body then pure false
        else do pure (← typeReturnsCostedM ctx cacheRef true false 32 2048 [] [] bodyRed).1
      if cRed then
        return some (true, false)
      let eBody ←
        if rawExist then pure true
        else if body == retTy then pure false
        else do pure (← typeReturnsCostedM ctx cacheRef true true 32 2048 [] [] body).1
      let eRed ←
        if eBody then pure true
        else if bodyRed == body then pure false
        else do pure (← typeReturnsCostedM ctx cacheRef true true 32 2048 [] [] bodyRed).1
      return some (false, eRed)) (fun _ => do
    saved.restore
    return none)

private def declReturnsCostedM (ctx : WorkerCtx) (cacheRef : IO.Ref WorkerCache)
    (ty val : Lean.Expr) : Meta.MetaM Bool := do
  let retTy := forallReturnType ty
  let closedRet := !retTy.hasLooseBVars && !retTy.hasFVar && !retTy.hasMVar
  let (concrete, exist) ←
    if closedRet then
      match (← cacheRef.get).declRetMeta.get? retTy with
      | some cached => pure cached
      | none =>
        match ← computeDeclRetMetaM ctx cacheRef true retTy ty with
        | some p =>
          cacheRef.modify fun c => { c with declRetMeta := c.declRetMeta.insert retTy p }
          pure p
        | none => pure (true, false)
    else
      pure ((← computeDeclRetMetaM ctx cacheRef false retTy ty).getD (true, false))
  if concrete then
    return true
  else if exist then
    existentialBodyMayPackCostedM ctx cacheRef 64 [] [] val
  else
    return false

private def preWarmExprAuxM (ctx : WorkerCtx) (cacheRef : IO.Ref WorkerCache)
    (seenRef : IO.Ref (Std.HashSet Lean.Expr)) (inCosted : Bool) : Nat → Lean.Expr → IO Unit
  | 0, _ => pure ()
  | fuel + 1, e => do
    if (← seenRef.get).contains e then return ()
    seenRef.modify fun s => s.insert e
    match e with
    | .mdata _ inner => preWarmExprAuxM ctx cacheRef seenRef inCosted fuel inner
    | .proj _ _ s => preWarmExprAuxM ctx cacheRef seenRef inCosted fuel s
    | .lam _ ty body _ =>
      if inCosted && !ty.hasLooseBVars && !ty.hasFVar && !ty.hasMVar then
        discard (typeReturnsCostedM ctx cacheRef false false 32 2048 [] [] ty)
      preWarmExprAuxM ctx cacheRef seenRef inCosted fuel ty
      preWarmExprAuxM ctx cacheRef seenRef inCosted fuel body
    | .forallE _ ty body _ =>
      preWarmExprAuxM ctx cacheRef seenRef inCosted fuel ty
      preWarmExprAuxM ctx cacheRef seenRef inCosted fuel body
    | .letE _ ty val body _ =>
      if inCosted && !ty.hasLooseBVars && !ty.hasFVar && !ty.hasMVar then
        discard (typeReturnsCostedM ctx cacheRef false false 32 2048 [] [] ty)
      preWarmExprAuxM ctx cacheRef seenRef inCosted fuel ty
      preWarmExprAuxM ctx cacheRef seenRef inCosted fuel val
      preWarmExprAuxM ctx cacheRef seenRef inCosted fuel body
    | .app _ _ =>
      let (head, args) := appHeadAndArgs e
      match head with
      | .const c _ =>
        if AcornArtifacts.nameEq c `Pure.pure || AcornArtifacts.nameEq c `Pure.mk then
          if let f :: _ := args then
            if !f.hasLooseBVars && !f.hasFVar && !f.hasMVar then
              discard (functorIsSafeNonCostedM ctx cacheRef f)
          if inCosted && AcornArtifacts.nameEq c `Pure.pure then
            if let some aTy := args[2]? then
              if !aTy.hasLooseBVars && !aTy.hasFVar && !aTy.hasMVar then
                discard (typeReturnsCostedM ctx cacheRef false false 32 2048 [] [] aTy)
        if inCosted then
          let spec? := (← cacheRef.get).argSpec.get? c <|> fallbackArgSpec c
          if let some spec := spec? then
            for role in spec.paramRoles do
              if let .polyParams js := role then
                for j in js do
                  if let some t := args[j]? then
                    if !t.hasLooseBVars && !t.hasFVar && !t.hasMVar then
                      discard (typeReturnsCostedM ctx cacheRef false false 32 2048 [] [] t)
      | _ =>
        preWarmExprAuxM ctx cacheRef seenRef inCosted fuel head
      for a in args do
        preWarmExprAuxM ctx cacheRef seenRef inCosted fuel a
    | _ => pure ()

public structure CostedDeclAudit where
  mod : Name
  bucket : ExecPackageBucket
  declName : Name
  returnsCosted : Bool := true
  opHelpers : Array Name := #[]
  ratchetedOps : Array Name := #[]
  counts : CostedStructuralCounts := {}
  deriving BEq, Repr

public structure CostedAuditReport where
  totalAuditedDecls : Nat := 0
  costedDecls : Array CostedDeclAudit := #[]
  deriving BEq, Repr

private def runCheckWithCacheSnap (ctx : WorkerCtx) (snap : WorkerCache)
    (useArgSpecs inCosted : Bool) (bucket : ExecPackageBucket) (name : Name)
    (val : Lean.Expr) : Except String CostedExprAudit :=
  let lookupTypeDef? (n : Name) (us : List Level) : Option Lean.Expr :=
    match snap.typeDef.get? n with
    | some v => v
    | none =>
      match snap.typeDefPoly.get? (n, us) with
      | some v => v
      | none => lookupTypeDefUncached ctx.env n us
  let lookupInductInfo? := lookupInductFromSnap ctx.env snap
  let isRecElim (n : Name) : Bool :=
    match snap.recElim.get? n with
    | some v => v
    | none => isEnvKernelRecursionEliminator ctx.env n
  let isAllowedExt (n : Name) : Bool :=
    match snap.allowedExt.get? n with
    | some v => v
    | none => isAllowedEnvExternalWith (hasCSimpReplacementWith ctx.importedCSimp ctx.env) ctx.env n
  let recMotiveIdxs (n : Name) : Option (List Nat) :=
    match snap.recMotiveIdxs.get? n with
    | some v => v
    | none => envRecMotiveIdxs? ctx.env n
  let lookupOpHelper? (n : Name) (us : List Level) : Option Lean.Expr :=
    match snap.opHelper.get? n with
    | some v => v
    | none =>
      match snap.opHelperPoly.get? (n, us) with
      | some v => v
      | none => lookupOpHelperUncached ctx (isRecElim n) n us
  let lookupCtorArity? := lookupCtorArityUncached ctx.env
  let typeReturnsCostedFn (e : Lean.Expr) : Bool :=
    if !e.hasLooseBVars && !e.hasFVar && !e.hasMVar then
      match snap.typeCosted.get? (0, e) with
      | some b => b
      | none => typeReturnsCosted lookupTypeDef? lookupInductInfo? e lookupCtorArity?
    else
      typeReturnsCosted lookupTypeDef? lookupInductInfo? e lookupCtorArity?
  let functorSafeFn (e : Lean.Expr) : Bool :=
    if !e.hasLooseBVars && !e.hasFVar && !e.hasMVar then
      match snap.functorSafe.get? e with
      | some b => b
      | none => functorIsSafeNonCosted lookupTypeDef? e
    else
      functorIsSafeNonCosted lookupTypeDef? e
  let argSpec? : Name → Option DeclArgSpec :=
    if useArgSpecs then snap.argSpec.get? else fun _ => none
  let isNonRecRec := isEnvNonRecursiveRecApp ctx.env
  (checkCostedExprAuditAux lookupTypeDef? lookupInductInfo? lookupCtorArity? typeReturnsCostedFn
    functorSafeFn lookupOpHelper? argSpec?
    isRecElim isAllowedExt isNonRecRec recMotiveIdxs bucket name 2048 inCosted inCosted false false
    false false [] 0 {} val).map normalizeCostedExprAudit

private def sortNamesDet (xs : List Name) : Array Name :=
  (xs.toArray).qsort fun a b => formatName a < formatName b

private def toCostedDeclAudit? (mod : Name) (bucket : ExecPackageBucket) (name : Name)
    (returnsCosted : Bool) (audit : CostedExprAudit) : Option CostedDeclAudit :=
  if returnsCosted || !audit.opHelpers.isEmpty || audit.counts.totalSites > 0 then
    some {
      mod, bucket, declName := name, returnsCosted,
      opHelpers := sortNamesDet audit.opHelpers,
      ratchetedOps := sortNamesDet audit.ratchetedOps,
      counts := audit.counts
    }
  else none

private def auditCostedOneDeclM (ctx : WorkerCtx) (cacheRef : IO.Ref WorkerCache)
    (mod : Name) (bucket : ExecPackageBucket) (name : Name) (ty val : Lean.Expr) :
    Meta.MetaM (Except String (Option CostedDeclAudit)) := do
  let returnsCosted ← declReturnsCostedM ctx cacheRef ty val
  if returnsCosted then
    if ← isPropDeclTypeM cacheRef ty then
      return .ok none
    buildArgSpecMapM ctx cacheRef val
    let seenRef ← IO.mkRef ({} : Std.HashSet Lean.Expr)
    preWarmExprAuxM ctx cacheRef seenRef true 2048 val
    let snap ← cacheRef.get
    return (runCheckWithCacheSnap ctx snap true true bucket name val).map
      (toCostedDeclAudit? mod bucket name true)
  else
    let seenRef ← IO.mkRef ({} : Std.HashSet Lean.Expr)
    preWarmExprAuxM ctx cacheRef seenRef false 2048 val
    let snap ← cacheRef.get
    match runCheckWithCacheSnap ctx snap false false bucket name val with
    | .ok audit => return .ok (toCostedDeclAudit? mod bucket name false audit)
    | .error _ =>
      if ← isPropDeclTypeM cacheRef ty then
        return .ok none
      buildArgSpecMapM ctx cacheRef val
      let snap2 ← cacheRef.get
      return (runCheckWithCacheSnap ctx snap2 true false bucket name val).map
        (toCostedDeclAudit? mod bucket name false)

private def auditCostedOneModuleM (ctx : WorkerCtx) (cacheRef : IO.Ref WorkerCache)
    (mod : Name) (bucket : ExecPackageBucket) :
    Meta.MetaM (Except String (Nat × Array CostedDeclAudit)) := do
  if AcornArtifacts.nameEq mod `AcornContracts.Cost then return .ok (0, #[])
  let some modIdx := ctx.env.getModuleIdx? mod
    | return .error s!"runtime resource: missing module index for {mod}"
  let some mdata := ctx.env.header.moduleData[modIdx.toNat]?
    | return .error s!"runtime resource: missing module data for {mod}"
  let mut auditedDecls := 0
  let mut costedDecls : Array CostedDeclAudit := #[]
  let mut errs : Array String := #[]
  for info in mdata.constants do
    match info with
    | .defnInfo dinfo =>
      auditedDecls := auditedDecls + 1
      match ← auditCostedOneDeclM ctx cacheRef mod bucket dinfo.name dinfo.type dinfo.value with
      | .ok (some entry) => costedDecls := costedDecls.push entry
      | .ok none => pure ()
      | .error err => errs := errs.push s!"[{bucket.label}/{mod}] {err}"
    | .opaqueInfo oinfo =>
      auditedDecls := auditedDecls + 1
      match ← auditCostedOneDeclM ctx cacheRef mod bucket oinfo.name oinfo.type oinfo.value with
      | .ok (some entry) => costedDecls := costedDecls.push entry
      | .ok none => pure ()
      | .error err => errs := errs.push s!"[{bucket.label}/{mod}] {err}"
    | _ => continue
  unless errs.isEmpty do
    return .error (String.intercalate "\n" errs.toList)
  return .ok (auditedDecls, costedDecls)

@[expose] public def fillCostedAuditSlots (expectedCount : Nat)
    (slots : Array (Option (Nat × Array CostedDeclAudit))) :
    List (Nat × Nat × Array CostedDeclAudit) →
    Except String (Array (Option (Nat × Array CostedDeclAudit)))
  | [] => .ok slots
  | (idx, n, entries) :: rest =>
    if h : idx < slots.size then
      if slots[idx].isSome then
        .error ("costed closed-subset audit: duplicate parallel module audit slot " ++
          toString idx)
      else
        fillCostedAuditSlots expectedCount (slots.set idx (some (n, entries)) h) rest
    else
      .error ("costed closed-subset audit: out-of-bounds parallel module audit slot " ++
        toString idx ++ " (expected < " ++ toString expectedCount ++ ")")

@[expose] public def collectCostedAuditSlots (slotIdx total : Nat)
    (acc : Array CostedDeclAudit) :
    List (Option (Nat × Array CostedDeclAudit)) → Except String CostedAuditReport
  | [] => .ok { totalAuditedDecls := total, costedDecls := acc }
  | some (n, entries) :: rest =>
    collectCostedAuditSlots (slotIdx + 1) (total + n) (acc ++ entries) rest
  | none :: _ =>
    .error ("costed closed-subset audit: missing parallel module audit slot " ++
      toString slotIdx)

@[expose] public def assembleCostedAuditPieces (expectedCount : Nat)
    (pieces : Array (Nat × Nat × Array CostedDeclAudit)) : Except String CostedAuditReport := do
  let slots ← fillCostedAuditSlots expectedCount (Array.replicate expectedCount none) pieces.toList
  collectCostedAuditSlots 0 0 #[] slots.toList

private theorem fillCostedAuditSlots_rejects_oob (expectedCount : Nat) :
    ∀ (slots : Array (Option (Nat × Array CostedDeclAudit)))
      (pieces : List (Nat × Nat × Array CostedDeclAudit))
      (idx n : Nat) (entries : Array CostedDeclAudit),
    (idx, n, entries) ∈ pieces →
    slots.size ≤ idx →
    (fillCostedAuditSlots expectedCount slots pieces).isOk = false
  | _, [], _, _, _, hMem, _ => by cases hMem
  | slots, (i, m, es) :: rest, idx, n, entries, hMem, hGe => by
    unfold fillCostedAuditSlots
    cases hMem with
    | head =>
      have hNotLt : ¬ i < slots.size := Nat.not_lt.mpr hGe
      simp [hNotLt, Except.isOk, Except.toBool]
    | tail _ hTail =>
      split
      · next hLt =>
        split
        · rfl
        · have hGe' : (slots.set i (some (m, es)) hLt).size ≤ idx := by
            simpa [Array.size_set] using hGe
          exact fillCostedAuditSlots_rejects_oob expectedCount _ rest idx n entries hTail hGe'
      · rfl

private theorem fillCostedAuditSlots_rejects_already_some (expectedCount : Nat) :
    ∀ (slots : Array (Option (Nat × Array CostedDeclAudit)))
      (pieces : List (Nat × Nat × Array CostedDeclAudit))
      (idx n : Nat) (entries : Array CostedDeclAudit)
      (hLt : idx < slots.size),
    slots[idx].isSome = true →
    (idx, n, entries) ∈ pieces →
    (fillCostedAuditSlots expectedCount slots pieces).isOk = false
  | _, [], _, _, _, _, _, hMem => by cases hMem
  | slots, (i, m, es) :: rest, idx, n, entries, hLt, hSome, hMem => by
    unfold fillCostedAuditSlots
    cases hMem with
    | head =>
      simp [hLt, hSome, Except.isOk, Except.toBool]
    | tail _ hTail =>
      split
      · next hLtI =>
        split
        · rfl
        · have hLt' : idx < (slots.set i (some (m, es)) hLtI).size := by
            simpa [Array.size_set] using hLt
          have hSome' : (slots.set i (some (m, es)) hLtI)[idx].isSome = true := by
            by_cases hEq : i = idx
            · subst hEq; simp
            · rw [Array.getElem_set_ne (h := hEq)]
              exact hSome
          exact fillCostedAuditSlots_rejects_already_some expectedCount _ rest
            idx n entries hLt' hSome' hTail
      · rfl

private theorem fillCostedAuditSlots_rejects_dup (expectedCount : Nat) :
    ∀ (slots : Array (Option (Nat × Array CostedDeclAudit)))
      (pieces : List (Nat × Nat × Array CostedDeclAudit)),
    ¬ (pieces.map Prod.fst).Nodup →
    (fillCostedAuditSlots expectedCount slots pieces).isOk = false
  | _, [], hNotNodup => False.elim (hNotNodup List.nodup_nil)
  | slots, (idx, n, entries) :: rest, hNotNodup => by
    rw [List.map_cons, List.nodup_cons] at hNotNodup
    unfold fillCostedAuditSlots
    split
    · next hLt =>
      split
      · rfl
      · by_cases hIn : idx ∈ rest.map Prod.fst
        · rcases List.mem_map.mp hIn with ⟨⟨idx', n', entries'⟩, hMem, hEq⟩
          dsimp at hEq
          subst hEq
          have hLt' : idx' < (slots.set idx' (some (n, entries)) hLt).size := by
            simpa [Array.size_set] using hLt
          exact fillCostedAuditSlots_rejects_already_some expectedCount _ rest
            idx' n' entries' hLt' (by simp) hMem
        · have hRestNotNodup : ¬ (rest.map Prod.fst).Nodup := fun hR =>
            hNotNodup ⟨hIn, hR⟩
          exact fillCostedAuditSlots_rejects_dup expectedCount _ rest hRestNotNodup
    · rfl

private theorem fillCostedAuditSlots_preserves_none (expectedCount : Nat) :
    ∀ (slots : Array (Option (Nat × Array CostedDeclAudit)))
      (pieces : List (Nat × Nat × Array CostedDeclAudit))
      (out : Array (Option (Nat × Array CostedDeclAudit)))
      (i : Nat) (hLt : i < slots.size),
    slots[i] = none →
    i ∉ pieces.map Prod.fst →
    fillCostedAuditSlots expectedCount slots pieces = .ok out →
    ∃ hLtOut : i < out.size, out[i] = none
  | slots, [], out, i, hLt, hNone, _, hOk => by
    unfold fillCostedAuditSlots at hOk
    cases hOk
    exact ⟨hLt, hNone⟩
  | slots, (idx, n, entries) :: rest, out, i, hLt, hNone, hNotMem, hOk => by
    unfold fillCostedAuditSlots at hOk
    split at hOk
    · next hLtIdx =>
      split at hOk
      · cases hOk
      · have hNe : idx ≠ i := fun hEq => hNotMem (by simp [hEq])
        have hNotMemRest : i ∉ rest.map Prod.fst := fun hM => hNotMem (by simp [hM])
        have hLt' : i < (slots.set idx (some (n, entries)) hLtIdx).size := by
          simpa [Array.size_set] using hLt
        have hNone' : (slots.set idx (some (n, entries)) hLtIdx)[i] = none := by
          rw [Array.getElem_set_ne (h := hNe)]
          exact hNone
        exact fillCostedAuditSlots_preserves_none expectedCount _ rest out i hLt' hNone'
          hNotMemRest hOk
    · cases hOk

private theorem collectCostedAuditSlots_rejects_none :
    ∀ (slotIdx total : Nat) (acc : Array CostedDeclAudit)
      (xs : List (Option (Nat × Array CostedDeclAudit))),
    none ∈ xs →
    (collectCostedAuditSlots slotIdx total acc xs).isOk = false
  | _, _, _, [], hMem => by cases hMem
  | _, _, _, none :: _, _ => rfl
  | slotIdx, total, acc, some (n, entries) :: rest, hMem => by
    cases hMem with
    | tail _ hTail =>
      exact collectCostedAuditSlots_rejects_none (slotIdx + 1) (total + n)
        (acc ++ entries) rest hTail

public theorem assembleCostedAuditPieces_rejects_oob (expectedCount : Nat)
    (pieces : Array (Nat × Nat × Array CostedDeclAudit))
    (idx n : Nat) (entries : Array CostedDeclAudit)
    (hMem : (idx, n, entries) ∈ pieces.toList)
    (hGe : expectedCount ≤ idx) :
    (assembleCostedAuditPieces expectedCount pieces).isOk = false := by
  unfold assembleCostedAuditPieces
  simp only [bind, Except.bind]
  have hFail :
      (fillCostedAuditSlots expectedCount (Array.replicate expectedCount none) pieces.toList).isOk =
        false :=
    fillCostedAuditSlots_rejects_oob expectedCount (Array.replicate expectedCount none)
      pieces.toList idx n entries hMem (by simpa [Array.size_replicate] using hGe)
  cases hFill : fillCostedAuditSlots expectedCount (Array.replicate expectedCount none)
      pieces.toList with
  | error e => rfl
  | ok slots => rw [hFill] at hFail; cases hFail

public theorem assembleCostedAuditPieces_rejects_duplicate (expectedCount : Nat)
    (pieces : Array (Nat × Nat × Array CostedDeclAudit))
    (hDup : ¬ (pieces.toList.map Prod.fst).Nodup) :
    (assembleCostedAuditPieces expectedCount pieces).isOk = false := by
  unfold assembleCostedAuditPieces
  simp only [bind, Except.bind]
  have hFail :
      (fillCostedAuditSlots expectedCount (Array.replicate expectedCount none) pieces.toList).isOk =
        false :=
    fillCostedAuditSlots_rejects_dup expectedCount (Array.replicate expectedCount none)
      pieces.toList hDup
  cases hFill : fillCostedAuditSlots expectedCount (Array.replicate expectedCount none)
      pieces.toList with
  | error e => rfl
  | ok slots => rw [hFill] at hFail; cases hFail

public theorem assembleCostedAuditPieces_rejects_missing (expectedCount : Nat)
    (pieces : Array (Nat × Nat × Array CostedDeclAudit))
    (i : Nat) (hLt : i < expectedCount)
    (hMissing : i ∉ pieces.toList.map Prod.fst) :
    (assembleCostedAuditPieces expectedCount pieces).isOk = false := by
  unfold assembleCostedAuditPieces
  simp only [bind, Except.bind]
  cases hFill : fillCostedAuditSlots expectedCount (Array.replicate expectedCount none)
      pieces.toList with
  | error e => rfl
  | ok slots =>
    have hLtInit : i < (Array.replicate expectedCount (none : Option (Nat × Array CostedDeclAudit))).size := by
      simpa [Array.size_replicate] using hLt
    have hNoneInit : (Array.replicate expectedCount (none : Option (Nat × Array CostedDeclAudit)))[i] = none := by
      simp
    rcases fillCostedAuditSlots_preserves_none expectedCount _ pieces.toList slots i
      hLtInit hNoneInit hMissing hFill with ⟨hLtOut, hNoneOut⟩
    have hMemOut : none ∈ slots.toList := by
      rw [← hNoneOut]
      exact Array.getElem_mem_toList hLtOut
    exact collectCostedAuditSlots_rejects_none 0 0 #[] slots.toList hMemOut

public def auditCostedClosedSubset (env : Environment)
    (loadedModuleBuckets : Array (Name × ExecPackageBucket)) : IO CostedAuditReport := do
  let executingMods : NameSet :=
    loadedModuleBuckets.foldl (fun acc (m, _) => acc.insert m) {}
  let execModIdxMask : Array Bool :=
    env.header.moduleNames.map fun mod =>
      !AcornArtifacts.nameEq mod `AcornContracts.Cost &&
      (executingMods.contains mod ||
        match AcornModuleInventory.rootModuleTier? mod with
        | some tier => tier.isExecuting
        | none => false)
  let importedCSimp := collectImportedCSimpTargets env
  IO.ofExcept (checkCSimpDetectionSelfCheck env importedCSimp)
  let ctx : WorkerCtx := { env, execModIdxMask, importedCSimp }
  let runWorker (indices : Array Nat) :
      IO (Array (Nat × Nat × Array CostedDeclAudit) × Array (Nat × String)) := do
    let cacheRef ← IO.mkRef ({} : WorkerCache)
    let act : Meta.MetaM (Array (Nat × Nat × Array CostedDeclAudit) × Array (Nat × String)) := do
      let mut pieces : Array (Nat × Nat × Array CostedDeclAudit) := #[]
      let mut errs : Array (Nat × String) := #[]
      for idx in indices do
        if h : idx < loadedModuleBuckets.size then
          let (mod, bucket) := loadedModuleBuckets[idx]
          match ← auditCostedOneModuleM ctx cacheRef mod bucket with
          | .ok (n, entries) => pieces := pieces.push (idx, n, entries)
          | .error msg => errs := errs.push (idx, msg)
          modify fun (s : Meta.State) => { s with cache := {} }
      return (pieces, errs)
    let (res, _) ← (Meta.MetaM.run' act).toIO { fileName := "", fileMap := default } { env }
    return res
  if loadedModuleBuckets.size ≤ 1 then
    let (pieces, errs) ← runWorker (Array.range loadedModuleBuckets.size)
    unless errs.isEmpty do
      throw (IO.userError (String.intercalate "\n" (errs.toList.map Prod.snd)))
    return ← IO.ofExcept (assembleCostedAuditPieces loadedModuleBuckets.size pieces)
  let workers := min 8 loadedModuleBuckets.size
  let mut tasks : Array (Task (Except IO.Error
      (Array (Nat × Nat × Array CostedDeclAudit) × Array (Nat × String)))) := #[]
  for w in [:workers] do
    let mut workerIndices : Array Nat := #[]
    let mut i := w
    while i < loadedModuleBuckets.size do
      workerIndices := workerIndices.push i
      i := i + workers
    tasks := tasks.push <| ← IO.asTask (runWorker workerIndices)
  let mut allPieces : Array (Nat × Nat × Array CostedDeclAudit) := #[]
  let mut allErrs : Array (Nat × String) := #[]
  for task in tasks do
    match task.get with
    | .error err =>
      allErrs := allErrs.push (loadedModuleBuckets.size, toString err)
    | .ok (pieces, errs) =>
      allPieces := allPieces ++ pieces
      allErrs := allErrs ++ errs
  unless allErrs.isEmpty do
    let sorted := allErrs.qsort (fun a b => a.1 < b.1)
    let msgs := (sorted.toList.take 40).map Prod.snd
    throw (IO.userError (String.intercalate "\n" msgs))
  IO.ofExcept (assembleCostedAuditPieces loadedModuleBuckets.size allPieces)


end AcornNativeRuntimeResources
