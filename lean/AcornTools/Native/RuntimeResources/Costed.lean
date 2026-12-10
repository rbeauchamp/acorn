module

public import Lean.Environment
public import AcornTools.Native.RuntimeResources.Metrics
import Lean.Meta.InferType
import AcornTools.Artifacts
import AcornTools.ModuleInventory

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

public def isCostedOpName (c : Name) : Bool :=
  matchesLogicalName c `Acorn.CostedWith.op || matchesLogicalName c `Acorn.Costed.op

private def costedOpValueArgIdx? (c : Name) : Option Nat :=
  if matchesLogicalName c `Acorn.CostedWith.op then some 3
  else if matchesLogicalName c `Acorn.Costed.op then some 2
  else none

public def forbiddenCostedOpLinearNames : List Name := [
  `List.getElem?,
  `List.getElem,
  `List.get,
  `List.get?Internal,
  `List.getD,
  `List.instGetElemNatLtLength,
  `List.instGetElem?NatLtLength,
  `List.drop,
  `List.take,
  `List.length,
  `List.foldl,
  `List.foldr,
  `List.foldlM,
  `List.foldrM,
  `List.map,
  `List.mapM,
  `List.find?,
  `List.findIdx?,
  `List.findIdx,
  `Array.foldl,
  `Array.foldlM,
  `Array.foldr,
  `Array.foldrM,
  `Array.map,
  `Array.mapM,
  `Array.find?,
  `Array.findIdx?,
  `Array.findIdx,
  `Vector.foldl,
  `Vector.foldlM,
  `Vector.foldr,
  `Vector.foldrM,
  `Vector.map,
  `Vector.mapM,
  `Vector.find?,
  `Vector.findIdx?,
  `Acorn.Poly.ActionMask.firstLegal,
  `Acorn.Poly.findLegal,
  `Acorn.Poly.findLegalFrom
]

public def isForbiddenCostedOpLinearName (c : Name) : Bool :=
  forbiddenCostedOpLinearNames.any (matchesLogicalName c ·)

private def isGetElemOpName (c : Name) : Bool :=
  matchesLogicalName c `GetElem.getElem ||
  matchesLogicalName c `GetElem?.getElem? ||
  matchesLogicalName c `GetElem?.getElem!

public def safeCostedOpGetElemContainers : List (Name × Nat) := [
  (`Array, 1),
  (`Vector, 2),
  (`ByteArray, 0),
  (`Subarray, 1),
  (`BitVec, 1)
]

private def safeCostedOpGetElemContainerArity? (c : Name) : Option Nat :=
  (safeCostedOpGetElemContainers.find? fun (n, _) => AcornArtifacts.nameEq n c).map Prod.snd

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

private def peelLeadingLams : Nat → Lean.Expr → Option Lean.Expr
  | 0, e => some (stripMData e)
  | n + 1, e =>
    match stripMData e with
    | .lam _ _ body _ => peelLeadingLams n body
    | _ => none

private def containerIsSafeGetElemAux (lookupDef? : Name → Option Lean.Expr) :
    Nat → List Name → Lean.Expr → Bool
  | 0, _, _ => false
  | fuel + 1, visited, e =>
    let (head, args) := appHeadAndArgs (stripMData e)
    match head with
    | .const c _ =>
      match safeCostedOpGetElemContainerArity? c with
      | some expectedArity => args.length == expectedArity
      | none =>
        if visited.any (AcornArtifacts.nameEq · c) then false
        else
          match lookupDef? c with
          | some body =>
            match peelLeadingLams args.length body with
            | some inner => containerIsSafeGetElemAux lookupDef? fuel (c :: visited) inner
            | none => false
          | none => false
    | _ => false

public def containerIsSafeGetElem (lookupDef? : Name → Option Lean.Expr) (e : Lean.Expr) : Bool :=
  containerIsSafeGetElemAux lookupDef? 16 [] e

private inductive LocalBinding where
  | param
  | bound (id : Nat) (val : Lean.Expr) (env : List LocalBinding)

private structure OpCheckState where
  checkedDefs : List (Name × Nat) := []
  checkedLets : List Nat := []
  nextLetId : Nat := 0

private def checkCostedOpValueAux (lookupTypeDef? lookupOpHelper? : Name → Option Lean.Expr)
    (propArgMask? : Name → Option (Bool × List Bool)) (declName : Name) :
    Nat → Nat → List Name → List LocalBinding → Bool →
    OpCheckState → Lean.Expr → Except String (OpCheckState × Bool)
  | _, 0, _, _, _, _, _ =>
    throw (formatName declName ++ ": CostedWith.op value inspection depth exceeded")
  | unfoldDepth, walkFuel + 1, activeDefs, localEnv, allowGetElemHead, st, e =>
    match e with
    | .fvar _ | .mvar _ | .sort _ | .lit _ | .forallE _ _ _ _ =>
      .ok (st, false)
    | .bvar idx =>
      match localEnv.drop idx with
      | .bound id boundVal boundEnv :: _ =>
        if st.checkedLets.any (· == id) then
          .ok (st, false)
        else
          let st1 := { st with checkedLets := id :: st.checkedLets }
          checkCostedOpValueAux lookupTypeDef? lookupOpHelper? propArgMask? declName
            unfoldDepth walkFuel activeDefs boundEnv false st1 boundVal
      | _ => .ok (st, false)
    | .mdata _ inner =>
      checkCostedOpValueAux lookupTypeDef? lookupOpHelper? propArgMask? declName
        unfoldDepth walkFuel activeDefs localEnv allowGetElemHead st inner
    | .proj _ _ s =>
      checkCostedOpValueAux lookupTypeDef? lookupOpHelper? propArgMask? declName
        unfoldDepth walkFuel activeDefs localEnv false st s
    | .lam _ _ body _ =>
      checkCostedOpValueAux lookupTypeDef? lookupOpHelper? propArgMask? declName
        unfoldDepth walkFuel activeDefs (.param :: localEnv) false st body
    | .letE _ _ val body _ => do
      let id := st.nextLetId
      let st0 := { st with nextLetId := id + 1 }
      let (st1, cyc1) ← checkCostedOpValueAux lookupTypeDef? lookupOpHelper? propArgMask? declName
        unfoldDepth walkFuel activeDefs localEnv false st0 val
      let st2 := { st1 with checkedLets := id :: st1.checkedLets }
      let (st3, cyc2) ← checkCostedOpValueAux lookupTypeDef? lookupOpHelper? propArgMask? declName
        unfoldDepth walkFuel activeDefs (.bound id val localEnv :: localEnv) false st2 body
      return (st3, cyc1 || cyc2)
    | .const c _ => do
      if isForbiddenCostedOpLinearName c then
        throw (formatName declName ++ ": forbidden linear collection/scan primitive " ++
          formatName c ++ " inside CostedWith.op/Costed.op")
      if isGetElemOpName c && !allowGetElemHead then
        throw (formatName declName ++ ": forbidden bare or non-allowlisted " ++
          formatName c ++ " inside CostedWith.op/Costed.op")
      if let some (true, _) := propArgMask? c then
        return (st, false)
      if activeDefs.any (AcornArtifacts.nameEq · c) then
        return (st, true)
      if unfoldDepth == 0 then
        return (st, false)
      if st.checkedDefs.any (fun (n, d) => AcornArtifacts.nameEq n c && unfoldDepth ≤ d) then
        return (st, false)
      match lookupOpHelper? c with
      | none => return (st, false)
      | some body =>
        let savedLets := st.checkedLets
        let (st1, bodyCyc) ← checkCostedOpValueAux lookupTypeDef? lookupOpHelper? propArgMask?
          declName (unfoldDepth - 1) walkFuel (c :: activeDefs) [] false
          { st with checkedLets := [] } body
        let checkedDefs' :=
          if bodyCyc then st1.checkedDefs
          else (c, unfoldDepth) :: st1.checkedDefs
        return ({ checkedDefs := checkedDefs', checkedLets := savedLets, nextLetId := st1.nextLetId },
          bodyCyc)
    | .app fn arg => do
      match stripMData fn with
      | .lam _ _ body _ =>
        let (st1, cyc1) ← checkCostedOpValueAux lookupTypeDef? lookupOpHelper? propArgMask? declName
          unfoldDepth walkFuel activeDefs localEnv false st arg
        let (st2, cyc2) ← checkCostedOpValueAux lookupTypeDef? lookupOpHelper? propArgMask? declName
          unfoldDepth walkFuel activeDefs (.param :: localEnv) false st1 body
        return (st2, cyc1 || cyc2)
      | _ =>
        let (head, args) := appHeadAndArgs (.app fn arg)
        let (skipApp, skipArg) := match head with
          | .const c _ =>
            if isForbiddenCostedOpLinearName c then (false, false)
            else
              match propArgMask? c with
              | some (true, _) => (true, true)
              | some (false, paramIsProp) =>
                (false, paramIsProp[args.length - 1]?.getD false)
              | none => (false, false)
          | _ => (false, false)
        if skipApp then
          return (st, false)
        let fnAllowGetElem ←
          if allowGetElemHead then
            pure true
          else
            match head with
            | .const c _ =>
              if isGetElemOpName c then
                match args with
                | coll :: _ =>
                  if containerIsSafeGetElem lookupTypeDef? coll then
                    pure true
                  else
                    throw (formatName declName ++ ": forbidden " ++ formatName c ++
                      " on List or non-allowlisted container inside CostedWith.op/Costed.op")
                | [] =>
                  throw (formatName declName ++ ": forbidden bare " ++ formatName c ++
                    " inside CostedWith.op/Costed.op")
              else pure false
            | _ => pure false
        let (st1, cyc1) ← checkCostedOpValueAux lookupTypeDef? lookupOpHelper? propArgMask? declName
          unfoldDepth walkFuel activeDefs localEnv fnAllowGetElem st fn
        if skipArg then
          return (st1, cyc1)
        let (st2, cyc2) ← checkCostedOpValueAux lookupTypeDef? lookupOpHelper? propArgMask? declName
          unfoldDepth walkFuel activeDefs localEnv false st1 arg
        return (st2, cyc1 || cyc2)

private def checkCostedOpValue (lookupTypeDef? lookupOpHelper? : Name → Option Lean.Expr)
    (propArgMask? : Name → Option (Bool × List Bool))
    (declName : Name) (localEnv : List LocalBinding) (nextLetId : Nat)
    (e : Lean.Expr) : Except String Unit := do
  let _ ← checkCostedOpValueAux lookupTypeDef? lookupOpHelper? propArgMask? declName
    8 512 [] localEnv false { nextLetId := nextLetId } e
  return ()

private structure HeadBetaResult where
  expr : Lean.Expr
  env : List LocalBinding
  remainingArgs : List (Lean.Expr × List LocalBinding)
  sideExprs : List (Lean.Expr × List LocalBinding)
  nextLetId : Nat

private def isHeadReducible : Lean.Expr → Bool
  | .lam _ _ _ _ | .letE _ _ _ _ _ | .bvar _ => true
  | _ => false

private def reduceHeadAppAux (declName : Name) :
    Nat → Lean.Expr → List LocalBinding →
    List (Lean.Expr × List LocalBinding) → List (Lean.Expr × List LocalBinding) →
    Nat → Bool → Bool → Except String (Option HeadBetaResult)
  | 0, _, _, _, _, _, _, _ =>
    throw (formatName declName ++ ": CostedWith head beta-reduction depth exceeded")
  | fuel + 1, e, env, pendingArgs, sideExprs, nextId, reduced, fromBVar =>
    let core := stripMData e
    let (head, args) := appHeadAndArgs core
    if !args.isEmpty && isHeadReducible head then
      let pairedArgs := args.map (·, env)
      let sideExprs' := if fromBVar then sideExprs else pairedArgs ++ sideExprs
      reduceHeadAppAux declName fuel head env (pairedArgs ++ pendingArgs) sideExprs'
        nextId reduced fromBVar
    else
      match core with
      | .letE _ ty val body _ =>
        let sideExprs' := if fromBVar then sideExprs else (ty, env) :: (val, env) :: sideExprs
        reduceHeadAppAux declName fuel body (.bound nextId val env :: env) pendingArgs sideExprs'
          (nextId + 1) true fromBVar
      | .bvar idx =>
        match env.drop idx with
        | .bound _ boundVal boundEnv :: _ =>
          reduceHeadAppAux declName fuel boundVal boundEnv pendingArgs sideExprs nextId true true
        | _ =>
          if reduced then
            .ok (some {
              expr := core, env := env, remainingArgs := pendingArgs,
              sideExprs := sideExprs, nextLetId := nextId
            })
          else .ok none
      | .lam _ ty body _ =>
        match pendingArgs with
        | (argExpr, argEnv) :: restArgs =>
          let sideExprs' := if fromBVar then sideExprs else (ty, env) :: sideExprs
          reduceHeadAppAux declName fuel body (.bound nextId argExpr argEnv :: env) restArgs
            sideExprs' (nextId + 1) true fromBVar
        | [] =>
          if reduced then
            .ok (some {
              expr := core, env := env, remainingArgs := [],
              sideExprs := sideExprs, nextLetId := nextId
            })
          else .ok none
      | _ =>
        if reduced then
          .ok (some {
            expr := core, env := env, remainingArgs := pendingArgs,
            sideExprs := sideExprs, nextLetId := nextId
          })
        else .ok none

private def checkCostedExprAux (lookupTypeDef? lookupOpHelper? : Name → Option Lean.Expr)
    (propArgMask? : Name → Option (Bool × List Bool))
    (bucket : ExecPackageBucket) (declName : Name) :
    Nat → Bool → Bool → Bool → List LocalBinding → Nat → Lean.Expr → Except String Unit
  | 0, _, _, _, _, _, _ =>
    throw (formatName declName ++ ": CostedWith expression audit depth exceeded")
  | exprFuel + 1, allowBarePureHead, allowDirectInstPure, allowCostedOpHead, localEnv, nextLetId, e =>
    match e with
    | .bvar _ | .fvar _ | .mvar _ | .sort _ | .lit _ => .ok ()
    | .mdata _ inner =>
      checkCostedExprAux lookupTypeDef? lookupOpHelper? propArgMask? bucket declName
        exprFuel allowBarePureHead allowDirectInstPure allowCostedOpHead localEnv nextLetId inner
    | .proj _ _ s =>
      checkCostedExprAux lookupTypeDef? lookupOpHelper? propArgMask? bucket declName
        exprFuel false false false localEnv nextLetId s
    | .lam _ ty body _ => do
      checkCostedExprAux lookupTypeDef? lookupOpHelper? propArgMask? bucket declName
        exprFuel false false false localEnv nextLetId ty
      checkCostedExprAux lookupTypeDef? lookupOpHelper? propArgMask? bucket declName
        exprFuel false false false (.param :: localEnv) nextLetId body
    | .forallE _ ty body _ => do
      checkCostedExprAux lookupTypeDef? lookupOpHelper? propArgMask? bucket declName
        exprFuel false false false localEnv nextLetId ty
      checkCostedExprAux lookupTypeDef? lookupOpHelper? propArgMask? bucket declName
        exprFuel false false false (.param :: localEnv) nextLetId body
    | .letE _ ty val body _ => do
      checkCostedExprAux lookupTypeDef? lookupOpHelper? propArgMask? bucket declName
        exprFuel false false false localEnv nextLetId ty
      checkCostedExprAux lookupTypeDef? lookupOpHelper? propArgMask? bucket declName
        exprFuel false false false localEnv nextLetId val
      checkCostedExprAux lookupTypeDef? lookupOpHelper? propArgMask? bucket declName
        exprFuel false false false (.bound nextLetId val localEnv :: localEnv) (nextLetId + 1) body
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
      if isCostedOpName c && !allowCostedOpHead then
        throw (formatName declName ++
          ": forbidden bare or partially applied CostedWith.op/Costed.op reference")
    | .app fn arg => do
      let betaRes? ←
        if allowBarePureHead || allowDirectInstPure || allowCostedOpHead then
          pure none
        else
          reduceHeadAppAux declName 32 (.app fn arg) localEnv [] [] nextLetId false false
      match betaRes? with
      | some res =>
        for (se, seEnv) in res.sideExprs do
          checkCostedExprAux lookupTypeDef? lookupOpHelper? propArgMask? bucket declName
            exprFuel false false false seEnv res.nextLetId se
        for (ra, raEnv) in res.remainingArgs do
          checkCostedExprAux lookupTypeDef? lookupOpHelper? propArgMask? bucket declName
            exprFuel false false false raEnv res.nextLetId ra
        checkCostedExprAux lookupTypeDef? lookupOpHelper? propArgMask? bucket declName
          exprFuel false false false res.env res.nextLetId res.expr
      | none =>
        let (head, args) := appHeadAndArgs (.app fn arg)
        match head with
        | .const c _ =>
          if AcornArtifacts.nameEq c `Pure.mk then
            match args with
            | f :: _ =>
              unless functorIsSafeNonCosted lookupTypeDef? f do
                throw (formatName declName ++
                  ": forbidden Pure.mk targeting CostedWith or non-allowlisted functor")
            | [] =>
              throw (formatName declName ++ ": forbidden bare Pure.mk")
          else if AcornArtifacts.nameEq c `Pure.pure && bucket == .candidateExec then
            match args with
            | f :: _ =>
              unless functorIsSafeNonCosted lookupTypeDef? f do
                throw (formatName declName ++
                  ": forbidden Pure.pure targeting CostedWith or non-allowlisted functor in candidate module")
            | [] =>
              throw (formatName declName ++ ": forbidden bare Pure.pure in candidate module")
        | _ => pure ()
        let fnAllowCostedOp ←
          if allowCostedOpHead then
            pure true
          else
            match head with
            | .const c _ =>
              match costedOpValueArgIdx? c with
              | some valIdx =>
                if args.length == valIdx + 1 then
                  if let some siteArg := args[valIdx - 1]? then
                    checkCostedOpValue lookupTypeDef? lookupOpHelper? propArgMask?
                      declName localEnv nextLetId siteArg
                  checkCostedOpValue lookupTypeDef? lookupOpHelper? propArgMask?
                    declName localEnv nextLetId arg
                  pure true
                else
                  throw (formatName declName ++
                    ": forbidden partially applied CostedWith.op/Costed.op reference")
              | none => pure false
            | _ => pure false
        let headIsPureOrMk := match head with
          | .const c _ => AcornArtifacts.nameEq c `Pure.mk || AcornArtifacts.nameEq c `Pure.pure
          | _ => false
        let argIsDirectInstPure :=
          bucket != .candidateExec &&
          (match head with | .const c _ => AcornArtifacts.nameEq c `Pure.pure | _ => false) &&
          args.length == 2
        let fnAllowInst := allowDirectInstPure &&
          (match head with | .const c _ => isCostedInstPureName c | _ => false)
        checkCostedExprAux lookupTypeDef? lookupOpHelper? propArgMask? bucket declName
          exprFuel headIsPureOrMk fnAllowInst fnAllowCostedOp localEnv nextLetId fn
        checkCostedExprAux lookupTypeDef? lookupOpHelper? propArgMask? bucket declName
          exprFuel false argIsDirectInstPure false localEnv nextLetId arg

public def checkCostedExprClosedSubsetWithPropMask (lookupDef? : Name → Option Lean.Expr)
    (propArgMask? : Name → Option (Bool × List Bool))
    (bucket : ExecPackageBucket) (declName : Name) (e : Lean.Expr) : Except String Unit :=
  checkCostedExprAux lookupDef? lookupDef? propArgMask? bucket declName 2048 false false false [] 0 e

public def checkCostedExprClosedSubset (lookupDef? : Name → Option Lean.Expr)
    (bucket : ExecPackageBucket) (declName : Name) (e : Lean.Expr) : Except String Unit :=
  checkCostedExprClosedSubsetWithPropMask lookupDef? (fun _ => none) bucket declName e

private def isPropDeclType (env : Environment) (ty : Lean.Expr) : IO Bool := do
  try
    let (res, _) ← (Meta.MetaM.run' (Meta.isProp ty)).toIO
      { fileName := "", fileMap := default } { env }
    return res
  catch _ =>
    return false

private def computePropArgMask (env : Environment) (c : Name) : IO (Bool × List Bool) := do
  match env.find? c with
  | none => return (false, [])
  | some (.thmInfo _) => return (true, [])
  | some info =>
    let act : Meta.MetaM (Bool × List Bool) :=
      Meta.forallTelescope info.type fun xs body => do
        let retProp ← Meta.isProp body
        if retProp then
          return (true, [])
        let mut mask : Array Bool := Array.mkEmpty xs.size
        for x in xs do
          let ty ← Meta.inferType x
          let erased ← Meta.isProp ty <||> Meta.isTypeFormerType ty
          mask := mask.push erased
        return (false, mask.toList)
    try
      let (res, _) ← (Meta.MetaM.run' act).toIO
        { fileName := "", fileMap := default } { env }
      return res
    catch _ =>
      return (false, [])

private def collectExprConstsAux (lookupOpHelper? : Name → Option Lean.Expr) :
    Nat → Nat → NameSet → Lean.Expr → NameSet
  | _, 0, acc, _ => acc
  | unfoldDepth, walkFuel + 1, acc, e =>
    match e with
    | .const c _ =>
      if acc.contains c then acc
      else
        let acc1 := acc.insert c
        if unfoldDepth == 0 then acc1
        else
          match lookupOpHelper? c with
          | some body => collectExprConstsAux lookupOpHelper? (unfoldDepth - 1) walkFuel acc1 body
          | none => acc1
    | .app fn arg =>
      let acc1 := collectExprConstsAux lookupOpHelper? unfoldDepth walkFuel acc fn
      collectExprConstsAux lookupOpHelper? unfoldDepth walkFuel acc1 arg
    | .lam _ _ body _ => collectExprConstsAux lookupOpHelper? unfoldDepth walkFuel acc body
    | .letE _ _ val body _ =>
      let acc1 := collectExprConstsAux lookupOpHelper? unfoldDepth walkFuel acc val
      collectExprConstsAux lookupOpHelper? unfoldDepth walkFuel acc1 body
    | .mdata _ inner => collectExprConstsAux lookupOpHelper? unfoldDepth walkFuel acc inner
    | .proj _ _ s => collectExprConstsAux lookupOpHelper? unfoldDepth walkFuel acc s
    | _ => acc

private def buildPropArgMaskMap (env : Environment) (lookupOpHelper? : Name → Option Lean.Expr)
    (e : Lean.Expr) : IO (NameMap (Bool × List Bool)) := do
  let consts := collectExprConstsAux lookupOpHelper? 8 512 {} e
  let mut masks : NameMap (Bool × List Bool) := {}
  for c in consts do
    let m ← computePropArgMask env c
    masks := masks.insert c m
  return masks

private def auditCostedOneDecl (lookupTypeDef? lookupOpHelper? : Name → Option Lean.Expr)
    (env : Environment) (bucket : ExecPackageBucket) (name : Name)
    (ty val : Lean.Expr) : IO Unit := do
  match checkCostedExprAux lookupTypeDef? lookupOpHelper? (fun _ => none)
      bucket name 2048 false false false [] 0 val with
  | .ok () => return ()
  | .error _ =>
    if ← isPropDeclType env ty then
      return ()
    let masks ← buildPropArgMaskMap env lookupOpHelper? val
    IO.ofExcept (checkCostedExprAux lookupTypeDef? lookupOpHelper? masks.find?
      bucket name 2048 false false false [] 0 val)

private def auditCostedOneModule (lookupTypeDef? lookupOpHelper? : Name → Option Lean.Expr)
    (env : Environment) (mod : Name) (bucket : ExecPackageBucket) : IO Nat := do
  if AcornArtifacts.nameEq mod `AcornContracts.Cost then return 0
  let some modIdx := env.getModuleIdx? mod
    | throw (IO.userError s!"runtime resource: missing module index for {mod}")
  let some mdata := env.header.moduleData[modIdx.toNat]?
    | throw (IO.userError s!"runtime resource: missing module data for {mod}")
  let mut auditedDecls := 0
  for info in mdata.constants do
    match info with
    | .defnInfo dinfo =>
      auditedDecls := auditedDecls + 1
      auditCostedOneDecl lookupTypeDef? lookupOpHelper? env bucket dinfo.name dinfo.type dinfo.value
    | .opaqueInfo oinfo =>
      auditedDecls := auditedDecls + 1
      auditCostedOneDecl lookupTypeDef? lookupOpHelper? env bucket oinfo.name oinfo.type oinfo.value
    | _ => continue
  return auditedDecls

public def auditCostedClosedSubset (env : Environment)
    (loadedModuleBuckets : Array (Name × ExecPackageBucket)) : IO Nat := do
  let lookupTypeDef? : Name → Option Lean.Expr := fun n =>
    match env.find? n with
    | some (.defnInfo di) => some di.value
    | _ => none
  let lookupOpHelper? : Name → Option Lean.Expr := fun n =>
    match env.getModuleIdxFor? n with
    | some modIdx =>
      match env.header.moduleNames[modIdx.toNat]? with
      | some mod =>
        match AcornModuleInventory.rootModuleTier? mod with
        | some tier =>
          if tier.isExecuting then
            match env.find? n with
            | some (.defnInfo di) => some di.value
            | _ => none
          else none
        | none => none
      | none => none
    | none => none
  if loadedModuleBuckets.size ≤ 1 then
    let mut total := 0
    for (mod, bucket) in loadedModuleBuckets do
      total := total + (← auditCostedOneModule lookupTypeDef? lookupOpHelper? env mod bucket)
    return total
  let workers := min 8 loadedModuleBuckets.size
  let mut tasks : Array (Task (Except IO.Error (Except (Nat × IO.Error) Nat))) := #[]
  for w in [:workers] do
    tasks := tasks.push <| ← IO.asTask do
      let mut sum := 0
      let mut i := w
      while i < loadedModuleBuckets.size do
        if h : i < loadedModuleBuckets.size then
          let (mod, bucket) := loadedModuleBuckets[i]
          try
            let n ← auditCostedOneModule lookupTypeDef? lookupOpHelper? env mod bucket
            sum := sum + n
          catch err =>
            return .error (i, err)
        i := i + workers
      return .ok sum
  let mut total := 0
  let mut bestErr? : Option (Nat × IO.Error) := none
  for task in tasks do
    match task.get with
    | .error err =>
      if bestErr?.isNone then bestErr? := some (loadedModuleBuckets.size, err)
    | .ok (.error (idx, err)) =>
      match bestErr? with
      | none => bestErr? := some (idx, err)
      | some (bestIdx, _) =>
        if idx < bestIdx then bestErr? := some (idx, err)
    | .ok (.ok n) => total := total + n
  if let some (_, err) := bestErr? then
    throw err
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
  else if AcornArtifacts.nameEq n `Test.MyList then
    some (.lam `α type0 (.app (.const `List []) (.bvar 0)) .default)
  else if AcornArtifacts.nameEq n `Test.MyArr then
    some (.lam `α type0 (.app (.const `Array []) (.bvar 0)) .default)
  else if AcornArtifacts.nameEq n `Test.HelperGetD then
    some (.lam `xs (.app (.const `List []) (.const `Nat []))
      (.lam `i (.const `Nat [])
        (.app (.app (.app (.const `List.getD []) (.bvar 1)) (.bvar 0)) (.lit (.natVal 0)))
        .default) .default)
  else if AcornArtifacts.nameEq n `Test.HelperHop1 then
    some (.lam `xs (.app (.const `List []) (.const `Nat []))
      (.app (.app (.const `Test.HelperGetD []) (.bvar 0)) (.lit (.natVal 0))) .default)
  else if AcornArtifacts.nameEq n `Test.HelperFirstLegal then
    some (.lam `m (.const `Test.Mask [])
      (.app (.const `Acorn.Poly.ActionMask.firstLegal []) (.bvar 0)) .default)
  else if AcornArtifacts.nameEq n `Test.HelperListGetElem? then
    some (.lam `xs (.app (.const `List []) (.const `Nat []))
      (.app (.app (.const `GetElem?.getElem? []) (.app (.const `List []) (.const `Nat [])))
        (.bvar 0)) .default)
  else if AcornArtifacts.nameEq n `Test.HelperScalar then
    some (.lam `x (.const `Acorn.Binary32 [])
      (.app (.app (.const `Acorn.Binary32.add [])
        (.app (.const `Acorn.Portable.tanh []) (.bvar 0)))
        (.app (.const `Acorn.PortableTrig.sin []) (.bvar 0))) .default)
  else if AcornArtifacts.nameEq n `Test.HelperRecSafe then
    some (.lam `n (.const `Nat []) (.app (.const `Test.HelperRecSafe []) (.bvar 0)) .default)
  else if AcornArtifacts.nameEq n `Test.HelperRecBad then
    some (.lam `xs (.app (.const `List []) (.const `Nat []))
      (.app (.app (.const `Test.HelperRecBad []) (.bvar 0))
        (.app (.const `List.length []) (.bvar 0))) .default)
  else if AcornArtifacts.nameEq n `Test.HelperMutA then
    some (.app (.const `Test.HelperMutB []) (.bvar 0))
  else if AcornArtifacts.nameEq n `Test.HelperMutB then
    some (.app (.const `Test.HelperMutA []) (.bvar 0))
  else none

public def syntheticCostedPropMask (n : Name) : Option (Bool × List Bool) :=
  if AcornArtifacts.nameEq n `Subtype.mk then some (false, [false, false, false, true])
  else if AcornArtifacts.nameEq n `Test.PropThm then some (true, [])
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

public theorem selfCheck_costed_op_closedSubset :
    let mkOpWith (val : Lean.Expr) : Lean.Expr :=
      .app (.app (.app (.app (.const `Acorn.CostedWith.op []) (.const `Acorn.Site []))
        (.const `Nat [])) (.const `Acorn.Site.read [])) val
    let mkOp (val : Lean.Expr) : Lean.Expr :=
      .app (.app (.app (.const `Acorn.Costed.op []) (.const `Nat []))
        (.const `Acorn.Site.read [])) val
    let mkCall (c : Name) : Lean.Expr := .app (.const c []) (.bvar 0)
    let eGetElem?List :=
      .app (.app (.const `GetElem?.getElem? []) (.app (.const `List []) (.const `Nat []))) (.bvar 0)
    let eGetElemList :=
      .app (.app (.const `GetElem.getElem []) (.app (.const `List []) (.const `Nat []))) (.bvar 0)
    let eGetElemAliasList :=
      .app (.app (.const `GetElem?.getElem? []) (.app (.const `Test.MyList []) (.const `Nat [])))
        (.bvar 0)
    let eGetElemPoly :=
      .app (.app (.const `GetElem.getElem []) (.bvar 0)) (.bvar 1)
    let eGetElemArray :=
      .app (.app (.const `GetElem.getElem []) (.app (.const `Array []) (.const `Nat []))) (.bvar 0)
    let eGetElemArrayOfList :=
      .app (.app (.const `GetElem?.getElem? [])
        (.app (.const `Array []) (.app (.const `List []) (.const `Nat [])))) (.bvar 0)
    let eGetElemVector :=
      .app (.app (.const `GetElem.getElem [])
        (.app (.app (.const `Vector []) (.const `Nat [])) (.lit (.natVal 4)))) (.bvar 0)
    let eGetElemByteArray :=
      .app (.app (.const `GetElem.getElem []) (.const `ByteArray [])) (.bvar 0)
    let eGetElemAliasArr :=
      .app (.app (.const `GetElem?.getElem? []) (.app (.const `Test.MyArr []) (.const `Nat [])))
        (.bvar 0)
    let eGetElemArrayBadIdx :=
      .app (.app (.app (.const `GetElem.getElem []) (.app (.const `Array []) (.const `Nat [])))
        (.bvar 0)) (.app (.const `List.length []) (.bvar 1))
    let eScalarDirect :=
      .app (.app (.const `Acorn.Binary32.add [])
        (.app (.const `Acorn.Portable.tanh []) (.bvar 0)))
        (.app (.const `Acorn.PortableTrig.sin []) (.bvar 0))
    let eLetBad :=
      .letE `v (.const `Nat []) (.app (.const `List.length []) (.bvar 0))
        (mkOpWith (.bvar 0)) false
    let eBetaBad :=
      .app (.lam `v (.const `Nat []) (mkOpWith (.bvar 0)) .default)
        (.app (.const `List.map []) (.bvar 0))
    let ePartialOpWith :=
      .app (.app (.app (.const `Acorn.CostedWith.op []) (.const `Acorn.Site []))
        (.const `Nat [])) (.const `Acorn.Site.read [])
    let ePartialOp :=
      .app (.app (.const `Acorn.Costed.op []) (.const `Nat [])) (.const `Acorn.Site.read [])
    let eBareOpWith := Lean.Expr.const `Acorn.CostedWith.op []
    let eBadSite :=
      .app (.app (.app (.app (.const `Acorn.CostedWith.op []) (.const `Acorn.Site []))
        (.const `Nat [])) (.app (.const `List.length []) (.bvar 0))) (.lit (.natVal 0))
    (checkCostedExprClosedSubset syntheticCostedLookup .primitivesExec `Test.op1 (mkOpWith (mkCall `List.getElem?))).isOk = false ∧
    (checkCostedExprClosedSubset syntheticCostedLookup .primitivesExec `Test.op2 (mkOpWith (mkCall `List.getElem))).isOk = false ∧
    (checkCostedExprClosedSubset syntheticCostedLookup .primitivesExec `Test.op3 (mkOpWith (mkCall `List.getD))).isOk = false ∧
    (checkCostedExprClosedSubset syntheticCostedLookup .primitivesExec `Test.op4 (mkOpWith (mkCall `List.drop))).isOk = false ∧
    (checkCostedExprClosedSubset syntheticCostedLookup .primitivesExec `Test.op5 (mkOpWith (mkCall `List.take))).isOk = false ∧
    (checkCostedExprClosedSubset syntheticCostedLookup .primitivesExec `Test.op6 (mkOpWith (mkCall `List.length))).isOk = false ∧
    (checkCostedExprClosedSubset syntheticCostedLookup .primitivesExec `Test.op7 (mkOpWith (mkCall `List.foldl))).isOk = false ∧
    (checkCostedExprClosedSubset syntheticCostedLookup .primitivesExec `Test.op8 (mkOpWith (mkCall `List.foldr))).isOk = false ∧
    (checkCostedExprClosedSubset syntheticCostedLookup .primitivesExec `Test.op9 (mkOpWith (mkCall `List.map))).isOk = false ∧
    (checkCostedExprClosedSubset syntheticCostedLookup .primitivesExec `Test.op10 (mkOpWith (mkCall `List.find?))).isOk = false ∧
    (checkCostedExprClosedSubset syntheticCostedLookup .primitivesExec `Test.op11 (mkOpWith (mkCall `List.findIdx?))).isOk = false ∧
    (checkCostedExprClosedSubset syntheticCostedLookup .primitivesExec `Test.op12 (mkOpWith (mkCall `Array.foldl))).isOk = false ∧
    (checkCostedExprClosedSubset syntheticCostedLookup .primitivesExec `Test.op13 (mkOpWith (mkCall `Array.map))).isOk = false ∧
    (checkCostedExprClosedSubset syntheticCostedLookup .primitivesExec `Test.op14 (mkOpWith (mkCall `Acorn.Poly.ActionMask.firstLegal))).isOk = false ∧
    (checkCostedExprClosedSubset syntheticCostedLookup .primitivesExec `Test.op15 (mkOpWith (mkCall `List.instGetElemNatLtLength))).isOk = false ∧
    (checkCostedExprClosedSubset syntheticCostedLookup .primitivesExec `Test.op16 (mkOpWith (mkCall `List.instGetElem?NatLtLength))).isOk = false ∧
    (checkCostedExprClosedSubset syntheticCostedLookup .primitivesExec `Test.op17 (mkOpWith eGetElem?List)).isOk = false ∧
    (checkCostedExprClosedSubset syntheticCostedLookup .primitivesExec `Test.op18 (mkOpWith eGetElemList)).isOk = false ∧
    (checkCostedExprClosedSubset syntheticCostedLookup .primitivesExec `Test.op19 (mkOpWith eGetElemAliasList)).isOk = false ∧
    (checkCostedExprClosedSubset syntheticCostedLookup .primitivesExec `Test.op20 (mkOpWith eGetElemPoly)).isOk = false ∧
    (checkCostedExprClosedSubset syntheticCostedLookup .primitivesExec `Test.op21 (mkOpWith eGetElemArrayBadIdx)).isOk = false ∧
    (checkCostedExprClosedSubset syntheticCostedLookup .baselineExec `Test.op22 (mkOp (mkCall `List.length))).isOk = false ∧
    (checkCostedExprClosedSubset syntheticCostedLookup .baselineExec `Test.op23 (mkOp (mkCall `Test.HelperGetD))).isOk = false ∧
    (checkCostedExprClosedSubset syntheticCostedLookup .primitivesExec `Test.op24 (mkOpWith (mkCall `Test.HelperGetD))).isOk = false ∧
    (checkCostedExprClosedSubset syntheticCostedLookup .primitivesExec `Test.op25 (mkOpWith (mkCall `Test.HelperHop1))).isOk = false ∧
    (checkCostedExprClosedSubset syntheticCostedLookup .primitivesExec `Test.op26 (mkOpWith (mkCall `Test.HelperFirstLegal))).isOk = false ∧
    (checkCostedExprClosedSubset syntheticCostedLookup .primitivesExec `Test.op27 (mkOpWith (mkCall `Test.HelperListGetElem?))).isOk = false ∧
    (checkCostedExprClosedSubset syntheticCostedLookup .primitivesExec `Test.op28 eLetBad).isOk = false ∧
    (checkCostedExprClosedSubset syntheticCostedLookup .primitivesExec `Test.op29 eBetaBad).isOk = false ∧
    (checkCostedExprClosedSubset syntheticCostedLookup .primitivesExec `Test.op30 ePartialOpWith).isOk = false ∧
    (checkCostedExprClosedSubset syntheticCostedLookup .baselineExec `Test.op31 ePartialOp).isOk = false ∧
    (checkCostedExprClosedSubset syntheticCostedLookup .primitivesExec `Test.op32 eBareOpWith).isOk = false ∧
    (checkCostedExprClosedSubset syntheticCostedLookup .primitivesExec `Test.op33 eBadSite).isOk = false ∧
    (checkCostedExprClosedSubset syntheticCostedLookup .primitivesExec `Test.op34 (mkOpWith (mkCall `Test.HelperRecBad))).isOk = false ∧
    (checkCostedExprClosedSubset syntheticCostedLookup .primitivesExec `Test.op35 (mkOpWith (mkCall `Test.HelperRecSafe))).isOk = true ∧
    (checkCostedExprClosedSubset syntheticCostedLookup .primitivesExec `Test.op36 (mkOpWith (mkCall `Test.HelperMutA))).isOk = true ∧
    (checkCostedExprClosedSubset syntheticCostedLookup .primitivesExec `Test.op37 (mkOpWith eScalarDirect)).isOk = true ∧
    (checkCostedExprClosedSubset syntheticCostedLookup .baselineExec `Test.op38 (mkOp eScalarDirect)).isOk = true ∧
    (checkCostedExprClosedSubset syntheticCostedLookup .primitivesExec `Test.op39 (mkOpWith (mkCall `Test.HelperScalar))).isOk = true ∧
    (checkCostedExprClosedSubset syntheticCostedLookup .primitivesExec `Test.op40 (mkOpWith eGetElemArray)).isOk = true ∧
    (checkCostedExprClosedSubset syntheticCostedLookup .primitivesExec `Test.op41 (mkOpWith eGetElemArrayOfList)).isOk = true ∧
    (checkCostedExprClosedSubset syntheticCostedLookup .primitivesExec `Test.op42 (mkOpWith eGetElemVector)).isOk = true ∧
    (checkCostedExprClosedSubset syntheticCostedLookup .primitivesExec `Test.op43 (mkOpWith eGetElemByteArray)).isOk = true ∧
    (checkCostedExprClosedSubset syntheticCostedLookup .primitivesExec `Test.op44 (mkOpWith eGetElemAliasArr)).isOk = true ∧
    let eSubtypeProofFold :=
      .app (.app (.app (.app (.const `Subtype.mk []) (.const `Nat [])) (.bvar 0))
        (.lit (.natVal 1))) (.app (.const `List.foldl []) (.bvar 1))
    let eSubtypeValFold :=
      .app (.app (.app (.app (.const `Subtype.mk []) (.const `Nat [])) (.bvar 0))
        (.app (.const `List.foldl []) (.bvar 1))) (.bvar 2)
    let ePropThmFold :=
      .app (.const `Test.PropThm []) (.app (.const `List.foldl []) (.bvar 0))
    (checkCostedExprClosedSubsetWithPropMask syntheticCostedLookup syntheticCostedPropMask .primitivesExec `Test.op45 (mkOpWith eSubtypeProofFold)).isOk = true ∧
    (checkCostedExprClosedSubsetWithPropMask syntheticCostedLookup syntheticCostedPropMask .primitivesExec `Test.op46 (mkOpWith eSubtypeValFold)).isOk = false ∧
    (checkCostedExprClosedSubsetWithPropMask syntheticCostedLookup syntheticCostedPropMask .primitivesExec `Test.op47 (mkOpWith ePropThmFold)).isOk = true ∧
    let eMultiArgBetaBad :=
      .app (.app
        (.lam `s (.const `Acorn.Site [])
          (.lam `v (.const `Nat [])
            (.app (.app (.app (.app (.const `Acorn.CostedWith.op []) (.const `Acorn.Site []))
              (.const `Nat [])) (.bvar 1)) (.bvar 0))
            .default)
          .default)
        (.const `Acorn.Site.read []))
        (.app (.const `List.length []) (.bvar 0))
    let eMultiArgBetaOk :=
      .app (.app
        (.lam `s (.const `Acorn.Site [])
          (.lam `v (.const `Acorn.Binary32 [])
            (.app (.app (.app (.app (.const `Acorn.CostedWith.op []) (.const `Acorn.Site []))
              (.const `Acorn.Binary32 [])) (.bvar 1)) (.bvar 0))
            .default)
          .default)
        (.const `Acorn.Site.read []))
        eScalarDirect
    let eLetEta1Bad :=
      .letE `f (.const `Test.Fn [])
        (.lam `v (.const `Nat []) (mkOpWith (.bvar 0)) .default)
        (.app (.bvar 0) (.app (.const `List.length []) (.bvar 1))) false
    let eLetEta2Bad :=
      .letE `f (.const `Test.Fn [])
        (.lam `s (.const `Acorn.Site [])
          (.lam `v (.const `Nat [])
            (.app (.app (.app (.app (.const `Acorn.CostedWith.op []) (.const `Acorn.Site []))
              (.const `Nat [])) (.bvar 1)) (.bvar 0))
            .default)
          .default)
        (.letE `y (.const `Nat []) (.app (.const `List.length []) (.bvar 1))
          (.app (.app (.bvar 1) (.const `Acorn.Site.read [])) (.bvar 0)) false) false
    let eLetCurriedEtaBad :=
      .letE `f (.const `Test.Fn [])
        (.lam `s (.const `Acorn.Site [])
          (.lam `v (.const `Nat [])
            (.app (.app (.app (.app (.const `Acorn.CostedWith.op []) (.const `Acorn.Site []))
              (.const `Nat [])) (.bvar 1)) (.bvar 0))
            .default)
          .default)
        (.letE `g (.const `Test.Fn []) (.app (.bvar 0) (.const `Acorn.Site.read []))
          (.app (.bvar 0) (.app (.const `List.length []) (.bvar 2))) false) false
    let eLetEta2Ok :=
      .letE `f (.const `Test.Fn [])
        (.lam `s (.const `Acorn.Site [])
          (.lam `v (.const `Acorn.Binary32 [])
            (.app (.app (.app (.app (.const `Acorn.CostedWith.op []) (.const `Acorn.Site []))
              (.const `Acorn.Binary32 [])) (.bvar 1)) (.bvar 0))
            .default)
          .default)
        (.app (.app (.bvar 0) (.const `Acorn.Site.read [])) eScalarDirect) false
    (checkCostedExprClosedSubset syntheticCostedLookup .primitivesExec `Test.op48 eMultiArgBetaBad).isOk = false ∧
    (checkCostedExprClosedSubset syntheticCostedLookup .primitivesExec `Test.op49 eMultiArgBetaOk).isOk = true ∧
    (checkCostedExprClosedSubset syntheticCostedLookup .primitivesExec `Test.op50 eLetEta1Bad).isOk = false ∧
    (checkCostedExprClosedSubset syntheticCostedLookup .primitivesExec `Test.op51 eLetEta2Bad).isOk = false ∧
    (checkCostedExprClosedSubset syntheticCostedLookup .primitivesExec `Test.op52 eLetCurriedEtaBad).isOk = false ∧
    (checkCostedExprClosedSubset syntheticCostedLookup .primitivesExec `Test.op53 eLetEta2Ok).isOk = true ∧
    (checkCostedExprClosedSubset syntheticCostedLookup .primitivesExec `Test.op54 (mkOpWith (mkCall `Vector.foldl))).isOk = false ∧
    (checkCostedExprClosedSubset syntheticCostedLookup .primitivesExec `Test.op55 (mkOpWith (mkCall `Vector.foldlM))).isOk = false ∧
    (checkCostedExprClosedSubset syntheticCostedLookup .primitivesExec `Test.op56 (mkOpWith (mkCall `Vector.foldr))).isOk = false ∧
    (checkCostedExprClosedSubset syntheticCostedLookup .primitivesExec `Test.op57 (mkOpWith (mkCall `Vector.foldrM))).isOk = false ∧
    (checkCostedExprClosedSubset syntheticCostedLookup .primitivesExec `Test.op58 (mkOpWith (mkCall `Vector.map))).isOk = false ∧
    (checkCostedExprClosedSubset syntheticCostedLookup .primitivesExec `Test.op59 (mkOpWith (mkCall `Vector.mapM))).isOk = false ∧
    (checkCostedExprClosedSubset syntheticCostedLookup .primitivesExec `Test.op60 (mkOpWith (mkCall `Vector.find?))).isOk = false ∧
    (checkCostedExprClosedSubset syntheticCostedLookup .primitivesExec `Test.op61 (mkOpWith (mkCall `Vector.findIdx?))).isOk = false ∧
    (checkCostedExprClosedSubset syntheticCostedLookup .primitivesExec `Test.op62 (mkOpWith (mkCall `Array.find?))).isOk = false ∧
    (checkCostedExprClosedSubset syntheticCostedLookup .primitivesExec `Test.op63 (mkOpWith (mkCall `Array.findIdx?))).isOk = false := by
  decide

end AcornNativeRuntimeResources
