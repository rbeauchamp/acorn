module

public import Lean.Environment
public import AcornTools.Artifacts
public import AcornTools.Native.RuntimeResources.Metrics
public import AcornTools.Native.RuntimeResources.CostedAllowlist

@[expose] public section

namespace AcornNativeRuntimeResources
open Lean

inductive LocalBinding where
  | param (ty : Lean.Expr)
  | bound (id : Nat) (ty : Lean.Expr) (val : Lean.Expr) (env : List LocalBinding)

def localBindingType? (env : List LocalBinding) (idx : Nat) : Option Lean.Expr :=
  match env.drop idx with
  | .param ty :: _ => some ty
  | .bound _ ty _ _ :: _ => some ty
  | [] => none

structure OpCheckState where
  checkedDefs : List (Name × Nat) := []
  checkedLets : List Nat := []
  nextLetId : Nat := 0

inductive ArgRole where
  | erased
  | costed
  | polyParams (typeArgIdxs : List Nat)
  | value
  deriving BEq, Repr

structure DeclArgSpec where
  retIsProp : Bool
  retIsPropType : Bool
  retReturnsCosted : Bool
  paramRoles : List ArgRole

def argSpecFromPropMask (propArgMask? : Name → Option (Bool × List Bool))
    (c : Name) : Option DeclArgSpec :=
  match propArgMask? c with
  | none => none
  | some (retIsProp, mask) =>
    some {
      retIsProp := retIsProp
      retIsPropType := false
      retReturnsCosted := false
      paramRoles := mask.map fun b => if b then ArgRole.erased else ArgRole.value
    }

def erasedCastArgSpec? (c : Name) : Option DeclArgSpec :=
  if AcornArtifacts.nameEq c `Eq.rec || AcornArtifacts.nameEq c `Eq.ndrec ||
      AcornArtifacts.nameEq c `Eq.drec || AcornArtifacts.nameEq c `Eq.ndrec_symm ||
      AcornArtifacts.nameEq c `HEq.rec || AcornArtifacts.nameEq c `HEq.ndrec then
    some ⟨false, false, false, [.erased, .erased, .erased, .polyParams [2], .erased, .erased]⟩
  else if AcornArtifacts.nameEq c `Eq.recOn || AcornArtifacts.nameEq c `Eq.ndrecOn ||
      AcornArtifacts.nameEq c `HEq.recOn then
    some ⟨false, false, false, [.erased, .erased, .erased, .erased, .erased, .polyParams [2]]⟩
  else if AcornArtifacts.nameEq c `cast then
    some ⟨false, false, false, [.erased, .erased, .erased, .polyParams [1]]⟩
  else none

def fallbackArgSpec (c : Name) : Option DeclArgSpec :=
  match erasedCastArgSpec? c with
  | some s => some s
  | none =>
  if AcornArtifacts.nameEq c `ite then
    some ⟨false, false, false, [.erased, .erased, .value, .polyParams [0], .polyParams [0]]⟩
  else if AcornArtifacts.nameEq c `dite then
    some ⟨false, false, false, [.erased, .erased, .value, .polyParams [0], .polyParams [0]]⟩
  else if AcornArtifacts.nameEq c `cond then
    some ⟨false, false, false, [.erased, .value, .polyParams [0], .polyParams [0]]⟩
  else if AcornArtifacts.nameEq c `Acorn.CostedWith.op then
    some ⟨false, false, true, [.erased, .erased, .value, .value]⟩
  else if AcornArtifacts.nameEq c `Acorn.Costed.op then
    some ⟨false, false, true, [.erased, .value, .value]⟩
  else if AcornArtifacts.nameEq c `Acorn.CostedWith.pure then
    some ⟨false, false, true, [.erased, .erased, .value]⟩
  else if AcornArtifacts.nameEq c `Acorn.Costed.pure then
    some ⟨false, false, true, [.erased, .value]⟩
  else if AcornArtifacts.nameEq c `Acorn.CostedWith.charge then
    some ⟨false, false, true, [.erased, .erased, .value, .costed]⟩
  else if AcornArtifacts.nameEq c `Acorn.Costed.charge then
    some ⟨false, false, true, [.erased, .value, .costed]⟩
  else if AcornArtifacts.nameEq c `Acorn.CostedWith.bind then
    some ⟨false, false, true, [.erased, .erased, .erased, .costed, .costed]⟩
  else if AcornArtifacts.nameEq c `Acorn.Costed.bind then
    some ⟨false, false, true, [.erased, .erased, .costed, .costed]⟩
  else if AcornArtifacts.nameEq c `Acorn.CostedWith.ite ||
      AcornArtifacts.nameEq c `Acorn.CostedWith.dite then
    some ⟨false, false, true, [.erased, .erased, .erased, .value, .costed, .costed]⟩
  else if AcornArtifacts.nameEq c `Acorn.Costed.ite ||
      AcornArtifacts.nameEq c `Acorn.Costed.dite then
    some ⟨false, false, true, [.erased, .erased, .value, .costed, .costed]⟩
  else if AcornArtifacts.nameEq c `Acorn.CostedWith.replicate then
    some ⟨false, false, true, [.erased, .erased, .erased, .value, .value]⟩
  else if AcornArtifacts.nameEq c `Nat.casesOn || AcornArtifacts.nameEq c `Bool.casesOn then
    some ⟨false, false, false, [.erased, .value, .polyParams [0], .polyParams [0]]⟩
  else if AcornArtifacts.nameEq c `Option.casesOn || AcornArtifacts.nameEq c `List.casesOn then
    some ⟨false, false, false, [.erased, .erased, .value, .polyParams [1], .polyParams [1]]⟩
  else if AcornArtifacts.nameEq c `Prod.casesOn then
    some ⟨false, false, false, [.erased, .erased, .erased, .value, .polyParams [2]]⟩
  else if AcornArtifacts.nameEq c `Unit.casesOn || AcornArtifacts.nameEq c `PUnit.casesOn then
    some ⟨false, false, false, [.erased, .value, .polyParams [0]]⟩
  else if AcornArtifacts.nameEq c `Prod.mk then
    some ⟨false, false, false, [.erased, .erased, .polyParams [0], .polyParams [1]]⟩
  else if AcornArtifacts.nameEq c `Option.some then
    some ⟨false, false, false, [.erased, .polyParams [0]]⟩
  else if AcornArtifacts.nameEq c `Pure.pure then
    some ⟨false, false, false, [.erased, .value, .erased, .value]⟩
  else if AcornArtifacts.nameEq c `Pure.mk then
    some ⟨false, false, false, [.erased, .value]⟩
  else none

def isAllowedSyntheticExternal (c : Name) : Bool :=
  if isKernelRecursionEliminator c || isEmptyListOnlyArrayCtor c || isGetElemOpName c ||
      isCostedValName c || isCostedMkName c || isCostedInstPureName c || isCostedElimName c then
    false
  else if isAllowedO1ExternalOp c then
    true
  else
    match c with
    | .str .anonymous s =>
      s == "Nat" || s == "Bool" || s == "Unit" || s == "PUnit" || s == "List" ||
      s == "Array" || s == "Vector" || s == "ByteArray" || s == "Option" || s == "Prod" ||
      s == "Subtype" || s == "True" || s == "False" || s == "Eq" || s == "HEq" ||
      s == "And" || s == "Or" || s == "Not" || s == "Ne" || s == "Exists" || s == "Iff" ||
      s == "Except" || s == "Id" || s == "StateT"
    | .str (.str .anonymous r) s =>
      match r with
      | "Nat" => s == "zero" || s == "succ" || s == "casesOn"
      | "Bool" => s == "true" || s == "false" || s == "casesOn"
      | "Unit" | "PUnit" => s == "unit" || s == "casesOn"
      | "List" => s == "nil" || s == "cons" || s == "casesOn"
      | "Option" => s == "none" || s == "some" || s == "casesOn"
      | "Prod" => s == "mk" || s == "casesOn"
      | "Subtype" => s == "mk"
      | "True" | "False" | "Eq" | "HEq" | "And" | "Or" | "Not" | "Ne" |
        "Exists" | "Iff" | "Except" | "Id" | "StateT" => true
      | "Acorn" => s == "Site" || s == "Binary32"
      | "Test" =>
        s == "Fn" || s == "Mask" || s == "MyArr" || s == "MyList" || s == "MyCosted" ||
        s == "MyOpt" || s == "Wrap" || s == "WrapOpt" || s == "Custom" ||
        s == "PropThm" || s == "polyHelper"
      | _ => false
    | .str (.str (.str .anonymous "Acorn") mid) s =>
      (mid == "Site" && (s == "visit" || s == "read" || s == "compare")) ||
      (mid == "Binary32" && (s == "add" || s == "sub" || s == "mul" || s == "div")) ||
      (mid == "Portable" && s == "tanh") ||
      (mid == "PortableTrig" && s == "sin")
    | _ => false

def forallLeadArity : Lean.Expr → Nat
  | .mdata _ inner => forallLeadArity inner
  | .forallE _ _ body _ => 1 + forallLeadArity body
  | _ => 0

def nthForallDomain? : Nat → Lean.Expr → Option Lean.Expr
  | 0, .forallE _ dom _ _ => some dom
  | n + 1, .forallE _ _ body _ => nthForallDomain? n body
  | n, .mdata _ inner => nthForallDomain? n inner
  | _, _ => none

def isNonRecursiveRecAppWith
    (lookupRec? : Name → Option (Nat × Nat × Nat × Lean.Expr × List Nat))
    (c : Name) (args : List Lean.Expr) : Bool :=
  if !AcornArtifacts.nameEq c `List.rec then
    false
  else
    match lookupRec? c with
    | some (allLen, minorStart, numMinors, recTy, ruleFields) =>
      if allLen != 1 || args.length < minorStart + numMinors then false
      else
        (ruleFields.zipIdx).all fun (nfields, idx) =>
          match nthForallDomain? (minorStart + idx) recTy, args[minorStart + idx]? with
          | some minorTy, some minorArg =>
            let totalBinders := forallLeadArity minorTy
            if totalBinders < nfields then false
            else
              let numIH := totalBinders - nfields
              if numIH == 0 then true
              else
                match peelLeadingLams totalBinders minorArg with
                | some body =>
                  (List.range numIH).all fun j => !exprHasLooseBVar j body
                | none => false
          | _, _ => false
    | none => false

def isEnvNonRecursiveRecApp (env : Environment) (c : Name)
    (args : List Lean.Expr) : Bool :=
  let lookupRec? : Name → Option (Nat × Nat × Nat × Lean.Expr × List Nat) := fun n =>
    match env.find? n with
    | some (.recInfo rv) =>
      some (rv.all.length, rv.numParams + rv.numMotives, rv.numMinors, rv.type,
        rv.rules.map (·.nfields))
    | _ => none
  isNonRecursiveRecAppWith lookupRec? c args

def syntheticRecMotiveIdxs? (c : Name) : Option (List Nat) :=
  if AcornArtifacts.nameEq c `Nat.rec || AcornArtifacts.nameEq c `Nat.recOn ||
      AcornArtifacts.nameEq c `Nat.brecOn then
    some [0]
  else if AcornArtifacts.nameEq c `List.rec || AcornArtifacts.nameEq c `List.recOn ||
      AcornArtifacts.nameEq c `List.brecOn ||
      AcornArtifacts.nameEq c `WellFounded.fix || AcornArtifacts.nameEq c `WellFounded.Nat.fix then
    some [1]
  else if AcornArtifacts.nameEq c `WellFounded.fixF ||
      AcornArtifacts.nameEq c `Acc.rec || AcornArtifacts.nameEq c `Acc.ndrec ||
      AcornArtifacts.nameEq c `Acc.ndrecOn then
    some [2]
  else none

def envRecMotiveIdxs? (env : Environment) (c : Name) : Option (List Nat) :=
  if AcornArtifacts.nameEq c `WellFounded.fix || AcornArtifacts.nameEq c `WellFounded.Nat.fix then
    some [1]
  else if AcornArtifacts.nameEq c `WellFounded.fixF ||
      AcornArtifacts.nameEq c `Acc.ndrec || AcornArtifacts.nameEq c `Acc.ndrecOn then
    some [2]
  else
    match env.find? c with
    | some (.recInfo rv) =>
      if rv.numMotives > 0 then
        some ((List.range rv.numMotives).map (rv.numParams + ·))
      else none
    | _ =>
      if Lean.isRecOnRecursor env c || Lean.isBRecOnRecursor env c then
        match c with
        | .str p seg =>
          let recSeg :=
            if seg == "recOn" || seg == "brecOn" then "rec"
            else if seg.startsWith "recOn_" then "rec" ++ String.ofList (seg.toList.drop 5)
            else if seg.startsWith "brecOn_" then "rec" ++ String.ofList (seg.toList.drop 6)
            else ""
          if recSeg.isEmpty then none
          else
            match env.find? (.str p recSeg) with
            | some (.recInfo rv) =>
              if rv.numMotives > 0 then
                some ((List.range rv.numMotives).map (rv.numParams + ·))
              else none
            | _ => none
        | _ => none
      else
        none

def isAllowedEnvExternal (env : Environment) (c : Name) : Bool :=
  if isEnvKernelRecursionEliminator env c || isEmptyListOnlyArrayCtor c || isGetElemOpName c ||
      isCostedValName c || isCostedMkName c || isCostedInstPureName c || isCostedElimName c then
    false
  else if isAllowedO1ExternalOp c then
    true
  else if Lean.isCasesOnRecursor env c || Lean.isNoConfusion env c || isEnvTagOp env c then
    true
  else if env.isProjectionFn c then
    true
  else
    match env.find? c with
    | some (.inductInfo _) => true
    | some (.ctorInfo _) => true
    | some (.thmInfo _) => true
    | some (.recInfo _) => !isEnvKernelRecursionEliminator env c
    | _ => Lean.isRecOnRecursor env c && !isEnvKernelRecursionEliminator env c

def isErasedTypeTermAux (argSpec? : Name → Option DeclArgSpec) :
    Nat → Lean.Expr → Bool
  | 0, _ => false
  | fuel + 1, e =>
    match e with
    | .mdata _ inner => isErasedTypeTermAux argSpec? fuel inner
    | .sort _ => true
    | .forallE _ _ body _ => isErasedTypeTermAux argSpec? fuel body
    | other =>
      let (head, args) := appHeadAndArgs other
      match head with
      | .lam _ _ _ _ =>
        if args.isEmpty then false
        else isErasedTypeTermAux argSpec? fuel (peelMaxLams args.length head).2
      | .const c _ =>
        if AcornArtifacts.nameEq c `Eq || AcornArtifacts.nameEq c `HEq ||
            AcornArtifacts.nameEq c `And || AcornArtifacts.nameEq c `Or ||
            AcornArtifacts.nameEq c `Not || AcornArtifacts.nameEq c `Ne ||
            AcornArtifacts.nameEq c `True || AcornArtifacts.nameEq c `False ||
            AcornArtifacts.nameEq c `Exists || AcornArtifacts.nameEq c `Iff then
          true
        else
          match argSpec? c with
          | some spec => spec.retIsPropType
          | none => false
      | _ => false

def isErasedTypeTerm (argSpec? : Name → Option DeclArgSpec) (e : Lean.Expr) : Bool :=
  isErasedTypeTermAux argSpec? 16 e

def forallReturnType : Lean.Expr → Lean.Expr
  | .mdata _ inner => forallReturnType inner
  | .forallE _ _ body _ => forallReturnType body
  | other => other

def resolveArgRole (typeReturnsCostedFn : Lean.Expr → Bool)
    (roles : List ArgRole) (args : List Lean.Expr) (idx : Nat) : ArgRole :=
  match roles[idx]? with
  | some .erased => .erased
  | some .costed => .costed
  | some (.polyParams js) =>
    if js.any fun j =>
        match args[j]? with
        | some t => typeReturnsCostedFn t
        | none => false then
      .costed
    else
      .value
  | some .value => .value
  | none => .value

def typeUsesBVarAux (lookupTypeDef? : Name → Option Lean.Expr)
    (fuel : Nat) (visited : List Name) (idx : Nat) (e : Lean.Expr)
    (lookupInductInfo? : Name → Option InductLookup := fun _ => none)
    (lookupCtorArity? : Name → Option (Nat × Nat) := fun _ => none) : Bool :=
  match fuel with
  | 0 => false
  | fuel + 1 =>
    match stripMData e with
    | .bvar i => i == idx
    | .forallE _ _ body _ =>
      typeUsesBVarAux lookupTypeDef? fuel visited (idx + 1) body lookupInductInfo? lookupCtorArity?
    | .lam _ _ body _ =>
      typeUsesBVarAux lookupTypeDef? fuel visited (idx + 1) body lookupInductInfo? lookupCtorArity?
    | .letE _ _ val body _ =>
      typeUsesBVarAux lookupTypeDef? fuel visited idx (substBVarsAt 1 [val] true 0 body)
        lookupInductInfo? lookupCtorArity?
    | core =>
      let (head, args) := appHeadAndArgs core
      match head with
      | .const c _ =>
        if isKnownNonCostedPropOrBoolHead c || isKnownSmallScalarTypeName c then false
        else if AcornArtifacts.nameEq c `Subtype || AcornArtifacts.nameEq c `Vector then
          match args with
          | a :: _ =>
            typeUsesBVarAux lookupTypeDef? fuel visited idx a lookupInductInfo? lookupCtorArity?
          | [] => false
        else if AcornArtifacts.nameEq c `ite || AcornArtifacts.nameEq c `dite then
          let tHit := match args[3]? with
            | some t =>
              typeUsesBVarAux lookupTypeDef? fuel visited idx t lookupInductInfo? lookupCtorArity?
            | none => false
          tHit || match args[4]? with
            | some f =>
              typeUsesBVarAux lookupTypeDef? fuel visited idx f lookupInductInfo? lookupCtorArity?
            | none => false
        else if AcornArtifacts.nameEq c `cond then
          let tHit := match args[2]? with
            | some t =>
              typeUsesBVarAux lookupTypeDef? fuel visited idx t lookupInductInfo? lookupCtorArity?
            | none => false
          tHit || match args[3]? with
            | some f =>
              typeUsesBVarAux lookupTypeDef? fuel visited idx f lookupInductInfo? lookupCtorArity?
            | none => false
        else if AcornArtifacts.nameEq c `PSigma.casesOn ||
            AcornArtifacts.nameEq c `Sigma.casesOn ||
            AcornArtifacts.nameEq c `Prod.casesOn ||
            AcornArtifacts.nameEq c `PProd.casesOn then
          match args[4]? with
          | some branch =>
            typeUsesBVarAux lookupTypeDef? fuel visited idx branch lookupInductInfo?
              lookupCtorArity?
          | none => false
        else
          match lookupTypeDef? c with
          | some body =>
            let (k, inner) := peelMaxLams args.length body
            let isProjBVar := match inner with | .bvar _ => true | _ => false
            if !isProjBVar && visited.any (AcornArtifacts.nameEq · c) then false
            else
              let inst := if k == 0 then inner else substBVarsAt k (args.take k) true 0 inner
              let reduced := (args.drop k).foldl Lean.Expr.app inst
              let visited' := if isProjBVar then visited else c :: visited
              typeUsesBVarAux lookupTypeDef? fuel visited' idx reduced lookupInductInfo?
                lookupCtorArity?
          | none =>
            match lookupInductInfo? c with
            | some .propHead => false
            | some (.induct isProp numParams ctorFields) =>
              if isProp || visited.any (AcornArtifacts.nameEq · c) then false
              else
                let paramArgs := args.take numParams
                let visited' := c :: visited
                ctorFields.any fun fields =>
                  (fields.zipIdx).any fun (fTy, j) =>
                    let instTy :=
                      if numParams == 0 || paramArgs.isEmpty then fTy
                      else substBVarsAt numParams paramArgs false j fTy
                    typeUsesBVarAux lookupTypeDef? fuel visited' (idx + j) instTy
                      lookupInductInfo? lookupCtorArity?
            | some .nonInduct => false
            | none =>
              args.any (fun a =>
                typeUsesBVarAux lookupTypeDef? fuel visited idx a lookupInductInfo?
                  lookupCtorArity?)
      | .lam _ _ _ _ =>
        if args.isEmpty then false
        else
          let (k, inner) := peelMaxLams args.length head
          let inst := substBVarsAt k (args.take k) true 0 inner
          let reduced := (args.drop k).foldl Lean.Expr.app inst
          typeUsesBVarAux lookupTypeDef? fuel visited idx reduced lookupInductInfo? lookupCtorArity?
      | .letE _ _ val body _ =>
        let inst := substBVarsAt 1 [val] true 0 body
        typeUsesBVarAux lookupTypeDef? fuel visited idx (args.foldl Lean.Expr.app inst)
          lookupInductInfo? lookupCtorArity?
      | .proj structName projIdx s =>
        match reduceProjFieldAux lookupTypeDef? lookupCtorArity? fuel visited structName projIdx s
            args with
        | some fieldExpr =>
          typeUsesBVarAux lookupTypeDef? fuel visited idx fieldExpr lookupInductInfo?
            lookupCtorArity?
        | none => false
      | .bvar i =>
        i == idx || args.any (fun a =>
          typeUsesBVarAux lookupTypeDef? fuel visited idx a lookupInductInfo? lookupCtorArity?)
      | _ => false

def lookupFVarIdx? (typeFormerFVars : List (FVarId × Nat)) (fid : FVarId) : Option Nat :=
  match typeFormerFVars with
  | [] => none
  | (id, idx) :: rest =>
    if AcornArtifacts.nameEq id.name fid.name then some idx
    else lookupFVarIdx? rest fid

def collectTypeParamIdxsAux
    (lookupTypeDef? : Name → Option Lean.Expr)
    (lookupInductInfo? : Name → Option InductLookup)
    (lookupCtorArity? : Name → Option (Nat × Nat))
    (lookupCasesOnInfo? : Name → Option (Nat × Nat))
    (typeFormerFVars : List (FVarId × Nat)) :
    Nat → List Name → Lean.Expr → List Nat → List Nat
  | 0, _, _, acc => acc
  | fuel + 1, visited, e, acc =>
    match stripMData e with
    | .fvar fid =>
      match lookupFVarIdx? typeFormerFVars fid with
      | some idx => if acc.contains idx then acc else idx :: acc
      | none => acc
    | .forallE _ _ body _ =>
      collectTypeParamIdxsAux lookupTypeDef? lookupInductInfo? lookupCtorArity?
        lookupCasesOnInfo? typeFormerFVars fuel visited body acc
    | .lam _ _ body _ =>
      collectTypeParamIdxsAux lookupTypeDef? lookupInductInfo? lookupCtorArity?
        lookupCasesOnInfo? typeFormerFVars fuel visited body acc
    | .letE _ _ val body _ =>
      collectTypeParamIdxsAux lookupTypeDef? lookupInductInfo? lookupCtorArity?
        lookupCasesOnInfo? typeFormerFVars fuel visited
        (substBVarsAt 1 [val] true 0 body) acc
    | core =>
      let (head, args) := appHeadAndArgs core
      match head with
      | .fvar fid =>
        match lookupFVarIdx? typeFormerFVars fid with
        | some idx =>
          let acc1 := if acc.contains idx then acc else idx :: acc
          args.foldl (fun a arg =>
            collectTypeParamIdxsAux lookupTypeDef? lookupInductInfo? lookupCtorArity?
              lookupCasesOnInfo? typeFormerFVars fuel visited arg a) acc1
        | none => acc
      | .const c _ =>
        if isKnownNonCostedPropOrBoolHead c || isKnownSmallScalarTypeName c then acc
        else if AcornArtifacts.nameEq c `Subtype || AcornArtifacts.nameEq c `Vector then
          match args with
          | a :: _ =>
            collectTypeParamIdxsAux lookupTypeDef? lookupInductInfo? lookupCtorArity?
              lookupCasesOnInfo? typeFormerFVars fuel visited a acc
          | [] => acc
        else if AcornArtifacts.nameEq c `ite || AcornArtifacts.nameEq c `dite then
          let acc1 := match args[3]? with
            | some t =>
              collectTypeParamIdxsAux lookupTypeDef? lookupInductInfo? lookupCtorArity?
                lookupCasesOnInfo? typeFormerFVars fuel visited t acc
            | none => acc
          match args[4]? with
          | some f =>
            collectTypeParamIdxsAux lookupTypeDef? lookupInductInfo? lookupCtorArity?
              lookupCasesOnInfo? typeFormerFVars fuel visited f acc1
          | none => acc1
        else if AcornArtifacts.nameEq c `cond then
          let acc1 := match args[2]? with
            | some t =>
              collectTypeParamIdxsAux lookupTypeDef? lookupInductInfo? lookupCtorArity?
                lookupCasesOnInfo? typeFormerFVars fuel visited t acc
            | none => acc
          match args[3]? with
          | some f =>
            collectTypeParamIdxsAux lookupTypeDef? lookupInductInfo? lookupCtorArity?
              lookupCasesOnInfo? typeFormerFVars fuel visited f acc1
          | none => acc1
        else
          match lookupCasesOnInfo? c with
          | some (minorStart, numMinors) =>
            ((args.drop minorStart).take numMinors).foldl (fun a br =>
              collectTypeParamIdxsAux lookupTypeDef? lookupInductInfo? lookupCtorArity?
                lookupCasesOnInfo? typeFormerFVars fuel visited br a) acc
          | none =>
            match lookupTypeDef? c with
            | some body =>
              let (k, inner) := peelMaxLams args.length body
              let isProjBVar := match inner with | .bvar _ => true | _ => false
              if !isProjBVar && visited.any (AcornArtifacts.nameEq · c) then acc
              else
                let inst := if k == 0 then inner else substBVarsAt k (args.take k) true 0 inner
                let reduced := (args.drop k).foldl Lean.Expr.app inst
                let visited' := if isProjBVar then visited else c :: visited
                collectTypeParamIdxsAux lookupTypeDef? lookupInductInfo? lookupCtorArity?
                  lookupCasesOnInfo? typeFormerFVars fuel visited' reduced acc
            | none =>
              match lookupInductInfo? c with
              | some .propHead => acc
              | some (.induct isProp numParams ctorFields) =>
                if isProp || visited.any (AcornArtifacts.nameEq · c) then acc
                else
                  let paramArgs := args.take numParams
                  let visited' := c :: visited
                  ctorFields.foldl (fun accF fields =>
                    (fields.zipIdx).foldl (fun a (fTy, j) =>
                      let instTy :=
                        if numParams == 0 || paramArgs.isEmpty then fTy
                        else substBVarsAt numParams paramArgs false j fTy
                      collectTypeParamIdxsAux lookupTypeDef? lookupInductInfo? lookupCtorArity?
                        lookupCasesOnInfo? typeFormerFVars fuel visited' instTy a) accF) acc
              | some .nonInduct => acc
              | none => acc
      | .lam _ _ _ _ =>
        if args.isEmpty then acc
        else
          let (k, inner) := peelMaxLams args.length head
          let inst := substBVarsAt k (args.take k) true 0 inner
          let reduced := (args.drop k).foldl Lean.Expr.app inst
          collectTypeParamIdxsAux lookupTypeDef? lookupInductInfo? lookupCtorArity?
            lookupCasesOnInfo? typeFormerFVars fuel visited reduced acc
      | .letE _ _ val body _ =>
        let inst := substBVarsAt 1 [val] true 0 body
        collectTypeParamIdxsAux lookupTypeDef? lookupInductInfo? lookupCtorArity?
          lookupCasesOnInfo? typeFormerFVars fuel visited (args.foldl Lean.Expr.app inst) acc
      | .proj structName idx s =>
        match reduceProjFieldAux lookupTypeDef? lookupCtorArity? fuel visited structName idx s
            args with
        | some fieldExpr =>
          collectTypeParamIdxsAux lookupTypeDef? lookupInductInfo? lookupCtorArity?
            lookupCasesOnInfo? typeFormerFVars fuel visited fieldExpr acc
        | none => acc
      | _ => acc

def isNonPropSortExprAux (lookupTypeDef? : Name → Option Lean.Expr) :
    Nat → List Name → Lean.Expr → Bool
  | 0, _, _ => false
  | fuel + 1, visited, e =>
    let core := stripMData (forallReturnType e)
    match core with
    | .sort .zero => false
    | .sort _ => true
    | .lam _ _ body _ => isNonPropSortExprAux lookupTypeDef? fuel visited body
    | .letE _ _ val body _ =>
      isNonPropSortExprAux lookupTypeDef? fuel visited (substBVarsAt 1 [val] true 0 body)
    | _ =>
      let (head, args) := appHeadAndArgs core
      match head with
      | .lam _ _ _ _ =>
        if args.isEmpty then false
        else
          let (k, inner) := peelMaxLams args.length head
          let inst := substBVarsAt k (args.take k) true 0 inner
          let reduced := (args.drop k).foldl Lean.Expr.app inst
          isNonPropSortExprAux lookupTypeDef? fuel visited reduced
      | .const c _ =>
        match lookupTypeDef? c with
        | some body =>
          let (k, inner) := peelMaxLams args.length body
          let isProjBVar := match inner with | .bvar _ => true | _ => false
          if !isProjBVar && visited.any (AcornArtifacts.nameEq · c) then false
          else
            let inst := if k == 0 then inner else substBVarsAt k (args.take k) true 0 inner
            let reduced := (args.drop k).foldl Lean.Expr.app inst
            let visited' := if isProjBVar then visited else c :: visited
            isNonPropSortExprAux lookupTypeDef? fuel visited' reduced
        | none => false
      | _ => false

inductive ExistLocal where
  | param (hasNonPropSort : Bool)
  | bound (hasNonPropSort : Bool) (val : Lean.Expr) (env : List ExistLocal)

def existVarsOfLocalEnv (env : List ExistLocal) : List Nat :=
  (env.zipIdx).foldl (fun acc (entry, idx) =>
    let hasSort := match entry with
      | .param b => b
      | .bound b _ _ => b
    if hasSort then idx :: acc else acc) []

def exprHasAnyBVar (vars : List Nat) (e : Lean.Expr) : Bool :=
  vars.any (exprHasLooseBVar · e)

def witnessTypeMayReturnCostedAux (lookupTypeDef? : Name → Option Lean.Expr)
    (lookupInductInfo? : Name → Option InductLookup)
    (fuel : Nat) (visited : List Name) (existVars : List Nat) (e : Lean.Expr)
    (lookupCtorArity? : Name → Option (Nat × Nat) := fun _ => none) : Bool :=
  match fuel with
  | 0 => true
  | fuel + 1 =>
    match stripMData e with
    | .sort .zero => false
    | .sort _ => true
    | .forallE _ dom body _ =>
      let domHasSort := exprHasAnyBVar existVars dom ||
        exprMentionsNonPropSortAux lookupTypeDef? lookupInductInfo? 32 [] dom lookupCtorArity?
      let shifted := if existVars.isEmpty then [] else existVars.map (· + 1)
      let exist' := if domHasSort then 0 :: shifted else shifted
      witnessTypeMayReturnCostedAux lookupTypeDef? lookupInductInfo? fuel visited exist' body
        lookupCtorArity?
    | .lam _ dom body _ =>
      let domHasSort := exprHasAnyBVar existVars dom ||
        exprMentionsNonPropSortAux lookupTypeDef? lookupInductInfo? 32 [] dom lookupCtorArity?
      let shifted := if existVars.isEmpty then [] else existVars.map (· + 1)
      let exist' := if domHasSort then 0 :: shifted else shifted
      witnessTypeMayReturnCostedAux lookupTypeDef? lookupInductInfo? fuel visited exist' body
        lookupCtorArity?
    | .letE _ _ val body _ =>
      witnessTypeMayReturnCostedAux lookupTypeDef? lookupInductInfo? fuel visited existVars
        (substBVarsAt 1 [val] true 0 body) lookupCtorArity?
    | core =>
      let (head, args) := appHeadAndArgs core
      match head with
      | .const c _ =>
        if isCostedTypeName c then true
        else if isKnownNonCostedPropOrBoolHead c || isKnownSmallScalarTypeName c then false
        else
          match lookupTypeDef? c with
          | some body =>
            let (k, inner) := peelMaxLams args.length body
            let isProjBVar := match inner with | .bvar _ => true | _ => false
            if !isProjBVar && visited.any (AcornArtifacts.nameEq · c) then true
            else
              let inst := if k == 0 then inner else substBVarsAt k (args.take k) true 0 inner
              let reduced := (args.drop k).foldl Lean.Expr.app inst
              let visited' := if isProjBVar then visited else c :: visited
              witnessTypeMayReturnCostedAux lookupTypeDef? lookupInductInfo? fuel visited'
                existVars reduced lookupCtorArity?
          | none =>
            match lookupInductInfo? c with
            | some .propHead => false
            | some (.induct _ _ _) =>
              typeReturnsCostedAux lookupTypeDef? lookupInductInfo? true true 32 2048 [] existVars
                core lookupCtorArity?
            | _ => true
      | .lam _ _ _ _ =>
        if args.isEmpty then true
        else
          let (k, inner) := peelMaxLams args.length head
          let inst := substBVarsAt k (args.take k) true 0 inner
          let reduced := (args.drop k).foldl Lean.Expr.app inst
          witnessTypeMayReturnCostedAux lookupTypeDef? lookupInductInfo? fuel visited existVars
            reduced lookupCtorArity?
      | .letE _ _ val body _ =>
        let inst := substBVarsAt 1 [val] true 0 body
        witnessTypeMayReturnCostedAux lookupTypeDef? lookupInductInfo? fuel visited existVars
          (args.foldl Lean.Expr.app inst) lookupCtorArity?
      | _ => true

def existentialBodyMayPackCostedAux (lookupTypeDef? : Name → Option Lean.Expr)
    (lookupInductInfo? : Name → Option InductLookup)
    (lookupCtorInfo? : Name → Option (Nat × Nat × List Lean.Expr))
    (lookupCasesOnInfo? : Name → Option (Nat × Nat))
    (lookupOpHelper? : Name → Option Lean.Expr) :
    Nat → List Name → List ExistLocal → Lean.Expr → Bool
  | 0, _, _, _ => true
  | fuel + 1, visited, localEnv, e =>
    let lookupCtorArity? (n : Name) : Option (Nat × Nat) :=
      (lookupCtorInfo? n).map fun (np, nf, _) => (np, nf)
    match stripMData e with
    | .lam _ dom body _ =>
      let existVars := existVarsOfLocalEnv localEnv
      let domHasSort := exprHasAnyBVar existVars dom ||
        exprMentionsNonPropSortAux lookupTypeDef? lookupInductInfo? 32 [] dom lookupCtorArity?
      existentialBodyMayPackCostedAux lookupTypeDef? lookupInductInfo? lookupCtorInfo?
        lookupCasesOnInfo? lookupOpHelper? fuel visited (.param domHasSort :: localEnv) body
    | .letE _ ty val body _ =>
      let existVars := existVarsOfLocalEnv localEnv
      let tyHasSort := exprHasAnyBVar existVars ty ||
        exprMentionsNonPropSortAux lookupTypeDef? lookupInductInfo? 32 [] ty lookupCtorArity?
      existentialBodyMayPackCostedAux lookupTypeDef? lookupInductInfo? lookupCtorInfo?
        lookupCasesOnInfo? lookupOpHelper? fuel visited
        (.bound tyHasSort val localEnv :: localEnv) body
    | .bvar idx =>
      match localEnv.drop idx with
      | .bound _ boundVal boundEnv :: _ =>
        existentialBodyMayPackCostedAux lookupTypeDef? lookupInductInfo? lookupCtorInfo?
          lookupCasesOnInfo? lookupOpHelper? fuel visited boundEnv boundVal
      | _ => true
    | core =>
      let (head, args) := appHeadAndArgs core
      match head with
      | .const c _ =>
        match lookupCtorInfo? c with
        | some (numParams, numFields, fieldTys) =>
          if args.length != numParams + numFields || fieldTys.length != numFields then
            true
          else
            let paramArgs := args.take numParams
            let fieldArgs := args.drop numParams
            let existVars := existVarsOfLocalEnv localEnv
            (fieldTys.zipIdx).any fun (fTy, j) =>
              match fieldArgs[j]? with
              | none => true
              | some fArg =>
                let envArgs := paramArgs ++ fieldArgs.take j
                let instTy :=
                  if envArgs.isEmpty then fTy
                  else substBVarsAt envArgs.length envArgs false 0 fTy
                if isNonPropSortExprAux lookupTypeDef? 16 [] instTy then
                  witnessTypeMayReturnCostedAux lookupTypeDef? lookupInductInfo? 32 []
                    existVars fArg lookupCtorArity?
                else if typeReturnsCostedAux lookupTypeDef? lookupInductInfo? true false 32 2048
                    [] existVars instTy lookupCtorArity? then
                  true
                else if typeReturnsCostedAux lookupTypeDef? lookupInductInfo? true true 32 2048
                    [] existVars instTy lookupCtorArity? then
                  existentialBodyMayPackCostedAux lookupTypeDef? lookupInductInfo? lookupCtorInfo?
                    lookupCasesOnInfo? lookupOpHelper? fuel visited localEnv fArg
                else if exprMentionsNonPropSortAux lookupTypeDef? lookupInductInfo? 32 [] instTy
                    lookupCtorArity? then
                  true
                else
                  false
        | none =>
          if AcornArtifacts.nameEq c `ite || AcornArtifacts.nameEq c `dite then
            match args with
            | [_, _, _, tBranch, fBranch] =>
              existentialBodyMayPackCostedAux lookupTypeDef? lookupInductInfo? lookupCtorInfo?
                lookupCasesOnInfo? lookupOpHelper? fuel visited localEnv tBranch ||
              existentialBodyMayPackCostedAux lookupTypeDef? lookupInductInfo? lookupCtorInfo?
                lookupCasesOnInfo? lookupOpHelper? fuel visited localEnv fBranch
            | _ => true
          else if AcornArtifacts.nameEq c `cond then
            match args with
            | [_, _, tBranch, fBranch] =>
              existentialBodyMayPackCostedAux lookupTypeDef? lookupInductInfo? lookupCtorInfo?
                lookupCasesOnInfo? lookupOpHelper? fuel visited localEnv tBranch ||
              existentialBodyMayPackCostedAux lookupTypeDef? lookupInductInfo? lookupCtorInfo?
                lookupCasesOnInfo? lookupOpHelper? fuel visited localEnv fBranch
            | _ => true
          else
            match lookupCasesOnInfo? c with
            | some (minorStart, numMinors) =>
              if args.length != minorStart + numMinors then
                true
              else
                ((args.drop minorStart).take numMinors).any fun branch =>
                  existentialBodyMayPackCostedAux lookupTypeDef? lookupInductInfo? lookupCtorInfo?
                    lookupCasesOnInfo? lookupOpHelper? fuel visited localEnv branch
            | none =>
              if visited.any (AcornArtifacts.nameEq · c) then
                true
              else
                match lookupOpHelper? c with
                | some body =>
                  let (k, inner) := peelMaxLams args.length body
                  let inst := if k == 0 then inner else substBVarsAt k (args.take k) true 0 inner
                  let reduced := (args.drop k).foldl Lean.Expr.app inst
                  let nextEnv := if args.isEmpty then [] else localEnv
                  existentialBodyMayPackCostedAux lookupTypeDef? lookupInductInfo? lookupCtorInfo?
                    lookupCasesOnInfo? lookupOpHelper? fuel (c :: visited) nextEnv reduced
                | none => true
      | _ => true

def existentialBodyMayPackCosted (lookupTypeDef? : Name → Option Lean.Expr)
    (lookupInductInfo? : Name → Option InductLookup)
    (lookupCtorInfo? : Name → Option (Nat × Nat × List Lean.Expr))
    (lookupCasesOnInfo? : Name → Option (Nat × Nat))
    (lookupOpHelper? : Name → Option Lean.Expr) (val : Lean.Expr) : Bool :=
  existentialBodyMayPackCostedAux lookupTypeDef? lookupInductInfo? lookupCtorInfo?
    lookupCasesOnInfo? lookupOpHelper? 64 [] [] val

def rolesFromFnTypeAux (lookupTypeDef? : Name → Option Lean.Expr)
    (typeReturnsCostedFn : Lean.Expr → Bool)
    (argSpec? : Name → Option DeclArgSpec)
    (n depth : Nat) (tfDepths : List Nat) (ty : Lean.Expr)
    (lookupInductInfo? : Name → Option InductLookup := fun _ => none)
    (lookupCtorArity? : Name → Option (Nat × Nat) := fun _ => none) : List ArgRole :=
  match n with
  | 0 => []
  | n + 1 =>
    match stripMData ty with
    | .forallE _ dom body _ =>
      let isEr := isErasedTypeTerm argSpec? dom
      let tfDepths' :=
        if isEr && isNonPropSortExprAux lookupTypeDef? 16 [] dom then depth :: tfDepths
        else tfDepths
      let role :=
        if isEr then ArgRole.erased
        else if typeReturnsCostedFn dom then ArgRole.costed
        else
          let polyIdxs := tfDepths.filter fun d =>
            typeUsesBVarAux lookupTypeDef? 16 [] (depth - 1 - d) dom lookupInductInfo?
              lookupCtorArity?
          if polyIdxs.isEmpty then ArgRole.value else ArgRole.polyParams polyIdxs
      role :: rolesFromFnTypeAux lookupTypeDef? typeReturnsCostedFn argSpec? n (depth + 1)
        tfDepths' body lookupInductInfo? lookupCtorArity?
    | core =>
      match (appHeadAndArgs core).1 with
      | .const c _ =>
        match lookupTypeDef? c with
        | some unfolded =>
          rolesFromFnTypeAux lookupTypeDef? typeReturnsCostedFn argSpec? n depth tfDepths unfolded
            lookupInductInfo? lookupCtorArity?
        | none => []
      | _ => []

def rolesFromFnType (lookupTypeDef? : Name → Option Lean.Expr)
    (typeReturnsCostedFn : Lean.Expr → Bool)
    (argSpec? : Name → Option DeclArgSpec) (arity : Nat) (ty : Lean.Expr)
    (lookupInductInfo? : Name → Option InductLookup := fun _ => none)
    (lookupCtorArity? : Name → Option (Nat × Nat) := fun _ => none) : List ArgRole :=
  rolesFromFnTypeAux lookupTypeDef? typeReturnsCostedFn argSpec? arity 0 [] ty lookupInductInfo?
    lookupCtorArity?

def checkCostedOpValueAux (lookupTypeDef? lookupOpHelper? : Name → Option Lean.Expr)
    (argSpec? : Name → Option DeclArgSpec) (isRecElim isAllowedExternal : Name → Bool)
    (isNonRecRecApp : Name → List Lean.Expr → Bool) (declName : Name) :
    Nat → Nat → List Name → List LocalBinding → Bool → Bool → Bool →
    OpCheckState → Lean.Expr → Except String (OpCheckState × Bool)
  | _, 0, _, _, _, _, _, _, _ =>
    throw (formatName declName ++ ": CostedWith.op value inspection depth exceeded")
  | unfoldDepth, walkFuel + 1, activeDefs, localEnv, allowGetElemHead, allowEmptyToArrayHead,
      allowNonRecRecHead, st, e =>
    match e with
    | .fvar _ | .mvar _ | .sort _ | .lit _ | .forallE _ _ _ _ =>
      .ok (st, false)
    | .bvar idx =>
      match localEnv.drop idx with
      | .bound id _ boundVal boundEnv :: _ =>
        if st.checkedLets.any (· == id) then
          .ok (st, false)
        else
          let st1 := { st with checkedLets := id :: st.checkedLets }
          checkCostedOpValueAux lookupTypeDef? lookupOpHelper? argSpec? isRecElim isAllowedExternal
            isNonRecRecApp declName unfoldDepth walkFuel activeDefs boundEnv
            false false false st1 boundVal
      | _ => .ok (st, false)
    | .mdata _ inner =>
      checkCostedOpValueAux lookupTypeDef? lookupOpHelper? argSpec? isRecElim isAllowedExternal
        isNonRecRecApp declName unfoldDepth walkFuel activeDefs localEnv allowGetElemHead
        allowEmptyToArrayHead allowNonRecRecHead st inner
    | .proj c _ s => do
      if isCostedTypeName c then
        throw (formatName declName ++
          ": forbidden CostedWith/Costed projection inside CostedWith value/condition")
      checkCostedOpValueAux lookupTypeDef? lookupOpHelper? argSpec? isRecElim isAllowedExternal
        isNonRecRecApp declName unfoldDepth walkFuel activeDefs localEnv false false false st s
    | .lam _ ty body _ =>
      checkCostedOpValueAux lookupTypeDef? lookupOpHelper? argSpec? isRecElim isAllowedExternal
        isNonRecRecApp declName unfoldDepth walkFuel activeDefs (.param ty :: localEnv)
        false false false st body
    | .letE _ ty val body _ => do
      let id := st.nextLetId
      let st0 := { st with nextLetId := id + 1 }
      let (st1, cyc1) ←
        if isErasedTypeTerm argSpec? ty then
          pure (st0, false)
        else
          checkCostedOpValueAux lookupTypeDef? lookupOpHelper? argSpec? isRecElim isAllowedExternal
            isNonRecRecApp declName unfoldDepth walkFuel activeDefs localEnv
            false false false st0 val
      let st2 := { st1 with checkedLets := id :: st1.checkedLets }
      let (st3, cyc2) ← checkCostedOpValueAux lookupTypeDef? lookupOpHelper? argSpec?
        isRecElim isAllowedExternal isNonRecRecApp declName unfoldDepth walkFuel activeDefs
        (.bound id ty val localEnv :: localEnv) false false false st2 body
      return (st3, cyc1 || cyc2)
    | .const c _ => do
      if isCostedValName c || isCostedElimName c then
        throw (formatName declName ++
          ": forbidden CostedWith/Costed escape " ++ formatName c ++
          " inside CostedWith value/condition")
      if isRecElim c && !allowNonRecRecHead && !isLegacyV2CostedRatcheted declName c then
        throw (formatName declName ++ ": forbidden kernel recursion eliminator " ++
          formatName c ++ " inside CostedWith value/condition")
      if isForbiddenCostedOpLinearName c && !isLegacyV2CostedRatcheted declName c then
        throw (formatName declName ++ ": forbidden linear collection/scan primitive " ++
          formatName c ++ " inside CostedWith.op/Costed.op")
      if isEmptyListOnlyArrayCtor c && !allowEmptyToArrayHead &&
          !isLegacyV2CostedRatcheted declName c then
        throw (formatName declName ++ ": forbidden non-empty or bare " ++
          formatName c ++ " inside CostedWith value/condition")
      if isGetElemOpName c && !allowGetElemHead then
        throw (formatName declName ++ ": forbidden bare or non-allowlisted " ++
          formatName c ++ " inside CostedWith.op/Costed.op")
      if let some spec := argSpec? c then
        if spec.retIsProp then
          return (st, false)
      if activeDefs.any (AcornArtifacts.nameEq · c) then
        throw (formatName declName ++
          ": forbidden unreviewed recursive helper " ++ formatName c ++
          " inside CostedWith value/condition")
      if st.checkedDefs.any (fun (n, d) => AcornArtifacts.nameEq n c && unfoldDepth ≤ d) then
        return (st, false)
      if isLegacyV2CostedRatcheted declName c then
        return (st, false)
      match lookupOpHelper? c with
      | none =>
        if allowGetElemHead && isGetElemOpName c then
          return (st, false)
        else if allowEmptyToArrayHead && isEmptyListOnlyArrayCtor c then
          return (st, false)
        else if allowNonRecRecHead && isRecElim c then
          return (st, false)
        else if isAllowedExternal c then
          return (st, false)
        else
          throw (formatName declName ++ ": forbidden non-allowlisted external constant " ++
            formatName c ++ " inside CostedWith value/condition")
      | some body =>
        if unfoldDepth == 0 then
          throw (formatName declName ++
            ": CostedWith helper unfold depth exceeded at " ++ formatName c)
        let savedLets := st.checkedLets
        let (st1, bodyCyc) ← checkCostedOpValueAux lookupTypeDef? lookupOpHelper? argSpec?
          isRecElim isAllowedExternal isNonRecRecApp declName (unfoldDepth - 1) walkFuel
          (c :: activeDefs) [] false false false { st with checkedLets := [] } body
        let checkedDefs' :=
          if bodyCyc then st1.checkedDefs
          else (c, unfoldDepth) :: st1.checkedDefs
        let stOut : OpCheckState :=
          { checkedDefs := checkedDefs', checkedLets := savedLets, nextLetId := st1.nextLetId }
        return (stOut, bodyCyc)
    | .app fn arg => do
      match stripMData fn with
      | .lam _ ty body _ =>
        let (st1, cyc1) ←
          if isErasedTypeTerm argSpec? ty then
            pure (st, false)
          else
            checkCostedOpValueAux lookupTypeDef? lookupOpHelper? argSpec? isRecElim
              isAllowedExternal isNonRecRecApp declName unfoldDepth walkFuel activeDefs localEnv
              false false false st arg
        let (st2, cyc2) ← checkCostedOpValueAux lookupTypeDef? lookupOpHelper? argSpec?
          isRecElim isAllowedExternal isNonRecRecApp declName unfoldDepth walkFuel activeDefs
          (.param ty :: localEnv) false false false st1 body
        return (st2, cyc1 || cyc2)
      | _ =>
        let (head, args) := appHeadAndArgs (.app fn arg)
        let fnAllowNonRecRec :=
          allowNonRecRecHead ||
          match head with
          | .const c _ => isRecElim c && isNonRecRecApp c args
          | _ => false
        let (skipApp, skipArg) := match head with
          | .const c _ =>
            if isForbiddenCostedOpLinearName c || isEmptyListOnlyArrayCtor c ||
                (isRecElim c && !fnAllowNonRecRec) then
              (false, false)
            else
              match argSpec? c with
              | some spec =>
                if spec.retIsProp then (true, true)
                else
                  let isEr := match spec.paramRoles[args.length - 1]? with
                    | some .erased => true
                    | _ => false
                  (false, isEr)
              | none => (false, false)
          | _ => (false, false)
        if skipApp then
          return (st, false)
        let fnAllowEmptyToArray ←
          if allowEmptyToArrayHead then
            pure true
          else
            match head with
            | .const c _ =>
              if isEmptyListOnlyArrayCtor c then
                match args with
                | [_, listArg] =>
                  if isEmptyListExpr listArg || isLegacyV2CostedRatcheted declName c then
                    pure true
                  else
                    throw (formatName declName ++ ": forbidden " ++ formatName c ++
                      " on non-empty list inside CostedWith")
                | _ =>
                  if isLegacyV2CostedRatcheted declName c then pure true
                  else
                    throw (formatName declName ++ ": forbidden bare or partial " ++
                      formatName c ++ " inside CostedWith")
              else pure false
            | _ => pure false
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
        let (st1, cyc1) ← checkCostedOpValueAux lookupTypeDef? lookupOpHelper? argSpec?
          isRecElim isAllowedExternal isNonRecRecApp declName unfoldDepth walkFuel activeDefs
          localEnv fnAllowGetElem fnAllowEmptyToArray fnAllowNonRecRec st fn
        if skipArg then
          return (st1, cyc1)
        let (st2, cyc2) ← checkCostedOpValueAux lookupTypeDef? lookupOpHelper? argSpec?
          isRecElim isAllowedExternal isNonRecRecApp declName unfoldDepth walkFuel activeDefs
          localEnv false false false st1 arg
        return (st2, cyc1 || cyc2)

def checkCostedOpValueAtDepth (lookupTypeDef? lookupOpHelper? : Name → Option Lean.Expr)
    (propArgMask? : Name → Option (Bool × List Bool))
    (unfoldDepth : Nat) (declName : Name) (e : Lean.Expr) : Except String Unit := do
  let _ ← checkCostedOpValueAux lookupTypeDef? lookupOpHelper?
    (argSpecFromPropMask propArgMask?) isKernelRecursionEliminator isAllowedSyntheticExternal
    (fun _ _ => false) declName unfoldDepth 512 [] [] false false false { nextLetId := 0 } e
  return ()

def checkCostedOpValue (lookupTypeDef? lookupOpHelper? : Name → Option Lean.Expr)
    (argSpec? : Name → Option DeclArgSpec) (isRecElim isAllowedExternal : Name → Bool)
    (isNonRecRecApp : Name → List Lean.Expr → Bool)
    (declName : Name) (localEnv : List LocalBinding) (nextLetId : Nat)
    (e : Lean.Expr) : Except String Unit := do
  let _ ← checkCostedOpValueAux lookupTypeDef? lookupOpHelper? argSpec? isRecElim isAllowedExternal
    isNonRecRecApp declName 16 4096 [] localEnv false false false { nextLetId := nextLetId } e
  return ()

def isAllowedCostedCombinatorSeg (s : String) : Bool :=
  match s with
  | "pure" | "op" | "charge" | "bind" | "ite" | "dite" | "attach" |
    "foldl" | "foldlArray" | "map" | "replicate" | "findIdx?" |
    "filter" | "filterMap" | "flatMap" | "mapVector" | "mapFinIdx" |
    "ofFn" | "toList" | "arrayToList" | "drop" | "finRange" | "length" |
    "mem" | "vectorEq" | "range" | "zipIdx" | "append" | "prepend" |
    "reverse" | "sum" => true
  | _ => false

def isCostedLibraryHead (c : Name) : Bool :=
  if AcornArtifacts.nameEq c `Bind.bind || AcornArtifacts.nameEq c `Pure.pure ||
      AcornArtifacts.nameEq c `Pure.mk || AcornArtifacts.nameEq c `Functor.map ||
      AcornArtifacts.nameEq c `Functor.mapConst || AcornArtifacts.nameEq c `Seq.seq ||
      AcornArtifacts.nameEq c `SeqLeft.seqLeft || AcornArtifacts.nameEq c `SeqRight.seqRight then
    true
  else
    match c with
    | .str (.str (.str .anonymous "Acorn") "CostedWith") s =>
      isAllowedCostedCombinatorSeg s || s == "mapSite" || s == "instBind"
    | .str (.str (.str .anonymous "Acorn") "Costed") s =>
      isAllowedCostedCombinatorSeg s
    | _ => false

def isDirectCostedInstPureApp (e : Lean.Expr) : Bool :=
  match appHeadAndArgs (stripMData e) with
  | (.const c _, [_]) => isCostedInstPureName c
  | _ => false

structure HeadBetaResult where
  expr : Lean.Expr
  env : List LocalBinding
  remainingArgs : List (Lean.Expr × List LocalBinding)
  typeExprs : List (Lean.Expr × List LocalBinding)
  valExprs : List (Lean.Expr × Lean.Expr × List LocalBinding)
  nextLetId : Nat

def isHeadReducible : Lean.Expr → Bool
  | .lam _ _ _ _ | .letE _ _ _ _ _ | .bvar _ => true
  | _ => false

def reduceHeadAppAux (declName : Name) :
    Nat → Lean.Expr → List LocalBinding →
    List (Lean.Expr × List LocalBinding) → List (Lean.Expr × List LocalBinding) →
    List (Lean.Expr × Lean.Expr × List LocalBinding) →
    Nat → Bool → Bool → Except String (Option HeadBetaResult)
  | 0, _, _, _, _, _, _, _, _ =>
    throw (formatName declName ++ ": CostedWith head beta-reduction depth exceeded")
  | fuel + 1, e, env, pendingArgs, typeExprs, valExprs, nextId, reduced, fromBVar =>
    let core := stripMData e
    let (head, args) := appHeadAndArgs core
    if !args.isEmpty && isHeadReducible head then
      let pairedArgs := args.map (·, env)
      reduceHeadAppAux declName fuel head env (pairedArgs ++ pendingArgs) typeExprs
        valExprs nextId reduced fromBVar
    else
      match core with
      | .letE _ ty val body _ =>
        let typeExprs' := if fromBVar then typeExprs else (ty, env) :: typeExprs
        let valExprs' := if fromBVar then valExprs else (val, ty, env) :: valExprs
        reduceHeadAppAux declName fuel body (.bound nextId ty val env :: env) pendingArgs
          typeExprs' valExprs' (nextId + 1) true fromBVar
      | .bvar idx =>
        match env.drop idx with
        | .bound _ _ boundVal boundEnv :: _ =>
          reduceHeadAppAux declName fuel boundVal boundEnv pendingArgs typeExprs valExprs
            nextId true true
        | _ =>
          if reduced then
            .ok (some {
              expr := core, env := env, remainingArgs := pendingArgs,
              typeExprs := typeExprs, valExprs := valExprs, nextLetId := nextId
            })
          else .ok none
      | .lam _ ty body _ =>
        match pendingArgs with
        | (argExpr, argEnv) :: restArgs =>
          let typeExprs' := if fromBVar then typeExprs else (ty, env) :: typeExprs
          let valExprs' := (argExpr, ty, argEnv) :: valExprs
          reduceHeadAppAux declName fuel body (.bound nextId ty argExpr argEnv :: env) restArgs
            typeExprs' valExprs' (nextId + 1) true false
        | [] =>
          if reduced then
            .ok (some {
              expr := core, env := env, remainingArgs := [],
              typeExprs := typeExprs, valExprs := valExprs, nextLetId := nextId
            })
          else .ok none
      | _ =>
        if reduced then
          .ok (some {
            expr := core, env := env, remainingArgs := pendingArgs,
            typeExprs := typeExprs, valExprs := valExprs, nextLetId := nextId
          })
        else .ok none

def checkCostedExprAux (lookupTypeDef? : Name → Option Lean.Expr)
    (lookupInductInfo? : Name → Option InductLookup)
    (lookupCtorArity? : Name → Option (Nat × Nat))
    (typeReturnsCostedFn functorSafeFn : Lean.Expr → Bool)
    (lookupOpHelper? : Name → Option Lean.Expr)
    (argSpec? : Name → Option DeclArgSpec) (isRecElim isAllowedExternal : Name → Bool)
    (isNonRecRecApp : Name → List Lean.Expr → Bool)
    (recMotiveIdxs? : Name → Option (List Nat))
    (bucket : ExecPackageBucket) (declName : Name) :
    Nat → Bool → Bool → Bool → Bool → Bool → Bool →
    List LocalBinding → Nat → Lean.Expr → Except String Unit
  | 0, _, _, _, _, _, _, _, _, _ =>
    throw (formatName declName ++ ": CostedWith expression audit depth exceeded")
  | exprFuel + 1, inCostedDecl, inCostedPos, allowBarePureHead, allowDirectInstPure,
      allowPureInstSpine, allowCostedOpHead, localEnv, nextLetId, e =>
    match e with
    | .bvar _ | .fvar _ | .mvar _ | .sort _ | .lit _ => .ok ()
    | .mdata _ inner =>
      checkCostedExprAux lookupTypeDef? lookupInductInfo? lookupCtorArity? typeReturnsCostedFn functorSafeFn lookupOpHelper? argSpec?
        isRecElim isAllowedExternal isNonRecRecApp recMotiveIdxs? bucket declName exprFuel
        inCostedDecl inCostedPos allowBarePureHead allowDirectInstPure allowPureInstSpine
        allowCostedOpHead localEnv nextLetId inner
    | .proj c _ s => do
      if inCostedDecl && isCostedTypeName c then
        throw (formatName declName ++
          ": forbidden CostedWith/Costed projection inside CostedWith declaration")
      checkCostedExprAux lookupTypeDef? lookupInductInfo? lookupCtorArity? typeReturnsCostedFn functorSafeFn lookupOpHelper? argSpec?
        isRecElim isAllowedExternal isNonRecRecApp recMotiveIdxs? bucket declName exprFuel
        inCostedDecl inCostedPos false false false false localEnv nextLetId s
    | .lam _ ty body _ => do
      checkCostedExprAux lookupTypeDef? lookupInductInfo? lookupCtorArity? typeReturnsCostedFn functorSafeFn lookupOpHelper? argSpec?
        isRecElim isAllowedExternal isNonRecRecApp recMotiveIdxs? bucket declName exprFuel false
        false false false false false localEnv nextLetId ty
      checkCostedExprAux lookupTypeDef? lookupInductInfo? lookupCtorArity? typeReturnsCostedFn functorSafeFn lookupOpHelper? argSpec?
        isRecElim isAllowedExternal isNonRecRecApp recMotiveIdxs? bucket declName exprFuel
        inCostedDecl inCostedPos false false false false (.param ty :: localEnv) nextLetId body
    | .forallE _ ty body _ => do
      checkCostedExprAux lookupTypeDef? lookupInductInfo? lookupCtorArity? typeReturnsCostedFn functorSafeFn lookupOpHelper? argSpec?
        isRecElim isAllowedExternal isNonRecRecApp recMotiveIdxs? bucket declName exprFuel false
        false false false false false localEnv nextLetId ty
      checkCostedExprAux lookupTypeDef? lookupInductInfo? lookupCtorArity? typeReturnsCostedFn functorSafeFn lookupOpHelper? argSpec?
        isRecElim isAllowedExternal isNonRecRecApp recMotiveIdxs? bucket declName exprFuel false
        false false false false false (.param ty :: localEnv) nextLetId body
    | .letE _ ty val body _ => do
      checkCostedExprAux lookupTypeDef? lookupInductInfo? lookupCtorArity? typeReturnsCostedFn functorSafeFn lookupOpHelper? argSpec?
        isRecElim isAllowedExternal isNonRecRecApp recMotiveIdxs? bucket declName exprFuel false
        false false false false false localEnv nextLetId ty
      let valMentionsCosted :=
        if inCostedDecl then typeReturnsCostedFn ty else false
      if inCostedDecl && !valMentionsCosted && !isErasedTypeTerm argSpec? ty then
        checkCostedOpValue lookupTypeDef? lookupOpHelper? argSpec? isRecElim isAllowedExternal
          isNonRecRecApp declName localEnv nextLetId val
      checkCostedExprAux lookupTypeDef? lookupInductInfo? lookupCtorArity? typeReturnsCostedFn functorSafeFn lookupOpHelper? argSpec?
        isRecElim isAllowedExternal isNonRecRecApp recMotiveIdxs? bucket declName exprFuel
        inCostedDecl (inCostedDecl && valMentionsCosted) false false false false localEnv nextLetId
        val
      checkCostedExprAux lookupTypeDef? lookupInductInfo? lookupCtorArity? typeReturnsCostedFn functorSafeFn lookupOpHelper? argSpec?
        isRecElim isAllowedExternal isNonRecRecApp recMotiveIdxs? bucket declName exprFuel
        inCostedDecl inCostedPos false false false false
        (.bound nextLetId ty val localEnv :: localEnv) (nextLetId + 1) body
    | .const c _ => do
      if isCostedMkName c then
        throw (formatName declName ++
          ": forbidden direct CostedWith.mk/Costed.mk constructor reference")
      if inCostedDecl && (isCostedValName c || isCostedElimName c) then
        throw (formatName declName ++
          ": forbidden CostedWith/Costed escape " ++ formatName c ++
          " inside CostedWith declaration")
      if AcornArtifacts.nameEq c `Pure.mk && !allowBarePureHead then
        throw (formatName declName ++
          ": forbidden bare Pure.mk reference outside allowlisted functor")
      if isCostedInstPureName c then
        if bucket == .candidateExec || !allowDirectInstPure then
          throw (formatName declName ++ ": forbidden Acorn.CostedWith.instPure escape")
      if bucket == .candidateExec then
        if isCostedPureName c then
          throw (formatName declName ++
            ": forbidden CostedWith.pure/Costed.pure in candidate module")
        if AcornArtifacts.nameEq c `Pure.pure && !allowBarePureHead then
          throw (formatName declName ++ ": forbidden bare Pure.pure in candidate module")
      if (isCostedOpName c || isCostedChargeName c || isCostedBranchName c) &&
          !allowCostedOpHead then
        throw (formatName declName ++
          ": forbidden bare or partially applied " ++ formatName c ++ " reference")
      if isCostedPureName c && !allowCostedOpHead then
        throw (formatName declName ++
          ": forbidden bare or partially applied " ++ formatName c ++ " reference")
      let atConstTop := !allowBarePureHead && !allowDirectInstPure &&
        !allowPureInstSpine && !allowCostedOpHead
      if inCostedDecl && inCostedPos && atConstTop then
        if isForbiddenCostedOpLinearName c && !isLegacyV2CostedRatcheted declName c then
          throw (formatName declName ++ ": forbidden linear collection/scan primitive " ++
            formatName c ++ " in CostedWith position")
        if isRecElim c && !isLegacyV2CostedRatcheted declName c then
          throw (formatName declName ++ ": forbidden bare recursion eliminator " ++
            formatName c ++ " in CostedWith position")
        match lookupOpHelper? c with
        | some _ =>
          let retCosted := match argSpec? c <|> fallbackArgSpec c with
            | some spec => spec.retReturnsCosted
            | none => false
          unless retCosted do
            checkCostedOpValue lookupTypeDef? lookupOpHelper? argSpec? isRecElim
              isAllowedExternal isNonRecRecApp declName localEnv nextLetId (.const c [])
        | none =>
          let isKnownConst :=
            isCostedLibraryHead c ||
            isAllowedExternal c ||
            isLegacyV2CostedRatcheted declName c
          unless isKnownConst do
            throw (formatName declName ++ ": forbidden non-allowlisted external constant " ++
              formatName c ++ " in CostedWith position")
    | .app fn arg => do
      let atAppTop := !allowBarePureHead && !allowDirectInstPure &&
        !allowPureInstSpine && !allowCostedOpHead
      let betaRes? ←
        if !atAppTop then
          pure none
        else
          reduceHeadAppAux declName 32 (.app fn arg) localEnv [] [] [] nextLetId false false
      let appInfo? : Option (Lean.Expr × List LocalBinding ×
          List (Lean.Expr × List LocalBinding) × Nat) ←
        match betaRes? with
        | some res =>
          for (vE, vTy, vEnv) in res.valExprs do
            if isErasedTypeTerm argSpec? vTy then
              pure ()
            else if inCostedDecl && typeReturnsCostedFn vTy then
              checkCostedExprAux lookupTypeDef? lookupInductInfo? lookupCtorArity? typeReturnsCostedFn functorSafeFn lookupOpHelper?
                argSpec? isRecElim isAllowedExternal isNonRecRecApp recMotiveIdxs? bucket declName
                exprFuel inCostedDecl inCostedDecl false false false false vEnv res.nextLetId vE
            else
              if inCostedDecl then
                checkCostedOpValue lookupTypeDef? lookupOpHelper? argSpec? isRecElim
                  isAllowedExternal isNonRecRecApp declName vEnv res.nextLetId vE
              checkCostedExprAux lookupTypeDef? lookupInductInfo? lookupCtorArity? typeReturnsCostedFn functorSafeFn lookupOpHelper?
                argSpec? isRecElim isAllowedExternal isNonRecRecApp recMotiveIdxs? bucket declName
                exprFuel inCostedDecl false false false false false vEnv res.nextLetId vE
          for (te, teEnv) in res.typeExprs do
            checkCostedExprAux lookupTypeDef? lookupInductInfo? lookupCtorArity? typeReturnsCostedFn functorSafeFn lookupOpHelper?
              argSpec? isRecElim isAllowedExternal isNonRecRecApp recMotiveIdxs? bucket declName
              exprFuel false false false false false false teEnv res.nextLetId te
          let (rHead, rArgs) := appHeadAndArgs (stripMData res.expr)
          let combinedArgs := (rArgs.map (·, res.env)) ++ res.remainingArgs
          if inCostedDecl && inCostedPos then
            if combinedArgs.isEmpty then
              checkCostedExprAux lookupTypeDef? lookupInductInfo? lookupCtorArity? typeReturnsCostedFn functorSafeFn lookupOpHelper?
                argSpec? isRecElim isAllowedExternal isNonRecRecApp recMotiveIdxs? bucket declName
                exprFuel inCostedDecl inCostedPos false false false false res.env res.nextLetId
                res.expr
              return ()
            else
              pure (some (rHead, res.env, combinedArgs, res.nextLetId))
          else
            for (ra, raEnv) in res.remainingArgs do
              checkCostedExprAux lookupTypeDef? lookupInductInfo? lookupCtorArity? typeReturnsCostedFn functorSafeFn lookupOpHelper?
                argSpec? isRecElim isAllowedExternal isNonRecRecApp recMotiveIdxs? bucket declName
                exprFuel inCostedDecl false false false false false raEnv res.nextLetId ra
            match rHead with
            | .const c _ =>
              match costedCombinatorSpec? c with
              | some (arity, idxs) =>
                if combinedArgs.length == arity then
                  for idx in idxs do
                    if let some (valE, valEnv) := combinedArgs[idx]? then
                      checkCostedOpValue lookupTypeDef? lookupOpHelper? argSpec? isRecElim
                        isAllowedExternal isNonRecRecApp declName valEnv res.nextLetId valE
                else
                  throw (formatName declName ++
                    ": forbidden partially applied " ++ formatName c ++ " reference")
              | none =>
                if AcornArtifacts.nameEq c `Acorn.CostedWith.pure then
                  if bucket == .candidateExec then
                    throw (formatName declName ++
                      ": forbidden CostedWith.pure/Costed.pure in candidate module")
                  if combinedArgs.length == 3 then
                    if let some (valE, valEnv) := combinedArgs[2]? then
                      checkCostedOpValue lookupTypeDef? lookupOpHelper? argSpec? isRecElim
                        isAllowedExternal isNonRecRecApp declName valEnv res.nextLetId valE
                  else
                    throw (formatName declName ++
                      ": forbidden partially applied CostedWith.pure reference")
                else if AcornArtifacts.nameEq c `Acorn.Costed.pure then
                  if bucket == .candidateExec then
                    throw (formatName declName ++
                      ": forbidden CostedWith.pure/Costed.pure in candidate module")
                  if combinedArgs.length == 2 then
                    if let some (valE, valEnv) := combinedArgs[1]? then
                      checkCostedOpValue lookupTypeDef? lookupOpHelper? argSpec? isRecElim
                        isAllowedExternal isNonRecRecApp declName valEnv res.nextLetId valE
                  else
                    throw (formatName declName ++
                      ": forbidden partially applied Costed.pure reference")
                else if AcornArtifacts.nameEq c `Pure.pure then
                  match combinedArgs with
                  | (fE, _) :: _ =>
                    if !(functorSafeFn fE) then
                      if bucket == .candidateExec then
                        throw (formatName declName ++
                          ": forbidden Pure.pure on CostedWith or non-allowlisted functor")
                      if combinedArgs.length == 4 then
                        if let some (instE, instEnv) := combinedArgs[1]? then
                          unless isDirectCostedInstPureApp instE do
                            checkCostedOpValue lookupTypeDef? lookupOpHelper? argSpec? isRecElim
                              isAllowedExternal isNonRecRecApp declName instEnv res.nextLetId instE
                        if let some (valE, valEnv) := combinedArgs[3]? then
                          checkCostedOpValue lookupTypeDef? lookupOpHelper? argSpec? isRecElim
                            isAllowedExternal isNonRecRecApp declName valEnv res.nextLetId valE
                      else
                        throw (formatName declName ++
                          ": forbidden partially applied Pure.pure on non-allowlisted functor")
                  | [] => pure ()
            | _ => pure ()
            let allowHeadInRes :=
              !res.remainingArgs.isEmpty &&
              (match rHead with
                | .const c _ =>
                  (costedCombinatorSpec? c).isSome || isCostedPureName c
                | _ => false)
            checkCostedExprAux lookupTypeDef? lookupInductInfo? lookupCtorArity? typeReturnsCostedFn functorSafeFn lookupOpHelper?
              argSpec? isRecElim isAllowedExternal isNonRecRecApp recMotiveIdxs? bucket declName
              exprFuel inCostedDecl false false false false allowHeadInRes res.env res.nextLetId
              res.expr
            return ()
        | none =>
          if inCostedDecl && inCostedPos && atAppTop then
            let (head, args) := appHeadAndArgs (.app fn arg)
            pure (some (head, localEnv, args.map (·, localEnv), nextLetId))
          else
            pure none
      match appInfo? with
      | some (rHead, headEnv, pairedArgs, curNextLetId) =>
        let rawArgs := pairedArgs.map Prod.fst
        match rHead with
        | .const c _ =>
          if isCostedMkName c then
            throw (formatName declName ++
              ": forbidden direct CostedWith.mk/Costed.mk constructor reference")
          if isCostedValName c || isCostedElimName c then
            throw (formatName declName ++
              ": forbidden CostedWith/Costed escape " ++ formatName c ++
              " inside CostedWith declaration")
          if isCostedInstPureName c then
            throw (formatName declName ++ ": forbidden Acorn.CostedWith.instPure escape")
          if isForbiddenCostedOpLinearName c && !isLegacyV2CostedRatcheted declName c then
            throw (formatName declName ++ ": forbidden linear collection/scan primitive " ++
              formatName c ++ " in CostedWith position")
          match lookupOpHelper? c with
          | some _ =>
            let retCosted := match argSpec? c <|> fallbackArgSpec c with
              | some spec => spec.retReturnsCosted
              | none => false
            unless retCosted do
              checkCostedOpValue lookupTypeDef? lookupOpHelper? argSpec? isRecElim
                isAllowedExternal isNonRecRecApp declName headEnv curNextLetId (.const c [])
          | none =>
            let isCostedRecElim :=
              isRecElim c &&
              (isNonRecRecApp c rawArgs ||
                match recMotiveIdxs? c with
                | some idxs =>
                  !idxs.isEmpty &&
                  idxs.all fun mIdx =>
                    match rawArgs[mIdx]? with
                    | some m => motiveDirectlyReturnsCosted lookupTypeDef? m
                    | none => false
                | none => false)
            let isKnownCostedPosHead :=
              isCostedLibraryHead c ||
              isAllowedExternal c ||
              isCostedRecElim ||
              (isGetElemOpName c &&
                match rawArgs with
                | coll :: _ => containerIsSafeGetElem lookupTypeDef? coll
                | [] => false) ||
              isLegacyV2CostedRatcheted declName c
            unless isKnownCostedPosHead do
              throw (formatName declName ++ ": forbidden non-allowlisted external constant " ++
                formatName c ++ " in CostedWith position")
          if AcornArtifacts.nameEq c `Pure.mk then
            match rawArgs with
            | f :: _ =>
              unless functorSafeFn f do
                throw (formatName declName ++
                  ": forbidden Pure.mk targeting CostedWith or non-allowlisted functor")
            | [] => throw (formatName declName ++ ": forbidden bare Pure.mk")
          else if AcornArtifacts.nameEq c `Pure.pure then
            match rawArgs with
            | f :: _ =>
              if !(functorSafeFn f) then
                if bucket == .candidateExec then
                  throw (formatName declName ++
                    ": forbidden Pure.pure on CostedWith or non-allowlisted functor")
                if pairedArgs.length == 4 then
                  if let some (valE, valEnv) := pairedArgs[3]? then
                    checkCostedOpValue lookupTypeDef? lookupOpHelper? argSpec? isRecElim
                      isAllowedExternal isNonRecRecApp declName valEnv curNextLetId valE
                else
                  throw (formatName declName ++
                    ": forbidden partially applied Pure.pure on non-allowlisted functor")
            | [] =>
              if bucket == .candidateExec then
                throw (formatName declName ++ ": forbidden bare Pure.pure in candidate module")
          else
            match costedCombinatorSpec? c with
            | some (arity, idxs) =>
              if pairedArgs.length == arity then
                for idx in idxs do
                  if let some (valE, valEnv) := pairedArgs[idx]? then
                    checkCostedOpValue lookupTypeDef? lookupOpHelper? argSpec? isRecElim
                      isAllowedExternal isNonRecRecApp declName valEnv curNextLetId valE
              else
                throw (formatName declName ++
                  ": forbidden partially applied " ++ formatName c ++ " reference")
            | none =>
              if AcornArtifacts.nameEq c `Acorn.CostedWith.pure then
                if bucket == .candidateExec then
                  throw (formatName declName ++
                    ": forbidden CostedWith.pure/Costed.pure in candidate module")
                if pairedArgs.length == 3 then
                  if let some (valE, valEnv) := pairedArgs[2]? then
                    checkCostedOpValue lookupTypeDef? lookupOpHelper? argSpec? isRecElim
                      isAllowedExternal isNonRecRecApp declName valEnv curNextLetId valE
                else
                  throw (formatName declName ++
                    ": forbidden partially applied CostedWith.pure reference")
              else if AcornArtifacts.nameEq c `Acorn.Costed.pure then
                if bucket == .candidateExec then
                  throw (formatName declName ++
                    ": forbidden CostedWith.pure/Costed.pure in candidate module")
                if pairedArgs.length == 2 then
                  if let some (valE, valEnv) := pairedArgs[1]? then
                    checkCostedOpValue lookupTypeDef? lookupOpHelper? argSpec? isRecElim
                      isAllowedExternal isNonRecRecApp declName valEnv curNextLetId valE
                else
                  throw (formatName declName ++
                    ": forbidden partially applied Costed.pure reference")
          if AcornArtifacts.nameEq c `Pure.pure then
            let safeF := match rawArgs with
              | f :: _ => functorSafeFn f
              | [] => false
            for ((argE, argEnv), idx) in pairedArgs.zipIdx do
              if idx == 0 || idx == 2 then
                pure ()
              else if idx == 1 then
                let allowInst := !safeF && bucket != .candidateExec && pairedArgs.length == 4
                let directInst := allowInst && isDirectCostedInstPureApp argE
                if !directInst then
                  checkCostedOpValue lookupTypeDef? lookupOpHelper? argSpec? isRecElim
                    isAllowedExternal isNonRecRecApp declName argEnv curNextLetId argE
                checkCostedExprAux lookupTypeDef? lookupInductInfo? lookupCtorArity? typeReturnsCostedFn functorSafeFn lookupOpHelper?
                  argSpec? isRecElim isAllowedExternal isNonRecRecApp recMotiveIdxs? bucket
                  declName exprFuel inCostedDecl false false directInst false false argEnv
                  curNextLetId argE
              else if idx == 3 && safeF then
                let valIsCosted := match rawArgs[2]? with
                  | some aTy => typeReturnsCostedFn aTy
                  | none => false
                if valIsCosted then
                  checkCostedExprAux lookupTypeDef? lookupInductInfo? lookupCtorArity? typeReturnsCostedFn functorSafeFn
                    lookupOpHelper? argSpec? isRecElim isAllowedExternal isNonRecRecApp
                    recMotiveIdxs? bucket declName exprFuel inCostedDecl true false false false
                    false argEnv curNextLetId argE
                else
                  checkCostedOpValue lookupTypeDef? lookupOpHelper? argSpec? isRecElim
                    isAllowedExternal isNonRecRecApp declName argEnv curNextLetId argE
                  checkCostedExprAux lookupTypeDef? lookupInductInfo? lookupCtorArity? typeReturnsCostedFn functorSafeFn
                    lookupOpHelper? argSpec? isRecElim isAllowedExternal isNonRecRecApp
                    recMotiveIdxs? bucket declName exprFuel inCostedDecl false false false false
                    false argEnv curNextLetId argE
              else
                if idx != 3 then
                  checkCostedOpValue lookupTypeDef? lookupOpHelper? argSpec? isRecElim
                    isAllowedExternal isNonRecRecApp declName argEnv curNextLetId argE
                checkCostedExprAux lookupTypeDef? lookupInductInfo? lookupCtorArity? typeReturnsCostedFn functorSafeFn lookupOpHelper?
                  argSpec? isRecElim isAllowedExternal isNonRecRecApp recMotiveIdxs? bucket
                  declName exprFuel inCostedDecl false false false false false argEnv curNextLetId
                  argE
          else
            let roles := match argSpec? c <|> fallbackArgSpec c with
              | some spec => spec.paramRoles
              | none => []
            for ((argE, argEnv), idx) in pairedArgs.zipIdx do
              match resolveArgRole typeReturnsCostedFn roles rawArgs idx with
              | .erased => pure ()
              | .costed =>
                checkCostedExprAux lookupTypeDef? lookupInductInfo? lookupCtorArity? typeReturnsCostedFn functorSafeFn lookupOpHelper?
                  argSpec? isRecElim isAllowedExternal isNonRecRecApp recMotiveIdxs? bucket
                  declName exprFuel inCostedDecl true false false false false argEnv curNextLetId
                  argE
              | _ =>
                checkCostedOpValue lookupTypeDef? lookupOpHelper? argSpec? isRecElim
                  isAllowedExternal isNonRecRecApp declName argEnv curNextLetId argE
                checkCostedExprAux lookupTypeDef? lookupInductInfo? lookupCtorArity? typeReturnsCostedFn functorSafeFn lookupOpHelper?
                  argSpec? isRecElim isAllowedExternal isNonRecRecApp recMotiveIdxs? bucket
                  declName exprFuel inCostedDecl false false false false false argEnv curNextLetId
                  argE
        | .bvar bIdx =>
          let roles := match localBindingType? headEnv bIdx with
            | some bTy =>
              rolesFromFnType lookupTypeDef? typeReturnsCostedFn argSpec? pairedArgs.length bTy
                lookupInductInfo? lookupCtorArity?
            | none => []
          for ((argE, argEnv), idx) in pairedArgs.zipIdx do
            match resolveArgRole typeReturnsCostedFn roles rawArgs idx with
            | .erased => pure ()
            | .costed =>
              checkCostedExprAux lookupTypeDef? lookupInductInfo? lookupCtorArity? typeReturnsCostedFn functorSafeFn lookupOpHelper?
                argSpec? isRecElim isAllowedExternal isNonRecRecApp recMotiveIdxs? bucket declName
                exprFuel inCostedDecl true false false false false argEnv curNextLetId argE
            | _ =>
              checkCostedOpValue lookupTypeDef? lookupOpHelper? argSpec? isRecElim
                isAllowedExternal isNonRecRecApp declName argEnv curNextLetId argE
              checkCostedExprAux lookupTypeDef? lookupInductInfo? lookupCtorArity? typeReturnsCostedFn functorSafeFn lookupOpHelper?
                argSpec? isRecElim isAllowedExternal isNonRecRecApp recMotiveIdxs? bucket declName
                exprFuel inCostedDecl false false false false false argEnv curNextLetId argE
        | _ =>
          checkCostedExprAux lookupTypeDef? lookupInductInfo? lookupCtorArity? typeReturnsCostedFn functorSafeFn lookupOpHelper?
            argSpec? isRecElim isAllowedExternal isNonRecRecApp recMotiveIdxs? bucket declName
            exprFuel inCostedDecl true false false false false headEnv curNextLetId rHead
          for (argE, argEnv) in pairedArgs do
            checkCostedOpValue lookupTypeDef? lookupOpHelper? argSpec? isRecElim
              isAllowedExternal isNonRecRecApp declName argEnv curNextLetId argE
            checkCostedExprAux lookupTypeDef? lookupInductInfo? lookupCtorArity? typeReturnsCostedFn functorSafeFn lookupOpHelper?
              argSpec? isRecElim isAllowedExternal isNonRecRecApp recMotiveIdxs? bucket declName
              exprFuel inCostedDecl false false false false false argEnv curNextLetId argE
      | none =>
        let (head, args) := appHeadAndArgs (.app fn arg)
        match head with
        | .const c _ =>
          if AcornArtifacts.nameEq c `Pure.mk then
            match args with
            | f :: _ =>
              unless functorSafeFn f do
                throw (formatName declName ++
                  ": forbidden Pure.mk targeting CostedWith or non-allowlisted functor")
            | [] =>
              throw (formatName declName ++ ": forbidden bare Pure.mk")
          else if AcornArtifacts.nameEq c `Pure.pure && bucket == .candidateExec then
            match args with
            | f :: _ =>
              unless functorSafeFn f do
                throw (formatName declName ++
                  ": forbidden Pure.pure on CostedWith or non-allowlisted functor")
            | [] =>
              throw (formatName declName ++ ": forbidden bare Pure.pure in candidate module")
          else if AcornArtifacts.nameEq c `Pure.pure && !allowBarePureHead then
            match args with
            | f :: _ =>
              if !(functorSafeFn f) then
                if args.length == 4 then
                  if let some instArg := args[1]? then
                    unless isDirectCostedInstPureApp instArg do
                      checkCostedOpValue lookupTypeDef? lookupOpHelper? argSpec? isRecElim
                        isAllowedExternal isNonRecRecApp declName localEnv nextLetId instArg
                  checkCostedOpValue lookupTypeDef? lookupOpHelper? argSpec? isRecElim
                    isAllowedExternal isNonRecRecApp declName localEnv nextLetId arg
                else
                  throw (formatName declName ++
                    ": forbidden partially applied Pure.pure on non-allowlisted functor")
            | [] => pure ()
        | _ => pure ()
        let (skipNonCostedApp, argIsErased) := match head with
          | .const c _ =>
            match argSpec? c <|> fallbackArgSpec c with
            | some spec =>
              if spec.retIsProp then (true, true)
              else
                let isEr := match spec.paramRoles[args.length - 1]? with
                  | some .erased => true
                  | _ => false
                (false, isEr)
            | none => (false, false)
          | _ => (false, false)
        if skipNonCostedApp then
          return ()
        let fnAllowCostedOp ←
          if allowCostedOpHead then
            pure true
          else
            match head with
            | .const c _ =>
              match costedCombinatorSpec? c with
              | some (arity, idxs) =>
                if args.length == arity then
                  for idx in idxs do
                    if let some valArg := args[idx]? then
                      checkCostedOpValue lookupTypeDef? lookupOpHelper? argSpec? isRecElim
                        isAllowedExternal isNonRecRecApp declName localEnv nextLetId valArg
                  pure true
                else
                  throw (formatName declName ++
                    ": forbidden partially applied " ++ formatName c ++ " reference")
              | none =>
                if AcornArtifacts.nameEq c `Acorn.CostedWith.pure then
                  if args.length == 3 then
                    checkCostedOpValue lookupTypeDef? lookupOpHelper? argSpec? isRecElim
                      isAllowedExternal isNonRecRecApp declName localEnv nextLetId arg
                    pure true
                  else
                    throw (formatName declName ++
                      ": forbidden partially applied CostedWith.pure reference")
                else if AcornArtifacts.nameEq c `Acorn.Costed.pure then
                  if args.length == 2 then
                    checkCostedOpValue lookupTypeDef? lookupOpHelper? argSpec? isRecElim
                      isAllowedExternal isNonRecRecApp declName localEnv nextLetId arg
                    pure true
                  else
                    throw (formatName declName ++
                      ": forbidden partially applied Costed.pure reference")
                else pure false
            | _ => pure false
        let headIsPurePure := match head with
          | .const c _ => AcornArtifacts.nameEq c `Pure.pure
          | _ => false
        let headIsPureOrMk := headIsPurePure || match head with
          | .const c _ => AcornArtifacts.nameEq c `Pure.mk
          | _ => false
        let fnAllowPureInstSpine :=
          bucket != .candidateExec && headIsPurePure &&
          (if allowPureInstSpine then
            args.length == 3
          else
            !allowBarePureHead && args.length == 4)
        let argIsDirectInstPure :=
          allowPureInstSpine && bucket != .candidateExec && headIsPurePure && args.length == 2 &&
          isDirectCostedInstPureApp arg
        let fnAllowInst := allowDirectInstPure &&
          (match head with | .const c _ => isCostedInstPureName c | _ => false)
        checkCostedExprAux lookupTypeDef? lookupInductInfo? lookupCtorArity? typeReturnsCostedFn functorSafeFn lookupOpHelper?
          argSpec? isRecElim isAllowedExternal isNonRecRecApp recMotiveIdxs? bucket declName
          exprFuel inCostedDecl false headIsPureOrMk fnAllowInst fnAllowPureInstSpine
          fnAllowCostedOp localEnv nextLetId fn
        checkCostedExprAux lookupTypeDef? lookupInductInfo? lookupCtorArity? typeReturnsCostedFn functorSafeFn lookupOpHelper?
          argSpec? isRecElim isAllowedExternal isNonRecRecApp recMotiveIdxs? bucket declName
          exprFuel (if argIsErased then false else inCostedDecl) false false argIsDirectInstPure
          false false localEnv nextLetId arg

def checkCostedDeclClosedSubset (lookupDef? : Name → Option Lean.Expr)
    (argSpec? : Name → Option DeclArgSpec) (isAllowedExternal : Name → Bool)
    (inCostedDecl : Bool) (bucket : ExecPackageBucket) (declName : Name)
    (e : Lean.Expr) : Except String Unit :=
  checkCostedExprAux lookupDef? (fun _ => none) (fun _ => none)
    (typeReturnsCosted lookupDef? (fun _ => none))
    (functorIsSafeNonCosted lookupDef?) lookupDef? argSpec?
    isKernelRecursionEliminator isAllowedExternal (fun _ _ => false) syntheticRecMotiveIdxs?
    bucket declName 2048 inCostedDecl inCostedDecl false false false false [] 0 e

def checkCostedDeclClosedSubsetWithInducts (lookupDef? : Name → Option Lean.Expr)
    (lookupInductInfo? : Name → Option InductLookup)
    (argSpec? : Name → Option DeclArgSpec) (isAllowedExternal : Name → Bool)
    (inCostedDecl : Bool) (bucket : ExecPackageBucket) (declName : Name)
    (e : Lean.Expr) : Except String Unit :=
  checkCostedExprAux lookupDef? lookupInductInfo? (fun _ => none)
    (typeReturnsCosted lookupDef? lookupInductInfo?)
    (functorIsSafeNonCosted lookupDef?) lookupDef? argSpec?
    isKernelRecursionEliminator isAllowedExternal (fun _ _ => false) syntheticRecMotiveIdxs?
    bucket declName 2048 inCostedDecl inCostedDecl false false false false [] 0 e

def checkCostedDeclClosedSubsetWithRec
    (lookupTypeDef? lookupOpHelper? : Name → Option Lean.Expr)
    (isNonRecRecApp : Name → List Lean.Expr → Bool) (bucket : ExecPackageBucket)
    (declName : Name) (e : Lean.Expr) : Except String Unit :=
  checkCostedExprAux lookupTypeDef? (fun _ => none) (fun _ => none)
    (typeReturnsCosted lookupTypeDef? (fun _ => none))
    (functorIsSafeNonCosted lookupTypeDef?) lookupOpHelper? (fun _ => none)
    isKernelRecursionEliminator isAllowedSyntheticExternal isNonRecRecApp syntheticRecMotiveIdxs?
    bucket declName 2048 true true false false false false [] 0 e

def checkCostedExprClosedSubsetWithPropMask (lookupDef? : Name → Option Lean.Expr)
    (propArgMask? : Name → Option (Bool × List Bool))
    (bucket : ExecPackageBucket) (declName : Name) (e : Lean.Expr) : Except String Unit :=
  checkCostedExprAux lookupDef? (fun _ => none) (fun _ => none)
    (typeReturnsCosted lookupDef? (fun _ => none))
    (functorIsSafeNonCosted lookupDef?) lookupDef? (argSpecFromPropMask propArgMask?)
    isKernelRecursionEliminator isAllowedSyntheticExternal (fun _ _ => false)
    syntheticRecMotiveIdxs? bucket declName 2048 true true false false false false [] 0 e

def checkCostedExprClosedSubset (lookupDef? : Name → Option Lean.Expr)
    (bucket : ExecPackageBucket) (declName : Name) (e : Lean.Expr) : Except String Unit :=
  checkCostedExprClosedSubsetWithPropMask lookupDef? (fun _ => none) bucket declName e


def exprReducesToSortAux (lookupDef? : Name → Option Lean.Expr) :
    Nat → List Name → Lean.Expr → Bool
  | 0, _, _ => true
  | fuel + 1, visited, e =>
    let core := stripMData (forallReturnType e)
    match core with
    | .sort _ => true
    | .lam _ _ body _ => exprReducesToSortAux lookupDef? fuel visited body
    | .letE _ _ val body _ =>
      exprReducesToSortAux lookupDef? fuel visited (substBVarsAt 1 [val] true 0 body)
    | _ =>
      let (head, args) := appHeadAndArgs core
      match head with
      | .lam _ _ _ _ =>
        if args.isEmpty then false
        else
          let (k, inner) := peelMaxLams args.length head
          let inst := substBVarsAt k (args.take k) true 0 inner
          let reduced := (args.drop k).foldl Lean.Expr.app inst
          exprReducesToSortAux lookupDef? fuel visited reduced
      | .letE _ _ val body _ =>
        let inst := substBVarsAt 1 [val] true 0 body
        exprReducesToSortAux lookupDef? fuel visited (args.foldl Lean.Expr.app inst)
      | .const c _ =>
        match lookupDef? c with
        | some body =>
          let (k, inner) := peelMaxLams args.length body
          let isProjBVar := match inner with | .bvar _ => true | _ => false
          if !isProjBVar && visited.any (AcornArtifacts.nameEq · c) then false
          else
            let inst := if k == 0 then inner else substBVarsAt k (args.take k) true 0 inner
            let reduced := (args.drop k).foldl Lean.Expr.app inst
            let visited' := if isProjBVar then visited else c :: visited
            exprReducesToSortAux lookupDef? fuel visited' reduced
        | none => false
      | _ => false

def exprReducesToSort (lookupDef? : Name → Option Lean.Expr) (e : Lean.Expr) : Bool :=
  exprReducesToSortAux lookupDef? 16 [] e

def exprMentionsSortGeTwoAux
    (lookupEnvDef? : Name → Option (Lean.Expr × Lean.Expr))
    (lookupInductInfo? : Name → Option InductLookup)
    (lookupCtorArity? : Name → Option (Nat × Nat))
    (isProjFn : Name → Bool) :
    Nat → List Name → Lean.Expr → Bool
  | 0, _, _ => true
  | fuel + 1, visited, e =>
    match stripForallAndLam e with
    | .sort l => levelGeTwo l
    | .letE _ _ val body _ =>
      exprMentionsSortGeTwoAux lookupEnvDef? lookupInductInfo? lookupCtorArity? isProjFn
        fuel visited (substBVarsAt 1 [val] true 0 body)
    | core =>
      let (head, args) := appHeadAndArgs core
      match head with
      | .lam _ _ _ _ =>
        if args.isEmpty then false
        else
          let (k, inner) := peelMaxLams args.length head
          let inst := substBVarsAt k (args.take k) true 0 inner
          let reduced := (args.drop k).foldl Lean.Expr.app inst
          exprMentionsSortGeTwoAux lookupEnvDef? lookupInductInfo? lookupCtorArity? isProjFn
            fuel visited reduced
      | .letE _ _ val body _ =>
        let inst := substBVarsAt 1 [val] true 0 body
        exprMentionsSortGeTwoAux lookupEnvDef? lookupInductInfo? lookupCtorArity? isProjFn
          fuel visited (args.foldl Lean.Expr.app inst)
      | .const c _ =>
        if isKnownNonCostedPropOrBoolHead c || isKnownSmallScalarTypeName c then false
        else if AcornArtifacts.nameEq c `Subtype || AcornArtifacts.nameEq c `Vector then
          match args with
          | a :: _ =>
            exprMentionsSortGeTwoAux lookupEnvDef? lookupInductInfo? lookupCtorArity? isProjFn
              fuel visited a
          | [] => false
        else
          match lookupEnvDef? c with
          | some (cTy, body) =>
            if exprIsProp (forallReturnType cTy) then false
            else if (isProjFn c && !isCostedValName c) ||
                exprMentionsSortGeTwoAux lookupEnvDef? lookupInductInfo? lookupCtorArity?
                  isProjFn fuel visited cTy then
              let (k, inner) := peelMaxLams args.length body
              let isProjBVar := match inner with | .bvar _ => true | _ => false
              if !isProjBVar && visited.any (AcornArtifacts.nameEq · c) then false
              else
                let inst := if k == 0 then inner else substBVarsAt k (args.take k) true 0 inner
                let reduced := (args.drop k).foldl Lean.Expr.app inst
                let visited' := if isProjBVar then visited else c :: visited
                exprMentionsSortGeTwoAux lookupEnvDef? lookupInductInfo? lookupCtorArity?
                  isProjFn fuel visited' reduced
            else
              args.any
                (exprMentionsSortGeTwoAux lookupEnvDef? lookupInductInfo? lookupCtorArity?
                  isProjFn fuel visited)
          | none =>
            match lookupInductInfo? c with
            | some .propHead => false
            | some (.induct isProp numParams ctorFields) =>
              if isProp then false
              else if args.any
                  (exprMentionsSortGeTwoAux lookupEnvDef? lookupInductInfo? lookupCtorArity?
                    isProjFn fuel visited) then
                true
              else if visited.any (AcornArtifacts.nameEq · c) then false
              else
                let paramArgs := args.take numParams
                ctorFields.any fun fields =>
                  (fields.zipIdx).any fun (fTy, j) =>
                    let instTy :=
                      if numParams == 0 || paramArgs.isEmpty then fTy
                      else substBVarsAt numParams paramArgs false j fTy
                    exprMentionsSortGeTwoAux lookupEnvDef? lookupInductInfo? lookupCtorArity?
                      isProjFn fuel (c :: visited) instTy
            | _ =>
              args.any
                (exprMentionsSortGeTwoAux lookupEnvDef? lookupInductInfo? lookupCtorArity?
                  isProjFn fuel visited)
      | .proj structName idx s =>
        let projLookup (n : Name) : Option Lean.Expr :=
          match lookupEnvDef? n with
          | some (nTy, nVal) => if exprIsProp (forallReturnType nTy) then none else some nVal
          | none => none
        match reduceProjFieldAux projLookup lookupCtorArity? fuel visited structName idx s
            args with
        | some fieldExpr =>
          exprMentionsSortGeTwoAux lookupEnvDef? lookupInductInfo? lookupCtorArity? isProjFn
            fuel visited fieldExpr
        | none =>
          exprMentionsSortGeTwoAux lookupEnvDef? lookupInductInfo? lookupCtorArity? isProjFn
            fuel visited s ||
            args.any
              (exprMentionsSortGeTwoAux lookupEnvDef? lookupInductInfo? lookupCtorArity? isProjFn
                fuel visited)
      | .bvar _ | .fvar _ =>
        args.any
          (exprMentionsSortGeTwoAux lookupEnvDef? lookupInductInfo? lookupCtorArity? isProjFn
            fuel visited)
      | _ => false

def peelForallsAndLamsHighSort
    (lookupEnvDef? : Name → Option (Lean.Expr × Lean.Expr))
    (lookupInductInfo? : Name → Option InductLookup)
    (lookupCtorArity? : Name → Option (Nat × Nat))
    (isProjFn : Name → Bool)
    (domFuel : Nat) (highSortVars : List Nat) : Lean.Expr → List Nat × Lean.Expr
  | .mdata _ inner =>
    peelForallsAndLamsHighSort lookupEnvDef? lookupInductInfo? lookupCtorArity? isProjFn
      domFuel highSortVars inner
  | .forallE _ dom body _ =>
    let domIsHigh :=
      exprHasAnyBVar highSortVars dom ||
      exprMentionsSortGeTwoAux lookupEnvDef? lookupInductInfo? lookupCtorArity? isProjFn
        domFuel [] dom
    let shifted := if highSortVars.isEmpty then [] else highSortVars.map (· + 1)
    let nextHigh := if domIsHigh then 0 :: shifted else shifted
    peelForallsAndLamsHighSort lookupEnvDef? lookupInductInfo? lookupCtorArity? isProjFn
      domFuel nextHigh body
  | .lam _ _ body _ =>
    let shifted := if highSortVars.isEmpty then [] else highSortVars.map (· + 1)
    peelForallsAndLamsHighSort lookupEnvDef? lookupInductInfo? lookupCtorArity? isProjFn
      domFuel shifted body
  | other => (highSortVars, other)

def isTypeOrContainerTypeAux
    (lookupEnvDef? : Name → Option (Lean.Expr × Lean.Expr))
    (lookupInductInfo? : Name → Option InductLookup)
    (lookupCtorArity? : Name → Option (Nat × Nat))
    (isProjFn : Name → Bool) :
    Nat → List Name → List Nat → Lean.Expr → Bool
  | 0, _, _, _ => true
  | fuel + 1, visited, highSortVars, e =>
    let (highSortVars, stripped) :=
      peelForallsAndLamsHighSort lookupEnvDef? lookupInductInfo? lookupCtorArity? isProjFn
        fuel highSortVars e
    match stripped with
    | .sort .zero => false
    | .sort _ => true
    | .letE _ _ val body _ =>
      isTypeOrContainerTypeAux lookupEnvDef? lookupInductInfo? lookupCtorArity? isProjFn
        fuel visited highSortVars (substBVarsAt 1 [val] true 0 body)
    | core =>
      let (head, args) := appHeadAndArgs core
      match head with
      | .const c _ =>
        if isKnownNonCostedPropOrBoolHead c || isKnownSmallScalarTypeName c then false
        else if AcornArtifacts.nameEq c `Subtype || AcornArtifacts.nameEq c `Vector then
          match args with
          | a :: _ =>
            isTypeOrContainerTypeAux lookupEnvDef? lookupInductInfo? lookupCtorArity? isProjFn
              fuel visited highSortVars a
          | [] => false
        else
          match subtypeValSortResult? c args with
          | some b => b
          | none =>
            match lookupEnvDef? c with
            | some (cTy, body) =>
              if exprIsProp (forallReturnType cTy) then false
              else if (isProjFn c && !isCostedValName c) ||
                  isTypeOrContainerTypeAux lookupEnvDef? lookupInductInfo? lookupCtorArity?
                    isProjFn fuel visited [] cTy then
                let (k, inner) := peelMaxLams args.length body
                let isProjBVar := match inner with | .bvar _ => true | _ => false
                if !isProjBVar && visited.any (AcornArtifacts.nameEq · c) then false
                else
                  let inst := if k == 0 then inner else substBVarsAt k (args.take k) true 0 inner
                  let reduced := (args.drop k).foldl Lean.Expr.app inst
                  let visited' := if isProjBVar then visited else c :: visited
                  isTypeOrContainerTypeAux lookupEnvDef? lookupInductInfo? lookupCtorArity?
                    isProjFn fuel visited' highSortVars reduced
              else
                args.any
                  (isTypeOrContainerTypeAux lookupEnvDef? lookupInductInfo? lookupCtorArity?
                    isProjFn fuel visited highSortVars)
            | none =>
              match lookupInductInfo? c with
              | some .propHead => false
              | some (.induct isProp numParams ctorFields) =>
                if isProp then false
                else if args.any
                    (isTypeOrContainerTypeAux lookupEnvDef? lookupInductInfo? lookupCtorArity?
                      isProjFn fuel visited highSortVars) then
                  true
                else if visited.any (AcornArtifacts.nameEq · c) then false
                else
                  let paramArgs := args.take numParams
                  ctorFields.any fun fields =>
                    (fields.zipIdx).any fun (fTy, j) =>
                      let instTy :=
                        if numParams == 0 || paramArgs.isEmpty then fTy
                        else substBVarsAt numParams paramArgs false j fTy
                      isTypeOrContainerTypeAux lookupEnvDef? lookupInductInfo? lookupCtorArity?
                        isProjFn fuel (c :: visited)
                        (if j == 0 then highSortVars else highSortVars.map (· + j)) instTy
              | _ =>
                args.any
                  (isTypeOrContainerTypeAux lookupEnvDef? lookupInductInfo? lookupCtorArity?
                    isProjFn fuel visited highSortVars)
      | .lam _ _ _ _ =>
        if args.isEmpty then false
        else
          let (k, inner) := peelMaxLams args.length head
          let inst := substBVarsAt k (args.take k) true 0 inner
          let reduced := (args.drop k).foldl Lean.Expr.app inst
          isTypeOrContainerTypeAux lookupEnvDef? lookupInductInfo? lookupCtorArity? isProjFn
            fuel visited highSortVars reduced
      | .letE _ _ val body _ =>
        let inst := substBVarsAt 1 [val] true 0 body
        isTypeOrContainerTypeAux lookupEnvDef? lookupInductInfo? lookupCtorArity? isProjFn
          fuel visited highSortVars (args.foldl Lean.Expr.app inst)
      | .proj structName idx s =>
        let projLookup (n : Name) : Option Lean.Expr :=
          match lookupEnvDef? n with
          | some (nTy, nVal) => if exprIsProp (forallReturnType nTy) then none else some nVal
          | none => none
        match reduceProjFieldAux projLookup lookupCtorArity? fuel visited structName idx s
            args with
        | some fieldExpr =>
          isTypeOrContainerTypeAux lookupEnvDef? lookupInductInfo? lookupCtorArity? isProjFn
            fuel visited highSortVars fieldExpr
        | none =>
          isTypeOrContainerTypeAux lookupEnvDef? lookupInductInfo? lookupCtorArity? isProjFn
            fuel visited highSortVars s ||
            args.any
              (isTypeOrContainerTypeAux lookupEnvDef? lookupInductInfo? lookupCtorArity? isProjFn
                fuel visited highSortVars)
      | .bvar i =>
        highSortVars.any (· == i) ||
          args.any
            (isTypeOrContainerTypeAux lookupEnvDef? lookupInductInfo? lookupCtorArity? isProjFn
              fuel visited highSortVars)
      | .fvar _ =>
        args.any
          (isTypeOrContainerTypeAux lookupEnvDef? lookupInductInfo? lookupCtorArity? isProjFn
            fuel visited highSortVars)
      | _ => false

def isTypeOrContainerDefType
    (lookupEnvDef? : Name → Option (Lean.Expr × Lean.Expr))
    (lookupInductInfo? : Name → Option InductLookup)
    (lookupCtorArity? : Name → Option (Nat × Nat) := fun _ => none)
    (isProjFn : Name → Bool := fun _ => false)
    (ty : Lean.Expr) : Bool :=
  if exprIsProp (forallReturnType ty) then false
  else
    exprReducesToSort (fun n => (lookupEnvDef? n).map Prod.snd) ty ||
    isTypeOrContainerTypeAux lookupEnvDef? lookupInductInfo? lookupCtorArity? isProjFn 16 [] [] ty

def lookupTypeDefWith
    (lookupEnvDef? : Name → Option (Lean.Expr × Lean.Expr))
    (lookupInductInfo? : Name → Option InductLookup)
    (lookupCtorArity? : Name → Option (Nat × Nat) := fun _ => none)
    (isProjFn : Name → Bool := fun _ => false)
    (n : Name) : Option Lean.Expr :=
  match lookupEnvDef? n with
  | some (ty, val) =>
    if exprIsProp (forallReturnType ty) then none
    else if isProjFn n && !isCostedValName n then some val
    else if isTypeOrContainerDefType lookupEnvDef? lookupInductInfo? lookupCtorArity? isProjFn ty
        then
      some val
    else none
  | none => none



def syntheticCostedLookup (n : Name) : Option Lean.Expr :=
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


end AcornNativeRuntimeResources
