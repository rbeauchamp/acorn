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
  let some index := env.constants.map₁.findConstModIdxCached? name
    | throw (IO.userError s!"{name}: no compiled declaration owner")
  let some imported := env.header.modules[index]?
    | throw (IO.userError s!"{name}: invalid compiled owner index")
  return imported.module

private def irOwnerOf (env : Environment) (name : Name) : IO Name := do
  let some index := env.constants.map₁.findConstModIdxCached? name <|>
      env.toKernelEnv.importedExtraConsts.findExtraModIdxCached? name
    | throw (IO.userError s!"{name}: no compiled declaration owner")
  let some imported := env.header.modules[index]?
    | throw (IO.userError s!"{name}: invalid compiled owner index")
  return imported.module

private def toNameSet (xs : Array Name) : NameSet :=
  xs.foldl (fun s n => s.insert n) ({} : NameSet)

private def executionClosureSet (env : Environment) (maintained : NameSet) (imports : NameSet) :
    IO NameSet := do
  let mut pending := #[`main]
  let mut seen : NameSet := {}
  while !pending.isEmpty do
    let some name := pending.back? | throw (IO.userError "lost IR work item")
    pending := pending.pop
    if seen.contains name then continue
    seen := seen.insert name
    let owner ← irOwnerOf env name
    require (imports.contains owner) s!"{name}: IR reference outside entry import closure: {owner}"
    unless maintained.contains owner do continue
    let some declaration := IR.findEnvDecl env name
      | throw (IO.userError s!"{owner}: missing compiler IR for {name}")
    require (!declaration.isExtern) s!"{owner}: external replacement for {name}"
    require declaration.getInfo.sorryDep?.isNone s!"{owner}: admitted hole in compiled {name}"
    pending := pending ++ IR.collectUsedDecls env [declaration]
  return seen

def executionClosure (env : Environment) (maintained : Array Name) (imports : NameSet) :
    IO NameSet :=
  executionClosureSet env (toNameSet maintained) imports

private def entryContractSet (env : Environment) (maintained : NameSet) (owner : Name)
    (imports : NameSet) : IO Unit := do
  let contracts := AcornOwnership.entryUses.filter (·.1 == owner)
  require (contracts.size == 1) s!"{owner}: missing or duplicate entry contract"
  let some (_, required) := contracts[0]? | throw (IO.userError "entry contract disappeared")
  require (!required.isEmpty) s!"{owner}: empty execution contract"
  let reachable ← executionClosureSet env maintained imports
  let missing := required.filter (!reachable.contains ·)
  require missing.isEmpty s!"{owner}: native main no longer reaches {missing}"

def entryContract (env : Environment) (maintained : Array Name) (owner : Name)
    (imports : NameSet) : IO Unit :=
  entryContractSet env (toNameSet maintained) owner imports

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

private def anchorSet (env : Environment) (maintained : NameSet)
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
  require (theoremInfo.type.foldConsts false fun c found => found || c == implementation)
    s!"{theoremName}: statement no longer refers to {implementation}"

def anchor (env : Environment) (maintained : Array Name)
    (proofOwner theoremName implementation : Name) : IO Unit :=
  anchorSet env (toNameSet maintained) proofOwner theoremName implementation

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

@[expose] def stripBindersAux (stack : List (Option Expr)) : Expr → List (Option Expr) × Expr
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

inductive FormatEnv where
  | nil
  | cons (val? : Option (Expr × FormatEnv)) (tail : FormatEnv)

@[expose] def FormatEnv.get? : FormatEnv → Nat → Option (Option (Expr × FormatEnv))
  | .nil, _ => none
  | .cons v _, 0 => some v
  | .cons _ t, n + 1 => t.get? n

@[expose] def stripMData : Expr → Expr
  | .mdata _ inner => stripMData inner
  | e => e

@[expose] def appHeadAndArgsAux : Expr → List Expr → Expr × List Expr
  | .mdata _ inner, acc => appHeadAndArgsAux inner acc
  | .app fn arg, acc => appHeadAndArgsAux fn (arg :: acc)
  | head, acc => (head, acc)

@[expose] def appHeadAndArgs (e : Expr) : Expr × List Expr :=
  appHeadAndArgsAux e []

@[expose] def stripBindersEnvAux (env : FormatEnv) : Expr → FormatEnv × Expr
  | .mdata _ body => stripBindersEnvAux env body
  | .lam _ _ body _ => stripBindersEnvAux (.cons none env) body
  | .letE _ _ val body _ => stripBindersEnvAux (.cons (some (val, env)) env) body
  | e => (env, e)

@[expose] def resolveLetClosureAux : Nat → Expr → FormatEnv → Option (Expr × FormatEnv)
  | 0, _, _ => none
  | fuel + 1, e, env =>
    match e with
    | .mdata _ inner => resolveLetClosureAux fuel inner env
    | .letE _ _ val body _ => resolveLetClosureAux fuel body (.cons (some (val, env)) env)
    | .bvar idx =>
      match env.get? idx with
      | some (some (val, valEnv)) => resolveLetClosureAux fuel val valEnv
      | _ => none
    | other => some (other, env)

@[expose] def resolveLetHeadEnvAux : Nat → Expr → FormatEnv → Option Name
  | 0, _, _ => none
  | fuel + 1, e, env =>
    match e with
    | .mdata _ inner => resolveLetHeadEnvAux fuel inner env
    | .letE _ _ val body _ => resolveLetHeadEnvAux fuel body (.cons (some (val, env)) env)
    | other =>
      match (appHeadAndArgs other).1 with
      | .const n _ => some n
      | .bvar idx =>
        match env.get? idx with
        | some (some (val, valEnv)) => resolveLetHeadEnvAux fuel val valEnv
        | _ => none
      | _ => none

@[expose] def isEnvelopeTargetHead (c : Name) : Bool :=
  AcornModuleInventory.nameEq c `Acorn.Checkpoint.EnvelopeSpec ||
    AcornModuleInventory.nameEq c `Acorn.Checkpoint.Format.BoundedExact ||
    AcornModuleInventory.nameEq c `Acorn.Checkpoint.Codec.BoundedCanonical

@[expose] def returnHeadNameResolvedAux (lookupDef? : Name → Option Expr) :
    Nat → List Name → Expr → FormatEnv → List (Expr × FormatEnv) → Option Name
  | 0, _, _, _, _ => none
  | fuel + 1, visited, e, env, pending =>
    match e with
    | .mdata _ inner => returnHeadNameResolvedAux lookupDef? fuel visited inner env pending
    | .forallE _ _ body _ =>
      if pending.isEmpty then
        returnHeadNameResolvedAux lookupDef? fuel visited body (.cons none env) []
      else
        none
    | .letE _ _ val body _ =>
      returnHeadNameResolvedAux lookupDef? fuel visited body (.cons (some (val, env)) env) pending
    | .app fn arg =>
      returnHeadNameResolvedAux lookupDef? fuel visited fn env ((arg, env) :: pending)
    | .lam _ _ body _ =>
      match pending with
      | argClo :: rest =>
        returnHeadNameResolvedAux lookupDef? fuel visited body (.cons (some argClo) env) rest
      | [] => none
    | .bvar idx =>
      match env.get? idx with
      | some (some (val, valEnv)) =>
        returnHeadNameResolvedAux lookupDef? fuel visited val valEnv pending
      | _ => none
    | .const c _ =>
      if isEnvelopeTargetHead c then
        some c
      else if visited.any (AcornModuleInventory.nameEq · c) then
        some c
      else
        match lookupDef? c with
        | some body =>
          returnHeadNameResolvedAux lookupDef? fuel (c :: visited) body .nil pending
        | none => some c
    | _ => none

@[expose] def returnHeadNameResolved (lookupDef? : Name → Option Expr) (type : Expr) : Option Name :=
  returnHeadNameResolvedAux lookupDef? 24 [] type .nil []

@[expose] def extractRawNatLitAux : Nat → Expr → Option Nat
  | 0, _ => none
  | fuel + 1, e =>
    match stripMData e with
    | .lit (.natVal n) => some n
    | other =>
      match appHeadAndArgs other with
      | (.const c _, []) =>
        if AcornModuleInventory.nameEq c `Nat.zero then some 0 else none
      | (.const c _, [ty, rawN, inst]) =>
        if AcornModuleInventory.nameEq c `OfNat.ofNat then
          match stripMData ty with
          | .const tyC _ =>
            if AcornModuleInventory.nameEq tyC `Nat then
              match extractRawNatLitAux fuel rawN, appHeadAndArgs inst with
              | some n, (.const instC _, [rawM]) =>
                if AcornModuleInventory.nameEq instC `instOfNatNat &&
                    extractRawNatLitAux fuel rawM == some n then
                  some n
                else
                  none
              | _, _ => none
            else
              none
          | _ => none
        else
          none
      | _ => none

@[expose] def extractUInt64LitAux (lookupDef? : Name → Option Expr) :
    Nat → List Name → Expr → FormatEnv → Option UInt64
  | 0, _, _, _ => none
  | fuel + 1, visited, e, env =>
    match e with
    | .mdata _ inner => extractUInt64LitAux lookupDef? fuel visited inner env
    | .letE _ _ val body _ =>
      extractUInt64LitAux lookupDef? fuel visited body (.cons (some (val, env)) env)
    | .bvar idx =>
      match env.get? idx with
      | some (some (val, valEnv)) => extractUInt64LitAux lookupDef? fuel visited val valEnv
      | _ => none
    | other =>
      match appHeadAndArgs other with
      | (.const c _, args) =>
        if AcornModuleInventory.nameEq c `OfNat.ofNat then
          match args with
          | [ty, rawN, inst] =>
            match stripMData ty with
            | .const tyC _ =>
              if AcornModuleInventory.nameEq tyC `UInt64 then
                match extractRawNatLitAux 8 rawN, appHeadAndArgs inst with
                | some n, (.const instC _, [rawM]) =>
                  if AcornModuleInventory.nameEq instC `UInt64.instOfNat &&
                      extractRawNatLitAux 8 rawM == some n then
                    some (UInt64.ofNat n)
                  else
                    none
                | _, _ => none
              else
                none
            | _ => none
          | _ => none
        else if AcornModuleInventory.nameEq c `UInt64.ofNat ||
            AcornModuleInventory.nameEq c `Nat.toUInt64 then
          match args with
          | [rawN] => (extractRawNatLitAux 8 rawN).map UInt64.ofNat
          | _ => none
        else if AcornModuleInventory.nameEq c `UInt64.ofNatLT then
          match args with
          | [rawN, _] =>
            match extractRawNatLitAux 8 rawN with
            | some n => if n < UInt64.size then some (UInt64.ofNat n) else none
            | none => none
          | _ => none
        else if AcornModuleInventory.nameEq c `UInt64.ofBitVec then
          match args with
          | [bvExpr] =>
            match appHeadAndArgs bvExpr with
            | (.const bvC _, [wExpr, rawN]) =>
              if AcornModuleInventory.nameEq bvC `BitVec.ofNat &&
                  extractRawNatLitAux 8 wExpr == some 64 then
                (extractRawNatLitAux 8 rawN).map UInt64.ofNat
              else
                none
            | _ => none
          | _ => none
        else if args.isEmpty then
          if visited.any (AcornModuleInventory.nameEq · c) then
            none
          else
            match lookupDef? c with
            | some body => extractUInt64LitAux lookupDef? fuel (c :: visited) body .nil
            | none => none
        else
          none
      | _ => none

@[expose] def extractEnvelopeSpecTagsPure (lookupDef? : Name → Option Expr)
    (specDecl : Name) (specValue : Expr) : Except String (UInt64 × UInt64) := do
  let (env, body) := stripBindersEnvAux .nil specValue
  let some (body', env') := resolveLetClosureAux 64 body env
    | throw s!"envelope-spec audit: {specDecl} failed to resolve EnvelopeSpec body"
  let (head, args) := appHeadAndArgs body'
  match head with
  | .const c _ =>
    unless AcornModuleInventory.nameEq c `Acorn.Checkpoint.EnvelopeSpec.mk do
      throw s!"envelope-spec audit: {specDecl} does not construct EnvelopeSpec.mk directly"
  | _ =>
    throw s!"envelope-spec audit: {specDecl} does not construct EnvelopeSpec.mk directly"
  match args with
  | [famExpr, _, tagExpr, _, _, _, _] =>
    let some fam := extractUInt64LitAux lookupDef? 32 [] famExpr env'
      | throw s!"envelope-spec audit: {specDecl} has unresolved non-literal familyId"
    let some tag := extractUInt64LitAux lookupDef? 32 [] tagExpr env'
      | throw s!"envelope-spec audit: {specDecl} has unresolved non-literal schemaTag"
    return (fam, tag)
  | _ =>
    throw s!"envelope-spec audit: {specDecl} unexpected EnvelopeSpec.mk arity {args.length}"

@[expose] def findDeclEntry (entries : List (Name × UInt64 × UInt64)) (target : Name) :
    Option (Name × UInt64 × UInt64) :=
  entries.find? fun (decl, _, _) => AcornModuleInventory.nameEq decl target

@[expose] def findTagEntry (entries : List (Name × UInt64 × UInt64)) (target : UInt64) :
    Option (Name × UInt64 × UInt64) :=
  entries.find? fun (_, _, tag) => tag == target

@[expose] def findFamilyEntry (entries : List (Name × UInt64 × UInt64)) (target : UInt64) :
    Option (Name × UInt64 × UInt64) :=
  entries.find? fun (_, fam, _) => fam == target

@[expose] def checkEnvelopeSpecTagsAux (allEntries : List (Name × UInt64 × UInt64)) :
    List (Name × UInt64 × UInt64) → Except String Unit
  | [] => .ok ()
  | (decl, fam, tag) :: rest =>
    if (findDeclEntry rest decl).isSome then
      .error s!"envelope-spec audit: duplicate EnvelopeSpec registration {decl}"
    else if tag == fam then
      .error s!"envelope-spec audit: {decl} schemaTag collides with its own familyId"
    else
      match findTagEntry rest tag with
      | some (other, _, _) =>
        .error s!"envelope-spec audit: duplicate schemaTag between {decl} and {other}"
      | none =>
        match findFamilyEntry allEntries tag with
        | some (famOwner, _, _) =>
          .error s!"envelope-spec audit: {decl} schemaTag collides with familyId of {famOwner}"
        | none =>
          checkEnvelopeSpecTagsAux allEntries rest

@[expose] def checkEnvelopeSpecTagsPure
    (entries : List (Name × UInt64 × UInt64)) : Except String Unit :=
  if entries.isEmpty then
    .error "envelope-spec audit: no EnvelopeSpec tag entries to check"
  else
    checkEnvelopeSpecTagsAux entries entries

@[expose] def isRawLeafTypeName (c : Name) : Bool :=
  AcornModuleInventory.nameEq c `Acorn.Binary32 ||
    AcornModuleInventory.nameEq c `Acorn.Rng.Xoshiro256

@[expose] def isContainerTypeName (c : Name) : Bool :=
  AcornModuleInventory.nameEq c `Prod ||
    AcornModuleInventory.nameEq c `PProd ||
    AcornModuleInventory.nameEq c `Option ||
    AcornModuleInventory.nameEq c `Sum ||
    AcornModuleInventory.nameEq c `Vector ||
    AcornModuleInventory.nameEq c `List ||
    AcornModuleInventory.nameEq c `Array ||
    AcornModuleInventory.nameEq c `ULift ||
    AcornModuleInventory.nameEq c `PLift

@[expose] def isEliminatorTypeHead (c : Name) : Bool :=
  AcornModuleInventory.nameEq c `ite ||
    AcornModuleInventory.nameEq c `dite ||
    AcornModuleInventory.nameEq c `cond ||
    match c with
    | .str _ "casesOn" => true
    | .str _ "rec" => true
    | .str _ "recOn" => true
    | .str _ "noConfusion" => true
    | .str _ "brecOn" => true
    | .str _ "ndrec" => true
    | .str _ "ndrecOn" => true
    | _ => false

@[expose] def evalTypeHeadAux (lookupDef? : Name → Option Expr) :
    Nat → List Name → Expr → FormatEnv → List (Expr × FormatEnv) →
    Option (Name × List (Expr × FormatEnv))
  | 0, _, _, _, _ => none
  | fuel + 1, visited, e, env, pending =>
    match e with
    | .mdata _ inner => evalTypeHeadAux lookupDef? fuel visited inner env pending
    | .app fn arg => evalTypeHeadAux lookupDef? fuel visited fn env ((arg, env) :: pending)
    | .letE _ _ val body _ =>
      evalTypeHeadAux lookupDef? fuel visited body (.cons (some (val, env)) env) pending
    | .lam _ _ body _ =>
      match pending with
      | argClo :: rest =>
        evalTypeHeadAux lookupDef? fuel visited body (.cons (some argClo) env) rest
      | [] => none
    | .bvar idx =>
      match env.get? idx with
      | some (some (val, valEnv)) => evalTypeHeadAux lookupDef? fuel visited val valEnv pending
      | _ => none
    | .const c _ =>
      if isRawLeafTypeName c || isContainerTypeName c || isEliminatorTypeHead c then
        some (c, pending)
      else if visited.any (AcornModuleInventory.nameEq · c) then
        none
      else
        match lookupDef? c with
        | some body => evalTypeHeadAux lookupDef? fuel (c :: visited) body .nil pending
        | none => some (c, pending)
    | _ => none

@[expose] def exactRawLeafType? (lookupDef? : Name → Option Expr) (ty : Expr) (env : FormatEnv) :
    Option Name :=
  match evalTypeHeadAux lookupDef? 32 [] ty env [] with
  | some (c, []) => if isRawLeafTypeName c then some c else none
  | _ => none

@[expose] def typeCheckNoRawUnrefinedAux (lookupDef? : Name → Option Expr)
    (isTerminalTypeAllowed : Name → Bool := fun _ => true) :
    Nat → Expr → FormatEnv → Except String Unit
  | 0, _, _ => throw "type inspection depth exhausted in Checkpoint.Format"
  | fuel + 1, ty, env =>
    match evalTypeHeadAux lookupDef? 32 [] ty env [] with
    | none => throw "unresolved or cyclic type in Checkpoint.Format"
    | some (c, args) =>
      if isRawLeafTypeName c then
        throw s!"unrefined Format {c} leaf not directly gated by Format.filterMap"
      else if isEliminatorTypeHead c then
        throw s!"computed eliminator type head {c} in Checkpoint.Format"
      else if AcornModuleInventory.nameEq c `Prod ||
          AcornModuleInventory.nameEq c `PProd ||
          AcornModuleInventory.nameEq c `Sum then
        match args with
        | [(a, aEnv), (b, bEnv)] => do
          typeCheckNoRawUnrefinedAux lookupDef? isTerminalTypeAllowed fuel a aEnv
          typeCheckNoRawUnrefinedAux lookupDef? isTerminalTypeAllowed fuel b bEnv
        | _ => throw s!"unexpected container type arity for {c}"
      else if AcornModuleInventory.nameEq c `Option ||
          AcornModuleInventory.nameEq c `List ||
          AcornModuleInventory.nameEq c `Array ||
          AcornModuleInventory.nameEq c `ULift ||
          AcornModuleInventory.nameEq c `PLift then
        match args with
        | [(a, aEnv)] =>
          typeCheckNoRawUnrefinedAux lookupDef? isTerminalTypeAllowed fuel a aEnv
        | _ => throw s!"unexpected container type arity for {c}"
      else if AcornModuleInventory.nameEq c `Vector then
        match args with
        | [(a, aEnv), _] =>
          typeCheckNoRawUnrefinedAux lookupDef? isTerminalTypeAllowed fuel a aEnv
        | _ => throw s!"unexpected container type arity for {c}"
      else if isTerminalTypeAllowed c then
        .ok ()
      else
        throw s!"non-inductive terminal type head {c} in Checkpoint.Format"

@[expose] def packCanFilterAux (lookupDef? : Name → Option Expr)
    (recMinorRange? : Name → Option (Nat × Nat) := fun _ => none) :
    Nat → List Name → Expr → FormatEnv → List (Option (Expr × FormatEnv)) → Bool
  | 0, _, _, _, _ => false
  | fuel + 1, visited, e, env, pending =>
    match e with
    | .mdata _ inner => packCanFilterAux lookupDef? recMinorRange? fuel visited inner env pending
    | .app fn arg =>
      packCanFilterAux lookupDef? recMinorRange? fuel visited fn env (some (arg, env) :: pending)
    | .letE _ _ val body _ =>
      packCanFilterAux lookupDef? recMinorRange? fuel visited body (.cons (some (val, env)) env) pending
    | .lam _ _ body _ =>
      match pending with
      | argClo? :: rest =>
        packCanFilterAux lookupDef? recMinorRange? fuel visited body (.cons argClo? env) rest
      | [] =>
        packCanFilterAux lookupDef? recMinorRange? fuel visited body (.cons none env) []
    | .bvar idx =>
      match env.get? idx with
      | some (some (val, valEnv)) =>
        packCanFilterAux lookupDef? recMinorRange? fuel visited val valEnv pending
      | _ => false
    | .const c _ =>
      if AcornModuleInventory.nameEq c `Option.none then
        pending.length ≤ 1
      else if AcornModuleInventory.nameEq c `Option.some then
        false
      else if AcornModuleInventory.nameEq c `ite then
        match pending with
        | _ :: _ :: _ :: some (thenBr, thenEnv) :: some (elseBr, elseEnv) :: rest =>
          packCanFilterAux lookupDef? recMinorRange? fuel visited thenBr thenEnv rest ||
            packCanFilterAux lookupDef? recMinorRange? fuel visited elseBr elseEnv rest
        | _ => false
      else if AcornModuleInventory.nameEq c `dite then
        match pending with
        | _ :: _ :: _ :: some (thenBr, thenEnv) :: some (elseBr, elseEnv) :: rest =>
          packCanFilterAux lookupDef? recMinorRange? fuel visited thenBr thenEnv (none :: rest) ||
            packCanFilterAux lookupDef? recMinorRange? fuel visited elseBr elseEnv (none :: rest)
        | _ => false
      else if AcornModuleInventory.nameEq c `Option.bind then
        match pending with
        | _ :: _ :: some (optExpr, optEnv) :: some (fnExpr, fnEnv) :: rest =>
          if rest.isEmpty then
            packCanFilterAux lookupDef? recMinorRange? fuel visited optExpr optEnv [] ||
              packCanFilterAux lookupDef? recMinorRange? fuel visited fnExpr fnEnv [none]
          else
            false
        | _ => false
      else if AcornModuleInventory.nameEq c `Option.map then
        match pending with
        | _ :: _ :: _ :: some (optExpr, optEnv) :: rest =>
          if rest.isEmpty then
            packCanFilterAux lookupDef? recMinorRange? fuel visited optExpr optEnv []
          else
            false
        | _ => false
      else
        match recMinorRange? c with
        | some (firstMinor, numMinors) =>
          if firstMinor + numMinors ≤ pending.length then
            let minors := (pending.drop firstMinor).take numMinors
            minors.any fun
              | some (mExpr, mEnv) =>
                packCanFilterAux lookupDef? recMinorRange? fuel visited mExpr mEnv []
              | none => false
          else
            false
        | none =>
          if visited.any (AcornModuleInventory.nameEq · c) then
            false
          else
            match lookupDef? c with
            | some body =>
              packCanFilterAux lookupDef? recMinorRange? fuel (c :: visited) body .nil pending
            | none => false
    | _ => false

@[expose] def isSafeBaseCodecName (c : Name) : Bool :=
  AcornModuleInventory.nameEq c `Acorn.Checkpoint.unitCodec ||
    AcornModuleInventory.nameEq c `Acorn.Checkpoint.byteCodec ||
    AcornModuleInventory.nameEq c `Acorn.Checkpoint.u16Codec ||
    AcornModuleInventory.nameEq c `Acorn.Checkpoint.u32Codec ||
    AcornModuleInventory.nameEq c `Acorn.Checkpoint.u64Codec

@[expose] def isRawCodecName (c : Name) : Bool :=
  AcornModuleInventory.nameEq c `Acorn.Checkpoint.binary32Codec

@[expose] def isForbiddenCodecName (c : Name) : Bool :=
  AcornModuleInventory.nameEq c `Acorn.Checkpoint.Codec.mk ||
    AcornModuleInventory.nameEq c `Acorn.Checkpoint.Codec.pair ||
    AcornModuleInventory.nameEq c `Acorn.Checkpoint.Codec.iso ||
    AcornModuleInventory.nameEq c `Acorn.Checkpoint.Codec.refine ||
    AcornModuleInventory.nameEq c `Acorn.Checkpoint.vectorCodec ||
    AcornModuleInventory.nameEq c `Acorn.Checkpoint.binary64Codec

@[expose] def checkCodecAux (lookupDef? : Name → Option Expr) (allowDirectRaw : Bool) :
    Nat → List Name → Expr → FormatEnv → List (Expr × FormatEnv) → Except String Unit
  | 0, _, _, _, _ => throw "codec unfolding depth exhausted in Codec.format"
  | fuel + 1, visited, e, env, pending =>
    match e with
    | .mdata _ inner => checkCodecAux lookupDef? allowDirectRaw fuel visited inner env pending
    | .app fn arg =>
      checkCodecAux lookupDef? allowDirectRaw fuel visited fn env ((arg, env) :: pending)
    | .letE _ _ val body _ =>
      checkCodecAux lookupDef? allowDirectRaw fuel visited body (.cons (some (val, env)) env) pending
    | .lam _ _ body _ =>
      match pending with
      | argClo :: rest =>
        checkCodecAux lookupDef? allowDirectRaw fuel visited body (.cons (some argClo) env) rest
      | [] => throw "unapplied lambda in Codec.format"
    | .bvar idx =>
      match env.get? idx with
      | some (some (val, valEnv)) =>
        checkCodecAux lookupDef? allowDirectRaw fuel visited val valEnv pending
      | _ => throw "unresolved bound variable in Codec.format"
    | .const c _ =>
      if AcornModuleInventory.nameEq c `Acorn.Checkpoint.wordCodec then
        if pending.length == 1 then .ok ()
        else throw "unexpected Acorn.Checkpoint.wordCodec arity"
      else if isSafeBaseCodecName c then
        if pending.isEmpty then .ok ()
        else throw s!"unexpected arity for base codec {c}"
      else if isRawCodecName c then
        if !pending.isEmpty then
          throw s!"unexpected arity for raw codec {c}"
        else if allowDirectRaw then
          .ok ()
        else
          throw s!"unrefined {c} leaf not directly gated by Format.filterMap"
      else if isForbiddenCodecName c then
        throw s!"non-closed-subset codec combinator {c} in Codec.format"
      else if visited.any (AcornModuleInventory.nameEq · c) then
        throw s!"cyclic codec definition {c}"
      else
        match lookupDef? c with
        | some body =>
          checkCodecAux lookupDef? allowDirectRaw fuel (c :: visited) body .nil pending
        | none => throw s!"unrecognized or opaque codec {c} in Codec.format"
    | _ => throw "unrecognized expression in Codec.format"

@[expose] def checkFormatAux (lookupDef? : Name → Option Expr) (allowDirectRaw : Bool)
    (isTerminalTypeAllowed : Name → Bool := fun _ => true)
    (recMinorRange? : Name → Option (Nat × Nat) := fun _ => none) :
    Nat → Nat → List Name → Expr → FormatEnv → List (Expr × FormatEnv) → Except String Nat
  | 0, _, _, _, _, _ => throw "Checkpoint.Format combinator walk depth exhausted"
  | _, 0, _, _, _, _ => throw "Checkpoint.Format combinator walk step budget exhausted"
  | depth + 1, budget + 1, visited, e, env, pending =>
    match e with
    | .mdata _ inner =>
      checkFormatAux lookupDef? allowDirectRaw isTerminalTypeAllowed recMinorRange?
        depth budget visited inner env pending
    | .app fn arg =>
      checkFormatAux lookupDef? allowDirectRaw isTerminalTypeAllowed recMinorRange?
        depth budget visited fn env ((arg, env) :: pending)
    | .letE _ _ val body _ =>
      checkFormatAux lookupDef? allowDirectRaw isTerminalTypeAllowed recMinorRange?
        depth budget visited body (.cons (some (val, env)) env) pending
    | .lam _ _ body _ =>
      match pending with
      | argClo :: rest =>
        checkFormatAux lookupDef? allowDirectRaw isTerminalTypeAllowed recMinorRange?
          depth budget visited body (.cons (some argClo) env) rest
      | [] => throw "unapplied lambda in Checkpoint.Format"
    | .bvar idx =>
      match env.get? idx with
      | some (some (val, valEnv)) =>
        checkFormatAux lookupDef? allowDirectRaw isTerminalTypeAllowed recMinorRange?
          depth budget visited val valEnv pending
      | _ => throw "unresolved bound variable in Checkpoint.Format"
    | .const c _ =>
      if AcornModuleInventory.nameEq c `Acorn.Checkpoint.Codec.format then
        match pending with
        | [(ty, tyEnv), (codec, codecEnv)] => do
          checkCodecAux lookupDef? allowDirectRaw 32 [] codec codecEnv []
          if !(allowDirectRaw && (exactRawLeafType? lookupDef? ty tyEnv).isSome) then
            typeCheckNoRawUnrefinedAux lookupDef? isTerminalTypeAllowed 16 ty tyEnv
          return budget
        | _ => throw "unexpected Acorn.Checkpoint.Codec.format arity"
      else if AcornModuleInventory.nameEq c `Acorn.Checkpoint.Format.unit ||
          AcornModuleInventory.nameEq c `Acorn.Checkpoint.Format.byte ||
          AcornModuleInventory.nameEq c `Acorn.Checkpoint.Format.bool then
        if pending.isEmpty then return budget
        else throw s!"unexpected arity for {c}"
      else if AcornModuleInventory.nameEq c `Acorn.Checkpoint.Format.fin then
        if pending.length == 2 then return budget
        else throw "unexpected Acorn.Checkpoint.Format.fin arity"
      else if AcornModuleInventory.nameEq c `Acorn.Checkpoint.Format.naturalBounded then
        if pending.length == 1 then return budget
        else throw "unexpected Acorn.Checkpoint.Format.naturalBounded arity"
      else if AcornModuleInventory.nameEq c `Acorn.Checkpoint.Format.enum then
        match pending with
        | [(ty, tyEnv), _, _] => do
          typeCheckNoRawUnrefinedAux lookupDef? isTerminalTypeAllowed 16 ty tyEnv
          return budget
        | _ => throw "unexpected Acorn.Checkpoint.Format.enum arity"
      else if AcornModuleInventory.nameEq c `Acorn.Checkpoint.Format.pair ||
          AcornModuleInventory.nameEq c `Acorn.Checkpoint.Format.sum then
        match pending with
        | [_, _, (l, lEnv), (r, rEnv)] => do
          let b1 ← checkFormatAux lookupDef? false isTerminalTypeAllowed recMinorRange?
            depth budget visited l lEnv []
          checkFormatAux lookupDef? false isTerminalTypeAllowed recMinorRange?
            depth b1 visited r rEnv []
        | _ => throw s!"unexpected arity for {c}"
      else if AcornModuleInventory.nameEq c `Acorn.Checkpoint.Format.option then
        match pending with
        | [_, (inner, innerEnv)] =>
          checkFormatAux lookupDef? false isTerminalTypeAllowed recMinorRange?
            depth budget visited inner innerEnv []
        | _ => throw "unexpected Acorn.Checkpoint.Format.option arity"
      else if AcornModuleInventory.nameEq c `Acorn.Checkpoint.Format.vector ||
          AcornModuleInventory.nameEq c `Acorn.Checkpoint.Format.list ||
          AcornModuleInventory.nameEq c `Acorn.Checkpoint.Format.boundedList then
        match pending with
        | [_, (inner, innerEnv), _] =>
          checkFormatAux lookupDef? false isTerminalTypeAllowed recMinorRange?
            depth budget visited inner innerEnv []
        | _ => throw s!"unexpected arity for {c}"
      else if AcornModuleInventory.nameEq c `Acorn.Checkpoint.Format.map then
        match pending with
        | [_, (beta, betaEnv), (inner, innerEnv), _, _] => do
          if !(allowDirectRaw && (exactRawLeafType? lookupDef? beta betaEnv).isSome) then
            typeCheckNoRawUnrefinedAux lookupDef? isTerminalTypeAllowed 16 beta betaEnv
          checkFormatAux lookupDef? false isTerminalTypeAllowed recMinorRange?
            depth budget visited inner innerEnv []
        | _ => throw "unexpected Acorn.Checkpoint.Format.map arity"
      else if AcornModuleInventory.nameEq c `Acorn.Checkpoint.Format.filterMap then
        match pending with
        | [_, (beta, betaEnv), (inner, innerEnv), (pack, packEnv), _] => do
          typeCheckNoRawUnrefinedAux lookupDef? isTerminalTypeAllowed 16 beta betaEnv
          let canFilter := packCanFilterAux lookupDef? recMinorRange? 64 [] pack packEnv []
          checkFormatAux lookupDef? canFilter isTerminalTypeAllowed recMinorRange?
            depth budget visited inner innerEnv []
        | _ => throw "unexpected Acorn.Checkpoint.Format.filterMap arity"
      else if AcornModuleInventory.nameEq c `Acorn.Checkpoint.Format.mk then
        throw "forbidden direct Acorn.Checkpoint.Format.mk outside closed combinators"
      else if visited.any (AcornModuleInventory.nameEq · c) then
        throw s!"cyclic Checkpoint.Format definition {c}"
      else
        match lookupDef? c with
        | some body =>
          checkFormatAux lookupDef? allowDirectRaw isTerminalTypeAllowed recMinorRange?
            depth budget (c :: visited) body .nil pending
        | none => throw s!"unrecognized or opaque Checkpoint.Format combinator {c}"
    | _ => throw "unrecognized expression in Checkpoint.Format combinator walk"

@[expose] def checkFormatRefinedLeavesPure (lookupDef? : Name → Option Expr)
    (e : Expr) (env : FormatEnv := .nil)
    (maxDepth : Nat := 1024) (maxSteps : Nat := 32768)
    (isTerminalTypeAllowed : Name → Bool := fun _ => true)
    (recMinorRange? : Name → Option (Nat × Nat) := fun _ => none) : Except String Unit :=
  match checkFormatAux lookupDef? false isTerminalTypeAllowed recMinorRange?
      maxDepth maxSteps [] e env [] with
  | .ok _ => .ok ()
  | .error msg => .error msg

@[expose] def auditTaggedWitnessPure (lookupDef? : Name → Option Expr)
    (specDecl boundedDecl : Name) (boundedValue : Expr)
    (isTerminalTypeAllowed : Name → Bool := fun _ => true)
    (recMinorRange? : Name → Option (Nat × Nat) := fun _ => none) : Except String Unit := do
  let (env, body) := stripBindersEnvAux .nil boundedValue
  let some (body', env') := resolveLetClosureAux 64 body env
    | throw s!"envelope-spec audit: {boundedDecl} failed to resolve witness body"
  let (head, args) := appHeadAndArgs body'
  match head with
  | .const c _ =>
    unless AcornModuleInventory.nameEq c `Acorn.Checkpoint.taggedFormat_boundedExact do
      throw s!"envelope-spec audit: {boundedDecl} body does not return taggedFormat_boundedExact"
  | _ =>
    throw s!"envelope-spec audit: {boundedDecl} body does not return taggedFormat_boundedExact"
  match args with
  | [_, specArg, innerArg, _, _, _] =>
    match resolveLetHeadEnvAux 64 specArg env' with
    | some resolvedSpec =>
      unless AcornModuleInventory.nameEq resolvedSpec specDecl do
        throw s!"envelope-spec audit: {boundedDecl} binds wrong EnvelopeSpec (expected {specDecl})"
    | none =>
      throw s!"envelope-spec audit: {boundedDecl} binds unresolved EnvelopeSpec (expected {specDecl})"
    (checkFormatRefinedLeavesPure lookupDef? innerArg env'
      (isTerminalTypeAllowed := isTerminalTypeAllowed)
      (recMinorRange? := recMinorRange?)).mapError fun msg =>
      s!"envelope-spec audit: {boundedDecl} ({specDecl}): {msg}"
  | _ =>
    throw s!"envelope-spec audit: {boundedDecl} unexpected taggedFormat_boundedExact arity {args.length}"

def allowedBoundedCtorModules : Array Name := #[
  `AcornContracts.Codec,
  `AcornContracts.Format,
  `AcornContracts.Envelope,
  `AcornContracts.Wire.Codec
]

private def safeDefLookup (env : Environment) (name : Name) : Option Expr :=
  match env.find? name with
  | some (.defnInfo di) => if di.safety == .safe then some di.value else none
  | _ => none

private def isInductiveType (env : Environment) (name : Name) : Bool :=
  match env.find? name with
  | some (.inductInfo _) => true
  | _ => false

private def recursorMinorRange (env : Environment) (name : Name) : Option (Nat × Nat) :=
  match env.find? name with
  | some (.recInfo r) => some (r.getFirstMinorIdx, r.numMinors)
  | _ => none

private def scanValueFlags (e : Expr) : UInt8 :=
  e.foldConsts (0 : UInt8) fun c mask =>
    if c == `Acorn.Checkpoint.EnvelopeSpec.mk then mask ||| 1
    else if c == `Acorn.Checkpoint.Format.BoundedExact.mk then mask ||| 2
    else if c == `Acorn.Checkpoint.Codec.BoundedCanonical.mk then mask ||| 4
    else mask

private def scanEnvelopeFlagsResolved (lookupDef? : Name → Option Expr)
    (info : ConstantInfo) : Bool × Option Name :=
  match info with
  | .defnInfo v =>
    let mask := scanValueFlags v.value
    let isProducer :=
      returnHeadNameResolved lookupDef? v.type == some `Acorn.Checkpoint.EnvelopeSpec ||
      (mask &&& 1) != 0
    let forged? :=
      if (mask &&& 2) != 0 then some `Acorn.Checkpoint.Format.BoundedExact.mk
      else if (mask &&& 4) != 0 then some `Acorn.Checkpoint.Codec.BoundedCanonical.mk
      else none
    (isProducer, forged?)
  | .opaqueInfo v =>
    let mask := scanValueFlags v.value
    let isProducer :=
      returnHeadNameResolved lookupDef? v.type == some `Acorn.Checkpoint.EnvelopeSpec ||
      (mask &&& 1) != 0
    let forged? :=
      if (mask &&& 2) != 0 then some `Acorn.Checkpoint.Format.BoundedExact.mk
      else if (mask &&& 4) != 0 then some `Acorn.Checkpoint.Codec.BoundedCanonical.mk
      else none
    (isProducer, forged?)
  | .axiomInfo v =>
    let head := returnHeadNameResolved lookupDef? v.type
    let isProducer := head == some `Acorn.Checkpoint.EnvelopeSpec
    let forged? :=
      match head with
      | some `Acorn.Checkpoint.Format.BoundedExact =>
        some `Acorn.Checkpoint.Format.BoundedExact
      | some `Acorn.Checkpoint.Codec.BoundedCanonical =>
        some `Acorn.Checkpoint.Codec.BoundedCanonical
      | _ => none
    (isProducer, forged?)
  | _ => (false, none)

private def scanEnvelopeFlags (info : ConstantInfo) : Bool × Option Name :=
  scanEnvelopeFlagsResolved (fun _ => none) info

def isEnvelopeSpecProducer (info : ConstantInfo) : Bool :=
  (scanEnvelopeFlags info).1

def forgedBoundedViolation (info : ConstantInfo) : Option Name :=
  (scanEnvelopeFlags info).2

private def errKeyLt (a b : Nat × Nat) : Bool :=
  a.1 < b.1 || (a.1 == b.1 && a.2 < b.2)

private def pickEarlierErr (best? : Option (Nat × Nat × IO.Error))
    (cand : Nat × Nat × IO.Error) : Option (Nat × Nat × IO.Error) :=
  match best? with
  | none => some cand
  | some (bm, bj, _) => if errKeyLt (cand.1, cand.2.1) (bm, bj) then some cand else best?

private def auditEnvelopeSpecsSet (env : Environment) (maintainedExecSet : NameSet) : IO Nat := do
  let lookupDef? := safeDefLookup env
  let numMods := env.header.moduleData.size
  let workers := min 8 (max 1 numMods)
  let mut tasks : Array (Task (Except IO.Error
      (Array (Nat × Nat × Name × Name) × Option (Nat × Nat × IO.Error)))) := #[]
  for w in [:workers] do
    tasks := tasks.push <| ← IO.asTask do
      let mut localDisc : Array (Nat × Nat × Name × Name) := #[]
      let mut firstErr? : Option (Nat × Nat × IO.Error) := none
      let mut modIdx := w
      while modIdx < numMods && firstErr?.isNone do
        let modData := env.header.moduleData[modIdx]!
        let modName := env.header.modules[modIdx]!.module
        let modMaintained := maintainedExecSet.contains modName
        for j in [:modData.constNames.size] do
          let name := modData.constNames[j]!
          let some ownerIdx := env.constants.map₁.findConstModIdxCached? name
            | do
              firstErr? := some (modIdx, j, IO.userError s!"{name}: no compiled declaration owner")
              break
          let oIdx := ownerIdx
          let owner? : Option Name :=
            if oIdx == modIdx then
              if modMaintained then some modName else none
            else
              match env.header.modules[oIdx]? with
              | none => none
              | some ownerMod =>
                let o := ownerMod.module
                if maintainedExecSet.contains o &&
                    !(env.header.moduleData[oIdx]!.constNames.contains name) then
                  some o
                else
                  none
          if oIdx != modIdx && env.header.modules[oIdx]?.isNone then
            firstErr? := some (modIdx, j, IO.userError s!"{name}: invalid compiled owner index")
            break
          let some owner := owner? | continue
          let some info := env.find? name | continue
          let (isProd, forged?) := scanEnvelopeFlagsResolved lookupDef? info
          if owner != `AcornContracts.Envelope && isProd then
            localDisc := localDisc.push (modIdx, j, owner, name)
          if !allowedBoundedCtorModules.contains owner then
            if let some badCtor := forged? then
              let msg :=
                s!"envelope-spec audit: forbidden direct constructor {badCtor} in {owner}.{name}"
              firstErr? := some (modIdx, j, IO.userError msg)
              break
        modIdx := modIdx + workers
      return (localDisc, firstErr?)
  let results := tasks.map Task.get
  let mut bestErr? : Option (Nat × Nat × IO.Error) := none
  let mut rawDisc : Array (Nat × Nat × Name × Name) := #[]
  for r in results do
    match r with
    | .error err => bestErr? := pickEarlierErr bestErr? (numMods, 0, err)
    | .ok (locDisc, locErr?) =>
      if let some e := locErr? then
        bestErr? := pickEarlierErr bestErr? e
      rawDisc := rawDisc ++ locDisc
  if let some (_, _, err) := bestErr? then throw err
  let sortedDisc := rawDisc.qsort fun a b => errKeyLt (a.1, a.2.1) (b.1, b.2.1)
  let discovered := sortedDisc.map fun (_, _, owner, name) => (owner, name)
  require (!discovered.isEmpty) "envelope-spec audit: no EnvelopeSpec declarations discovered"
  for (owner, name) in discovered do
    require (AcornOwnership.envelopeSpecs.any fun (o, s, _) => o == owner && s == name)
      s!"envelope-spec audit: unregistered EnvelopeSpec declaration {name} in {owner}"
  let mut tagEntries : Array (Name × UInt64 × UInt64) :=
    Array.mkEmpty AcornOwnership.envelopeSpecs.size
  for (owner, specDecl, boundedDecl) in AcornOwnership.envelopeSpecs do
    require (discovered.any fun (o, s) => o == owner && s == specDecl)
      s!"envelope-spec audit: missing or stale EnvelopeSpec registration {specDecl} in {owner}"
    let some (.defnInfo specInfo) := env.find? specDecl
      | throw (IO.userError
          s!"envelope-spec audit: missing or non-definition EnvelopeSpec {specDecl} in {owner}")
    require (specInfo.safety == .safe)
      s!"envelope-spec audit: non-safe EnvelopeSpec {specDecl} in {owner}"
    let (famId, schemaTag) ← IO.ofExcept
      (extractEnvelopeSpecTagsPure lookupDef? specDecl specInfo.value)
    tagEntries := tagEntries.push (specDecl, famId, schemaTag)
    let some (.defnInfo boundedInfo) := env.find? boundedDecl
      | throw (IO.userError
          s!"envelope-spec audit: missing layout-bound witness {boundedDecl} for {specDecl}")
    require ((← ownerOf env boundedDecl) == owner)
      s!"envelope-spec audit: {boundedDecl} owner mismatch (expected {owner})"
    require (boundedInfo.safety == .safe)
      s!"envelope-spec audit: non-safe witness {boundedDecl} for {specDecl}"
    require (returnHeadNameResolved lookupDef? boundedInfo.type ==
        some `Acorn.Checkpoint.Format.BoundedExact)
      s!"envelope-spec audit: {boundedDecl} does not return Format.BoundedExact"
    IO.ofExcept (auditTaggedWitnessPure lookupDef? specDecl boundedDecl boundedInfo.value
      (isInductiveType env) (recursorMinorRange env))
  IO.ofExcept (checkEnvelopeSpecTagsPure tagEntries.toList)
  return AcornOwnership.envelopeSpecs.size

def auditEnvelopeSpecs (env : Environment) (maintainedExecuting : Array Name) : IO Nat :=
  auditEnvelopeSpecsSet env (toNameSet maintainedExecuting)

def auditEntryEnvelopeSpecs (env : Environment) (owner : Name) : IO Unit := do
  let lookupDef? := safeDefLookup env
  let checkBounded := !allowedBoundedCtorModules.contains owner
  let checkDecl (name : Name) (info : ConstantInfo) : IO Unit := do
    let (isProd, forged?) := scanEnvelopeFlagsResolved lookupDef? info
    if isProd then
      throw (IO.userError
        s!"envelope-spec audit: EnvelopeSpec declaration {name} is forbidden in entry {owner}")
    if checkBounded then
      if let some badCtor := forged? then
        let msg :=
          s!"envelope-spec audit: forbidden direct constructor {badCtor} in entry {owner}.{name}"
        throw (IO.userError msg)
  let fastIdx? := do
    let idx ← env.getModuleIdx? owner
    if idx.toNat + 1 == env.header.modules.size then some idx.toNat else none
  match fastIdx? with
  | some lastIdx =>
    let some modData := env.header.moduleData[lastIdx]?
      | throw (IO.userError s!"envelope-spec audit: missing module data for entry {owner}")
    for cname in modData.constNames do
      if (← ownerOf env cname) != owner then continue
      let some info := env.find? cname | continue
      checkDecl cname info
  | none =>
    for (name, info) in env.constants do
      if (← ownerOf env name) != owner then continue
      checkDecl name info

def wholeFunction (env : Environment) (subject : Expr) : Option Name := do
  let subject := subject.consumeMData
  let .const function _ := subject.getAppFn | none
  let mut type := (← env.find? function).type
  for _ in subject.getAppArgs do
    let .forallE _ _ body binder := type.consumeMData | none
    guard !binder.isExplicit
    type := body
  return function

@[expose] def checkDecisionRegistryCoveragePure
    (workspaceModules regOwners contractOwners : List Name) : Except String Unit := do
  for owner in workspaceModules do
    if AcornModuleInventory.isDecisionRegistry owner then
      unless regOwners.any (AcornModuleInventory.nameEq · owner) do
        throw s!"decision registry {owner} registers no admitted Regula.RegisteredDecision"
    else if AcornModuleInventory.isProofDecisionRegistry owner then
      unless contractOwners.any (AcornModuleInventory.nameEq · owner) do
        throw s!"proof decision registry {owner} declares no admitted Regula.ExecutableContract"

private def registrationsSet (env : Environment) (maintainedExecSet : NameSet)
    (workspaceModules : Array Name) (workspaceModSet : NameSet) :
    IO Nat := do
  let numMods := env.header.moduleData.size
  let workers := min 8 (max 1 numMods)
  let mut tasks : Array (Task (Except IO.Error
      (Array (Nat × Nat × Name) × Array Name × Array Name × Array Name ×
        Option (Nat × Nat × IO.Error)))) := #[]
  for w in [:workers] do
    tasks := tasks.push <| ← IO.asTask do
      let mut localReg : Array (Nat × Nat × Name) := #[]
      let mut localContracted : Array Name := #[]
      let mut localRegOwners : Array Name := #[]
      let mut localContractOwners : Array Name := #[]
      let mut firstErr? : Option (Nat × Nat × IO.Error) := none
      let mut modIdx := w
      while modIdx < numMods && firstErr?.isNone do
        let modData := env.header.moduleData[modIdx]!
        for j in [:modData.constNames.size] do
          let maybeCandidate := match modData.constants[j]! with
            | .thmInfo ti =>
              let h := ti.type.consumeMData.getAppFn
              h.isConstOf `Regula.RegisteredDecision || h.isConstOf `Regula.ExecutableContract
            | .axiomInfo _ => true
            | _ => false
          unless maybeCandidate do continue
          let name := modData.constNames[j]!
          let some ownerIdx := env.constants.map₁.findConstModIdxCached? name
            | do
              firstErr? := some (modIdx, j, IO.userError s!"{name}: no compiled declaration owner")
              break
          let oIdx := ownerIdx
          if oIdx != modIdx then
            if let some ownerData := env.header.moduleData[oIdx]? then
              if ownerData.constNames.contains name then continue
          let some (.thmInfo theoremInfo) := env.find? name | continue
          let type := theoremInfo.type.consumeMData
          let head := type.getAppFn
          let isRegistration := head.isConstOf `Regula.RegisteredDecision
          let isContract := head.isConstOf `Regula.ExecutableContract
          unless isRegistration || isContract do continue
          let some ownerMod := env.header.modules[oIdx]?
            | do
              firstErr? := some (modIdx, j, IO.userError s!"{name}: invalid compiled owner index")
              break
          let owner := ownerMod.module
          try
            if isRegistration then
              require (AcornModuleInventory.isDecisionRegistry owner &&
                  workspaceModSet.contains owner)
                s!"{name}: a registration outside an admitted Acorn decision registry ({owner})"
              let some function := (type.getArgD 1 default).consumeMData.getAppFn.constName?
                | throw (IO.userError s!"{name}: registers no named function")
              let functionOwner ← ownerOf env function
              let nonMaintMsg :=
                s!"{name}: registry {owner} registers {function} " ++
                  s!"from non-maintained owner {functionOwner}"
              require (maintainedExecSet.contains functionOwner) nonMaintMsg
              let dlOwner := decisionLibrary owner
              let dlFn := decisionLibrary functionOwner
              let libMsg :=
                s!"{name}: registry {owner} ({dlOwner}) registers {function} " ++
                  s!"from {functionOwner} ({dlFn})"
              require (dlOwner == dlFn) libMsg
              localReg := localReg.push (modIdx, j, function)
              localRegOwners := localRegOwners.push owner
            else if isContractOwner owner && workspaceModSet.contains owner &&
                appliesKind env (type.getArgD 2 default) then
              if let some function := wholeFunction env (type.getArgD 1 default) then
                let functionOwner ← ownerOf env function
                let nonMaintMsg :=
                  s!"{name}: contract owner {owner} contracts {function} " ++
                    s!"from non-maintained owner {functionOwner}"
                require (maintainedExecSet.contains functionOwner) nonMaintMsg
                let dlOwner := decisionLibrary owner
                let dlFn := decisionLibrary functionOwner
                let libMsg :=
                  s!"{name}: contract owner {owner} ({dlOwner}) contracts {function} " ++
                    s!"from {functionOwner} ({dlFn})"
                require (dlOwner == dlFn) libMsg
                localContracted := localContracted.push function
                localContractOwners := localContractOwners.push owner
          catch err =>
            firstErr? := some (modIdx, j, err)
            break
        modIdx := modIdx + workers
      return (localReg, localContracted, localRegOwners, localContractOwners, firstErr?)
  let results := tasks.map Task.get
  let mut bestErr? : Option (Nat × Nat × IO.Error) := none
  let mut rawReg : Array (Nat × Nat × Name) := #[]
  let mut contracted : NameSet := {}
  let mut regOwners : NameSet := {}
  let mut contractOwners : NameSet := {}
  for r in results do
    match r with
    | .error err => bestErr? := pickEarlierErr bestErr? (numMods, 0, err)
    | .ok (locReg, locCont, locRegOwn, locContOwn, locErr?) =>
      if let some e := locErr? then
        bestErr? := pickEarlierErr bestErr? e
      rawReg := rawReg ++ locReg
      for fn in locCont do
        contracted := contracted.insert fn
      for own in locRegOwn do
        regOwners := regOwners.insert own
      for own in locContOwn do
        contractOwners := contractOwners.insert own
  if let some (_, _, err) := bestErr? then throw err
  let sortedReg := rawReg.qsort fun a b => errKeyLt (a.1, a.2.1) (b.1, b.2.1)
  let registered := sortedReg.map fun (_, _, fn) => fn
  require (!registered.isEmpty) "the decision registry registers no function"
  let regOwnersList := regOwners.foldl (fun acc n => n :: acc) []
  let contractOwnersList := contractOwners.foldl (fun acc n => n :: acc) []
  IO.ofExcept ((checkDecisionRegistryCoveragePure workspaceModules.toList
    regOwnersList contractOwnersList).mapError fun msg => s!"ownership: {msg}")
  for function in registered do
    let some info := env.find? function
      | throw (IO.userError s!"{function}: registered, and absent from the environment")
    unless decidableResult info.type || contracted.contains function do
      throw (IO.userError
        s!"{function}: registered with no contract that applies a decision kind to it")
  return registered.size

def registrations (env : Environment) (maintainedExecuting : Array Name)
    (workspaceModules : Array Name) : IO Nat :=
  registrationsSet env (toNameSet maintainedExecuting) workspaceModules
    (toNameSet workspaceModules)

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
  let mut localDeps :
      Array (AcornArtifacts.LockedDep × AcornModuleInventory.WorkspacePackage) := #[]
  for dep in ctx.deps do
    if dep.isLocalWorkspace then
      let some wp := AcornModuleInventory.localWorkspacePackageByDir? dep.dirName
        | throw (IO.userError s!"ownership: unlisted local workspace package {dep.dirName}")
      localDeps := localDeps.push (dep, wp)
  let pkgTasks ← localDeps.mapM fun (dep, wp) =>
    IO.asTask (prio := .dedicated) do
      let pkgMods ← AcornModuleInventory.localPackageModules wp true
      return (dep, pkgMods)
  let pkgResults := pkgTasks.map Task.get
  let mut groups : List (Name × List Name) := []
  for r in pkgResults do
    let (dep, pkgMods) ← match r with
      | .ok v => pure v
      | .error e => throw e
    for mod in pkgMods do
      if AcornModuleInventory.isToolingModule mod || AcornModuleInventory.isArchiveModule mod then
        let msg := s!"ownership: unsupported tooling or archive module {mod} in {dep.dirName}"
        throw (IO.userError msg)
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

private def groupAnchorsByOwner (anchors : Array (Name × Name × Name)) :
    NameMap (Array (Name × Name)) :=
  anchors.foldl (init := {}) fun m (proofOwner, thmName, implName) =>
    let prev := m.find? proofOwner |>.getD #[]
    m.insert proofOwner (prev.push (thmName, implName))

private def collectDedupDeps (admitted : AcornArtifacts.AdmittedClosure) (owners : Array Name)
    (alreadySeen : NameSet := {}) (entryImports : NameMap (Array Import) := {}) :
    IO (Array Import × NameSet × NameMap (Array Import)) := do
  let mut seen := alreadySeen
  let mut out : Array Import := #[]
  let mut byOwner := entryImports
  for owner in owners do
    let imps ← AcornArtifacts.readVerifiedImports admitted owner
    byOwner := byOwner.insert owner imps
    for imp in imps do
      unless seen.contains imp.module do
        seen := seen.insert imp.module
        out := out.push { imp with importAll := true, isMeta := true }
  return (out, seen, byOwner)

unsafe def compiled (complete : Bool := false) (hostApps : Bool := false) : IO Unit := do
  let allModules ← sources
  IO.ofExcept (AcornModuleInventory.checkShardsCoveredPure `AcornTools.Ownership
    allModules.toList AcornOwnership.registeredShards)
  IO.ofExcept (AcornModuleInventory.checkShardsCoveredPure `AcornTools.AxiomPins
    allModules.toList AcornModuleInventory.registeredAxiomPinShards)
  let targetsTask ← IO.asTask (prio := .dedicated) (targets allModules)
  let corpusPrepTask? ← if complete then
    some <$> IO.asTask (prio := .dedicated) (AcornCorpus.prepare false "..")
  else
    pure none
  let joinPrep : IO Unit := do
    if let some t := corpusPrepTask? then
      let _ := t.get
  let (allWorkspaceModules, activeTagged, ctx) ← try
    let allTracked ← AcornModuleInventory.allTrackedModules
    let ctx ← AcornArtifacts.newGuardContext allTracked true (some "acorn")
    initSearchPath ctx.sysroot
    let localGroups ← discoverLocalWorkspaceGroups ctx
    let allTrackedTagged ← IO.ofExcept
      ((mergeWorkspaceModules allTracked.toList localGroups).mapError
        fun msg => s!"ownership: {msg}")
    let allTagged : Array (Name × Option Name) :=
      (allTrackedTagged.filter fun (m, _) => !AcornModuleInventory.isArchiveModule m).toArray
    let allWorkspaceModules := allTagged.map Prod.fst
    let allWorkspaceSet := toNameSet allWorkspaceModules
    for (proofOwner, _, _) in AcornOwnership.anchors do
      require (allWorkspaceSet.contains proofOwner) s!"stale proof owner {proofOwner}"
    let activeTagged := if hostApps then allTagged
      else allTagged.filter fun (m, _) => !AcornModuleInventory.isDeferredHostAppModule m
    pure (allWorkspaceModules, activeTagged, ctx)
  catch error =>
    let _ := targetsTask.get
    joinPrep
    throw error
  let modules := activeTagged.map Prod.fst
  let modulesSet := toNameSet modules
  let maintainedExecuting :=
    (activeTagged.filter fun (m, pkg?) => isExecutingMaintained pkg? m).map Prod.fst
  let maintainedExecSet := toNameSet maintainedExecuting
  let expectedEntries := if hostApps then AcornOwnership.executables
    else AcornOwnership.executables.filter fun entry =>
      !AcornModuleInventory.isDeferredHostAppModule entry.2
  let expectedEntrySet := expectedEntries.foldl (fun s e => s.insert e.2) ({} : NameSet)
  let activeAnchors := if hostApps then AcornOwnership.anchors
    else AcornOwnership.anchors.filter fun entry =>
      !AcornModuleInventory.isDeferredHostAppModule entry.1
  let anchorsByOwner := groupAnchorsByOwner activeAnchors
  let entryOwners := modules.filter (expectedEntrySet.contains ·)
  let (execEntryOwners, toolEntryOwners) :=
    entryOwners.partition (!AcornModuleInventory.isToolingModule ·)
  let shared := modules.filter (!expectedEntrySet.contains ·)
  let finishOnError (err : IO.Error) : IO Unit := do
    joinPrep
    match targetsTask.get with
    | .error targetErr => throw targetErr
    | .ok allEntries =>
      for (owner, _) in AcornOwnership.entryUses do
        require (allEntries.any (·.2 == owner)) s!"stale entry contract {owner}"
      throw err
  let (admitted, execDeps, toolDeps, entryImportMap) ← try
    let admitted ← AcornArtifacts.admitBuildClosure ctx modules (fun _ => true) true
    let (execDeps, seenExec, entryImportMap) ← collectDedupDeps admitted execEntryOwners
    let (toolDeps, _, entryImportMap) ←
      collectDedupDeps admitted toolEntryOwners seenExec entryImportMap
    pure (admitted, execDeps, toolDeps, entryImportMap)
  catch error =>
    finishOnError error
    throw error
  let arts := admitted.importArtifactsMap
  let origSearchPath ← searchPathRef.get
  let countTheorems := complete || hostApps
  let requireObj := if countTheorems then AcornModuleInventory.nativeModule else fun _ => false
  let verifiedCache ← IO.mkRef ({} : NameSet)
  let commonImports := shared.map fun owner =>
    { module := owner, importAll := true, isMeta := true : Import }
  withImporting do
    let (common, entryStates, verifiedSnap) ← try
      let (commonState, entryStates) ← try
        searchPathRef.set []
        let (_, execBase) ← (importModulesCore execDeps (arts := arts)).run
        let (_, toolBase) ← (importModulesCore toolDeps (arts := arts)).run execBase
        let (_, commonState) ← (importModulesCore commonImports (arts := arts)).run toolBase
        let mut entryStates : Array (Nat × Name × ImportState) :=
          Array.mkEmpty entryOwners.size
        for idx in [:modules.size] do
          let owner := modules[idx]!
          if expectedEntrySet.contains owner then
            let base := if AcornModuleInventory.isToolingModule owner then toolBase else execBase
            let imps := #[{ module := owner, importAll := true, isMeta := true : Import }]
            let (_, st) ← (importModulesCore imps (arts := arts)).run base
            entryStates := entryStates.push (idx, owner, st)
        pure (commonState, entryStates)
      finally
        searchPathRef.set origSearchPath
      if countTheorems then enableInitializersExecution
      let common ← finalizeImport commonState commonImports {} (leakEnv := true)
        (loadExts := countTheorems)
      AcornArtifacts.verifyLoadedEnvAll admitted shared common true requireObj (some verifiedCache)
      let reachStarted ← IO.monoMsNow
      let hotModules := modules.filter isHotModule
      let mut compiledEdges : Array (Name × List Name) := Array.mkEmpty hotModules.size
      for owner in hotModules do
        let imps ←
          if expectedEntrySet.contains owner then
            match entryImportMap.find? owner with
            | some imps => pure imps
            | none => throw (IO.userError s!"ownership: {owner}: missing verified entry imports")
          else
            match common.getModuleIdx? owner with
            | some idx =>
              match common.header.moduleData[idx.toNat]? with
              | some data => pure data.imports
              | none =>
                throw (IO.userError s!"ownership: {owner}: missing compiled module import data")
            | none =>
              throw (IO.userError s!"ownership: {owner}: module absent from compiled environment")
        compiledEdges := compiledEdges.push (owner, (imps.map (·.module)).toList)
      IO.ofExcept ((checkActiveRootReachabilityPure hotModules.toList compiledEdges.toList).mapError
        fun msg => s!"ownership: {msg}")
      let checkedCount := (hotNonBarrelNodes hotModules.toList).size
      let reachElapsed := (← IO.monoMsNow) - reachStarted
      IO.println (s!"ownership: active-root compiled reachability admitted " ++
        s!"({checkedCount} hot non-barrel modules, 0 orphans, {reachElapsed} ms)")
      let verifiedSnap ← verifiedCache.get
      pure (common, entryStates, verifiedSnap)
    catch error =>
      finishOnError error
      throw error
    let regTask ← IO.asTask (prio := .dedicated)
      (registrationsSet common maintainedExecSet modules modulesSet)
    let envSpecTask ← IO.asTask (prio := .dedicated)
      (auditEnvelopeSpecsSet common maintainedExecSet)
    let corpusDocTask? ← match corpusPrepTask? with
      | some prepTask =>
        some <$> IO.asTask (prio := .dedicated) do
          let prepared ← IO.ofExcept prepTask.get
          AcornCorpus.verifyPrepared prepared allWorkspaceModules (some common) ".."
      | none => pure none
    let projects := modules.filter (!AcornModuleInventory.isToolingModule ·)
    let projectsSet := toNameSet projects
    let included := projects.filter fun owner => (common.getModuleIdx? owner).isSome
    let includedSet := toNameSet included
    let countCommonTask? ← if countTheorems then
      some <$> IO.asTask (prio := .dedicated)
        (AcornTheoremCount.countEnvironment common included)
    else
      pure none
    let commonMainOwner? : Option Name ← match common.find? `main with
      | some _ => some <$> ownerOf common `main
      | none => pure none
    let sharedIndexed : Array (Nat × Name) := Id.run do
      let mut arr : Array (Nat × Name) := Array.mkEmpty shared.size
      for idx in [:modules.size] do
        let owner := modules[idx]!
        unless expectedEntrySet.contains owner do
          arr := arr.push (idx, owner)
      return arr
    let sharedWorkers := min 4 (max 1 sharedIndexed.size)
    let mut sharedTasks : Array (Task (Except IO.Error (Option (Nat × IO.Error)))) := #[]
    for w in [:sharedWorkers] do
      sharedTasks := sharedTasks.push <| ← IO.asTask do
        let mut pos := w
        while pos < sharedIndexed.size do
          let (modIdx, owner) := sharedIndexed[pos]!
          try
            require ((common.getModuleIdx? owner).isSome)
              s!"{owner}: module absent from compiled environment"
            let ownsMain := commonMainOwner? == some owner
            require (ownsMain == (owner == `Bootstrap))
              s!"{owner}: compiled main and executable inventory disagree"
            for (theoremName, implementation) in anchorsByOwner.find? owner |>.getD #[] do
              anchorSet common maintainedExecSet owner theoremName implementation
          catch err =>
            return some (modIdx, err)
          pos := pos + sharedWorkers
        return none
    let entryWorkers := min 6 (max 1 entryStates.size)
    let mut entryTasks : Array (Task (Except IO.Error
        (AcornTheoremCount.Counts × Array (Nat × Name) × Option (Nat × IO.Error)))) := #[]
    for w in [:entryWorkers] do
      entryTasks := entryTasks.push <| ← IO.asTask do
        let mut locCounts : AcornTheoremCount.Counts := {}
        let mut locCounted : Array (Nat × Name) := #[]
        let mut pos := w
        while pos < entryStates.size do
          let (modIdx, owner, st) := entryStates[pos]!
          try
            let imps := #[{ module := owner, importAll := true, isMeta := true : Import }]
            let env ← finalizeImport st imps {} (leakEnv := false) (loadExts := false)
            let localCache ← IO.mkRef verifiedSnap
            AcornArtifacts.verifyLoadedEnv admitted owner env true requireObj (some localCache)
            require ((env.getModuleIdx? owner).isSome)
              s!"{owner}: module absent from compiled environment"
            let ownsMain ← match env.find? `main with
              | some _ => do pure ((← ownerOf env `main) == owner)
              | none => pure false
            require ownsMain
              s!"{owner}: compiled main and executable inventory disagree"
            let entryMaintained :=
              if AcornModuleInventory.isToolingModule owner then modulesSet else maintainedExecSet
            entryContractSet env entryMaintained owner (← importClosure env owner)
            auditEntryEnvelopeSpecs env owner
            for (theoremName, implementation) in anchorsByOwner.find? owner |>.getD #[] do
              anchorSet env maintainedExecSet owner theoremName implementation
            if countTheorems && projectsSet.contains owner && !includedSet.contains owner then
              let extra ← AcornTheoremCount.countEnvironment env #[owner]
              locCounts := locCounts.add extra
              locCounted := locCounted.push (modIdx, owner)
          catch err =>
            return (locCounts, locCounted, some (modIdx, err))
          pos := pos + entryWorkers
        return (locCounts, locCounted, none)
    let sharedResults := sharedTasks.map Task.get
    let entryResults := entryTasks.map Task.get
    let countCommonRes? := countCommonTask?.map Task.get
    let regRes := regTask.get
    let envSpecRes := envSpecTask.get
    let targetsRes := targetsTask.get
    let joinCorpus : IO Unit := do
      if let some t := corpusDocTask? then
        let _ := t.get
    let allEntries ← match targetsRes with
      | .ok v => pure v
      | .error err =>
        joinCorpus
        throw err
    try
      for (owner, _) in AcornOwnership.entryUses do
        require (allEntries.any (·.2 == owner)) s!"stale entry contract {owner}"
    catch err =>
      joinCorpus
      throw err
    let entries := if hostApps then allEntries
      else allEntries.filter fun entry => !AcornModuleInventory.isDeferredHostAppModule entry.2
    let actualEntrySet := entries.foldl (fun s e => s.insert e.2) ({} : NameSet)
    try
      require (entries.all (fun e => expectedEntrySet.contains e.2) &&
          entryOwners.all (fun m => actualEntrySet.contains m))
        "executable inventory changed during audit"
    catch err =>
      joinCorpus
      throw err
    let mut bestInspectErr? : Option (Nat × IO.Error) := none
    let recordInspectErr (best? : Option (Nat × IO.Error)) (cand : Nat × IO.Error) :
        Option (Nat × IO.Error) :=
      match best? with
      | none => some cand
      | some (bi, _) => if cand.1 < bi then some cand else best?
    for r in sharedResults do
      match r with
      | .error err => bestInspectErr? := recordInspectErr bestInspectErr? (modules.size, err)
      | .ok (some e) => bestInspectErr? := recordInspectErr bestInspectErr? e
      | .ok none => pure ()
    let mut entryCounts : AcornTheoremCount.Counts := {}
    let mut extraCounted : Array (Nat × Name) := #[]
    for r in entryResults do
      match r with
      | .error err => bestInspectErr? := recordInspectErr bestInspectErr? (modules.size, err)
      | .ok (locCounts, locCounted, locErr?) =>
        if let some e := locErr? then
          bestInspectErr? := recordInspectErr bestInspectErr? e
        entryCounts := entryCounts.add locCounts
        extraCounted := extraCounted ++ locCounted
    if let some (_, err) := bestInspectErr? then
      joinCorpus
      throw err
    let counts ← match countCommonRes? with
      | some (.ok commonCounts) => pure (commonCounts.add entryCounts)
      | some (.error err) =>
        joinCorpus
        throw err
      | none => pure entryCounts
    let counted := included ++ (extraCounted.qsort fun a b => a.1 < b.1).map Prod.snd
    let registered ← match regRes with
      | .ok v => pure v
      | .error err =>
        joinCorpus
        throw err
    let boundEnvelopes ← match envSpecRes with
      | .ok v => pure v
      | .error err =>
        joinCorpus
        throw err
    IO.println (s!"ownership: {modules.size} maintained modules, {entries.size} native entries, " ++
      s!"{activeAnchors.size} required execution/proof links, " ++
      s!"{registered} registered decisions, {boundEnvelopes} layout-bound envelope specs")
    if countTheorems then
      try
        let countedSet := toNameSet counted
        require (projects.all countedSet.contains && counted.size == projects.size)
          "incomplete or duplicate theorem-owner admission"
      catch error =>
        joinCorpus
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

private theorem selfCheck_orphanModules :
    (checkActiveRootReachabilityPure
      [`Entry.AcornCore, `Acorn.State]
      [(`Entry.AcornCore, [`Acorn.State]), (`Acorn.State, [])]).isOk = true ∧
    (checkActiveRootReachabilityPure
      [`Entry.AcornCore, `AcornVerif.Orphan]
      [(`Entry.AcornCore, []), (`AcornVerif.Orphan, [])]).isOk = false ∧
    (checkActiveRootReachabilityPure
      [`AcornVerif.Orphan]
      [(`AcornVerif.Orphan, [])]).isOk = false ∧
    (checkActiveRootReachabilityPure
      [`Entry.AcornCore, `AcornVerif, `AcornVerif.Orphan]
      [(`Entry.AcornCore, []), (`AcornVerif, [`AcornVerif.Orphan]),
        (`AcornVerif.Orphan, [])]).isOk = false ∧
    (checkActiveRootReachabilityPure
      [`Entry.AcornCore, `AcornVerif, `AcornVerif.Orphan]
      [(`Entry.AcornCore, [`AcornVerif]), (`AcornVerif, [`AcornVerif.Orphan]),
        (`AcornVerif.Orphan, [])]).isOk = false ∧
    (checkActiveRootReachabilityPure
      [`Entry.AcornCore, `Acorn.Host.Checkpoint.Codec, `AcornVerif.Orphan]
      [(`Entry.AcornCore, [`Acorn.Host.Checkpoint.Codec]),
        (`Acorn.Host.Checkpoint.Codec, [`AcornVerif.Orphan]),
        (`AcornVerif.Orphan, [])]).isOk = false ∧
    (checkActiveRootReachabilityPure
      [`Entry.AcornCore, `Acorn.Host.Checkpoint.Format, `AcornVerif.Orphan]
      [(`Entry.AcornCore, [`Acorn.Host.Checkpoint.Format]),
        (`Acorn.Host.Checkpoint.Format, [`AcornVerif.Orphan]),
        (`AcornVerif.Orphan, [])]).isOk = false ∧
    (checkActiveRootReachabilityPure
      [`AcornVerif.Intent.Required, `AcornContractsVerif.LeanIntentBridge, `AcornVerif.Orphan]
      [(`AcornVerif.Intent.Required, [`AcornContractsVerif.LeanIntentBridge]),
        (`AcornContractsVerif.LeanIntentBridge, [`AcornVerif.Orphan]),
        (`AcornVerif.Orphan, [])]).isOk = false ∧
    (checkActiveRootReachabilityPure
      [`Entry.AcornCore, `AcornVerif.CycleA, `AcornVerif.CycleB]
      [(`Entry.AcornCore, []), (`AcornVerif.CycleA, [`AcornVerif.CycleB]),
        (`AcornVerif.CycleB, [`AcornVerif.CycleA])]).isOk = false ∧
    (checkActiveRootReachabilityPure
      [`Bootstrap, `Entry.AcornCore, `AcornVerif.Intent.Required, `AcornVerif.Intent.Executions,
        `AcornVerif.Targets.Registry, `AcornVerif.ChallengeBoard, `Acorn.Core.Decisions,
        `AcornVerif.Core.Decisions, `AcornTools.AxiomPins.AcornCore]
      []).isOk = true ∧
    (checkActiveRootReachabilityPure
      [`Entry.AcornCore, `Acorn.Mid1, `Acorn.Mid2, `AcornContracts.Leaf]
      [(`Entry.AcornCore, [`Acorn.Mid1]), (`Acorn.Mid1, [`Acorn.Mid2]),
        (`Acorn.Mid2, [`AcornContracts.Leaf, `Acorn.Mid1]), (`AcornContracts.Leaf, [])]).isOk =
      true ∧
    (checkActiveRootReachabilityPure
      [`Entry.AcornViewer, `AcornVerif.Orphan]
      [(`Entry.AcornViewer, [`AcornVerif.Orphan]), (`AcornVerif.Orphan, [])]).isOk = false ∧
    (checkActiveRootReachabilityPure [] []).isOk = false ∧
    (checkActiveRootReachabilityPure [`AcornVerif] []).isOk = false ∧
    isUmbrellaBarrel `Acorn = true ∧
    isUmbrellaBarrel `AcornVerif = true ∧
    isUmbrellaBarrel `AcornTools = true ∧
    isUmbrellaBarrel `NativeApp = true ∧
    isUmbrellaBarrel `Acorn.Host.Checkpoint.Codec = true ∧
    isUmbrellaBarrel `Acorn.Host.Checkpoint.Format = true ∧
    isUmbrellaBarrel `AcornContractsVerif.LeanIntentBridge = true ∧
    isUmbrellaBarrel `AcornContracts = true ∧
    isUmbrellaBarrel `AcornContractsVerif = true ∧
    isUmbrellaBarrel `AcornWorlds = true ∧
    isUmbrellaBarrel `AcornPrimitives = true ∧
    isUmbrellaBarrel `AcornAgentV2 = true ∧
    isActiveRoot `AcornVerif = false ∧
    isActiveRoot `AcornTools = false ∧
    isActiveRoot `Acorn.Host.Checkpoint.Codec = false ∧
    isActiveRoot `Acorn.Host.Checkpoint.Format = false ∧
    isActiveRoot `AcornContractsVerif.LeanIntentBridge = false ∧
    isActiveRoot `AcornTools.OrphanHelper = false ∧
    isActiveRoot `AcornTools.AxiomPins.Core = false ∧
    isActiveRoot `AcornVerif.Intent = false ∧
    isActiveRoot `AcornVerif.Intent.Orphan = false ∧
    isActiveRoot `AcornVerif.Targets = false ∧
    isActiveRoot `AcornDocument = false ∧
    isActiveRoot `AcornVerif.ChallengeFindings = false ∧
    isActiveRoot `AcornVerif.Landings = false ∧
    isActiveRoot `Entry.AcornViewer = false ∧
    isActiveRoot `Acorn.Host.Viewer.Decisions = false ∧
    isActiveRoot `AcornTools.AxiomPins.Viewer = false ∧
    isActiveRoot `AcornRung1Archive.Targets.LearnedState = false ∧
    (AcornModuleInventory.checkShardsCoveredPure `AcornTools.AxiomPins
      ([`Acorn.State] ++ AcornModuleInventory.registeredAxiomPinShards)
      AcornModuleInventory.registeredAxiomPinShards).isOk = true ∧
    (AcornModuleInventory.checkShardsCoveredPure `AcornTools.AxiomPins
      (AcornModuleInventory.registeredAxiomPinShards ++ [`AcornTools.AxiomPins.Extra])
      AcornModuleInventory.registeredAxiomPinShards).isOk = false ∧
    (AcornModuleInventory.checkShardsCoveredPure `AcornTools.AxiomPins
      (AcornModuleInventory.registeredAxiomPinShards.drop 1)
      AcornModuleInventory.registeredAxiomPinShards).isOk = false ∧
    AcornModuleInventory.registeredAxiomPinShards.length = 9 ∧
    (checkDecisionRegistryCoveragePure
      [`Acorn.Core.Decisions, `AcornVerif.Core.Decisions, `Acorn.State]
      [`Acorn.Core.Decisions] [`AcornVerif.Core.Decisions]).isOk = true ∧
    (checkDecisionRegistryCoveragePure
      [`Acorn.Core.Decisions, `Acorn.Fake.Decisions]
      [`Acorn.Core.Decisions] []).isOk = false ∧
    (checkDecisionRegistryCoveragePure
      [`AcornVerif.Core.Decisions, `AcornVerif.Fake.Decisions]
      [] [`AcornVerif.Core.Decisions]).isOk = false := by
  decide

private theorem checkEnvelopeSpecTagsAux_sound
    (allEntries entries : List (Name × UInt64 × UInt64))
    (hOk : (checkEnvelopeSpecTagsAux allEntries entries).isOk = true) :
    (entries.map fun e => e.2.2).Nodup ∧
    (∀ e ∈ entries, e.2.2 ≠ e.2.1) ∧
    (∀ e1 ∈ entries, ∀ e2 ∈ allEntries, e1.2.2 ≠ e2.2.1) := by
  induction entries with
  | nil =>
    refine ⟨List.Pairwise.nil, ?_, ?_⟩
    · intro _ hMem
      cases hMem
    · intro _ hMem
      cases hMem
  | cons head tail ih =>
    rcases head with ⟨decl, fam, tag⟩
    unfold checkEnvelopeSpecTagsAux at hOk
    by_cases hDecl : (findDeclEntry tail decl).isSome = true
    · simp [hDecl, Except.isOk, Except.toBool] at hOk
    · simp only [hDecl] at hOk
      by_cases hSelf : (tag == fam) = true
      · simp [hSelf, Except.isOk, Except.toBool] at hOk
      · simp only [hSelf] at hOk
        cases hTag : findTagEntry tail tag with
        | some found =>
          simp [hTag, Except.isOk, Except.toBool] at hOk
        | none =>
          simp only [hTag] at hOk
          cases hFam : findFamilyEntry allEntries tag with
          | some found =>
            simp [hFam, Except.isOk, Except.toBool] at hOk
          | none =>
            simp only [hFam] at hOk
            obtain ⟨hNodup, hSelfTail, hDisjTail⟩ := ih hOk
            have hSelfNe : tag ≠ fam := fun hEq => hSelf (beq_iff_eq.mpr hEq)
            have hTagNone : ∀ e ∈ tail, tag ≠ e.2.2 := by
              intro e hMem hEq
              have hFalse := List.find?_eq_none.mp hTag e hMem
              exact hFalse (beq_iff_eq.mpr hEq.symm)
            have hFamNone : ∀ e ∈ allEntries, tag ≠ e.2.1 := by
              intro e hMem hEq
              have hFalse := List.find?_eq_none.mp hFam e hMem
              exact hFalse (beq_iff_eq.mpr hEq.symm)
            refine ⟨?_, ?_, ?_⟩
            · rw [List.map_cons]
              refine List.pairwise_cons.mpr ⟨?_, hNodup⟩
              intro t hMem
              obtain ⟨e, hIn, rfl⟩ := List.mem_map.mp hMem
              exact hTagNone e hIn
            · intro e hMem
              rcases List.mem_cons.mp hMem with rfl | hIn
              · exact hSelfNe
              · exact hSelfTail e hIn
            · intro e1 hMem1 e2 hMem2
              rcases List.mem_cons.mp hMem1 with rfl | hIn
              · exact hFamNone e2 hMem2
              · exact hDisjTail e1 hIn e2 hMem2

theorem checkEnvelopeSpecTagsPure_sound (entries : List (Name × UInt64 × UInt64))
    (hOk : (checkEnvelopeSpecTagsPure entries).isOk = true) :
    entries ≠ [] ∧
    (entries.map fun e => e.2.2).Nodup ∧
    (∀ e ∈ entries, e.2.2 ≠ e.2.1) ∧
    (∀ e1 ∈ entries, ∀ e2 ∈ entries, e1.2.2 ≠ e2.2.1) := by
  unfold checkEnvelopeSpecTagsPure at hOk
  cases entries with
  | nil => simp [Except.isOk, Except.toBool] at hOk
  | cons head tail =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at hOk
    obtain ⟨hNodup, hSelf, hDisj⟩ := checkEnvelopeSpecTagsAux_sound (head :: tail) (head :: tail) hOk
    exact ⟨List.cons_ne_nil head tail, hNodup, hSelf, hDisj⟩

@[expose] def mkSynthU64Lit (n : Nat) : Expr :=
  let nl := Expr.lit (.natVal n)
  Expr.app (Expr.app (Expr.app (.const `OfNat.ofNat []) (.const `UInt64 [])) nl)
    (Expr.app (.const `UInt64.instOfNat []) nl)

@[expose] def mkSynthEnvelopeSpec (famExpr tagExpr : Expr) : Expr :=
  let dummy := Expr.const `Unit.unit []
  Expr.app
    (Expr.app
      (Expr.app
        (Expr.app
          (Expr.app
            (Expr.app
              (Expr.app (.const `Acorn.Checkpoint.EnvelopeSpec.mk []) famExpr)
              dummy)
            tagExpr)
          dummy)
        dummy)
      dummy)
    dummy

@[expose] def mkSynthTaggedWitness (specExpr innerExpr : Expr) : Expr :=
  let dummy := Expr.const `Unit.unit []
  Expr.app
    (Expr.app
      (Expr.app
        (Expr.app
          (Expr.app
            (Expr.app (.const `Acorn.Checkpoint.taggedFormat_boundedExact []) dummy)
            specExpr)
          innerExpr)
        dummy)
      dummy)
    dummy

@[expose] def mkSynthCodecFormat (ty codec : Expr) : Expr :=
  Expr.app (Expr.app (.const `Acorn.Checkpoint.Codec.format []) ty) codec

@[expose] def mkSynthPairFormat (a b l r : Expr) : Expr :=
  Expr.app (Expr.app (Expr.app (Expr.app (.const `Acorn.Checkpoint.Format.pair []) a) b) l) r

@[expose] def mkSynthVectorFormat (a inner count : Expr) : Expr :=
  Expr.app (Expr.app (Expr.app (.const `Acorn.Checkpoint.Format.vector []) a) inner) count

@[expose] def mkSynthOptionFormat (a inner : Expr) : Expr :=
  Expr.app (Expr.app (.const `Acorn.Checkpoint.Format.option []) a) inner

@[expose] def mkSynthMapFormat (a b inner : Expr) : Expr :=
  let dummy := Expr.const `Unit.unit []
  Expr.app
    (Expr.app
      (Expr.app (Expr.app (Expr.app (.const `Acorn.Checkpoint.Format.map []) a) b) inner)
      dummy)
    dummy

@[expose] def mkSynthFilterMapFormat (a b inner pack : Expr) : Expr :=
  let dummy := Expr.const `Unit.unit []
  Expr.app
    (Expr.app
      (Expr.app (Expr.app (Expr.app (.const `Acorn.Checkpoint.Format.filterMap []) a) b) inner)
      pack)
    dummy

@[expose] def syntheticEnvelopeLookup (n : Name) : Option Expr :=
  let type0 := Expr.sort (.succ .zero)
  let u64Ty := Expr.const `UInt64 []
  let b32Ty := Expr.const `Acorn.Binary32 []
  let rngTy := Expr.const `Acorn.Rng.Xoshiro256 []
  let fin32Ty := Expr.const `Acorn.DiagonalRtu.Finite32 []
  let nzRngTy := Expr.app (Expr.app (.const `Subtype []) rngTy) (.const `Unit.unit [])
  let u64Fmt := mkSynthCodecFormat u64Ty (.const `Acorn.Checkpoint.u64Codec [])
  let u32Fmt := mkSynthCodecFormat (.const `UInt32 []) (.const `Acorn.Checkpoint.u32Codec [])
  let rawB32Fmt := mkSynthCodecFormat b32Ty (.const `Acorn.Checkpoint.binary32Codec [])
  let rawRngInner :=
    mkSynthPairFormat u64Ty u64Ty u64Fmt
      (mkSynthPairFormat u64Ty u64Ty u64Fmt
        (mkSynthPairFormat u64Ty u64Ty u64Fmt u64Fmt))
  let ditePack := Expr.lam `x b32Ty
    (Expr.app (Expr.app (Expr.app (Expr.app (Expr.app (.const `dite [])
      (.const `Unit [])) (.const `Unit [])) (.const `Unit []))
      (Expr.lam `h (.const `Unit []) (Expr.app (.const `Option.some []) (.bvar 1)) .default))
      (Expr.lam `h (.const `Unit []) (.const `Option.none []) .default)) .default
  let somePack := Expr.lam `x b32Ty (Expr.app (.const `Option.some []) (.bvar 0)) .default
  if AcornModuleInventory.nameEq n `Synth.FamA then some (mkSynthU64Lit 0x1111)
  else if AcornModuleInventory.nameEq n `Synth.TagA then some (mkSynthU64Lit 0x2222)
  else if AcornModuleInventory.nameEq n `Synth.TagAAlias then some (.const `Synth.TagA [])
  else if AcornModuleInventory.nameEq n `Synth.CycleTag then some (.const `Synth.CycleTag [])
  else if AcornModuleInventory.nameEq n `Synth.Raw32Alias then some b32Ty
  else if AcornModuleInventory.nameEq n `Synth.NonZeroAlias then some nzRngTy
  else if AcornModuleInventory.nameEq n `Synth.SpecAlias then
    some (.const `Acorn.Checkpoint.EnvelopeSpec [])
  else if AcornModuleInventory.nameEq n `Synth.SpecParamAlias then
    some (.lam `n (.const `Nat []) (.const `Acorn.Checkpoint.EnvelopeSpec []) .default)
  else if AcornModuleInventory.nameEq n `Synth.BEAlias then
    some (.lam `f type0 (.app (.const `Acorn.Checkpoint.Format.BoundedExact []) (.bvar 0)) .default)
  else if AcornModuleInventory.nameEq n `Synth.RawB32Alias then some rawB32Fmt
  else if AcornModuleInventory.nameEq n `Synth.GoodAdmit then some ditePack
  else if AcornModuleInventory.nameEq n `Synth.AlwaysSomeAdmit then some somePack
  else if AcornModuleInventory.nameEq n `Synth.Finite32Fmt then
    some (mkSynthFilterMapFormat b32Ty fin32Ty (.const `Synth.RawB32Alias []) (.const `Synth.GoodAdmit []))
  else if AcornModuleInventory.nameEq n `Synth.XoshiroRawFmt then
    some (mkSynthMapFormat u64Ty rngTy rawRngInner)
  else if AcornModuleInventory.nameEq n `Synth.XoshiroFmt then
    some (mkSynthFilterMapFormat rngTy (.const `Synth.NonZeroAlias [])
      (.const `Synth.XoshiroRawFmt []) (.const `Synth.GoodAdmit []))
  else if AcornModuleInventory.nameEq n `Synth.MatrixFmt then
    some (.lam `α type0
      (.lam `elem type0
        (.lam `r (.const `Nat [])
          (.lam `c (.const `Nat [])
            (mkSynthVectorFormat (.bvar 3)
              (mkSynthVectorFormat (.bvar 3) (.bvar 2) (.bvar 0))
              (.bvar 1)) .default) .default) .default) .default)
  else if AcornModuleInventory.nameEq n `Synth.CycleFmt then some (.const `Synth.CycleFmt [])
  else if AcornModuleInventory.nameEq n `Synth.ForgedB32Map then
    some (mkSynthMapFormat (.const `UInt32 []) (.const `Synth.Raw32Alias []) u32Fmt)
  else none

private theorem selfCheck_envelopeSpec_closedSubset :
    let u64Ty := Expr.const `UInt64 []
    let b32Ty := Expr.const `Acorn.Binary32 []
    let rngTy := Expr.const `Acorn.Rng.Xoshiro256 []
    let fin32Ty := Expr.const `Acorn.DiagonalRtu.Finite32 []
    let fakeTy := Expr.const `Synth.FakeFloat []
    let u64Fmt := mkSynthCodecFormat u64Ty (.const `Acorn.Checkpoint.u64Codec [])
    let u32Fmt := mkSynthCodecFormat (.const `UInt32 []) (.const `Acorn.Checkpoint.u32Codec [])
    let rawB32Fmt := mkSynthCodecFormat b32Ty (.const `Acorn.Checkpoint.binary32Codec [])
    let goodSpec := mkSynthEnvelopeSpec (.const `Synth.FamA []) (.const `Synth.TagAAlias [])
    let letSpec := Expr.letE `t u64Ty (mkSynthU64Lit 0x3333)
      (mkSynthEnvelopeSpec (.const `Synth.FamA []) (.bvar 0)) false
    let ofNatSpec := mkSynthEnvelopeSpec
      (Expr.app (.const `UInt64.ofNat []) (.lit (.natVal 0x4444)))
      (Expr.app (.const `UInt64.ofBitVec [])
        (Expr.app (Expr.app (.const `BitVec.ofNat []) (.lit (.natVal 64))) (.lit (.natVal 0x5555))))
    let paramSpec := Expr.lam `tag u64Ty
      (mkSynthEnvelopeSpec (.const `Synth.FamA []) (.bvar 0)) .default
    let computedSpec := mkSynthEnvelopeSpec (.const `Synth.FamA [])
      (Expr.app (.const `Acorn.Rng.hash3 []) (mkSynthU64Lit 1))
    let fakeOfNatTag :=
      Expr.app (Expr.app (Expr.app (.const `OfNat.ofNat []) u64Ty) (.lit (.natVal 7)))
        (Expr.app (.const `Synth.FakeInst []) (.lit (.natVal 7)))
    let fakeInstSpec := mkSynthEnvelopeSpec (.const `Synth.FamA []) fakeOfNatTag
    let cycleSpec := mkSynthEnvelopeSpec (.const `Synth.FamA []) (.const `Synth.CycleTag [])
    let opaqueSpec := mkSynthEnvelopeSpec (.const `Synth.FamA []) (.const `Synth.OpaqueTag [])
    let wrappedSpec := Expr.lam `w u64Ty (Expr.app (.const `Synth.HelperSpec []) (.bvar 0)) .default
    let overflowTag := mkSynthU64Lit (UInt64.size + 1)
    let overflowSpec := mkSynthEnvelopeSpec (.const `Synth.FamA []) overflowTag
    let goodComposite :=
      mkSynthMapFormat u64Ty fakeTy
        (mkSynthPairFormat u64Ty u64Ty
          (Expr.app (Expr.app (Expr.app (Expr.app (.const `Synth.MatrixFmt []) fin32Ty)
            (.const `Synth.Finite32Fmt [])) (.lit (.natVal 4))) (.lit (.natVal 4)))
          (mkSynthPairFormat u64Ty u64Ty
            (.const `Synth.XoshiroFmt [])
            (mkSynthOptionFormat u64Ty u64Fmt)))
    let outerFilterGood :=
      mkSynthFilterMapFormat fakeTy fakeTy goodComposite (.const `Synth.GoodAdmit [])
    let outerFilterSneakyB32 :=
      mkSynthFilterMapFormat u64Ty fakeTy
        (mkSynthPairFormat u64Ty b32Ty u64Fmt rawB32Fmt)
        (.const `Synth.GoodAdmit [])
    let outerFilterSneakyRng :=
      mkSynthFilterMapFormat u64Ty fakeTy
        (mkSynthPairFormat u64Ty rngTy u64Fmt (.const `Synth.XoshiroRawFmt []))
        (.const `Synth.GoodAdmit [])
    let badPairB32 := mkSynthPairFormat u64Ty b32Ty u64Fmt rawB32Fmt
    let badVecB32 := mkSynthVectorFormat b32Ty (.const `Synth.RawB32Alias []) (.lit (.natVal 8))
    let badOptRng := mkSynthOptionFormat rngTy (.const `Synth.XoshiroRawFmt [])
    let badMatrixB32 :=
      Expr.app (Expr.app (Expr.app (Expr.app (.const `Synth.MatrixFmt []) b32Ty)
        rawB32Fmt) (.lit (.natVal 4))) (.lit (.natVal 4))
    let badLetAlias := Expr.letE `f (.sort .zero) rawB32Fmt
      (mkSynthPairFormat u64Ty b32Ty u64Fmt (.bvar 0)) false
    let badFilterOutputRaw :=
      mkSynthFilterMapFormat b32Ty b32Ty rawB32Fmt (.const `Synth.GoodAdmit [])
    let badFilterAlwaysSome :=
      mkSynthFilterMapFormat b32Ty fakeTy rawB32Fmt (.const `Synth.AlwaysSomeAdmit [])
    let badFilterBareSome :=
      mkSynthFilterMapFormat b32Ty fakeTy rawB32Fmt (Expr.app (.const `Option.some []) b32Ty)
    let badFilterOpaquePack :=
      mkSynthFilterMapFormat b32Ty fakeTy rawB32Fmt (.const `Synth.OpaqueAdmit [])
    let badMapContainerRaw :=
      mkSynthMapFormat u64Ty (Expr.app (Expr.app (.const `Prod []) b32Ty) u64Ty)
        (mkSynthPairFormat (.const `UInt32 []) u64Ty u32Fmt u64Fmt)
    let badCodecPair :=
      mkSynthCodecFormat fakeTy
        (Expr.app (Expr.app (.const `Acorn.Checkpoint.Codec.pair [])
          (.const `Acorn.Checkpoint.binary32Codec []))
          (.const `Acorn.Checkpoint.u64Codec []))
    let badDirectMk := Expr.app (.const `Acorn.Checkpoint.Format.mk []) (.const `Unit.unit [])
    let goodWitness := mkSynthTaggedWitness (.const `Synth.SpecA []) outerFilterGood
    let badWitnessRaw := mkSynthTaggedWitness (.const `Synth.SpecA []) badPairB32
    let badWitnessWrongSpec := mkSynthTaggedWitness (.const `Synth.SpecB []) outerFilterGood
    let isTagPair (r : Except String (UInt64 × UInt64)) (fam tag : UInt64) : Bool :=
      match r with
      | .ok (f, t) => f == fam && t == tag
      | .error _ => false
    let isSomeName (r : Option Name) (expected : Name) : Bool :=
      match r with
      | some n => AcornModuleInventory.nameEq n expected
      | none => false
    isTagPair (extractEnvelopeSpecTagsPure syntheticEnvelopeLookup `Synth.SpecA goodSpec)
      0x1111 0x2222 = true ∧
    isTagPair (extractEnvelopeSpecTagsPure syntheticEnvelopeLookup `Synth.SpecLet letSpec)
      0x1111 0x3333 = true ∧
    isTagPair (extractEnvelopeSpecTagsPure syntheticEnvelopeLookup `Synth.SpecOfNat ofNatSpec)
      0x4444 0x5555 = true ∧
    isTagPair (extractEnvelopeSpecTagsPure syntheticEnvelopeLookup `Synth.SpecOverflow overflowSpec)
      0x1111 1 = true ∧
    (extractEnvelopeSpecTagsPure syntheticEnvelopeLookup `Synth.SpecParam paramSpec).isOk = false ∧
    (extractEnvelopeSpecTagsPure syntheticEnvelopeLookup `Synth.SpecComp computedSpec).isOk = false ∧
    (extractEnvelopeSpecTagsPure syntheticEnvelopeLookup `Synth.SpecFake fakeInstSpec).isOk = false ∧
    (extractEnvelopeSpecTagsPure syntheticEnvelopeLookup `Synth.SpecCycle cycleSpec).isOk = false ∧
    (extractEnvelopeSpecTagsPure syntheticEnvelopeLookup `Synth.SpecOpaque opaqueSpec).isOk = false ∧
    (extractEnvelopeSpecTagsPure syntheticEnvelopeLookup `Synth.SpecWrap wrappedSpec).isOk = false ∧
    (checkEnvelopeSpecTagsPure [(`Synth.A, 1, 10), (`Synth.B, 2, 20)]).isOk = true ∧
    (checkEnvelopeSpecTagsPure [(`Synth.A, 1, 10), (`Synth.B, 1, 20)]).isOk = true ∧
    (checkEnvelopeSpecTagsPure []).isOk = false ∧
    (checkEnvelopeSpecTagsPure [(`Synth.A, 1, 1)]).isOk = false ∧
    (checkEnvelopeSpecTagsPure [(`Synth.A, 1, 10), (`Synth.B, 2, 10)]).isOk = false ∧
    (checkEnvelopeSpecTagsPure [(`Synth.A, 1, 2), (`Synth.B, 2, 20)]).isOk = false ∧
    (checkEnvelopeSpecTagsPure [(`Synth.B, 2, 20), (`Synth.A, 1, 2)]).isOk = false ∧
    (checkEnvelopeSpecTagsPure [(`Synth.A, 1, 10), (`Synth.A, 2, 20)]).isOk = false ∧
    isSomeName (returnHeadNameResolved syntheticEnvelopeLookup (.const `Synth.SpecAlias []))
      `Acorn.Checkpoint.EnvelopeSpec = true ∧
    isSomeName (returnHeadNameResolved syntheticEnvelopeLookup
      (Expr.app (.const `Synth.SpecParamAlias []) (.lit (.natVal 0))))
      `Acorn.Checkpoint.EnvelopeSpec = true ∧
    isSomeName (returnHeadNameResolved syntheticEnvelopeLookup
      (Expr.app (.const `Synth.BEAlias []) (.const `Unit.unit [])))
      `Acorn.Checkpoint.Format.BoundedExact = true ∧
    (checkFormatRefinedLeavesPure syntheticEnvelopeLookup (.const `Synth.Finite32Fmt [])).isOk = true ∧
    (checkFormatRefinedLeavesPure syntheticEnvelopeLookup (.const `Synth.XoshiroFmt [])).isOk = true ∧
    (checkFormatRefinedLeavesPure syntheticEnvelopeLookup goodComposite).isOk = true ∧
    (checkFormatRefinedLeavesPure syntheticEnvelopeLookup outerFilterGood).isOk = true ∧
    (checkFormatRefinedLeavesPure syntheticEnvelopeLookup rawB32Fmt).isOk = false ∧
    (checkFormatRefinedLeavesPure syntheticEnvelopeLookup (.const `Synth.RawB32Alias [])).isOk = false ∧
    (checkFormatRefinedLeavesPure syntheticEnvelopeLookup (.const `Synth.XoshiroRawFmt [])).isOk = false ∧
    (checkFormatRefinedLeavesPure syntheticEnvelopeLookup badPairB32).isOk = false ∧
    (checkFormatRefinedLeavesPure syntheticEnvelopeLookup badVecB32).isOk = false ∧
    (checkFormatRefinedLeavesPure syntheticEnvelopeLookup badOptRng).isOk = false ∧
    (checkFormatRefinedLeavesPure syntheticEnvelopeLookup badMatrixB32).isOk = false ∧
    (checkFormatRefinedLeavesPure syntheticEnvelopeLookup badLetAlias).isOk = false ∧
    (checkFormatRefinedLeavesPure syntheticEnvelopeLookup outerFilterSneakyB32).isOk = false ∧
    (checkFormatRefinedLeavesPure syntheticEnvelopeLookup outerFilterSneakyRng).isOk = false ∧
    (checkFormatRefinedLeavesPure syntheticEnvelopeLookup (.const `Synth.ForgedB32Map [])).isOk = false ∧
    (checkFormatRefinedLeavesPure syntheticEnvelopeLookup badFilterOutputRaw).isOk = false ∧
    (checkFormatRefinedLeavesPure syntheticEnvelopeLookup badFilterAlwaysSome).isOk = false ∧
    (checkFormatRefinedLeavesPure syntheticEnvelopeLookup badFilterBareSome).isOk = false ∧
    (checkFormatRefinedLeavesPure syntheticEnvelopeLookup badFilterOpaquePack).isOk = false ∧
    (checkFormatRefinedLeavesPure syntheticEnvelopeLookup badMapContainerRaw).isOk = false ∧
    (checkFormatRefinedLeavesPure syntheticEnvelopeLookup badCodecPair).isOk = false ∧
    (checkFormatRefinedLeavesPure syntheticEnvelopeLookup badDirectMk).isOk = false ∧
    (checkFormatRefinedLeavesPure syntheticEnvelopeLookup (.const `Synth.CycleFmt [])).isOk = false ∧
    (checkFormatRefinedLeavesPure syntheticEnvelopeLookup (.const `Synth.OpaqueFmt [])).isOk = false ∧
    (auditTaggedWitnessPure syntheticEnvelopeLookup `Synth.SpecA `Synth.WitA goodWitness).isOk = true ∧
    (auditTaggedWitnessPure syntheticEnvelopeLookup `Synth.SpecA `Synth.WitA badWitnessRaw).isOk = false ∧
    (auditTaggedWitnessPure syntheticEnvelopeLookup `Synth.SpecA `Synth.WitA badWitnessWrongSpec).isOk = false := by
  decide

end AcornOwnershipAudit

unsafe def main (args : List String) : IO UInt32 := do
  try
    match args with
    | ["source"] =>
      let modules ← AcornOwnershipAudit.sources
      IO.ofExcept (AcornModuleInventory.checkShardsCoveredPure `AcornTools.Ownership
        modules.toList AcornOwnership.registeredShards)
      IO.ofExcept (AcornModuleInventory.checkShardsCoveredPure `AcornTools.AxiomPins
        modules.toList AcornModuleInventory.registeredAxiomPinShards)
      let reachTask ← IO.asTask (prio := .dedicated)
        (AcornOwnershipAudit.checkSourceReachability modules)
      let targetsRes ← try
        discard (AcornOwnershipAudit.targets modules)
        pure (Except.ok ())
      catch e => pure (Except.error e)
      match reachTask.get with
      | .ok () => pure ()
      | .error e => throw e
      match targetsRes with
      | .ok () => pure ()
      | .error e => throw e
      IO.println "ownership: source modules and Lake entries admitted"
    | ["compiled"] => AcornOwnershipAudit.compiled
    | ["complete"] => AcornOwnershipAudit.compiled true
    | ["host-apps"] => AcornOwnershipAudit.compiled false true
    | _ => throw (IO.userError "usage: ownership-audit (source|compiled|complete|host-apps)")
    return 0
  catch error =>
    IO.eprintln s!"ownership-audit: {error}"
    return 1
