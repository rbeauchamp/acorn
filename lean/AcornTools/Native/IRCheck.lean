module

public import Lean.Environment
public import Lean.Compiler.IR.Basic
public import Lean.Data.NameMap.Basic
import Lean.Compiler.IR.CompilerM
import Lean.Compiler.ExternAttr
import Lean.Compiler.ExportAttr
import Lean.Compiler.NameMangling
import Lean.Compiler.ModPkgExt
import AcornTools.Artifacts
import AcornTools.ModuleInventory

namespace AcornNativeIRCheck
open Lean Lean.IR

private def hasPrefix (s pfx : String) : Bool :=
  pfx.toList.isPrefixOf s.toList

private def hasSuffix (s sfx : String) : Bool :=
  sfx.toList.isSuffixOf s.toList

private def splitOnSepAux (sep : List Char) : Nat → List Char → List Char → List (List Char)
  | 0, rest, cur => [cur.reverse ++ rest]
  | _ + 1, [], cur => [cur.reverse]
  | fuel + 1, c :: rest, cur =>
    if !sep.isEmpty && sep.isPrefixOf (c :: rest) then
      cur.reverse :: splitOnSepAux sep fuel ((c :: rest).drop sep.length) []
    else
      splitOnSepAux sep fuel rest (c :: cur)

private def splitOnSep (s sep : String) : List String :=
  let cs := s.toList
  (splitOnSepAux sep.toList (cs.length + 1) cs []).map String.ofList

private def joinWith (sep : String) : List String → String
  | [] => ""
  | [x] => x
  | x :: rest => x ++ sep ++ joinWith sep rest

private def formatNatDigits : Nat → Nat → List Char
  | 0, _ => []
  | fuel + 1, n =>
    let d := Char.ofNat ('0'.toNat + n % 10)
    if n < 10 then [d] else formatNatDigits fuel (n / 10) ++ [d]

private def formatNat (n : Nat) : String :=
  String.ofList (formatNatDigits (n + 1) n)

private def formatName : Name → String
  | .anonymous => ""
  | .str .anonymous seg => seg
  | .str parent seg => formatName parent ++ "." ++ seg
  | .num .anonymous n => formatNat n
  | .num parent n => formatName parent ++ "." ++ formatNat n

private def appendName (lhs : Name) : Name → Name
  | .anonymous => lhs
  | .str parent seg => .str (appendName lhs parent) seg
  | .num parent n => .num (appendName lhs parent) n

public inductive NameSeg where
  | str (value : String)
  | num (value : Nat)
  deriving BEq, Repr

public def nameSegs : Name → List NameSeg
  | .anonymous => []
  | .str parent seg => nameSegs parent ++ [.str seg]
  | .num parent n => nameSegs parent ++ [.num n]

public def stripTrailingStr (seg : String) : Name → Name
  | .str parent last => if last == seg then parent else .str parent last
  | other => other

public def hasTrailingStr (seg : String) : Name → Bool
  | .str _ last => last == seg
  | _ => false

public def mkPrivateNameIn (owner logical : Name) : Name :=
  appendName (.num (appendName `_private owner) 0) logical

private def dropUntilZero : List NameSeg → Option (List NameSeg)
  | [] => none
  | .num 0 :: rest => if rest.isEmpty then none else some rest
  | .str _ :: rest => dropUntilZero rest
  | .num _ :: _ => none

public def stripPrivateSegs : List NameSeg → Option (List NameSeg)
  | .str "_private" :: .str _ :: rest => dropUntilZero rest
  | _ => none

private def splitAtMarker (before : List NameSeg) :
    List NameSeg → Option (List NameSeg × List NameSeg)
  | [] => none
  | .str "_at_" :: rest => some (before.reverse, rest)
  | seg :: rest => splitAtMarker (seg :: before) rest

public def isSpecializedName (callee site : Name) (index : Nat) (cand : Name) : Bool :=
  if hasTrailingStr "_boxed" cand then
    false
  else
    let base := stripTrailingStr "_redArg" cand
    match splitAtMarker [] (nameSegs base) with
    | none => false
    | some (lhs, rhs) =>
      let expectedRhs := nameSegs site ++ [NameSeg.str ("spec_" ++ formatNat index)]
      let expectedCallee := nameSegs callee
      let calleeOk := lhs == expectedCallee || stripPrivateSegs lhs == some expectedCallee
      calleeOk && rhs == expectedRhs

public def isClosedOf (parent cand : Name) : Bool :=
  match cand with
  | .str owner seg =>
    hasPrefix seg "_closed_" &&
      (AcornArtifacts.nameEq owner parent ||
        AcornArtifacts.nameEq owner (.str parent "_redArg"))
  | _ => false

public inductive SubjectRef where
  | logical (name : Name)
  | exact (name : Name)
  | privateFn (logical : Name)
  | lambda (parent : Name) (index : Nat)
  | specialized (callee : Name) (site : Name) (index : Nat)
  | closedTerm (parent : Name) (index : Nat)
  deriving BEq, Repr

public inductive DirectTarget where
  | decl (name : Name)
  | exactDecl (name : Name)
  | privateDecl (owner : Name) (logical : Name)
  | lambda (parent : Name) (index : Nat)
  | specialized (callee : Name) (site : Name) (index : Nat)
  | cPrimitive (sym : String)
  | onceCell (op : String) (parent? : Option Name := none)
  | apply (arity : Nat)
  deriving BEq, Repr

public inductive ClosureTarget where
  | decl (name : Name)
  | exactDecl (name : Name)
  | lambda (parent : Name) (index : Nat)
  deriving BEq, Repr

public structure RouteSpec where
  owner : Name
  subject : SubjectRef
  calls : Array DirectTarget
  deriving BEq, Repr

public structure ClosureSpec where
  owner : Name
  subject : SubjectRef
  closures : Array ClosureTarget
  deriving BEq, Repr

public structure SelfTailJumpSpec where
  owner : Name
  subject : SubjectRef
  deriving BEq, Repr

public inductive CallTarget where
  | decl (name : Name)
  | cPrimitive (sym : String)
  | onceCell (op : String) (decl : Name)
  | apply (arity : Nat)
  deriving BEq, Repr

public structure CallTrace where
  directCalls : Array CallTarget
  closureTargets : Array Name
  deriving BEq, Repr

public def formatDirectTarget : DirectTarget → String
  | .decl name => formatName name
  | .exactDecl name => "exact:" ++ formatName name
  | .privateDecl owner logical => "private:" ++ formatName owner ++ ":" ++ formatName logical
  | .lambda parent idx => formatName parent ++ "._lam_" ++ formatNat idx
  | .specialized callee site idx =>
    formatName callee ++ "@(" ++ formatName site ++ ")#" ++ formatNat idx
  | .cPrimitive sym => "c:" ++ sym
  | .onceCell op none => "once:" ++ op
  | .onceCell op (some p) => "once:" ++ op ++ "(" ++ formatName p ++ ")"
  | .apply k => "apply_" ++ formatNat k

public def formatClosureTarget : ClosureTarget → String
  | .decl name => formatName name
  | .exactDecl name => "exact:" ++ formatName name
  | .lambda parent idx => formatName parent ++ "._lam_" ++ formatNat idx

public def onceOpOfType : IRType → String
  | .uint8 => "lean_uint8_once"
  | .uint16 => "lean_uint16_once"
  | .uint32 => "lean_uint32_once"
  | .uint64 => "lean_uint64_once"
  | .usize => "lean_usize_once"
  | .float => "lean_float_once"
  | .float32 => "lean_float32_once"
  | _ => "lean_obj_once"

public def classifyFap (env : Environment) (ty : IRType) (fn : Name)
    (args : Array Arg) : CallTarget :=
  match (Lean.getExternAttrData? env fn).bind (Lean.getExternEntryFor · `c) with
  | some (.standard _ cSym) => .cPrimitive cSym
  | some (.inline _ pat) => .cPrimitive pat
  | _ =>
    if args.isEmpty then
      match Lean.IR.findEnvDecl env fn with
      | some d =>
        if d.params.isEmpty then .onceCell (onceOpOfType ty) fn else .decl fn
      | none => .decl fn
    else
      .decl fn

private abbrev TraceLists := List CallTarget × List Name

private def appendTraceLists (a b : TraceLists) : TraceLists :=
  (a.1 ++ b.1, a.2 ++ b.2)

mutual
private def walkBodyLists (classify : IRType → Name → Array Arg → CallTarget) :
    FnBody → TraceLists × TraceLists
  | .jdecl _ _ val rest =>
    let (vBlock, vJp) := walkBodyLists classify val
    let vFull := appendTraceLists vBlock vJp
    let (rBlock, rJp) := walkBodyLists classify rest
    (rBlock, appendTraceLists vFull rJp)
  | .vdecl _ ty expr rest =>
    let (rBlock, rJp) := walkBodyLists classify rest
    let bNext := match expr with
      | .fap fn args => (classify ty fn args :: rBlock.1, rBlock.2)
      | .pap fn _ => (rBlock.1, fn :: rBlock.2)
      | .ap _ args => (.apply args.size :: rBlock.1, rBlock.2)
      | _ => rBlock
    (bNext, rJp)
  | .case _ _ _ alts => (walkAltsLists classify alts.toList, ([], []))
  | .set _ _ _ rest | .setTag _ _ rest | .uset _ _ _ rest | .sset _ _ _ _ _ rest
  | .inc _ _ _ _ rest | .dec _ _ _ _ rest | .del _ rest =>
    walkBodyLists classify rest
  | .ret _ | .jmp _ _ | .unreachable => (([], []), ([], []))

private def walkAltsLists (classify : IRType → Name → Array Arg → CallTarget) :
    List Alt → TraceLists
  | [] => ([], [])
  | .ctor _ b :: rest =>
    let (bBlock, bJp) := walkBodyLists classify b
    appendTraceLists (appendTraceLists bBlock bJp) (walkAltsLists classify rest)
  | .default b :: rest =>
    let (bBlock, bJp) := walkBodyLists classify b
    appendTraceLists (appendTraceLists bBlock bJp) (walkAltsLists classify rest)
end

public def extractTraceWith (classify : IRType → Name → Array Arg → CallTarget)
    (body : FnBody) : CallTrace :=
  let (bTrace, jTrace) := walkBodyLists classify body
  let full := appendTraceLists bTrace jTrace
  { directCalls := full.1.toArray, closureTargets := full.2.toArray }

public def extractTrace (env : Environment) (body : FnBody) : CallTrace :=
  extractTraceWith (classifyFap env) body

mutual
public def countSelfCallsBody (fn : Name) : FnBody → Nat × Nat
  | .vdecl x _ (.fap f _) (.ret (.var y)) =>
    if AcornArtifacts.nameEq f fn then
      if x.idx == y.idx then (1, 0) else (0, 1)
    else (0, 0)
  | .vdecl _ _ (.fap f _) rest =>
    let (tailCalls, nonTailCalls) := countSelfCallsBody fn rest
    if AcornArtifacts.nameEq f fn then (tailCalls, nonTailCalls + 1)
    else (tailCalls, nonTailCalls)
  | .vdecl _ _ _ rest => countSelfCallsBody fn rest
  | .jdecl _ _ val rest =>
    let (t1, nt1) := countSelfCallsBody fn val
    let (t2, nt2) := countSelfCallsBody fn rest
    (t1 + t2, nt1 + nt2)
  | .case _ _ _ alts => countSelfCallsAlts fn alts.toList
  | .set _ _ _ rest | .setTag _ _ rest | .uset _ _ _ rest | .sset _ _ _ _ _ rest
  | .inc _ _ _ _ rest | .dec _ _ _ _ rest | .del _ rest =>
    countSelfCallsBody fn rest
  | .ret _ | .jmp _ _ | .unreachable => (0, 0)

public def countSelfCallsAlts (fn : Name) : List Alt → Nat × Nat
  | [] => (0, 0)
  | .ctor _ b :: rest =>
    let (t1, nt1) := countSelfCallsBody fn b
    let (t2, nt2) := countSelfCallsAlts fn rest
    (t1 + t2, nt1 + nt2)
  | .default b :: rest =>
    let (t1, nt1) := countSelfCallsBody fn b
    let (t2, nt2) := countSelfCallsAlts fn rest
    (t1 + t2, nt1 + nt2)
end

public def checkSelfTailJumpIR (fn : Name) (body : FnBody) : Except String Unit := do
  let (tailCalls, nonTailCalls) := countSelfCallsBody fn body
  unless tailCalls > 0 do
    throw (formatName fn ++ ": IR body contains no self tail-call")
  unless nonTailCalls == 0 do
    throw (formatName fn ++ ": IR body contains " ++ formatNat nonTailCalls ++
      " non-tail recursive self-call(s)")

public def directTargetMatches (spec : DirectTarget) (actual : CallTarget) : Bool :=
  match spec, actual with
  | .decl name, .decl fn =>
    AcornArtifacts.nameEq fn name || AcornArtifacts.nameEq fn (.str name "_redArg")
  | .exactDecl name, .decl fn => AcornArtifacts.nameEq fn name
  | .privateDecl owner logical, .decl fn =>
    let priv := mkPrivateNameIn owner logical
    AcornArtifacts.nameEq fn priv || AcornArtifacts.nameEq fn (.str priv "_redArg")
  | .lambda parent idx, .decl fn =>
    let seg := "_lam_" ++ formatNat idx
    AcornArtifacts.nameEq fn (.str parent seg) ||
      AcornArtifacts.nameEq fn (.str (.str parent "_redArg") seg)
  | .specialized callee site idx, .decl fn => isSpecializedName callee site idx fn
  | .cPrimitive sym, .cPrimitive actualSym => actualSym == sym
  | .onceCell op none, .onceCell actualOp _ => actualOp == op
  | .onceCell op (some parent), .onceCell actualOp declName =>
    actualOp == op && isClosedOf parent declName
  | .apply k, .apply actualK => actualK == k
  | _, _ => false

public def closureTargetMatches (spec : ClosureTarget) (actualFn : Name) : Bool :=
  let unboxed := stripTrailingStr "_boxed" actualFn
  match spec with
  | .decl name =>
    AcornArtifacts.nameEq unboxed name || AcornArtifacts.nameEq unboxed (.str name "_redArg")
  | .exactDecl name => AcornArtifacts.nameEq actualFn name
  | .lambda parent idx =>
    let seg := "_lam_" ++ formatNat idx
    AcornArtifacts.nameEq unboxed (.str parent seg) ||
      AcornArtifacts.nameEq unboxed (.str (.str parent "_redArg") seg)

private def matchOrderedAux {α β : Type} (matchesTarget : β → α → Bool) (fmt : β → String)
    (kind : String) : List α → List β → Nat → List α → Except String (List α)
  | _, [], _, acc => .ok acc.reverse
  | [], exp :: _, idx, _ =>
    .error ("missing ordered " ++ kind ++ " #" ++ formatNat idx ++ ": " ++ fmt exp)
  | item :: rest, exp :: expRest, idx, acc =>
    if matchesTarget exp item then
      matchOrderedAux matchesTarget fmt kind rest expRest (idx + 1) (item :: acc)
    else
      matchOrderedAux matchesTarget fmt kind rest (exp :: expRest) idx acc

public def matchOrderedDirect (actual : Array CallTarget)
    (expected : Array DirectTarget) : Except String (Array CallTarget) := do
  if expected.isEmpty then
    throw "empty expected direct call route"
  let matched ← matchOrderedAux directTargetMatches formatDirectTarget "direct call"
    actual.toList expected.toList 0 []
  return matched.toArray

public def matchOrderedClosures (actual : Array Name)
    (expected : Array ClosureTarget) : Except String (Array Name) := do
  if expected.isEmpty then
    throw "empty expected closure target list"
  let matched ← matchOrderedAux closureTargetMatches formatClosureTarget "closure target"
    actual.toList expected.toList 0 []
  return matched.toArray

public structure DeclEntry where
  name : Name
  paramCount : Nat
  isFDecl : Bool
  deriving BEq, Repr

public def resolveSubjectEntry (owner : Name) (entries : List DeclEntry)
    (subject : SubjectRef) : Except String Name := do
  let fdecls := entries.filter (·.isFDecl)
  let has (n : Name) : Bool := fdecls.any (fun e => AcornArtifacts.nameEq e.name n)
  let ownerStr := formatName owner
  match subject with
  | .exact name =>
    let hits := fdecls.filter (fun e => AcornArtifacts.nameEq e.name name)
    match hits with
    | [e] => return e.name
    | [] => throw ("missing exact IR declaration " ++ formatName name ++ " in " ++ ownerStr)
    | _ => throw ("ambiguous exact IR declaration " ++ formatName name ++ " in " ++ ownerStr)
  | .logical name =>
    let red := Name.str name "_redArg"
    if has red then return red
    else if has name then return name
    else throw ("missing logical IR declaration " ++ formatName name ++ " in " ++ ownerStr)
  | .privateFn logical =>
    let priv := mkPrivateNameIn owner logical
    let red := Name.str priv "_redArg"
    if has red then return red
    else if has priv then return priv
    else throw ("missing private IR declaration " ++ formatName logical ++ " in " ++ ownerStr)
  | .lambda parent idx =>
    let seg := "_lam_" ++ formatNat idx
    let c1 := Name.str (.str parent "_redArg") seg
    let c2 := Name.str parent seg
    let hits := fdecls.filter fun e =>
      AcornArtifacts.nameEq e.name c1 || AcornArtifacts.nameEq e.name c2
    match hits with
    | [e] => return e.name
    | [] =>
      throw ("missing lambda #" ++ formatNat idx ++ " of " ++ formatName parent ++
        " in " ++ ownerStr)
    | _ =>
      throw ("ambiguous lambda #" ++ formatNat idx ++ " of " ++ formatName parent ++
        " in " ++ ownerStr)
  | .specialized callee site idx =>
    let hits := fdecls.filter fun e => isSpecializedName callee site idx e.name
    let redHits := hits.filter (fun e => hasTrailingStr "_redArg" e.name)
    let baseHits := hits.filter (fun e => !hasTrailingStr "_redArg" e.name)
    match redHits with
    | [e] =>
      let expectedBase := stripTrailingStr "_redArg" e.name
      if baseHits.all (fun b => AcornArtifacts.nameEq b.name expectedBase) then
        return e.name
      else
        throw ("ambiguous specialization " ++ formatName callee ++ " at " ++
          formatName site ++ " #" ++ formatNat idx ++ " in " ++ ownerStr)
    | [] =>
      match baseHits with
      | [e] => return e.name
      | [] =>
        throw ("missing specialization " ++ formatName callee ++ " at " ++
          formatName site ++ " #" ++ formatNat idx ++ " in " ++ ownerStr)
      | _ =>
        throw ("ambiguous specialization " ++ formatName callee ++ " at " ++
          formatName site ++ " #" ++ formatNat idx ++ " in " ++ ownerStr)
    | _ =>
      throw ("ambiguous _redArg specialization " ++ formatName callee ++ " at " ++
        formatName site ++ " #" ++ formatNat idx ++ " in " ++ ownerStr)
  | .closedTerm parent idx =>
    let seg := "_closed_" ++ formatNat idx
    let c1 := Name.str (.str parent "_redArg") seg
    let c2 := Name.str parent seg
    let hits := fdecls.filter fun e =>
      e.paramCount == 0 &&
        (AcornArtifacts.nameEq e.name c1 || AcornArtifacts.nameEq e.name c2)
    match hits with
    | [e] => return e.name
    | [] =>
      throw ("missing closed term #" ++ formatNat idx ++ " of " ++ formatName parent ++
        " in " ++ ownerStr)
    | _ =>
      throw ("ambiguous closed term #" ++ formatNat idx ++ " of " ++ formatName parent ++
        " in " ++ ownerStr)

private def collectBraceBody : List Char → Nat → List Char → Option String
  | [], _, _ => none
  | c :: rest, depth, acc =>
    if c == '{' then collectBraceBody rest (depth + 1) (c :: acc)
    else if c == '}' then
      if depth ≤ 1 then some (String.ofList acc.reverse)
      else collectBraceBody rest (depth - 1) (c :: acc)
    else collectBraceBody rest depth (c :: acc)

public def extractCFunctionBody (source symbol : String) : Option String := do
  let marker := if hasPrefix symbol "_init_" then "static " else "LEAN_EXPORT "
  let start ← (splitOnSep source "\n").find? fun line =>
    hasPrefix line marker && (splitOnSep line (symbol ++ "(")).length > 1 && hasSuffix line "{"
  let after ← (splitOnSep source start)[1]?
  collectBraceBody after.toList 1 []

public def checkCOrderedTokens (symbol cBody : String)
    (tokens : List String) : Except String Unit := do
  let mut remaining := cBody
  for tok in tokens do
    let parts := splitOnSep remaining tok
    unless parts.length > 1 do
      throw (symbol ++ ": emitted C lacks ordered token " ++ tok)
    remaining := joinWith tok parts.tail

public def checkCOrderedAlternatives (symbol cBody : String)
    (alternatives : List (List String)) : Except String Unit := do
  let mut remaining := cBody
  for alts in alternatives do
    let mut best : Option (Nat × String) := none
    for tok in alts do
      let parts := splitOnSep remaining tok
      if parts.length > 1 then
        let pos := parts.head!.length
        let tail := joinWith tok parts.tail
        match best with
        | none => best := some (pos, tail)
        | some (bestPos, _) =>
          if pos < bestPos then best := some (pos, tail)
    match best with
    | some (_, tail) => remaining := tail
    | none => throw (symbol ++ ": emitted C lacks ordered token in [" ++ joinWith ", " alts ++ "]")

public def checkSelfTailJumpC (symbol cSource : String) : Except String Unit := do
  let some cBody := extractCFunctionBody cSource symbol
    | throw ("emitted C lacks definition " ++ symbol)
  unless (splitOnSep cBody "_start:").length > 1 do
    throw (symbol ++ ": emitted C lacks _start label")
  unless (splitOnSep cBody "goto _start;").length > 1 do
    throw (symbol ++ ": emitted C lacks self tail-jump goto _start")
  unless (splitOnSep cBody (symbol ++ "(")).length == 1 do
    throw (symbol ++ ": emitted C contains recursive self-call")

public def cCallSymbol (env : Environment) (declName : Name) : String :=
  match Lean.getExportNameFor? env declName with
  | some (.str .anonymous exported) => exported
  | _ => Lean.getSymbolStem env declName

public def cDefinitionSymbol (env : Environment) (modIdx : ModuleIdx)
    (decl : Decl) : Except String String := do
  let stem := Lean.getSymbolStem env decl.name
  let pkgPrefix := Lean.mkPackageSymbolPrefix (env.getModulePackageByIdx? modIdx)
  unless hasPrefix stem pkgPrefix do
    throw (formatName decl.name ++ ": symbol stem " ++ stem ++
      " lacks expected package prefix " ++ pkgPrefix)
  if decl.params.isEmpty then
    return "_init_" ++ stem
  else
    return cCallSymbol env decl.name

public def moduleIRDecls (env : Environment) (mod : Name) :
    Except String (ModuleIdx × Array Decl) := do
  let some modIdx := env.getModuleIdx? mod
    | throw ("module " ++ formatName mod ++ " is not loaded in IR environment")
  let mut byName : NameMap Decl := {}
  for d in Lean.IR.declMapExt.getModuleEntries env modIdx do
    byName := byName.insert d.name d
  for d in Lean.IR.declMapExt.getModuleIREntries env modIdx do
    byName := byName.insert d.name d
  let mut out : Array Decl := #[]
  for (_, d) in byName do
    out := out.push d
  return (modIdx, out)

public def resolveSubjectDecl (env : Environment) (owner : Name)
    (subject : SubjectRef) : Except String (ModuleIdx × Decl) := do
  let (modIdx, decls) ← moduleIRDecls env owner
  let entries := decls.toList.map fun d =>
    match d with
    | .fdecl name params _ _ _ => { name, paramCount := params.size, isFDecl := true }
    | .extern name params _ _ => { name, paramCount := params.size, isFDecl := false }
  let resolvedName ← resolveSubjectEntry owner entries subject
  let some decl := decls.find? (fun d => AcornArtifacts.nameEq d.name resolvedName)
    | throw ("resolved IR declaration " ++ formatName resolvedName ++
        " vanished in " ++ formatName owner)
  return (modIdx, decl)

private def directTargetCTokens (env : Environment) (subjectName : Name) :
    CallTarget → List String
  | .cPrimitive sym => [sym ++ "("]
  | .onceCell op _ => [op ++ "("]
  | .apply k => [if k ≤ 16 then "lean_apply_" ++ formatNat k ++ "(" else "lean_apply_m("]
  | .decl fn =>
    let callTok := cCallSymbol env fn ++ "("
    if AcornArtifacts.nameEq fn subjectName then [callTok, "goto _start;"] else [callTok]

private def readVerifiedC (irCPaths : NameMap System.FilePath) (mod : Name) : IO String := do
  let some path := irCPaths.find? mod
    | throw (IO.userError s!"native IR audit: missing verified C artifact for {mod}")
  let entryMeta ← path.symlinkMetadata
  unless entryMeta.type == .file do
    throw (IO.userError s!"native IR audit: non-regular C artifact for {mod}: {path}")
  IO.FS.readFile path

public def verifyRoute (env : Environment) (cSource : String)
    (spec : RouteSpec) : Except String Unit := do
  let (modIdx, decl) ← resolveSubjectDecl env spec.owner spec.subject
  let .fdecl name _ _ body _ := decl
    | throw (formatName spec.owner ++ ": resolved declaration " ++
        formatName decl.name ++ " is extern, not fdecl")
  let trace := extractTrace env body
  let matched ← matchOrderedDirect trace.directCalls spec.calls
  let cSym ← cDefinitionSymbol env modIdx decl
  let some cBody := extractCFunctionBody cSource cSym
    | throw (formatName spec.owner ++ ": emitted C lacks definition " ++
        cSym ++ " for " ++ formatName name)
  let cTokens := matched.toList.map (directTargetCTokens env name)
  checkCOrderedAlternatives cSym cBody cTokens

public def verifyClosure (env : Environment) (cSource : String)
    (spec : ClosureSpec) : Except String Unit := do
  let (modIdx, decl) ← resolveSubjectDecl env spec.owner spec.subject
  let .fdecl name _ _ body _ := decl
    | throw (formatName spec.owner ++ ": resolved declaration " ++
        formatName decl.name ++ " is extern, not fdecl")
  let trace := extractTrace env body
  let matched ← matchOrderedClosures trace.closureTargets spec.closures
  let cSym ← cDefinitionSymbol env modIdx decl
  let some cBody := extractCFunctionBody cSource cSym
    | throw (formatName spec.owner ++ ": emitted C lacks definition " ++
        cSym ++ " for " ++ formatName name)
  let cTokens := matched.toList.map fun targetFn =>
    "lean_alloc_closure((void*)(" ++ cCallSymbol env targetFn ++ "),"
  checkCOrderedTokens cSym cBody cTokens

public def verifySelfTailJump (env : Environment) (cSource : String)
    (spec : SelfTailJumpSpec) : Except String Unit := do
  let (modIdx, decl) ← resolveSubjectDecl env spec.owner spec.subject
  let .fdecl name _ _ body _ := decl
    | throw (formatName spec.owner ++ ": resolved declaration " ++
        formatName decl.name ++ " is extern, not fdecl")
  checkSelfTailJumpIR name body
  let cSym ← cDefinitionSymbol env modIdx decl
  checkSelfTailJumpC cSym cSource

public def auditSpecs (env : Environment) (admitted : Array Name)
    (irCPaths : NameMap System.FilePath) (routes : Array RouteSpec)
    (closures : Array ClosureSpec) (tailJumps : Array SelfTailJumpSpec) : IO Unit := do
  if routes.isEmpty then
    throw (IO.userError "native IR audit: empty reviewed call route inventory")
  let mut cCache : NameMap String := {}
  let loadC (cache : NameMap String) (mod : Name) : IO (NameMap String × String) := do
    unless admitted.contains mod do
      throw (IO.userError s!"native IR audit: owner {mod} is not an admitted native module")
    match cache.find? mod with
    | some src => return (cache, src)
    | none =>
      let src ← readVerifiedC irCPaths mod
      return (cache.insert mod src, src)
  for spec in routes do
    let (nextCache, src) ← loadC cCache spec.owner
    cCache := nextCache
    match verifyRoute env src spec with
    | .ok () => pure ()
    | .error msg => throw (IO.userError s!"native IR route audit: {msg}")
  for spec in closures do
    let (nextCache, src) ← loadC cCache spec.owner
    cCache := nextCache
    match verifyClosure env src spec with
    | .ok () => pure ()
    | .error msg => throw (IO.userError s!"native IR closure audit: {msg}")
  for spec in tailJumps do
    let (nextCache, src) ← loadC cCache spec.owner
    cCache := nextCache
    match verifySelfTailJump env src spec with
    | .ok () => pure ()
    | .error msg => throw (IO.userError s!"native IR tail-jump audit: {msg}")

public def isShardUnder (ns mod : Name) : Bool :=
  AcornArtifacts.nameIsPrefixOf ns mod && !AcornArtifacts.nameEq ns mod

public def checkShardsCoveredPure (ns : Name)
    (discovered registered : List Name) : Except String Unit := do
  let mut seen : List Name := []
  for mod in registered do
    unless isShardUnder ns mod do
      throw ("registered shard " ++ formatName mod ++ " is not strictly under " ++ formatName ns)
    if seen.any (AcornArtifacts.nameEq · mod) then
      throw ("duplicate registered shard " ++ formatName mod ++ " under " ++ formatName ns)
    seen := mod :: seen
  let onDisk := discovered.filter (isShardUnder ns)
  if onDisk.isEmpty then
    throw ("no tracked shard modules discovered under " ++ formatName ns)
  for mod in onDisk do
    unless registered.any (AcornArtifacts.nameEq · mod) do
      throw ("unregistered shard module on disk: " ++ formatName mod)
  for mod in registered do
    unless onDisk.any (AcornArtifacts.nameEq · mod) do
      throw ("stale registered shard not present on disk: " ++ formatName mod)

public def checkShardsCovered (ns : Name) (registered : Array Name)
    (package : System.FilePath := ".") (requireClean : Bool := true) : IO Unit := do
  let discovered ← AcornModuleInventory.allModules package requireClean
  match checkShardsCoveredPure ns discovered.toList registered.toList with
  | .ok () => pure ()
  | .error msg => throw (IO.userError s!"native shard completeness: {msg}")

private def resolvedEq (expected : Name) : Except String Name → Bool
  | .ok actual => AcornArtifacts.nameEq actual expected
  | .error _ => false

private def syntheticClassify (_ty : IRType) (fn : Name) (_args : Array Arg) : CallTarget :=
  if AcornArtifacts.nameEq fn `Float32.ofBits then .cPrimitive "lean_float32_of_bits"
  else if AcornArtifacts.nameEq fn `Float32.add then .cPrimitive "lean_float32_add"
  else if AcornArtifacts.nameEq fn `Once.cell then .onceCell "lean_uint32_once" fn
  else .decl fn

private def syntheticAddBody : FnBody :=
  .vdecl ⟨1⟩ .float32 (.fap `Float32.ofBits #[.var ⟨0⟩])
    (.vdecl ⟨2⟩ .float32 (.fap `Float32.ofBits #[.var ⟨0⟩])
      (.vdecl ⟨3⟩ .float32 (.fap `Float32.add #[.var ⟨1⟩, .var ⟨2⟩])
        (.ret (.var ⟨3⟩))))

private def syntheticMixedBody : FnBody :=
  .jdecl ⟨1⟩ #[]
    (.vdecl ⟨5⟩ .object (.fap `Mod.afterJump #[]) (.ret (.var ⟨5⟩)))
    (.vdecl ⟨2⟩ .object (.pap `Mod.closureFn._boxed #[])
      (.vdecl ⟨3⟩ .object (.fap `Mod.firstCall #[])
        (.vdecl ⟨4⟩ .object (.ap ⟨2⟩ #[.var ⟨3⟩])
          (.jmp ⟨1⟩ #[]))))

private def syntheticInterleavedBody : FnBody :=
  .vdecl ⟨1⟩ .object (.fap `Acorn.start #[])
    (.vdecl ⟨2⟩ .object (.fap `Acorn.stop #[])
      (.vdecl ⟨3⟩ .object (.fap `Acorn.start #[])
        (.ret (.var ⟨3⟩))))

private def syntheticTailOkBody : FnBody :=
  .vdecl ⟨1⟩ .object (.fap `Entry.loop #[]) (.ret (.var ⟨1⟩))

private def syntheticTailNonTailBody : FnBody :=
  .vdecl ⟨1⟩ .object (.fap `Entry.loop #[])
    (.vdecl ⟨2⟩ .object (.fap `Entry.after #[.var ⟨1⟩]) (.ret (.var ⟨2⟩)))

private def syntheticTailMixedBody : FnBody :=
  .vdecl ⟨1⟩ .object (.fap `Entry.loop #[])
    (.vdecl ⟨2⟩ .object (.fap `Entry.loop #[]) (.ret (.var ⟨2⟩)))

private theorem order_and_multiplicity_enforced :
    (matchOrderedDirect (extractTraceWith syntheticClassify syntheticAddBody).directCalls
      #[.cPrimitive "lean_float32_of_bits", .cPrimitive "lean_float32_of_bits",
        .cPrimitive "lean_float32_add"]).isOk = true ∧
    (matchOrderedDirect (extractTraceWith syntheticClassify syntheticAddBody).directCalls
      #[.cPrimitive "lean_float32_add", .cPrimitive "lean_float32_of_bits"]).isOk = false ∧
    (matchOrderedDirect (extractTraceWith syntheticClassify syntheticAddBody).directCalls
      #[.cPrimitive "lean_float32_of_bits", .cPrimitive "lean_float32_of_bits",
        .cPrimitive "lean_float32_of_bits"]).isOk = false ∧
    (matchOrderedDirect #[.cPrimitive "lean_float32_of_bits", .cPrimitive "lean_float32_add"]
      #[.cPrimitive "lean_float32_of_bits", .cPrimitive "lean_float32_of_bits",
        .cPrimitive "lean_float32_add"]).isOk = false ∧
    (matchOrderedDirect #[.cPrimitive "lean_float32_add"] #[]).isOk = false ∧
    (matchOrderedClosures #[`Mod.closureFn] #[]).isOk = false := by
  decide

private theorem repeated_interleaved_enforced :
    (matchOrderedDirect (extractTraceWith syntheticClassify syntheticInterleavedBody).directCalls
      #[.decl `Acorn.start, .decl `Acorn.stop, .decl `Acorn.start]).isOk = true ∧
    (matchOrderedDirect #[.decl `Acorn.start, .decl `Acorn.stop]
      #[.decl `Acorn.start, .decl `Acorn.stop, .decl `Acorn.start]).isOk = false := by
  decide

private theorem direct_and_closure_strictly_separated_and_jp_ordered :
    let trace := extractTraceWith syntheticClassify syntheticMixedBody
    (matchOrderedDirect trace.directCalls
      #[.decl `Mod.firstCall, .apply 1, .decl `Mod.afterJump]).isOk = true ∧
    (matchOrderedDirect trace.directCalls
      #[.decl `Mod.afterJump, .decl `Mod.firstCall]).isOk = false ∧
    (matchOrderedDirect trace.directCalls #[.decl `Mod.closureFn]).isOk = false ∧
    (matchOrderedClosures trace.closureTargets #[.decl `Mod.closureFn]).isOk = true ∧
    (matchOrderedClosures trace.closureTargets #[.decl `Mod.firstCall]).isOk = false ∧
    (matchOrderedClosures trace.closureTargets
      #[.decl `Mod.closureFn, .decl `Mod.closureFn]).isOk = false := by
  decide

private theorem self_tail_jump_ir_and_c_enforced :
    (checkSelfTailJumpIR `Entry.loop syntheticTailOkBody).isOk = true ∧
    (checkSelfTailJumpIR `Entry.loop syntheticTailNonTailBody).isOk = false ∧
    (checkSelfTailJumpIR `Entry.loop syntheticTailMixedBody).isOk = false ∧
    (checkSelfTailJumpIR `Entry.loop (.ret (.var ⟨0⟩))).isOk = false ∧
    (checkSelfTailJumpC "lp_acorn_loop"
      "LEAN_EXPORT lean_object* lp_acorn_loop(lean_object* x) {\n_start:\ngoto _start;\n}").isOk =
        true ∧
    (checkSelfTailJumpC "lp_acorn_loop"
      "LEAN_EXPORT lean_object* lp_acorn_loop(lean_object* x) {\ngoto _start;\n}").isOk = false ∧
    (checkSelfTailJumpC "lp_acorn_loop"
      "LEAN_EXPORT lean_object* lp_acorn_loop(lean_object* x) {\n_start:\nreturn x;\n}").isOk =
        false ∧
    (checkSelfTailJumpC "lp_acorn_loop"
      ("LEAN_EXPORT lean_object* lp_acorn_loop(lean_object* x) {\n" ++
        "_start:\nreturn lp_acorn_loop(x);\ngoto _start;\n}")).isOk =
        false := by
  decide

private theorem emitted_c_ordered_tokens_enforced :
    (checkCOrderedTokens "f" "a(); b(); a();" ["a(", "b(", "a("]).isOk = true ∧
    (checkCOrderedTokens "f" "a(); b();" ["a(", "b(", "a("]).isOk = false ∧
    (checkCOrderedTokens "f" "b(); a();" ["a(", "b("]).isOk = false := by
  decide

private theorem logical_subject_resolution_fail_closed :
    let entries : List DeclEntry := [
      { name := `Acorn.Foo, paramCount := 2, isFDecl := true },
      { name := `Acorn.Foo._redArg, paramCount := 1, isFDecl := true },
      { name := `Acorn.Bar, paramCount := 1, isFDecl := true },
      { name := `Acorn.Foo._redArg._lam_0, paramCount := 1, isFDecl := true },
      { name := `Acorn.Amb._lam_0, paramCount := 1, isFDecl := true },
      { name := `Acorn.Amb._redArg._lam_0, paramCount := 1, isFDecl := true },
      { name := `Acorn.Bar._closed_0, paramCount := 0, isFDecl := true },
      { name := `Acorn.BadClosed._closed_0, paramCount := 1, isFDecl := true },
      { name := `List.foldl._at_.Acorn.Sum.spec_0, paramCount := 2, isFDecl := true },
      { name := `List.foldl._at_.Acorn.Sum.spec_0._boxed, paramCount := 2, isFDecl := true },
      { name := appendName (mkPrivateNameIn `Init.Data.Array.Basic `Array.mapFinIdxMUnsafe.map)
          `_at_.Acorn.Follow.spec_1._redArg, paramCount := 3, isFDecl := true },
      { name := appendName (mkPrivateNameIn `Init.Data.Array.Basic `Array.mapFinIdxMUnsafe.map)
          `_at_.Acorn.Follow.spec_1, paramCount := 4, isFDecl := true },
      { name := mkPrivateNameIn `Acorn.Mod `Acorn.secret, paramCount := 1, isFDecl := true }
    ]
    resolvedEq `Acorn.Foo._redArg
      (resolveSubjectEntry `Acorn.Mod entries (.logical `Acorn.Foo)) = true ∧
    resolvedEq `Acorn.Foo
      (resolveSubjectEntry `Acorn.Mod entries (.exact `Acorn.Foo)) = true ∧
    resolvedEq `Acorn.Bar
      (resolveSubjectEntry `Acorn.Mod entries (.logical `Acorn.Bar)) = true ∧
    (resolveSubjectEntry `Acorn.Mod entries (.logical `Acorn.Missing)).isOk = false ∧
    resolvedEq `Acorn.Foo._redArg._lam_0
      (resolveSubjectEntry `Acorn.Mod entries (.lambda `Acorn.Foo 0)) = true ∧
    (resolveSubjectEntry `Acorn.Mod entries (.lambda `Acorn.Amb 0)).isOk = false ∧
    resolvedEq `Acorn.Bar._closed_0
      (resolveSubjectEntry `Acorn.Mod entries (.closedTerm `Acorn.Bar 0)) = true ∧
    (resolveSubjectEntry `Acorn.Mod entries (.closedTerm `Acorn.BadClosed 0)).isOk = false ∧
    resolvedEq `List.foldl._at_.Acorn.Sum.spec_0
      (resolveSubjectEntry `Acorn.Mod entries (.specialized `List.foldl `Acorn.Sum 0)) = true ∧
    resolvedEq (appendName (mkPrivateNameIn `Init.Data.Array.Basic `Array.mapFinIdxMUnsafe.map)
        `_at_.Acorn.Follow.spec_1._redArg)
      (resolveSubjectEntry `Acorn.Mod entries
        (.specialized `Array.mapFinIdxMUnsafe.map `Acorn.Follow 1)) = true ∧
    isSpecializedName `List.foldl `Acorn.Sum 0 `List.foldl._at_.Acorn.Sum.spec_0._boxed = false ∧
    isClosedOf `Acorn.Bar `Acorn.Bar._redArg._closed_0 = true ∧
    isClosedOf `Acorn.Bar `Acorn.Other._closed_0 = false ∧
    resolvedEq (mkPrivateNameIn `Acorn.Mod `Acorn.secret)
      (resolveSubjectEntry `Acorn.Mod entries (.privateFn `Acorn.secret)) = true := by
  decide

private theorem shard_completeness_enforced :
    let ns := `AcornTools.Native.Routes
    let s1 := `AcornTools.Native.Routes.Numerics
    let s2 := `AcornTools.Native.Routes.Host
    let other := `AcornTools.Native.Audit
    (checkShardsCoveredPure ns [ns, s1, s2, other] [s1, s2]).isOk = true ∧
    (checkShardsCoveredPure ns [ns, s1, s2] [s1]).isOk = false ∧
    (checkShardsCoveredPure ns [ns, s1] [s1, s1]).isOk = false ∧
    (checkShardsCoveredPure ns [ns, s1] [s1, s2]).isOk = false ∧
    (checkShardsCoveredPure ns [ns, s1] [ns, s1]).isOk = false ∧
    (checkShardsCoveredPure ns [ns, other] []).isOk = false := by
  decide

end AcornNativeIRCheck
