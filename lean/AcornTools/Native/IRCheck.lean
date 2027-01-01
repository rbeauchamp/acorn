module

public import Lean.Environment
public import Lean.Compiler.IR.Basic
public import Lean.Data.NameMap.Basic
import Lean.Compiler.IR.CompilerM
import Lean.Compiler.ExternAttr
import Lean.Compiler.ExportAttr
import Lean.Compiler.NameMangling
import Lean.Compiler.ModPkgExt
import Std.Data.TreeMap.Basic
import AcornTools.Artifacts
import AcornTools.ModuleInventory

namespace AcornNativeIRCheck
open Lean Lean.IR

private def matchesBytesAtAux (bs pat : ByteArray) : Nat → Nat → Nat → Option Nat
  | 0, _, _ => none
  | fuel + 1, i, j =>
    if hj : j < pat.size then
      if hi : i < bs.size then
        if bs[i] == pat[j] then
          matchesBytesAtAux bs pat fuel (i + 1) (j + 1)
        else
          none
      else
        none
    else
      some i

private def matchesBytesAt (bs pat : ByteArray) (i : Nat) : Option Nat :=
  if i + pat.size ≤ bs.size then
    matchesBytesAtAux bs pat (pat.size + 1) i 0
  else
    none

private def hasPrefix (s pfx : String) : Bool :=
  (matchesBytesAt s.toByteArray pfx.toByteArray 0).isSome

private def findBytesRawAux (bs pat : ByteArray) (firstByte : UInt8) :
    Nat → Nat → Option (Nat × Nat)
  | 0, _ => none
  | fuel + 1, i =>
    if i + pat.size ≤ bs.size then
      if hi : i < bs.size then
        if bs[i] == firstByte then
          match matchesBytesAtAux bs pat (pat.size + 1) (i + 1) 1 with
          | some afterIdx => some (i, afterIdx)
          | none => findBytesRawAux bs pat firstByte fuel (i + 1)
        else
          findBytesRawAux bs pat firstByte fuel (i + 1)
      else
        none
    else
      none

private def findBytesRaw (bs pat : ByteArray) (start : Nat) : Option (Nat × Nat) :=
  if h : 0 < pat.size then
    if start + pat.size ≤ bs.size then
      findBytesRawAux bs pat pat[0] (bs.size - start + 1) start
    else
      none
  else
    none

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

@[expose] public def nameSegs : Name → List NameSeg
  | .anonymous => []
  | .str parent seg => nameSegs parent ++ [.str seg]
  | .num parent n => nameSegs parent ++ [.num n]

@[expose] public def stripTrailingStr (seg : String) : Name → Name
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
  | onceCell (op : String) (parent : Name)
  | apply (arity : Nat)
  deriving BEq, Repr

public inductive ClosureTarget where
  | decl (name : Name)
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
  | .onceCell op p => "once:" ++ op ++ "(" ++ formatName p ++ ")"
  | .apply k => "apply_" ++ formatNat k

public def formatClosureTarget : ClosureTarget → String
  | .decl name => formatName name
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
  | .onceCell op parent, .onceCell actualOp declName =>
    actualOp == op && isClosedOf parent declName
  | .apply k, .apply actualK => actualK == k
  | _, _ => false

public def closureTargetMatches (spec : ClosureTarget) (actualFn : Name) : Bool :=
  let unboxed := stripTrailingStr "_boxed" actualFn
  match spec with
  | .decl name =>
    AcornArtifacts.nameEq unboxed name || AcornArtifacts.nameEq unboxed (.str name "_redArg")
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

public inductive IndexedBody where
  | unique (body : String)
  | duplicate
  deriving BEq, Repr

public structure CFunctionIndex where
  exported : Std.TreeMap String IndexedBody compare
  staticFns : Std.TreeMap String IndexedBody compare

private def leanExportBytes : ByteArray := "LEAN_EXPORT ".toByteArray
private def staticBytes : ByteArray := "static ".toByteArray
private def startLabelBytes : ByteArray := "_start:".toByteArray
private def gotoStartBytes : ByteArray := "goto _start;".toByteArray

private def isAsciiAlphaByte (b : UInt8) : Bool :=
  ('A'.toUInt8 ≤ b && b ≤ 'Z'.toUInt8) || ('a'.toUInt8 ≤ b && b ≤ 'z'.toUInt8)

private def isAsciiDigitByte (b : UInt8) : Bool :=
  '0'.toUInt8 ≤ b && b ≤ '9'.toUInt8

private def isCIdentStartByte (b : UInt8) : Bool :=
  isAsciiAlphaByte b || b == '_'.toUInt8

private def isCIdentByte (b : UInt8) : Bool :=
  isAsciiAlphaByte b || isAsciiDigitByte b || b == '_'.toUInt8

private def isCTypeByte (b : UInt8) : Bool :=
  isCIdentByte b || b == '*'.toUInt8

private def allBytesRangeAux (bs : ByteArray) (stop : Nat) (p : UInt8 → Bool) :
    Nat → Nat → Bool
  | 0, _ => false
  | fuel + 1, i =>
    if i ≥ stop then true
    else if hi : i < bs.size then
      if p bs[i] then allBytesRangeAux bs stop p fuel (i + 1) else false
    else true

private def allBytesRange (bs : ByteArray) (start stop : Nat) (p : UInt8 → Bool) : Bool :=
  allBytesRangeAux bs stop p (stop - start + 1) start

private def findByteRangeAux (bs : ByteArray) (stop : Nat) (target : UInt8) :
    Nat → Nat → Option Nat
  | 0, _ => none
  | fuel + 1, i =>
    if i ≥ stop then none
    else if hi : i < bs.size then
      if bs[i] == target then some i
      else findByteRangeAux bs stop target fuel (i + 1)
    else none

private def findByteRange (bs : ByteArray) (start stop : Nat) (target : UInt8) : Option Nat :=
  findByteRangeAux bs stop target (stop - start + 1) start

private def skipSpaceBytesAux (bs : ByteArray) (stop : Nat) : Nat → Nat → Nat
  | 0, i => i
  | fuel + 1, i =>
    if i ≥ stop then i
    else if hi : i < bs.size then
      if bs[i] == ' '.toUInt8 then skipSpaceBytesAux bs stop fuel (i + 1) else i
    else i

private def skipSpaceBytes (bs : ByteArray) (start stop : Nat) : Nat :=
  skipSpaceBytesAux bs stop (stop - start + 1) start

private def scanNonSpaceBytesAux (bs : ByteArray) (stop : Nat) : Nat → Nat → Nat
  | 0, i => i
  | fuel + 1, i =>
    if i ≥ stop then i
    else if hi : i < bs.size then
      if bs[i] == ' '.toUInt8 then i else scanNonSpaceBytesAux bs stop fuel (i + 1)
    else i

private def scanNonSpaceBytes (bs : ByteArray) (start stop : Nat) : Nat :=
  scanNonSpaceBytesAux bs stop (stop - start + 1) start

private def parseCFnHeaderBytes (s : String) (bs : ByteArray)
    (lineStart lineEnd : Nat) : Option (Bool × String) := do
  guard (lineStart < lineEnd && lineEnd ≤ bs.size)
  let braceIdx := lineEnd - 1
  if hBrace : braceIdx < bs.size then
    guard (bs[braceIdx] == '{'.toUInt8)
    let (isStatic, afterPfx) ←
      match matchesBytesAt bs leanExportBytes lineStart with
      | some p => some (false, p)
      | none =>
        match matchesBytesAt bs staticBytes lineStart with
        | some p => some (true, p)
        | none => none
    guard (afterPfx < braceIdx)
    let openParen ← findByteRange bs afterPfx braceIdx '('.toUInt8
    let afterOpen := openParen + 1
    guard (findByteRange bs afterOpen braceIdx '('.toUInt8).isNone
    let closeParen ← findByteRange bs afterOpen braceIdx ')'.toUInt8
    let afterClose := closeParen + 1
    guard (findByteRange bs afterClose braceIdx ')'.toUInt8).isNone
    guard (allBytesRange bs afterOpen closeParen fun b =>
      b != '{'.toUInt8 && b != '}'.toUInt8 && b != ';'.toUInt8)
    guard (allBytesRange bs afterClose braceIdx fun b =>
      b == ' '.toUInt8 || b == '\t'.toUInt8)
    let t1Start := skipSpaceBytes bs afterPfx openParen
    let t1End := scanNonSpaceBytes bs t1Start openParen
    guard (t1Start < t1End && allBytesRange bs t1Start t1End isCTypeByte)
    let t2Start := skipSpaceBytes bs t1End openParen
    let t2End := scanNonSpaceBytes bs t2Start openParen
    if hSym : t2Start < bs.size then
      guard (t2Start < t2End && isCIdentStartByte bs[t2Start] &&
        allBytesRange bs t2Start t2End isCIdentByte)
      let trailing := skipSpaceBytes bs t2End openParen
      guard (trailing ≥ openParen)
      some (isStatic, String.Pos.Raw.extract s ⟨t2Start⟩ ⟨t2End⟩)
    else
      none
  else
    none

public def parseCFnHeader (line : String) : Option (Bool × String) :=
  let bs := line.toByteArray
  parseCFnHeaderBytes line bs 0 bs.size

private def findNewlineByteAux (bs : ByteArray) : Nat → Nat → Nat
  | 0, i => i
  | fuel + 1, i =>
    if hi : i < bs.size then
      if bs[i] == '\n'.toUInt8 then i else findNewlineByteAux bs fuel (i + 1)
    else i

private def findNewlineByte (bs : ByteArray) (start : Nat) : Nat :=
  findNewlineByteAux bs (bs.size - start + 1) start

private def scanBraceBodyEndAux (bs : ByteArray) : Nat → Nat → Nat → Option Nat
  | 0, _, _ => none
  | fuel + 1, i, depth =>
    if hi : i < bs.size then
      let b := bs[i]
      if b == '{'.toUInt8 then
        scanBraceBodyEndAux bs fuel (i + 1) (depth + 1)
      else if b == '}'.toUInt8 then
        if depth ≤ 1 then some i
        else scanBraceBodyEndAux bs fuel (i + 1) (depth - 1)
      else
        scanBraceBodyEndAux bs fuel (i + 1) depth
    else
      none

private def scanBraceBodyEnd (bs : ByteArray) (start depth : Nat) : Option Nat :=
  scanBraceBodyEndAux bs (bs.size - start + 1) start depth

private def insertIndexedBody (map : Std.TreeMap String IndexedBody compare)
    (sym body : String) : Std.TreeMap String IndexedBody compare :=
  match map.get? sym with
  | none => map.insert sym (.unique body)
  | some _ => map.insert sym .duplicate

private def indexCFunctionsAux (s : String) (bs : ByteArray) : Nat → Nat →
    Std.TreeMap String IndexedBody compare →
    Std.TreeMap String IndexedBody compare → CFunctionIndex
  | 0, _, exported, staticFns => { exported, staticFns }
  | fuel + 1, pos, exported, staticFns =>
    if hPos : pos < bs.size then
      let lineEnd := findNewlineByte bs pos
      let firstByte := bs[pos]
      let header? :=
        if (firstByte == 'L'.toUInt8 || firstByte == 's'.toUInt8) && pos < lineEnd then
          parseCFnHeaderBytes s bs pos lineEnd
        else
          none
      match header? with
      | some (isStatic, sym) =>
        match scanBraceBodyEnd bs lineEnd 1 with
        | none => { exported, staticFns }
        | some closeIdx =>
          let body := String.Pos.Raw.extract s ⟨lineEnd⟩ ⟨closeIdx⟩
          let (exported', staticFns') :=
            if isStatic then
              (exported, insertIndexedBody staticFns sym body)
            else
              (insertIndexedBody exported sym body, staticFns)
          let afterClose := findNewlineByte bs (closeIdx + 1)
          if afterClose < bs.size then
            indexCFunctionsAux s bs fuel (afterClose + 1) exported' staticFns'
          else
            { exported := exported', staticFns := staticFns' }
      | none =>
        if lineEnd < bs.size then
          indexCFunctionsAux s bs fuel (lineEnd + 1) exported staticFns
        else
          { exported, staticFns }
    else
      { exported, staticFns }

public def indexCFunctions (source : String) : CFunctionIndex :=
  let bs := source.toByteArray
  indexCFunctionsAux source bs (bs.size + 1) 0 {} {}

public def lookupCFunctionBody (idx : CFunctionIndex) (symbol : String) : Option String :=
  let entry := if hasPrefix symbol "_init_" then
      idx.staticFns.get? symbol
    else
      idx.exported.get? symbol
  match entry with
  | some (.unique body) => some body
  | _ => none

public def extractCFunctionBody (source symbol : String) : Option String :=
  lookupCFunctionBody (indexCFunctions source) symbol

public def checkCOrderedTokens (symbol cBody : String)
    (tokens : List String) : Except String Unit := do
  let bs := cBody.toByteArray
  let mut pos : Nat := 0
  for tok in tokens do
    match findBytesRaw bs tok.toByteArray pos with
    | none => throw (symbol ++ ": emitted C lacks ordered token " ++ tok)
    | some (_, afterPos) => pos := afterPos

public def checkCOrderedAlternatives (symbol cBody : String)
    (alternatives : List (List String)) : Except String Unit := do
  let bs := cBody.toByteArray
  let mut pos : Nat := 0
  for alts in alternatives do
    let mut best : Option (Nat × Nat) := none
    for tok in alts do
      if let some (hitPos, afterPos) := findBytesRaw bs tok.toByteArray pos then
        match best with
        | none => best := some (hitPos, afterPos)
        | some (bestPos, _) =>
          if hitPos < bestPos then best := some (hitPos, afterPos)
    match best with
    | some (_, afterPos) => pos := afterPos
    | none => throw (symbol ++ ": emitted C lacks ordered token in [" ++ joinWith ", " alts ++ "]")

public def checkSelfTailJumpBody (symbol cBody : String) : Except String Unit := do
  let bs := cBody.toByteArray
  unless (findBytesRaw bs startLabelBytes 0).isSome do
    throw (symbol ++ ": emitted C lacks _start label")
  unless (findBytesRaw bs gotoStartBytes 0).isSome do
    throw (symbol ++ ": emitted C lacks self tail-jump goto _start")
  unless (findBytesRaw bs (symbol ++ "(").toByteArray 0).isNone do
    throw (symbol ++ ": emitted C contains recursive self-call")

public def checkSelfTailJumpC (symbol cSource : String) : Except String Unit := do
  let some cBody := extractCFunctionBody cSource symbol
    | throw ("emitted C lacks definition " ++ symbol)
  checkSelfTailJumpBody symbol cBody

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

public def verifyRouteIndexed (env : Environment) (cIndex : CFunctionIndex)
    (spec : RouteSpec) : Except String Unit := do
  let (modIdx, decl) ← resolveSubjectDecl env spec.owner spec.subject
  let .fdecl name _ _ body _ := decl
    | throw (formatName spec.owner ++ ": resolved declaration " ++
        formatName decl.name ++ " is extern, not fdecl")
  let trace := extractTrace env body
  let matched ← matchOrderedDirect trace.directCalls spec.calls
  let cSym ← cDefinitionSymbol env modIdx decl
  let some cBody := lookupCFunctionBody cIndex cSym
    | throw (formatName spec.owner ++ ": emitted C lacks definition " ++
        cSym ++ " for " ++ formatName name)
  let cTokens := matched.toList.map (directTargetCTokens env name)
  checkCOrderedAlternatives cSym cBody cTokens

public def verifyRoute (env : Environment) (cSource : String)
    (spec : RouteSpec) : Except String Unit :=
  verifyRouteIndexed env (indexCFunctions cSource) spec

public def verifyClosureIndexed (env : Environment) (cIndex : CFunctionIndex)
    (spec : ClosureSpec) : Except String Unit := do
  let (modIdx, decl) ← resolveSubjectDecl env spec.owner spec.subject
  let .fdecl name _ _ body _ := decl
    | throw (formatName spec.owner ++ ": resolved declaration " ++
        formatName decl.name ++ " is extern, not fdecl")
  let trace := extractTrace env body
  let matched ← matchOrderedClosures trace.closureTargets spec.closures
  let cSym ← cDefinitionSymbol env modIdx decl
  let some cBody := lookupCFunctionBody cIndex cSym
    | throw (formatName spec.owner ++ ": emitted C lacks definition " ++
        cSym ++ " for " ++ formatName name)
  let cTokens := matched.toList.map fun targetFn =>
    "lean_alloc_closure((void*)(" ++ cCallSymbol env targetFn ++ "),"
  checkCOrderedTokens cSym cBody cTokens

public def verifyClosure (env : Environment) (cSource : String)
    (spec : ClosureSpec) : Except String Unit :=
  verifyClosureIndexed env (indexCFunctions cSource) spec

public def verifySelfTailJumpIndexed (env : Environment) (cIndex : CFunctionIndex)
    (spec : SelfTailJumpSpec) : Except String Unit := do
  let (modIdx, decl) ← resolveSubjectDecl env spec.owner spec.subject
  let .fdecl name _ _ body _ := decl
    | throw (formatName spec.owner ++ ": resolved declaration " ++
        formatName decl.name ++ " is extern, not fdecl")
  checkSelfTailJumpIR name body
  let cSym ← cDefinitionSymbol env modIdx decl
  let some cBody := lookupCFunctionBody cIndex cSym
    | throw ("emitted C lacks definition " ++ cSym)
  checkSelfTailJumpBody cSym cBody

public def verifySelfTailJump (env : Environment) (cSource : String)
    (spec : SelfTailJumpSpec) : Except String Unit :=
  verifySelfTailJumpIndexed env (indexCFunctions cSource) spec

private def resolveSubjectFromEntries (owner : Name) (modIdx : ModuleIdx) (decls : Array Decl)
    (entries : List DeclEntry) (subject : SubjectRef) : Except String (ModuleIdx × Decl) := do
  let resolvedName ← resolveSubjectEntry owner entries subject
  let some decl := decls.find? (fun d => AcornArtifacts.nameEq d.name resolvedName)
    | throw ("resolved IR declaration " ++ formatName resolvedName ++
        " vanished in " ++ formatName owner)
  return (modIdx, decl)

private def declsToEntries (decls : Array Decl) : List DeclEntry :=
  decls.toList.map fun d =>
    match d with
    | .fdecl name params _ _ _ => { name, paramCount := params.size, isFDecl := true }
    | .extern name params _ _ => { name, paramCount := params.size, isFDecl := false }

private def verifyRouteCached (env : Environment) (cIndex : CFunctionIndex)
    (modIdx : ModuleIdx) (decls : Array Decl) (entries : List DeclEntry)
    (spec : RouteSpec) : Except String Unit := do
  let (_, decl) ← resolveSubjectFromEntries spec.owner modIdx decls entries spec.subject
  let .fdecl name _ _ body _ := decl
    | throw (formatName spec.owner ++ ": resolved declaration " ++
        formatName decl.name ++ " is extern, not fdecl")
  let trace := extractTrace env body
  let matched ← matchOrderedDirect trace.directCalls spec.calls
  let cSym ← cDefinitionSymbol env modIdx decl
  let some cBody := lookupCFunctionBody cIndex cSym
    | throw (formatName spec.owner ++ ": emitted C lacks definition " ++
        cSym ++ " for " ++ formatName name)
  let cTokens := matched.toList.map (directTargetCTokens env name)
  checkCOrderedAlternatives cSym cBody cTokens

private def verifyClosureCached (env : Environment) (cIndex : CFunctionIndex)
    (modIdx : ModuleIdx) (decls : Array Decl) (entries : List DeclEntry)
    (spec : ClosureSpec) : Except String Unit := do
  let (_, decl) ← resolveSubjectFromEntries spec.owner modIdx decls entries spec.subject
  let .fdecl name _ _ body _ := decl
    | throw (formatName spec.owner ++ ": resolved declaration " ++
        formatName decl.name ++ " is extern, not fdecl")
  let trace := extractTrace env body
  let matched ← matchOrderedClosures trace.closureTargets spec.closures
  let cSym ← cDefinitionSymbol env modIdx decl
  let some cBody := lookupCFunctionBody cIndex cSym
    | throw (formatName spec.owner ++ ": emitted C lacks definition " ++
        cSym ++ " for " ++ formatName name)
  let cTokens := matched.toList.map fun targetFn =>
    "lean_alloc_closure((void*)(" ++ cCallSymbol env targetFn ++ "),"
  checkCOrderedTokens cSym cBody cTokens

private def verifySelfTailJumpCached (env : Environment) (cIndex : CFunctionIndex)
    (modIdx : ModuleIdx) (decls : Array Decl) (entries : List DeclEntry)
    (spec : SelfTailJumpSpec) : Except String Unit := do
  let (_, decl) ← resolveSubjectFromEntries spec.owner modIdx decls entries spec.subject
  let .fdecl name _ _ body _ := decl
    | throw (formatName spec.owner ++ ": resolved declaration " ++
        formatName decl.name ++ " is extern, not fdecl")
  checkSelfTailJumpIR name body
  let cSym ← cDefinitionSymbol env modIdx decl
  let some cBody := lookupCFunctionBody cIndex cSym
    | throw ("emitted C lacks definition " ++ cSym)
  checkSelfTailJumpBody cSym cBody

private def runSpecsParallel {α : Type} (items : Array α) (maxWorkers : Nat)
    (f : α → Except String Unit) : Except String Unit := Id.run do
  if items.size ≤ 1 || maxWorkers ≤ 1 then
    for item in items do
      if let .error msg := f item then
        return .error msg
    return .ok ()
  let workers := min maxWorkers items.size
  let mut tasks : Array (Task (Option (Nat × String))) := #[]
  for w in [:workers] do
    tasks := tasks.push <| Task.spawn fun _ => Id.run do
      let mut i := w
      while i < items.size do
        if h : i < items.size then
          if let .error msg := f items[i] then
            return some (i, msg)
        i := i + workers
      return none
  let mut bestErr? : Option (Nat × String) := none
  for task in tasks do
    if let some (idx, msg) := task.get then
      match bestErr? with
      | none => bestErr? := some (idx, msg)
      | some (bestIdx, _) =>
        if idx < bestIdx then
          bestErr? := some (idx, msg)
  match bestErr? with
  | some (_, msg) => return .error msg
  | none => return .ok ()

public def auditSpecsWith (env : Environment) (admitted : Array Name)
    (irCPaths : NameMap System.FilePath) (preIndexed : NameMap CFunctionIndex)
    (routes : Array RouteSpec) (closures : Array ClosureSpec)
    (tailJumps : Array SelfTailJumpSpec) : IO Unit := do
  if routes.isEmpty then
    throw (IO.userError "native IR audit: empty reviewed call route inventory")
  let admittedSet : NameSet := admitted.foldl (fun acc m => acc.insert m) {}
  let mut neededMods : Array Name := #[]
  let mut seenMods : NameSet := {}
  let addOwner (mod : Name) (seen : NameSet) (arr : Array Name) : IO (NameSet × Array Name) := do
    unless admittedSet.contains mod do
      throw (IO.userError s!"native IR audit: owner {mod} is not an admitted native module")
    if seen.contains mod then
      return (seen, arr)
    return (seen.insert mod, arr.push mod)
  for spec in routes do
    let (s, a) ← addOwner spec.owner seenMods neededMods
    seenMods := s; neededMods := a
  for spec in closures do
    let (s, a) ← addOwner spec.owner seenMods neededMods
    seenMods := s; neededMods := a
  for spec in tailJumps do
    let (s, a) ← addOwner spec.owner seenMods neededMods
    seenMods := s; neededMods := a
  let mut cCache : NameMap CFunctionIndex := preIndexed
  let missingC := neededMods.filter fun m => !(cCache.contains m)
  if !missingC.isEmpty then
    let loadTasks ← missingC.mapM fun mod =>
      IO.asTask do
        let src ← readVerifiedC irCPaths mod
        return (mod, indexCFunctions src)
    let mut firstErr? : Option IO.Error := none
    for task in loadTasks do
      match task.get with
      | .ok (mod, idx) => cCache := cCache.insert mod idx
      | .error err =>
        if firstErr?.isNone then firstErr? := some err
    if let some err := firstErr? then throw err
  let mut declCache : NameMap (ModuleIdx × Array Decl × List DeclEntry) := {}
  for mod in neededMods do
    let (modIdx, decls) ← IO.ofExcept (moduleIRDecls env mod)
    declCache := declCache.insert mod (modIdx, decls, declsToEntries decls)
  let routeRes := runSpecsParallel routes 8 fun spec => do
    let some idx := cCache.find? spec.owner
      | throw s!"missing C function index for {spec.owner}"
    let some (modIdx, decls, entries) := declCache.find? spec.owner
      | throw s!"missing IR declarations for {spec.owner}"
    verifyRouteCached env idx modIdx decls entries spec
  match routeRes with
  | .ok () => pure ()
  | .error msg => throw (IO.userError s!"native IR route audit: {msg}")
  let closureRes := runSpecsParallel closures 8 fun spec => do
    let some idx := cCache.find? spec.owner
      | throw s!"missing C function index for {spec.owner}"
    let some (modIdx, decls, entries) := declCache.find? spec.owner
      | throw s!"missing IR declarations for {spec.owner}"
    verifyClosureCached env idx modIdx decls entries spec
  match closureRes with
  | .ok () => pure ()
  | .error msg => throw (IO.userError s!"native IR closure audit: {msg}")
  let tailRes := runSpecsParallel tailJumps 8 fun spec => do
    let some idx := cCache.find? spec.owner
      | throw s!"missing C function index for {spec.owner}"
    let some (modIdx, decls, entries) := declCache.find? spec.owner
      | throw s!"missing IR declarations for {spec.owner}"
    verifySelfTailJumpCached env idx modIdx decls entries spec
  match tailRes with
  | .ok () => pure ()
  | .error msg => throw (IO.userError s!"native IR tail-jump audit: {msg}")

public def auditSpecs (env : Environment) (admitted : Array Name)
    (irCPaths : NameMap System.FilePath) (routes : Array RouteSpec)
    (closures : Array ClosureSpec) (tailJumps : Array SelfTailJumpSpec) : IO Unit :=
  auditSpecsWith env admitted irCPaths {} routes closures tailJumps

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
    directTargetMatches (.onceCell "lean_uint32_once" `Acorn.Bar)
      (.onceCell "lean_uint32_once" `Acorn.Bar._redArg._closed_0) = true ∧
    directTargetMatches (.onceCell "lean_uint32_once" `Acorn.Bar)
      (.onceCell "lean_uint32_once" `Acorn.Other._closed_0) = false ∧
    directTargetMatches (.onceCell "lean_uint32_once" `Acorn.Bar)
      (.onceCell "lean_obj_once" `Acorn.Bar._redArg._closed_0) = false ∧
    resolvedEq (mkPrivateNameIn `Acorn.Mod `Acorn.secret)
      (resolveSubjectEntry `Acorn.Mod entries (.privateFn `Acorn.secret)) = true := by
  decide

private theorem shard_completeness_enforced :
    let ns := `AcornTools.Native.Routes
    let s1 := `AcornTools.Native.Routes.Numerics
    let s2 := `AcornTools.Native.Routes.Host
    let other := `AcornTools.Native.Audit
    (AcornModuleInventory.checkShardsCoveredPure ns [ns, s1, s2, other] [s1, s2]).isOk = true ∧
    (AcornModuleInventory.checkShardsCoveredPure ns [ns, s1, s2] [s1]).isOk = false ∧
    (AcornModuleInventory.checkShardsCoveredPure ns [ns, s1] [s1, s1]).isOk = false ∧
    (AcornModuleInventory.checkShardsCoveredPure ns [ns, s1] [s1, s2]).isOk = false ∧
    (AcornModuleInventory.checkShardsCoveredPure ns [ns, s1] [ns, s1]).isOk = false ∧
    (AcornModuleInventory.checkShardsCoveredPure ns [ns, other] []).isOk = false := by
  decide

private theorem c_function_index_valid_and_boundary :
    let src1 := "static int c0 = {\n0\n};\nLEAN_EXPORT int f(int x){\nif(x){\na();\n}\nb();\n}\n"
    let idx1 := indexCFunctions src1
    (lookupCFunctionBody idx1 "f") == some "\nif(x){\na();\n}\nb();\n" ∧
    (extractCFunctionBody "static int _init_k(void){\nreturn 1;\n}" "_init_k") ==
      some "\nreturn 1;\n" ∧
    (extractCFunctionBody "static int s(int x){\na();\n}" "s") == none ∧
    (extractCFunctionBody "LEAN_EXPORT int _init_e(void){\nreturn 2;\n}" "_init_e") == none ∧
    (extractCFunctionBody "LEAN_EXPORT int e(int x){\n}" "e") == some "\n" ∧
    (checkCOrderedTokens "e" "\n" ["a("]).isOk = false ∧
    (extractCFunctionBody "LEAN_EXPORT int other_f(int x){\na();\n}" "f") == none ∧
    (extractCFunctionBody
      "LEAN_EXPORT int d(int x){\na();\n}\nLEAN_EXPORT int d(int x){\nb();\n}"
      "d") == none := by
  decide

private theorem c_function_index_malformed_refused :
    (extractCFunctionBody "LEAN_EXPORT int f(int x);\n" "f") == none ∧
    (extractCFunctionBody "LEAN_EXPORT int m(\n int x){\na();\n}" "m") == none ∧
    (extractCFunctionBody "LEAN_EXPORT int u(int x){\na();\n" "u") == none ∧
    (extractCFunctionBody "LEAN_EXPORT int o(int x){}" "o") == none ∧
    parseCFnHeader "LEAN_EXPORT no_ret(int x){" == none ∧
    parseCFnHeader "LEAN_EXPORT int no_rp(int x{" == none ∧
    parseCFnHeader "LEAN_EXPORT int junk(int x) bad {" == none ∧
    parseCFnHeader "LEAN_EXPORT int two(int x) f(y){" == none ∧
    parseCFnHeader "LEAN_EXPORT int semi(int x;){" == none ∧
    (checkCOrderedAlternatives "f" "b(); a();" [["a(", "b("], ["a("]]).isOk = true ∧
    (checkCOrderedAlternatives "f" "b(); a();" [["a(", "b("], ["b("]]).isOk = false ∧
    (checkCOrderedAlternatives "f" "a();" [[""]]).isOk = false := by
  decide

end AcornNativeIRCheck
