module

public import Lean.Environment
public import Lean.Compiler.IR.Basic
public import Lean.Data.NameMap.Basic
public import AcornTools.Native.IRCheck
import Lean.Compiler.IR.CompilerM
import Std.Data.HashSet.Lemmas
import Std.Data.TreeMap.Basic
import AcornTools.Artifacts
import AcornTools.ModuleInventory

namespace AcornNativeRuntimeResources
open Lean Lean.IR AcornNativeIRCheck

public structure IRMetrics where
  irOps : Nat := 0
  directCalls : Nat := 0
  indirectCalls : Nat := 0
  closureAllocs : Nat := 0
  ctorAllocs : Nat := 0
  reuseAllocs : Nat := 0
  boxAllocs : Nat := 0
  taggedBoxes : Nat := 0
  heapObjects : Nat := 0
  heapBytes : Nat := 0
  rcOps : Nat := 0
  branches : Nat := 0
  selfTailCalls : Nat := 0
  selfNonTailCalls : Nat := 0
  deriving BEq, DecidableEq, Repr

public def IRMetrics.zero : IRMetrics := {}

public def IRMetrics.seq (a b : IRMetrics) : IRMetrics where
  irOps := a.irOps + b.irOps
  directCalls := a.directCalls + b.directCalls
  indirectCalls := a.indirectCalls + b.indirectCalls
  closureAllocs := a.closureAllocs + b.closureAllocs
  ctorAllocs := a.ctorAllocs + b.ctorAllocs
  reuseAllocs := a.reuseAllocs + b.reuseAllocs
  boxAllocs := a.boxAllocs + b.boxAllocs
  taggedBoxes := a.taggedBoxes + b.taggedBoxes
  heapObjects := a.heapObjects + b.heapObjects
  heapBytes := a.heapBytes + b.heapBytes
  rcOps := a.rcOps + b.rcOps
  branches := a.branches + b.branches
  selfTailCalls := a.selfTailCalls + b.selfTailCalls
  selfNonTailCalls := a.selfNonTailCalls + b.selfNonTailCalls

public def IRMetrics.altMax (a b : IRMetrics) : IRMetrics where
  irOps := max a.irOps b.irOps
  directCalls := max a.directCalls b.directCalls
  indirectCalls := max a.indirectCalls b.indirectCalls
  closureAllocs := max a.closureAllocs b.closureAllocs
  ctorAllocs := max a.ctorAllocs b.ctorAllocs
  reuseAllocs := max a.reuseAllocs b.reuseAllocs
  boxAllocs := max a.boxAllocs b.boxAllocs
  taggedBoxes := max a.taggedBoxes b.taggedBoxes
  heapObjects := max a.heapObjects b.heapObjects
  heapBytes := max a.heapBytes b.heapBytes
  rcOps := max a.rcOps b.rcOps
  branches := max a.branches b.branches
  selfTailCalls := max a.selfTailCalls b.selfTailCalls
  selfNonTailCalls := max a.selfNonTailCalls b.selfNonTailCalls

public def isScalarCtor (info : CtorInfo) : Bool :=
  info.size == 0 && info.usize == 0 && info.ssize == 0

public def ctorHeapBytes (info : CtorInfo) : Nat :=
  if isScalarCtor info then 0
  else 8 + 8 * info.size + 8 * info.usize + info.ssize

public def closureHeapBytes (numFixed : Nat) : Nat :=
  24 + 8 * numFixed

public def boxHeapBytes : IRType → Nat
  | .uint8 | .uint16 | .uint32 => 0
  | .float32 => 12
  | .uint64 | .usize | .float => 16
  | _ => 16

public def boxAllocatesHeap : IRType → Bool
  | .uint8 | .uint16 | .uint32 => false
  | _ => true

public def exprMetrics (e : IR.Expr) : IRMetrics :=
  match e with
  | .ctor info _ =>
    if isScalarCtor info then { irOps := 1 }
    else { irOps := 1, ctorAllocs := 1, heapObjects := 1, heapBytes := ctorHeapBytes info }
  | .reset _ _ => { irOps := 1 }
  | .reuse _ info _ _ =>
    if isScalarCtor info then { irOps := 1 }
    else { irOps := 1, reuseAllocs := 1, heapObjects := 1, heapBytes := ctorHeapBytes info }
  | .proj _ _ => { irOps := 1 }
  | .uproj _ _ => { irOps := 1 }
  | .sproj _ _ _ => { irOps := 1 }
  | .fap _ _ => { irOps := 1, directCalls := 1 }
  | .pap _ ys =>
    { irOps := 1, closureAllocs := 1, heapObjects := 1, heapBytes := closureHeapBytes ys.size }
  | .ap _ _ => { irOps := 1, indirectCalls := 1 }
  | .box ty _ =>
    if boxAllocatesHeap ty then
      { irOps := 1, boxAllocs := 1, heapObjects := 1, heapBytes := boxHeapBytes ty }
    else
      { irOps := 1, taggedBoxes := 1 }
  | .unbox _ => { irOps := 1 }
  | .lit _ => { irOps := 1 }
  | .isShared _ => { irOps := 1 }

private abbrev JoinMetrics := List (JoinPointId × Nat × IRMetrics)

private def lookupJoin (joins : JoinMetrics) (j : JoinPointId) : Option (Nat × IRMetrics) :=
  (joins.find? fun entry => entry.1 == j).map fun entry => (entry.2.1, entry.2.2)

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

private def extractFnMetricsAux (owner : Name) (joins : JoinMetrics) :
    Nat → FnBody → Except String IRMetrics
  | 0, _ => .error (formatName owner ++ ": IR resource extraction depth exceeded")
  | fuel + 1, body =>
    match body with
    | .vdecl x _ e rest => do
      let selfStep : Option IRMetrics := match e with
        | .fap fn _ =>
          if AcornArtifacts.nameEq fn owner then
            match rest with
            | .ret (.var y) =>
              if x.idx == y.idx then some { irOps := 2, directCalls := 1, selfTailCalls := 1 }
              else some { irOps := 1, directCalls := 1, selfNonTailCalls := 1 }
            | _ => some { irOps := 1, directCalls := 1, selfNonTailCalls := 1 }
          else none
        | _ => none
      match selfStep with
      | some m =>
        if m.selfTailCalls > 0 then
          return m
        else
          let tail ← extractFnMetricsAux owner joins fuel rest
          return IRMetrics.seq m tail
      | none =>
        let here := exprMetrics e
        let tail ← extractFnMetricsAux owner joins fuel rest
        return IRMetrics.seq here tail
    | .jdecl j params val rest => do
      if joins.any (fun entry => entry.1 == j) then
        throw (formatName owner ++ ": duplicate join point id")
      let valMetrics ← extractFnMetricsAux owner joins fuel val
      extractFnMetricsAux owner ((j, params.size, valMetrics) :: joins) fuel rest
    | .jmp j args => do
      let some (arity, targetMetrics) := lookupJoin joins j
        | throw (formatName owner ++ ": jump to undeclared or cyclic join point")
      unless args.size == arity do
        throw (formatName owner ++ ": join point arity mismatch")
      return IRMetrics.seq { irOps := 1 } targetMetrics
    | .set _ _ _ rest => do
      return IRMetrics.seq { irOps := 1 } (← extractFnMetricsAux owner joins fuel rest)
    | .setTag _ _ rest => do
      return IRMetrics.seq { irOps := 1 } (← extractFnMetricsAux owner joins fuel rest)
    | .uset _ _ _ rest => do
      return IRMetrics.seq { irOps := 1 } (← extractFnMetricsAux owner joins fuel rest)
    | .sset _ _ _ _ _ rest => do
      return IRMetrics.seq { irOps := 1 } (← extractFnMetricsAux owner joins fuel rest)
    | .inc _ _ _ _ rest => do
      return IRMetrics.seq { irOps := 1, rcOps := 1 } (← extractFnMetricsAux owner joins fuel rest)
    | .dec _ _ _ _ rest => do
      return IRMetrics.seq { irOps := 1, rcOps := 1 } (← extractFnMetricsAux owner joins fuel rest)
    | .del _ rest => do
      return IRMetrics.seq { irOps := 1, rcOps := 1 } (← extractFnMetricsAux owner joins fuel rest)
    | .case _ _ _ alts => do
      let mut best : IRMetrics := IRMetrics.zero
      let mut first := true
      for alt in alts do
        let branchBody := match alt with
          | .ctor _ b => b
          | .default b => b
        let m ← extractFnMetricsAux owner joins fuel branchBody
        if first then
          best := m
          first := false
        else
          best := IRMetrics.altMax best m
      return IRMetrics.seq { irOps := 1, branches := 1 } best
    | .ret _ => return { irOps := 1 }
    | .unreachable => return { irOps := 1 }

public def extractFnMetrics (owner : Name) (body : FnBody) : Except String IRMetrics :=
  extractFnMetricsAux owner [] 8192 body

public structure StaticEmitCounts where
  ctorAllocs : Nat := 0
  reuseAllocs : Nat := 0
  closureAllocs : Nat := 0
  indirectCalls : Nat := 0
  heapBoxAllocs : Nat := 0
  deriving BEq, DecidableEq, Repr

public def StaticEmitCounts.add (a b : StaticEmitCounts) : StaticEmitCounts where
  ctorAllocs := a.ctorAllocs + b.ctorAllocs
  reuseAllocs := a.reuseAllocs + b.reuseAllocs
  closureAllocs := a.closureAllocs + b.closureAllocs
  indirectCalls := a.indirectCalls + b.indirectCalls
  heapBoxAllocs := a.heapBoxAllocs + b.heapBoxAllocs

private def exprStaticCounts : IR.Expr → StaticEmitCounts
  | .ctor info _ => if isScalarCtor info then {} else { ctorAllocs := 1 }
  | .reuse _ info _ _ => if isScalarCtor info then {} else { reuseAllocs := 1 }
  | .pap _ _ => { closureAllocs := 1 }
  | .ap _ _ => { indirectCalls := 1 }
  | .box ty _ => if boxAllocatesHeap ty then { heapBoxAllocs := 1 } else {}
  | .reset _ _ | .proj _ _ | .uproj _ _ | .sproj _ _ _ | .fap _ _ | .unbox _ | .lit _
  | .isShared _ => {}

mutual
private def bodyStaticCounts : FnBody → StaticEmitCounts
  | .vdecl _ _ e rest => StaticEmitCounts.add (exprStaticCounts e) (bodyStaticCounts rest)
  | .jdecl _ _ val rest => StaticEmitCounts.add (bodyStaticCounts val) (bodyStaticCounts rest)
  | .set _ _ _ rest | .setTag _ _ rest | .uset _ _ _ rest | .sset _ _ _ _ _ rest
  | .inc _ _ _ _ rest | .dec _ _ _ _ rest | .del _ rest => bodyStaticCounts rest
  | .case _ _ _ alts => altsStaticCounts alts.toList
  | .ret _ | .jmp _ _ | .unreachable => {}

private def altsStaticCounts : List Alt → StaticEmitCounts
  | [] => {}
  | .ctor _ b :: rest => StaticEmitCounts.add (bodyStaticCounts b) (altsStaticCounts rest)
  | .default b :: rest => StaticEmitCounts.add (bodyStaticCounts b) (altsStaticCounts rest)
end

public def extractStaticCounts (body : FnBody) : StaticEmitCounts :=
  bodyStaticCounts body

public structure CEmitCounts where
  allocCtor : Nat := 0
  allocClosure : Nat := 0
  indirectApply : Nat := 0
  heapBox : Nat := 0
  deriving BEq, DecidableEq, Repr

private def isIdentChar (c : Char) : Bool :=
  c.isAlphanum || c == '_'

private def isIdentByte (b : UInt8) : Bool :=
  ('a'.toUInt8 ≤ b && b ≤ 'z'.toUInt8) ||
  ('A'.toUInt8 ≤ b && b ≤ 'Z'.toUInt8) ||
  ('0'.toUInt8 ≤ b && b ≤ '9'.toUInt8) ||
  b == '_'.toUInt8

private def bytesMatchAtAux (bs pat : ByteArray) (pos : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | fuel + 1, k =>
    if hk : k < pat.size then
      if hp : pos + k < bs.size then
        if bs[pos + k] == pat[k] then bytesMatchAtAux bs pat pos fuel (k + 1) else false
      else false
    else true

private def bytesMatchAt (bs pat : ByteArray) (pos : Nat) : Bool :=
  pos + pat.size ≤ bs.size && bytesMatchAtAux bs pat pos pat.size 0

private def bytesEqSlice (bs pat : ByteArray) (start stop : Nat) : Bool :=
  stop - start == pat.size && stop ≤ bs.size &&
    bytesMatchAtAux bs pat start pat.size 0

private def hasPrefix (s pfx : String) : Bool :=
  bytesMatchAt s.toByteArray pfx.toByteArray 0

private def leanPrefixBytes : ByteArray := "lean_".toByteArray
private def leanAllocCtorBytes : ByteArray := "lean_alloc_ctor".toByteArray
private def leanAllocClosureBytes : ByteArray := "lean_alloc_closure".toByteArray
private def leanApplyPrefixBytes : ByteArray := "lean_apply_".toByteArray
private def leanApplyMBytes : ByteArray := "lean_apply_m".toByteArray

public def heapBoxCPrimitives : List String :=
  ["lean_box_uint64", "lean_box_usize", "lean_box_float", "lean_box_float32"]

private def heapBoxCPrimitiveBytes : Array ByteArray :=
  (heapBoxCPrimitives.map String.toByteArray).toArray

private def allAsciiDigitsSliceAux (bs : ByteArray) (stop : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | rem + 1, i =>
    if hi : i < stop then
      if hb : i < bs.size then
        let b := bs[i]
        if '0'.toUInt8 ≤ b && b ≤ '9'.toUInt8 then
          allAsciiDigitsSliceAux bs stop rem (i + 1)
        else false
      else false
    else true

private def isApplySliceBytes (bs : ByteArray) (start stop : Nat) : Bool :=
  if bytesEqSlice bs leanApplyMBytes start stop then true
  else
    let pfxLen := leanApplyPrefixBytes.size
    stop ≤ bs.size && pfxLen < stop - start &&
      bytesMatchAtAux bs leanApplyPrefixBytes start pfxLen 0 &&
      allAsciiDigitsSliceAux bs stop (stop - (start + pfxLen)) (start + pfxLen)

private def isApplyToken (tok : String) : Bool :=
  let bs := tok.toByteArray
  isApplySliceBytes bs 0 bs.size

private def anyBytesEqSliceAux (pats : Array ByteArray) (bs : ByteArray) (st en : Nat) :
    Nat → Nat → Bool
  | 0, _ => false
  | rem + 1, k =>
    if hk : k < pats.size then
      bytesEqSlice bs pats[k] st en || anyBytesEqSliceAux pats bs st en rem (k + 1)
    else false

private def isHeapBoxSliceBytes (bs : ByteArray) (start stop : Nat) : Bool :=
  anyBytesEqSliceAux heapBoxCPrimitiveBytes bs start stop heapBoxCPrimitiveBytes.size 0

private def isHeapBoxToken (tok : String) : Bool :=
  heapBoxCPrimitives.contains tok

private def isLeanSliceBytes (bs : ByteArray) (start stop : Nat) : Bool :=
  stop ≤ bs.size && leanPrefixBytes.size ≤ stop - start &&
    bytesMatchAtAux bs leanPrefixBytes start leanPrefixBytes.size 0

private def sliceToString (bs : ByteArray) (st en : Nat) : String :=
  (String.fromUTF8? (bs.extract st en)).getD ""

private def foldCallSpansAux {α : Type} (s : String) (bs : ByteArray)
    (f : α → Nat → Nat → α) : Nat → Nat → Option Nat → α → α
  | 0, _, _, acc => acc
  | fuel + 1, i, tokStart, acc =>
    if h : i < bs.size then
      let b := bs[i]
      if b < 128 then
        if isIdentByte b then
          let nextStart := match tokStart with | some _ => tokStart | none => some i
          foldCallSpansAux s bs f fuel (i + 1) nextStart acc
        else if b == '('.toUInt8 then
          match tokStart with
          | some st => foldCallSpansAux s bs f fuel (i + 1) none (f acc st i)
          | none => foldCallSpansAux s bs f fuel (i + 1) none acc
        else
          foldCallSpansAux s bs f fuel (i + 1) none acc
      else
        let c := String.Pos.Raw.get s ⟨i⟩
        let nextPos := String.Pos.Raw.next s ⟨i⟩
        let nextI := max (i + 1) nextPos.byteIdx
        if isIdentChar c then
          let nextStart := match tokStart with | some _ => tokStart | none => some i
          foldCallSpansAux s bs f fuel nextI nextStart acc
        else
          foldCallSpansAux s bs f fuel nextI none acc
    else
      acc

private def checkCallSpansAux (s : String) (bs : ByteArray)
    (f : Nat → Nat → Except String Unit) : Nat → Nat → Option Nat → Except String Unit
  | 0, _, _ => .ok ()
  | fuel + 1, i, tokStart =>
    if h : i < bs.size then
      let b := bs[i]
      if b < 128 then
        if isIdentByte b then
          let nextStart := match tokStart with | some _ => tokStart | none => some i
          checkCallSpansAux s bs f fuel (i + 1) nextStart
        else if b == '('.toUInt8 then
          match tokStart with
          | some st =>
            match f st i with
            | .ok () => checkCallSpansAux s bs f fuel (i + 1) none
            | .error msg => .error msg
          | none => checkCallSpansAux s bs f fuel (i + 1) none
        else
          checkCallSpansAux s bs f fuel (i + 1) none
      else
        let c := String.Pos.Raw.get s ⟨i⟩
        let nextPos := String.Pos.Raw.next s ⟨i⟩
        let nextI := max (i + 1) nextPos.byteIdx
        if isIdentChar c then
          let nextStart := match tokStart with | some _ => tokStart | none => some i
          checkCallSpansAux s bs f fuel nextI nextStart
        else
          checkCallSpansAux s bs f fuel nextI none
    else
      .ok ()

public def scanCallTokens (source : String) : List String :=
  let bs := source.toByteArray
  (foldCallSpansAux source bs (fun acc st en => sliceToString bs st en :: acc)
    (bs.size + 1) 0 none []).reverse

private def countCEmitSpan (bs : ByteArray) (acc : CEmitCounts) (st en : Nat) : CEmitCounts :=
  if isLeanSliceBytes bs st en then
    if bytesEqSlice bs leanAllocCtorBytes st en then
      { acc with allocCtor := acc.allocCtor + 1 }
    else if bytesEqSlice bs leanAllocClosureBytes st en then
      { acc with allocClosure := acc.allocClosure + 1 }
    else if isApplySliceBytes bs st en then
      { acc with indirectApply := acc.indirectApply + 1 }
    else if isHeapBoxSliceBytes bs st en then
      { acc with heapBox := acc.heapBox + 1 }
    else acc
  else acc

public def countCEmit (cBody : String) : CEmitCounts :=
  let bs := cBody.toByteArray
  foldCallSpansAux cBody bs (countCEmitSpan bs) (bs.size + 1) 0 none {}

public def checkCEmitCorrespondence (symbol : String) (ir : StaticEmitCounts)
    (c : CEmitCounts) : Except String Unit := do
  unless c.allocCtor == ir.ctorAllocs + ir.reuseAllocs do
    throw (symbol ++ ": emitted C lean_alloc_ctor count (" ++ formatNat c.allocCtor ++
      ") disagrees with IR ctor+reuse count (" ++ formatNat (ir.ctorAllocs + ir.reuseAllocs) ++ ")")
  unless c.allocClosure == ir.closureAllocs do
    throw (symbol ++ ": emitted C lean_alloc_closure count (" ++ formatNat c.allocClosure ++
      ") disagrees with IR pap count (" ++ formatNat ir.closureAllocs ++ ")")
  unless c.indirectApply == ir.indirectCalls do
    throw (symbol ++ ": emitted C lean_apply_* count (" ++ formatNat c.indirectApply ++
      ") disagrees with IR ap count (" ++ formatNat ir.indirectCalls ++ ")")
  unless c.heapBox == ir.heapBoxAllocs do
    throw (symbol ++ ": emitted C heap-box count (" ++ formatNat c.heapBox ++
      ") disagrees with IR heap-box count (" ++ formatNat ir.heapBoxAllocs ++ ")")

public structure StaticConstCounts where
  ctorObjs : Nat := 0
  closureObjs : Nat := 0
  duplicate : Bool := false
  deriving BEq, DecidableEq, Repr

private def staticCtorPrefixBytes : ByteArray := "static const lean_ctor_object ".toByteArray
private def staticClosurePrefixBytes : ByteArray := "static const lean_closure_object ".toByteArray
private def immortalRcBytes : ByteArray := ".m_rc = 0".toByteArray

private def findNewlineByteAux (bs : ByteArray) : Nat → Nat → Nat
  | 0, i => i
  | fuel + 1, i =>
    if h : i < bs.size then
      if bs[i] == '\n'.toUInt8 then i else findNewlineByteAux bs fuel (i + 1)
    else i

private def findNewlineByte (bs : ByteArray) (start : Nat) : Nat :=
  findNewlineByteAux bs (bs.size - start + 1) start

private def sliceContainsBytesAux (bs pat : ByteArray) (stop : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | fuel + 1, i =>
    if i + pat.size ≤ stop then
      if bytesMatchAt bs pat i then true else sliceContainsBytesAux bs pat stop fuel (i + 1)
    else false

private def sliceContainsBytes (bs pat : ByteArray) (start stop : Nat) : Bool :=
  sliceContainsBytesAux bs pat stop (stop - start + 1) start

private def scanIdentEndAux (bs : ByteArray) (stop : Nat) : Nat → Nat → Nat
  | 0, i => i
  | fuel + 1, i =>
    if h : i < stop then
      if hi : i < bs.size then
        if isIdentByte bs[i] then scanIdentEndAux bs stop fuel (i + 1) else i
      else i
    else i

private def dropTrailingDigitsRev : List Char → Option (List Char)
  | [] => none
  | c :: rest =>
    if c.isDigit then
      match dropTrailingDigitsRev rest with
      | some after => some after
      | none => some rest
    else none

private def stripStaticValueSuffix (ident : String) : Option String :=
  let rev := ident.toList.reverse
  let valRev := "_value".toList.reverse
  let auxRev := "_value_aux_".toList.reverse
  if valRev.isPrefixOf rev then
    let stemChars := (rev.drop valRev.length).reverse
    if stemChars.isEmpty then none else some (String.ofList stemChars)
  else
    match dropTrailingDigitsRev rev with
    | some afterDigits =>
      if auxRev.isPrefixOf afterDigits then
        let stemChars := (afterDigits.drop auxRev.length).reverse
        if stemChars.isEmpty then none else some (String.ofList stemChars)
      else none
    | none => none

private def recordStaticConst (isCtor : Bool) (ident stem : String)
    (seen : Std.TreeMap String Unit compare)
    (counts : Std.TreeMap String StaticConstCounts compare) :
    Std.TreeMap String Unit compare × Std.TreeMap String StaticConstCounts compare :=
  let dup := seen.contains ident
  let seen' := seen.insert ident ()
  let cur := (counts.get? stem).getD {}
  let next : StaticConstCounts :=
    if isCtor then
      { cur with ctorObjs := cur.ctorObjs + 1, duplicate := cur.duplicate || dup }
    else
      { cur with closureObjs := cur.closureObjs + 1, duplicate := cur.duplicate || dup }
  (seen', counts.insert stem next)

private def indexCStaticConstsAux (s : String) (bs : ByteArray) :
    Nat → Nat →
    Std.TreeMap String Unit compare →
    Std.TreeMap String StaticConstCounts compare →
    Std.TreeMap String StaticConstCounts compare
  | 0, _, _, counts => counts
  | fuel + 1, pos, seen, counts =>
    if hPos : pos < bs.size then
      let lineEnd := findNewlineByte bs pos
      let (seen', counts') :=
        if bs[pos] == 's'.toUInt8 then
          let kind? : Option (Bool × Nat) :=
            if bytesMatchAt bs staticCtorPrefixBytes pos then
              some (true, pos + staticCtorPrefixBytes.size)
            else if bytesMatchAt bs staticClosurePrefixBytes pos then
              some (false, pos + staticClosurePrefixBytes.size)
            else none
          match kind? with
          | some (isCtor, identStart) =>
            let identEnd := scanIdentEndAux bs lineEnd (lineEnd - identStart + 1) identStart
            if identStart < identEnd &&
                bytesMatchAt bs " = ".toByteArray identEnd &&
                sliceContainsBytes bs immortalRcBytes identEnd lineEnd then
              let ident := String.Pos.Raw.extract s ⟨identStart⟩ ⟨identEnd⟩
              match stripStaticValueSuffix ident with
              | some stem => recordStaticConst isCtor ident stem seen counts
              | none => (seen, counts)
            else (seen, counts)
          | none => (seen, counts)
        else (seen, counts)
      if lineEnd < bs.size then
        indexCStaticConstsAux s bs fuel (lineEnd + 1) seen' counts'
      else counts'
    else counts

public def indexCStaticConsts (cSource : String) : Std.TreeMap String StaticConstCounts compare :=
  let bs := cSource.toByteArray
  indexCStaticConstsAux cSource bs (bs.size + 1) 0 {} {}

public def hasDuplicateCFn (cIndex : CFunctionIndex) (cSym : String) : Bool :=
  match cIndex.exported.get? cSym, cIndex.staticFns.get? cSym with
  | some .duplicate, _ => true
  | _, some .duplicate => true
  | some (.unique _), some (.unique _) => true
  | _, _ => false

public def checkMissingCFunctionEmit (symbol stem : String) (paramsEmpty : Bool)
    (ir : StaticEmitCounts) (hasDupFn : Bool)
    (staticConsts : Std.TreeMap String StaticConstCounts compare) : Except String Bool := do
  if hasDupFn then
    throw ("duplicate emitted C function definition " ++ symbol)
  unless paramsEmpty do
    throw ("emitted C lacks " ++ symbol)
  if ir.reuseAllocs > 0 || ir.indirectCalls > 0 then
    throw ("emitted C lacks " ++ symbol ++ " for 0-param IR with reuse/indirect calls")
  let expectedCtor := ir.ctorAllocs + ir.heapBoxAllocs
  let expectedClosure := ir.closureAllocs
  if expectedCtor == 0 && expectedClosure == 0 then
    return false
  let some sc := staticConsts.get? stem
    | throw ("emitted C lacks " ++ symbol ++ " and matching static const object for " ++ stem)
  if sc.duplicate then
    throw ("duplicate static const C object for " ++ stem)
  unless sc.ctorObjs == expectedCtor do
    throw ("static const lean_ctor_object count (" ++ formatNat sc.ctorObjs ++
      ") disagrees with IR ctor+box count (" ++ formatNat expectedCtor ++ ") for " ++ stem)
  unless sc.closureObjs == expectedClosure do
    throw ("static const lean_closure_object count (" ++ formatNat sc.closureObjs ++
      ") disagrees with IR pap count (" ++ formatNat expectedClosure ++ ") for " ++ stem)
  return true

public inductive ExecPackageBucket where
  | contractsExec
  | worldsExec
  | primitivesExec
  | candidateExec
  | baselineExec
  deriving BEq, DecidableEq, Repr

public def ExecPackageBucket.label : ExecPackageBucket → String
  | .contractsExec => "acorn-contracts-exec"
  | .worldsExec => "acorn-worlds"
  | .primitivesExec => "acorn-primitives"
  | .candidateExec => "acorn-candidate"
  | .baselineExec => "acorn"

public def classifyBucket (isRoot : Bool) (pkgOwner? : Option Name) (mod : Name) :
    Except String ExecPackageBucket := do
  let tier? ←
    if isRoot then
      if let some pkg := pkgOwner? then
        throw ("root executing module " ++ formatName mod ++
          " has unexpected external package owner: " ++ formatName pkg)
      pure (AcornModuleInventory.moduleTier? (some `acorn) mod)
    else
      match pkgOwner? with
      | some pkg =>
        if AcornArtifacts.nameEq pkg `acorn then
          throw ("external executing module " ++ formatName mod ++
            " cannot claim root package owner acorn")
        pure (AcornModuleInventory.moduleTier? (some pkg) mod)
      | none =>
        throw ("external executing module " ++ formatName mod ++ " lacks manifest package owner")
  match tier? with
  | some .contractsExec => .ok .contractsExec
  | some .worldsExec => .ok .worldsExec
  | some .primitivesExec => .ok .primitivesExec
  | some .candidateExec => .ok .candidateExec
  | some .baselineExec => .ok .baselineExec
  | some _ =>
    throw ("non-executing module tier for " ++ formatName mod)
  | none =>
    throw ("unrecognized executing package or module tier for " ++ formatName mod)

public def globallyForbiddenCPrimitives : List String := [
  "lean_panic_fn",
  "lean_internal_panic",
  "lean_internal_panic_out_of_memory",
  "lean_internal_panic_unreachable",
  "lean_internal_panic_rc_overflow",
  "lean_dbg_trace",
  "lean_dbg_sleep",
  "lean_dbg_stack_trace",
  "lean_dbg_trace_if_shared",
  "lean_sharecommon",
  "lean_sharecommon_eq",
  "lean_ptr_addr",
  "lean_ptr_addr_unsafe"
]

public def concurrencyCPrimitives : List String := [
  "lean_task_spawn",
  "lean_io_as_task",
  "lean_task_pure",
  "lean_task_map",
  "lean_task_bind"
]

public def reviewedConcurrencyOwners : List Name := [
  `Acorn.Host.Control,
  `Acorn.Host.Microduck.Loop,
  `Acorn.Host.Microduck.Transport,
  `Acorn.Host.Viewer.HttpServer,
  `Acorn.Host.Viewer.LogPump,
  `Acorn.Host.Viewer.PipePump,
  `NativeApp.Viewer
]

private def pureCRuntimeAllowedList : List String := [
      "lean_alloc_ctor", "lean_alloc_closure", "lean_closure_set",
      "lean_ctor_get", "lean_ctor_get_uint8", "lean_ctor_get_uint16",
      "lean_ctor_get_uint32", "lean_ctor_get_uint64", "lean_ctor_get_usize",
      "lean_ctor_get_float", "lean_ctor_get_float32",
      "lean_ctor_set", "lean_ctor_set_tag", "lean_ctor_set_uint8",
      "lean_ctor_set_uint16", "lean_ctor_set_uint32", "lean_ctor_set_uint64",
      "lean_ctor_set_usize", "lean_ctor_set_float", "lean_ctor_set_float32",
      "lean_obj_tag", "lean_obj_tag_nat",
      "lean_is_exclusive", "lean_inc", "lean_inc_n", "lean_inc_ref", "lean_inc_ref_n",
      "lean_dec", "lean_dec_ref", "lean_dec_ref_known", "lean_del_object",
      "lean_mark_persistent",
      "lean_box", "lean_unbox", "lean_box_uint32", "lean_unbox_uint32",
      "lean_box_uint64", "lean_unbox_uint64", "lean_box_usize", "lean_unbox_usize",
      "lean_box_float", "lean_unbox_float", "lean_box_float32", "lean_unbox_float32",
      "lean_obj_once", "lean_uint8_once", "lean_uint16_once", "lean_uint32_once",
      "lean_uint64_once", "lean_usize_once", "lean_float_once", "lean_float32_once",
      "lean_initialize_runtime_module", "lean_io_result_is_error", "lean_io_result_mk_ok",
      "lean_mk_array", "lean_mk_empty_array_with_capacity", "lean_array_mk",
      "lean_array_size", "lean_array_get_size", "lean_array_push", "lean_array_pop",
      "lean_array_fget", "lean_array_fget_borrowed", "lean_array_fset",
      "lean_array_fswap", "lean_array_uget", "lean_array_uget_borrowed",
      "lean_array_uset", "lean_array_to_list", "lean_array_data",
      "lean_mk_empty_byte_array", "lean_byte_array_mk", "lean_byte_array_data",
      "lean_byte_array_size", "lean_byte_array_push", "lean_byte_array_uget",
      "lean_byte_array_uset", "lean_byte_array_copy_slice", "lean_sarray_size",
      "lean_string_mk", "lean_string_data", "lean_string_length", "lean_string_utf8_byte_size",
      "lean_string_append", "lean_string_push", "lean_string_dec_eq", "lean_string_dec_lt",
      "lean_string_to_utf8", "lean_string_from_utf8_unchecked", "lean_cstr_to_nat",
      "lean_unsigned_to_nat", "lean_nat_add", "lean_nat_sub", "lean_nat_mul",
      "lean_nat_div", "lean_nat_mod", "lean_nat_pow", "lean_nat_gcd",
      "lean_nat_log2", "lean_nat_shiftl", "lean_nat_shiftr", "lean_nat_land",
      "lean_nat_lor", "lean_nat_lxor", "lean_nat_dec_eq", "lean_nat_dec_lt",
      "lean_nat_dec_le", "lean_nat_abs", "lean_nat_to_int",
      "lean_int_add", "lean_int_sub", "lean_int_mul", "lean_int_div",
      "lean_int_mod", "lean_int_ediv", "lean_int_emod", "lean_int_neg",
      "lean_int_dec_eq", "lean_int_dec_lt", "lean_int_dec_le", "lean_int_to_nat",
      "lean_int8_of_int", "lean_int8_to_int", "lean_int16_of_int", "lean_int16_to_int",
      "lean_int32_of_int", "lean_int32_to_int", "lean_int32_neg", "lean_int32_sub",
      "lean_int32_add", "lean_int32_to_int64",
      "lean_int64_of_int", "lean_int64_to_int", "lean_int64_to_int_sint",
      "lean_int64_neg", "lean_int64_add", "lean_int64_sub",
      "lean_uint8_of_nat", "lean_uint8_to_nat", "lean_uint8_add", "lean_uint8_sub",
      "lean_uint8_mul", "lean_uint8_div", "lean_uint8_mod", "lean_uint8_land",
      "lean_uint8_lor", "lean_uint8_xor", "lean_uint8_shift_left", "lean_uint8_shift_right",
      "lean_uint8_dec_eq", "lean_uint8_dec_lt", "lean_uint8_dec_le",
      "lean_uint8_to_uint16", "lean_uint8_to_uint32", "lean_uint8_to_uint64",
      "lean_uint16_of_nat", "lean_uint16_to_nat", "lean_uint16_add", "lean_uint16_sub",
      "lean_uint16_dec_eq", "lean_uint16_dec_lt", "lean_uint16_dec_le",
      "lean_uint16_to_uint8", "lean_uint16_to_uint32", "lean_uint16_to_uint64",
      "lean_uint32_of_nat", "lean_uint32_to_nat", "lean_uint32_add", "lean_uint32_sub",
      "lean_uint32_mul", "lean_uint32_div", "lean_uint32_mod", "lean_uint32_land",
      "lean_uint32_lor", "lean_uint32_xor", "lean_uint32_shift_left", "lean_uint32_shift_right",
      "lean_uint32_dec_eq", "lean_uint32_dec_lt", "lean_uint32_dec_le",
      "lean_uint32_to_uint8", "lean_uint32_to_uint16", "lean_uint32_to_uint64",
      "lean_uint64_of_nat", "lean_uint64_of_nat_mk", "lean_uint64_to_nat",
      "lean_uint64_add", "lean_uint64_sub", "lean_uint64_mul", "lean_uint64_div",
      "lean_uint64_mod", "lean_uint64_neg", "lean_uint64_land", "lean_uint64_lor",
      "lean_uint64_xor", "lean_uint64_log2", "lean_uint64_shift_left", "lean_uint64_shift_right",
      "lean_uint64_dec_eq", "lean_uint64_dec_lt", "lean_uint64_dec_le",
      "lean_uint64_to_uint8", "lean_uint64_to_uint16", "lean_uint64_to_uint32",
      "lean_uint64_to_float", "lean_uint64_to_float32",
      "lean_usize_of_nat", "lean_usize_to_nat", "lean_usize_add", "lean_usize_sub",
      "lean_usize_dec_eq", "lean_usize_dec_lt", "lean_usize_dec_le",
      "lean_float_of_bits", "lean_float_to_bits", "lean_float_add", "lean_float_sub",
      "lean_float_mul", "lean_float_div", "lean_float_to_float32",
      "lean_float32_of_bits", "lean_float32_to_bits", "lean_float32_add", "lean_float32_sub",
      "lean_float32_mul", "lean_float32_div", "lean_float32_to_float", "lean_float32_to_uint8"
    ]

private def globallyForbiddenSet : Std.HashSet String :=
  globallyForbiddenCPrimitives.foldl (fun acc s => acc.insert s)
    (Std.HashSet.emptyWithCapacity globallyForbiddenCPrimitives.length)

private def concurrencySet : Std.HashSet String :=
  concurrencyCPrimitives.foldl (fun acc s => acc.insert s)
    (Std.HashSet.emptyWithCapacity concurrencyCPrimitives.length)

private def pureCRuntimeAllowedSet : Std.HashSet String :=
  pureCRuntimeAllowedList.foldl (fun acc s => acc.insert s)
    (Std.HashSet.emptyWithCapacity pureCRuntimeAllowedList.length)

public def pureCRuntimeAllowed (tok : String) : Bool :=
  if isApplyToken tok then true
  else pureCRuntimeAllowedList.contains tok

public def isPureCRuntimeModule (bucket : ExecPackageBucket) (mod : Name) : Bool :=
  match bucket with
  | .contractsExec | .primitivesExec | .candidateExec => true
  | .worldsExec => !AcornArtifacts.nameEq mod `AcornWorlds.CertificateDriver
  | .baselineExec => false

private def checkLeanCRuntimeToken (bucket : ExecPackageBucket) (mod : Name)
    (pureOnly allowConcurrency : Bool)
    (isForbidden isConcurrency isPureAllowed : String → Bool)
    (tok : String) : Except String Unit := do
  if isForbidden tok then
    throw (formatName mod ++ ": forbidden C runtime primitive " ++ tok)
  if isConcurrency tok && !allowConcurrency then
    throw (formatName mod ++ ": unreviewed concurrency C primitive " ++ tok)
  if pureOnly && !isPureAllowed tok then
    throw (formatName mod ++ " (" ++ bucket.label ++
      "): non-pure or unreviewed C runtime primitive " ++ tok)

private def checkModuleCRuntimeWith (bucket : ExecPackageBucket) (mod : Name)
    (isForbidden isConcurrency isPureAllowed : String → Bool)
    (cSource : String) : Except String Unit :=
  let pureOnly := isPureCRuntimeModule bucket mod
  let allowConcurrency := reviewedConcurrencyOwners.any (AcornArtifacts.nameEq · mod)
  let bs := cSource.toByteArray
  checkCallSpansAux cSource bs
    (fun st en =>
      if isLeanSliceBytes bs st en then
        match String.fromUTF8? (bs.extract st en) with
        | some tok =>
          checkLeanCRuntimeToken bucket mod pureOnly allowConcurrency
            isForbidden isConcurrency isPureAllowed tok
        | none => .ok ()
      else .ok ())
    (bs.size + 1) 0 none

private def checkModuleCRuntimeIndexed (bucket : ExecPackageBucket) (mod : Name)
    (cSource : String) : Except String Unit :=
  checkModuleCRuntimeWith bucket mod
    globallyForbiddenSet.contains
    concurrencySet.contains
    (fun tok => pureCRuntimeAllowedSet.contains tok || isApplyToken tok)
    cSource

public def checkModuleCRuntime (bucket : ExecPackageBucket) (mod : Name)
    (cSource : String) : Except String Unit :=
  checkModuleCRuntimeWith bucket mod
    globallyForbiddenCPrimitives.contains
    concurrencyCPrimitives.contains
    pureCRuntimeAllowed
    cSource

mutual
private def collectDirectCallsBody : FnBody → List Name → List Name
  | .vdecl _ _ (.fap fn _) rest, acc => collectDirectCallsBody rest (fn :: acc)
  | .vdecl _ _ _ rest, acc => collectDirectCallsBody rest acc
  | .jdecl _ _ val rest, acc => collectDirectCallsBody rest (collectDirectCallsBody val acc)
  | .set _ _ _ rest, acc | .setTag _ _ rest, acc | .uset _ _ _ rest, acc
  | .sset _ _ _ _ _ rest, acc | .inc _ _ _ _ rest, acc | .dec _ _ _ _ rest, acc
  | .del _ rest, acc => collectDirectCallsBody rest acc
  | .case _ _ _ alts, acc => collectDirectCallsAlts alts.toList acc
  | .ret _, acc | .jmp _ _, acc | .unreachable, acc => acc

private def collectDirectCallsAlts : List Alt → List Name → List Name
  | [], acc => acc
  | .ctor _ b :: rest, acc => collectDirectCallsAlts rest (collectDirectCallsBody b acc)
  | .default b :: rest, acc => collectDirectCallsAlts rest (collectDirectCallsBody b acc)
end

public def collectDirectCalls (body : FnBody) : List Name :=
  (collectDirectCallsBody body []).eraseDups

private def countIdxEdges (adj : Array (List Nat)) : Nat :=
  adj.foldl (fun acc nbrs => acc + nbrs.length) 0

private def addReverseEdges (n u : Nat) (nbrs : List Nat) (rev : Array (List Nat)) :
    Array (List Nat) :=
  nbrs.foldl (fun acc v => if v < n then acc.setIfInBounds v (u :: acc.getD v []) else acc) rev

private def reverseIdxGraphAux (n : Nat) (adj : Array (List Nat)) :
    Nat → Array (List Nat) → Array (List Nat)
  | 0, rev => rev
  | rem + 1, rev =>
    let u := n - (rem + 1)
    reverseIdxGraphAux n adj rem (addReverseEdges n u (adj.getD u []) rev)

private def reverseIdxGraph (n : Nat) (adj : Array (List Nat)) : Array (List Nat) :=
  reverseIdxGraphAux n adj n (Array.replicate n [])

private def pushUnvisitedFrames (n : Nat) (visited : Array Bool) (nbrs : List Nat)
    (stack : List (Nat × Bool)) : List (Nat × Bool) :=
  nbrs.foldl (fun st v => if v < n && !visited.getD v true then (v, false) :: st else st) stack

private def kosarajuDfs1 (n : Nat) (adj : Array (List Nat)) :
    Nat → List (Nat × Bool) → Array Bool → List Nat → Array Bool × List Nat
  | 0, _, visited, order => (visited, order)
  | _, [], visited, order => (visited, order)
  | fuel + 1, (u, true) :: rest, visited, order =>
    kosarajuDfs1 n adj fuel rest visited (u :: order)
  | fuel + 1, (u, false) :: rest, visited, order =>
    if visited.getD u true then
      kosarajuDfs1 n adj fuel rest visited order
    else
      let visited' := visited.setIfInBounds u true
      let stack' := pushUnvisitedFrames n visited' (adj.getD u []) ((u, true) :: rest)
      kosarajuDfs1 n adj fuel stack' visited' order

private def kosarajuOrderAux (n fuel : Nat) (adj : Array (List Nat)) :
    Nat → Array Bool → List Nat → List Nat
  | 0, _, order => order
  | rem + 1, visited, order =>
    let start := n - (rem + 1)
    if visited.getD start true then
      kosarajuOrderAux n fuel adj rem visited order
    else
      let (visited', order') := kosarajuDfs1 n adj fuel [(start, false)] visited order
      kosarajuOrderAux n fuel adj rem visited' order'

private def pushUnvisitedNodes (n : Nat) (nbrs : List Nat)
    (visited : Array Bool) (stack : List Nat) : Array Bool × List Nat :=
  nbrs.foldl (fun (vis, st) v =>
    if v < n && !vis.getD v true then
      (vis.setIfInBounds v true, v :: st)
    else (vis, st)) (visited, stack)

private def kosarajuDfs2 (n : Nat) (rev : Array (List Nat)) :
    Nat → List Nat → Array Bool → List Nat → Array Bool × List Nat
  | 0, _, visited, comp => (visited, comp)
  | _, [], visited, comp => (visited, comp)
  | fuel + 1, u :: rest, visited, comp =>
    let (visited', stack') := pushUnvisitedNodes n (rev.getD u []) visited rest
    kosarajuDfs2 n rev fuel stack' visited' (u :: comp)

private def kosarajuCollect (n fuel : Nat) (rev : Array (List Nat)) :
    List Nat → Array Bool → List (Array Nat) → List (Array Nat)
  | [], _, acc => acc.reverse
  | root :: rest, visited, acc =>
    if visited.getD root true then
      kosarajuCollect n fuel rev rest visited acc
    else
      let visited0 := visited.setIfInBounds root true
      let (visited', comp) := kosarajuDfs2 n rev fuel [root] visited0 []
      let acc' := if comp.length ≥ 2 then comp.reverse.toArray :: acc else acc
      kosarajuCollect n fuel rev rest visited' acc'

public def findMutualRecursionSCCsIdx (n : Nat) (adj : Array (List Nat)) :
    Array (Array Nat) :=
  let fuel := 2 * n + countIdxEdges adj + 2
  let revFinishOrder := kosarajuOrderAux n fuel adj n (Array.replicate n false) []
  let rev := reverseIdxGraph n adj
  (kosarajuCollect n fuel rev revFinishOrder (Array.replicate n false) []).toArray

public def findMutualRecursionSCCs (nodes : Array Name) (adj : NameMap (List Name)) :
    Array (Array Name) := Id.run do
  let mut indexOf : NameMap Nat := {}
  for i in [:nodes.size] do
    if let some u := nodes[i]? then
      indexOf := indexOf.insert u i
  let mut idxAdj : Array (List Nat) := Array.replicate nodes.size []
  for i in [:nodes.size] do
    if let some u := nodes[i]? then
      let nbrs := ((adj.find? u).getD []).filterMap indexOf.find?
      idxAdj := idxAdj.setIfInBounds i nbrs
  let sccs := findMutualRecursionSCCsIdx nodes.size idxAdj
  return sccs.map fun comp => comp.filterMap fun i => nodes[i]?

private def appendNameLocal (base : Name) : Name → Name
  | .anonymous => base
  | .str parent seg => .str (appendNameLocal base parent) seg
  | .num parent n => .num (appendNameLocal base parent) n

public def mkPrivName (owner logical : Name) : Name :=
  appendNameLocal (.num (appendNameLocal `_private owner) 0) logical

public def reviewedMutualRecursionSCCs : ExecPackageBucket → List (List Name)
  | .contractsExec => [
      [
        mkPrivName `AcornContracts.Json `Acorn.Json.value,
        mkPrivName `AcornContracts.Json `Acorn.Json.fields,
        mkPrivName `AcornContracts.Json `Acorn.Json.elements
      ]
    ]
  | .baselineExec => [
      [
        `Acorn.Host.Viewer.TelemetryShape.emit,
        `List.mapTR.loop._at_.Acorn.Host.Viewer.TelemetryShape.emit.spec_0
      ],
      [
        `Acorn.Host.Viewer.Html.Node.renderChars,
        `Acorn.Host.Viewer.Html.renderNodesChars
      ]
    ]
  | _ => []

public def sameNameSet (a b : List Name) : Bool :=
  a.length == b.length &&
    a.all (fun x => b.any (AcornArtifacts.nameEq x ·)) &&
    b.all (fun y => a.any (AcornArtifacts.nameEq y ·))

public def isReviewedMutualSCC (bucket : ExecPackageBucket) (scc : Array Name) : Bool :=
  let members := scc.toList
  (reviewedMutualRecursionSCCs bucket).any (sameNameSet members ·)

public structure PackageBudget where
  maxFnIrOps : Nat
  maxFnHeapObjects : Nat
  maxFnHeapBytes : Nat
  maxFnClosureAllocs : Nat
  maxFnIndirectCalls : Nat
  maxFnBoxAllocs : Nat
  maxTotalIrOps : Nat
  maxTotalHeapObjects : Nat
  maxTotalHeapBytes : Nat
  deriving BEq, Repr

public def packageBudgetFor (bucket : ExecPackageBucket) (hostApps : Bool) : PackageBudget :=
  match bucket with
  | .contractsExec =>
    { maxFnIrOps := 256
      maxFnHeapObjects := 32
      maxFnHeapBytes := 1024
      maxFnClosureAllocs := 8
      maxFnIndirectCalls := 8
      maxFnBoxAllocs := 8
      maxTotalIrOps := 24000
      maxTotalHeapObjects := 1400
      maxTotalHeapBytes := 32768 }
  | .worldsExec =>
    { maxFnIrOps := 400
      maxFnHeapObjects := 24
      maxFnHeapBytes := 1024
      maxFnClosureAllocs := 8
      maxFnIndirectCalls := 8
      maxFnBoxAllocs := 8
      maxTotalIrOps := 24000
      maxTotalHeapObjects := 1200
      maxTotalHeapBytes := 28672 }
  | .primitivesExec =>
    { maxFnIrOps := 288
      maxFnHeapObjects := 24
      maxFnHeapBytes := 1024
      maxFnClosureAllocs := 12
      maxFnIndirectCalls := 8
      maxFnBoxAllocs := 8
      maxTotalIrOps := 40000
      maxTotalHeapObjects := 1600
      maxTotalHeapBytes := 45056 }
  | .candidateExec =>
    { maxFnIrOps := 1024
      maxFnHeapObjects := 64
      maxFnHeapBytes := 2048
      maxFnClosureAllocs := 8
      maxFnIndirectCalls := 12
      maxFnBoxAllocs := 16
      maxTotalIrOps := 48000
      maxTotalHeapObjects := 2400
      maxTotalHeapBytes := 65536 }
  | .baselineExec =>
    if hostApps then
      { maxFnIrOps := 8192
        maxFnHeapObjects := 2048
        maxFnHeapBytes := 65536
        maxFnClosureAllocs := 64
        maxFnIndirectCalls := 64
        maxFnBoxAllocs := 64
        maxTotalIrOps := 250000
        maxTotalHeapObjects := 16000
        maxTotalHeapBytes := 524288 }
    else
      { maxFnIrOps := 600
        maxFnHeapObjects := 128
        maxFnHeapBytes := 4096
        maxFnClosureAllocs := 16
        maxFnIndirectCalls := 12
        maxFnBoxAllocs := 16
        maxTotalIrOps := 72000
        maxTotalHeapObjects := 4096
        maxTotalHeapBytes := 114688 }

public inductive CodecRootKind where
  | transitive
  | boundedLoop (requireTailCall : Bool)
  | boundaryEntry
  deriving BEq, Repr

public structure CodecBudgetSpec where
  maxIrOps : Nat
  maxHeapObjects : Nat
  maxHeapBytes : Nat
  maxClosureAllocs : Nat
  maxIndirectCalls : Nat
  maxBoxAllocs : Nat
  deriving BEq, Repr

public structure CodecRootSpec where
  owner : Name
  subject : SubjectRef
  kind : CodecRootKind
  budget : CodecBudgetSpec
  deriving BEq, Repr

public def codecRoots : Array CodecRootSpec := #[
  ⟨`AcornContracts.Codec, .logical `Acorn.Checkpoint.encodeNat, .boundedLoop false,
    ⟨32, 2, 64, 0, 0, 0⟩⟩,
  ⟨`AcornContracts.Codec, .logical `Acorn.Checkpoint.decodeNat, .boundedLoop false,
    ⟨64, 4, 96, 0, 1, 0⟩⟩,
  ⟨`AcornContracts.Codec, .logical `Acorn.Checkpoint.decodeListInto, .boundedLoop true,
    ⟨64, 5, 160, 0, 1, 0⟩⟩,
  ⟨`AcornContracts.Codec, .logical `Acorn.Checkpoint.decodeList, .transitive,
    ⟨16, 1, 32, 0, 0, 0⟩⟩,
  ⟨`AcornContracts.Codec, .logical `Acorn.Checkpoint.Codec.pair, .transitive,
    ⟨24, 4, 144, 2, 0, 0⟩⟩,
  ⟨`AcornContracts.Codec, .logical `Acorn.Checkpoint.Codec.iso, .transitive,
    ⟨24, 4, 144, 2, 0, 0⟩⟩,
  ⟨`AcornContracts.Codec, .logical `Acorn.Checkpoint.Codec.refine, .transitive,
    ⟨24, 4, 144, 2, 0, 0⟩⟩,
  ⟨`AcornContracts.Codec, .logical `Acorn.Checkpoint.wordCodec, .transitive,
    ⟨24, 4, 144, 2, 0, 0⟩⟩,
  ⟨`AcornContracts.Codec, .logical `Acorn.Checkpoint.vectorCodec, .transitive,
    ⟨24, 4, 144, 2, 0, 0⟩⟩,
  ⟨`AcornContracts.Format, .logical `Acorn.Checkpoint.Format.decodeInto, .boundedLoop true,
    ⟨64, 5, 160, 0, 1, 0⟩⟩,
  ⟨`AcornContracts.Format, .logical `Acorn.Checkpoint.Format.encodeNaturalInto, .boundedLoop true,
    ⟨48, 3, 96, 0, 0, 0⟩⟩,
  ⟨`AcornContracts.Format, .logical `Acorn.Checkpoint.Format.encodeNatural, .transitive,
    ⟨16, 1, 32, 0, 0, 0⟩⟩,
  ⟨`AcornContracts.Format, .logical `Acorn.Checkpoint.Format.decodeNaturalInto, .boundedLoop true,
    ⟨64, 4, 128, 0, 0, 0⟩⟩,
  ⟨`AcornContracts.Format, .logical `Acorn.Checkpoint.Format.decodeNatural, .transitive,
    ⟨16, 1, 32, 0, 0, 0⟩⟩,
  ⟨`AcornContracts.Format, .logical `Acorn.Checkpoint.Format.decodeNaturalBoundedInto,
    .boundedLoop true, ⟨80, 4, 128, 0, 0, 0⟩⟩,
  ⟨`AcornContracts.Format, .logical `Acorn.Checkpoint.Format.decodeNaturalBounded, .transitive,
    ⟨16, 1, 32, 0, 0, 0⟩⟩,
  ⟨`AcornContracts.Format, .logical `Acorn.Checkpoint.Format.naturalBounded, .transitive,
    ⟨32, 4, 144, 2, 0, 0⟩⟩,
  ⟨`AcornContracts.Format, .logical `Acorn.Checkpoint.Format.pair, .transitive,
    ⟨24, 4, 144, 2, 0, 0⟩⟩,
  ⟨`AcornContracts.Format, .logical `Acorn.Checkpoint.Format.filterMap, .transitive,
    ⟨24, 4, 144, 2, 0, 0⟩⟩,
  ⟨`AcornContracts.Format, .logical `Acorn.Checkpoint.Format.option, .transitive,
    ⟨24, 4, 144, 2, 0, 0⟩⟩,
  ⟨`AcornContracts.Format, .logical `Acorn.Checkpoint.Format.sum, .transitive,
    ⟨24, 4, 144, 2, 0, 0⟩⟩,
  ⟨`AcornContracts.Format, .logical `Acorn.Checkpoint.Format.vector, .transitive,
    ⟨24, 4, 144, 2, 0, 0⟩⟩,
  ⟨`AcornContracts.Format, .logical `Acorn.Checkpoint.Format.list, .transitive,
    ⟨24, 4, 144, 2, 0, 0⟩⟩,
  ⟨`AcornContracts.Format, .logical `Acorn.Checkpoint.Format.boundedList, .transitive,
    ⟨32, 10, 320, 6, 0, 0⟩⟩,
  ⟨`AcornContracts.Envelope, .logical `Acorn.Checkpoint.decodeEnvelopeHeader, .transitive,
    ⟨192, 28, 768, 12, 4, 0⟩⟩,
  ⟨`AcornContracts.Envelope, .logical `Acorn.Checkpoint.decodeEnvelopeBytes, .transitive,
    ⟨256, 36, 896, 16, 5, 0⟩⟩,
  ⟨`AcornContracts.Envelope, .logical `Acorn.Checkpoint.decodeEnvelopePayloadExact, .transitive,
    ⟨64, 4, 128, 0, 1, 0⟩⟩,
  ⟨`AcornContracts.Envelope, .logical `Acorn.Checkpoint.encodeEnvelope, .transitive,
    ⟨192, 24, 768, 8, 2, 0⟩⟩,
  ⟨`AcornContracts.Envelope, .logical `Acorn.Checkpoint.decodeEnvelopeExact, .transitive,
    ⟨400, 48, 1536, 16, 6, 0⟩⟩,
  ⟨`AcornContracts.Poly, .logical `Acorn.Poly.findLegalFrom, .boundedLoop true,
    ⟨48, 2, 64, 0, 0, 0⟩⟩,
  ⟨`AcornContracts.Poly, .logical `Acorn.Poly.ActionMask.admit, .transitive,
    ⟨40, 3, 96, 0, 0, 0⟩⟩,
  ⟨`AcornContracts.Poly, .logical `Acorn.Poly.ActionMask.firstLegal, .transitive,
    ⟨40, 2, 64, 0, 0, 0⟩⟩,
  ⟨`AcornContracts.Wire.Codec, .exact `List.beq._at_.Acorn.Wire.decodeFrameHeader.spec_0,
    .boundedLoop true, ⟨32, 0, 0, 0, 0, 0⟩⟩,
  ⟨`AcornContracts.Wire.Codec, .logical `Acorn.Wire.encodeFrameBytes, .transitive,
    ⟨80, 14, 384, 6, 2, 0⟩⟩,
  ⟨`AcornContracts.Wire.Codec, .logical `Acorn.Wire.decodeFrameHeader, .transitive,
    ⟨160, 16, 512, 8, 2, 0⟩⟩,
  ⟨`AcornContracts.Wire.Codec, .logical `Acorn.Wire.decodeFrameBytes, .transitive,
    ⟨240, 24, 768, 12, 3, 0⟩⟩,
  ⟨`AcornContracts.Wire.Codec, .logical `Acorn.Wire.decodePayloadExact, .transitive,
    ⟨64, 4, 128, 0, 1, 0⟩⟩,
  ⟨`AcornContracts.Wire.Codec, .logical `Acorn.Wire.decodeFramedExact, .transitive,
    ⟨320, 32, 1024, 16, 4, 0⟩⟩,
  ⟨`AcornContracts.Wire.Codec, .logical `Acorn.Wire.encodeFramedHostMessage, .transitive,
    ⟨240, 32, 1024, 24, 4, 0⟩⟩,
  ⟨`AcornContracts.Wire.Codec, .logical `Acorn.Wire.decodeFramedHostMessage, .transitive,
    ⟨400, 48, 1536, 24, 6, 0⟩⟩,
  ⟨`AcornContracts.Wire.Codec, .logical `Acorn.Wire.encodeFramedAgentMessage, .transitive,
    ⟨240, 32, 1024, 24, 4, 0⟩⟩,
  ⟨`AcornContracts.Wire.Codec, .logical `Acorn.Wire.decodeFramedAgentMessage, .transitive,
    ⟨400, 48, 1536, 24, 6, 0⟩⟩,
  ⟨`AcornContracts.Wire.Codec, .logical `Acorn.Wire.sessionClosePayload, .transitive,
    ⟨200, 40, 1152, 24, 2, 1⟩⟩,
  ⟨`AcornContracts.Wire.Session, .logical `Acorn.Wire.Session.step, .boundaryEntry,
    ⟨200, 16, 512, 0, 3, 2⟩⟩,
  ⟨`AcornContracts.Wire.Session, .logical `Acorn.Wire.Session.handlePayload, .boundaryEntry,
    ⟨160, 12, 384, 4, 4, 0⟩⟩,
  ⟨`AcornContracts.Wire.Session, .logical `Acorn.Wire.Session.openPayload, .boundaryEntry,
    ⟨240, 16, 512, 4, 4, 0⟩⟩,
  ⟨`Acorn.Host.Checkpoint.Frame, .logical `Acorn.Checkpoint.encode, .boundaryEntry,
    ⟨80, 6, 192, 0, 2, 1⟩⟩,
  ⟨`Acorn.Host.Checkpoint.Frame, .logical `Acorn.Checkpoint.decode, .boundaryEntry,
    ⟨160, 10, 320, 0, 3, 1⟩⟩,
  ⟨`Acorn.Host.Wire.Transport, .logical `Acorn.Host.Wire.Transport.baselineInit, .boundaryEntry,
    ⟨80, 6, 192, 0, 0, 1⟩⟩,
  ⟨`Acorn.Host.Wire.Transport, .logical `Acorn.Host.Wire.Transport.baselineStep, .boundaryEntry,
    ⟨120, 8, 256, 0, 0, 1⟩⟩,
  ⟨`Acorn.Host.Wire.Transport, .logical `Acorn.Host.Wire.Transport.runWithStreams, .boundaryEntry,
    ⟨320, 24, 768, 4, 6, 2⟩⟩
]

private def isTrackedLoopDecl (fn : Name) : Bool :=
  let base := stripTrailingStr "_redArg" fn
  [
    `Acorn.Checkpoint.encodeNat,
    `Acorn.Checkpoint.decodeNat,
    `Acorn.Checkpoint.decodeListInto,
    `Acorn.Checkpoint.Format.decodeInto,
    `Acorn.Checkpoint.Format.encodeNaturalInto,
    `Acorn.Checkpoint.Format.decodeNaturalInto,
    `Acorn.Checkpoint.Format.decodeNaturalBoundedInto,
    `Acorn.Poly.findLegalFrom,
    `List.beq._at_.Acorn.Wire.decodeFrameHeader.spec_0
  ].any (AcornArtifacts.nameEq · base)

private def isIntraCodecExpandable (env : Environment) (admittedSet : NameSet) (fn : Name) : Bool :=
  if isTrackedLoopDecl fn then false
  else
    match env.getModuleIdxFor? fn with
    | none => false
    | some idx =>
      match env.header.moduleNames[idx.toNat]? with
      | none => false
      | some mod =>
        admittedSet.contains mod &&
          (AcornArtifacts.nameIsPrefixOf `AcornContracts mod)

private def extractTransitiveCodecAux (env : Environment) (admittedSet : NameSet) :
    Nat → List Name → Name → Except String IRMetrics
  | 0, _, fn => .error (formatName fn ++ ": transitive codec IR extraction depth exceeded")
  | fuel + 1, stack, fn => do
    if stack.any (AcornArtifacts.nameEq · fn) then
      throw (formatName fn ++ ": unexpected recursion cycle inside transitive codec root")
    let some decl := Lean.IR.findEnvDecl env fn
      | throw (formatName fn ++ ": missing compiler IR declaration")
    let .fdecl name _ _ body _ := decl
      | throw (formatName fn ++ ": extern declaration inside transitive codec root")
    let localM ← extractFnMetrics name body
    if localM.selfTailCalls > 0 || localM.selfNonTailCalls > 0 then
      throw (formatName name ++ ": unreviewed self-recursion inside acyclic codec root")
    let callees := collectDirectCalls body
    let mut total := localM
    for callee in callees do
      if isIntraCodecExpandable env admittedSet callee then
        if (Lean.IR.findEnvDecl env callee).isSome then
          let sub ← extractTransitiveCodecAux env admittedSet fuel (name :: stack) callee
          total := IRMetrics.seq total sub
    return total

public def checkBudget (label : String) (m : IRMetrics) (b : CodecBudgetSpec) :
    Except String Unit := do
  let actual := "(ops=" ++ formatNat m.irOps ++ ", objs=" ++ formatNat m.heapObjects ++
    ", bytes=" ++ formatNat m.heapBytes ++ ", closures=" ++ formatNat m.closureAllocs ++
    ", apply=" ++ formatNat m.indirectCalls ++ ", box=" ++ formatNat m.boxAllocs ++ ")"
  unless m.irOps ≤ b.maxIrOps do
    throw (label ++ ": IR ops " ++ formatNat m.irOps ++ " exceeds budget " ++
      formatNat b.maxIrOps ++ " " ++ actual)
  unless m.heapObjects ≤ b.maxHeapObjects do
    throw (label ++ ": IR heap objects " ++ formatNat m.heapObjects ++
      " exceeds budget " ++ formatNat b.maxHeapObjects ++ " " ++ actual)
  unless m.heapBytes ≤ b.maxHeapBytes do
    throw (label ++ ": IR heap bytes " ++ formatNat m.heapBytes ++
      " exceeds budget " ++ formatNat b.maxHeapBytes ++ " " ++ actual)
  unless m.closureAllocs ≤ b.maxClosureAllocs do
    throw (label ++ ": IR closure allocations " ++ formatNat m.closureAllocs ++
      " exceeds budget " ++ formatNat b.maxClosureAllocs ++ " " ++ actual)
  unless m.indirectCalls ≤ b.maxIndirectCalls do
    throw (label ++ ": IR indirect calls " ++ formatNat m.indirectCalls ++
      " exceeds budget " ++ formatNat b.maxIndirectCalls ++ " " ++ actual)
  unless m.boxAllocs ≤ b.maxBoxAllocs do
    throw (label ++ ": IR heap box allocations " ++ formatNat m.boxAllocs ++
      " exceeds budget " ++ formatNat b.maxBoxAllocs ++ " " ++ actual)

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

private def auditCostedClosedSubset (env : Environment)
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

private def readVerifiedC (irCPaths : NameMap System.FilePath) (mod : Name) : IO String := do
  let some path := irCPaths.find? mod
    | throw (IO.userError s!"runtime resource: missing verified C artifact for {mod}")
  let entryMeta ← path.symlinkMetadata
  unless entryMeta.type == .file do
    throw (IO.userError s!"runtime resource: non-regular C artifact for {mod}: {path}")
  IO.FS.readFile path

public structure BucketStats where
  modules : Nat := 0
  decls : Nat := 0
  maxFnIrOps : Nat := 0
  maxFnHeapObjects : Nat := 0
  maxFnHeapBytes : Nat := 0
  maxFnClosureAllocs : Nat := 0
  maxFnIndirectCalls : Nat := 0
  maxFnBoxAllocs : Nat := 0
  totalIrOps : Nat := 0
  totalHeapObjects : Nat := 0
  totalHeapBytes : Nat := 0
  selfLoops : Nat := 0
  nodes : Array Name := #[]
  adj : NameMap (List Name) := {}

private def updateBucketStats (st : BucketStats) (name : Name) (m : IRMetrics)
    (callees : List Name) (trackGraph : Bool := true) : BucketStats where
  modules := st.modules
  decls := st.decls + 1
  maxFnIrOps := max st.maxFnIrOps m.irOps
  maxFnHeapObjects := max st.maxFnHeapObjects m.heapObjects
  maxFnHeapBytes := max st.maxFnHeapBytes m.heapBytes
  maxFnClosureAllocs := max st.maxFnClosureAllocs m.closureAllocs
  maxFnIndirectCalls := max st.maxFnIndirectCalls m.indirectCalls
  maxFnBoxAllocs := max st.maxFnBoxAllocs m.boxAllocs
  totalIrOps := st.totalIrOps + m.irOps
  totalHeapObjects := st.totalHeapObjects + m.heapObjects
  totalHeapBytes := st.totalHeapBytes + m.heapBytes
  selfLoops := st.selfLoops + (if m.selfTailCalls + m.selfNonTailCalls > 0 then 1 else 0)
  nodes := if trackGraph then st.nodes.push name else st.nodes
  adj := if trackGraph then st.adj.insert name callees else st.adj

private def checkBucketBudget (bucket : ExecPackageBucket) (st : BucketStats)
    (b : PackageBudget) : Except String Unit := do
  let lbl := bucket.label
  unless st.maxFnIrOps ≤ b.maxFnIrOps do
    throw (lbl ++ ": max function IR ops " ++ formatNat st.maxFnIrOps ++
      " exceeds budget " ++ formatNat b.maxFnIrOps)
  unless st.maxFnHeapObjects ≤ b.maxFnHeapObjects do
    throw (lbl ++ ": max function heap objects " ++ formatNat st.maxFnHeapObjects ++
      " exceeds budget " ++ formatNat b.maxFnHeapObjects)
  unless st.maxFnHeapBytes ≤ b.maxFnHeapBytes do
    throw (lbl ++ ": max function heap bytes " ++ formatNat st.maxFnHeapBytes ++
      " exceeds budget " ++ formatNat b.maxFnHeapBytes)
  unless st.maxFnClosureAllocs ≤ b.maxFnClosureAllocs do
    throw (lbl ++ ": max function closure allocations " ++ formatNat st.maxFnClosureAllocs ++
      " exceeds budget " ++ formatNat b.maxFnClosureAllocs)
  unless st.maxFnIndirectCalls ≤ b.maxFnIndirectCalls do
    throw (lbl ++ ": max function indirect calls " ++ formatNat st.maxFnIndirectCalls ++
      " exceeds budget " ++ formatNat b.maxFnIndirectCalls)
  unless st.maxFnBoxAllocs ≤ b.maxFnBoxAllocs do
    throw (lbl ++ ": max function heap-box allocations " ++ formatNat st.maxFnBoxAllocs ++
      " exceeds budget " ++ formatNat b.maxFnBoxAllocs)
  unless st.totalIrOps ≤ b.maxTotalIrOps do
    throw (lbl ++ ": total package IR ops " ++ formatNat st.totalIrOps ++
      " exceeds budget " ++ formatNat b.maxTotalIrOps)
  unless st.totalHeapObjects ≤ b.maxTotalHeapObjects do
    throw (lbl ++ ": total package heap objects " ++ formatNat st.totalHeapObjects ++
      " exceeds budget " ++ formatNat b.maxTotalHeapObjects)
  unless st.totalHeapBytes ≤ b.maxTotalHeapBytes do
    throw (lbl ++ ": total package heap bytes " ++ formatNat st.totalHeapBytes ++
      " exceeds budget " ++ formatNat b.maxTotalHeapBytes)

private def checkMutualSCCs (bucket : ExecPackageBucket) (nodes : Array Name)
    (adj : NameMap (List Name)) : IO Nat := do
  let nodeSet : NameSet := nodes.foldl (fun s n => s.insert n) {}
  let mut filteredAdj : NameMap (List Name) := {}
  for u in nodes do
    let inPkg := ((adj.find? u).getD []).filter nodeSet.contains
    filteredAdj := filteredAdj.insert u inPkg
  let mutualSCCs := findMutualRecursionSCCs nodes filteredAdj
  let unreviewedSCCs := mutualSCCs.filter fun scc => !isReviewedMutualSCC bucket scc
  unless unreviewedSCCs.isEmpty do
    let rendered := unreviewedSCCs.toList.map fun scc =>
      "[" ++ String.intercalate ", " (scc.toList.map formatName) ++ "]"
    let msg := s!"runtime resource: unreviewed mutual recursion cycle(s) in {bucket.label}: " ++
      String.intercalate "; " rendered
    throw (IO.userError msg)
  return mutualSCCs.size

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

private def mergeBucketStats (dst src : BucketStats) : BucketStats where
  modules := dst.modules + src.modules
  decls := dst.decls + src.decls
  maxFnIrOps := max dst.maxFnIrOps src.maxFnIrOps
  maxFnHeapObjects := max dst.maxFnHeapObjects src.maxFnHeapObjects
  maxFnHeapBytes := max dst.maxFnHeapBytes src.maxFnHeapBytes
  maxFnClosureAllocs := max dst.maxFnClosureAllocs src.maxFnClosureAllocs
  maxFnIndirectCalls := max dst.maxFnIndirectCalls src.maxFnIndirectCalls
  maxFnBoxAllocs := max dst.maxFnBoxAllocs src.maxFnBoxAllocs
  totalIrOps := dst.totalIrOps + src.totalIrOps
  totalHeapObjects := dst.totalHeapObjects + src.totalHeapObjects
  totalHeapBytes := dst.totalHeapBytes + src.totalHeapBytes
  selfLoops := dst.selfLoops + src.selfLoops
  nodes := dst.nodes ++ src.nodes
  adj := src.adj.foldl (fun acc k v => acc.insert k v) dst.adj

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

private def syntheticBranchHeapBody : FnBody :=
  .case `Bool ⟨0⟩ .uint8 #[
    .ctor ⟨`Bool.false, 0, 0, 0, 0⟩
      (.vdecl ⟨1⟩ .object (.ctor ⟨`List.cons, 1, 2, 0, 0⟩ #[.var ⟨0⟩, .var ⟨0⟩]) (.ret (.var ⟨1⟩))),
    .ctor ⟨`Bool.true, 1, 0, 0, 0⟩
      (.vdecl ⟨2⟩ .object (.pap `Acorn.cb #[.var ⟨0⟩, .var ⟨0⟩])
        (.vdecl ⟨3⟩ .object (.ap ⟨2⟩ #[.var ⟨0⟩]) (.ret (.var ⟨3⟩))))
  ]

private def syntheticCyclicJoinBody : FnBody :=
  .jmp ⟨0⟩ #[]

private theorem selfCheck_heap_sizing_and_metrics :
    ctorHeapBytes ⟨`Bool.true, 1, 0, 0, 0⟩ = 0 ∧
    ctorHeapBytes ⟨`List.cons, 1, 2, 0, 0⟩ = 24 ∧
    closureHeapBytes 2 = 40 ∧
    boxHeapBytes .uint8 = 0 ∧
    boxHeapBytes .uint32 = 0 ∧
    boxHeapBytes .float32 = 12 ∧
    boxHeapBytes .uint64 = 16 ∧
    boxHeapBytes .float = 16 ∧
    (extractFnMetrics `Test.branch syntheticBranchHeapBody).toOption =
      some ⟨4, 0, 1, 1, 1, 0, 0, 0, 1, 40, 0, 1, 0, 0⟩ ∧
    (extractFnMetrics `Test.badJoin syntheticCyclicJoinBody).isOk = false := by
  decide

set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
private theorem selfCheck_c_correspondence_and_runtime_policy :
    let irStatic := extractStaticCounts syntheticBranchHeapBody
    let cGood := "lean_alloc_ctor(1, 2, 0); lean_alloc_closure((void*)f, 3, 2); lean_apply_1(x, y);"
    let cExtraCtor := cGood ++ " lean_alloc_ctor(0, 1, 0);"
    let cExtraBox := cGood ++ " lean_box_uint64(x);"
    (checkCEmitCorrespondence "f" irStatic (countCEmit cGood)).isOk = true ∧
    (checkCEmitCorrespondence "f" irStatic (countCEmit cExtraCtor)).isOk = false ∧
    (checkCEmitCorrespondence "f" irStatic (countCEmit cExtraBox)).isOk = false ∧
    (checkModuleCRuntime .contractsExec `AcornContracts.Codec
      "lean_alloc_ctor(0, 2, 0); lean_uint32_of_nat(x);").isOk = true ∧
    (checkModuleCRuntime .contractsExec `AcornContracts.Codec
      "lean_get_stdout();").isOk = false ∧
    (checkModuleCRuntime .contractsExec `AcornContracts.Codec
      "lean_panic_fn(a, b);").isOk = false ∧
    (checkModuleCRuntime .baselineExec `Acorn.SwiftTd
      "lean_dbg_trace(a, b);").isOk = false ∧
    (checkModuleCRuntime .baselineExec `Acorn.SwiftTd
      "lean_io_as_task(a, b);").isOk = false ∧
    (checkModuleCRuntime .baselineExec `Acorn.Host.Control
      "lean_io_as_task(a, b);").isOk = true ∧
    (checkModuleCRuntime .candidateExec `AcornCandidate.Sneaky
      "lean_task_spawn(a, b);").isOk = false ∧
    (checkModuleCRuntime .candidateExec `Entry.Candidate.V2
      "lean_get_stdout();").isOk = false ∧
    (checkModuleCRuntime .candidateExec `Entry.Candidate.V2
      "lean_run_main(a, b);").isOk = false := by
  decide

private theorem selfCheck_static_const_c_correspondence :
    let scCtor := indexCStaticConsts
      "static const lean_ctor_object f_value = {.m_rc = 0};\n"
    let scClos := indexCStaticConsts
      "static const lean_closure_object g_value = {.m_rc = 0};\n"
    let scNested := indexCStaticConsts
      ("static const lean_ctor_object n_value_aux_0 = {.m_rc = 0};\n" ++
        "static const lean_ctor_object n_value = {.m_rc = 0};\n")
    (checkMissingCFunctionEmit "_init_f" "f" true { ctorAllocs := 1 } false scCtor).toOption =
      some true ∧
    (checkMissingCFunctionEmit "_init_f" "f" true { heapBoxAllocs := 1 } false scCtor).toOption =
      some true ∧
    (checkMissingCFunctionEmit "_init_g" "g" true { closureAllocs := 1 } false scClos).toOption =
      some true ∧
    (checkMissingCFunctionEmit "_init_n" "n" true { ctorAllocs := 2 } false scNested).toOption =
      some true ∧
    (checkMissingCFunctionEmit "_init_n" "n" true { ctorAllocs := 1 } false scNested).isOk =
      false ∧
    (checkMissingCFunctionEmit "_init_m" "m" true { ctorAllocs := 1 } false scCtor).isOk =
      false ∧
    (checkMissingCFunctionEmit "_init_m" "m" true { closureAllocs := 1 } false scCtor).isOk =
      false ∧
    (checkMissingCFunctionEmit "_init_m" "m" true { heapBoxAllocs := 1 } false scCtor).isOk =
      false ∧
    (checkMissingCFunctionEmit "_init_f" "f" true { reuseAllocs := 1 } false scCtor).isOk =
      false ∧
    (checkMissingCFunctionEmit "_init_f" "f" true { indirectCalls := 1 } false scCtor).isOk =
      false ∧
    (checkMissingCFunctionEmit "f" "f" false { ctorAllocs := 1 } false scCtor).isOk = false ∧
    (checkMissingCFunctionEmit "_init_f" "f" true { ctorAllocs := 1 } true scCtor).isOk =
      false := by
  decide

private def syntheticCostedLookup (n : Name) : Option Lean.Expr :=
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
  decide

private theorem isPureCRuntimeModule_primitives (mod : Name) :
    isPureCRuntimeModule .primitivesExec mod = true :=
  rfl

private theorem moduleTier?_primitives_pkg (mod : Name)
    (hNotTooling : AcornModuleInventory.isToolingModule mod = false) :
    AcornModuleInventory.moduleTier? (some `«acorn-primitives») mod = some .primitivesExec := by
  simp [AcornModuleInventory.moduleTier?, hNotTooling,
    AcornModuleInventory.workspacePackageTier?, AcornModuleInventory.nameEq]

private theorem classifyBucket_external_primitives_tier (pkg mod : Name)
    (hNotRoot : AcornArtifacts.nameEq pkg `acorn = false)
    (hTier : AcornModuleInventory.moduleTier? (some pkg) mod = some .primitivesExec) :
    classifyBucket false (some pkg) mod = .ok .primitivesExec := by
  simp [classifyBucket, hNotRoot, hTier, pure, Except.pure, bind, Except.bind]

private theorem classifyBucket_primitives_external (mod : Name)
    (hTier : AcornModuleInventory.moduleTier? (some `«acorn-primitives») mod =
      some .primitivesExec) :
    classifyBucket false (some `«acorn-primitives») mod = .ok .primitivesExec :=
  classifyBucket_external_primitives_tier `«acorn-primitives» mod (by decide) hTier

private theorem classifyBucket_root_rejects_pkg (pkg mod : Name) :
    (classifyBucket true (some pkg) mod).isOk = false := by
  simp [classifyBucket, throw, throwThe, MonadExceptOf.throw, bind, Except.bind,
    Except.isOk, Except.toBool]

private theorem listFoldInsert_contains (xs : List String) (s : Std.HashSet String)
    (tok : String) :
    (xs.foldl (fun acc x => acc.insert x) s).contains tok =
      (s.contains tok || xs.contains tok) := by
  induction xs generalizing s with
  | nil => simp
  | cons x rest ih =>
    rw [List.foldl_cons, ih, Std.HashSet.contains_insert]
    simp only [List.contains_cons, Bool.or_left_comm, Bool.or_assoc]
    rw [BEq.comm]

private theorem globallyForbiddenSet_contains (tok : String) :
    globallyForbiddenSet.contains tok = globallyForbiddenCPrimitives.contains tok := by
  unfold globallyForbiddenSet
  rw [listFoldInsert_contains, Std.HashSet.contains_emptyWithCapacity, Bool.false_or]

private theorem concurrencySet_contains (tok : String) :
    concurrencySet.contains tok = concurrencyCPrimitives.contains tok := by
  unfold concurrencySet
  rw [listFoldInsert_contains, Std.HashSet.contains_emptyWithCapacity, Bool.false_or]

private theorem pureCRuntimeAllowedSet_contains (tok : String) :
    pureCRuntimeAllowedSet.contains tok = pureCRuntimeAllowedList.contains tok := by
  unfold pureCRuntimeAllowedSet
  rw [listFoldInsert_contains, Std.HashSet.contains_emptyWithCapacity, Bool.false_or]

private theorem pureCRuntimeAllowed_fast_eq (tok : String) :
    (pureCRuntimeAllowedSet.contains tok || isApplyToken tok) = pureCRuntimeAllowed tok := by
  unfold pureCRuntimeAllowed
  rw [pureCRuntimeAllowedSet_contains]
  cases isApplyToken tok <;> simp

private theorem checkModuleCRuntimeIndexed_eq (bucket : ExecPackageBucket) (mod : Name)
    (cSource : String) :
    checkModuleCRuntimeIndexed bucket mod cSource = checkModuleCRuntime bucket mod cSource := by
  unfold checkModuleCRuntimeIndexed checkModuleCRuntime
  have hF : globallyForbiddenSet.contains = globallyForbiddenCPrimitives.contains :=
    funext globallyForbiddenSet_contains
  have hC : concurrencySet.contains = concurrencyCPrimitives.contains :=
    funext concurrencySet_contains
  have hP : (fun tok => pureCRuntimeAllowedSet.contains tok || isApplyToken tok) =
      pureCRuntimeAllowed :=
    funext pureCRuntimeAllowed_fast_eq
  rw [hF, hC, hP]

private theorem byteArray_ext {a b : ByteArray} (hSize : a.size = b.size)
    (hGet : ∀ (i : Nat) (ha : i < a.size) (hb : i < b.size), a[i]'ha = b[i]'hb) :
    a = b := by
  cases a with
  | mk da =>
    cases b with
    | mk db =>
      congr 1
      exact Array.ext hSize (fun i h1 h2 => hGet i h1 h2)

private theorem fromUTF8?_some_toByteArray {a : ByteArray} {tok : String}
    (h : String.fromUTF8? a = some tok) : tok.toByteArray = a := by
  unfold String.fromUTF8? at h
  split at h
  · injection h with hEq
    rw [← hEq]
    rfl
  · cases h

private theorem flatMap_ascii_utf8EncodeChar (xs : List UInt8)
    (hAscii : ∀ u ∈ xs, u.toNat < 128) :
    (xs.map fun u => Char.ofNat u.toNat).flatMap String.utf8EncodeChar = xs := by
  induction xs with
  | nil => rfl
  | cons u rest ih =>
    have hu : u.toNat < 128 := hAscii u (List.Mem.head _)
    have hRest := ih (fun v hv => hAscii v (List.Mem.tail _ hv))
    simp only [List.map_cons, List.flatMap_cons, hRest]
    have hVal : (Char.ofNat u.toNat).val.toNat = u.toNat := by
      have hValid : Nat.isValidChar u.toNat := Or.inl (by omega)
      simp only [Char.ofNat, hValid, ↓reduceDIte, Char.ofNatAux]
      rfl
    have hSize : (Char.ofNat u.toNat).utf8Size = 1 := by
      unfold Char.utf8Size
      have hLt : (Char.ofNat u.toNat).val ≤ 0x7f := by
        change (Char.ofNat u.toNat).val.toNat ≤ 0x7f
        omega
      simp [hLt]
    rw [String.utf8EncodeChar_eq_singleton hSize]
    have hByte : (Char.ofNat u.toNat).val.toUInt8 = u := by
      apply UInt8.toNat_inj.mp
      change (Char.ofNat u.toNat).val.toNat % 2 ^ 8 = u.toNat
      omega
    simp [hByte]

private theorem list_toByteArray_loop_eq (xs : List UInt8) (acc : ByteArray) :
    List.toByteArray.loop xs acc = ⟨⟨acc.data.toList ++ xs⟩⟩ := by
  induction xs generalizing acc with
  | nil =>
    cases acc with
    | mk d =>
      cases d
      simp [List.toByteArray.loop]
  | cons b rest ih =>
    simp only [List.toByteArray.loop, ih, ByteArray.push, Array.toList_push, List.append_assoc,
      List.singleton_append]

private theorem ascii_isValidUTF8 (a : ByteArray)
    (hAscii : ∀ (i : Nat) (hi : i < a.size), (a[i]'hi).toNat < 128) :
    a.IsValidUTF8 := by
  refine ByteArray.IsValidUTF8.intro (a.data.toList.map fun u => Char.ofNat u.toNat) ?_
  unfold List.utf8Encode
  rw [flatMap_ascii_utf8EncodeChar]
  · unfold List.toByteArray
    rw [list_toByteArray_loop_eq]
    cases a with
    | mk da =>
      cases da with
      | mk l => rfl
  · intro u hu
    rw [List.mem_iff_getElem] at hu
    rcases hu with ⟨i, hi, rfl⟩
    exact hAscii i hi

private theorem bytesMatchAtAux_eq_true_iff (bs pat : ByteArray) (pos : Nat) :
    ∀ rem k, k + rem = pat.size → (hFit : pos + pat.size ≤ bs.size) →
      (bytesMatchAtAux bs pat pos rem k = true ↔
        ∀ j, k ≤ j → (hj : j < pat.size) → bs[pos + j]'(by omega) = pat[j]'hj)
  | 0, k, hSum, _ => by
    simp only [bytesMatchAtAux, true_iff]
    intro j hLe hj
    omega
  | rem + 1, k, hSum, hFit => by
    have hk : k < pat.size := by omega
    have hp : pos + k < bs.size := by omega
    unfold bytesMatchAtAux
    simp only [hk, hp, ↓reduceDIte]
    by_cases hEq : bs[pos + k] == pat[k]
    · simp only [hEq, ↓reduceIte]
      rw [bytesMatchAtAux_eq_true_iff bs pat pos rem (k + 1) (by omega) hFit]
      have hByte : bs[pos + k] = pat[k] := beq_iff_eq.mp hEq
      constructor
      · intro hRest j hLe hj
        by_cases hjk : j = k
        · subst hjk; exact hByte
        · exact hRest j (by omega) hj
      · intro hAll j hLe hj
        exact hAll j (by omega) hj
    · simp only [hEq, Bool.false_eq_true, ↓reduceIte, false_iff]
      intro hAll
      have hByte := hAll k (Nat.le_refl k) hk
      exact hEq (beq_iff_eq.mpr hByte)

private theorem bytesMatchAtAux_extract (bs pat : ByteArray) (st en : Nat)
    (hEn : en ≤ bs.size) (hPos : 0 < pat.size) (hFit : pat.size ≤ en - st) :
    bytesMatchAtAux (bs.extract st en) pat 0 pat.size 0 = bytesMatchAtAux bs pat st pat.size 0 := by
  have hSz : (bs.extract st en).size = en - st := by
    rw [ByteArray.size_extract, Nat.min_eq_left hEn]
  rw [Bool.eq_iff_iff,
    bytesMatchAtAux_eq_true_iff (bs.extract st en) pat 0 pat.size 0 (by omega) (by omega),
    bytesMatchAtAux_eq_true_iff bs pat st pat.size 0 (by omega) (by omega)]
  constructor <;> intro h j h0 hj
  · have h1 := h j h0 hj
    rw [ByteArray.getElem_extract] at h1
    simpa [Nat.zero_add] using h1
  · rw [ByteArray.getElem_extract]
    simpa [Nat.zero_add] using h j h0 hj

private theorem allAsciiDigitsSliceAux_eq_true_iff (bs : ByteArray) (stop : Nat)
    (hStop : stop ≤ bs.size) :
    ∀ rem start, start + rem = stop →
      (allAsciiDigitsSliceAux bs stop rem start = true ↔
        ∀ j, start ≤ j → (hj : j < stop) →
          '0'.toUInt8 ≤ bs[j]'(Nat.lt_of_lt_of_le hj hStop) ∧
            bs[j]'(Nat.lt_of_lt_of_le hj hStop) ≤ '9'.toUInt8)
  | 0, start, hSum => by
    simp only [allAsciiDigitsSliceAux, true_iff]
    intro j hLe hj; omega
  | rem + 1, start, hSum => by
    have hi : start < stop := by omega
    have hb : start < bs.size := Nat.lt_of_lt_of_le hi hStop
    unfold allAsciiDigitsSliceAux
    simp only [hi, hb, ↓reduceDIte]
    by_cases hDig : ('0'.toUInt8 ≤ bs[start] && bs[start] ≤ '9'.toUInt8) = true
    · simp only [hDig, ↓reduceIte]
      rw [allAsciiDigitsSliceAux_eq_true_iff bs stop hStop rem (start + 1) (by omega)]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hDig
      constructor
      · intro hRest j hLe hj
        by_cases hEq : j = start
        · subst hEq; exact hDig
        · exact hRest j (by omega) hj
      · intro hAll j hLe hj
        exact hAll j (by omega) hj
    · simp only [hDig, Bool.false_eq_true, ↓reduceIte, false_iff]
      intro hAll
      have h0 := hAll start (Nat.le_refl start) hi
      apply hDig
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact h0

private theorem isLeanSliceBytes_eq_hasPrefix_of_some {bs : ByteArray} {st en : Nat}
    {tok : String} (hEn : en ≤ bs.size) (hSome : String.fromUTF8? (bs.extract st en) = some tok) :
    isLeanSliceBytes bs st en = hasPrefix tok "lean_" := by
  have hBytes : tok.toByteArray = bs.extract st en := fromUTF8?_some_toByteArray hSome
  have hSz : tok.toByteArray.size = en - st := by
    rw [hBytes, ByteArray.size_extract, Nat.min_eq_left hEn]
  unfold isLeanSliceBytes hasPrefix bytesMatchAt
  change (decide (en ≤ bs.size) && decide (leanPrefixBytes.size ≤ en - st) &&
      bytesMatchAtAux bs leanPrefixBytes st leanPrefixBytes.size 0) =
    (decide (0 + leanPrefixBytes.size ≤ tok.toByteArray.size) &&
      bytesMatchAtAux tok.toByteArray leanPrefixBytes 0 leanPrefixBytes.size 0)
  rw [hSz, Nat.zero_add, decide_eq_true hEn, Bool.true_and]
  by_cases hFit : leanPrefixBytes.size ≤ en - st
  · simp only [hFit, decide_true, Bool.true_and]
    rw [hBytes, bytesMatchAtAux_extract bs leanPrefixBytes st en hEn (by decide) hFit]
  · simp [hFit]

private theorem bytesEqSlice_eq_extract_eq (bs pat : ByteArray) (st en : Nat)
    (hEn : en ≤ bs.size) (hPos : 0 < pat.size) :
    bytesEqSlice bs pat st en = true ↔ bs.extract st en = pat := by
  have hSz : (bs.extract st en).size = en - st := by
    rw [ByteArray.size_extract, Nat.min_eq_left hEn]
  unfold bytesEqSlice
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, hEn, and_true]
  constructor
  · rintro ⟨hLen, hMatch⟩
    have hAll := (bytesMatchAtAux_eq_true_iff bs pat st pat.size 0 (by omega) (by omega)).mp hMatch
    apply byteArray_ext (by omega)
    intro i ha hb
    rw [ByteArray.getElem_extract]
    exact hAll i (Nat.zero_le i) hb
  · intro hEq
    have hLen : en - st = pat.size := by rw [← hSz, hEq]
    refine ⟨hLen, ?_⟩
    rw [bytesMatchAtAux_eq_true_iff bs pat st pat.size 0 (by omega) (by omega)]
    intro j _ hj
    have hIdx : j < (bs.extract st en).size := by omega
    have hByte : (bs.extract st en)[j]'hIdx = pat[j]'hj := by simp [hEq]
    rw [ByteArray.getElem_extract] at hByte
    exact hByte

private theorem bytesEqSlice_eq_beq (bs : ByteArray) (patStr : String) (st en : Nat)
    (hEn : en ≤ bs.size) (hPos : 0 < patStr.toByteArray.size) :
    bytesEqSlice bs patStr.toByteArray st en = (sliceToString bs st en == patStr) := by
  have hNonEmpty : patStr ≠ "" := by
    intro h0
    subst h0
    exact absurd hPos (by decide)
  rw [Bool.eq_iff_iff, bytesEqSlice_eq_extract_eq bs patStr.toByteArray st en hEn hPos,
    beq_iff_eq]
  unfold sliceToString
  constructor
  · intro hEq
    have hV : (bs.extract st en).IsValidUTF8 := hEq ▸ patStr.isValidUTF8
    unfold String.fromUTF8?
    simp only [hV, ↓reduceDIte, Option.getD_some]
    exact String.toByteArray_inj.mp hEq
  · intro hEq
    cases hOpt : String.fromUTF8? (bs.extract st en) with
    | none =>
      rw [hOpt, Option.getD_none] at hEq
      exact absurd hEq.symm hNonEmpty
    | some tok =>
      rw [hOpt, Option.getD_some] at hEq
      subst hEq
      exact (fromUTF8?_some_toByteArray hOpt).symm

private theorem isApplySliceBytes_extract (bs : ByteArray) (st en : Nat)
    (hEn : en ≤ bs.size) :
    isApplySliceBytes (bs.extract st en) 0 (bs.extract st en).size =
      isApplySliceBytes bs st en := by
  have hSz : (bs.extract st en).size = en - st := by
    rw [ByteArray.size_extract, Nat.min_eq_left hEn]
  have hM : bytesEqSlice (bs.extract st en) leanApplyMBytes 0 (bs.extract st en).size =
      bytesEqSlice bs leanApplyMBytes st en := by
    rw [Bool.eq_iff_iff,
      bytesEqSlice_eq_extract_eq (bs.extract st en) leanApplyMBytes 0 (bs.extract st en).size
        (Nat.le_refl _) (by decide),
      bytesEqSlice_eq_extract_eq bs leanApplyMBytes st en hEn (by decide)]
    have hExt : (bs.extract st en).extract 0 (bs.extract st en).size = bs.extract st en := by
      apply byteArray_ext
      · rw [ByteArray.size_extract, Nat.min_self, Nat.sub_zero]
      · intro i ha hb; rw [ByteArray.getElem_extract]; simp [Nat.zero_add]
    rw [hExt]
  unfold isApplySliceBytes
  rw [hM]
  split
  · rfl
  · simp only [hSz, Nat.sub_zero, Nat.le_refl, decide_true, Bool.true_and, hEn]
    by_cases hLt : leanApplyPrefixBytes.size < en - st
    · simp only [hLt, decide_true, Bool.true_and]
      rw [bytesMatchAtAux_extract bs leanApplyPrefixBytes st en hEn (by decide) (by omega)]
      congr 1
      rw [Bool.eq_iff_iff,
        allAsciiDigitsSliceAux_eq_true_iff (bs.extract st en) (en - st) (by omega)
          (en - st - (0 + leanApplyPrefixBytes.size)) (0 + leanApplyPrefixBytes.size) (by omega),
        allAsciiDigitsSliceAux_eq_true_iff bs en hEn
          (en - (st + leanApplyPrefixBytes.size)) (st + leanApplyPrefixBytes.size) (by omega)]
      constructor
      · intro h j hLo hj
        have hByte := h (j - st) (by omega) (by omega)
        have hIdx : st + (j - st) = j := by omega
        simpa [ByteArray.getElem_extract, hIdx] using hByte
      · intro h j hLo hj
        have hByte := h (st + j) (by omega) (by omega)
        simpa [ByteArray.getElem_extract] using hByte
    · simp [hLt]

private theorem isApplySliceBytes_validUTF8 (bs : ByteArray) (st en : Nat)
    (hEn : en ≤ bs.size) (hApp : isApplySliceBytes bs st en = true) :
    (bs.extract st en).IsValidUTF8 := by
  unfold isApplySliceBytes at hApp
  by_cases hM : bytesEqSlice bs leanApplyMBytes st en = true
  · have hEq : bs.extract st en = "lean_apply_m".toByteArray :=
      (bytesEqSlice_eq_extract_eq bs leanApplyMBytes st en hEn (by decide)).mp hM
    exact hEq ▸ "lean_apply_m".isValidUTF8
  · simp only [hM, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hApp
    rcases hApp with ⟨⟨⟨_, hLt⟩, hPfx⟩, hDigs⟩
    have hPfxAll := (bytesMatchAtAux_eq_true_iff bs leanApplyPrefixBytes st
      leanApplyPrefixBytes.size 0 (by omega) (by omega)).mp hPfx
    have hDigAll := (allAsciiDigitsSliceAux_eq_true_iff bs en hEn
      (en - (st + leanApplyPrefixBytes.size)) (st + leanApplyPrefixBytes.size) (by omega)).mp hDigs
    have hPfxAscii : ∀ (k : Nat) (hk : k < leanApplyPrefixBytes.size),
        (leanApplyPrefixBytes[k]'hk).toNat < 128 := by
      decide
    apply ascii_isValidUTF8
    intro i hi
    have hSz : (bs.extract st en).size = en - st := by
      rw [ByteArray.size_extract, Nat.min_eq_left hEn]
    rw [ByteArray.getElem_extract]
    by_cases hInPfx : i < leanApplyPrefixBytes.size
    · have hByte := hPfxAll i (Nat.zero_le i) hInPfx
      rw [hByte]
      exact hPfxAscii i hInPfx
    · have hD := hDigAll (st + i) (by omega) (by omega)
      have h9 : '9'.toUInt8.toNat < 128 := by decide
      have hLe : (bs[st + i]'(by omega)).toNat ≤ '9'.toUInt8.toNat := hD.2
      omega

private theorem isApplySliceBytes_eq_isApplyToken (bs : ByteArray) (st en : Nat)
    (hEn : en ≤ bs.size) :
    isApplySliceBytes bs st en = isApplyToken (sliceToString bs st en) := by
  rw [Bool.eq_iff_iff]
  unfold isApplyToken sliceToString
  constructor
  · intro hApp
    have hV := isApplySliceBytes_validUTF8 bs st en hEn hApp
    unfold String.fromUTF8?
    simp only [hV, ↓reduceDIte, Option.getD_some]
    change isApplySliceBytes (bs.extract st en) 0 (bs.extract st en).size = true
    rw [isApplySliceBytes_extract bs st en hEn]
    exact hApp
  · intro hTok
    cases hOpt : String.fromUTF8? (bs.extract st en) with
    | none =>
      rw [hOpt, Option.getD_none] at hTok
      exact absurd hTok (by decide)
    | some tok =>
      rw [hOpt, Option.getD_some] at hTok
      have hBytes : tok.toByteArray = bs.extract st en := fromUTF8?_some_toByteArray hOpt
      rw [hBytes, isApplySliceBytes_extract bs st en hEn] at hTok
      exact hTok

private theorem isHeapBoxSliceBytes_eq_isHeapBoxToken (bs : ByteArray) (st en : Nat)
    (hEn : en ≤ bs.size) :
    isHeapBoxSliceBytes bs st en = isHeapBoxToken (sliceToString bs st en) := by
  have hL :
      isHeapBoxSliceBytes bs st en =
        (bytesEqSlice bs "lean_box_uint64".toByteArray st en ||
          (bytesEqSlice bs "lean_box_usize".toByteArray st en ||
            (bytesEqSlice bs "lean_box_float".toByteArray st en ||
              bytesEqSlice bs "lean_box_float32".toByteArray st en))) := by
    simp only [isHeapBoxSliceBytes, heapBoxCPrimitiveBytes, heapBoxCPrimitives,
      List.map_cons, List.map_nil, List.size_toArray, List.length_cons, List.length_nil,
      anyBytesEqSliceAux, Nat.zero_lt_succ, Nat.succ_lt_succ_iff, ↓reduceDIte, Bool.or_false]
    rfl
  have hR :
      isHeapBoxToken (sliceToString bs st en) =
        ((sliceToString bs st en == "lean_box_uint64") ||
          ((sliceToString bs st en == "lean_box_usize") ||
            ((sliceToString bs st en == "lean_box_float") ||
              (sliceToString bs st en == "lean_box_float32")))) := by
    simp only [isHeapBoxToken, heapBoxCPrimitives, List.contains_cons, List.contains_nil,
      Bool.or_false]
  rw [hL, hR,
    bytesEqSlice_eq_beq bs "lean_box_uint64" st en hEn (by decide),
    bytesEqSlice_eq_beq bs "lean_box_usize" st en hEn (by decide),
    bytesEqSlice_eq_beq bs "lean_box_float" st en hEn (by decide),
    bytesEqSlice_eq_beq bs "lean_box_float32" st en hEn (by decide)]

private theorem hasPrefix_lean_of_apply (tok : String) (h : isApplyToken tok = true) :
    hasPrefix tok "lean_" = true := by
  unfold isApplyToken isApplySliceBytes at h
  by_cases hM : bytesEqSlice tok.toByteArray leanApplyMBytes 0 tok.toByteArray.size = true
  · have hEqBytes : tok.toByteArray.extract 0 tok.toByteArray.size = "lean_apply_m".toByteArray :=
      (bytesEqSlice_eq_extract_eq tok.toByteArray leanApplyMBytes 0 tok.toByteArray.size
        (Nat.le_refl _) (by decide)).mp hM
    have hSelf : tok.toByteArray.extract 0 tok.toByteArray.size = tok.toByteArray := by
      apply byteArray_ext
      · rw [ByteArray.size_extract, Nat.min_self, Nat.sub_zero]
      · intro i ha hb; rw [ByteArray.getElem_extract]; simp [Nat.zero_add]
    have hTok : tok = "lean_apply_m" := String.toByteArray_inj.mp (hSelf.symm.trans hEqBytes)
    subst hTok
    decide
  · simp only [hM, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨_, hLt⟩, hPfx⟩, _⟩
    have hPfxAll := (bytesMatchAtAux_eq_true_iff tok.toByteArray leanApplyPrefixBytes 0
      leanApplyPrefixBytes.size 0 (by omega) (by omega)).mp hPfx
    have hSub :
        bytesMatchAtAux leanApplyPrefixBytes leanPrefixBytes 0 leanPrefixBytes.size 0 = true := by
      decide
    have hSubAll := (bytesMatchAtAux_eq_true_iff leanApplyPrefixBytes leanPrefixBytes 0
      leanPrefixBytes.size 0 (by omega) (by decide)).mp hSub
    unfold hasPrefix bytesMatchAt
    change (decide (0 + leanPrefixBytes.size ≤ tok.toByteArray.size) &&
      bytesMatchAtAux tok.toByteArray leanPrefixBytes 0 leanPrefixBytes.size 0) = true
    have h5 : leanPrefixBytes.size ≤ leanApplyPrefixBytes.size := by decide
    have hLen : leanPrefixBytes.size ≤ tok.toByteArray.size := by omega
    simp only [Nat.zero_add, hLen, decide_true, Bool.true_and]
    rw [bytesMatchAtAux_eq_true_iff tok.toByteArray leanPrefixBytes 0 leanPrefixBytes.size 0
      (by omega) (by omega)]
    intro j _ hj
    have hj' : j < leanApplyPrefixBytes.size := Nat.lt_of_lt_of_le hj h5
    have h1 := hPfxAll j (Nat.zero_le j) hj'
    have h2 := hSubAll j (Nat.zero_le j) hj
    simp only [Nat.zero_add] at h1 h2 ⊢
    exact h1.trans h2

private def countCEmitToken (acc : CEmitCounts) (tok : String) : CEmitCounts :=
  if tok == "lean_alloc_ctor" then { acc with allocCtor := acc.allocCtor + 1 }
  else if tok == "lean_alloc_closure" then { acc with allocClosure := acc.allocClosure + 1 }
  else if isApplyToken tok then { acc with indirectApply := acc.indirectApply + 1 }
  else if isHeapBoxToken tok then { acc with heapBox := acc.heapBox + 1 }
  else acc

private theorem countCEmitSpan_eq_token (bs : ByteArray) (acc : CEmitCounts) (st en : Nat)
    (hEn : en ≤ bs.size) :
    countCEmitSpan bs acc st en = countCEmitToken acc (sliceToString bs st en) := by
  unfold countCEmitSpan countCEmitToken leanAllocCtorBytes leanAllocClosureBytes
  rw [bytesEqSlice_eq_beq bs "lean_alloc_ctor" st en hEn (by decide),
    bytesEqSlice_eq_beq bs "lean_alloc_closure" st en hEn (by decide),
    isApplySliceBytes_eq_isApplyToken bs st en hEn,
    isHeapBoxSliceBytes_eq_isHeapBoxToken bs st en hEn]
  cases hLean : isLeanSliceBytes bs st en with
  | true => rfl
  | false =>
    have hNotPfx : hasPrefix (sliceToString bs st en) "lean_" = false := by
      unfold sliceToString
      cases hOpt : String.fromUTF8? (bs.extract st en) with
      | none => decide
      | some tok =>
        rw [Option.getD_some, ← isLeanSliceBytes_eq_hasPrefix_of_some hEn hOpt]
        exact hLean
    have hCtor : (sliceToString bs st en == "lean_alloc_ctor") = false := by
      cases h : (sliceToString bs st en == "lean_alloc_ctor") with
      | false => rfl
      | true =>
        rw [beq_iff_eq.mp h] at hNotPfx
        exact absurd hNotPfx (by decide)
    have hClos : (sliceToString bs st en == "lean_alloc_closure") = false := by
      cases h : (sliceToString bs st en == "lean_alloc_closure") with
      | false => rfl
      | true =>
        rw [beq_iff_eq.mp h] at hNotPfx
        exact absurd hNotPfx (by decide)
    have hApp : isApplyToken (sliceToString bs st en) = false := by
      cases h : isApplyToken (sliceToString bs st en) with
      | false => rfl
      | true =>
        exact absurd (hNotPfx.symm.trans (hasPrefix_lean_of_apply _ h)) Bool.false_ne_true
    have hBox : isHeapBoxToken (sliceToString bs st en) = false := by
      cases h : isHeapBoxToken (sliceToString bs st en) with
      | false => rfl
      | true =>
        have hIn : sliceToString bs st en ∈ heapBoxCPrimitives := List.contains_iff_mem.mp h
        have hAll : heapBoxCPrimitives.all (fun t => hasPrefix t "lean_") = true := by decide
        have hT := List.all_eq_true.mp hAll _ hIn
        exact absurd (hNotPfx.symm.trans hT) Bool.false_ne_true
    simp [hCtor, hClos, hApp, hBox]

private theorem foldCallSpansAux_mem_acc (s : String) (bs : ByteArray) (x : String) :
    ∀ fuel i tokStart (revToks : List String),
      x ∈ revToks →
      x ∈ foldCallSpansAux s bs (fun xs st en => sliceToString bs st en :: xs)
        fuel i tokStart revToks
  | 0, _, _, _, hx => hx
  | fuel + 1, i, tokStart, revToks, hx => by
    unfold foldCallSpansAux
    dsimp only
    split
    · split
      · split
        · exact foldCallSpansAux_mem_acc s bs x fuel _ _ revToks hx
        · split
          · cases tokStart with
            | none => exact foldCallSpansAux_mem_acc s bs x fuel _ _ revToks hx
            | some st =>
              exact foldCallSpansAux_mem_acc s bs x fuel _ _
                (sliceToString bs st i :: revToks) (List.Mem.tail _ hx)
          · exact foldCallSpansAux_mem_acc s bs x fuel _ _ revToks hx
      · split
        · exact foldCallSpansAux_mem_acc s bs x fuel _ _ revToks hx
        · exact foldCallSpansAux_mem_acc s bs x fuel _ _ revToks hx
    · exact hx

private theorem foldCallSpansAux_eq_foldl {α : Type} (s : String) (bs : ByteArray)
    (f : α → Nat → Nat → α) (g : α → String → α)
    (hStep : ∀ acc st en, en ≤ bs.size → f acc st en = g acc (sliceToString bs st en)) :
    ∀ fuel i tokStart (acc0 : α) (revToks : List String),
      foldCallSpansAux s bs f fuel i tokStart (revToks.reverse.foldl g acc0) =
        ((foldCallSpansAux s bs (fun xs st en => sliceToString bs st en :: xs)
          fuel i tokStart revToks).reverse).foldl g acc0
  | 0, _, _, _, _ => rfl
  | fuel + 1, i, tokStart, acc0, revToks => by
    unfold foldCallSpansAux
    dsimp only
    split
    · rename_i hi
      split
      · split
        · exact foldCallSpansAux_eq_foldl s bs f g hStep fuel _ _ acc0 revToks
        · split
          · cases tokStart with
            | none => exact foldCallSpansAux_eq_foldl s bs f g hStep fuel _ _ acc0 revToks
            | some st =>
              dsimp only
              have hAcc :
                  f (revToks.reverse.foldl g acc0) st i =
                    (sliceToString bs st i :: revToks).reverse.foldl g acc0 := by
                rw [hStep _ _ _ (Nat.le_of_lt hi), List.reverse_cons, List.foldl_append,
                  List.foldl_cons, List.foldl_nil]
              rw [hAcc]
              exact foldCallSpansAux_eq_foldl s bs f g hStep fuel _ _ acc0
                (sliceToString bs st i :: revToks)
          · exact foldCallSpansAux_eq_foldl s bs f g hStep fuel _ _ acc0 revToks
      · split
        · exact foldCallSpansAux_eq_foldl s bs f g hStep fuel _ _ acc0 revToks
        · exact foldCallSpansAux_eq_foldl s bs f g hStep fuel _ _ acc0 revToks
    · rfl

private theorem countCEmit_eq_spec (cBody : String) :
    countCEmit cBody = (scanCallTokens cBody).foldl countCEmitToken {} := by
  unfold countCEmit scanCallTokens
  exact foldCallSpansAux_eq_foldl cBody cBody.toByteArray
    (countCEmitSpan cBody.toByteArray) countCEmitToken
    (fun acc st en hEn => countCEmitSpan_eq_token cBody.toByteArray acc st en hEn)
    (cBody.toByteArray.size + 1) 0 none {} []

private theorem checkCallSpansAux_ok_iff (s : String) (bs : ByteArray)
    (f : Nat → Nat → Except String Unit) (g : String → Except String Unit)
    (hStep : ∀ st en, en ≤ bs.size → f st en = g (sliceToString bs st en)) :
    ∀ fuel i tokStart (revToks : List String),
      (∀ tok ∈ revToks, g tok = .ok ()) →
      (checkCallSpansAux s bs f fuel i tokStart = .ok () ↔
        ∀ tok ∈ (foldCallSpansAux s bs (fun xs st en => sliceToString bs st en :: xs)
          fuel i tokStart revToks).reverse, g tok = .ok ())
  | 0, _, _, revToks, hRev => by
    simp only [checkCallSpansAux, foldCallSpansAux, List.mem_reverse, true_iff]
    exact hRev
  | fuel + 1, i, tokStart, revToks, hRev => by
    unfold checkCallSpansAux foldCallSpansAux
    dsimp only
    split
    · rename_i hi
      split
      · split
        · exact checkCallSpansAux_ok_iff s bs f g hStep fuel _ _ revToks hRev
        · split
          · cases tokStart with
            | none => exact checkCallSpansAux_ok_iff s bs f g hStep fuel _ _ revToks hRev
            | some st =>
              dsimp only
              cases hCall : f st i with
              | ok u =>
                cases u
                dsimp only
                have hTok : g (sliceToString bs st i) = .ok () := by
                  rw [← hStep st i (Nat.le_of_lt hi)]; exact hCall
                apply checkCallSpansAux_ok_iff s bs f g hStep fuel _ _
                  (sliceToString bs st i :: revToks)
                intro tok hMem
                cases hMem with
                | head => exact hTok
                | tail _ hTail => exact hRev tok hTail
              | error err =>
                dsimp only
                simp only [reduceCtorEq, false_iff]
                intro hAll
                have hIn : sliceToString bs st i ∈
                    (foldCallSpansAux s bs (fun xs st en => sliceToString bs st en :: xs)
                      fuel (i + 1) none (sliceToString bs st i :: revToks)).reverse := by
                  rw [List.mem_reverse]
                  exact foldCallSpansAux_mem_acc s bs _ _ _ _ _ (List.Mem.head _)
                have hOk := hAll _ hIn
                rw [← hStep st i (Nat.le_of_lt hi), hCall] at hOk
                cases hOk
          · exact checkCallSpansAux_ok_iff s bs f g hStep fuel _ _ revToks hRev
      · split
        · exact checkCallSpansAux_ok_iff s bs f g hStep fuel _ _ revToks hRev
        · exact checkCallSpansAux_ok_iff s bs f g hStep fuel _ _ revToks hRev
    · simp only [List.mem_reverse, true_iff]
      exact hRev

private theorem checkLeanCRuntimeToken_ok_iff (bucket : ExecPackageBucket) (mod : Name)
    (pureOnly allowConcurrency : Bool)
    (isForbidden isConcurrency isPureAllowed : String → Bool) (tok : String) :
    checkLeanCRuntimeToken bucket mod pureOnly allowConcurrency
        isForbidden isConcurrency isPureAllowed tok = .ok () ↔
      isForbidden tok = false ∧
        (isConcurrency tok = false ∨ allowConcurrency = true) ∧
        (pureOnly = false ∨ isPureAllowed tok = true) := by
  unfold checkLeanCRuntimeToken
  cases hF : isForbidden tok <;>
    cases hC : isConcurrency tok <;>
    cases hA : allowConcurrency <;>
    cases hP : pureOnly <;>
    cases hOK : isPureAllowed tok <;>
    simp [pure, Except.pure, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]

private theorem checkModuleCRuntime_ok_iff (bucket : ExecPackageBucket) (mod : Name)
    (cSource : String) :
    checkModuleCRuntime bucket mod cSource = .ok () ↔
      ∀ tok ∈ scanCallTokens cSource, hasPrefix tok "lean_" = true →
        globallyForbiddenCPrimitives.contains tok = false ∧
          (concurrencyCPrimitives.contains tok = false ∨
            reviewedConcurrencyOwners.any (AcornArtifacts.nameEq · mod) = true) ∧
          (isPureCRuntimeModule bucket mod = false ∨ pureCRuntimeAllowed tok = true) := by
  unfold checkModuleCRuntime checkModuleCRuntimeWith scanCallTokens
  let pureOnly := isPureCRuntimeModule bucket mod
  let allowConcurrency := reviewedConcurrencyOwners.any (AcornArtifacts.nameEq · mod)
  let g : String → Except String Unit := fun tok =>
    if hasPrefix tok "lean_" then
      checkLeanCRuntimeToken bucket mod pureOnly allowConcurrency
        globallyForbiddenCPrimitives.contains concurrencyCPrimitives.contains
        pureCRuntimeAllowed tok
    else .ok ()
  have hStep : ∀ st en, en ≤ cSource.toByteArray.size →
      (if isLeanSliceBytes cSource.toByteArray st en then
        match String.fromUTF8? (cSource.toByteArray.extract st en) with
        | some tok =>
          checkLeanCRuntimeToken bucket mod pureOnly allowConcurrency
            globallyForbiddenCPrimitives.contains concurrencyCPrimitives.contains
            pureCRuntimeAllowed tok
        | none => .ok ()
      else .ok ()) = g (sliceToString cSource.toByteArray st en) := by
    intro st en hEn
    dsimp only [g, sliceToString]
    cases hOpt : String.fromUTF8? (cSource.toByteArray.extract st en) with
    | none =>
      have hF : hasPrefix "" "lean_" = false := by decide
      simp [hF]
    | some tok =>
      rw [Option.getD_some, isLeanSliceBytes_eq_hasPrefix_of_some hEn hOpt]
  rw [checkCallSpansAux_ok_iff cSource cSource.toByteArray _ g hStep
    (cSource.toByteArray.size + 1) 0 none [] (by intro _ h; cases h)]
  constructor
  · intro h tok hMem hPfx
    have hG := h tok hMem
    simp only [g, hPfx, ↓reduceIte] at hG
    exact (checkLeanCRuntimeToken_ok_iff bucket mod pureOnly allowConcurrency _ _ _ tok).mp hG
  · intro h tok hMem
    simp only [g]
    cases hPfx : hasPrefix tok "lean_" with
    | false => rfl
    | true =>
      exact (checkLeanCRuntimeToken_ok_iff bucket mod pureOnly allowConcurrency _ _ _ tok).mpr
        (h tok hMem hPfx)

private theorem checkModuleCRuntime_primitives (mod : Name) (cSource tok : String)
    (hOk : checkModuleCRuntime .primitivesExec mod cSource = .ok ())
    (hMem : tok ∈ scanCallTokens cSource)
    (hPfx : hasPrefix tok "lean_" = true) :
    globallyForbiddenCPrimitives.contains tok = false ∧
      (concurrencyCPrimitives.contains tok = false ∨
        reviewedConcurrencyOwners.any (AcornArtifacts.nameEq · mod) = true) ∧
      pureCRuntimeAllowed tok = true := by
  obtain ⟨hForb, hConc, hPure⟩ :=
    (checkModuleCRuntime_ok_iff .primitivesExec mod cSource).mp hOk tok hMem hPfx
  refine ⟨hForb, hConc, ?_⟩
  rcases hPure with hF | hAllow
  · rw [isPureCRuntimeModule_primitives] at hF
    cases hF
  · exact hAllow

private theorem globallyForbiddenCPrimitives_not_pure (tok : String)
    (hPure : pureCRuntimeAllowed tok = true) :
    globallyForbiddenCPrimitives.contains tok = false := by
  cases hMem : globallyForbiddenCPrimitives.contains tok with
  | false => rfl
  | true =>
    have hIn : tok ∈ globallyForbiddenCPrimitives := List.contains_iff_mem.mp hMem
    have hAll : globallyForbiddenCPrimitives.all (fun t => !pureCRuntimeAllowed t) = true := by
      decide
    have hNo := List.all_eq_true.mp hAll tok hIn
    simp [hPure] at hNo

private theorem concurrencyCPrimitives_not_pure (tok : String)
    (hPure : pureCRuntimeAllowed tok = true) :
    concurrencyCPrimitives.contains tok = false := by
  cases hMem : concurrencyCPrimitives.contains tok with
  | false => rfl
  | true =>
    have hIn : tok ∈ concurrencyCPrimitives := List.contains_iff_mem.mp hMem
    have hAll : concurrencyCPrimitives.all (fun t => !pureCRuntimeAllowed t) = true := by
      decide
    have hNo := List.all_eq_true.mp hAll tok hIn
    simp [hPure] at hNo

private theorem checkModuleCRuntime_primitives_ok_iff (mod : Name) (cSource : String) :
    checkModuleCRuntime .primitivesExec mod cSource = .ok () ↔
      ∀ tok ∈ scanCallTokens cSource, hasPrefix tok "lean_" = true →
        pureCRuntimeAllowed tok = true := by
  rw [checkModuleCRuntime_ok_iff]
  constructor
  · intro h tok hMem hPfx
    have hPure := (h tok hMem hPfx).2.2
    rcases hPure with hF | hAllow
    · rw [isPureCRuntimeModule_primitives] at hF
      cases hF
    · exact hAllow
  · intro h tok hMem hPfx
    have hAllow := h tok hMem hPfx
    exact ⟨globallyForbiddenCPrimitives_not_pure tok hAllow,
      Or.inl (concurrencyCPrimitives_not_pure tok hAllow),
      Or.inr hAllow⟩

private theorem checkModuleCRuntimeIndexed_ok_iff (bucket : ExecPackageBucket) (mod : Name)
    (cSource : String) :
    checkModuleCRuntimeIndexed bucket mod cSource = .ok () ↔
      ∀ tok ∈ scanCallTokens cSource, hasPrefix tok "lean_" = true →
        globallyForbiddenCPrimitives.contains tok = false ∧
          (concurrencyCPrimitives.contains tok = false ∨
            reviewedConcurrencyOwners.any (AcornArtifacts.nameEq · mod) = true) ∧
          (isPureCRuntimeModule bucket mod = false ∨ pureCRuntimeAllowed tok = true) := by
  rw [checkModuleCRuntimeIndexed_eq]
  exact checkModuleCRuntime_ok_iff bucket mod cSource

private theorem checkModuleCRuntimeIndexed_primitives_ok_iff (mod : Name) (cSource : String) :
    checkModuleCRuntimeIndexed .primitivesExec mod cSource = .ok () ↔
      ∀ tok ∈ scanCallTokens cSource, hasPrefix tok "lean_" = true →
        pureCRuntimeAllowed tok = true := by
  rw [checkModuleCRuntimeIndexed_eq]
  exact checkModuleCRuntime_primitives_ok_iff mod cSource

end AcornNativeRuntimeResources
