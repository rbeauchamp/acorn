module

public import Lean.Environment
public import Lean.Compiler.IR.Basic
public import Lean.Data.NameMap.Basic
public import AcornTools.Native.IRCheck
import Lean.Compiler.IR.CompilerM
import Lean.Compiler.NameMangling
import Std.Data.HashSet.Basic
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

private def hasPrefix (s pfx : String) : Bool :=
  pfx.toList.isPrefixOf s.toList

private def isIdentChar (c : Char) : Bool :=
  c.isAlphanum || c == '_'

private def isApplyToken (tok : String) : Bool :=
  if tok == "lean_apply_m" then true
  else if hasPrefix tok "lean_apply_" then
    let suffix := tok.toList.drop 11
    !suffix.isEmpty && suffix.all Char.isDigit
  else false

private def isHeapBoxToken (tok : String) : Bool :=
  ["lean_box_uint64", "lean_box_usize", "lean_box_float", "lean_box_float32"].contains tok

private def scanCallTokensAux : List Char → List Char → List String → List String
  | [], _, acc => acc.reverse
  | c :: rest, cur, acc =>
    if isIdentChar c then
      scanCallTokensAux rest (c :: cur) acc
    else if c == '(' && !cur.isEmpty then
      let tok := String.ofList cur.reverse
      scanCallTokensAux rest [] (tok :: acc)
    else
      scanCallTokensAux rest [] acc

public def scanCallTokens (source : String) : List String :=
  scanCallTokensAux source.toList [] []

public def countCEmit (cBody : String) : CEmitCounts :=
  (scanCallTokens cBody).foldl (fun acc tok =>
    if tok == "lean_alloc_ctor" then { acc with allocCtor := acc.allocCtor + 1 }
    else if tok == "lean_alloc_closure" then { acc with allocClosure := acc.allocClosure + 1 }
    else if isApplyToken tok then { acc with indirectApply := acc.indirectApply + 1 }
    else if isHeapBoxToken tok then { acc with heapBox := acc.heapBox + 1 }
    else acc) {}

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

public def classifyBucket (isRoot : Bool) (pkgOwner? : Option Name) :
    Except String ExecPackageBucket :=
  if isRoot then .ok .baselineExec
  else
    match pkgOwner? with
    | some pkg =>
      if AcornArtifacts.nameEq pkg `«acorn-contracts-exec» then .ok .contractsExec
      else if AcornArtifacts.nameEq pkg `«acorn-worlds» then .ok .worldsExec
      else if AcornArtifacts.nameEq pkg `«acorn-primitives» then .ok .primitivesExec
      else if AcornArtifacts.nameEq pkg `«acorn-candidate» then .ok .candidateExec
      else .error ("unrecognized executing package owner: " ++ formatName pkg)
    | none => .error "external executing module lacks manifest package owner"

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

public def pureCRuntimeAllowed (tok : String) : Bool :=
  if isApplyToken tok then true
  else
    [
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
    ].contains tok

public def isPureCRuntimeModule (bucket : ExecPackageBucket) (mod : Name) : Bool :=
  match bucket with
  | .contractsExec | .primitivesExec | .candidateExec => true
  | .worldsExec => !AcornArtifacts.nameEq mod `AcornWorlds.CertificateDriver
  | .baselineExec => false

public def checkModuleCRuntime (bucket : ExecPackageBucket) (mod : Name)
    (cSource : String) : Except String Unit := do
  let pureOnly := isPureCRuntimeModule bucket mod
  let allowConcurrency := reviewedConcurrencyOwners.any (AcornArtifacts.nameEq · mod)
  for tok in scanCallTokens cSource do
    if hasPrefix tok "lean_" then
      if globallyForbiddenCPrimitives.contains tok then
        throw (formatName mod ++ ": forbidden C runtime primitive " ++ tok)
      if concurrencyCPrimitives.contains tok && !allowConcurrency then
        throw (formatName mod ++ ": unreviewed concurrency C primitive " ++ tok)
      if pureOnly && !pureCRuntimeAllowed tok then
        throw (formatName mod ++ " (" ++ bucket.label ++
          "): non-pure or unreviewed C runtime primitive " ++ tok)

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
    { maxFnIrOps := 1024
      maxFnHeapObjects := 64
      maxFnHeapBytes := 2048
      maxFnClosureAllocs := 8
      maxFnIndirectCalls := 12
      maxFnBoxAllocs := 16
      maxTotalIrOps := 48000
      maxTotalHeapObjects := 2400
      maxTotalHeapBytes := 65536 }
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
        maxTotalIrOps := 90000
        maxTotalHeapObjects := 4800
        maxTotalHeapBytes := 131072 }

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

private def resultTypeHead : Lean.Expr → Name
  | .mdata _ ty => resultTypeHead ty
  | .forallE _ _ body _ => resultTypeHead body
  | ty => ty.getAppFn.constName

public def returnsCostedType (ty : Lean.Expr) : Bool :=
  let head := resultTypeHead ty
  AcornArtifacts.nameEq head `Acorn.CostedWith || AcornArtifacts.nameEq head `Acorn.Costed

public def returnsExactCodecType (ty : Lean.Expr) : Bool :=
  AcornArtifacts.nameEq (resultTypeHead ty) `Acorn.Composition.ExactCodec

public def returnsStatefulContractType (ty : Lean.Expr) : Bool :=
  AcornArtifacts.nameEq (resultTypeHead ty) `Acorn.Composition.StatefulContract

public def mentionsCostedType (ty : Lean.Expr) : Bool :=
  let used := ty.getUsedConstantsAsSet
  used.contains `Acorn.CostedWith || used.contains `Acorn.Costed

public def costPureNames : List Name := [
  `Acorn.CostedWith.pure,
  `Acorn.CostedWith.mk,
  `Acorn.Costed.pure,
  `Acorn.Costed.mk,
  `Pure.pure
]

public def costChargingNames : List Name := [
  `Acorn.CostedWith.op, `Acorn.CostedWith.charge, `Acorn.CostedWith.bind,
  `Acorn.CostedWith.foldl, `Acorn.CostedWith.foldlArray, `Acorn.CostedWith.map,
  `Acorn.CostedWith.mapVector, `Acorn.CostedWith.mapFinIdx, `Acorn.CostedWith.ofFn,
  `Acorn.CostedWith.filter, `Acorn.CostedWith.filterMap, `Acorn.CostedWith.flatMap,
  `Acorn.CostedWith.replicate, `Acorn.CostedWith.findIdx?, `Acorn.CostedWith.toList,
  `Acorn.CostedWith.arrayToList, `Acorn.CostedWith.mapSite, `Acorn.CostedWith.attach,
  `Acorn.CostedWith.length, `Acorn.CostedWith.contains, `Acorn.CostedWith.range,
  `Acorn.CostedWith.finRange, `Acorn.CostedWith.toArray, `Acorn.CostedWith.reverse,
  `Acorn.CostedWith.vectorEq, `Acorn.CostedWith.append, `Acorn.CostedWith.vectorAppend,
  `Acorn.CostedWith.drop, `Acorn.CostedWith.dropLast, `Acorn.CostedWith.zipIdx,
  `Acorn.CostedWith.sum, `Acorn.CostedWith.fillVacant,
  `Acorn.Costed.op, `Acorn.Costed.charge, `Acorn.Costed.bind,
  `Acorn.Costed.foldl, `Acorn.Costed.foldlArray, `Acorn.Costed.map,
  `Acorn.Costed.mapVector, `Acorn.Costed.mapFinIdx, `Acorn.Costed.ofFn,
  `Acorn.Costed.filter, `Acorn.Costed.filterMap, `Acorn.Costed.flatMap,
  `Acorn.Costed.replicate, `Acorn.Costed.findIdx?, `Acorn.Costed.toList,
  `Acorn.Costed.arrayToList, `Acorn.Costed.attach, `Acorn.Costed.length,
  `Acorn.Costed.contains, `Acorn.Costed.range, `Acorn.Costed.finRange,
  `Acorn.Costed.toArray, `Acorn.Costed.reverse, `Acorn.Costed.vectorEq,
  `Acorn.Costed.append, `Acorn.Costed.vectorAppend, `Acorn.Costed.drop,
  `Acorn.Costed.dropLast, `Acorn.Costed.zipIdx, `Acorn.Costed.sum,
  `Acorn.Costed.fillVacant,
  `Bind.bind
]

public def checkPureWrapperMetrics (declName : Name) (m : IRMetrics) : Except String Unit := do
  unless m.directCalls == 0 && m.indirectCalls == 0 &&
      m.selfTailCalls == 0 && m.selfNonTailCalls == 0 &&
      m.heapObjects ≤ 1 && m.irOps ≤ 12 do
    throw (formatName declName ++
      ": CostedWith.pure zero-cost wrapper hides non-trivial compiled IR " ++
      "(irOps=" ++ formatNat m.irOps ++ ", directCalls=" ++ formatNat m.directCalls ++
      ", indirectCalls=" ++ formatNat m.indirectCalls ++
      ", heapObjects=" ++ formatNat m.heapObjects ++
      ", selfLoops=" ++ formatNat (m.selfTailCalls + m.selfNonTailCalls) ++ ")")

private def isPureOnlyCostedWrapper (env : Environment) (declName : Name)
    (val : Lean.Expr) : Bool :=
  let used := val.getUsedConstantsAsSet
  let usesPure := costPureNames.any used.contains
  let usesCharge := costChargingNames.any used.contains
  if !usesPure || usesCharge then false
  else
    let callsOtherCosted := used.toList.any fun dep =>
      !AcornArtifacts.nameEq dep declName &&
        match env.find? dep with
        | some info => returnsCostedType info.type
        | none => false
    !callsOtherCosted

private def auditCostedPureWrappers (env : Environment) (loadedModules : Array Name) : IO Nat := do
  let mut auditedCosted := 0
  for mod in loadedModules do
    if AcornArtifacts.nameEq mod `AcornContracts.Cost then continue
    let some modIdx := env.getModuleIdx? mod | continue
    let some mdata := env.header.moduleData[modIdx.toNat]?
      | throw (IO.userError s!"runtime resource: missing module data for {mod}")
    for info in mdata.constants do
      let .defnInfo dinfo := info | continue
      if returnsCostedType dinfo.type || mentionsCostedType dinfo.type then
        auditedCosted := auditedCosted + 1
        if isPureOnlyCostedWrapper env dinfo.name dinfo.value then
          let irDecl? :=
            (Lean.IR.findEnvDecl env (.str dinfo.name "_redArg")) <|>
              (Lean.IR.findEnvDecl env dinfo.name)
          if let some (.fdecl irName _ _ body _) := irDecl? then
            let metrics ← IO.ofExcept (extractFnMetrics irName body)
            IO.ofExcept (checkPureWrapperMetrics dinfo.name metrics)
      else if returnsExactCodecType dinfo.type || returnsStatefulContractType dinfo.type then
        auditedCosted := auditedCosted + 1
        let used := dinfo.value.getUsedConstantsAsSet
        if costPureNames.any used.contains && !(costChargingNames.any used.contains) then
          let msg := s!"runtime resource: contract/codec {dinfo.name} " ++
            "uses CostedWith.pure/mk without charging work"
          throw (IO.userError msg)
  return auditedCosted

private def readVerifiedC (irCPaths : NameMap System.FilePath) (mod : Name) : IO String := do
  let some path := irCPaths.find? mod
    | throw (IO.userError s!"runtime resource: missing verified C artifact for {mod}")
  let entryMeta ← path.symlinkMetadata
  unless entryMeta.type == .file do
    throw (IO.userError s!"runtime resource: non-regular C artifact for {mod}: {path}")
  IO.FS.readFile path

private structure BucketStats where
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
    (callees : List Name) : BucketStats where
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
  nodes := st.nodes.push name
  adj := st.adj.insert name callees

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

public def auditLoaded (env : Environment) (nativeModules externalNativeMods : Array Name)
    (externalDepOwners : NameMap Name) (irCPaths : NameMap System.FilePath)
    (hostApps : Bool := false) : IO Unit := do
  let closureModules := nativeModules ++ externalNativeMods
  let mut admittedSet : NameSet := {}
  for mod in closureModules do
    admittedSet := admittedSet.insert mod
  let mut cSources : NameMap String := {}
  let mut cIndexes : NameMap CFunctionIndex := {}
  let mut contractsStats : BucketStats := {}
  let mut worldsStats : BucketStats := {}
  let mut primitivesStats : BucketStats := {}
  let mut candidateStats : BucketStats := {}
  let mut baselineStats : BucketStats := {}
  let mut loadedModules : Array Name := #[]
  let mut cVerifiedDecls : Nat := 0
  let mut cVerifyErrors : Array String := #[]
  for mod in closureModules do
    let isRoot := nativeModules.contains mod
    let bucket ← IO.ofExcept (classifyBucket isRoot (externalDepOwners.find? mod))
    let cSource ← readVerifiedC irCPaths mod
    cSources := cSources.insert mod cSource
    IO.ofExcept (checkModuleCRuntime bucket mod cSource)
    let bumpMod (st : BucketStats) : BucketStats := { st with modules := st.modules + 1 }
    match bucket with
    | .contractsExec => contractsStats := bumpMod contractsStats
    | .worldsExec => worldsStats := bumpMod worldsStats
    | .primitivesExec => primitivesStats := bumpMod primitivesStats
    | .candidateExec => candidateStats := bumpMod candidateStats
    | .baselineExec => baselineStats := bumpMod baselineStats
    if (env.getModuleIdx? mod).isSome then
      loadedModules := loadedModules.push mod
      let cIndex := indexCFunctions cSource
      cIndexes := cIndexes.insert mod cIndex
      let (modIdx, decls) ← IO.ofExcept (moduleIRDecls env mod)
      for decl in decls do
        match decl with
        | .extern name .. =>
          throw (IO.userError s!"runtime resource: unreviewed extern declaration {name} in {mod}")
        | .fdecl name params _ body _ =>
          let m ← IO.ofExcept (extractFnMetrics name body)
          let callees := collectDirectCalls body
          let irStatic := extractStaticCounts body
          let cSym ← IO.ofExcept (cDefinitionSymbol env modIdx decl)
          match lookupCFunctionBody cIndex cSym with
          | some cBody =>
            cVerifiedDecls := cVerifiedDecls + 1
            if let .error msg := checkCEmitCorrespondence cSym irStatic (countCEmit cBody) then
              if cVerifyErrors.size < 20 then
                cVerifyErrors := cVerifyErrors.push (formatName mod ++ ": " ++ msg)
          | none =>
            if !params.isEmpty || irStatic.indirectCalls > 0 then
              if cVerifyErrors.size < 20 then
                cVerifyErrors := cVerifyErrors.push
                  (formatName mod ++ ": emitted C lacks " ++ cSym ++ " for " ++ formatName name)
          match bucket with
          | .contractsExec => contractsStats := updateBucketStats contractsStats name m callees
          | .worldsExec => worldsStats := updateBucketStats worldsStats name m callees
          | .primitivesExec => primitivesStats := updateBucketStats primitivesStats name m callees
          | .candidateExec => candidateStats := updateBucketStats candidateStats name m callees
          | .baselineExec => baselineStats := updateBucketStats baselineStats name m callees
  unless cVerifyErrors.isEmpty do
    throw (IO.userError
      ("runtime resource: universal IR-to-C emission mismatches:\n  " ++
        String.intercalate "\n  " cVerifyErrors.toList))
  unless contractsStats.modules > 0 do
    throw (IO.userError "runtime resource: missing acorn-contracts-exec executing package")
  unless worldsStats.modules > 0 do
    throw (IO.userError "runtime resource: missing acorn-worlds executing package")
  unless baselineStats.modules > 0 do
    throw (IO.userError "runtime resource: missing root acorn executing package")
  let allBuckets : List (ExecPackageBucket × BucketStats) := [
    (.contractsExec, contractsStats),
    (.worldsExec, worldsStats),
    (.primitivesExec, primitivesStats),
    (.candidateExec, candidateStats),
    (.baselineExec, baselineStats)
  ]
  for (bucket, st) in allBuckets do
    if st.modules == 0 then continue
    let nodeSet : NameSet := st.nodes.foldl (fun s n => s.insert n) {}
    let mut filteredAdj : NameMap (List Name) := {}
    for u in st.nodes do
      let inPkg := ((st.adj.find? u).getD []).filter nodeSet.contains
      filteredAdj := filteredAdj.insert u inPkg
    let mutualSCCs := findMutualRecursionSCCs st.nodes filteredAdj
    let unreviewedSCCs := mutualSCCs.filter fun scc => !isReviewedMutualSCC bucket scc
    unless unreviewedSCCs.isEmpty do
      let rendered := unreviewedSCCs.toList.map fun scc =>
        "[" ++ String.intercalate ", " (scc.toList.map formatName) ++ "]"
      let msg := s!"runtime resource: unreviewed mutual recursion cycle(s) in {bucket.label}: " ++
        String.intercalate "; " rendered
      throw (IO.userError msg)
    let reviewedCount := mutualSCCs.size
    IO.println (s!"runtime resource ({bucket.label}): {st.modules} modules, " ++
      s!"{st.decls} IR decls, maxFn(ops={st.maxFnIrOps}, objs={st.maxFnHeapObjects}, " ++
      s!"bytes={st.maxFnHeapBytes}, closures={st.maxFnClosureAllocs}, " ++
      s!"apply={st.maxFnIndirectCalls}, box={st.maxFnBoxAllocs}), " ++
      s!"total(ops={st.totalIrOps}, objs={st.totalHeapObjects}, bytes={st.totalHeapBytes}), " ++
      s!"selfLoops={st.selfLoops}, reviewedMutualCycles={reviewedCount}")
    IO.ofExcept (checkBucketBudget bucket st (packageBudgetFor bucket hostApps))
  if codecRoots.isEmpty then
    throw (IO.userError "runtime resource: empty Layer 0A codec audit inventory")
  let mut codecErrors : Array String := #[]
  for spec in codecRoots do
    let res : Except String Unit ← do
      try
        unless admittedSet.contains spec.owner do
          throw (IO.userError s!"{spec.owner}: codec owner is not admitted")
        let (modIdx, decl) ← IO.ofExcept (resolveSubjectDecl env spec.owner spec.subject)
        let .fdecl name _ _ body _ := decl
          | throw (IO.userError s!"{decl.name}: codec is extern, not fdecl")
        let cIndex ← match cIndexes.find? spec.owner with
          | some idx => pure idx
          | none =>
            let some src := cSources.find? spec.owner
              | throw (IO.userError s!"{spec.owner}: missing C source")
            let idx := indexCFunctions src
            cIndexes := cIndexes.insert spec.owner idx
            pure idx
        let cSym ← IO.ofExcept (cDefinitionSymbol env modIdx decl)
        let some cBody := lookupCFunctionBody cIndex cSym
          | throw (IO.userError s!"{name}: emitted C lacks {cSym}")
        let irStatic := extractStaticCounts body
        let cCounts := countCEmit cBody
        IO.ofExcept (checkCEmitCorrespondence cSym irStatic cCounts)
        let metrics ← match spec.kind with
          | .transitive =>
            IO.ofExcept (extractTransitiveCodecAux env admittedSet 128 [] name)
          | .boundedLoop requireTailCall => do
            let m ← IO.ofExcept (extractFnMetrics name body)
            unless m.selfTailCalls + m.selfNonTailCalls > 0 do
              throw (IO.userError s!"{name}: bounded loop lacks self-recursion")
            if requireTailCall then
              IO.ofExcept (checkSelfTailJumpIR name body)
              IO.ofExcept (checkSelfTailJumpBody cSym cBody)
            pure m
          | .boundaryEntry =>
            IO.ofExcept (extractFnMetrics name body)
        IO.ofExcept (checkBudget (formatName name) metrics spec.budget)
        pure (.ok ())
      catch err =>
        pure (.error err.toString)
    if let .error msg := res then
      codecErrors := codecErrors.push msg
  unless codecErrors.isEmpty do
    throw (IO.userError
      ("runtime resource: codec audit failures:\n  " ++
        String.intercalate "\n  " codecErrors.toList))
  let costedChecked ← auditCostedPureWrappers env loadedModules
  unless costedChecked > 0 do
    throw (IO.userError "runtime resource: zero CostedWith declarations audited")
  IO.println (s!"runtime resource: {cVerifiedDecls} IR-to-C declarations verified, " ++
    s!"{codecRoots.size} codec/wire IR+C roots admitted, " ++
    s!"{costedChecked} CostedWith/ExactCodec decls audited against CostedWith.pure/mk bypass")

private def syntheticPureBadCall : FnBody :=
  .vdecl ⟨1⟩ .object (.fap `Acorn.hiddenWork #[.var ⟨0⟩]) (.ret (.var ⟨1⟩))

private def syntheticPureGoodCtor : FnBody :=
  .vdecl ⟨1⟩ .object (.ctor ⟨`Prod.mk, 0, 2, 0, 0⟩ #[.var ⟨0⟩, .var ⟨0⟩]) (.ret (.var ⟨1⟩))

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
      "lean_task_spawn(a, b);").isOk = false := by
  decide

private theorem selfCheck_costedPure_and_scc_refusal :
    let badM := (extractFnMetrics `Test.sneaky syntheticPureBadCall).toOption.getD {}
    let okM := (extractFnMetrics `Test.trivial syntheticPureGoodCtor).toOption.getD {}
    (checkPureWrapperMetrics `Test.sneaky badM).isOk = false ∧
    (checkPureWrapperMetrics `Test.trivial okM).isOk = true ∧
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
    (classifyBucket false (some `«acorn-contracts-exec»)).toOption = some .contractsExec ∧
    (classifyBucket false (some `«unknown-pkg»)).isOk = false ∧
    (classifyBucket false none).isOk = false := by
  decide

end AcornNativeRuntimeResources
