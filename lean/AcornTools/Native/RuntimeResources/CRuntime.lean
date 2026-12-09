module

public import AcornTools.Native.RuntimeResources.Metrics
public import AcornTools.Native.RuntimeResources.CEmit
import Std.Data.HashSet.Lemmas
import AcornTools.Artifacts

namespace AcornNativeRuntimeResources
open Lean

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

public def checkModuleCRuntimeIndexed (bucket : ExecPackageBucket) (mod : Name)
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

public theorem isPureCRuntimeModule_candidate_entry :
    isPureCRuntimeModule .candidateExec `Entry.Candidate.V2 = true := by
  rfl

private theorem isPureCRuntimeModule_primitives (mod : Name) :
    isPureCRuntimeModule .primitivesExec mod = true :=
  rfl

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

private theorem checkLeanCRuntimeToken_ok_iff (bucket : ExecPackageBucket) (mod : Name)
    (pureOnly allowConcurrency : Bool)
    (isForbidden isConcurrency isPureAllowed : String → Bool) (tok : String) :
    checkLeanCRuntimeToken bucket mod pureOnly allowConcurrency
        isForbidden isConcurrency isPureAllowed tok = .ok () ↔
      isForbidden tok = false ∧
        (isConcurrency tok = false ∨ allowConcurrency = true) ∧
        (pureOnly = false ∨ isPureAllowed tok = true) := by
  unfold checkLeanCRuntimeToken
  change (if isForbidden tok = true then
      Except.error (formatName mod ++ ": forbidden C runtime primitive " ++ tok)
    else if (isConcurrency tok && !allowConcurrency) = true then
      Except.error (formatName mod ++ ": unreviewed concurrency C primitive " ++ tok)
    else if (pureOnly && !isPureAllowed tok) = true then
      Except.error (formatName mod ++ " (" ++ bucket.label ++
        "): non-pure or unreviewed C runtime primitive " ++ tok)
    else Except.ok ()) = Except.ok () ↔ _
  cases isForbidden tok
  · cases isConcurrency tok <;> cases allowConcurrency <;> cases pureOnly <;>
      cases isPureAllowed tok <;> simp
  · simp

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
      simp [hasPrefix_empty_lean]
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

private def nonPureKey (s : String) : Bool :=
  match s.toByteArray.data.toList with
  | _ :: _ :: _ :: _ :: _ :: b5 :: b6 :: _ :: b8 :: _ =>
    b5 == 112 || b5 == 116 || b5 == 103 || b5 == 114 ||
    (b5 == 100 && b6 == 98) ||
    (b5 == 115 && b6 == 104) ||
    (b5 == 105 && ((b6 == 110 && b8 == 101) || (b6 == 111 && b8 == 97)))
  | _ => false

set_option maxRecDepth 2048 in
private theorem pureCRuntimeAllowedList_not_nonPureKey :
    pureCRuntimeAllowedList.all (fun s => !nonPureKey s) = true := by
  decide

private theorem nonPureKey_false_of_pure (tok : String)
    (hPure : pureCRuntimeAllowed tok = true) :
    nonPureKey tok = false := by
  unfold pureCRuntimeAllowed at hPure
  cases hApp : isApplyToken tok with
  | true =>
    rcases isApplyToken_byte5 tok hApp with ⟨h5, hByte5⟩
    unfold nonPureKey
    cases hL : tok.toByteArray.data.toList with
    | nil => rfl
    | cons b0 r1 =>
      cases r1 with
      | nil => rfl
      | cons b1 r2 =>
        cases r2 with
        | nil => rfl
        | cons b2 r3 =>
          cases r3 with
          | nil => rfl
          | cons b3 r4 =>
            cases r4 with
            | nil => rfl
            | cons b4 r5 =>
              cases r5 with
              | nil => rfl
              | cons b5 r6 =>
                cases r6 with
                | nil => rfl
                | cons b6 r7 =>
                  cases r7 with
                  | nil => rfl
                  | cons b7 r8 =>
                    cases r8 with
                    | nil => rfl
                    | cons b8 r9 =>
                      have hEq : b5 = 97 := by
                        have hGet : tok.toByteArray.data.toList[5]'(by simpa using h5) = 97 :=
                          hByte5
                        simpa [hL] using hGet
                      subst hEq
                      rfl
  | false =>
    simp only [hApp, Bool.false_eq_true, ↓reduceIte] at hPure
    have hIn : tok ∈ pureCRuntimeAllowedList := List.contains_iff_mem.mp hPure
    have hNeg := List.all_eq_true.mp pureCRuntimeAllowedList_not_nonPureKey tok hIn
    simpa using hNeg

private theorem pureCRuntimeAllowed_false_of_nonPureKey (tok : String)
    (hKey : nonPureKey tok = true) :
    pureCRuntimeAllowed tok = false := by
  cases h : pureCRuntimeAllowed tok with
  | false => rfl
  | true =>
    have hF := nonPureKey_false_of_pure tok h
    rw [hKey] at hF
    cases hF

private theorem globallyForbiddenCPrimitives_not_pure (tok : String)
    (hPure : pureCRuntimeAllowed tok = true) :
    globallyForbiddenCPrimitives.contains tok = false := by
  cases hMem : globallyForbiddenCPrimitives.contains tok with
  | false => rfl
  | true =>
    have hIn : tok ∈ globallyForbiddenCPrimitives := List.contains_iff_mem.mp hMem
    have hAll : globallyForbiddenCPrimitives.all nonPureKey = true := by decide
    have hKey := List.all_eq_true.mp hAll tok hIn
    have hF := nonPureKey_false_of_pure tok hPure
    rw [hKey] at hF
    cases hF

private theorem concurrencyCPrimitives_not_pure (tok : String)
    (hPure : pureCRuntimeAllowed tok = true) :
    concurrencyCPrimitives.contains tok = false := by
  cases hMem : concurrencyCPrimitives.contains tok with
  | false => rfl
  | true =>
    have hIn : tok ∈ concurrencyCPrimitives := List.contains_iff_mem.mp hMem
    have hAll : concurrencyCPrimitives.all nonPureKey = true := by decide
    have hKey := List.all_eq_true.mp hAll tok hIn
    have hF := nonPureKey_false_of_pure tok hPure
    rw [hKey] at hF
    cases hF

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

private theorem except_isOk_true_of_eq_ok {e : Except String Unit} (h : e = .ok ()) :
    e.isOk = true := by
  rw [h]; rfl

private theorem except_isOk_false_of_not_ok {e : Except String Unit} (h : ¬ e = .ok ()) :
    e.isOk = false := by
  cases e with
  | error _ => rfl
  | ok u => cases u; exact False.elim (h rfl)

private theorem mem_of_drop_head {α : Type} (xs : List α) (k : Nat) (x : α)
    (h : (xs.drop k).head? = some x) : x ∈ xs := by
  induction xs generalizing k with
  | nil => simp at h
  | cons a rest ih =>
    cases k with
    | zero =>
      simp only [List.drop_zero, List.head?_cons, Option.some.injEq] at h
      subst h
      exact List.Mem.head _
    | succ k' =>
      simp only [List.drop_succ_cons] at h
      exact List.Mem.tail _ (ih k' h)

private theorem pureCRuntimeAllowed_mem_list (tok : String) (h : tok ∈ pureCRuntimeAllowedList) :
    pureCRuntimeAllowed tok = true := by
  unfold pureCRuntimeAllowed
  cases isApplyToken tok
  · exact List.contains_iff_mem.mpr h
  · rfl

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
  obtain ⟨h1, h2, h3⟩ := selfCheck_c_correspondence
  have hScan1 : scanCallTokens "lean_alloc_ctor(0, 2, 0); lean_uint32_of_nat(x);" =
      ["lean_alloc_ctor", "lean_uint32_of_nat"] :=
    scanCallTokens_eq_of_ascii _ _ (by decide) (by decide)
  have hScan2 : scanCallTokens "lean_get_stdout();" = ["lean_get_stdout"] :=
    scanCallTokens_eq_of_ascii _ _ (by decide) (by decide)
  have hScan3 : scanCallTokens "lean_panic_fn(a, b);" = ["lean_panic_fn"] :=
    scanCallTokens_eq_of_ascii _ _ (by decide) (by decide)
  have hScan4 : scanCallTokens "lean_dbg_trace(a, b);" = ["lean_dbg_trace"] :=
    scanCallTokens_eq_of_ascii _ _ (by decide) (by decide)
  have hScan5 : scanCallTokens "lean_io_as_task(a, b);" = ["lean_io_as_task"] :=
    scanCallTokens_eq_of_ascii _ _ (by decide) (by decide)
  have hScan6 : scanCallTokens "lean_task_spawn(a, b);" = ["lean_task_spawn"] :=
    scanCallTokens_eq_of_ascii _ _ (by decide) (by decide)
  have hScan7 : scanCallTokens "lean_run_main(a, b);" = ["lean_run_main"] :=
    scanCallTokens_eq_of_ascii _ _ (by decide) (by decide)
  have hPureCtor : pureCRuntimeAllowed "lean_alloc_ctor" = true :=
    pureCRuntimeAllowed_mem_list _ (List.Mem.head _)
  have hPureU32 : pureCRuntimeAllowed "lean_uint32_of_nat" = true :=
    pureCRuntimeAllowed_mem_list _
      (mem_of_drop_head pureCRuntimeAllowedList 166 "lean_uint32_of_nat" rfl)
  have hNotPureStdout : pureCRuntimeAllowed "lean_get_stdout" = false :=
    pureCRuntimeAllowed_false_of_nonPureKey _ (by decide)
  have hNotPureRunMain : pureCRuntimeAllowed "lean_run_main" = false :=
    pureCRuntimeAllowed_false_of_nonPureKey _ (by decide)
  refine ⟨h1, h2, h3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply except_isOk_true_of_eq_ok
    rw [checkModuleCRuntime_ok_iff, hScan1]
    intro tok hMem _
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl
    · exact ⟨globallyForbiddenCPrimitives_not_pure _ hPureCtor,
        Or.inl (concurrencyCPrimitives_not_pure _ hPureCtor), Or.inr hPureCtor⟩
    · exact ⟨globallyForbiddenCPrimitives_not_pure _ hPureU32,
        Or.inl (concurrencyCPrimitives_not_pure _ hPureU32), Or.inr hPureU32⟩
  · apply except_isOk_false_of_not_ok
    rw [checkModuleCRuntime_ok_iff, hScan2]
    intro h
    have hR := (h "lean_get_stdout" (List.Mem.head _) (hasPrefix_lean_of_head5 _ rfl)).2.2
    rcases hR with hF | hT
    · exact absurd hF (by decide)
    · rw [hNotPureStdout] at hT; cases hT
  · apply except_isOk_false_of_not_ok
    rw [checkModuleCRuntime_ok_iff, hScan3]
    intro h
    have hF := (h "lean_panic_fn" (List.Mem.head _) (hasPrefix_lean_of_head5 _ rfl)).1
    exact absurd hF (by decide)
  · apply except_isOk_false_of_not_ok
    rw [checkModuleCRuntime_ok_iff, hScan4]
    intro h
    have hF := (h "lean_dbg_trace" (List.Mem.head _) (hasPrefix_lean_of_head5 _ rfl)).1
    exact absurd hF (by decide)
  · apply except_isOk_false_of_not_ok
    rw [checkModuleCRuntime_ok_iff, hScan5]
    intro h
    have hC := (h "lean_io_as_task" (List.Mem.head _) (hasPrefix_lean_of_head5 _ rfl)).2.1
    rcases hC with hF | hT
    · exact absurd hF (by decide)
    · exact absurd hT (by decide)
  · apply except_isOk_true_of_eq_ok
    rw [checkModuleCRuntime_ok_iff, hScan5]
    intro tok hMem _
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
    subst hMem
    exact ⟨by decide, Or.inr (by decide), Or.inl rfl⟩
  · apply except_isOk_false_of_not_ok
    rw [checkModuleCRuntime_ok_iff, hScan6]
    intro h
    have hC := (h "lean_task_spawn" (List.Mem.head _) (hasPrefix_lean_of_head5 _ rfl)).2.1
    rcases hC with hF | hT
    · exact absurd hF (by decide)
    · exact absurd hT (by decide)
  · apply except_isOk_false_of_not_ok
    rw [checkModuleCRuntime_ok_iff, hScan2]
    intro h
    have hR := (h "lean_get_stdout" (List.Mem.head _) (hasPrefix_lean_of_head5 _ rfl)).2.2
    rcases hR with hF | hT
    · exact absurd hF (by decide)
    · rw [hNotPureStdout] at hT; cases hT
  · apply except_isOk_false_of_not_ok
    rw [checkModuleCRuntime_ok_iff, hScan7]
    intro h
    have hR := (h "lean_run_main" (List.Mem.head _) (hasPrefix_lean_of_head5 _ rfl)).2.2
    rcases hR with hF | hT
    · exact absurd hF (by decide)
    · rw [hNotPureRunMain] at hT; cases hT

end AcornNativeRuntimeResources
