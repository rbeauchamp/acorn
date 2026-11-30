module

public import Init

@[expose] public section

namespace Acorn.Host.Viewer.Html

def scriptPrefix : List Char := ['<', 's', 'c', 'r', 'i', 'p', 't']

def ContainsScriptTag (cs : List Char) : Prop :=
  ∃ before after, cs = before ++ after ∧
    (after.take 7).map Char.toLower = scriptPrefix

def forbiddenJsExtensions : List String :=
  ["js", "ts", "jsx", "tsx", "mjs", "cjs", "mts", "cts"]

def pathBasenameChars (path : String) : List Char :=
  (path.toList.reverse.takeWhile (fun c => c != '/' && c != '\\')).reverse

def endsWithLowerChars (base suffix : List Char) : Bool :=
  suffix.reverse.isPrefixOf (base.map Char.toLower).reverse

private theorem isPrefixOf_eq_true_iff : ∀ (p l : List Char),
    p.isPrefixOf l = true ↔ ∃ t, l = p ++ t
  | [], l => ⟨fun _ => ⟨l, rfl⟩, fun _ => rfl⟩
  | _ :: _, [] => by
    constructor
    · intro h; cases h
    · rintro ⟨_, h⟩; cases h
  | a :: as, b :: bs => by
    simp only [List.isPrefixOf, Bool.and_eq_true, beq_iff_eq]
    constructor
    · rintro ⟨rfl, hRest⟩
      obtain ⟨t, ht⟩ := (isPrefixOf_eq_true_iff as bs).mp hRest
      exact ⟨t, by simp [ht]⟩
    · rintro ⟨t, hEq⟩
      simp only [List.cons_append, List.cons.injEq] at hEq
      exact ⟨hEq.1.symm, (isPrefixOf_eq_true_iff as bs).mpr ⟨t, hEq.2⟩⟩

theorem endsWithLowerChars_iff (base suffix : List Char) :
    endsWithLowerChars base suffix = true ↔
      ∃ pref, base.map Char.toLower = pref ++ suffix := by
  unfold endsWithLowerChars
  rw [isPrefixOf_eq_true_iff]
  constructor
  · rintro ⟨tail, hRev⟩
    refine ⟨tail.reverse, ?_⟩
    have h := congrArg List.reverse hRev
    simpa [List.reverse_append] using h
  · rintro ⟨pref, hEq⟩
    refine ⟨pref.reverse, ?_⟩
    rw [hEq, List.reverse_append]

def hasForbiddenJsPath (path : String) : Bool :=
  let base := pathBasenameChars path
  forbiddenJsExtensions.any fun ext => endsWithLowerChars base ('.' :: ext.toList)

theorem hasForbiddenJsPath_iff (path : String) :
    hasForbiddenJsPath path = true ↔
      ∃ ext ∈ forbiddenJsExtensions,
        ∃ pref, (pathBasenameChars path).map Char.toLower = pref ++ '.' :: ext.toList := by
  simp only [hasForbiddenJsPath, List.any_eq_true, endsWithLowerChars_iff]

private theorem takeWhile_all_true (p : Char → Bool) (xs : List Char)
    (hXs : ∀ c ∈ xs, p c = true) :
    xs.takeWhile p = xs := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    have hx : p x = true := hXs x (List.mem_cons_self ..)
    have hRest : ∀ c ∈ rest, p c = true := fun c hc => hXs c (List.mem_cons_of_mem x hc)
    simp [hx, ih hRest]

private theorem takeWhile_append_sep (p : Char → Bool) (xs ys : List Char) (sep : Char)
    (hXs : ∀ c ∈ xs, p c = true) (hSep : p sep = false) :
    (xs ++ sep :: ys).takeWhile p = xs := by
  induction xs with
  | nil => simp [hSep]
  | cons x rest ih =>
    have hx : p x = true := hXs x (List.mem_cons_self ..)
    have hRest : ∀ c ∈ rest, p c = true := fun c hc => hXs c (List.mem_cons_of_mem x hc)
    simp [hx, ih hRest]

theorem hasForbiddenJsPath_dot_basename (dir ext : String)
    (hExt : ext ∈ forbiddenJsExtensions) :
    hasForbiddenJsPath (if dir.isEmpty then "." ++ ext else dir ++ "/." ++ ext) = true := by
  have hCheck : ∀ e ∈ forbiddenJsExtensions,
      (∀ c ∈ e.toList, (c != '/' && c != '\\') = true) ∧
        endsWithLowerChars ('.' :: e.toList) ('.' :: e.toList) = true := by
    intro e he
    simp only [forbiddenJsExtensions, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  obtain ⟨hNoSep, hEnds⟩ := hCheck ext hExt
  have hDotNoSep : ∀ c ∈ ('.' :: ext.toList).reverse, (c != '/' && c != '\\') = true := by
    intro c hc
    rw [List.mem_reverse] at hc
    rcases List.mem_cons.mp hc with rfl | hInExt
    · decide
    · exact hNoSep c hInExt
  have hBase : pathBasenameChars (if dir.isEmpty then "." ++ ext else dir ++ "/." ++ ext) =
      '.' :: ext.toList := by
    cases hDir : dir.isEmpty with
    | true =>
      simp only [↓reduceIte, pathBasenameChars]
      have hLit : ("." ++ ext).toList = '.' :: ext.toList := by
        simp [String.toList_append]
      rw [hLit]
      have hTake := takeWhile_all_true (fun c => c != '/' && c != '\\')
        ('.' :: ext.toList).reverse hDotNoSep
      rw [hTake, List.reverse_reverse]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, pathBasenameChars]
      have hRev : (dir ++ "/." ++ ext).toList.reverse =
          ('.' :: ext.toList).reverse ++ '/' :: dir.toList.reverse := by
        simp [String.toList_append, List.reverse_append, List.append_assoc]
      rw [hRev]
      have hTake := takeWhile_append_sep (fun c => c != '/' && c != '\\')
        ('.' :: ext.toList).reverse dir.toList.reverse '/' hDotNoSep (by decide)
      rw [hTake, List.reverse_reverse]
  rw [hasForbiddenJsPath_iff]
  refine ⟨ext, hExt, ?_⟩
  rw [hBase]
  exact (endsWithLowerChars_iff _ _).mp hEnds

def startsWithScriptTag : List Char → Bool
  | c0 :: c1 :: c2 :: c3 :: c4 :: c5 :: c6 :: _ =>
    c0.toLower == '<' && c1.toLower == 's' && c2.toLower == 'c' &&
      c3.toLower == 'r' && c4.toLower == 'i' && c5.toLower == 'p' &&
      c6.toLower == 't'
  | _ => false

def containsScriptTagChars : List Char → Bool
  | [] => false
  | c :: rest =>
    if startsWithScriptTag (c :: rest) then true
    else containsScriptTagChars rest

theorem startsWithScriptTag_iff (cs : List Char) :
    startsWithScriptTag cs = true ↔ (cs.take 7).map Char.toLower = scriptPrefix := by
  rcases cs with _ | ⟨c0, _ | ⟨c1, _ | ⟨c2, _ | ⟨c3, _ | ⟨c4, _ | ⟨c5, _ | ⟨c6, rest⟩⟩⟩⟩⟩⟩⟩ <;>
    simp [startsWithScriptTag, scriptPrefix, and_assoc]

theorem containsScriptTagChars_iff (cs : List Char) :
    containsScriptTagChars cs = true ↔ ContainsScriptTag cs := by
  induction cs with
  | nil =>
    constructor
    · intro h
      simp [containsScriptTagChars] at h
    · rintro ⟨before, after, hEq, hPref⟩
      have hNil : after = [] := by
        cases before <;> cases after <;> simp at hEq ⊢
      simp [hNil, scriptPrefix] at hPref
  | cons c rest ih =>
    unfold containsScriptTagChars
    constructor
    · intro h
      by_cases hs : startsWithScriptTag (c :: rest) = true
      · exact ⟨[], c :: rest, rfl, (startsWithScriptTag_iff (c :: rest)).mp hs⟩
      · rw [ite_eq_right hs] at h
        obtain ⟨before, after, hRest, hPref⟩ := ih.mp h
        exact ⟨c :: before, after, by simp [hRest], hPref⟩
    · rintro ⟨before, after, hEq, hPref⟩
      cases before with
      | nil =>
        simp only [List.nil_append] at hEq
        rw [← hEq] at hPref
        have hs : startsWithScriptTag (c :: rest) = true :=
          (startsWithScriptTag_iff (c :: rest)).mpr hPref
        rw [ite_eq_left hs]
      | cons b bs =>
        simp only [List.cons_append, List.cons.injEq] at hEq
        have hRec : containsScriptTagChars rest = true :=
          ih.mpr ⟨bs, after, hEq.2, hPref⟩
        by_cases hs : startsWithScriptTag (c :: rest) = true
        · rw [ite_eq_left hs]
        · rw [ite_eq_right hs]
          exact hRec

inductive ZeroJsRefusal where
  | forbiddenExtension
  | nulByte
  | invalidUtf8
  | scriptTag
  deriving DecidableEq, BEq

def hasNulByte (bytes : ByteArray) : Bool :=
  bytes.data.contains (0 : UInt8)

theorem hasNulByte_iff (bytes : ByteArray) :
    hasNulByte bytes = true ↔ (0 : UInt8) ∈ bytes.data.toList := by
  simp [hasNulByte]

def admitZeroJsBytes (bytes : ByteArray) : Except ZeroJsRefusal String :=
  if hasNulByte bytes then .error .nulByte
  else
    match String.fromUTF8? bytes with
    | none => .error .invalidUtf8
    | some text =>
      if containsScriptTagChars text.toList then .error .scriptTag
      else .ok text

def admitZeroJsFile (path : String) (bytes : ByteArray) : Except ZeroJsRefusal String :=
  if hasForbiddenJsPath path then .error .forbiddenExtension
  else admitZeroJsBytes bytes

theorem admitZeroJsBytes_iff (bytes : ByteArray) (text : String) :
    admitZeroJsBytes bytes = .ok text ↔
      (0 : UInt8) ∉ bytes.data.toList ∧
      String.fromUTF8? bytes = some text ∧
      ¬ ContainsScriptTag text.toList := by
  unfold admitZeroJsBytes
  by_cases hNul : hasNulByte bytes = true
  · rw [ite_eq_left hNul]
    have hMem : (0 : UInt8) ∈ bytes.data.toList := (hasNulByte_iff bytes).mp hNul
    simp [hMem]
  · rw [ite_eq_right hNul]
    have hNoNul : (0 : UInt8) ∉ bytes.data.toList := fun hMem =>
      hNul ((hasNulByte_iff bytes).mpr hMem)
    cases hUtf : String.fromUTF8? bytes with
    | none => simp [hNoNul]
    | some decoded =>
      dsimp only
      by_cases hSc : containsScriptTagChars decoded.toList = true
      · rw [ite_eq_left hSc]
        have hContains : ContainsScriptTag decoded.toList :=
          (containsScriptTagChars_iff decoded.toList).mp hSc
        constructor
        · intro h
          cases h
        · rintro ⟨_, hEq, hNot⟩
          cases Option.some.inj hEq
          exact False.elim (hNot hContains)
      · rw [ite_eq_right hSc]
        have hNoScript : ¬ ContainsScriptTag decoded.toList := fun hContains =>
          hSc ((containsScriptTagChars_iff decoded.toList).mpr hContains)
        constructor
        · intro h
          cases Except.ok.inj h
          exact ⟨hNoNul, rfl, hNoScript⟩
        · rintro ⟨_, hEq, _⟩
          cases Option.some.inj hEq
          rfl

theorem admitZeroJsFile_spec (path : String) (bytes : ByteArray) (text : String) :
    admitZeroJsFile path bytes = .ok text ↔
      (∀ ext ∈ forbiddenJsExtensions,
        ¬ ∃ pref, (pathBasenameChars path).map Char.toLower = pref ++ '.' :: ext.toList) ∧
      (0 : UInt8) ∉ bytes.data.toList ∧
      String.fromUTF8? bytes = some text ∧
      ¬ ContainsScriptTag text.toList := by
  unfold admitZeroJsFile
  by_cases hPath : hasForbiddenJsPath path = true
  · rw [ite_eq_left hPath]
    obtain ⟨ext, hMem, hSuff⟩ := (hasForbiddenJsPath_iff path).mp hPath
    constructor
    · intro h
      cases h
    · rintro ⟨hAll, _⟩
      exact False.elim (hAll ext hMem hSuff)
  · rw [ite_eq_right hPath]
    have hAll : ∀ ext ∈ forbiddenJsExtensions,
        ¬ ∃ pref, (pathBasenameChars path).map Char.toLower = pref ++ '.' :: ext.toList := by
      intro ext hMem hSuff
      exact hPath ((hasForbiddenJsPath_iff path).mpr ⟨ext, hMem, hSuff⟩)
    rw [admitZeroJsBytes_iff]
    exact ⟨fun h => ⟨hAll, h⟩, fun ⟨_, h⟩ => h⟩

end Acorn.Host.Viewer.Html
