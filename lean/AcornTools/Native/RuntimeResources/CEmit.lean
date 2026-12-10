module

public import AcornTools.Native.RuntimeResources.Metrics

namespace AcornNativeRuntimeResources

public structure CEmitCounts where
  allocCtor : Nat := 0
  allocClosure : Nat := 0
  indirectApply : Nat := 0
  heapBox : Nat := 0
  deriving BEq, DecidableEq, Repr

private def isIdentChar (c : Char) : Bool :=
  c.isAlphanum || c == '_'

@[expose] public def isIdentByte (b : UInt8) : Bool :=
  (97 ≤ b && b ≤ 122) || (65 ≤ b && b ≤ 90) || (48 ≤ b && b ≤ 57) || b == 95

public def bytesMatchAtAux (bs pat : ByteArray) (pos : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | fuel + 1, k =>
    if hk : k < pat.size then
      if hp : pos + k < bs.size then
        if bs[pos + k] == pat[k] then bytesMatchAtAux bs pat pos fuel (k + 1) else false
      else false
    else true

@[expose] public def bytesMatchAt (bs pat : ByteArray) (pos : Nat) : Bool :=
  pos + pat.size ≤ bs.size && bytesMatchAtAux bs pat pos pat.size 0

private def bytesEqSlice (bs pat : ByteArray) (start stop : Nat) : Bool :=
  stop - start == pat.size && stop ≤ bs.size &&
    bytesMatchAtAux bs pat start pat.size 0

public def hasPrefix (s pfx : String) : Bool :=
  bytesMatchAt s.toByteArray pfx.toByteArray 0

private def leanPrefixBytes : ByteArray := "lean_".toByteArray
private def leanAllocCtorBytes : ByteArray := "lean_alloc_ctor".toByteArray
private def leanAllocClosureBytes : ByteArray := "lean_alloc_closure".toByteArray
private def leanApplyPrefixBytes : ByteArray := "lean_apply_".toByteArray
private def leanApplyMBytes : ByteArray := "lean_apply_m".toByteArray

@[expose] public def heapBoxCPrimitives : List String :=
  ["lean_box_uint64", "lean_box_usize", "lean_box_float", "lean_box_float32"]

private def heapBoxCPrimitiveBytes : Array ByteArray :=
  (heapBoxCPrimitives.map String.toByteArray).toArray

private def allAsciiDigitsSliceAux (bs : ByteArray) (stop : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | rem + 1, i =>
    if hi : i < stop then
      if hb : i < bs.size then
        let b := bs[i]
        if 48 ≤ b && b ≤ 57 then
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

public def isApplyToken (tok : String) : Bool :=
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

public def isLeanSliceBytes (bs : ByteArray) (start stop : Nat) : Bool :=
  stop ≤ bs.size && leanPrefixBytes.size ≤ stop - start &&
    bytesMatchAtAux bs leanPrefixBytes start leanPrefixBytes.size 0

@[expose] public def sliceToString (bs : ByteArray) (st en : Nat) : String :=
  (String.fromUTF8? (bs.extract st en)).getD ""

public def foldCallSpansAux {α : Type} (s : String) (bs : ByteArray)
    (f : α → Nat → Nat → α) : Nat → Nat → Option Nat → α → α
  | 0, _, _, acc => acc
  | fuel + 1, i, tokStart, acc =>
    if h : i < bs.size then
      let b := bs[i]
      if b < 128 then
        if isIdentByte b then
          let nextStart := match tokStart with | some _ => tokStart | none => some i
          foldCallSpansAux s bs f fuel (i + 1) nextStart acc
        else if b == 40 then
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

public def checkCallSpansAux (s : String) (bs : ByteArray)
    (f : Nat → Nat → Except String Unit) : Nat → Nat → Option Nat → Except String Unit
  | 0, _, _ => .ok ()
  | fuel + 1, i, tokStart =>
    if h : i < bs.size then
      let b := bs[i]
      if b < 128 then
        if isIdentByte b then
          let nextStart := match tokStart with | some _ => tokStart | none => some i
          checkCallSpansAux s bs f fuel (i + 1) nextStart
        else if b == 40 then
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

@[expose] public def scanCallTokens (source : String) : List String :=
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

private theorem byteArray_ext {a b : ByteArray} (hSize : a.size = b.size)
    (hGet : ∀ (i : Nat) (ha : i < a.size) (hb : i < b.size), a[i]'ha = b[i]'hb) :
    a = b := by
  cases a with
  | mk da =>
    cases b with
    | mk db =>
      congr 1
      exact Array.ext hSize (fun i h1 h2 => hGet i h1 h2)

public theorem fromUTF8?_some_toByteArray {a : ByteArray} {tok : String}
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

public theorem bytesMatchAtAux_eq_true_iff (bs pat : ByteArray) (pos : Nat) :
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
          48 ≤ bs[j]'(Nat.lt_of_lt_of_le hj hStop) ∧
            bs[j]'(Nat.lt_of_lt_of_le hj hStop) ≤ 57)
  | 0, start, hSum => by
    simp only [allAsciiDigitsSliceAux, true_iff]
    intro j hLe hj; omega
  | rem + 1, start, hSum => by
    have hi : start < stop := by omega
    have hb : start < bs.size := Nat.lt_of_lt_of_le hi hStop
    unfold allAsciiDigitsSliceAux
    simp only [hi, hb, ↓reduceDIte]
    by_cases hDig : (48 ≤ bs[start] && bs[start] ≤ 57) = true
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

public theorem isLeanSliceBytes_eq_hasPrefix_of_some {bs : ByteArray} {st en : Nat}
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

public theorem hasPrefix_empty_lean : hasPrefix "" "lean_" = false := by decide

public theorem hasPrefix_lean_of_head5 (s : String)
    (h : (match s.toByteArray.data.toList with
          | b0 :: b1 :: b2 :: b3 :: b4 :: _ =>
            b0 == 108 && b1 == 101 && b2 == 97 && b3 == 110 && b4 == 95
          | _ => false) = true) :
    hasPrefix s "lean_" = true := by
  unfold hasPrefix bytesMatchAt
  change (decide (0 + leanPrefixBytes.size ≤ s.toByteArray.size) &&
    bytesMatchAtAux s.toByteArray leanPrefixBytes 0 leanPrefixBytes.size 0) = true
  cases hL : s.toByteArray.data.toList with
  | nil => rw [hL] at h; cases h
  | cons b0 r1 =>
    cases r1 with
    | nil => rw [hL] at h; cases h
    | cons b1 r2 =>
      cases r2 with
      | nil => rw [hL] at h; cases h
      | cons b2 r3 =>
        cases r3 with
        | nil => rw [hL] at h; cases h
        | cons b3 r4 =>
          cases r4 with
          | nil => rw [hL] at h; cases h
          | cons b4 r5 =>
            rw [hL] at h
            simp only [Bool.and_eq_true, beq_iff_eq] at h
            rcases h with ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩
            have hLen5 : 5 ≤ s.toByteArray.size := by
              change 5 ≤ s.toByteArray.data.toList.length
              rw [hL]; simp
            have hPfxSz : leanPrefixBytes.size = 5 := by decide
            simp only [Nat.zero_add, hPfxSz, hLen5, decide_true, Bool.true_and]
            rw [bytesMatchAtAux_eq_true_iff s.toByteArray leanPrefixBytes 0 5 0 (by omega) (by omega)]
            intro j _ hj
            have hGet : s.toByteArray[0 + j]'(by omega) =
                s.toByteArray.data.toList[j]'(by change j < s.toByteArray.size; omega) := by
              simp only [Nat.zero_add]; rfl
            rw [hGet]
            have hJ : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
            rcases hJ with rfl | rfl | rfl | rfl | rfl
            · simp only [hL, List.getElem_cons_zero]; rfl
            · simp only [hL, List.getElem_cons_succ, List.getElem_cons_zero]; rfl
            · simp only [hL, List.getElem_cons_succ, List.getElem_cons_zero]; rfl
            · simp only [hL, List.getElem_cons_succ, List.getElem_cons_zero]; rfl
            · simp only [hL, List.getElem_cons_succ, List.getElem_cons_zero]; rfl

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
      have hDigEq :
          allAsciiDigitsSliceAux (bs.extract st en) (en - st)
            (en - st - (0 + leanApplyPrefixBytes.size)) (0 + leanApplyPrefixBytes.size) =
          allAsciiDigitsSliceAux bs en
            (en - (st + leanApplyPrefixBytes.size)) (st + leanApplyPrefixBytes.size) := by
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
      rw [hDigEq]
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
      have hLe : (bs[st + i]'(by omega)).toNat ≤ 57 := hD.2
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
      anyBytesEqSliceAux, Nat.zero_lt_succ, Nat.succ_lt_succ_iff, ↓reduceDIte, Bool.or_false,
      List.getElem_toArray, List.getElem_cons_zero, List.getElem_cons_succ]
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

public theorem isApplyToken_byte5 (tok : String) (h : isApplyToken tok = true) :
    ∃ (h5 : 5 < tok.toByteArray.size), tok.toByteArray[5]'h5 = 97 := by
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
    exact ⟨by decide, by decide⟩
  · simp only [hM, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨_, hLt⟩, hPfx⟩, _⟩
    have hSz11 : leanApplyPrefixBytes.size = 11 := by decide
    have hPfxAll := (bytesMatchAtAux_eq_true_iff tok.toByteArray leanApplyPrefixBytes 0
      leanApplyPrefixBytes.size 0 (by omega) (by omega)).mp hPfx
    have h5 : 5 < tok.toByteArray.size := by omega
    refine ⟨h5, ?_⟩
    have hByte := hPfxAll 5 (Nat.zero_le 5) (by omega)
    have hPat5 : leanApplyPrefixBytes[5]'(by decide) = 97 := by decide
    simpa [Nat.zero_add, hPat5] using hByte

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

public def countCEmitToken (acc : CEmitCounts) (tok : String) : CEmitCounts :=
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

public theorem countCEmit_eq_spec (cBody : String) :
    countCEmit cBody = (scanCallTokens cBody).foldl countCEmitToken {} := by
  unfold countCEmit scanCallTokens
  exact foldCallSpansAux_eq_foldl cBody cBody.toByteArray
    (countCEmitSpan cBody.toByteArray) countCEmitToken
    (fun acc st en hEn => countCEmitSpan_eq_token cBody.toByteArray acc st en hEn)
    (cBody.toByteArray.size + 1) 0 none {} []

public theorem checkCallSpansAux_ok_iff (s : String) (bs : ByteArray)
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

@[expose] public def scanAsciiCallBytesAux :
    List UInt8 → Option (List UInt8) → List (List UInt8) → List (List UInt8)
  | [], _, acc => acc
  | b :: rest, cur, acc =>
    if isIdentByte b then
      let nextCur := match cur with | some xs => some (b :: xs) | none => some [b]
      scanAsciiCallBytesAux rest nextCur acc
    else if b == 40 then
      match cur with
      | some xs => scanAsciiCallBytesAux rest none (xs.reverse :: acc)
      | none => scanAsciiCallBytesAux rest none acc
    else
      scanAsciiCallBytesAux rest none acc

private theorem byteArray_extract_toList_succ (bs : ByteArray) (st i : Nat)
    (hSt : st ≤ i) (hi : i < bs.size) :
    (bs.extract st (i + 1)).data.toList = (bs.extract st i).data.toList ++ [bs[i]'hi] := by
  have hSz1 : (bs.extract st (i + 1)).data.toList.length = i + 1 - st := by
    change (bs.extract st (i + 1)).size = i + 1 - st
    rw [ByteArray.size_extract, Nat.min_eq_left (by omega)]
  have hSz2 : (bs.extract st i).data.toList.length = i - st := by
    change (bs.extract st i).size = i - st
    rw [ByteArray.size_extract, Nat.min_eq_left (by omega)]
  apply List.ext_getElem
  · simp only [List.length_append, List.length_singleton]
    omega
  · intro k hk1 hk2
    have hkLt : k < i + 1 - st := by omega
    have hL : (bs.extract st (i + 1)).data.toList[k]'hk1 = bs[st + k]'(by omega) := by
      have hkB : k < (bs.extract st (i + 1)).size := hk1
      change (bs.extract st (i + 1))[k]'hkB = bs[st + k]'(by omega)
      exact ByteArray.getElem_extract (by omega)
    rw [hL]
    by_cases hLt : k < (bs.extract st i).data.toList.length
    · rw [List.getElem_append_left hLt]
      have hkLt2 : k < i - st := by omega
      have hkB2 : k < (bs.extract st i).size := hLt
      change bs[st + k]'(by omega) = (bs.extract st i)[k]'hkB2
      exact (ByteArray.getElem_extract (by omega)).symm
    · rw [List.getElem_append_right (Nat.le_of_not_lt hLt)]
      have hEq : k - (bs.extract st i).data.toList.length = 0 := by omega
      simp only [hEq, List.getElem_cons_zero]
      have hIdx : st + k = i := by omega
      simp [hIdx]

private theorem byteArray_extract_singleton_toList (bs : ByteArray) (i : Nat) (hi : i < bs.size) :
    (bs.extract i (i + 1)).data.toList = [bs[i]'hi] := by
  have h := byteArray_extract_toList_succ bs i i (Nat.le_refl i) hi
  have hEmpty : (bs.extract i i).data.toList = [] := by
    apply List.eq_nil_of_length_eq_zero
    change (bs.extract i i).size = 0
    rw [ByteArray.size_extract, Nat.min_eq_left (Nat.le_of_lt hi), Nat.sub_self]
  rw [hEmpty, List.nil_append] at h
  exact h

private theorem sliceToString_ascii_toList (bs : ByteArray) (st en : Nat)
    (hEn : en ≤ bs.size)
    (hAscii : ∀ (k : Nat) (hk : k < bs.size), (bs[k]'hk).toNat < 128) :
    (sliceToString bs st en).toByteArray.data.toList = (bs.extract st en).data.toList := by
  have hV : (bs.extract st en).IsValidUTF8 := by
    apply ascii_isValidUTF8
    intro k hk
    have hSz : (bs.extract st en).size = en - st := by
      rw [ByteArray.size_extract, Nat.min_eq_left hEn]
    rw [ByteArray.getElem_extract]
    exact hAscii (st + k) (by omega)
  unfold sliceToString String.fromUTF8?
  simp only [hV, ↓reduceDIte, Option.getD_some]
  rfl

private theorem foldCallSpansAux_eq_scanAscii (s : String) (bs : ByteArray)
    (hAscii : ∀ (k : Nat) (hk : k < bs.size), (bs[k]'hk).toNat < 128) :
    ∀ (fuel i : Nat) (tokStart : Option Nat) (cur : Option (List UInt8))
      (acc : List String),
      i + fuel = bs.size + 1 →
      (match tokStart, cur with
       | none, none => True
       | some st, some xs =>
         st ≤ i ∧ i ≤ bs.size ∧ (bs.extract st i).data.toList = xs.reverse
       | _, _ => False) →
      (foldCallSpansAux s bs (fun xs st en => sliceToString bs st en :: xs)
        fuel i tokStart acc).map (fun t => t.toByteArray.data.toList) =
        scanAsciiCallBytesAux (bs.data.toList.drop i) cur
          (acc.map fun t => t.toByteArray.data.toList)
  | 0, i, _, _, acc, hSum, _ => by
    have hDrop : bs.data.toList.drop i = [] := by
      apply List.drop_eq_nil_of_le
      change bs.size ≤ i
      omega
    rw [hDrop]
    rfl
  | fuel + 1, i, tokStart, cur, acc, hSum, hInv => by
    unfold foldCallSpansAux
    dsimp only
    split
    · rename_i hi
      have hDrop : bs.data.toList.drop i = bs[i]'hi :: bs.data.toList.drop (i + 1) :=
        List.drop_eq_getElem_cons (by simpa using hi)
      have hLt128 : bs[i]'hi < 128 := hAscii i hi
      rw [hDrop]
      simp only [hLt128, ↓reduceIte, scanAsciiCallBytesAux]
      by_cases hId : isIdentByte (bs[i]'hi) = true
      · simp only [hId, ↓reduceIte]
        cases tokStart with
        | none =>
          cases cur with
          | none =>
            exact foldCallSpansAux_eq_scanAscii s bs hAscii fuel (i + 1) (some i) (some [bs[i]'hi])
              acc (by omega) ⟨Nat.le_of_lt (Nat.lt_succ_self i), by omega,
                byteArray_extract_singleton_toList bs i hi⟩
          | some _ => exact False.elim hInv
        | some st =>
          cases cur with
          | none => exact False.elim hInv
          | some xs =>
            rcases hInv with ⟨hSt, _, hExt⟩
            refine foldCallSpansAux_eq_scanAscii s bs hAscii fuel (i + 1) (some st)
              (some (bs[i]'hi :: xs)) acc (by omega) ⟨by omega, by omega, ?_⟩
            rw [byteArray_extract_toList_succ bs st i hSt hi, hExt, List.reverse_cons]
      · simp only [hId, Bool.false_eq_true, ↓reduceIte]
        by_cases hLp : (bs[i]'hi == 40) = true
        · simp only [hLp, ↓reduceIte]
          cases tokStart with
          | none =>
            cases cur with
            | none =>
              exact foldCallSpansAux_eq_scanAscii s bs hAscii fuel (i + 1) none none acc
                (by omega) trivial
            | some _ => exact False.elim hInv
          | some st =>
            cases cur with
            | none => exact False.elim hInv
            | some xs =>
              rcases hInv with ⟨_, hLe, hExt⟩
              have hTok : (sliceToString bs st i).toByteArray.data.toList = xs.reverse := by
                rw [sliceToString_ascii_toList bs st i hLe hAscii, hExt]
              have ih := foldCallSpansAux_eq_scanAscii s bs hAscii fuel (i + 1) none none
                (sliceToString bs st i :: acc) (by omega) trivial
              simpa [List.map_cons, hTok] using ih
        · simp only [hLp, Bool.false_eq_true, ↓reduceIte]
          exact foldCallSpansAux_eq_scanAscii s bs hAscii fuel (i + 1) none none acc
            (by omega) trivial
    · rename_i hNotLt
      have hDrop : bs.data.toList.drop i = [] := by
        apply List.drop_eq_nil_of_le
        change bs.size ≤ i
        omega
      rw [hDrop]
      rfl

public theorem scanCallTokens_eq_of_ascii (s : String) (expected : List String)
    (hAscii : s.toByteArray.data.toList.all (fun b => b < 128) = true)
    (hEq : (scanAsciiCallBytesAux s.toByteArray.data.toList none []).reverse =
      expected.map (fun t => t.toByteArray.data.toList)) :
    scanCallTokens s = expected := by
  have hAll : ∀ (k : Nat) (hk : k < s.toByteArray.size), (s.toByteArray[k]'hk).toNat < 128 := by
    intro k hk
    have hMem : s.toByteArray[k]'hk ∈ s.toByteArray.data.toList :=
      List.getElem_mem (l := s.toByteArray.data.toList) (n := k) (by simpa using hk)
    have hB := List.all_eq_true.mp hAscii _ hMem
    exact of_decide_eq_true hB
  have hMap : (scanCallTokens s).map (fun t => t.toByteArray.data.toList) =
      expected.map (fun t => t.toByteArray.data.toList) := by
    unfold scanCallTokens
    rw [List.map_reverse, ← hEq]
    congr 1
    exact foldCallSpansAux_eq_scanAscii s s.toByteArray hAll
      (s.toByteArray.size + 1) 0 none none [] (by omega) trivial
  have hInj : Function.Injective (fun t : String => t.toByteArray.data.toList) := by
    intro a b h
    apply String.toByteArray_inj.mp
    cases ha : a.toByteArray with
    | mk da =>
      cases hb : b.toByteArray with
      | mk db =>
        cases da with
        | mk la =>
          cases db with
          | mk lb =>
            simp only [ha, hb] at h
            subst h
            rfl
  have hMapInj : ∀ (l1 l2 : List String),
      l1.map (fun t => t.toByteArray.data.toList) = l2.map (fun t => t.toByteArray.data.toList) →
      l1 = l2 := by
    intro l1
    induction l1 with
    | nil =>
      intro l2 h
      cases l2 with
      | nil => rfl
      | cons _ _ => cases h
    | cons x xs ih =>
      intro l2 h
      cases l2 with
      | nil => cases h
      | cons y ys =>
        simp only [List.map_cons, List.cons.injEq] at h
        rw [hInj h.1, ih ys h.2]
  exact hMapInj _ _ hMap

public theorem scanAsciiCallBytesAux_append_none (xs ys : List UInt8)
    (acc : List (List UInt8))
    (hEnds : xs.getLast? = some 59) :
    scanAsciiCallBytesAux (xs ++ ys) none acc =
      scanAsciiCallBytesAux ys none (scanAsciiCallBytesAux xs none acc) := by
  suffices hGen : ∀ (zs : List UInt8) (cur : Option (List UInt8)) (a : List (List UInt8)),
      zs.getLast? = some 59 →
      scanAsciiCallBytesAux (zs ++ ys) cur a =
        scanAsciiCallBytesAux ys none (scanAsciiCallBytesAux zs cur a) from
    hGen xs none acc hEnds
  intro zs
  induction zs with
  | nil => intro _ _ h; simp at h
  | cons b rest ih =>
    intro cur a hLast
    cases rest with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hLast
      subst hLast
      simp only [List.cons_append, List.nil_append, scanAsciiCallBytesAux]
      rfl
    | cons b2 rest2 =>
      have hRestLast : (b2 :: rest2).getLast? = some 59 := by
        simpa [List.getLast?_cons_cons] using hLast
      simp only [List.cons_append, scanAsciiCallBytesAux]
      split
      · exact ih _ a hRestLast
      · split
        · cases cur with
          | some xs => exact ih none (xs.reverse :: a) hRestLast
          | none => exact ih none a hRestLast
        · exact ih none a hRestLast

public theorem string_append_bytes_toList (a b : String) :
    (a ++ b).toByteArray.data.toList =
      a.toByteArray.data.toList ++ b.toByteArray.data.toList := by
  change (a.toByteArray ++ b.toByteArray).data.toList = _
  simp

public theorem selfCheck_c_correspondence :
    let irStatic := extractStaticCounts syntheticBranchHeapBody
    let cGood := "lean_alloc_ctor(1, 2, 0); lean_alloc_closure((void*)f, 3, 2); lean_apply_1(x, y);"
    let cExtraCtor := cGood ++ " lean_alloc_ctor(0, 1, 0);"
    let cExtraBox := cGood ++ " lean_box_uint64(x);"
    (checkCEmitCorrespondence "f" irStatic (countCEmit cGood)).isOk = true ∧
    (checkCEmitCorrespondence "f" irStatic (countCEmit cExtraCtor)).isOk = false ∧
    (checkCEmitCorrespondence "f" irStatic (countCEmit cExtraBox)).isOk = false := by
  intro irStatic cGood cExtraCtor cExtraBox
  dsimp only [irStatic, cExtraCtor, cExtraBox]
  rw [extractStaticCounts_syntheticBranchHeapBody]
  have hGoodAscii : cGood.toByteArray.data.toList.all (fun b => b < 128) = true := by
    decide
  have hGoodEnd : cGood.toByteArray.data.toList.getLast? = some 59 := by
    decide
  have hGoodScanRaw :
      scanAsciiCallBytesAux cGood.toByteArray.data.toList none [] =
        ["lean_apply_1".toByteArray.data.toList,
         "lean_alloc_closure".toByteArray.data.toList,
         "lean_alloc_ctor".toByteArray.data.toList] := by
    decide
  have hScanGood : scanCallTokens cGood =
      ["lean_alloc_ctor", "lean_alloc_closure", "lean_apply_1"] :=
    scanCallTokens_eq_of_ascii cGood _ hGoodAscii (by rw [hGoodScanRaw]; rfl)
  have hScanExtraCtor : scanCallTokens (cGood ++ " lean_alloc_ctor(0, 1, 0);") =
      ["lean_alloc_ctor", "lean_alloc_closure", "lean_apply_1", "lean_alloc_ctor"] := by
    apply scanCallTokens_eq_of_ascii
    · rw [string_append_bytes_toList, List.all_append, hGoodAscii]
      decide
    · rw [string_append_bytes_toList, scanAsciiCallBytesAux_append_none _ _ _ hGoodEnd,
        hGoodScanRaw]
      decide
  have hScanExtraBox : scanCallTokens (cGood ++ " lean_box_uint64(x);") =
      ["lean_alloc_ctor", "lean_alloc_closure", "lean_apply_1", "lean_box_uint64"] := by
    apply scanCallTokens_eq_of_ascii
    · rw [string_append_bytes_toList, List.all_append, hGoodAscii]
      decide
    · rw [string_append_bytes_toList, scanAsciiCallBytesAux_append_none _ _ _ hGoodEnd,
        hGoodScanRaw]
      decide
  rw [countCEmit_eq_spec cGood, countCEmit_eq_spec (cGood ++ " lean_alloc_ctor(0, 1, 0);"),
    countCEmit_eq_spec (cGood ++ " lean_box_uint64(x);"),
    hScanGood, hScanExtraCtor, hScanExtraBox]
  decide

end AcornNativeRuntimeResources
