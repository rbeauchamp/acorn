module

public import Std.Data.TreeMap.Basic
public import AcornTools.Native.IRCheck
public import AcornTools.Native.RuntimeResources.Metrics
public import AcornTools.Native.RuntimeResources.CEmit

namespace AcornNativeRuntimeResources
open AcornNativeIRCheck

public structure StaticConstCounts where
  ctorObjs : Nat := 0
  closureObjs : Nat := 0
  duplicate : Bool := false
  deriving BEq, DecidableEq, Repr

private def staticCtorPrefixBytes : ByteArray := "static const lean_ctor_object ".toByteArray
private def staticClosurePrefixBytes : ByteArray := "static const lean_closure_object ".toByteArray
private def eqSpaceBytes : ByteArray := " = ".toByteArray
private def immortalRcBytes : ByteArray := ".m_rc = 0".toByteArray

private def findNewlineByteAux (bs : ByteArray) : Nat → Nat → Nat
  | 0, i => i
  | fuel + 1, i =>
    if h : i < bs.size then
      if bs[i] == 10 then i else findNewlineByteAux bs fuel (i + 1)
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

private def indexCStaticConstsAux (bs : ByteArray) :
    Nat → Nat →
    Std.TreeMap String Unit compare →
    Std.TreeMap String StaticConstCounts compare →
    Std.TreeMap String StaticConstCounts compare
  | 0, _, _, counts => counts
  | fuel + 1, pos, seen, counts =>
    if hPos : pos < bs.size then
      let lineEnd := findNewlineByte bs pos
      let (seen', counts') :=
        if bs[pos] == 115 then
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
                bytesMatchAt bs eqSpaceBytes identEnd &&
                sliceContainsBytes bs immortalRcBytes identEnd lineEnd then
              let ident := sliceToString bs identStart identEnd
              match stripStaticValueSuffix ident with
              | some stem => recordStaticConst isCtor ident stem seen counts
              | none => (seen, counts)
            else (seen, counts)
          | none => (seen, counts)
        else (seen, counts)
      if lineEnd < bs.size then
        indexCStaticConstsAux bs fuel (lineEnd + 1) seen' counts'
      else counts'
    else counts

public def indexCStaticConsts (cSource : String) : Std.TreeMap String StaticConstCounts compare :=
  let bs := cSource.toByteArray
  indexCStaticConstsAux bs (bs.size + 1) 0 {} {}

@[expose] public def hasDuplicateCFn (cIndex : CFunctionIndex) (cSym : String) : Bool :=
  match cIndex.exported.get? cSym, cIndex.staticFns.get? cSym with
  | some .duplicate, _ => true
  | _, some .duplicate => true
  | some (.unique _), some (.unique _) => true
  | _, _ => false

@[expose] public def checkMissingCFunctionEmit (symbol stem : String) (paramsEmpty : Bool)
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

private def listDropWhileNotNewline : List UInt8 → Nat → Nat
  | [], i => i
  | b :: rest, i => if b == 10 then i else listDropWhileNotNewline rest (i + 1)

private def listPrefixEq : List UInt8 → List UInt8 → Bool
  | [], _ => true
  | _ :: _, [] => false
  | p :: ps, b :: bs => if b == p then listPrefixEq ps bs else false

private def listScanIdent : List UInt8 → Nat → Nat → Nat
  | [], _, i => i
  | b :: rest, rem, i =>
    match rem with
    | 0 => i
    | rem' + 1 => if isIdentByte b then listScanIdent rest rem' (i + 1) else i

private def listContainsPat : List UInt8 → List UInt8 → Nat → Bool
  | _, _, 0 => false
  | xs, pat, rem + 1 =>
    if listPrefixEq pat xs then true
    else
      match xs with
      | [] => false
      | _ :: rest => listContainsPat rest pat rem

private theorem findNewlineByteAux_eq_list (bs : ByteArray) :
    ∀ (rem i : Nat), i + rem = bs.size + 1 →
      findNewlineByteAux bs rem i = listDropWhileNotNewline (bs.data.toList.drop i) i
  | 0, i, hSum => by
    have hNil : bs.data.toList.drop i = [] := List.drop_eq_nil_of_le (by change bs.size ≤ i; omega)
    rw [hNil]; rfl
  | rem + 1, i, hSum => by
    unfold findNewlineByteAux
    split
    · rename_i hi
      rw [List.drop_eq_getElem_cons (by simpa using hi)]
      have hGet : bs.data.toList[i]'(by simpa using hi) = bs[i]'hi := rfl
      simp only [listDropWhileNotNewline, hGet]
      split
      · rfl
      · exact findNewlineByteAux_eq_list bs rem (i + 1) (by omega)
    · rename_i hNotLt
      have hNil : bs.data.toList.drop i = [] := List.drop_eq_nil_of_le (by change bs.size ≤ i; omega)
      rw [hNil]; rfl

private theorem listPrefixEq_iff (pat xs : List UInt8) :
    listPrefixEq pat xs = true ↔
      ∃ (hLen : pat.length ≤ xs.length),
        ∀ (j : Nat) (hj : j < pat.length), xs[j]'(Nat.lt_of_lt_of_le hj hLen) = pat[j]'hj := by
  induction pat generalizing xs with
  | nil =>
    simp only [listPrefixEq, List.length_nil, true_iff]
    exact ⟨Nat.zero_le _, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  | cons p ps ih =>
    cases xs with
    | nil =>
      simp only [listPrefixEq, Bool.false_eq_true, List.length_cons, List.length_nil, false_iff]
      rintro ⟨hLen, _⟩
      omega
    | cons x rest =>
      simp only [listPrefixEq]
      by_cases hEq : (x == p) = true
      · simp only [hEq, ↓reduceIte, ih rest, List.length_cons]
        have hxp : x = p := beq_iff_eq.mp hEq
        constructor
        · rintro ⟨hLen, hAll⟩
          refine ⟨by omega, ?_⟩
          intro j hj
          cases j with
          | zero => exact hxp
          | succ j' => exact hAll j' (by omega)
        · rintro ⟨hLen, hAll⟩
          refine ⟨by omega, ?_⟩
          intro j hj
          exact hAll (j + 1) (by omega)
      · simp only [hEq, Bool.false_eq_true, ↓reduceIte, false_iff]
        rintro ⟨_, hAll⟩
        exact hEq (beq_iff_eq.mpr (hAll 0 (by simp)))

private theorem bytesMatchAt_eq_listPrefixEq (bs pat : ByteArray) (pos : Nat)
    (hPatPos : 0 < pat.size) :
    bytesMatchAt bs pat pos = listPrefixEq pat.data.toList (bs.data.toList.drop pos) := by
  rw [Bool.eq_iff_iff, listPrefixEq_iff]
  unfold bytesMatchAt
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.length_drop]
  have hPatLen : pat.data.toList.length = pat.size := rfl
  have hBsLen : bs.data.toList.length = bs.size := rfl
  constructor
  · rintro ⟨hFit, hMatch⟩
    have hAll := (bytesMatchAtAux_eq_true_iff bs pat pos pat.size 0 (by omega) hFit).mp hMatch
    refine ⟨by omega, ?_⟩
    intro j hj
    rw [List.getElem_drop]
    exact hAll j (Nat.zero_le j) (by omega)
  · rintro ⟨hLen, hAll⟩
    have hFit : pos + pat.size ≤ bs.size := by omega
    refine ⟨hFit, ?_⟩
    rw [bytesMatchAtAux_eq_true_iff bs pat pos pat.size 0 (by omega) hFit]
    intro j _ hj
    have h := hAll j (by omega)
    rw [List.getElem_drop] at h
    exact h

private theorem scanIdentEndAux_eq_list (bs : ByteArray) (stop : Nat) (hStop : stop ≤ bs.size) :
    ∀ (rem i : Nat), i + rem = stop + 1 →
      scanIdentEndAux bs stop rem i = listScanIdent (bs.data.toList.drop i) (stop - i) i
  | 0, i, hSum => by
    have h0 : stop - i = 0 := by omega
    cases hD : bs.data.toList.drop i with
    | nil => rfl
    | cons _ _ => simp [scanIdentEndAux, listScanIdent, h0]
  | rem + 1, i, hSum => by
    unfold scanIdentEndAux
    split
    · rename_i hi
      have hbi : i < bs.size := Nat.lt_of_lt_of_le hi hStop
      simp only [hbi, ↓reduceDIte]
      rw [List.drop_eq_getElem_cons (by simpa using hbi)]
      have hGet : bs.data.toList[i]'(by simpa using hbi) = bs[i]'hbi := rfl
      have hSub : stop - i = (stop - (i + 1)) + 1 := by omega
      rw [hSub]
      simp only [listScanIdent, hGet]
      split
      · exact scanIdentEndAux_eq_list bs stop hStop rem (i + 1) (by omega)
      · rfl
    · rename_i hNotLt
      have h0 : stop - i = 0 := by omega
      cases hD : bs.data.toList.drop i with
      | nil => rfl
      | cons _ _ => simp [listScanIdent, h0]

private theorem sliceContainsBytesAux_eq_list (bs pat : ByteArray) (stop : Nat)
    (hPatPos : 0 < pat.size) :
    ∀ (rem i : Nat), i + rem = stop + 1 →
      sliceContainsBytesAux bs pat stop rem i =
        listContainsPat (bs.data.toList.drop i) pat.data.toList (stop + 1 - pat.size - i) := by
  intro rem
  induction rem with
  | zero =>
    intro i hSum
    have h0 : stop + 1 - pat.size - i = 0 := by omega
    rw [h0]
    simp only [sliceContainsBytesAux, listContainsPat]
  | succ rem ih =>
    intro i hSum
    unfold sliceContainsBytesAux
    by_cases hFit : i + pat.size ≤ stop
    · simp only [hFit, ↓reduceIte, bytesMatchAt_eq_listPrefixEq bs pat i hPatPos]
      have hPos : stop + 1 - pat.size - i = (stop + 1 - pat.size - (i + 1)) + 1 := by omega
      rw [hPos]
      unfold listContainsPat
      by_cases hHit : listPrefixEq pat.data.toList (bs.data.toList.drop i) = true
      · simp only [hHit, ↓reduceIte]
      · simp only [hHit, Bool.false_eq_true, ↓reduceIte]
        by_cases hIn : i < bs.size
        · rw [List.drop_eq_getElem_cons (by simpa using hIn)]
          exact ih (i + 1) (by omega)
        · have hNil : bs.data.toList.drop i = [] :=
            List.drop_eq_nil_of_le (by change bs.size ≤ i; omega)
          rw [hNil]
          have hNextNil : bs.data.toList.drop (i + 1) = [] :=
            List.drop_eq_nil_of_le (by change bs.size ≤ i + 1; omega)
          have hIh := ih (i + 1) (by omega)
          rw [hNextNil] at hIh
          rw [hIh]
          cases hRem : stop + 1 - pat.size - (i + 1) with
          | zero => simp only [listContainsPat]
          | succ n =>
            simp only [listContainsPat]
            cases hPat : pat.data.toList with
            | nil =>
              have hP0 : listPrefixEq [] (bs.data.toList.drop i) = true := rfl
              rw [hPat] at hHit
              exact absurd hP0 hHit
            | cons _ _ => rfl
    · simp only [hFit, ↓reduceIte]
      have h0 : stop + 1 - pat.size - i = 0 := by omega
      rw [h0]
      simp only [listContainsPat]

private def indexCStaticConstsListAux (bs : ByteArray) :
    Nat → Nat → List UInt8 →
    Std.TreeMap String Unit compare →
    Std.TreeMap String StaticConstCounts compare →
    Std.TreeMap String StaticConstCounts compare
  | 0, _, _, _, counts => counts
  | _, _, [], _, counts => counts
  | fuel + 1, pos, b :: rest, seen, counts =>
    let lineEnd := listDropWhileNotNewline (b :: rest) pos
    let (seen', counts') :=
      if b == 115 then
        let kind? : Option (Bool × Nat) :=
          if listPrefixEq staticCtorPrefixBytes.data.toList (b :: rest) then
            some (true, pos + staticCtorPrefixBytes.size)
          else if listPrefixEq staticClosurePrefixBytes.data.toList (b :: rest) then
            some (false, pos + staticClosurePrefixBytes.size)
          else none
        match kind? with
        | some (isCtor, identStart) =>
          let afterPfx := (b :: rest).drop (identStart - pos)
          let identEnd := listScanIdent afterPfx (lineEnd - identStart) identStart
          let afterIdent := (b :: rest).drop (identEnd - pos)
          if identStart < identEnd &&
              listPrefixEq eqSpaceBytes.data.toList afterIdent &&
              listContainsPat afterIdent immortalRcBytes.data.toList
                (lineEnd + 1 - immortalRcBytes.size - identEnd) then
            let ident := sliceToString bs identStart identEnd
            match stripStaticValueSuffix ident with
            | some stem => recordStaticConst isCtor ident stem seen counts
            | none => (seen, counts)
          else (seen, counts)
        | none => (seen, counts)
      else (seen, counts)
    if lineEnd < bs.size then
      indexCStaticConstsListAux bs fuel (lineEnd + 1) ((b :: rest).drop (lineEnd + 1 - pos))
        seen' counts'
    else counts'

private theorem findNewlineByteAux_le (bs : ByteArray) :
    ∀ (rem i : Nat), i ≤ bs.size → findNewlineByteAux bs rem i ≤ bs.size
  | 0, _, h => h
  | rem + 1, i, h => by
    unfold findNewlineByteAux
    split
    · rename_i hi
      split
      · exact Nat.le_of_lt hi
      · exact findNewlineByteAux_le bs rem (i + 1) hi
    · exact h

private theorem findNewlineByteAux_ge (bs : ByteArray) :
    ∀ (rem i : Nat), i ≤ findNewlineByteAux bs rem i
  | 0, _ => Nat.le_refl _
  | rem + 1, i => by
    unfold findNewlineByteAux
    split
    · split
      · exact Nat.le_refl _
      · exact Nat.le_trans (Nat.le_succ i) (findNewlineByteAux_ge bs rem (i + 1))
    · exact Nat.le_refl _

private theorem scanIdentEndAux_ge (bs : ByteArray) (stop : Nat) :
    ∀ (rem i : Nat), i ≤ scanIdentEndAux bs stop rem i
  | 0, _ => Nat.le_refl _
  | rem + 1, i => by
    unfold scanIdentEndAux
    split
    · split
      · split
        · exact Nat.le_trans (Nat.le_succ i) (scanIdentEndAux_ge bs stop rem (i + 1))
        · exact Nat.le_refl _
      · exact Nat.le_refl _
    · exact Nat.le_refl _

private theorem indexCStaticConstsAux_eq_list (bs : ByteArray) :
    ∀ (fuel pos : Nat) (seen : Std.TreeMap String Unit compare)
      (counts : Std.TreeMap String StaticConstCounts compare),
      bs.size ≤ pos + fuel →
      indexCStaticConstsAux bs fuel pos seen counts =
        indexCStaticConstsListAux bs fuel pos (bs.data.toList.drop pos) seen counts
  | 0, _, _, _, _ => rfl
  | fuel + 1, pos, seen, counts, hSum => by
    unfold indexCStaticConstsAux
    split
    · rename_i hPos
      have hDrop : bs.data.toList.drop pos = bs[pos]'hPos :: bs.data.toList.drop (pos + 1) :=
        List.drop_eq_getElem_cons (l := bs.data.toList) (i := pos) (by simpa using hPos)
      rw [hDrop]
      simp only [indexCStaticConstsListAux]
      have hLineEq : findNewlineByte bs pos =
          listDropWhileNotNewline (bs[pos]'hPos :: bs.data.toList.drop (pos + 1)) pos := by
        rw [← hDrop]
        exact findNewlineByteAux_eq_list bs (bs.size - pos + 1) pos (by omega)
      have hLineLe : findNewlineByte bs pos ≤ bs.size :=
        findNewlineByteAux_le bs (bs.size - pos + 1) pos (Nat.le_of_lt hPos)
      have hLineGe : pos ≤ findNewlineByte bs pos :=
        findNewlineByteAux_ge bs (bs.size - pos + 1) pos
      have hCtorEq : bytesMatchAt bs staticCtorPrefixBytes pos =
          listPrefixEq staticCtorPrefixBytes.data.toList
            (bs[pos]'hPos :: bs.data.toList.drop (pos + 1)) := by
        rw [← hDrop]; exact bytesMatchAt_eq_listPrefixEq bs staticCtorPrefixBytes pos (by decide)
      have hClosEq : bytesMatchAt bs staticClosurePrefixBytes pos =
          listPrefixEq staticClosurePrefixBytes.data.toList
            (bs[pos]'hPos :: bs.data.toList.drop (pos + 1)) := by
        rw [← hDrop]; exact bytesMatchAt_eq_listPrefixEq bs staticClosurePrefixBytes pos (by decide)
      have hPairEq :
          (if bs[pos]'hPos == 115 then
            let kind? : Option (Bool × Nat) :=
              if bytesMatchAt bs staticCtorPrefixBytes pos then
                some (true, pos + staticCtorPrefixBytes.size)
              else if bytesMatchAt bs staticClosurePrefixBytes pos then
                some (false, pos + staticClosurePrefixBytes.size)
              else none
            match kind? with
            | some (isCtor, identStart) =>
              let identEnd := scanIdentEndAux bs (findNewlineByte bs pos)
                (findNewlineByte bs pos - identStart + 1) identStart
              if identStart < identEnd &&
                  bytesMatchAt bs eqSpaceBytes identEnd &&
                  sliceContainsBytes bs immortalRcBytes identEnd (findNewlineByte bs pos) then
                let ident := sliceToString bs identStart identEnd
                match stripStaticValueSuffix ident with
                | some stem => recordStaticConst isCtor ident stem seen counts
                | none => (seen, counts)
              else (seen, counts)
            | none => (seen, counts)
          else (seen, counts)) =
          (if bs[pos]'hPos == 115 then
            let kind? : Option (Bool × Nat) :=
              if listPrefixEq staticCtorPrefixBytes.data.toList
                  (bs[pos]'hPos :: bs.data.toList.drop (pos + 1)) then
                some (true, pos + staticCtorPrefixBytes.size)
              else if listPrefixEq staticClosurePrefixBytes.data.toList
                  (bs[pos]'hPos :: bs.data.toList.drop (pos + 1)) then
                some (false, pos + staticClosurePrefixBytes.size)
              else none
            match kind? with
            | some (isCtor, identStart) =>
              let afterPfx := (bs[pos]'hPos :: bs.data.toList.drop (pos + 1)).drop (identStart - pos)
              let identEnd := listScanIdent afterPfx
                (listDropWhileNotNewline (bs[pos]'hPos :: bs.data.toList.drop (pos + 1)) pos - identStart)
                identStart
              let afterIdent := (bs[pos]'hPos :: bs.data.toList.drop (pos + 1)).drop (identEnd - pos)
              if identStart < identEnd &&
                  listPrefixEq eqSpaceBytes.data.toList afterIdent &&
                  listContainsPat afterIdent immortalRcBytes.data.toList
                    (listDropWhileNotNewline (bs[pos]'hPos :: bs.data.toList.drop (pos + 1)) pos +
                      1 - immortalRcBytes.size - identEnd) then
                let ident := sliceToString bs identStart identEnd
                match stripStaticValueSuffix ident with
                | some stem => recordStaticConst isCtor ident stem seen counts
                | none => (seen, counts)
              else (seen, counts)
            | none => (seen, counts)
          else (seen, counts)) := by
        rw [hCtorEq, hClosEq, ← hLineEq]
        by_cases hS : (bs[pos]'hPos == 115) = true
        · simp only [hS, ↓reduceIte]
          have hBranch : ∀ (isCtor : Bool) (identStart : Nat), pos ≤ identStart →
              (let identEnd := scanIdentEndAux bs (findNewlineByte bs pos)
                (findNewlineByte bs pos - identStart + 1) identStart
              if identStart < identEnd &&
                  bytesMatchAt bs eqSpaceBytes identEnd &&
                  sliceContainsBytes bs immortalRcBytes identEnd (findNewlineByte bs pos) then
                let ident := sliceToString bs identStart identEnd
                match stripStaticValueSuffix ident with
                | some stem => recordStaticConst isCtor ident stem seen counts
                | none => (seen, counts)
              else (seen, counts)) =
              (let afterPfx := (bs[pos]'hPos :: bs.data.toList.drop (pos + 1)).drop (identStart - pos)
              let identEnd := listScanIdent afterPfx (findNewlineByte bs pos - identStart) identStart
              let afterIdent := (bs[pos]'hPos :: bs.data.toList.drop (pos + 1)).drop (identEnd - pos)
              if identStart < identEnd &&
                  listPrefixEq eqSpaceBytes.data.toList afterIdent &&
                  listContainsPat afterIdent immortalRcBytes.data.toList
                    (findNewlineByte bs pos + 1 - immortalRcBytes.size - identEnd) then
                let ident := sliceToString bs identStart identEnd
                match stripStaticValueSuffix ident with
                | some stem => recordStaticConst isCtor ident stem seen counts
                | none => (seen, counts)
              else (seen, counts)) := by
            intro isCtor identStart hStartGe
            have hAfterPfx :
                (bs[pos]'hPos :: bs.data.toList.drop (pos + 1)).drop (identStart - pos) =
                  bs.data.toList.drop identStart := by
              rw [← hDrop, List.drop_drop]
              congr 1; omega
            have hEndEq :
                scanIdentEndAux bs (findNewlineByte bs pos)
                  (findNewlineByte bs pos - identStart + 1) identStart =
                listScanIdent (bs.data.toList.drop identStart)
                  (findNewlineByte bs pos - identStart) identStart := by
              by_cases hSL : identStart ≤ findNewlineByte bs pos
              · exact scanIdentEndAux_eq_list bs (findNewlineByte bs pos) hLineLe
                  (findNewlineByte bs pos - identStart + 1) identStart (by omega)
              · have hSub0 : findNewlineByte bs pos - identStart = 0 := by omega
                rw [hSub0]
                unfold scanIdentEndAux
                simp only [Nat.not_lt.mpr (Nat.le_of_not_ge hSL), ↓reduceDIte]
                cases hD : bs.data.toList.drop identStart with
                | nil => rfl
                | cons _ _ => rfl
            rw [hAfterPfx]
            dsimp only
            rw [← hEndEq]
            generalize hEndDef : scanIdentEndAux bs (findNewlineByte bs pos)
              (findNewlineByte bs pos - identStart + 1) identStart = identEnd
            have hEndGe : identStart ≤ identEnd := by
              rw [← hEndDef]
              exact scanIdentEndAux_ge bs (findNewlineByte bs pos) _ identStart
            have hAfterIdent :
                (bs[pos]'hPos :: bs.data.toList.drop (pos + 1)).drop (identEnd - pos) =
                  bs.data.toList.drop identEnd := by
              rw [← hDrop, List.drop_drop]
              congr 1; omega
            rw [hAfterIdent, bytesMatchAt_eq_listPrefixEq bs eqSpaceBytes identEnd (by decide)]
            by_cases hLtEnd : identStart < identEnd
            · simp only [hLtEnd, decide_true, Bool.true_and]
              have hEndLe : identEnd ≤ findNewlineByte bs pos := by
                have hLeAux : ∀ (rem i : Nat), i ≤ findNewlineByte bs pos →
                    scanIdentEndAux bs (findNewlineByte bs pos) rem i ≤ findNewlineByte bs pos := by
                  intro rem
                  induction rem with
                  | zero => intro i h; exact h
                  | succ r ih =>
                    intro i h
                    unfold scanIdentEndAux
                    split
                    · rename_i hlt
                      split
                      · split
                        · exact ih (i + 1) hlt
                        · exact h
                      · exact h
                    · exact h
                have hStartLe : identStart ≤ findNewlineByte bs pos := by
                  by_cases h : identStart ≤ findNewlineByte bs pos
                  · exact h
                  · have hGt : findNewlineByte bs pos < identStart := Nat.lt_of_not_ge h
                    have hSub0 : findNewlineByte bs pos - identStart = 0 := by omega
                    have hEqS : identEnd = identStart := by
                      rw [← hEndDef, hSub0]
                      unfold scanIdentEndAux
                      simp only [Nat.not_lt.mpr (Nat.le_of_lt hGt), ↓reduceDIte]
                    omega
                rw [← hEndDef]
                exact hLeAux _ identStart hStartLe
              have hSliceEq :
                  sliceContainsBytes bs immortalRcBytes identEnd (findNewlineByte bs pos) =
                    listContainsPat (bs.data.toList.drop identEnd) immortalRcBytes.data.toList
                      (findNewlineByte bs pos + 1 - immortalRcBytes.size - identEnd) :=
                sliceContainsBytesAux_eq_list bs immortalRcBytes (findNewlineByte bs pos) (by decide)
                  (findNewlineByte bs pos - identEnd + 1) identEnd (by omega)
              rw [hSliceEq]
            · simp [hLtEnd]
          by_cases hC1 : listPrefixEq staticCtorPrefixBytes.data.toList
              (bs[pos]'hPos :: bs.data.toList.drop (pos + 1)) = true
          · simp only [hC1, ↓reduceIte]
            exact hBranch true (pos + staticCtorPrefixBytes.size) (Nat.le_add_right _ _)
          · simp only [hC1, Bool.false_eq_true, ↓reduceIte]
            by_cases hC2 : listPrefixEq staticClosurePrefixBytes.data.toList
                (bs[pos]'hPos :: bs.data.toList.drop (pos + 1)) = true
            · simp only [hC2, ↓reduceIte]
              exact hBranch false (pos + staticClosurePrefixBytes.size) (Nat.le_add_right _ _)
            · simp only [hC2, Bool.false_eq_true, ↓reduceIte]
        · simp [hS]
      rw [hPairEq, ← hLineEq]
      split
      · rename_i hLineLt
        have hNextDrop :
            (bs[pos]'hPos :: bs.data.toList.drop (pos + 1)).drop
              (findNewlineByte bs pos + 1 - pos) =
            bs.data.toList.drop (findNewlineByte bs pos + 1) := by
          rw [← hDrop, List.drop_drop]
          congr 1; omega
        rw [hNextDrop]
        exact indexCStaticConstsAux_eq_list bs fuel (findNewlineByte bs pos + 1) _ _ (by omega)
      · rfl
    · rename_i hNotLt
      have hNil : bs.data.toList.drop pos = [] :=
        List.drop_eq_nil_of_le (by change bs.size ≤ pos; omega)
      rw [hNil]; rfl

private theorem indexCStaticConsts_eq_list (cSource : String) :
    indexCStaticConsts cSource =
      indexCStaticConstsListAux cSource.toByteArray (cSource.toByteArray.size + 1) 0
        cSource.toByteArray.data.toList {} {} := by
  unfold indexCStaticConsts
  simpa [List.drop_zero] using indexCStaticConstsAux_eq_list cSource.toByteArray
    (cSource.toByteArray.size + 1) 0 {} {} (by omega)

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
  dsimp only
  have hCtor : indexCStaticConsts "static const lean_ctor_object f_value = {.m_rc = 0};\n" =
      (∅ : Std.TreeMap String StaticConstCounts compare).insert "f" { ctorObjs := 1 } := by
    rw [indexCStaticConsts_eq_list]
    rfl
  have hClos : indexCStaticConsts "static const lean_closure_object g_value = {.m_rc = 0};\n" =
      (∅ : Std.TreeMap String StaticConstCounts compare).insert "g" { closureObjs := 1 } := by
    rw [indexCStaticConsts_eq_list]
    rfl
  have hNested : indexCStaticConsts
      ("static const lean_ctor_object n_value_aux_0 = {.m_rc = 0};\n" ++
        "static const lean_ctor_object n_value = {.m_rc = 0};\n") =
      (∅ : Std.TreeMap String StaticConstCounts compare).insert "n" { ctorObjs := 2 } := by
    rw [indexCStaticConsts_eq_list]
    rfl
  rw [hCtor, hClos, hNested]
  decide

end AcornNativeRuntimeResources
