module

public section

namespace AcornDocHygiene

@[expose] def isAsciiDigit (c : Char) : Bool :=
  '0' ≤ c && c ≤ '9'

@[expose] def isAsciiSpace (c : Char) : Bool :=
  c == ' ' || c == '\t' || c == '\n' || c == '\r'

@[expose] def splitOnCharAux (sep : Char) :
    List Char → List Char → List (List Char) → List (List Char)
  | [], cur, acc => (cur.reverse :: acc).reverse
  | c :: rest, cur, acc =>
    if c == sep then
      splitOnCharAux sep rest [] (cur.reverse :: acc)
    else
      splitOnCharAux sep rest (c :: cur) acc

@[expose] def splitOnChar (sep : Char) (cs : List Char) : List (List Char) :=
  splitOnCharAux sep cs [] []

@[expose] def stripTrailingCR (cs : List Char) : List Char :=
  (cs.reverse.dropWhile (· == '\r')).reverse

@[expose] def trimAsciiChars (cs : List Char) : List Char :=
  let noLead := cs.dropWhile isAsciiSpace
  (noLead.reverse.dropWhile isAsciiSpace).reverse

@[expose] def isAsciiSpaceTab (c : Char) : Bool :=
  c == ' ' || c == '\t'

@[expose] def isPrintableAscii (c : Char) : Bool :=
  '!' ≤ c && c ≤ '~'

@[expose] def isOwnerIdentChar (c : Char) : Bool :=
  ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z') || isAsciiDigit c || c == '-' || c == '_'

@[expose] def isEmailLocalChar (c : Char) : Bool :=
  isOwnerIdentChar c || c == '.' || c == '+'

@[expose] def isEmailDomainChar (c : Char) : Bool :=
  ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z') || isAsciiDigit c || c == '-' || c == '.'

@[expose] def isValidCodeowner (tok : List Char) : Bool :=
  match tok with
  | '@' :: rest =>
    match splitOnChar '/' rest with
    | [user] => !user.isEmpty && user.all isOwnerIdentChar
    | [org, team] =>
      !org.isEmpty && !team.isEmpty && org.all isOwnerIdentChar && team.all isOwnerIdentChar
    | _ => false
  | _ =>
    match splitOnChar '@' tok with
    | [loc, dom] =>
      let labels := splitOnChar '.' dom
      !loc.isEmpty && !dom.isEmpty &&
        loc.all isEmailLocalChar && dom.all isEmailDomainChar &&
        labels.length ≥ 2 && !(labels.any List.isEmpty)
    | _ => false

@[expose] def splitSpaceTabAux : List Char → List Char → List (List Char) → List (List Char)
  | [], [], acc => acc.reverse
  | [], cur, acc => (cur.reverse :: acc).reverse
  | c :: rest, cur, acc =>
    if isAsciiSpaceTab c then
      if cur.isEmpty then
        splitSpaceTabAux rest [] acc
      else
        splitSpaceTabAux rest [] (cur.reverse :: acc)
    else
      splitSpaceTabAux rest (c :: cur) acc

@[expose] def splitSpaceTab (cs : List Char) : List (List Char) :=
  splitSpaceTabAux cs [] []

@[expose] def doubleStarSeg : List Char := ['*', '*']

@[expose] def hasAdjacentStars : List Char → Bool
  | '*' :: '*' :: _ => true
  | _ :: rest => hasAdjacentStars rest
  | [] => false

@[expose] def hasWildcardChars (seg : List Char) : Bool :=
  seg.contains '*' || seg.contains '?'

@[expose] def isForbiddenPatternChar (c : Char) : Bool :=
  !isPrintableAscii c || c == '\\' || c == '[' || c == ']' || c == '{' || c == '}' || c == '#'

structure CodeownersPattern where
  lineNo : Nat
  raw : List Char
  anchored : Bool
  hasTrailingSlash : Bool
  segs : List (List Char)
  deriving DecidableEq

@[expose] def validatePatternSegs (lineNo : Nat) (pat : List Char) :
    List (List Char) → Except String Unit
  | [] => .ok ()
  | seg :: rest =>
    if seg.isEmpty then
      .error s!".github/CODEOWNERS:{lineNo}: empty path segment in pattern '{String.ofList pat}'"
    else if seg == ['.'] || seg == ['.', '.'] then
      .error s!".github/CODEOWNERS:{lineNo}: relative dot segment is forbidden in pattern '{String.ofList pat}'"
    else if hasAdjacentStars seg && seg != doubleStarSeg then
      .error s!".github/CODEOWNERS:{lineNo}: partial '**' segment is outside closed CODEOWNERS subset in '{String.ofList pat}'"
    else
      validatePatternSegs lineNo pat rest

@[expose] def parseCodeownersPattern (lineNo : Nat) (pat : List Char) :
    Except String CodeownersPattern :=
  if pat.isEmpty then
    .error s!".github/CODEOWNERS:{lineNo}: empty pattern"
  else if pat.head? == some '!' then
    .error s!".github/CODEOWNERS:{lineNo}: negated pattern '{String.ofList pat}' is unsupported by GitHub CODEOWNERS"
  else if pat.any isForbiddenPatternChar then
    .error s!".github/CODEOWNERS:{lineNo}: pattern '{String.ofList pat}' uses syntax outside closed CODEOWNERS subset"
  else
    let (hasLeadingSlash, afterLead) :=
      match pat with
      | '/' :: rest => (true, rest)
      | _ => (false, pat)
    let (hasTrailingSlash, body) :=
      match afterLead.reverse with
      | '/' :: restRev => (true, restRev.reverse)
      | _ => (false, afterLead)
    if body.isEmpty then
      .error s!".github/CODEOWNERS:{lineNo}: empty path body in pattern '{String.ofList pat}'"
    else
      let segs := splitOnChar '/' body
      match validatePatternSegs lineNo pat segs with
      | .error msg => .error msg
      | .ok () =>
        if hasTrailingSlash && segs.getLast? == some doubleStarSeg then
          .error s!".github/CODEOWNERS:{lineNo}: trailing '**/' is outside closed CODEOWNERS subset in '{String.ofList pat}'"
        else
          let anchored := hasLeadingSlash || segs.length > 1
          .ok { lineNo, raw := pat, anchored, hasTrailingSlash, segs }

@[expose] def parseCodeownersLinesLoop :
    List (List Char) → Nat → List CodeownersPattern → Except String (List CodeownersPattern)
  | [], _, acc =>
    if acc.isEmpty then
      .error ".github/CODEOWNERS: no ownership rules found"
    else
      .ok acc.reverse
  | rawLine :: rest, lineNo, acc =>
    let line := stripTrailingCR rawLine
    if (trimAsciiChars line).isEmpty then
      parseCodeownersLinesLoop rest (lineNo + 1) acc
    else if line.head?.any isAsciiSpaceTab then
      .error s!".github/CODEOWNERS:{lineNo}: unexpected leading whitespace"
    else if line.head? == some '#' then
      parseCodeownersLinesLoop rest (lineNo + 1) acc
    else
      match splitSpaceTab line with
      | [] => parseCodeownersLinesLoop rest (lineNo + 1) acc
      | pat :: restTokens =>
        let ownerTokens := restTokens.takeWhile fun tok => tok.head? != some '#'
        if ownerTokens.isEmpty then
          .error s!".github/CODEOWNERS:{lineNo}: ownership rule missing owner"
        else if !(ownerTokens.all isValidCodeowner) then
          .error s!".github/CODEOWNERS:{lineNo}: invalid owner token in CODEOWNERS rule"
        else
          match parseCodeownersPattern lineNo pat with
          | .error msg => .error msg
          | .ok rule => parseCodeownersLinesLoop rest (lineNo + 1) (rule :: acc)

@[expose] def parseCodeowners (text : String) : Except String (List CodeownersPattern) :=
  parseCodeownersLinesLoop (splitOnChar '\n' text.toList) 1 []

@[expose] def matchAtomChar (p c : Char) : Bool :=
  p == '?' || p == c

@[expose] def matchAtomExact : List Char → List Char → Bool
  | [], [] => true
  | p :: ps, c :: cs => matchAtomChar p c && matchAtomExact ps cs
  | _, _ => false

@[expose] def dropAtomPrefix : List Char → List Char → Option (List Char)
  | [], cs => some cs
  | _, [] => none
  | p :: ps, c :: cs =>
    if matchAtomChar p c then dropAtomPrefix ps cs else none

@[expose] def dropAtomSuffix (sfx cs : List Char) : Option (List Char) :=
  match dropAtomPrefix sfx.reverse cs.reverse with
  | some revRem => some revRem.reverse
  | none => none

@[expose] def findAtomAfter (chunk : List Char) : List Char → Option (List Char)
  | [] => if chunk.isEmpty then some [] else none
  | c :: cs =>
    match dropAtomPrefix chunk (c :: cs) with
    | some rem => some rem
    | none => findAtomAfter chunk cs

@[expose] def matchAtomChunks : List (List Char) → List Char → Bool
  | [], _ => true
  | chunk :: rest, cs =>
    match findAtomAfter chunk cs with
    | some rem => matchAtomChunks rest rem
    | none => false

@[expose] def matchSegment (pat seg : List Char) : Bool :=
  match splitOnChar '*' pat with
  | [] => seg.isEmpty
  | [only] => matchAtomExact only seg
  | first :: more =>
    match dropAtomPrefix first seg with
    | none => false
    | some rem =>
      match more.reverse with
      | [] => false
      | last :: midRev =>
        match dropAtomSuffix last rem with
        | none => false
        | some mid => matchAtomChunks midRev.reverse mid

@[expose] def splitOnDoubleStarAux :
    List (List Char) → List (List Char) → List (List (List Char)) → List (List (List Char))
  | [], cur, acc => (cur.reverse :: acc).reverse
  | seg :: rest, cur, acc =>
    if seg == doubleStarSeg then
      splitOnDoubleStarAux rest [] (cur.reverse :: acc)
    else
      splitOnDoubleStarAux rest (seg :: cur) acc

@[expose] def splitOnDoubleStar (segs : List (List Char)) : List (List (List Char)) :=
  splitOnDoubleStarAux segs [] []

@[expose] def matchSegRunExact : List (List Char) → List (List Char) → Bool
  | [], [] => true
  | p :: ps, s :: ss => matchSegment p s && matchSegRunExact ps ss
  | _, _ => false

@[expose] def dropSegRunPrefix : List (List Char) → List (List Char) → Option (List (List Char))
  | [], ss => some ss
  | _, [] => none
  | p :: ps, s :: ss =>
    if matchSegment p s then dropSegRunPrefix ps ss else none

@[expose] def dropSegRunSuffix (sfx ss : List (List Char)) : Option (List (List Char)) :=
  match dropSegRunPrefix sfx.reverse ss.reverse with
  | some revRem => some revRem.reverse
  | none => none

@[expose] def findSegRunAfter (run : List (List Char)) :
    List (List Char) → Option (List (List Char))
  | [] => if run.isEmpty then some [] else none
  | s :: ss =>
    match dropSegRunPrefix run (s :: ss) with
    | some rem => some rem
    | none => findSegRunAfter run ss

@[expose] def matchSegRunsRem :
    List (List (List Char)) → List (List Char) → Option (List (List Char))
  | [], ss => some ss
  | run :: rest, ss =>
    match findSegRunAfter run ss with
    | some rem => matchSegRunsRem rest rem
    | none => none

@[expose] def matchSegs (patSegs pathSegs : List (List Char)) : Bool :=
  match splitOnDoubleStar patSegs with
  | [] => pathSegs.isEmpty
  | [only] => matchSegRunExact only pathSegs
  | first :: more =>
    match dropSegRunPrefix first pathSegs with
    | none => false
    | some rem =>
      match more.reverse with
      | [] => false
      | last :: midRev =>
        if last.isEmpty then
          match matchSegRunsRem midRev.reverse rem with
          | some tail => !tail.isEmpty
          | none => false
        else
          match dropSegRunSuffix last rem with
          | none => false
          | some mid => (matchSegRunsRem midRev.reverse mid).isSome

@[expose] def matchesStrictPrefixLoop (patSegs : List (List Char)) :
    List (List Char) → List (List Char) → Bool
  | _, [] => false
  | _, [_] => false
  | revPrefix, s :: rest =>
    let nextRev := s :: revPrefix
    matchSegs patSegs nextRev.reverse || matchesStrictPrefixLoop patSegs nextRev rest

@[expose] def matchesStrictPrefix (patSegs fileSegs : List (List Char)) : Bool :=
  if !(patSegs.contains doubleStarSeg) then
    match dropSegRunPrefix patSegs fileSegs with
    | some (_ :: _) => true
    | _ => false
  else
    matchesStrictPrefixLoop patSegs [] fileSegs

@[expose] def matchesCodeownersPattern (pat : CodeownersPattern) (fileSegs : List (List Char)) :
    Bool :=
  if fileSegs.isEmpty then
    false
  else if pat.hasTrailingSlash then
    if pat.anchored then
      matchesStrictPrefix pat.segs fileSegs
    else
      match pat.segs with
      | [seg] => fileSegs.dropLast.any (matchSegment seg)
      | _ => false
  else
    let lastHasWildcard := match pat.segs.getLast? with
      | some s => hasWildcardChars s
      | none => false
    if lastHasWildcard then
      if pat.anchored then
        matchSegs pat.segs fileSegs
      else
        match pat.segs with
        | [seg] =>
          if seg == ['*'] || seg == doubleStarSeg then
            true
          else
            match fileSegs.getLast? with
            | some base => matchSegment seg base
            | none => false
        | _ => false
    else
      if pat.anchored then
        matchSegs pat.segs fileSegs || matchesStrictPrefix pat.segs fileSegs
      else
        match pat.segs with
        | [seg] => fileSegs.any (· == seg)
        | _ => false

@[expose] def validateDiffPathChars (cs : List Char) : Bool :=
  !cs.isEmpty &&
    cs.head? != some '/' &&
    cs.getLast? != some '/' &&
    !(cs.any fun c => c == '\n' || c == '\r' || c == Char.ofNat 0) &&
    !((splitOnChar '/' cs).any fun seg => seg.isEmpty || seg == ['.'] || seg == ['.', '.'])

@[expose] def parseAllCodeowners :
    List String → List CodeownersPattern → Except String (List CodeownersPattern)
  | [], acc => .ok acc
  | text :: rest, acc =>
    match parseCodeowners text with
    | .error msg => .error msg
    | .ok rules => parseAllCodeowners rest (acc ++ rules)

@[expose] def charsLt : List Char → List Char → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | c1 :: r1, c2 :: r2 =>
    if c1 == c2 then
      charsLt r1 r2
    else
      c1.toNat < c2.toNat

@[expose] def insertSortedUniqueEntry (cs : List Char) (path : String) :
    List (List Char × String) → List (List Char × String)
  | [] => [(cs, path)]
  | (ycs, yp) :: rest =>
    if cs == ycs then
      (ycs, yp) :: rest
    else if charsLt cs ycs then
      (cs, path) :: (ycs, yp) :: rest
    else
      (ycs, yp) :: insertSortedUniqueEntry cs path rest

@[expose] def filterCodeownersTouchedLoop (rules : List CodeownersPattern)
    (acc : List (List Char × String)) : List String → Except String (List String)
  | [] => .ok (acc.map Prod.snd)
  | path :: rest =>
    let cs := path.toList
    if !validateDiffPathChars cs then
      .error s!"codeowners-touched: malformed diff path '{path}'"
    else
      let segs := splitOnChar '/' cs
      if rules.any (fun r => matchesCodeownersPattern r segs) then
        if cs.any isAsciiSpace then
          .error s!"codeowners-touched: matched CODEOWNERS path contains whitespace: '{path}'"
        else
          filterCodeownersTouchedLoop rules (insertSortedUniqueEntry cs path acc) rest
      else
        filterCodeownersTouchedLoop rules acc rest

@[expose] def filterCodeownersTouched (codeownersTexts : List String)
    (changedPaths : List String) : Except String (List String) :=
  if codeownersTexts.isEmpty then
    .error "codeowners-touched: at least one CODEOWNERS input is required"
  else
    match parseAllCodeowners codeownersTexts [] with
    | .error msg => .error msg
    | .ok rules => filterCodeownersTouchedLoop rules [] changedPaths

@[expose] def natDecimalAux : Nat → Nat → List Char → List Char
  | 0, _, acc => acc
  | fuel + 1, n, acc =>
    let d := Char.ofNat ('0'.toNat + n % 10)
    if n < 10 then d :: acc else natDecimalAux fuel (n / 10) (d :: acc)

@[expose] def natDecimal (n : Nat) : String :=
  String.ofList (natDecimalAux (n + 1) n [])

@[expose] def joinSpace : List String → String
  | [] => ""
  | [s] => s
  | s :: rest => s ++ " " ++ joinSpace rest

@[expose] def formatCodeownersTouched (matched : List String) : String :=
  if matched.isEmpty then
    "codeowners_touched=0 none"
  else
    "codeowners_touched=" ++ natDecimal matched.length ++ " " ++ joinSpace matched

end AcornDocHygiene
