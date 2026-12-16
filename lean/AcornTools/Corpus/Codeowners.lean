module

public import AcornTools.Corpus.CodeownersMatch

public section

namespace AcornDocHygiene

@[expose] def toAsciiLower (c : Char) : Char :=
  if 'A' ≤ c && c ≤ 'Z' then Char.ofNat (c.toNat + 32) else c

@[expose] def startsWithChars : List Char → List Char → Bool
  | [], _ => true
  | _, [] => false
  | p :: ps, c :: cs => p == c && startsWithChars ps cs

@[expose] def endsWithChars (sfx cs : List Char) : Bool :=
  startsWithChars sfx.reverse cs.reverse

@[expose] def docsDirChars : List Char := ['d', 'o', 'c', 's']

@[expose] def adrDirChars : List Char := ['a', 'd', 'r']

@[expose] def mdExtChars : List Char := ['.', 'm', 'd']

@[expose] def markdownExtChars : List Char := ['.', 'm', 'a', 'r', 'k', 'd', 'o', 'w', 'n']

@[expose] def isMarkdownFileChars (name : List Char) : Bool :=
  let lower := name.map toAsciiLower
  endsWithChars mdExtChars lower || endsWithChars markdownExtChars lower

inductive ScannedLine where
  | fenceOpen (lineNo : Nat) (kind : Char)
  | fenceClose (lineNo : Nat)
  | visible (lineNo : Nat) (chars : List Char)
  deriving DecidableEq

@[expose] def stripUpTo3Spaces : Nat → List Char → Option (List Char)
  | n, ' ' :: rest => if n < 3 then stripUpTo3Spaces (n + 1) rest else none
  | _, rest => some rest

@[expose] def countChar (c : Char) : List Char → Nat × List Char
  | x :: rest =>
    if x == c then
      let (n, tail) := countChar c rest
      (n + 1, tail)
    else
      (0, x :: rest)
  | [] => (0, [])

@[expose] def parseFenceOpen (cs : List Char) : Option (Char × Nat) :=
  match stripUpTo3Spaces 0 cs with
  | some (ch :: rest) =>
    if ch == '`' || ch == '~' then
      let (extra, tail) := countChar ch rest
      let width := extra + 1
      if width ≥ 3 && (ch == '~' || !tail.contains '`') then
        some (ch, width)
      else
        none
    else
      none
  | _ => none

@[expose] def isFenceClose (kind : Char) (minWidth : Nat) (cs : List Char) : Bool :=
  match stripUpTo3Spaces 0 cs with
  | some (ch :: rest) =>
    if ch == kind then
      let (extra, tail) := countChar ch rest
      let width := extra + 1
      width ≥ minWidth && tail.all (fun c => c == ' ' || c == '\t')
    else
      false
  | _ => false

@[expose] def stripHtmlCommentsAux : Bool → List Char → List Char → Bool × List Char
  | false, [], acc => (false, acc.reverse)
  | true, [], acc => (true, acc.reverse)
  | false, '<' :: '!' :: '-' :: '-' :: rest, acc =>
    stripHtmlCommentsAux true rest acc
  | false, c :: rest, acc =>
    stripHtmlCommentsAux false rest (c :: acc)
  | true, '-' :: '-' :: '>' :: rest, acc =>
    stripHtmlCommentsAux false rest acc
  | true, _ :: rest, acc =>
    stripHtmlCommentsAux true rest acc

@[expose] def scanMarkdownLoop (path : String) :
    List (List Char) → Nat → Option (Char × Nat) → Bool → List ScannedLine →
      Except String (List ScannedLine)
  | [], _, fence, inComment, acc =>
    if inComment then
      .error s!"{path}: unterminated HTML comment"
    else if fence.isSome then
      .error s!"{path}: unterminated fenced code block"
    else
      .ok acc.reverse
  | rawLine :: rest, lineNo, fence, inComment, acc =>
    let line := stripTrailingCR rawLine
    match fence with
    | some (kind, minWidth) =>
      if isFenceClose kind minWidth line then
        scanMarkdownLoop path rest (lineNo + 1) none inComment (.fenceClose lineNo :: acc)
      else
        scanMarkdownLoop path rest (lineNo + 1) (some (kind, minWidth)) inComment acc
    | none =>
      if !inComment then
        match parseFenceOpen line with
        | some (kind, width) =>
          scanMarkdownLoop path rest (lineNo + 1) (some (kind, width)) false
            (.fenceOpen lineNo kind :: acc)
        | none =>
          let (nextComment, cleanChars) := stripHtmlCommentsAux false line []
          scanMarkdownLoop path rest (lineNo + 1) none nextComment
            (.visible lineNo cleanChars :: acc)
      else
        let (nextComment, cleanChars) := stripHtmlCommentsAux true line []
        scanMarkdownLoop path rest (lineNo + 1) none nextComment
          (.visible lineNo cleanChars :: acc)

@[expose] def scanMarkdownLines (path : String) (text : String) :
    Except String (List ScannedLine) :=
  scanMarkdownLoop path (splitOnChar '\n' text.toList) 1 none false []

private def skipClosingBackticks (need cur : Nat) : List Char → Option (List Char)
  | [] => if cur == need then some [] else none
  | '`' :: rest => skipClosingBackticks need (cur + 1) rest
  | c :: rest =>
    if cur == need then some (c :: rest) else skipClosingBackticks need 0 rest

private def skipToLinkClose (parenDepth : Nat) (quote? : Option Char) :
    List Char → Option (List Char)
  | [] => none
  | '\\' :: _ :: rest => skipToLinkClose parenDepth quote? rest
  | c :: rest =>
    match quote? with
    | some q =>
      if c == q then
        skipToLinkClose parenDepth none rest
      else
        skipToLinkClose parenDepth (some q) rest
    | none =>
      if c == ')' then
        if parenDepth == 0 then
          some rest
        else
          skipToLinkClose (parenDepth - 1) none rest
      else if c == '(' then
        skipToLinkClose (parenDepth + 1) none rest
      else if c == '"' || c == '\'' then
        skipToLinkClose parenDepth (some c) rest
      else
        skipToLinkClose parenDepth none rest

private def parseAngleDestAux : List Char → List Char → Option (List Char × List Char)
  | [], _ => none
  | '\n' :: _, _ => none
  | '\r' :: _, _ => none
  | '<' :: _, _ => none
  | '>' :: rest, acc => some (acc.reverse, rest)
  | c :: rest, acc => parseAngleDestAux rest (c :: acc)

private def parseBareDestAux (depth : Nat) :
    List Char → List Char → Except String (List Char × List Char)
  | [], _ => .error "docs/review-protocol.md: unterminated inline link"
  | '(' :: rest, acc => parseBareDestAux (depth + 1) rest ('(' :: acc)
  | ')' :: rest, acc =>
    if depth == 0 then
      .ok (acc.reverse, rest)
    else
      parseBareDestAux (depth - 1) rest (')' :: acc)
  | c :: rest, acc =>
    if isAsciiSpace c then
      if depth == 0 then
        match skipToLinkClose 0 none rest with
        | some afterParen => .ok (acc.reverse, afterParen)
        | none => .error "docs/review-protocol.md: unterminated inline link"
      else
        .error "docs/review-protocol.md: malformed inline link destination"
    else
      parseBareDestAux depth rest (c :: acc)

private def parseInlineDest (cs : List Char) :
    Except String (Option (List Char) × List Char) :=
  let trimmed := cs.dropWhile isAsciiSpace
  match trimmed with
  | ')' :: rest => .ok (none, rest)
  | '<' :: rest =>
    match parseAngleDestAux rest [] with
    | none => .error "docs/review-protocol.md: malformed angle-bracket link destination"
    | some (dest, afterGt) =>
      match skipToLinkClose 0 none afterGt with
      | some afterParen => .ok (some dest, afterParen)
      | none => .error "docs/review-protocol.md: unterminated inline link"
  | _ =>
    match parseBareDestAux 0 trimmed [] with
    | .error msg => .error msg
    | .ok (dest, afterParen) => .ok (some dest, afterParen)

private def scanInlineLinksLoop :
    Nat → List Char → List (List Char) → Except String (List (List Char))
  | _, [], acc => .ok acc.reverse
  | 0, _, _ => .error "docs/review-protocol.md: inline link scanner fuel exhausted"
  | fuel + 1, '\\' :: _ :: rest, acc =>
    scanInlineLinksLoop fuel rest acc
  | fuel + 1, '`' :: rest, acc =>
    let (extra, afterOpen) := countChar '`' rest
    match skipClosingBackticks (extra + 1) 0 afterOpen with
    | some afterClose => scanInlineLinksLoop fuel afterClose acc
    | none => scanInlineLinksLoop fuel afterOpen acc
  | fuel + 1, ']' :: '(' :: rest, acc =>
    match parseInlineDest rest with
    | .error msg => .error msg
    | .ok (some dest, afterParen) => scanInlineLinksLoop fuel afterParen (dest :: acc)
    | .ok (none, afterParen) => scanInlineLinksLoop fuel afterParen acc
  | fuel + 1, _ :: rest, acc =>
    scanInlineLinksLoop fuel rest acc

private def extractInlineLinks (cs : List Char) : Except String (List (List Char)) :=
  scanInlineLinksLoop (cs.length + 1) cs []

private def joinLinesNewline : List (List Char) → List Char
  | [] => []
  | [line] => line
  | line :: rest => line ++ ('\n' :: joinLinesNewline rest)

private def flushInlineBlock (curRev acc : List (List Char)) :
    Except String (List (List Char)) :=
  if curRev.isEmpty then
    .ok acc
  else
    match extractInlineLinks (joinLinesNewline curRev.reverse) with
    | .error msg => .error msg
    | .ok links => .ok (acc ++ links)

private def extractInlineBlocksLoop :
    List ScannedLine → List (List Char) → List (List Char) → Except String (List (List Char))
  | [], curRev, acc => flushInlineBlock curRev acc
  | .visible _ chars :: rest, curRev, acc =>
    if (trimAsciiChars chars).isEmpty then
      match flushInlineBlock curRev acc with
      | .error msg => .error msg
      | .ok acc' => extractInlineBlocksLoop rest [] acc'
    else
      extractInlineBlocksLoop rest (chars :: curRev) acc
  | _ :: rest, curRev, acc =>
    match flushInlineBlock curRev acc with
    | .error msg => .error msg
    | .ok acc' => extractInlineBlocksLoop rest [] acc'

private def parseRefLabelAux : List Char → List Char → Option (List Char × List Char)
  | [], _ => none
  | '[' :: _, _ => none
  | '\\' :: c :: rest, acc => parseRefLabelAux rest (c :: '\\' :: acc)
  | ']' :: ':' :: rest, acc =>
    if (trimAsciiChars acc).isEmpty then none else some (acc.reverse, rest)
  | ']' :: _, _ => none
  | c :: rest, acc => parseRefLabelAux rest (c :: acc)

private def parseRefDestToken (cs : List Char) : Except String (Option (List Char)) :=
  let trimmed := cs.dropWhile isAsciiSpaceTab
  match trimmed with
  | [] => .ok none
  | '<' :: rest =>
    match parseAngleDestAux rest [] with
    | some (dest, _) => .ok (some dest)
    | none => .error "docs/review-protocol.md: malformed angle-bracket reference link destination"
  | _ =>
    let dest := trimmed.takeWhile fun c => !isAsciiSpace c
    if dest.isEmpty then .ok none else .ok (some dest)

private def tryParseRefDefHead (chars : List Char) : Option (List Char) :=
  match stripUpTo3Spaces 0 chars with
  | some ('[' :: afterBracket) =>
    match parseRefLabelAux afterBracket [] with
    | some (_, afterColon) => some afterColon
    | none => none
  | _ => none

private def extractRefLinksLoop :
    List ScannedLine → Bool → List (List Char) → Except String (List (List Char))
  | [], _, acc => .ok acc.reverse
  | .visible _ chars :: rest, pendingRef, acc =>
    match tryParseRefDefHead chars with
    | some afterColon =>
      match parseRefDestToken afterColon with
      | .error msg => .error msg
      | .ok (some dest) => extractRefLinksLoop rest false (dest :: acc)
      | .ok none => extractRefLinksLoop rest true acc
    | none =>
      if pendingRef then
        match parseRefDestToken chars with
        | .error msg => .error msg
        | .ok (some dest) => extractRefLinksLoop rest false (dest :: acc)
        | .ok none => extractRefLinksLoop rest false acc
      else
        extractRefLinksLoop rest false acc
  | _ :: rest, _, acc => extractRefLinksLoop rest false acc

private def containsSublistChars (needle : List Char) : List Char → Bool
  | [] => needle.isEmpty
  | c :: rest => startsWithChars needle (c :: rest) || containsSublistChars needle rest

private def adrSlashChars : List Char := ['a', 'd', 'r', '/']

private def slashAdrSlashChars : List Char := ['/', 'a', 'd', 'r', '/']

private def bslashAdrBslashChars : List Char := ['\\', 'a', 'd', 'r', '\\']

private def adrPct2fChars : List Char := ['a', 'd', 'r', '%', '2', 'f']

private def pct2fAdrChars : List Char := ['%', '2', 'f', 'a', 'd', 'r']

private def mentionsAdrChars (cs : List Char) : Bool :=
  let lower := cs.map toAsciiLower
  startsWithChars adrSlashChars lower ||
    containsSublistChars slashAdrSlashChars lower ||
    containsSublistChars bslashAdrBslashChars lower ||
    containsSublistChars adrPct2fChars lower ||
    containsSublistChars pct2fAdrChars lower

private def hasUriScheme : List Char → Bool
  | [] => false
  | ':' :: _ => true
  | '/' :: _ => false
  | _ :: rest => hasUriScheme rest

private def resolveRelativeSegs : List (List Char) → List (List Char) → Option (List (List Char))
  | revStack, [] => some revStack.reverse
  | revStack, seg :: rest =>
    if seg == ['.'] then
      resolveRelativeSegs revStack rest
    else if seg == ['.', '.'] then
      match revStack with
      | [] => none
      | _ :: parent => resolveRelativeSegs parent rest
    else
      resolveRelativeSegs (seg :: revStack) rest

private def joinSlashChars : List (List Char) → String
  | [] => ""
  | [seg] => String.ofList seg
  | seg :: rest => String.ofList seg ++ "/" ++ joinSlashChars rest

private def resolveAdrLinkTarget (rawDest : List Char) :
    Except String (Option (List (List Char))) :=
  let pathChars := rawDest.takeWhile fun c => c != '#' && c != '?'
  if pathChars.isEmpty || hasUriScheme pathChars then
    .ok none
  else if pathChars.contains '\\' || pathChars.contains '%' then
    if mentionsAdrChars pathChars then
      .error s!"docs/review-protocol.md: unsupported escaped or encoded ADR link: {String.ofList rawDest}"
    else
      .ok none
  else
    let (baseRev, relChars) :=
      match pathChars with
      | '/' :: rest => ([], rest)
      | _ => ([docsDirChars], pathChars)
    let rawSegs := splitOnChar '/' relChars
    let hasTrailingEmpty := rawSegs.getLast? == some []
    let segsToCheck := if hasTrailingEmpty then rawSegs.dropLast else rawSegs
    if segsToCheck.any List.isEmpty then
      if mentionsAdrChars pathChars then
        .error s!"docs/review-protocol.md: malformed ADR link path: {String.ofList rawDest}"
      else
        .ok none
    else
      match resolveRelativeSegs baseRev segsToCheck with
      | none =>
        if mentionsAdrChars pathChars then
          .error s!"docs/review-protocol.md: ADR link escapes repository root: {String.ofList rawDest}"
        else
          .ok none
      | some resolved =>
        match resolved with
        | dir :: sub :: tail =>
          let dirLower := dir.map toAsciiLower
          let subLower := sub.map toAsciiLower
          if dirLower == docsDirChars && subLower == adrDirChars && !tail.isEmpty then
            match tail.getLast? with
            | some fileName =>
              if isMarkdownFileChars fileName then
                if hasTrailingEmpty then
                  .error s!"docs/review-protocol.md: malformed trailing slash on ADR link: {String.ofList rawDest}"
                else if dir != docsDirChars || sub != adrDirChars then
                  .error s!"docs/review-protocol.md: non-canonical case in ADR link: {String.ofList rawDest}"
                else
                  .ok (some resolved)
              else
                .ok none
            | none => .ok none
          else
            .ok none
        | _ => .ok none

private def extractAdrTargetsLoop :
    List (List Char) → List (List (List Char)) → Except String (List (List (List Char)))
  | [], seen => .ok seen.reverse
  | rawDest :: rest, seen =>
    match resolveAdrLinkTarget rawDest with
    | .error msg => .error msg
    | .ok none => extractAdrTargetsLoop rest seen
    | .ok (some targetSegs) =>
      let nextSeen := if seen.contains targetSegs then seen else targetSegs :: seen
      extractAdrTargetsLoop rest nextSeen

private def parseCodeownersChars (chars : List Char) : Except String (List CodeownersPattern) :=
  parseCodeownersLinesLoop (splitOnChar '\n' chars) 1 []

private def extractReviewProtocolAdrTargetsChars (chars : List Char) :
    Except String (List (List (List Char))) :=
  match scanMarkdownLoop "docs/review-protocol.md" (splitOnChar '\n' chars) 1 none false [] with
  | .error msg => .error msg
  | .ok scanned =>
    match extractInlineBlocksLoop scanned [] [] with
    | .error msg => .error msg
    | .ok inlineLinks =>
      match extractRefLinksLoop scanned false [] with
      | .error msg => .error msg
      | .ok refLinks => extractAdrTargetsLoop (inlineLinks ++ refLinks) []

private def extractReviewProtocolAdrTargets (text : String) :
    Except String (List (List (List Char))) :=
  extractReviewProtocolAdrTargetsChars text.toList

private theorem extractReviewProtocolAdrTargets_eq_chars (text : String) :
    extractReviewProtocolAdrTargets text = extractReviewProtocolAdrTargetsChars text.toList := rfl

private def checkCodeownersTrackedRules (trackedSegs : List (List (List Char))) :
    List CodeownersPattern → Except String Unit
  | [] => .ok ()
  | rule :: rest =>
    if trackedSegs.any (matchesCodeownersPattern rule) then
      checkCodeownersTrackedRules trackedSegs rest
    else
      .error s!".github/CODEOWNERS:{rule.lineNo}: pattern '{String.ofList rule.raw}' matches zero tracked files"

private def checkAdrTargetsCovered (trackedSegs : List (List (List Char)))
    (rules : List CodeownersPattern) : List (List (List Char)) → Except String Unit
  | [] => .ok ()
  | targetSegs :: rest =>
    if !trackedSegs.contains targetSegs then
      .error s!"docs/review-protocol.md: linked ADR is not tracked: {joinSlashChars targetSegs}"
    else if rules.any (fun r => matchesCodeownersPattern r targetSegs) then
      checkAdrTargetsCovered trackedSegs rules rest
    else
      .error s!".github/CODEOWNERS: linked review-protocol ADR is uncovered: {joinSlashChars targetSegs}"

private def reviewProtocolNameChars : List Char :=
  ['r', 'e', 'v', 'i', 'e', 'w', '-', 'p', 'r', 'o', 't', 'o', 'c', 'o', 'l', '.', 'm', 'd']

private def reviewProtocolSegs : List (List Char) :=
  [docsDirChars, reviewProtocolNameChars]

private def checkCodeownersSegsChars (trackedSegs : List (List (List Char)))
    (codeownersChars reviewProtocolChars : List Char) : Except String Unit :=
  match parseCodeownersChars codeownersChars with
  | .error msg => .error msg
  | .ok rules =>
    match checkCodeownersTrackedRules trackedSegs rules with
    | .error msg => .error msg
    | .ok () =>
      if !trackedSegs.contains reviewProtocolSegs then
        .error "doc-hygiene: missing tracked file: docs/review-protocol.md"
      else if !(rules.any fun r => matchesCodeownersPattern r reviewProtocolSegs) then
        .error ".github/CODEOWNERS: docs/review-protocol.md is uncovered by CODEOWNERS"
      else
        match extractReviewProtocolAdrTargetsChars reviewProtocolChars with
        | .error msg => .error msg
        | .ok adrTargets => checkAdrTargetsCovered trackedSegs rules adrTargets

private def checkCodeownersSegs (trackedSegs : List (List (List Char))) (codeowners : String)
    (reviewProtocol : String) : Except String Unit :=
  checkCodeownersSegsChars trackedSegs codeowners.toList reviewProtocol.toList

private theorem checkCodeownersSegs_eq_chars (trackedSegs : List (List (List Char)))
    (codeowners reviewProtocol : String) :
    checkCodeownersSegs trackedSegs codeowners reviewProtocol =
      checkCodeownersSegsChars trackedSegs codeowners.toList reviewProtocol.toList := rfl

def checkCodeownersCore (tracked : List String) (codeowners : String)
    (reviewProtocol : String) : Except String Unit :=
  checkCodeownersSegs (tracked.map fun path => splitOnChar '/' path.toList) codeowners reviewProtocol

private theorem checkCodeownersCore_eq_chars (tracked : List String)
    (codeowners reviewProtocol : String) :
    checkCodeownersCore tracked codeowners reviewProtocol =
      checkCodeownersSegsChars (tracked.map fun path => splitOnChar '/' path.toList)
        codeowners.toList reviewProtocol.toList := rfl

private def matchRuleTest (pat path : String) : Bool :=
  match parseCodeownersPattern 1 pat.toList with
  | .ok rule => matchesCodeownersPattern rule (splitOnChar '/' path.toList)
  | .error _ => false

private theorem selfCheck_codeowners_charConstants :
    String.ofList docsDirChars = "docs" ∧
    String.ofList adrDirChars = "adr" ∧
    String.ofList mdExtChars = ".md" ∧
    String.ofList markdownExtChars = ".markdown" ∧
    String.ofList adrSlashChars = "adr/" ∧
    String.ofList slashAdrSlashChars = "/adr/" ∧
    String.ofList bslashAdrBslashChars = "\\adr\\" ∧
    String.ofList adrPct2fChars = "adr%2f" ∧
    String.ofList pct2fAdrChars = "%2fadr" ∧
    String.ofList reviewProtocolNameChars = "review-protocol.md" :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem selfCheck_codeowners_valid_and_stale :
    let tracked := ["a/x.sh", "docs/review-protocol.md", "docs/adr/5.md", "docs/adr/7.md"]
    let proto := "[5](adr/5.md#d) [7](./adr/7.md \"t\")"
    let coValid := "# c\r\n/a/ @u\r\n/docs/review-protocol.md @u @o/t # n\n/docs/adr/5.md @u\n/docs/adr/7.md e@a.b"
    (checkCodeownersCore tracked coValid proto).isOk = true ∧
    (checkCodeownersCore tracked "/docs/adr/9.md @u" proto).isOk = false := by
  dsimp only
  have hT1 : ("a/x.sh").toList = ['a', '/', 'x', '.', 's', 'h'] := String.toList_ofList
  have hT2 : ("docs/review-protocol.md").toList = docsDirChars ++ '/' :: reviewProtocolNameChars :=
    String.toList_ofList
  have hT3 : ("docs/adr/5.md").toList = docsDirChars ++ '/' :: adrDirChars ++ ['/', '5', '.', 'm', 'd'] :=
    String.toList_ofList
  have hT4 : ("docs/adr/7.md").toList = docsDirChars ++ '/' :: adrDirChars ++ ['/', '7', '.', 'm', 'd'] :=
    String.toList_ofList
  have hProto : ("[5](adr/5.md#d) [7](./adr/7.md \"t\")").toList =
      ['[', '5', ']', '('] ++ adrSlashChars ++ ['5', '.', 'm', 'd', '#', 'd', ')', ' ', '[', '7', ']', '(', '.', '/'] ++
        adrSlashChars ++ ['7', '.', 'm', 'd', ' ', '"', 't', '"', ')'] :=
    String.toList_ofList
  have hCoValid :
      ("# c\r\n/a/ @u\r\n/docs/review-protocol.md @u @o/t # n\n/docs/adr/5.md @u\n/docs/adr/7.md e@a.b").toList =
        ['#', ' ', 'c', '\r', '\n', '/', 'a', '/', ' ', '@', 'u', '\r', '\n', '/'] ++
          docsDirChars ++ '/' :: reviewProtocolNameChars ++
          [' ', '@', 'u', ' ', '@', 'o', '/', 't', ' ', '#', ' ', 'n', '\n', '/'] ++
          docsDirChars ++ '/' :: adrDirChars ++ ['/', '5', '.', 'm', 'd', ' ', '@', 'u', '\n', '/'] ++
          docsDirChars ++ '/' :: adrDirChars ++ ['/', '7', '.', 'm', 'd', ' ', 'e', '@', 'a', '.', 'b'] :=
    String.toList_ofList
  have hCoStale : ("/docs/adr/9.md @u").toList =
      '/' :: docsDirChars ++ '/' :: adrDirChars ++ ['/', '9', '.', 'm', 'd', ' ', '@', 'u'] :=
    String.toList_ofList
  rw [checkCodeownersCore_eq_chars, checkCodeownersCore_eq_chars,
    List.map_cons, List.map_cons, List.map_cons, List.map_cons, List.map_nil,
    hT1, hT2, hT3, hT4, hProto, hCoValid, hCoStale]
  decide +kernel

private theorem selfCheck_codeowners_uncovered_adr :
    let trackedSegs := [
      reviewProtocolSegs,
      [docsDirChars, adrDirChars, ['5', '.', 'm', 'd']],
      [docsDirChars, adrDirChars, ['7', '.', 'm', 'd']]
    ]
    (checkCodeownersSegs trackedSegs "/docs/review-protocol.md @u\n/docs/adr/5.md @u"
      "[7](adr/7.md)").isOk = false ∧
    (checkCodeownersSegs trackedSegs "docs/* @u" "[5](adr/5.md)").isOk = false ∧
    (checkCodeownersSegs trackedSegs "/docs/adr/ @u" "").isOk = false ∧
    (checkCodeownersSegs trackedSegs "/docs/review-protocol.md @u\n/docs/adr/ @u"
      "[9](adr/9.md)").isOk = false := by
  dsimp only
  have hC1 : ("/docs/review-protocol.md @u\n/docs/adr/5.md @u").toList =
      '/' :: docsDirChars ++ '/' :: reviewProtocolNameChars ++ [' ', '@', 'u', '\n', '/'] ++
        docsDirChars ++ '/' :: adrDirChars ++ ['/', '5', '.', 'm', 'd', ' ', '@', 'u'] :=
    String.toList_ofList
  have hC2 : ("docs/* @u").toList = docsDirChars ++ ['/', '*', ' ', '@', 'u'] :=
    String.toList_ofList
  have hC3 : ("/docs/adr/ @u").toList = '/' :: docsDirChars ++ '/' :: adrDirChars ++ ['/', ' ', '@', 'u'] :=
    String.toList_ofList
  have hC4 : ("/docs/review-protocol.md @u\n/docs/adr/ @u").toList =
      '/' :: docsDirChars ++ '/' :: reviewProtocolNameChars ++ [' ', '@', 'u', '\n', '/'] ++
        docsDirChars ++ '/' :: adrDirChars ++ ['/', ' ', '@', 'u'] :=
    String.toList_ofList
  have hP7 : ("[7](adr/7.md)").toList = ['[', '7', ']', '('] ++ adrSlashChars ++ ['7', '.', 'm', 'd', ')'] :=
    String.toList_ofList
  have hP5 : ("[5](adr/5.md)").toList = ['[', '5', ']', '('] ++ adrSlashChars ++ ['5', '.', 'm', 'd', ')'] :=
    String.toList_ofList
  have hP9 : ("[9](adr/9.md)").toList = ['[', '9', ']', '('] ++ adrSlashChars ++ ['9', '.', 'm', 'd', ')'] :=
    String.toList_ofList
  rw [checkCodeownersSegs_eq_chars, checkCodeownersSegs_eq_chars,
    checkCodeownersSegs_eq_chars, checkCodeownersSegs_eq_chars,
    hC1, hC2, hC3, hC4, hP7, hP5, hP9, String.toList_empty]
  decide +kernel

private theorem selfCheck_codeowners_pattern_matching :
    matchRuleTest "/a/" "a/x" = true ∧
    matchRuleTest "/a/" "a" = false ∧
    matchRuleTest "/d/a" "d/a/5" = true ∧
    matchRuleTest "/d/a" "d/a-x/5" = false ∧
    matchRuleTest "a/" "m/a/x" = true ∧
    matchRuleTest "d/*" "d/p" = true ∧
    matchRuleTest "d/*" "d/a/5" = false ∧
    matchRuleTest "/d/?.md" "d/5.md" = true ∧
    matchRuleTest "/d/*.txt" "d/5.md" = false ∧
    matchRuleTest "/D/5" "d/5" = false ∧
    matchRuleTest "/p/*/f" "p/k/f" = true ∧
    matchRuleTest "/d/**/*.md" "d/a/5.md" = true ∧
    matchRuleTest "/d/**" "d/a/5" = true ∧
    matchRuleTest "/d/**" "d" = false ∧
    matchRuleTest "**/a" "d/a/5" = true ∧
    matchRuleTest "*.md" "d/5.md" = true ∧
    matchRuleTest "*" "a/b" = true := by
  decide +kernel

private theorem selfCheck_codeowners_parse_refusals :
    (parseCodeowners "# c").isOk = false ∧
    (parseCodeowners "/a").isOk = false ∧
    (parseCodeowners "/a # x").isOk = false ∧
    (parseCodeowners "/a u").isOk = false ∧
    (parseCodeowners " /a @u").isOk = false ∧
    (parseCodeowners "!/a @u").isOk = false ∧
    (parseCodeowners "/[0-9] @u").isOk = false ∧
    (parseCodeowners "/{a,b} @u").isOk = false ∧
    (parseCodeowners "/a**b @u").isOk = false ∧
    (parseCodeowners "/a//b @u").isOk = false ∧
    (parseCodeowners "/a/../b @u").isOk = false ∧
    (parseCodeowners "/a/**/ @u").isOk = false := by
  decide +kernel

private theorem selfCheck_codeowners_link_extraction :
    let adr := fun n : List Char => [docsDirChars, adrDirChars, n]
    (extractReviewProtocolAdrTargets
      "[g](https://a/adr/9.md)`[x](adr/f.md)`\n```\n[y](adr/c.md)\n```\n<!--[z](adr/h.md)-->").toOption =
      some [] ∧
    (extractReviewProtocolAdrTargets
      "[1](../docs/adr/1.md#s)[1](adr/1.md)[2](/docs/adr/2.md)[3](<adr/3.md>)\n[e]:\n[r]:\n  adr/4.md").toOption =
      some [adr ['1', '.', 'm', 'd'], adr ['2', '.', 'm', 'd'], adr ['3', '.', 'm', 'd'], adr ['4', '.', 'm', 'd']] ∧
    (extractReviewProtocolAdrTargets "p `\n\n[5](adr/5.md)\n\nq `").toOption =
      some [adr ['5', '.', 'm', 'd']] ∧
    (extractReviewProtocolAdrTargets "[B](adr//5.md)").isOk = false ∧
    (extractReviewProtocolAdrTargets "[B](adr/5%20.md)").isOk = false ∧
    (extractReviewProtocolAdrTargets "[B](ADR/5.md)").isOk = false ∧
    (extractReviewProtocolAdrTargets "[B](adr/5.md").isOk = false := by
  dsimp only
  have h1 :
      ("[g](https://a/adr/9.md)`[x](adr/f.md)`\n```\n[y](adr/c.md)\n```\n<!--[z](adr/h.md)-->").toList =
        ['[', 'g', ']', '(', 'h', 't', 't', 'p', 's', ':', '/', '/', 'a'] ++ slashAdrSlashChars ++
          ['9', '.', 'm', 'd', ')', '`', '[', 'x', ']', '('] ++ adrSlashChars ++
          ['f', '.', 'm', 'd', ')', '`', '\n', '`', '`', '`', '\n', '[', 'y', ']', '('] ++ adrSlashChars ++
          ['c', '.', 'm', 'd', ')', '\n', '`', '`', '`', '\n', '<', '!', '-', '-', '[', 'z', ']', '('] ++
          adrSlashChars ++ ['h', '.', 'm', 'd', ')', '-', '-', '>'] :=
    String.toList_ofList
  have h2 :
      ("[1](../docs/adr/1.md#s)[1](adr/1.md)[2](/docs/adr/2.md)[3](<adr/3.md>)\n[e]:\n[r]:\n  adr/4.md").toList =
        ['[', '1', ']', '(', '.', '.', '/'] ++ docsDirChars ++ '/' :: adrDirChars ++
          ['/', '1', '.', 'm', 'd', '#', 's', ')', '[', '1', ']', '('] ++ adrSlashChars ++
          ['1', '.', 'm', 'd', ')', '[', '2', ']', '(', '/'] ++ docsDirChars ++ '/' :: adrDirChars ++
          ['/', '2', '.', 'm', 'd', ')', '[', '3', ']', '(', '<'] ++ adrSlashChars ++
          ['3', '.', 'm', 'd', '>', ')', '\n', '[', 'e', ']', ':', '\n', '[', 'r', ']', ':', '\n', ' ', ' '] ++
          adrSlashChars ++ ['4', '.', 'm', 'd'] :=
    String.toList_ofList
  have h3 : ("p `\n\n[5](adr/5.md)\n\nq `").toList =
      ['p', ' ', '`', '\n', '\n', '[', '5', ']', '('] ++ adrSlashChars ++
        ['5', '.', 'm', 'd', ')', '\n', '\n', 'q', ' ', '`'] :=
    String.toList_ofList
  have h4 : ("[B](adr//5.md)").toList =
      ['[', 'B', ']', '('] ++ adrSlashChars ++ ['/', '5', '.', 'm', 'd', ')'] :=
    String.toList_ofList
  have h5 : ("[B](adr/5%20.md)").toList =
      ['[', 'B', ']', '('] ++ adrSlashChars ++ ['5', '%', '2', '0', '.', 'm', 'd', ')'] :=
    String.toList_ofList
  have h6 : ("[B](ADR/5.md)").toList =
      ['[', 'B', ']', '(', 'A', 'D', 'R', '/', '5', '.', 'm', 'd', ')'] :=
    String.toList_ofList
  have h7 : ("[B](adr/5.md").toList =
      ['[', 'B', ']', '('] ++ adrSlashChars ++ ['5', '.', 'm', 'd'] :=
    String.toList_ofList
  rw [extractReviewProtocolAdrTargets_eq_chars, extractReviewProtocolAdrTargets_eq_chars,
    extractReviewProtocolAdrTargets_eq_chars, extractReviewProtocolAdrTargets_eq_chars,
    extractReviewProtocolAdrTargets_eq_chars, extractReviewProtocolAdrTargets_eq_chars,
    extractReviewProtocolAdrTargets_eq_chars, h1, h2, h3, h4, h5, h6, h7]
  decide +kernel

private theorem selfCheck_codeowners_touched :
    let baseCo := "/d/m @u\n/s/ @u\n"
    let headCo := "/s/ @u\n/i/ @u\n"
    ((filterCodeownersTouched [baseCo, headCo] []).map formatCodeownersTouched).toOption =
      some "codeowners_touched=0 none" ∧
    ((filterCodeownersTouched [baseCo, headCo] ["r", "d/x"]).map formatCodeownersTouched).toOption =
      some "codeowners_touched=0 none" ∧
    ((filterCodeownersTouched [baseCo, headCo]
      ["s/g", "r", "d/m", "s/g", "i/f"]).map formatCodeownersTouched).toOption =
      some "codeowners_touched=3 d/m i/f s/g" ∧
    (filterCodeownersTouched [] ["s/g"]).isOk = false ∧
    (filterCodeownersTouched ["# c"] ["s/g"]).isOk = false ∧
    (filterCodeownersTouched [baseCo] ["../x"]).isOk = false ∧
    (filterCodeownersTouched [baseCo] ["/s/g"]).isOk = false ∧
    (filterCodeownersTouched [baseCo] ["s/a b"]).isOk = false := by
  decide +kernel

end AcornDocHygiene
