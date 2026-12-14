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

@[expose] def docsDirChars : List Char := "docs".toList

@[expose] def adrDirChars : List Char := "adr".toList

@[expose] def mdExtChars : List Char := ".md".toList

@[expose] def markdownExtChars : List Char := ".markdown".toList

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

private def mentionsAdrChars (cs : List Char) : Bool :=
  let lower := cs.map toAsciiLower
  startsWithChars "adr/".toList lower ||
    containsSublistChars "/adr/".toList lower ||
    containsSublistChars "\\adr\\".toList lower ||
    containsSublistChars "adr%2f".toList lower ||
    containsSublistChars "%2fadr".toList lower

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

private def extractReviewProtocolAdrTargets (text : String) :
    Except String (List (List (List Char))) :=
  match scanMarkdownLines "docs/review-protocol.md" text with
  | .error msg => .error msg
  | .ok scanned =>
    match extractInlineBlocksLoop scanned [] [] with
    | .error msg => .error msg
    | .ok inlineLinks =>
      match extractRefLinksLoop scanned false [] with
      | .error msg => .error msg
      | .ok refLinks => extractAdrTargetsLoop (inlineLinks ++ refLinks) []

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

inductive GovernancePathSpec where
  | exactFile (segs : List String)
  | subtree (dirPrefix : List String)
  | subtreeExcept (dirPrefix : List String)
      (excludedFiles : List (List String))
      (excludedSubtrees : List (List String))
  deriving DecidableEq

@[expose] def isStrictSubtreePath (dirPrefix fileSegs : List String) : Bool :=
  dirPrefix.isPrefixOf fileSegs && fileSegs.length > dirPrefix.length

@[expose] def GovernancePathSpec.matches (spec : GovernancePathSpec)
    (fileSegs : List String) : Bool :=
  match spec with
  | .exactFile target => fileSegs == target
  | .subtree dirPrefix => isStrictSubtreePath dirPrefix fileSegs
  | .subtreeExcept dirPrefix exFiles exSubtrees =>
    isStrictSubtreePath dirPrefix fileSegs &&
      !(exFiles.contains fileSegs) &&
      !(exSubtrees.any fun ex => isStrictSubtreePath ex fileSegs)

@[expose] def matchesAnyGovernanceSpec (specs : List GovernancePathSpec)
    (fileSegs : List String) : Bool :=
  specs.any fun s => s.matches fileSegs

@[expose] def governanceSpecsDisjoint (s1 s2 : GovernancePathSpec) : Bool :=
  match s1, s2 with
  | .exactFile a, other => !other.matches a
  | other, .exactFile b => !other.matches b
  | .subtree d1, .subtree d2 =>
    !(d1.isPrefixOf d2 || d2.isPrefixOf d1)
  | .subtree d1, .subtreeExcept d2 _ exS2 =>
    !(d1.isPrefixOf d2 || d2.isPrefixOf d1) ||
      (d2.isPrefixOf d1 && exS2.any fun ex => ex.isPrefixOf d1)
  | .subtreeExcept d1 _ exS1, .subtree d2 =>
    !(d1.isPrefixOf d2 || d2.isPrefixOf d1) ||
      (d1.isPrefixOf d2 && exS1.any fun ex => ex.isPrefixOf d2)
  | .subtreeExcept d1 _ exS1, .subtreeExcept d2 _ exS2 =>
    !(d1.isPrefixOf d2 || d2.isPrefixOf d1) ||
      (d1.isPrefixOf d2 && exS1.any fun ex => ex.isPrefixOf d2) ||
      (d2.isPrefixOf d1 && exS2.any fun ex => ex.isPrefixOf d1)

@[expose] def allGovernancePairsDisjoint (b1 b2 : List GovernancePathSpec) : Bool :=
  b1.all fun s1 => b2.all fun s2 => governanceSpecsDisjoint s1 s2

private def reviewProtocolSegs : List (List Char) :=
  [docsDirChars, "review-protocol.md".toList]

private def joinSlashStrings : List String → String
  | [] => ""
  | [s] => s
  | s :: rest => s ++ "/" ++ joinSlashStrings rest

private def splitTrackedPath (path : String) : List String × List (List Char) :=
  let charSegs := splitOnChar '/' path.toList
  (charSegs.map String.ofList, charSegs)

@[expose] def bucket1GovernanceSpecs : List GovernancePathSpec := [
  .exactFile ["MISSION.md"],
  .exactFile ["docs", "mission-contract.md"],
  .exactFile ["docs", "architectural-intent.md"],
  .exactFile ["docs", "learned-only-binding.md"],
  .subtree ["lean", "AcornVerif", "Intent"],
  .subtree ["lean", "AcornTools", "Boundary", "Departures"],
  .exactFile ["GOVERNANCE.md"],
  .exactFile ["SECURITY.md"],
  .exactFile ["AGENTS.md"],
  .exactFile ["CONTRIBUTING.md"],
  .exactFile ["CODE_OF_CONDUCT.md"],
  .exactFile ["LICENSE"],
  .exactFile [".no-mistakes.yaml"],
  .exactFile [".no-comments.json"],
  .exactFile ["comment-ratchet.json"],
  .exactFile [".github", "CODEOWNERS"],
  .exactFile ["docs", "review-protocol.md"],
  .exactFile ["docs", "referee-prompt.md"],
  .exactFile ["docs", "studies", "autonomous-budget.json"],
  .exactFile ["lean", "AcornVerif", "ChallengeFindings.lean"],
  .exactFile ["lean", "AcornTools.lean"],
  .exactFile ["lean", "lakefile.lean"],
  .exactFile ["lean", "lean-toolchain"],
  .exactFile ["lean", "lake-manifest.json"],
  .exactFile ["lean", "Bootstrap.lean"],
  .subtree ["lean", "os"],
  .subtree ["packages", "acorn-contracts-exec"],
  .subtree ["packages", "acorn-contracts-verif"],
  .subtree ["packages", "acorn-worlds"],
  .exactFile ["packages", "acorn-primitives", "lean-toolchain"],
  .exactFile ["packages", "acorn-primitives", "lake-manifest.json"],
  .exactFile ["packages", "acorn-agent-v2", "lean-toolchain"],
  .exactFile ["packages", "acorn-agent-v2", "lake-manifest.json"],
  .exactFile ["lean", "Acorn", "Host", "AuditPins.lean"],
  .subtree ["lean", "Acorn", "Host", "Viewer"],
  .exactFile ["lean", "Acorn", "Host", "ZeroJs.lean"],
  .subtree ["lean", "Acorn", "Host", "Telemetry"],
  .exactFile ["lean", "NativeApp", "Viewer.lean"],
  .subtree ["lean", "Acorn", "Host", "Wire"],
  .exactFile ["lean", "Acorn", "Host", "Forever.lean"],
  .exactFile ["lean", "Entry", "Forever.lean"],
  .subtree ["scripts"],
  .subtree [".github"],
  .subtree [".agents"],
  .subtreeExcept ["lean", "AcornVerif", "Targets"]
    [["lean", "AcornVerif", "Targets", "AgentV2Certificates.lean"],
     ["lean", "AcornVerif", "Targets", "Layer1V2Certificates.lean"]] [],
  .exactFile ["docs", "adr", "0001-four-mission-contracts-and-postcondition.md"],
  .exactFile ["docs", "adr", "0002-world-restart-vs-continuous-agent.md"],
  .exactFile ["docs", "adr", "0003-exploring-agent-guarantees.md"],
  .exactFile ["docs", "adr", "0004-intent-first-formal-specification-method.md"],
  .exactFile ["docs", "adr", "0007-two-stage-discovery-and-zero-run-policy.md"],
  .exactFile ["docs", "adr", "0009-band-2-autopsy-and-read-only-phase-0-comparators.md"],
  .exactFile ["docs", "adr", "0010-retire-owners-log-and-keep-formal-intent-checks.md"],
  .exactFile ["docs", "adr", "0011-mechanism-backed-autonomy-and-provenance-budget.md"],
  .exactFile ["docs", "adr", "0012-competence-matched-governance-and-technical-stewardship.md"]
]

@[expose] def bucket2GovernanceSpecs : List GovernancePathSpec := [
  .subtreeExcept ["lean", "AcornTools"] [] [["lean", "AcornTools", "Boundary", "Departures"]],
  .exactFile ["lean", "Entry", "WireAgent.lean"],
  .exactFile ["packages", "acorn-primitives", "lakefile.toml"],
  .exactFile ["packages", "acorn-agent-v2", "lakefile.toml"],
  .exactFile ["lean", "ci-packages.pin"],
  .exactFile ["lean", "no-comments.pin"],
  .exactFile ["docs", "prior-art-review.md"],
  .exactFile ["lean", "AcornVerif", "Targets", "AgentV2Certificates.lean"],
  .exactFile ["lean", "AcornVerif", "Targets", "Layer1V2Certificates.lean"],
  .exactFile ["lean", "AcornVerif", "Landings.lean"],
  .subtree ["lean", "AcornVerif", "Landings"],
  .exactFile ["lean", "AcornVerif", "ChallengeBoard.lean"]
]

@[expose] def requiredGovernanceSubtrees : List (List String) := [
  ["docs", "adr"],
  ["docs", "studies"]
]

private def checkTrackedSubtreeCovered (tracked : List (List String × List (List Char)))
    (rules : List CodeownersPattern) (dirPrefix : List String) : Except String Unit :=
  let under := tracked.filter fun pair => isStrictSubtreePath dirPrefix pair.1
  if under.isEmpty then
    .error s!"doc-hygiene: no tracked files under required governance directory: {joinSlashStrings dirPrefix}/"
  else
    match under.find? (fun pair => !(rules.any fun r => matchesCodeownersPattern r pair.2)) with
    | some uncovered =>
      .error s!".github/CODEOWNERS: governance path under {joinSlashStrings dirPrefix}/ is uncovered: {joinSlashStrings uncovered.1}"
    | none => .ok ()

private def checkGovernanceSpecCovered (tracked : List (List String × List (List Char)))
    (rules : List CodeownersPattern) (bucketLabel : String) (spec : GovernancePathSpec) :
    Except String Unit :=
  match spec with
  | .exactFile targetSegs =>
    match tracked.find? fun pair => pair.1 == targetSegs with
    | none =>
      .error s!"doc-hygiene: missing tracked {bucketLabel} governance file: {joinSlashStrings targetSegs}"
    | some pair =>
      if rules.any (fun r => matchesCodeownersPattern r pair.2) then
        .ok ()
      else
        .error s!".github/CODEOWNERS: {bucketLabel} governance file is uncovered: {joinSlashStrings targetSegs}"
  | .subtree dirPrefix =>
    let under := tracked.filter fun pair => isStrictSubtreePath dirPrefix pair.1
    if under.isEmpty then
      .error s!"doc-hygiene: no tracked files under required {bucketLabel} directory: {joinSlashStrings dirPrefix}/"
    else
      match under.find? (fun pair => !(rules.any fun r => matchesCodeownersPattern r pair.2)) with
      | some uncovered =>
        .error s!".github/CODEOWNERS: {bucketLabel} path under {joinSlashStrings dirPrefix}/ is uncovered: {joinSlashStrings uncovered.1}"
      | none => .ok ()
  | .subtreeExcept dirPrefix _ _ =>
    let under := tracked.filter fun pair => spec.matches pair.1
    if under.isEmpty then
      .error s!"doc-hygiene: no tracked files under required {bucketLabel} partition: {joinSlashStrings dirPrefix}/"
    else
      match under.find? (fun pair => !(rules.any fun r => matchesCodeownersPattern r pair.2)) with
      | some uncovered =>
        .error s!".github/CODEOWNERS: {bucketLabel} path under {joinSlashStrings dirPrefix}/ is uncovered: {joinSlashStrings uncovered.1}"
      | none => .ok ()

private def checkGovernanceSpecsList (tracked : List (List String × List (List Char)))
    (rules : List CodeownersPattern) (bucketLabel : String) :
    List GovernancePathSpec → Except String Unit
  | [] => .ok ()
  | spec :: rest =>
    match checkGovernanceSpecCovered tracked rules bucketLabel spec with
    | .error msg => .error msg
    | .ok () => checkGovernanceSpecsList tracked rules bucketLabel rest

private def checkSubtreesList (tracked : List (List String × List (List Char)))
    (rules : List CodeownersPattern) : List (List String) → Except String Unit
  | [] => .ok ()
  | dirPrefix :: rest =>
    match checkTrackedSubtreeCovered tracked rules dirPrefix with
    | .error msg => .error msg
    | .ok () => checkSubtreesList tracked rules rest

private def checkGovernanceCodeownersRulesWith (b1Specs b2Specs : List GovernancePathSpec)
    (subtrees : List (List String)) (tracked : List (List String × List (List Char)))
    (rules : List CodeownersPattern) : Except String Unit :=
  if !allGovernancePairsDisjoint b1Specs b2Specs then
    .error "doc-hygiene: ADR-0012 Bucket-1 and Bucket-2 governance specs are not disjoint"
  else
    match tracked.find? (fun pair =>
        matchesAnyGovernanceSpec b1Specs pair.1 && matchesAnyGovernanceSpec b2Specs pair.1) with
    | some overlap =>
      .error s!"doc-hygiene: tracked path matches both ADR-0012 Bucket 1 and Bucket 2: {joinSlashStrings overlap.1}"
    | none =>
      match checkGovernanceSpecsList tracked rules "Bucket-1" b1Specs with
      | .error msg => .error msg
      | .ok () =>
        match checkGovernanceSpecsList tracked rules "Bucket-2" b2Specs with
        | .error msg => .error msg
        | .ok () => checkSubtreesList tracked rules subtrees

def checkGovernanceCodeownersWith (b1Specs b2Specs : List GovernancePathSpec)
    (subtrees : List (List String)) (tracked : List String) (codeowners : String) :
    Except String Unit :=
  match parseCodeowners codeowners with
  | .error msg => .error msg
  | .ok rules =>
    checkGovernanceCodeownersRulesWith b1Specs b2Specs subtrees
      (tracked.map splitTrackedPath) rules

def checkGovernanceCodeownersCore (tracked : List String) (codeowners : String) :
    Except String Unit :=
  checkGovernanceCodeownersWith bucket1GovernanceSpecs bucket2GovernanceSpecs
    requiredGovernanceSubtrees tracked codeowners

private def checkCodeownersSegs (trackedSegs : List (List (List Char))) (codeowners : String)
    (reviewProtocol : String) : Except String Unit :=
  match parseCodeowners codeowners with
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
        match extractReviewProtocolAdrTargets reviewProtocol with
        | .error msg => .error msg
        | .ok adrTargets => checkAdrTargetsCovered trackedSegs rules adrTargets

def checkCodeownersCore (tracked : List String) (codeowners : String)
    (reviewProtocol : String) : Except String Unit :=
  checkCodeownersSegs (tracked.map fun path => splitOnChar '/' path.toList) codeowners reviewProtocol

private def matchRuleTest (pat path : String) : Bool :=
  match parseCodeownersPattern 1 pat.toList with
  | .ok rule => matchesCodeownersPattern rule (splitOnChar '/' path.toList)
  | .error _ => false

private theorem selfCheck_codeowners_valid_and_stale :
    let tracked := ["a/x.sh", "docs/review-protocol.md", "docs/adr/5.md", "docs/adr/7.md"]
    let proto := "[5](adr/5.md#d) [7](./adr/7.md \"t\")"
    let coValid := "# c\r\n/a/ @u\r\n/docs/review-protocol.md @u @o/t # n\n/docs/adr/5.md @u\n/docs/adr/7.md e@a.b"
    (checkCodeownersCore tracked coValid proto).isOk = true ∧
    (checkCodeownersCore tracked "/docs/adr/9.md @u" proto).isOk = false := by
  decide

private theorem selfCheck_codeowners_uncovered_adr :
    let trackedSegs := [
      reviewProtocolSegs,
      [docsDirChars, adrDirChars, "5.md".toList],
      [docsDirChars, adrDirChars, "7.md".toList]
    ]
    (checkCodeownersSegs trackedSegs "/docs/review-protocol.md @u\n/docs/adr/5.md @u"
      "[7](adr/7.md)").isOk = false ∧
    (checkCodeownersSegs trackedSegs "docs/* @u" "[5](adr/5.md)").isOk = false ∧
    (checkCodeownersSegs trackedSegs "/docs/adr/ @u" "").isOk = false ∧
    (checkCodeownersSegs trackedSegs "/docs/review-protocol.md @u\n/docs/adr/ @u"
      "[9](adr/9.md)").isOk = false := by
  decide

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
  decide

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
  decide

private theorem selfCheck_codeowners_link_extraction :
    let adr := fun n : String => [docsDirChars, adrDirChars, n.toList]
    (extractReviewProtocolAdrTargets
      "[g](https://a/adr/9.md)`[x](adr/f.md)`\n```\n[y](adr/c.md)\n```\n<!--[z](adr/h.md)-->").toOption =
      some [] ∧
    (extractReviewProtocolAdrTargets
      "[1](../docs/adr/1.md#s)[1](adr/1.md)[2](/docs/adr/2.md)[3](<adr/3.md>)\n[e]:\n[r]:\n  adr/4.md").toOption =
      some [adr "1.md", adr "2.md", adr "3.md", adr "4.md"] ∧
    (extractReviewProtocolAdrTargets "p `\n\n[5](adr/5.md)\n\nq `").toOption =
      some [adr "5.md"] ∧
    (extractReviewProtocolAdrTargets "[B](adr//5.md)").isOk = false ∧
    (extractReviewProtocolAdrTargets "[B](adr/5%20.md)").isOk = false ∧
    (extractReviewProtocolAdrTargets "[B](ADR/5.md)").isOk = false ∧
    (extractReviewProtocolAdrTargets "[B](adr/5.md").isOk = false := by
  decide

private theorem isPrefixOf_common {α : Type} [BEq α] [LawfulBEq α]
    {xs ys zs : List α} :
    xs.isPrefixOf zs = true → ys.isPrefixOf zs = true →
    xs.isPrefixOf ys = true ∨ ys.isPrefixOf xs = true := by
  induction xs generalizing ys zs with
  | nil =>
    intro _ _
    exact Or.inl rfl
  | cons x xs ih =>
    cases ys with
    | nil =>
      intro _ _
      exact Or.inr rfl
    | cons y ys =>
      cases zs with
      | nil =>
        intro h1 _
        cases h1
      | cons z zs =>
        simp only [List.isPrefixOf_cons_cons, Bool.and_eq_true, beq_iff_eq]
        rintro ⟨rfl, h1⟩ ⟨rfl, h2⟩
        rcases ih h1 h2 with h | h
        · exact Or.inl ⟨rfl, h⟩
        · exact Or.inr ⟨rfl, h⟩

private theorem isPrefixOf_trans {α : Type} [BEq α] [LawfulBEq α]
    {xs ys zs : List α} :
    xs.isPrefixOf ys = true → ys.isPrefixOf zs = true → xs.isPrefixOf zs = true := by
  induction xs generalizing ys zs with
  | nil =>
    intro _ _
    rfl
  | cons x xs ih =>
    cases ys with
    | nil =>
      intro h
      cases h
    | cons y ys =>
      cases zs with
      | nil =>
        intro _ h
        cases h
      | cons z zs =>
        simp only [List.isPrefixOf_cons_cons, Bool.and_eq_true, beq_iff_eq]
        rintro ⟨rfl, h1⟩ ⟨rfl, h2⟩
        exact ⟨rfl, ih h1 h2⟩

private theorem isPrefixOf_length_le {α : Type} [BEq α] [LawfulBEq α]
    {xs ys : List α} :
    xs.isPrefixOf ys = true → xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil =>
    intro _
    exact Nat.zero_le _
  | cons x xs ih =>
    cases ys with
    | nil =>
      intro h
      cases h
    | cons y ys =>
      simp only [List.isPrefixOf_cons_cons, Bool.and_eq_true, List.length_cons]
      rintro ⟨_, h⟩
      exact Nat.succ_le_succ (ih h)

private theorem isStrictSubtreePath_of_prefix {ex d p : List String}
    (hEx : ex.isPrefixOf d = true) (hD : isStrictSubtreePath d p = true) :
    isStrictSubtreePath ex p = true := by
  simp only [isStrictSubtreePath, Bool.and_eq_true, decide_eq_true_eq] at hD ⊢
  exact ⟨isPrefixOf_trans hEx hD.1, Nat.lt_of_le_of_lt (isPrefixOf_length_le hEx) hD.2⟩

theorem governanceSpecsDisjoint_sound (s1 s2 : GovernancePathSpec) (p : List String) :
    governanceSpecsDisjoint s1 s2 = true →
    s1.matches p = true →
    s2.matches p = false := by
  intro hDisj hM1
  cases hM2 : s2.matches p
  · rfl
  · exfalso
    cases s1 with
    | exactFile a =>
      simp only [GovernancePathSpec.matches, beq_iff_eq] at hM1
      subst hM1
      simp only [governanceSpecsDisjoint, Bool.not_eq_true'] at hDisj
      rw [hDisj] at hM2
      cases hM2
    | subtree d1 =>
      cases s2 with
      | exactFile b =>
        simp only [GovernancePathSpec.matches, beq_iff_eq] at hM2
        subst hM2
        simp only [governanceSpecsDisjoint, Bool.not_eq_true'] at hDisj
        rw [hDisj] at hM1
        cases hM1
      | subtree d2 =>
        simp only [GovernancePathSpec.matches, isStrictSubtreePath, Bool.and_eq_true] at hM1 hM2
        simp only [governanceSpecsDisjoint, Bool.not_eq_true', Bool.or_eq_false_iff] at hDisj
        rcases isPrefixOf_common hM1.1 hM2.1 with h12 | h21
        · rw [h12] at hDisj
          cases hDisj.1
        · rw [h21] at hDisj
          cases hDisj.2
      | subtreeExcept d2 exF2 exS2 =>
        simp only [GovernancePathSpec.matches, Bool.and_eq_true, Bool.not_eq_true'] at hM1 hM2
        have hP1 : d1.isPrefixOf p = true := by
          simp only [isStrictSubtreePath, Bool.and_eq_true] at hM1
          exact hM1.1
        have hP2 : d2.isPrefixOf p = true := by
          simp only [isStrictSubtreePath, Bool.and_eq_true] at hM2
          exact hM2.1.1.1
        simp only [governanceSpecsDisjoint, Bool.or_eq_true, Bool.not_eq_true',
          Bool.or_eq_false_iff, Bool.and_eq_true] at hDisj
        rcases hDisj with ⟨hNot12, hNot21⟩ | ⟨_, hAny⟩
        · rcases isPrefixOf_common hP1 hP2 with h12 | h21
          · rw [h12] at hNot12
            cases hNot12
          · rw [h21] at hNot21
            cases hNot21
        · rw [List.any_eq_true] at hAny
          rcases hAny with ⟨ex, hMem, hExD1⟩
          have hExP : isStrictSubtreePath ex p = true := isStrictSubtreePath_of_prefix hExD1 hM1
          have hExAny : (exS2.any fun x => isStrictSubtreePath x p) = true :=
            List.any_eq_true.mpr ⟨ex, hMem, hExP⟩
          rw [hExAny] at hM2
          cases hM2.2
    | subtreeExcept d1 exF1 exS1 =>
      cases s2 with
      | exactFile b =>
        simp only [GovernancePathSpec.matches, beq_iff_eq] at hM2
        subst hM2
        simp only [governanceSpecsDisjoint, Bool.not_eq_true'] at hDisj
        rw [hDisj] at hM1
        cases hM1
      | subtree d2 =>
        simp only [GovernancePathSpec.matches, Bool.and_eq_true, Bool.not_eq_true'] at hM1 hM2
        have hP1 : d1.isPrefixOf p = true := by
          simp only [isStrictSubtreePath, Bool.and_eq_true] at hM1
          exact hM1.1.1.1
        have hP2 : d2.isPrefixOf p = true := by
          simp only [isStrictSubtreePath, Bool.and_eq_true] at hM2
          exact hM2.1
        simp only [governanceSpecsDisjoint, Bool.or_eq_true, Bool.not_eq_true',
          Bool.or_eq_false_iff, Bool.and_eq_true] at hDisj
        rcases hDisj with ⟨hNot12, hNot21⟩ | ⟨_, hAny⟩
        · rcases isPrefixOf_common hP1 hP2 with h12 | h21
          · rw [h12] at hNot12
            cases hNot12
          · rw [h21] at hNot21
            cases hNot21
        · rw [List.any_eq_true] at hAny
          rcases hAny with ⟨ex, hMem, hExD2⟩
          have hExP : isStrictSubtreePath ex p = true := isStrictSubtreePath_of_prefix hExD2 hM2
          have hExAny : (exS1.any fun x => isStrictSubtreePath x p) = true :=
            List.any_eq_true.mpr ⟨ex, hMem, hExP⟩
          rw [hExAny] at hM1
          cases hM1.2
      | subtreeExcept d2 exF2 exS2 =>
        simp only [GovernancePathSpec.matches, Bool.and_eq_true, Bool.not_eq_true'] at hM1 hM2
        have hP1 : d1.isPrefixOf p = true := by
          simp only [isStrictSubtreePath, Bool.and_eq_true] at hM1
          exact hM1.1.1.1
        have hP2 : d2.isPrefixOf p = true := by
          simp only [isStrictSubtreePath, Bool.and_eq_true] at hM2
          exact hM2.1.1.1
        simp only [governanceSpecsDisjoint, Bool.or_eq_true, Bool.not_eq_true',
          Bool.or_eq_false_iff, Bool.and_eq_true] at hDisj
        rcases hDisj with (⟨hNot12, hNot21⟩ | ⟨_, hAny1⟩) | ⟨_, hAny2⟩
        · rcases isPrefixOf_common hP1 hP2 with h12 | h21
          · rw [h12] at hNot12
            cases hNot12
          · rw [h21] at hNot21
            cases hNot21
        · rw [List.any_eq_true] at hAny1
          rcases hAny1 with ⟨ex, hMem, hExD2⟩
          have hExP : isStrictSubtreePath ex p = true := isStrictSubtreePath_of_prefix hExD2 hM2.1.1
          have hExAny : (exS1.any fun x => isStrictSubtreePath x p) = true :=
            List.any_eq_true.mpr ⟨ex, hMem, hExP⟩
          rw [hExAny] at hM1
          cases hM1.2
        · rw [List.any_eq_true] at hAny2
          rcases hAny2 with ⟨ex, hMem, hExD1⟩
          have hExP : isStrictSubtreePath ex p = true := isStrictSubtreePath_of_prefix hExD1 hM1.1.1
          have hExAny : (exS2.any fun x => isStrictSubtreePath x p) = true :=
            List.any_eq_true.mpr ⟨ex, hMem, hExP⟩
          rw [hExAny] at hM2
          cases hM2.2

theorem allGovernancePairsDisjoint_sound (b1 b2 : List GovernancePathSpec)
    (p : List String) :
    allGovernancePairsDisjoint b1 b2 = true →
    matchesAnyGovernanceSpec b1 p = true →
    matchesAnyGovernanceSpec b2 p = false := by
  intro hAll hM1
  rw [matchesAnyGovernanceSpec, List.any_eq_true] at hM1
  rcases hM1 with ⟨s1, hMem1, hS1⟩
  rw [allGovernancePairsDisjoint, List.all_eq_true] at hAll
  have hS1All := hAll s1 hMem1
  rw [List.all_eq_true] at hS1All
  cases hM2 : matchesAnyGovernanceSpec b2 p
  · rfl
  · rw [matchesAnyGovernanceSpec, List.any_eq_true] at hM2
    rcases hM2 with ⟨s2, hMem2, hS2⟩
    have hFalse := governanceSpecsDisjoint_sound s1 s2 p (hS1All s2 hMem2) hS1
    rw [hFalse] at hS2
    cases hS2

theorem bucket1_bucket2_disjoint_universal (p : List String) :
    matchesAnyGovernanceSpec bucket1GovernanceSpecs p = true →
    matchesAnyGovernanceSpec bucket2GovernanceSpecs p = false :=
  allGovernancePairsDisjoint_sound bucket1GovernanceSpecs bucket2GovernanceSpecs p (by decide)

private theorem checkGovernanceSpecsList_mem_ok
    (tracked : List (List String × List (List Char)))
    (rules : List CodeownersPattern) (bucketLabel : String)
    (specs : List GovernancePathSpec) (spec : GovernancePathSpec) :
    (checkGovernanceSpecsList tracked rules bucketLabel specs).isOk = true →
    spec ∈ specs →
    (checkGovernanceSpecCovered tracked rules bucketLabel spec).isOk = true := by
  induction specs with
  | nil =>
    intro _ hMem
    cases hMem
  | cons hd tl ih =>
    intro hOk hMem
    simp only [checkGovernanceSpecsList] at hOk
    cases hHd : checkGovernanceSpecCovered tracked rules bucketLabel hd with
    | error msg =>
      rw [hHd] at hOk
      cases hOk
    | ok u =>
      rw [hHd] at hOk
      rcases List.mem_cons.mp hMem with rfl | hTl
      · rw [hHd]
        rfl
      · exact ih hOk hTl

private theorem selfCheck_codeowners_governance_engine :
    let b1 := [
      GovernancePathSpec.exactFile ["a", "m"],
      GovernancePathSpec.subtree ["t", "d"],
      GovernancePathSpec.subtreeExcept ["r"] [["r", "c"]] []
    ]
    let b2 := [
      GovernancePathSpec.subtreeExcept ["t"] [] [["t", "d"]],
      GovernancePathSpec.exactFile ["r", "c"]
    ]
    let subs := [["s"]]
    let tracked := ["a/m", "t/d/x", "t/g", "r/f", "r/c", "s/b"]
    let coValid := "/a/m @u\n/t/ @u\n/r/ @u\n/s/ @u\n"
    let coMissingB1 := "/t/ @u\n/r/ @u\n/s/ @u\n"
    let coMissingDep := "/a/m @u\n/t/g @u\n/r/ @u\n/s/ @u\n"
    let coMissingB2Tools := "/a/m @u\n/t/d/ @u\n/r/ @u\n/s/ @u\n"
    let coMissingB2Cert := "/a/m @u\n/t/ @u\n/r/f @u\n/s/ @u\n"
    let coMissingSub := "/a/m @u\n/t/ @u\n/r/ @u\n"
    (checkGovernanceCodeownersWith b1 b2 subs tracked coValid).isOk = true ∧
    (checkGovernanceCodeownersWith b1 b2 subs tracked "* @u").isOk = true ∧
    (checkGovernanceCodeownersWith b1 b2 subs tracked coMissingB1).isOk = false ∧
    (checkGovernanceCodeownersWith b1 b2 subs tracked coMissingDep).isOk = false ∧
    (checkGovernanceCodeownersWith b1 b2 subs tracked coMissingB2Tools).isOk = false ∧
    (checkGovernanceCodeownersWith b1 b2 subs tracked coMissingB2Cert).isOk = false ∧
    (checkGovernanceCodeownersWith b1 b2 subs tracked coMissingSub).isOk = false ∧
    (checkGovernanceCodeownersWith b1 b2 subs (tracked.filter (· != "a/m")) coValid).isOk = false ∧
    (checkGovernanceCodeownersWith b1 b2 subs (tracked.filter (· != "t/g")) coValid).isOk = false ∧
    (checkGovernanceCodeownersWith b1 (GovernancePathSpec.exactFile ["a", "m"] :: b2) subs tracked "* @u").isOk = false ∧
    (checkGovernanceCodeownersWith b1 [GovernancePathSpec.subtree ["t"]] subs tracked "* @u").isOk = false ∧
    (checkGovernanceCodeownersWith [GovernancePathSpec.subtree ["r"]] b2 subs tracked "* @u").isOk = false := by
  decide

private theorem selfCheck_codeowners_governance_buckets :
    bucket1GovernanceSpecs.length = 54 ∧
    bucket2GovernanceSpecs.length = 12 ∧
    bucket1GovernanceSpecs.contains (.exactFile ["docs", "mission-contract.md"]) = true ∧
    bucket1GovernanceSpecs.contains (.exactFile ["docs", "architectural-intent.md"]) = true ∧
    bucket1GovernanceSpecs.contains (.exactFile ["docs", "learned-only-binding.md"]) = true ∧
    bucket1GovernanceSpecs.contains (.subtree ["lean", "AcornVerif", "Intent"]) = true ∧
    bucket1GovernanceSpecs.contains (.subtree ["lean", "AcornTools", "Boundary", "Departures"]) = true ∧
    bucket1GovernanceSpecs.contains (.exactFile [".no-mistakes.yaml"]) = true ∧
    bucket1GovernanceSpecs.contains (.exactFile [".github", "CODEOWNERS"]) = true ∧
    bucket1GovernanceSpecs.contains (.exactFile ["docs", "studies", "autonomous-budget.json"]) = true ∧
    bucket2GovernanceSpecs.contains (.exactFile ["lean", "Entry", "WireAgent.lean"]) = true ∧
    bucket2GovernanceSpecs.contains (.exactFile ["docs", "prior-art-review.md"]) = true ∧
    bucket2GovernanceSpecs.contains (.exactFile ["lean", "AcornVerif", "Targets", "AgentV2Certificates.lean"]) = true ∧
    bucket2GovernanceSpecs.contains (.exactFile ["lean", "AcornVerif", "Targets", "Layer1V2Certificates.lean"]) = true ∧
    matchesAnyGovernanceSpec bucket1GovernanceSpecs ["lean", "AcornTools", "Boundary", "Departures", "Blessed.lean"] = true ∧
    matchesAnyGovernanceSpec bucket2GovernanceSpecs ["lean", "AcornTools", "Boundary", "Departures", "Blessed.lean"] = false ∧
    matchesAnyGovernanceSpec bucket2GovernanceSpecs ["lean", "AcornTools", "Gate.lean"] = true ∧
    matchesAnyGovernanceSpec bucket1GovernanceSpecs ["lean", "AcornVerif", "Targets", "AgentV2Certificates.lean"] = false ∧
    matchesAnyGovernanceSpec bucket1GovernanceSpecs ["lean", "AcornVerif", "Targets", "Registry.lean"] = true ∧
    requiredGovernanceSubtrees = [["docs", "adr"], ["docs", "studies"]] ∧
    (checkGovernanceCodeownersCore ["MISSION.md"] "/MISSION.md @u").isOk = false := by
  decide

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
  decide

end AcornDocHygiene
