module

import AcornTools.Corpus.Codeowners

public section

namespace AcornDocHygiene

@[expose] def registeredTopLevelDocs : List String := [
  "architectural-intent.md",
  "architecture-foundation.md",
  "baseline-assessment.md",
  "challenge-board.md",
  "challenges.md",
  "design.md",
  "frontier.md",
  "learned-only-binding.md",
  "mission-admission.md",
  "mission-contract.md",
  "pareto-frontier.md",
  "performance-engineering.md",
  "prior-art-review.md",
  "referee-prompt.md",
  "review-protocol.md",
  "roadmap.md",
  "spec-first-pilot.md",
  "verification.md",
  "viewer-ux.md"
]

@[expose] def permanentStubDocs : List String := [
  "spec-first-pilot.md"
]

@[expose] def activeNormativeDocs : List String :=
  registeredTopLevelDocs.filter fun name => !permanentStubDocs.contains name

private def isAsciiWordChar (c : Char) : Bool :=
  ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z') || isAsciiDigit c || c == '_'

private def isWordBoundary (prev? : Option Char) : Bool :=
  match prev? with
  | none => true
  | some c => !isAsciiWordChar c

private def studiesDirChars : List Char := ['s', 't', 'u', 'd', 'i', 'e', 's']

private def startsWithUnderscoreChars : List Char → Bool
  | '_' :: _ => true
  | _ => false

private def checkTrackedPathsLoopChars (registry : List (List Char)) :
    List (List Char) → List (List Char) → Except String (List (List Char))
  | [], seen => .ok seen
  | pathChars :: rest, seen =>
    let parts := splitOnChar '/' pathChars
    match parts with
    | dir :: [name] =>
      if dir == docsDirChars then
        if isMarkdownFileChars name && !startsWithUnderscoreChars name then
          if registry.contains name then
            let nextSeen := if seen.contains name then seen else name :: seen
            checkTrackedPathsLoopChars registry rest nextSeen
          else
            .error s!"doc-hygiene: unregistered top-level doc: {String.ofList pathChars}"
        else
          checkTrackedPathsLoopChars registry rest seen
      else
        checkTrackedPathsLoopChars registry rest seen
    | dir :: sub :: _ :: _ =>
      if dir == docsDirChars && (sub == adrDirChars || sub == studiesDirChars) then
        checkTrackedPathsLoopChars registry rest seen
      else if dir == docsDirChars then
        match parts.getLast? with
        | some fileName =>
          if isMarkdownFileChars fileName && !startsWithUnderscoreChars fileName then
            .error s!"doc-hygiene: unregistered doc outside docs/adr/ and docs/studies/: {String.ofList pathChars}"
          else
            checkTrackedPathsLoopChars registry rest seen
        | none => checkTrackedPathsLoopChars registry rest seen
      else
        checkTrackedPathsLoopChars registry rest seen
    | _ => checkTrackedPathsLoopChars registry rest seen

private def checkAllRegisteredSeen (seen : List (List Char)) :
    List (List Char) → Except String Unit
  | [] => .ok ()
  | name :: rest =>
    if seen.contains name then
      checkAllRegisteredSeen seen rest
    else
      .error s!"doc-hygiene: missing registered top-level doc: docs/{String.ofList name}"

private def checkTrackedRegistryChars (registry tracked : List (List Char)) :
    Except String Unit :=
  match checkTrackedPathsLoopChars registry tracked [] with
  | .error msg => .error msg
  | .ok seen => checkAllRegisteredSeen seen registry

private def checkTrackedRegistryWith (registry : List String) (tracked : List String) :
    Except String Unit :=
  checkTrackedRegistryChars (registry.map String.toList) (tracked.map String.toList)

private theorem checkTrackedRegistryWith_eq_chars (registry tracked : List String) :
    checkTrackedRegistryWith registry tracked =
      checkTrackedRegistryChars (registry.map String.toList) (tracked.map String.toList) := rfl

private def checkTrackedRegistryCore (tracked : List String) : Except String Unit :=
  checkTrackedRegistryWith registeredTopLevelDocs tracked

private theorem checkTrackedRegistryCore_eq_chars (tracked : List String) :
    checkTrackedRegistryCore tracked =
      checkTrackedRegistryChars (registeredTopLevelDocs.map String.toList)
        (tracked.map String.toList) := rfl

private def dropTrailingSpacesTabs (cs : List Char) : List Char :=
  (cs.reverse.dropWhile fun c => c == ' ' || c == '\t').reverse

private def stripOptionalClosingHashes (cs : List Char) : List Char :=
  let trimmed := dropTrailingSpacesTabs cs
  let rev := trimmed.reverse
  let afterHashes := rev.dropWhile (· == '#')
  if afterHashes.length == rev.length then
    trimmed
  else
    match afterHashes with
    | [] => []
    | c :: _ =>
      if c == ' ' || c == '\t' then
        dropTrailingSpacesTabs afterHashes.reverse
      else
        trimmed

private def parseAtxHeading (cs : List Char) : Option (Nat × List Char) :=
  match stripUpTo3Spaces 0 cs with
  | some ('#' :: rest) =>
    let (extra, tail) := countChar '#' rest
    let level := extra + 1
    if level ≤ 6 then
      match tail with
      | [] => some (level, [])
      | ' ' :: after | '\t' :: after =>
        let content := after.dropWhile fun c => c == ' ' || c == '\t'
        some (level, stripOptionalClosingHashes content)
      | _ => none
    else
      none
  | _ => none

private def overviewTitleChars : List Char :=
  ['P', 'l', 'a', 'i', 'n', '-', 'E', 'n', 'g', 'l', 'i', 's', 'h', ' ', 'o', 'v', 'e', 'r', 'v', 'i', 'e', 'w']

private def checkPlainEnglishOverviewLoop (path : String) :
    List ScannedLine → Bool → Bool → Bool → Except String Unit
  | [], foundFirstH2, _, hasOverviewText =>
    if !foundFirstH2 then
      .error s!"{path}: missing required first '## Plain-English overview' heading"
    else if !hasOverviewText then
      .error s!"{path}: '## Plain-English overview' section must not be empty"
    else
      .ok ()
  | .fenceOpen lineNo kind :: rest, foundFirstH2, inOverview, hasOverviewText =>
    if inOverview then
      .error s!"{path}:{lineNo}: fenced code block ({kind}) is forbidden inside ## Plain-English overview"
    else
      checkPlainEnglishOverviewLoop path rest foundFirstH2 inOverview hasOverviewText
  | .fenceClose _ :: rest, foundFirstH2, inOverview, hasOverviewText =>
    checkPlainEnglishOverviewLoop path rest foundFirstH2 inOverview hasOverviewText
  | .visible lineNo chars :: rest, foundFirstH2, inOverview, hasOverviewText =>
    match parseAtxHeading chars with
    | some (level, title) =>
      if inOverview then
        checkPlainEnglishOverviewLoop path rest foundFirstH2 false hasOverviewText
      else if !foundFirstH2 && level == 2 then
        if title == overviewTitleChars then
          checkPlainEnglishOverviewLoop path rest true true hasOverviewText
        else
          .error s!"{path}:{lineNo}: first '##' heading must be '## Plain-English overview', found '## {String.ofList title}'"
      else
        checkPlainEnglishOverviewLoop path rest foundFirstH2 inOverview hasOverviewText
    | none =>
      if inOverview then
        if chars.contains '`' then
          .error s!"{path}:{lineNo}: raw backtick is forbidden inside ## Plain-English overview"
        else
          let nextHasText := hasOverviewText || !(trimAsciiChars chars).isEmpty
          checkPlainEnglishOverviewLoop path rest foundFirstH2 true nextHasText
      else
        checkPlainEnglishOverviewLoop path rest foundFirstH2 false hasOverviewText

private def checkPlainEnglishOverviewScanned (path : String) (scanned : List ScannedLine) :
    Except String Unit :=
  checkPlainEnglishOverviewLoop path scanned false false false

private def checkPlainEnglishOverviewChars (path : String) (chars : List Char) :
    Except String Unit :=
  match scanMarkdownLoop path (splitOnChar '\n' chars) 1 none false [] with
  | .error msg => .error msg
  | .ok scanned => checkPlainEnglishOverviewScanned path scanned

private def checkPlainEnglishOverviewCore (path : String) (text : String) :
    Except String Unit :=
  checkPlainEnglishOverviewChars path text.toList

private theorem checkPlainEnglishOverviewCore_eq_chars (path text : String) :
    checkPlainEnglishOverviewCore path text = checkPlainEnglishOverviewChars path text.toList := rfl

private def appendNormalizedLine : Bool → List Char → List Char → List Char
  | _, [], acc => acc
  | prevSpace, c :: rest, acc =>
    if isAsciiSpace c then
      if prevSpace then
        appendNormalizedLine true rest acc
      else
        appendNormalizedLine true rest (' ' :: acc)
    else
      appendNormalizedLine false rest (toAsciiLower c :: acc)

private def flushParagraph (curStart? : Option Nat) (curCharsRev : List Char)
    (acc : List (Nat × List Char)) : List (Nat × List Char) :=
  match curStart? with
  | none => acc
  | some startLine =>
    let trimmed := (curCharsRev.dropWhile (· == ' ')).reverse
    (startLine, trimmed) :: acc

private def extractParagraphsAux :
    List ScannedLine → Option Nat → List Char → List (Nat × List Char) → List (Nat × List Char)
  | [], curStart?, curCharsRev, acc =>
    (flushParagraph curStart? curCharsRev acc).reverse
  | .fenceOpen _ _ :: rest, curStart?, curCharsRev, acc =>
    extractParagraphsAux rest none [] (flushParagraph curStart? curCharsRev acc)
  | .fenceClose _ :: rest, curStart?, curCharsRev, acc =>
    extractParagraphsAux rest none [] (flushParagraph curStart? curCharsRev acc)
  | .visible lineNo chars :: rest, curStart?, curCharsRev, acc =>
    let trimmed := trimAsciiChars chars
    if trimmed.isEmpty then
      extractParagraphsAux rest none [] (flushParagraph curStart? curCharsRev acc)
    else if (parseAtxHeading chars).isSome || startsWithChars ['|'] trimmed then
      let acc' := flushParagraph curStart? curCharsRev acc
      let singleRev := appendNormalizedLine true trimmed []
      extractParagraphsAux rest none [] (flushParagraph (some lineNo) singleRev acc')
    else
      match curStart? with
      | none =>
        let nextRev := appendNormalizedLine true trimmed []
        extractParagraphsAux rest (some lineNo) nextRev acc
      | some startLine =>
        let sepRev := match curCharsRev with
          | ' ' :: _ => curCharsRev
          | _ => ' ' :: curCharsRev
        let nextRev := appendNormalizedLine true trimmed sepRev
        extractParagraphsAux rest (some startLine) nextRev acc

private def hasWordPrefixAux (pat : List Char) : Option Char → List Char → Bool
  | _, [] => false
  | prev?, c :: rest =>
    (isWordBoundary prev? && startsWithChars pat (c :: rest)) ||
      hasWordPrefixAux pat (some c) rest

private def hasWordPrefixChars (pat chars : List Char) : Bool :=
  hasWordPrefixAux pat none chars

private def ownerChars : List Char := ['o', 'w', 'n', 'e', 'r']

private def refereeChars : List Char := ['r', 'e', 'f', 'e', 'r', 'e', 'e']

private def auditChars : List Char := ['a', 'u', 'd', 'i', 't']

private def independentReadingChars : List Char :=
  ['i', 'n', 'd', 'e', 'p', 'e', 'n', 'd', 'e', 'n', 't', ' ', 'r', 'e', 'a', 'd', 'i', 'n', 'g']

private def independentHyphenReadingChars : List Char :=
  ['i', 'n', 'd', 'e', 'p', 'e', 'n', 'd', 'e', 'n', 't', '-', 'r', 'e', 'a', 'd', 'i', 'n', 'g']

private def changedBracketChars : List Char :=
  ['[', 'c', 'h', 'a', 'n', 'g', 'e', 'd', ' ', '2', '0', '2']

private def correctionBracketChars : List Char :=
  ['[', 'c', 'o', 'r', 'r', 'e', 'c', 't', 'i', 'o', 'n', ' ', 'o', 'f', ' ', 'd', 'e', 's', 'c', 'r', 'i', 'p', 't', 'i', 'o', 'n', ',', ' ', '2', '0', '2']

private def formerlyStarChars : List Char :=
  ['f', 'o', 'r', 'm', 'e', 'r', 'l', 'y', ' ', '*']

private def isOnIsoDate202xAt : List Char → Bool
  | 'o' :: 'n' :: ' ' :: '2' :: '0' :: '2' :: y :: '-' :: m1 :: m2 :: '-' :: d1 :: d2 :: rest =>
    isAsciiDigit y && isAsciiDigit m1 && isAsciiDigit m2 &&
      isAsciiDigit d1 && isAsciiDigit d2 && isWordBoundary rest.head?
  | _ => false

private def hasOnIsoDate202xAux : Option Char → List Char → Bool
  | _, [] => false
  | prev?, c :: rest =>
    (isWordBoundary prev? && isOnIsoDate202xAt (c :: rest)) ||
      hasOnIsoDate202xAux (some c) rest

private def hasOnIsoDate202x (chars : List Char) : Bool :=
  hasOnIsoDate202xAux none chars

private def hasCourtReporterNarration (chars : List Char) : Bool :=
  hasWordPrefixChars ownerChars chars ||
    hasWordPrefixChars refereeChars chars ||
    hasWordPrefixChars auditChars chars ||
    hasWordPrefixChars independentReadingChars chars ||
    hasWordPrefixChars independentHyphenReadingChars chars

private def matchPrefixThenDigit : List Char → List Char → Bool
  | [], d :: _ => isAsciiDigit d
  | [], [] => false
  | p :: ps, c :: cs => p == c && matchPrefixThenDigit ps cs
  | _ :: _, [] => false

private def hasBracketYear202xAux (pfx : List Char) : List Char → Bool
  | [] => false
  | c :: rest => matchPrefixThenDigit pfx (c :: rest) || hasBracketYear202xAux pfx rest

private def hasChangedBracket202x (chars : List Char) : Bool :=
  hasBracketYear202xAux changedBracketChars chars

private def hasCorrectionBracket202x (chars : List Char) : Bool :=
  hasBracketYear202xAux correctionBracketChars chars

private def checkParagraphCourtReporter (path : String) (lineNo : Nat) (chars : List Char) :
    Except String Unit :=
  if hasOnIsoDate202x chars && hasCourtReporterNarration chars then
    .error s!"{path}:{lineNo}: court-reporter date narration is forbidden in normative docs"
  else if hasChangedBracket202x chars then
    .error s!"{path}:{lineNo}: inline '[changed 202X...]' ledger is forbidden in normative docs"
  else if hasCorrectionBracket202x chars then
    .error s!"{path}:{lineNo}: inline '[correction of description, 202X...]' ledger is forbidden in normative docs"
  else if hasWordPrefixChars formerlyStarChars chars then
    .error s!"{path}:{lineNo}: inline historical 'formerly *...*' scar is forbidden in normative docs"
  else
    .ok ()

private def checkCourtReporterLoop (path : String) : List (Nat × List Char) → Except String Unit
  | [] => .ok ()
  | (lineNo, paraChars) :: rest =>
    match checkParagraphCourtReporter path lineNo paraChars with
    | .error msg => .error msg
    | .ok () => checkCourtReporterLoop path rest

private def checkCourtReporterScanned (path : String) (scanned : List ScannedLine) :
    Except String Unit :=
  checkCourtReporterLoop path (extractParagraphsAux scanned none [] [])

private def checkCourtReporterAndScarsChars (path : String) (chars : List Char) :
    Except String Unit :=
  match scanMarkdownLoop path (splitOnChar '\n' chars) 1 none false [] with
  | .error msg => .error msg
  | .ok scanned => checkCourtReporterScanned path scanned

private def checkCourtReporterAndScarsCore (path : String) (text : String) :
    Except String Unit :=
  checkCourtReporterAndScarsChars path text.toList

private theorem checkCourtReporterAndScarsCore_eq_chars (path text : String) :
    checkCourtReporterAndScarsCore path text = checkCourtReporterAndScarsChars path text.toList := rfl

private def checkNormativeDocChars (path : String) (chars : List Char) : Except String Unit :=
  match scanMarkdownLoop path (splitOnChar '\n' chars) 1 none false [] with
  | .error msg => .error msg
  | .ok scanned =>
    match checkPlainEnglishOverviewScanned path scanned with
    | .error msg => .error msg
    | .ok () => checkCourtReporterScanned path scanned

private def checkNormativeDocCore (path : String) (text : String) : Except String Unit :=
  checkNormativeDocChars path text.toList

private theorem checkNormativeDocCore_eq_chars (path text : String) :
    checkNormativeDocCore path text = checkNormativeDocChars path text.toList := rfl

private def lookupSingleDocument (documents : List (String × String)) (path : String) :
    Except String String :=
  match documents.filter fun pair => pair.1 == path with
  | [(_, text)] => .ok text
  | [] => .error s!"doc-hygiene: missing document content for normative doc: {path}"
  | _ => .error s!"doc-hygiene: duplicate document content for normative doc: {path}"

private def checkNormativeDocsLoop (documents : List (String × String)) :
    List String → Except String Unit
  | [] => .ok ()
  | name :: rest =>
    let path := "docs/" ++ name
    match lookupSingleDocument documents path with
    | .error msg => .error msg
    | .ok text =>
      match checkNormativeDocCore path text with
      | .error msg => .error msg
      | .ok () => checkNormativeDocsLoop documents rest

private def checkPureWith (registry stubs : List String) (tracked : List String)
    (documents : List (String × String)) : Except String Unit :=
  match checkTrackedRegistryWith registry tracked with
  | .error msg => .error msg
  | .ok () =>
    let active := registry.filter fun name => !stubs.contains name
    checkNormativeDocsLoop documents active

private def checkPureCore (tracked : List String) (documents : List (String × String))
    (codeowners : String) : Except String Unit :=
  match checkPureWith registeredTopLevelDocs permanentStubDocs tracked documents with
  | .error msg => .error msg
  | .ok () =>
    match lookupSingleDocument documents "docs/review-protocol.md" with
    | .error msg => .error msg
    | .ok reviewProtocol =>
      checkCodeownersCore tracked codeowners reviewProtocol

def checkTrackedRegistry (tracked : List String) : Except String Unit :=
  checkTrackedRegistryCore tracked

def checkPlainEnglishOverview (path : String) (text : String) : Except String Unit :=
  checkPlainEnglishOverviewCore path text

def checkCourtReporterAndScars (path : String) (text : String) : Except String Unit :=
  checkCourtReporterAndScarsCore path text

def checkNormativeDoc (path : String) (text : String) : Except String Unit :=
  checkNormativeDocCore path text

def checkCodeowners (tracked : List String) (codeowners : String) (reviewProtocol : String) :
    Except String Unit :=
  checkCodeownersCore tracked codeowners reviewProtocol

def checkPure (tracked : List String) (documents : List (String × String))
    (codeowners : String) : Except String Unit :=
  checkPureCore tracked documents codeowners

def check (tracked : Array String) (documents : Array (String × String))
    (codeowners : String) : IO Unit :=
  IO.ofExcept (checkPureCore tracked.toList documents.toList codeowners)

private def validTrackedFixture : List String := [
  "README.md",
  "docs/adr/README.md",
  "docs/studies/s1/protocol.md",
  "docs/challenge-board.json",
  "docs/assets/oak-loop-dark.svg",
  "docs/_draft.md",
  "docs/architectural-intent.md",
  "docs/architecture-foundation.md",
  "docs/baseline-assessment.md",
  "docs/challenge-board.md",
  "docs/challenges.md",
  "docs/design.md",
  "docs/frontier.md",
  "docs/learned-only-binding.md",
  "docs/mission-admission.md",
  "docs/mission-contract.md",
  "docs/pareto-frontier.md",
  "docs/performance-engineering.md",
  "docs/prior-art-review.md",
  "docs/referee-prompt.md",
  "docs/review-protocol.md",
  "docs/roadmap.md",
  "docs/spec-first-pilot.md",
  "docs/verification.md",
  "docs/viewer-ux.md"
]

private theorem selfCheck_hygiene_charConstants :
    String.ofList studiesDirChars = "studies" ∧
    String.ofList overviewTitleChars = "Plain-English overview" ∧
    String.ofList ownerChars = "owner" ∧
    String.ofList refereeChars = "referee" ∧
    String.ofList auditChars = "audit" ∧
    String.ofList independentReadingChars = "independent reading" ∧
    String.ofList independentHyphenReadingChars = "independent-reading" ∧
    String.ofList changedBracketChars = "[changed 202" ∧
    String.ofList correctionBracketChars = "[correction of description, 202" ∧
    String.ofList formerlyStarChars = "formerly *" :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private def registeredTopLevelDocChars : List (List Char) := [
  ['a', 'r', 'c', 'h', 'i', 't', 'e', 'c', 't', 'u', 'r', 'a', 'l', '-', 'i', 'n', 't', 'e', 'n', 't', '.', 'm', 'd'],
  ['a', 'r', 'c', 'h', 'i', 't', 'e', 'c', 't', 'u', 'r', 'e', '-', 'f', 'o', 'u', 'n', 'd', 'a', 't', 'i', 'o', 'n', '.', 'm', 'd'],
  ['b', 'a', 's', 'e', 'l', 'i', 'n', 'e', '-', 'a', 's', 's', 'e', 's', 's', 'm', 'e', 'n', 't', '.', 'm', 'd'],
  ['c', 'h', 'a', 'l', 'l', 'e', 'n', 'g', 'e', '-', 'b', 'o', 'a', 'r', 'd', '.', 'm', 'd'],
  ['c', 'h', 'a', 'l', 'l', 'e', 'n', 'g', 'e', 's', '.', 'm', 'd'],
  ['d', 'e', 's', 'i', 'g', 'n', '.', 'm', 'd'],
  ['f', 'r', 'o', 'n', 't', 'i', 'e', 'r', '.', 'm', 'd'],
  ['l', 'e', 'a', 'r', 'n', 'e', 'd', '-', 'o', 'n', 'l', 'y', '-', 'b', 'i', 'n', 'd', 'i', 'n', 'g', '.', 'm', 'd'],
  ['m', 'i', 's', 's', 'i', 'o', 'n', '-', 'a', 'd', 'm', 'i', 's', 's', 'i', 'o', 'n', '.', 'm', 'd'],
  ['m', 'i', 's', 's', 'i', 'o', 'n', '-', 'c', 'o', 'n', 't', 'r', 'a', 'c', 't', '.', 'm', 'd'],
  ['p', 'a', 'r', 'e', 't', 'o', '-', 'f', 'r', 'o', 'n', 't', 'i', 'e', 'r', '.', 'm', 'd'],
  ['p', 'e', 'r', 'f', 'o', 'r', 'm', 'a', 'n', 'c', 'e', '-', 'e', 'n', 'g', 'i', 'n', 'e', 'e', 'r', 'i', 'n', 'g', '.', 'm', 'd'],
  ['p', 'r', 'i', 'o', 'r', '-', 'a', 'r', 't', '-', 'r', 'e', 'v', 'i', 'e', 'w', '.', 'm', 'd'],
  ['r', 'e', 'f', 'e', 'r', 'e', 'e', '-', 'p', 'r', 'o', 'm', 'p', 't', '.', 'm', 'd'],
  ['r', 'e', 'v', 'i', 'e', 'w', '-', 'p', 'r', 'o', 't', 'o', 'c', 'o', 'l', '.', 'm', 'd'],
  ['r', 'o', 'a', 'd', 'm', 'a', 'p', '.', 'm', 'd'],
  ['s', 'p', 'e', 'c', '-', 'f', 'i', 'r', 's', 't', '-', 'p', 'i', 'l', 'o', 't', '.', 'm', 'd'],
  ['v', 'e', 'r', 'i', 'f', 'i', 'c', 'a', 't', 'i', 'o', 'n', '.', 'm', 'd'],
  ['v', 'i', 'e', 'w', 'e', 'r', '-', 'u', 'x', '.', 'm', 'd']
]

private def validTrackedExtraChars : List (List Char) := [
  ['R', 'E', 'A', 'D', 'M', 'E', '.', 'm', 'd'],
  docsDirChars ++ '/' :: adrDirChars ++ ['/', 'R', 'E', 'A', 'D', 'M', 'E', '.', 'm', 'd'],
  docsDirChars ++ '/' :: studiesDirChars ++ ['/', 's', '1', '/', 'p', 'r', 'o', 't', 'o', 'c', 'o', 'l', '.', 'm', 'd'],
  docsDirChars ++ ['/', 'c', 'h', 'a', 'l', 'l', 'e', 'n', 'g', 'e', '-', 'b', 'o', 'a', 'r', 'd', '.', 'j', 's', 'o', 'n'],
  docsDirChars ++ ['/', 'a', 's', 's', 'e', 't', 's', '/', 'o', 'a', 'k', '-', 'l', 'o', 'o', 'p', '-', 'd', 'a', 'r', 'k', '.', 's', 'v', 'g'],
  docsDirChars ++ ['/', '_', 'd', 'r', 'a', 'f', 't', '.', 'm', 'd']
]

private theorem map_toList_ofList :
    ∀ (xs : List (List Char)), (xs.map String.ofList).map String.toList = xs
  | [] => rfl
  | x :: rest => by
    rw [List.map_cons, List.map_cons, String.toList_ofList, map_toList_ofList rest]

private theorem registeredTopLevelDocs_eq_ofList :
    registeredTopLevelDocs = registeredTopLevelDocChars.map String.ofList := rfl

private theorem registeredTopLevelDocs_toList :
    registeredTopLevelDocs.map String.toList = registeredTopLevelDocChars := by
  rw [registeredTopLevelDocs_eq_ofList, map_toList_ofList]

private theorem validTrackedFixture_eq_ofList :
    validTrackedFixture =
      (validTrackedExtraChars ++
        registeredTopLevelDocChars.map (fun cs => docsDirChars ++ '/' :: cs)).map String.ofList := rfl

private theorem validTrackedFixture_toList :
    validTrackedFixture.map String.toList =
      validTrackedExtraChars ++
        registeredTopLevelDocChars.map (fun cs => docsDirChars ++ '/' :: cs) := by
  rw [validTrackedFixture_eq_ofList, map_toList_ofList]

private theorem ofList_beq_ofList (a b : List Char) :
    (String.ofList a == String.ofList b) = (a == b) := by
  cases h : a == b with
  | true =>
    have hab : a = b := eq_of_beq h
    rw [hab, beq_self_eq_true]
  | false =>
    apply beq_false_of_ne
    intro heq
    have hab : a = b := String.ofList_injective heq
    rw [hab, beq_self_eq_true] at h
    cases h

private theorem contains_map_ofList :
    ∀ (xs : List (List Char)) (y : List Char),
      (xs.map String.ofList).contains (String.ofList y) = xs.contains y
  | [], _ => rfl
  | x :: rest, y => by
    simp only [List.map_cons, List.contains_cons, ofList_beq_ofList, contains_map_ofList rest y]

private theorem eraseDupsBy_loop_map_ofList :
    ∀ (xs acc : List (List Char)),
      List.eraseDupsBy.loop (· == ·) (xs.map String.ofList) (acc.map String.ofList) =
        (List.eraseDupsBy.loop (· == ·) xs acc).map String.ofList
  | [], acc => by
    simp only [List.map_nil, List.eraseDupsBy.loop, List.map_reverse]
  | x :: rest, acc => by
    have hAny :
        (acc.map String.ofList).any (fun y => String.ofList x == y) =
          acc.any (fun y => x == y) := by
      rw [List.any_map]
      congr 1
      funext y
      exact ofList_beq_ofList x y
    simp only [List.map_cons, List.eraseDupsBy.loop, hAny]
    cases h : acc.any (fun y => x == y) with
    | true =>
      exact eraseDupsBy_loop_map_ofList rest acc
    | false =>
      have := eraseDupsBy_loop_map_ofList rest (x :: acc)
      simpa only [List.map_cons] using this

private theorem selfCheck_registry_invariants :
    registeredTopLevelDocs.length = 19 ∧
    activeNormativeDocs.length = 18 ∧
    registeredTopLevelDocs.eraseDups = registeredTopLevelDocs ∧
    registeredTopLevelDocs.contains "decision-contracts.md" = false ∧
    registeredTopLevelDocs.contains "referee-prompt.md" = true ∧
    registeredTopLevelDocs.contains "spec-first-pilot.md" = true ∧
    activeNormativeDocs.contains "spec-first-pilot.md" = false := by
  have hStub : permanentStubDocs =
      [['s', 'p', 'e', 'c', '-', 'f', 'i', 'r', 's', 't', '-', 'p', 'i', 'l', 'o', 't', '.', 'm', 'd']].map
        String.ofList := rfl
  have hActive : activeNormativeDocs =
      (registeredTopLevelDocChars.filter fun cs =>
        !([['s', 'p', 'e', 'c', '-', 'f', 'i', 'r', 's', 't', '-', 'p', 'i', 'l', 'o', 't', '.', 'm', 'd']]).contains cs).map
        String.ofList := by
    unfold activeNormativeDocs
    rw [registeredTopLevelDocs_eq_ofList, hStub, List.filter_map]
    apply congrArg (List.map String.ofList)
    apply congrArg (fun p => registeredTopLevelDocChars.filter p)
    funext cs
    simp only [Function.comp_def, contains_map_ofList]
  have hErase : registeredTopLevelDocs.eraseDups = registeredTopLevelDocs := by
    rw [registeredTopLevelDocs_eq_ofList]
    unfold List.eraseDups List.eraseDupsBy
    have hLoop := eraseDupsBy_loop_map_ofList registeredTopLevelDocChars []
    rw [List.map_nil] at hLoop
    rw [hLoop]
    exact congrArg (List.map String.ofList) (by decide +kernel)
  have hDc : "decision-contracts.md" =
      String.ofList ['d', 'e', 'c', 'i', 's', 'i', 'o', 'n', '-', 'c', 'o', 'n', 't', 'r', 'a', 'c', 't', 's', '.', 'm', 'd'] := rfl
  have hRp : "referee-prompt.md" =
      String.ofList ['r', 'e', 'f', 'e', 'r', 'e', 'e', '-', 'p', 'r', 'o', 'm', 'p', 't', '.', 'm', 'd'] := rfl
  have hSp : "spec-first-pilot.md" =
      String.ofList ['s', 'p', 'e', 'c', '-', 'f', 'i', 'r', 's', 't', '-', 'p', 'i', 'l', 'o', 't', '.', 'm', 'd'] := rfl
  refine ⟨rfl, ?_, hErase, ?_, ?_, ?_, ?_⟩
  · rw [hActive, List.length_map]; decide +kernel
  · rw [registeredTopLevelDocs_eq_ofList, hDc, contains_map_ofList]; decide +kernel
  · rw [registeredTopLevelDocs_eq_ofList, hRp, contains_map_ofList]; decide +kernel
  · rw [registeredTopLevelDocs_eq_ofList, hSp, contains_map_ofList]; decide +kernel
  · rw [hActive, hSp, contains_map_ofList]; decide +kernel

private theorem selfCheck_checkTrackedRegistry_admits_all_19 :
    (checkTrackedRegistryCore validTrackedFixture).isOk = true := by
  rw [checkTrackedRegistryCore_eq_chars, registeredTopLevelDocs_toList, validTrackedFixture_toList]
  decide +kernel

private theorem selfCheck_checkTrackedRegistry_rejects_deleted :
    (checkTrackedRegistryCore ("docs/decision-contracts.md" :: validTrackedFixture)).isOk = false := by
  have hDel : ("docs/decision-contracts.md").toList =
      docsDirChars ++ ['/', 'd', 'e', 'c', 'i', 's', 'i', 'o', 'n', '-', 'c', 'o', 'n', 't', 'r', 'a', 'c', 't', 's', '.', 'm', 'd'] :=
    String.toList_ofList
  rw [checkTrackedRegistryCore_eq_chars, registeredTopLevelDocs_toList, List.map_cons,
    hDel, validTrackedFixture_toList]
  decide +kernel

private theorem selfCheck_checkTrackedRegistry_cases :
    let reg := ["design.md", "verification.md"]
    let base := [
      "README.md",
      "docs/adr/README.md",
      "docs/studies/s1/protocol.md",
      "docs/challenge-board.json",
      "docs/assets/oak-loop-dark.svg",
      "docs/_draft.md",
      "docs/design.md",
      "docs/verification.md"
    ]
    (checkTrackedRegistryWith reg base).isOk = true ∧
    (checkTrackedRegistryWith reg ("docs/extra-guide.md" :: base)).isOk = false ∧
    (checkTrackedRegistryWith reg ("docs/Extra.MD" :: base)).isOk = false ∧
    (checkTrackedRegistryWith reg ("docs/extra.markdown" :: base)).isOk = false ∧
    (checkTrackedRegistryWith reg ("docs/notes/sneaky.md" :: base)).isOk = false ∧
    (checkTrackedRegistryWith reg ("docs/adr.md" :: base)).isOk = false ∧
    (checkTrackedRegistryWith reg ("docs//design.md" :: base)).isOk = false ∧
    (checkTrackedRegistryWith reg (base.filter (· != "docs/verification.md"))).isOk = false := by
  intro reg base
  let regChars : List (List Char) := [
    ['d', 'e', 's', 'i', 'g', 'n', '.', 'm', 'd'],
    ['v', 'e', 'r', 'i', 'f', 'i', 'c', 'a', 't', 'i', 'o', 'n', '.', 'm', 'd']
  ]
  let baseChars : List (List Char) :=
    validTrackedExtraChars ++ [
      docsDirChars ++ ['/', 'd', 'e', 's', 'i', 'g', 'n', '.', 'm', 'd'],
      docsDirChars ++ ['/', 'v', 'e', 'r', 'i', 'f', 'i', 'c', 'a', 't', 'i', 'o', 'n', '.', 'm', 'd']
    ]
  have hRegEq : reg = regChars.map String.ofList := rfl
  have hBaseEq : base = baseChars.map String.ofList := rfl
  have hRegTL : reg.map String.toList = regChars := by rw [hRegEq, map_toList_ofList]
  have hBaseTL : base.map String.toList = baseChars := by rw [hBaseEq, map_toList_ofList]
  have hVerif : "docs/verification.md" =
      String.ofList (docsDirChars ++ ['/', 'v', 'e', 'r', 'i', 'f', 'i', 'c', 'a', 't', 'i', 'o', 'n', '.', 'm', 'd']) := rfl
  have hFilt : (base.filter (· != "docs/verification.md")).map String.toList =
      baseChars.filter (· != (docsDirChars ++ ['/', 'v', 'e', 'r', 'i', 'f', 'i', 'c', 'a', 't', 'i', 'o', 'n', '.', 'm', 'd'])) := by
    rw [hBaseEq, hVerif, List.filter_map]
    have hP : (fun cs => (String.ofList cs !=
        String.ofList (docsDirChars ++ ['/', 'v', 'e', 'r', 'i', 'f', 'i', 'c', 'a', 't', 'i', 'o', 'n', '.', 'm', 'd']))) =
        (fun cs => (cs != (docsDirChars ++ ['/', 'v', 'e', 'r', 'i', 'f', 'i', 'c', 'a', 't', 'i', 'o', 'n', '.', 'm', 'd']))) := by
      funext cs
      simp only [bne, ofList_beq_ofList]
    rw [show (fun x => x != String.ofList (docsDirChars ++ ['/', 'v', 'e', 'r', 'i', 'f', 'i', 'c', 'a', 't', 'i', 'o', 'n', '.', 'm', 'd'])) ∘ String.ofList =
        (fun cs => cs != (docsDirChars ++ ['/', 'v', 'e', 'r', 'i', 'f', 'i', 'c', 'a', 't', 'i', 'o', 'n', '.', 'm', 'd'])) from hP]
    exact map_toList_ofList _
  have hE1 : ("docs/extra-guide.md").toList =
      docsDirChars ++ ['/', 'e', 'x', 't', 'r', 'a', '-', 'g', 'u', 'i', 'd', 'e', '.', 'm', 'd'] := String.toList_ofList
  have hE2 : ("docs/Extra.MD").toList =
      docsDirChars ++ ['/', 'E', 'x', 't', 'r', 'a', '.', 'M', 'D'] := String.toList_ofList
  have hE3 : ("docs/extra.markdown").toList =
      docsDirChars ++ ['/', 'e', 'x', 't', 'r', 'a'] ++ markdownExtChars := String.toList_ofList
  have hE4 : ("docs/notes/sneaky.md").toList =
      docsDirChars ++ ['/', 'n', 'o', 't', 'e', 's', '/', 's', 'n', 'e', 'a', 'k', 'y', '.', 'm', 'd'] := String.toList_ofList
  have hE5 : ("docs/adr.md").toList =
      docsDirChars ++ '/' :: adrDirChars ++ mdExtChars := String.toList_ofList
  have hE6 : ("docs//design.md").toList =
      docsDirChars ++ ['/', '/', 'd', 'e', 's', 'i', 'g', 'n', '.', 'm', 'd'] := String.toList_ofList
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [checkTrackedRegistryWith_eq_chars, hRegTL, hBaseTL]; decide +kernel
  · rw [checkTrackedRegistryWith_eq_chars, hRegTL, List.map_cons, hE1, hBaseTL]; decide +kernel
  · rw [checkTrackedRegistryWith_eq_chars, hRegTL, List.map_cons, hE2, hBaseTL]; decide +kernel
  · rw [checkTrackedRegistryWith_eq_chars, hRegTL, List.map_cons, hE3, hBaseTL]; decide +kernel
  · rw [checkTrackedRegistryWith_eq_chars, hRegTL, List.map_cons, hE4, hBaseTL]; decide +kernel
  · rw [checkTrackedRegistryWith_eq_chars, hRegTL, List.map_cons, hE5, hBaseTL]; decide +kernel
  · rw [checkTrackedRegistryWith_eq_chars, hRegTL, List.map_cons, hE6, hBaseTL]; decide +kernel
  · rw [checkTrackedRegistryWith_eq_chars, hRegTL, hFilt]; decide +kernel

private theorem selfCheck_courtReporter_admitted :
    (checkCourtReporterAndScarsCore "docs/design.md"
      "Per owner's 2026-11-30 confirmation.").isOk = true ∧
    (checkCourtReporterAndScarsCore "docs/design.md"
      "On 2026-11-21, skies were clear.").isOk = true ∧
    (checkCourtReporterAndScarsCore "docs/design.md"
      "On 2026-11-21 event.\n\nThe owner read it.").isOk = true ∧
    (checkCourtReporterAndScarsCore "docs/design.md"
      "```md\nOn 2026-11-21 owner.\n[changed 2026]\nformerly *X*\n<!--\n```").isOk = true ∧
    (checkCourtReporterAndScarsCore "docs/design.md"
      "<!-- On 2026-11-21 owner. -->\nPlain.").isOk = true := by
  have h1 : ("Per owner's 2026-11-30 confirmation.").toList =
      ['P', 'e', 'r', ' '] ++ ownerChars ++
        ['\'', 's', ' ', '2', '0', '2', '6', '-', '1', '1', '-', '3', '0', ' ',
         'c', 'o', 'n', 'f', 'i', 'r', 'm', 'a', 't', 'i', 'o', 'n', '.'] :=
    String.toList_ofList
  have h2 : ("On 2026-11-21, skies were clear.").toList =
      ['O', 'n', ' ', '2', '0', '2', '6', '-', '1', '1', '-', '2', '1', ',', ' ',
       's', 'k', 'i', 'e', 's', ' ', 'w', 'e', 'r', 'e', ' ', 'c', 'l', 'e', 'a', 'r', '.'] :=
    String.toList_ofList
  have h3 : ("On 2026-11-21 event.\n\nThe owner read it.").toList =
      ['O', 'n', ' ', '2', '0', '2', '6', '-', '1', '1', '-', '2', '1', ' ',
       'e', 'v', 'e', 'n', 't', '.', '\n', '\n', 'T', 'h', 'e', ' '] ++ ownerChars ++
        [' ', 'r', 'e', 'a', 'd', ' ', 'i', 't', '.'] :=
    String.toList_ofList
  have h4 : ("```md\nOn 2026-11-21 owner.\n[changed 2026]\nformerly *X*\n<!--\n```").toList =
      ['`', '`', '`', 'm', 'd', '\n', 'O', 'n', ' ', '2', '0', '2', '6', '-', '1', '1', '-', '2', '1', ' '] ++
        ownerChars ++ ['.', '\n'] ++ changedBracketChars ++ ['6', ']', '\n'] ++
        formerlyStarChars ++ ['X', '*', '\n', '<', '!', '-', '-', '\n', '`', '`', '`'] :=
    String.toList_ofList
  have h5 : ("<!-- On 2026-11-21 owner. -->\nPlain.").toList =
      ['<', '!', '-', '-', ' ', 'O', 'n', ' ', '2', '0', '2', '6', '-', '1', '1', '-', '2', '1', ' '] ++
        ownerChars ++ ['.', ' ', '-', '-', '>', '\n', 'P', 'l', 'a', 'i', 'n', '.'] :=
    String.toList_ofList
  rw [checkCourtReporterAndScarsCore_eq_chars, checkCourtReporterAndScarsCore_eq_chars,
    checkCourtReporterAndScarsCore_eq_chars, checkCourtReporterAndScarsCore_eq_chars,
    checkCourtReporterAndScarsCore_eq_chars, h1, h2, h3, h4, h5]
  decide +kernel

private theorem selfCheck_courtReporter_rejected_dates :
    (checkCourtReporterAndScarsCore "docs/design.md"
      "On 2026-11-21, owner confirmed.").isOk = false ∧
    (checkCourtReporterAndScarsCore "docs/design.md"
      "On 2026-11-21\nthe referee checked.").isOk = false ∧
    (checkCourtReporterAndScarsCore "docs/design.md"
      "The audit ran on 2026-11-21.").isOk = false ∧
    (checkCourtReporterAndScarsCore "docs/design.md"
      "On 2026-12-05 independent reading.").isOk = false ∧
    (checkCourtReporterAndScarsCore "docs/design.md"
      "On 2026-12-05 independent-reading.").isOk = false := by
  have h1 : ("On 2026-11-21, owner confirmed.").toList =
      ['O', 'n', ' ', '2', '0', '2', '6', '-', '1', '1', '-', '2', '1', ',', ' '] ++
        ownerChars ++ [' ', 'c', 'o', 'n', 'f', 'i', 'r', 'm', 'e', 'd', '.'] :=
    String.toList_ofList
  have h2 : ("On 2026-11-21\nthe referee checked.").toList =
      ['O', 'n', ' ', '2', '0', '2', '6', '-', '1', '1', '-', '2', '1', '\n', 't', 'h', 'e', ' '] ++
        refereeChars ++ [' ', 'c', 'h', 'e', 'c', 'k', 'e', 'd', '.'] :=
    String.toList_ofList
  have h3 : ("The audit ran on 2026-11-21.").toList =
      ['T', 'h', 'e', ' '] ++ auditChars ++
        [' ', 'r', 'a', 'n', ' ', 'o', 'n', ' ', '2', '0', '2', '6', '-', '1', '1', '-', '2', '1', '.'] :=
    String.toList_ofList
  have h4 : ("On 2026-12-05 independent reading.").toList =
      ['O', 'n', ' ', '2', '0', '2', '6', '-', '1', '2', '-', '0', '5', ' '] ++
        independentReadingChars ++ ['.'] :=
    String.toList_ofList
  have h5 : ("On 2026-12-05 independent-reading.").toList =
      ['O', 'n', ' ', '2', '0', '2', '6', '-', '1', '2', '-', '0', '5', ' '] ++
        independentHyphenReadingChars ++ ['.'] :=
    String.toList_ofList
  rw [checkCourtReporterAndScarsCore_eq_chars, checkCourtReporterAndScarsCore_eq_chars,
    checkCourtReporterAndScarsCore_eq_chars, checkCourtReporterAndScarsCore_eq_chars,
    checkCourtReporterAndScarsCore_eq_chars, h1, h2, h3, h4, h5]
  decide +kernel

private theorem selfCheck_courtReporter_rejected_scars :
    (checkCourtReporterAndScarsCore "docs/design.md"
      "Rule [changed 2026-11-20].").isOk = false ∧
    (checkCourtReporterAndScarsCore "docs/design.md"
      "Note [Correction of description, 2026-11-19].").isOk = false ∧
    (checkCourtReporterAndScarsCore "docs/design.md"
      "See (formerly *CurrentOak*).").isOk = false ∧
    (checkCourtReporterAndScarsCore "docs/design.md"
      "Formerly\n*StepParts* proved.").isOk = false ∧
    (checkCourtReporterAndScarsCore "docs/design.md"
      "```md\nOn 2026-11-21 owner.").isOk = false ∧
    (checkCourtReporterAndScarsCore "docs/design.md"
      "<!-- unclosed comment").isOk = false := by
  have h1 : ("Rule [changed 2026-11-20].").toList =
      ['R', 'u', 'l', 'e', ' '] ++ changedBracketChars ++ ['6', '-', '1', '1', '-', '2', '0', ']', '.'] :=
    String.toList_ofList
  have h2 : ("Note [Correction of description, 2026-11-19].").toList =
      ['N', 'o', 't', 'e', ' ', '[', 'C', 'o', 'r', 'r', 'e', 'c', 't', 'i', 'o', 'n', ' ', 'o', 'f', ' ',
       'd', 'e', 's', 'c', 'r', 'i', 'p', 't', 'i', 'o', 'n', ',', ' ', '2', '0', '2', '6', '-',
       '1', '1', '-', '1', '9', ']', '.'] :=
    String.toList_ofList
  have h3 : ("See (formerly *CurrentOak*).").toList =
      ['S', 'e', 'e', ' ', '('] ++ formerlyStarChars ++
        ['C', 'u', 'r', 'r', 'e', 'n', 't', 'O', 'a', 'k', '*', ')', '.'] :=
    String.toList_ofList
  have h4 : ("Formerly\n*StepParts* proved.").toList =
      ['F', 'o', 'r', 'm', 'e', 'r', 'l', 'y', '\n', '*', 'S', 't', 'e', 'p', 'P', 'a', 'r', 't', 's', '*',
       ' ', 'p', 'r', 'o', 'v', 'e', 'd', '.'] :=
    String.toList_ofList
  have h5 : ("```md\nOn 2026-11-21 owner.").toList =
      ['`', '`', '`', 'm', 'd', '\n', 'O', 'n', ' ', '2', '0', '2', '6', '-', '1', '1', '-', '2', '1', ' '] ++
        ownerChars ++ ['.'] :=
    String.toList_ofList
  have h6 : ("<!-- unclosed comment").toList =
      ['<', '!', '-', '-', ' ', 'u', 'n', 'c', 'l', 'o', 's', 'e', 'd', ' ', 'c', 'o', 'm', 'm', 'e', 'n', 't'] :=
    String.toList_ofList
  rw [checkCourtReporterAndScarsCore_eq_chars, checkCourtReporterAndScarsCore_eq_chars,
    checkCourtReporterAndScarsCore_eq_chars, checkCourtReporterAndScarsCore_eq_chars,
    checkCourtReporterAndScarsCore_eq_chars, checkCourtReporterAndScarsCore_eq_chars,
    h1, h2, h3, h4, h5, h6]
  decide +kernel

private theorem selfCheck_plainEnglish_admitted :
    (checkPlainEnglishOverviewCore "docs/viewer-ux.md"
      "# Viewer `v`\n\n## Plain-English overview\n\nPlain.\n\n## Next\n\n`x`").isOk = true ∧
    (checkPlainEnglishOverviewCore "docs/design.md"
      "# D\n\n<!-- ## Fake -->\n## Plain-English overview\n\nPlain.\n\n### Sub\n\n`x`").isOk = true ∧
    (checkPlainEnglishOverviewCore "docs/design.md"
      "# D\n\n## Plain-English overview\n\nOnly section.").isOk = true := by
  have h1 : ("# Viewer `v`\n\n## Plain-English overview\n\nPlain.\n\n## Next\n\n`x`").toList =
      ['#', ' ', 'V', 'i', 'e', 'w', 'e', 'r', ' ', '`', 'v', '`', '\n', '\n', '#', '#', ' '] ++
        overviewTitleChars ++ ['\n', '\n', 'P', 'l', 'a', 'i', 'n', '.', '\n', '\n', '#', '#', ' ',
         'N', 'e', 'x', 't', '\n', '\n', '`', 'x', '`'] :=
    String.toList_ofList
  have h2 : ("# D\n\n<!-- ## Fake -->\n## Plain-English overview\n\nPlain.\n\n### Sub\n\n`x`").toList =
      ['#', ' ', 'D', '\n', '\n', '<', '!', '-', '-', ' ', '#', '#', ' ', 'F', 'a', 'k', 'e', ' ', '-', '-', '>', '\n', '#', '#', ' '] ++
        overviewTitleChars ++ ['\n', '\n', 'P', 'l', 'a', 'i', 'n', '.', '\n', '\n', '#', '#', '#', ' ',
         'S', 'u', 'b', '\n', '\n', '`', 'x', '`'] :=
    String.toList_ofList
  have h3 : ("# D\n\n## Plain-English overview\n\nOnly section.").toList =
      ['#', ' ', 'D', '\n', '\n', '#', '#', ' '] ++ overviewTitleChars ++
        ['\n', '\n', 'O', 'n', 'l', 'y', ' ', 's', 'e', 'c', 't', 'i', 'o', 'n', '.'] :=
    String.toList_ofList
  rw [checkPlainEnglishOverviewCore_eq_chars, checkPlainEnglishOverviewCore_eq_chars,
    checkPlainEnglishOverviewCore_eq_chars, h1, h2, h3]
  decide +kernel

private theorem selfCheck_plainEnglish_rejected_headings :
    (checkPlainEnglishOverviewCore "docs/design.md"
      "# D\n\nNo h2 heading.").isOk = false ∧
    (checkPlainEnglishOverviewCore "docs/design.md"
      "# D\n\n## Context\n\n## Plain-English overview\n\nLate.").isOk = false ∧
    (checkPlainEnglishOverviewCore "docs/design.md"
      "# D\n\n## Plain-English overview\n\n## Next\n\nEmpty.").isOk = false ∧
    (checkPlainEnglishOverviewCore "docs/design.md"
      "# D\n\n## Plain-English overview\n\n<!-- c -->\n\n## Next").isOk = false := by
  have h1 : ("# D\n\nNo h2 heading.").toList =
      ['#', ' ', 'D', '\n', '\n', 'N', 'o', ' ', 'h', '2', ' ', 'h', 'e', 'a', 'd', 'i', 'n', 'g', '.'] :=
    String.toList_ofList
  have h2 : ("# D\n\n## Context\n\n## Plain-English overview\n\nLate.").toList =
      ['#', ' ', 'D', '\n', '\n', '#', '#', ' ', 'C', 'o', 'n', 't', 'e', 'x', 't', '\n', '\n', '#', '#', ' '] ++
        overviewTitleChars ++ ['\n', '\n', 'L', 'a', 't', 'e', '.'] :=
    String.toList_ofList
  have h3 : ("# D\n\n## Plain-English overview\n\n## Next\n\nEmpty.").toList =
      ['#', ' ', 'D', '\n', '\n', '#', '#', ' '] ++ overviewTitleChars ++
        ['\n', '\n', '#', '#', ' ', 'N', 'e', 'x', 't', '\n', '\n', 'E', 'm', 'p', 't', 'y', '.'] :=
    String.toList_ofList
  have h4 : ("# D\n\n## Plain-English overview\n\n<!-- c -->\n\n## Next").toList =
      ['#', ' ', 'D', '\n', '\n', '#', '#', ' '] ++ overviewTitleChars ++
        ['\n', '\n', '<', '!', '-', '-', ' ', 'c', ' ', '-', '-', '>', '\n', '\n', '#', '#', ' ', 'N', 'e', 'x', 't'] :=
    String.toList_ofList
  rw [checkPlainEnglishOverviewCore_eq_chars, checkPlainEnglishOverviewCore_eq_chars,
    checkPlainEnglishOverviewCore_eq_chars, checkPlainEnglishOverviewCore_eq_chars, h1, h2, h3, h4]
  decide +kernel

private theorem selfCheck_plainEnglish_rejected_content :
    (checkPlainEnglishOverviewCore "docs/design.md"
      "# D\n\n## Plain-English overview\n\nRun `cmd`.\n\n## Next").isOk = false ∧
    (checkPlainEnglishOverviewCore "docs/design.md"
      "# D\n\n## Plain-English overview\n\nHi.\n\n```\nx\n```\n\n## Next").isOk = false ∧
    (checkPlainEnglishOverviewCore "docs/design.md"
      "# D\n\n## Plain-English overview\n\nHi.\n\n~~~\nx\n~~~\n\n## Next").isOk = false ∧
    (checkPlainEnglishOverviewCore "docs/design.md"
      "# D\n\n```\n## Plain-English overview\n```\n\n## Real\n\nHi.").isOk = false := by
  have h1 : ("# D\n\n## Plain-English overview\n\nRun `cmd`.\n\n## Next").toList =
      ['#', ' ', 'D', '\n', '\n', '#', '#', ' '] ++ overviewTitleChars ++
        ['\n', '\n', 'R', 'u', 'n', ' ', '`', 'c', 'm', 'd', '`', '.', '\n', '\n', '#', '#', ' ', 'N', 'e', 'x', 't'] :=
    String.toList_ofList
  have h2 : ("# D\n\n## Plain-English overview\n\nHi.\n\n```\nx\n```\n\n## Next").toList =
      ['#', ' ', 'D', '\n', '\n', '#', '#', ' '] ++ overviewTitleChars ++
        ['\n', '\n', 'H', 'i', '.', '\n', '\n', '`', '`', '`', '\n', 'x', '\n', '`', '`', '`', '\n', '\n', '#', '#', ' ', 'N', 'e', 'x', 't'] :=
    String.toList_ofList
  have h3 : ("# D\n\n## Plain-English overview\n\nHi.\n\n~~~\nx\n~~~\n\n## Next").toList =
      ['#', ' ', 'D', '\n', '\n', '#', '#', ' '] ++ overviewTitleChars ++
        ['\n', '\n', 'H', 'i', '.', '\n', '\n', '~', '~', '~', '\n', 'x', '\n', '~', '~', '~', '\n', '\n', '#', '#', ' ', 'N', 'e', 'x', 't'] :=
    String.toList_ofList
  have h4 : ("# D\n\n```\n## Plain-English overview\n```\n\n## Real\n\nHi.").toList =
      ['#', ' ', 'D', '\n', '\n', '`', '`', '`', '\n', '#', '#', ' '] ++ overviewTitleChars ++
        ['\n', '`', '`', '`', '\n', '\n', '#', '#', ' ', 'R', 'e', 'a', 'l', '\n', '\n', 'H', 'i', '.'] :=
    String.toList_ofList
  rw [checkPlainEnglishOverviewCore_eq_chars, checkPlainEnglishOverviewCore_eq_chars,
    checkPlainEnglishOverviewCore_eq_chars, checkPlainEnglishOverviewCore_eq_chars, h1, h2, h3, h4]
  decide +kernel

private theorem selfCheck_checkPureWith :
    let reg := ["design.md", "spec-first-pilot.md"]
    let stubs := ["spec-first-pilot.md"]
    let tracked := ["docs/design.md", "docs/spec-first-pilot.md", "docs/adr/README.md"]
    let okDoc := "# D\n\n## Plain-English overview\n\nPlain.\n"
    let stubDoc := "# Pilot\n\n## Legacy\n\nOn 2026-10-01 owner ran.\n"
    (checkPureWith reg stubs tracked [("docs/design.md", okDoc), ("docs/spec-first-pilot.md", stubDoc)]).isOk = true ∧
    (checkPureWith reg stubs tracked [("docs/spec-first-pilot.md", stubDoc)]).isOk = false ∧
    (checkPureWith reg stubs tracked
      [("docs/design.md", okDoc), ("docs/design.md", okDoc), ("docs/spec-first-pilot.md", stubDoc)]).isOk = false ∧
    (checkPureWith reg stubs ("docs/extra.md" :: tracked)
      [("docs/design.md", okDoc), ("docs/spec-first-pilot.md", stubDoc)]).isOk = false := by
  intro reg stubs tracked okDoc stubDoc
  let regChars : List (List Char) := [
    ['d', 'e', 's', 'i', 'g', 'n', '.', 'm', 'd'],
    ['s', 'p', 'e', 'c', '-', 'f', 'i', 'r', 's', 't', '-', 'p', 'i', 'l', 'o', 't', '.', 'm', 'd']
  ]
  let trkChars : List (List Char) := [
    docsDirChars ++ ['/', 'd', 'e', 's', 'i', 'g', 'n', '.', 'm', 'd'],
    docsDirChars ++ ['/', 's', 'p', 'e', 'c', '-', 'f', 'i', 'r', 's', 't', '-', 'p', 'i', 'l', 'o', 't', '.', 'm', 'd'],
    docsDirChars ++ '/' :: adrDirChars ++ ['/', 'R', 'E', 'A', 'D', 'M', 'E', '.', 'm', 'd']
  ]
  have hRegTL : reg.map String.toList = regChars := by
    change (regChars.map String.ofList).map String.toList = regChars
    exact map_toList_ofList regChars
  have hTrkTL : tracked.map String.toList = trkChars := by
    change (trkChars.map String.ofList).map String.toList = trkChars
    exact map_toList_ofList trkChars
  have hTrkOk : checkTrackedRegistryWith reg tracked = .ok () := by
    rw [checkTrackedRegistryWith_eq_chars, hRegTL, hTrkTL]
    rfl
  have hExtraTL : ("docs/extra.md").toList =
      docsDirChars ++ ['/', 'e', 'x', 't', 'r', 'a', '.', 'm', 'd'] := String.toList_ofList
  have hTrkBad : (checkTrackedRegistryWith reg ("docs/extra.md" :: tracked)).isOk = false := by
    rw [checkTrackedRegistryWith_eq_chars, hRegTL, List.map_cons, hExtraTL, hTrkTL]
    decide +kernel
  have hOkDocTL : okDoc.toList =
      ['#', ' ', 'D', '\n', '\n', '#', '#', ' '] ++ overviewTitleChars ++
        ['\n', '\n', 'P', 'l', 'a', 'i', 'n', '.', '\n'] := String.toList_ofList
  have hOkNorm : checkNormativeDocCore "docs/design.md" okDoc = .ok () := by
    rw [checkNormativeDocCore_eq_chars, hOkDocTL]
    rfl
  have hActive : reg.filter (fun name => !stubs.contains name) = ["design.md"] := by
    have hD : "design.md" = String.ofList ['d', 'e', 's', 'i', 'g', 'n', '.', 'm', 'd'] := rfl
    have hS : "spec-first-pilot.md" =
        String.ofList ['s', 'p', 'e', 'c', '-', 'f', 'i', 'r', 's', 't', '-', 'p', 'i', 'l', 'o', 't', '.', 'm', 'd'] := rfl
    have hStubEq : stubs = [['s', 'p', 'e', 'c', '-', 'f', 'i', 'r', 's', 't', '-', 'p', 'i', 'l', 'o', 't', '.', 'm', 'd']].map String.ofList := rfl
    have h1 : stubs.contains "design.md" = false := by
      rw [hStubEq, hD, contains_map_ofList]; decide +kernel
    have h2 : stubs.contains "spec-first-pilot.md" = true := by
      rw [hStubEq, hS, contains_map_ofList]; decide +kernel
    simp only [reg, List.filter_cons, List.filter_nil, h1, h2, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte]
  have hNeDoc : ("docs/spec-first-pilot.md" == "docs/design.md") = false := by
    change (String.ofList (docsDirChars ++ ['/', 's', 'p', 'e', 'c', '-', 'f', 'i', 'r', 's', 't', '-', 'p', 'i', 'l', 'o', 't', '.', 'm', 'd']) ==
      String.ofList (docsDirChars ++ ['/', 'd', 'e', 's', 'i', 'g', 'n', '.', 'm', 'd'])) = false
    rw [ofList_beq_ofList]; decide +kernel
  have hPathDesign : ("docs/" ++ "design.md") = "docs/design.md" := by
    apply String.toList_injective
    rw [String.toList_append]
    have hL : ("docs/").toList = docsDirChars ++ ['/'] := String.toList_ofList
    have hR : ("design.md").toList = ['d', 'e', 's', 'i', 'g', 'n', '.', 'm', 'd'] := String.toList_ofList
    have hAll : ("docs/design.md").toList = docsDirChars ++ ['/', 'd', 'e', 's', 'i', 'g', 'n', '.', 'm', 'd'] := String.toList_ofList
    rw [hL, hR, hAll]; rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold checkPureWith
    rw [hTrkOk, hActive]
    simp only [checkNormativeDocsLoop, hPathDesign, lookupSingleDocument, List.filter_cons,
      List.filter_nil, beq_self_eq_true, hNeDoc, Bool.false_eq_true, ↓reduceIte, hOkNorm]
    rfl
  · unfold checkPureWith
    rw [hTrkOk, hActive]
    simp only [checkNormativeDocsLoop, hPathDesign, lookupSingleDocument, List.filter_cons,
      List.filter_nil, hNeDoc, Bool.false_eq_true, ↓reduceIte]
    rfl
  · unfold checkPureWith
    rw [hTrkOk, hActive]
    simp only [checkNormativeDocsLoop, hPathDesign, lookupSingleDocument, List.filter_cons,
      List.filter_nil, beq_self_eq_true, hNeDoc, Bool.false_eq_true, ↓reduceIte]
    rfl
  · unfold checkPureWith
    cases hBad : checkTrackedRegistryWith reg ("docs/extra.md" :: tracked) with
    | error _ => rfl
    | ok _ =>
      rw [hBad] at hTrkBad
      exact nomatch hTrkBad

end AcornDocHygiene
