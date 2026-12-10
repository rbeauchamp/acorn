module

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

private def toAsciiLower (c : Char) : Char :=
  if 'A' ≤ c && c ≤ 'Z' then Char.ofNat (c.toNat + 32) else c

private def isAsciiDigit (c : Char) : Bool :=
  '0' ≤ c && c ≤ '9'

private def isAsciiSpace (c : Char) : Bool :=
  c == ' ' || c == '\t' || c == '\n' || c == '\r'

private def isAsciiWordChar (c : Char) : Bool :=
  ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z') || isAsciiDigit c || c == '_'

private def isWordBoundary (prev? : Option Char) : Bool :=
  match prev? with
  | none => true
  | some c => !isAsciiWordChar c

private def splitOnCharAux (sep : Char) :
    List Char → List Char → List (List Char) → List (List Char)
  | [], cur, acc => (cur.reverse :: acc).reverse
  | c :: rest, cur, acc =>
    if c == sep then
      splitOnCharAux sep rest [] (cur.reverse :: acc)
    else
      splitOnCharAux sep rest (c :: cur) acc

private def splitOnChar (sep : Char) (cs : List Char) : List (List Char) :=
  splitOnCharAux sep cs [] []

private def startsWithChars : List Char → List Char → Bool
  | [], _ => true
  | _, [] => false
  | p :: ps, c :: cs => p == c && startsWithChars ps cs

private def endsWithChars (sfx cs : List Char) : Bool :=
  startsWithChars sfx.reverse cs.reverse

private def docsDirChars : List Char := "docs".toList

private def adrDirChars : List Char := "adr".toList

private def studiesDirChars : List Char := "studies".toList

private def mdExtChars : List Char := ".md".toList

private def markdownExtChars : List Char := ".markdown".toList

private def isMarkdownFileChars (name : List Char) : Bool :=
  let lower := name.map toAsciiLower
  endsWithChars mdExtChars lower || endsWithChars markdownExtChars lower

private def startsWithUnderscoreChars : List Char → Bool
  | '_' :: _ => true
  | _ => false

private def checkTrackedPathsLoop (registry : List (List Char)) :
    List String → List (List Char) → Except String (List (List Char))
  | [], seen => .ok seen
  | path :: rest, seen =>
    let parts := splitOnChar '/' path.toList
    match parts with
    | dir :: [name] =>
      if dir == docsDirChars then
        if isMarkdownFileChars name && !startsWithUnderscoreChars name then
          if registry.contains name then
            let nextSeen := if seen.contains name then seen else name :: seen
            checkTrackedPathsLoop registry rest nextSeen
          else
            .error s!"doc-hygiene: unregistered top-level doc: {path}"
        else
          checkTrackedPathsLoop registry rest seen
      else
        checkTrackedPathsLoop registry rest seen
    | dir :: sub :: _ :: _ =>
      if dir == docsDirChars && (sub == adrDirChars || sub == studiesDirChars) then
        checkTrackedPathsLoop registry rest seen
      else if dir == docsDirChars then
        match parts.getLast? with
        | some fileName =>
          if isMarkdownFileChars fileName && !startsWithUnderscoreChars fileName then
            .error s!"doc-hygiene: unregistered doc outside docs/adr/ and docs/studies/: {path}"
          else
            checkTrackedPathsLoop registry rest seen
        | none => checkTrackedPathsLoop registry rest seen
      else
        checkTrackedPathsLoop registry rest seen
    | _ => checkTrackedPathsLoop registry rest seen

private def checkAllRegisteredSeen (seen : List (List Char)) : List String → Except String Unit
  | [] => .ok ()
  | name :: rest =>
    if seen.contains name.toList then
      checkAllRegisteredSeen seen rest
    else
      .error s!"doc-hygiene: missing registered top-level doc: docs/{name}"

private def checkTrackedRegistryWith (registry : List String) (tracked : List String) :
    Except String Unit :=
  match checkTrackedPathsLoop (registry.map String.toList) tracked [] with
  | .error msg => .error msg
  | .ok seen => checkAllRegisteredSeen seen registry

private def checkTrackedRegistryCore (tracked : List String) : Except String Unit :=
  checkTrackedRegistryWith registeredTopLevelDocs tracked

private inductive ScannedLine where
  | fenceOpen (lineNo : Nat) (kind : Char)
  | fenceClose (lineNo : Nat)
  | visible (lineNo : Nat) (chars : List Char)
  deriving DecidableEq

private def stripTrailingCR (cs : List Char) : List Char :=
  (cs.reverse.dropWhile (· == '\r')).reverse

private def trimAsciiChars (cs : List Char) : List Char :=
  let noLead := cs.dropWhile isAsciiSpace
  (noLead.reverse.dropWhile isAsciiSpace).reverse

private def stripUpTo3Spaces : Nat → List Char → Option (List Char)
  | n, ' ' :: rest => if n < 3 then stripUpTo3Spaces (n + 1) rest else none
  | _, rest => some rest

private def countChar (c : Char) : List Char → Nat × List Char
  | x :: rest =>
    if x == c then
      let (n, tail) := countChar c rest
      (n + 1, tail)
    else
      (0, x :: rest)
  | [] => (0, [])

private def parseFenceOpen (cs : List Char) : Option (Char × Nat) :=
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

private def isFenceClose (kind : Char) (minWidth : Nat) (cs : List Char) : Bool :=
  match stripUpTo3Spaces 0 cs with
  | some (ch :: rest) =>
    if ch == kind then
      let (extra, tail) := countChar ch rest
      let width := extra + 1
      width ≥ minWidth && tail.all (fun c => c == ' ' || c == '\t')
    else
      false
  | _ => false

private def stripHtmlCommentsAux : Bool → List Char → List Char → Bool × List Char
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

private def scanMarkdownLoop (path : String) :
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

private def scanMarkdownLines (path : String) (text : String) :
    Except String (List ScannedLine) :=
  scanMarkdownLoop path (splitOnChar '\n' text.toList) 1 none false []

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
  "Plain-English overview".toList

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

private def checkPlainEnglishOverviewCore (path : String) (text : String) :
    Except String Unit :=
  match scanMarkdownLines path text with
  | .error msg => .error msg
  | .ok scanned => checkPlainEnglishOverviewScanned path scanned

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

private def hasWordPrefix (pat : String) (chars : List Char) : Bool :=
  hasWordPrefixAux pat.toList none chars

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
  hasWordPrefix "owner" chars ||
    hasWordPrefix "referee" chars ||
    hasWordPrefix "audit" chars ||
    hasWordPrefix "independent reading" chars ||
    hasWordPrefix "independent-reading" chars

private def matchPrefixThenDigit : List Char → List Char → Bool
  | [], d :: _ => isAsciiDigit d
  | [], [] => false
  | p :: ps, c :: cs => p == c && matchPrefixThenDigit ps cs
  | _ :: _, [] => false

private def hasBracketYear202xAux (pfx : List Char) : List Char → Bool
  | [] => false
  | c :: rest => matchPrefixThenDigit pfx (c :: rest) || hasBracketYear202xAux pfx rest

private def hasChangedBracket202x (chars : List Char) : Bool :=
  hasBracketYear202xAux "[changed 202".toList chars

private def hasCorrectionBracket202x (chars : List Char) : Bool :=
  hasBracketYear202xAux "[correction of description, 202".toList chars

private def checkParagraphCourtReporter (path : String) (lineNo : Nat) (chars : List Char) :
    Except String Unit :=
  if hasOnIsoDate202x chars && hasCourtReporterNarration chars then
    .error s!"{path}:{lineNo}: court-reporter date narration is forbidden in normative docs"
  else if hasChangedBracket202x chars then
    .error s!"{path}:{lineNo}: inline '[changed 202X...]' ledger is forbidden in normative docs"
  else if hasCorrectionBracket202x chars then
    .error s!"{path}:{lineNo}: inline '[correction of description, 202X...]' ledger is forbidden in normative docs"
  else if hasWordPrefix "formerly *" chars then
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

private def checkCourtReporterAndScarsCore (path : String) (text : String) :
    Except String Unit :=
  match scanMarkdownLines path text with
  | .error msg => .error msg
  | .ok scanned => checkCourtReporterScanned path scanned

private def checkNormativeDocCore (path : String) (text : String) : Except String Unit :=
  match scanMarkdownLines path text with
  | .error msg => .error msg
  | .ok scanned =>
    match checkPlainEnglishOverviewScanned path scanned with
    | .error msg => .error msg
    | .ok () => checkCourtReporterScanned path scanned

private def checkNormativeDocsLoop (documents : List (String × String)) :
    List String → Except String Unit
  | [] => .ok ()
  | name :: rest =>
    let path := "docs/" ++ name
    match documents.filter fun pair => pair.1 == path with
    | [(_, text)] =>
      match checkNormativeDocCore path text with
      | .error msg => .error msg
      | .ok () => checkNormativeDocsLoop documents rest
    | [] => .error s!"doc-hygiene: missing document content for normative doc: {path}"
    | _ => .error s!"doc-hygiene: duplicate document content for normative doc: {path}"

private def checkPureWith (registry stubs : List String) (tracked : List String)
    (documents : List (String × String)) : Except String Unit :=
  match checkTrackedRegistryWith registry tracked with
  | .error msg => .error msg
  | .ok () =>
    let active := registry.filter fun name => !stubs.contains name
    checkNormativeDocsLoop documents active

private def checkPureCore (tracked : List String) (documents : List (String × String)) :
    Except String Unit :=
  checkPureWith registeredTopLevelDocs permanentStubDocs tracked documents

def checkTrackedRegistry (tracked : List String) : Except String Unit :=
  checkTrackedRegistryCore tracked

def checkPlainEnglishOverview (path : String) (text : String) : Except String Unit :=
  checkPlainEnglishOverviewCore path text

def checkCourtReporterAndScars (path : String) (text : String) : Except String Unit :=
  checkCourtReporterAndScarsCore path text

def checkNormativeDoc (path : String) (text : String) : Except String Unit :=
  checkNormativeDocCore path text

def checkPure (tracked : List String) (documents : List (String × String)) : Except String Unit :=
  checkPureCore tracked documents

def check (tracked : Array String) (documents : Array (String × String)) : IO Unit :=
  IO.ofExcept (checkPureCore tracked.toList documents.toList)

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
  "docs/review-protocol.md",
  "docs/roadmap.md",
  "docs/spec-first-pilot.md",
  "docs/verification.md",
  "docs/viewer-ux.md"
]

private theorem selfCheck_registry_invariants :
    registeredTopLevelDocs.length = 18 ∧
    activeNormativeDocs.length = 17 ∧
    registeredTopLevelDocs.eraseDups = registeredTopLevelDocs ∧
    registeredTopLevelDocs.contains "decision-contracts.md" = false ∧
    registeredTopLevelDocs.contains "spec-first-pilot.md" = true ∧
    activeNormativeDocs.contains "spec-first-pilot.md" = false := by
  decide

private theorem selfCheck_checkTrackedRegistry_admits_all_18 :
    (checkTrackedRegistryCore validTrackedFixture).isOk = true := by
  decide

private theorem selfCheck_checkTrackedRegistry_rejects_deleted :
    (checkTrackedRegistryCore ("docs/decision-contracts.md" :: validTrackedFixture)).isOk = false := by
  decide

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
  decide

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
  decide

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
  decide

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
  decide

private theorem selfCheck_plainEnglish_admitted :
    (checkPlainEnglishOverviewCore "docs/viewer-ux.md"
      "# Viewer `v`\n\n## Plain-English overview\n\nPlain.\n\n## Next\n\n`x`").isOk = true ∧
    (checkPlainEnglishOverviewCore "docs/design.md"
      "# D\n\n<!-- ## Fake -->\n## Plain-English overview\n\nPlain.\n\n### Sub\n\n`x`").isOk = true ∧
    (checkPlainEnglishOverviewCore "docs/design.md"
      "# D\n\n## Plain-English overview\n\nOnly section.").isOk = true := by
  decide

private theorem selfCheck_plainEnglish_rejected_headings :
    (checkPlainEnglishOverviewCore "docs/design.md"
      "# D\n\nNo h2 heading.").isOk = false ∧
    (checkPlainEnglishOverviewCore "docs/design.md"
      "# D\n\n## Context\n\n## Plain-English overview\n\nLate.").isOk = false ∧
    (checkPlainEnglishOverviewCore "docs/design.md"
      "# D\n\n## Plain-English overview\n\n## Next\n\nEmpty.").isOk = false ∧
    (checkPlainEnglishOverviewCore "docs/design.md"
      "# D\n\n## Plain-English overview\n\n<!-- c -->\n\n## Next").isOk = false := by
  decide

private theorem selfCheck_plainEnglish_rejected_content :
    (checkPlainEnglishOverviewCore "docs/design.md"
      "# D\n\n## Plain-English overview\n\nRun `cmd`.\n\n## Next").isOk = false ∧
    (checkPlainEnglishOverviewCore "docs/design.md"
      "# D\n\n## Plain-English overview\n\nHi.\n\n```\nx\n```\n\n## Next").isOk = false ∧
    (checkPlainEnglishOverviewCore "docs/design.md"
      "# D\n\n## Plain-English overview\n\nHi.\n\n~~~\nx\n~~~\n\n## Next").isOk = false ∧
    (checkPlainEnglishOverviewCore "docs/design.md"
      "# D\n\n```\n## Plain-English overview\n```\n\n## Real\n\nHi.").isOk = false := by
  decide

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
  decide

end AcornDocHygiene
