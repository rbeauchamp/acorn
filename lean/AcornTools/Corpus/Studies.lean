module

import AcornTools.ArtifactCache

public section

namespace AcornStudyAudit
open Lean

inductive StudyStatus where
  | preRegistered
  | completed
  deriving BEq, DecidableEq

structure Band2StudyRecord where
  studyId : String
  protocolRevision : Nat
  seedCount : Nat
  status : StudyStatus
  evaluatedCommit : String
  acceptanceStanding : String
  ownerRunAuthorization : String
  stage2IsolationOk : Bool
  seedsSha256 : String
  hasResultsFile : Bool
  hasValidRawManifest : Bool
  rawManifestSha256 : Option String
  deriving BEq, DecidableEq

structure CompletedBand2Pin where
  studyId : String
  protocolRevision : Nat
  seedCount : Nat
  evaluatedCommit : String
  seedsSha256 : String
  rawManifestSha256 : String
  deriving BEq, DecidableEq

structure LegacySeedPin where
  studyId : String
  seedCount : Nat
  seedsSha256 : String
  deriving BEq, DecidableEq

structure LegacySeedRecord where
  studyId : String
  seedCount : Nat
  seedsSha256 : String
  deriving BEq, DecidableEq

@[expose] def legacyPreManifestStudySlugs : List String := [
  "first-pass-vs-chance",
  "microduck-depth-and-tilt",
  "repeated-visits-vs-chance"
]

@[expose] def immutableCompletedBand2Pins : List CompletedBand2Pin := [
  { studyId := "v2-baseline-diagnostic"
    protocolRevision := 1
    seedCount := 20
    evaluatedCommit := "022d18328af8f340063d33fa93d4b3e9ec751322"
    seedsSha256 := "199a7482f123e4989a64ea1ef169f4386f9c1bc09bddea7fda89ef626336fda6"
    rawManifestSha256 := "f9536964d760158947531bde7e93dcb156aac7d747a79c571987130f12c1deb5" },
  { studyId := "r2a2cap-v2-band2-diagnostic"
    protocolRevision := 1
    seedCount := 20
    evaluatedCommit := "8150a5325ef32c6636ba2d955a8985260c56946a"
    seedsSha256 := "e2e0e75c39ddc0ecf5d41ea64e7a1bf88002e79646d7a683a5bb23894378c2ad"
    rawManifestSha256 := "72cc4c8497ff4f1b308d9bbbff7c18cadfe8f529f80b663cb8529675bd5b3f83" },
  { studyId := "r2a2cap-or4-band2-diagnostic"
    protocolRevision := 1
    seedCount := 20
    evaluatedCommit := "692dd2aa4084062199c637b54edb64b71843e839"
    seedsSha256 := "52c91fbc7f260ed8f5ee3352c25b6ff0ccdbc22f1b5ae53f85f51913dbfc0241"
    rawManifestSha256 := "87a50a8c7b39ed34c316e4611c755166a720e3bfdeba1d565d4e24f0b1a37da1" },
  { studyId := "v2-or4-band2-diagnostic"
    protocolRevision := 1
    seedCount := 20
    evaluatedCommit := "28d66db71c1e6df65fb10507d56b654562e4b074"
    seedsSha256 := "e120b3a2bae767763641bf7e53c514c20290c3f223b8f6757c4ac0216563c0f7"
    rawManifestSha256 := "b3da8c457fa6bee1799ff3b0ed263a04c37beaf47d1e9e0acf2ed7f81a0b788d" },
  { studyId := "cslu-or1-band2-diagnostic"
    protocolRevision := 1
    seedCount := 20
    evaluatedCommit := "a74409739c67bdf83a78908c486647f7104421ac"
    seedsSha256 := "b0538333ef633b67fae4c673a2b30b5dbfe119365de5b0a70a3712ef1013b3fe"
    rawManifestSha256 := "16cf041f3cf48405645837a2309afdf508d3e70f69868a8bc866d39fc592d58e" }
]

@[expose] def immutableLegacySeedPins : List LegacySeedPin := [
  { studyId := "first-pass-vs-chance"
    seedCount := 20
    seedsSha256 := "2bb577cc5e7ad9813de9215cd4c7d160b77782540a6c2bcffe73d78257c976df" },
  { studyId := "repeated-visits-vs-chance"
    seedCount := 20
    seedsSha256 := "c7cc8452dfd50dc95924b718aba2f44a5568a7f3d17f608d3044c5ddca048c85" }
]

@[expose] def isAsciiDigit (c : Char) : Bool :=
  '0' ≤ c && c ≤ '9'

@[expose] def isLowerHexChar (c : Char) : Bool :=
  isAsciiDigit c || ('a' ≤ c && c ≤ 'f')

@[expose] def isDecimalDigits (s : String) : Bool :=
  match s.toList with
  | [] => false
  | ['0'] => true
  | '0' :: _ :: _ => false
  | cs => cs.all isAsciiDigit

@[expose] def splitSlashCharsAux : List Char → List Char → List (List Char) → List (List Char)
  | [], cur, acc => (cur.reverse :: acc).reverse
  | '/' :: rest, cur, acc => splitSlashCharsAux rest [] (cur.reverse :: acc)
  | c :: rest, cur, acc => splitSlashCharsAux rest (c :: cur) acc

@[expose] def splitSlashChars (cs : List Char) : List (List Char) :=
  splitSlashCharsAux cs [] []

@[expose] def isLowerHexLen (n : Nat) (s : String) : Bool :=
  let cs := s.toList
  cs.length == n && cs.all isLowerHexChar

@[expose] def isValidSlug (s : String) : Bool :=
  match s.toList with
  | [] => false
  | c :: rest =>
    (('a' ≤ c && c ≤ 'z') || ('0' ≤ c && c ≤ '9')) &&
      rest.all fun ch => ('a' ≤ ch && ch ≤ 'z') || ('0' ≤ ch && ch ≤ '9') || ch == '-' || ch == '_'

@[expose] def isIsoDateChars : List Char → Bool
  | [y1, y2, y3, y4, '-', m1, m2, '-', d1, d2] =>
    [y1, y2, y3, y4, m1, m2, d1, d2].all isAsciiDigit
  | _ => false

@[expose] def pendingAuthChars : List Char :=
  ['p', 'e', 'n', 'd', 'i', 'n', 'g']

@[expose] def refereedAuthChars : List Char :=
  ['r', 'e', 'f', 'e', 'r', 'e', 'e', 'd']

@[expose] def standingRefereedAdr0011Chars : List Char :=
  ['s', 't', 'a', 'n', 'd', 'i', 'n', 'g', '_', 'r', 'e', 'f', 'e', 'r', 'e', 'e', 'd', '_', 'a', 'd', 'r', '0', '0', '1', '1']

@[expose] def authorizedPrefixChars : List Char :=
  ['a', 'u', 't', 'h', 'o', 'r', 'i', 'z', 'e', 'd', '_']

@[expose] def delegatedOvernightPrefixChars : List Char :=
  ['d', 'e', 'l', 'e', 'g', 'a', 't', 'e', 'd', '_', 'o', 'v', 'e', 'r', 'n', 'i', 'g', 'h', 't', '_']

@[expose] def isValidBand2AuthChars (cs : List Char) : Bool :=
  cs == pendingAuthChars ||
    cs == refereedAuthChars ||
    cs == standingRefereedAdr0011Chars ||
    (authorizedPrefixChars.isPrefixOf cs && isIsoDateChars (cs.drop authorizedPrefixChars.length)) ||
    (delegatedOvernightPrefixChars.isPrefixOf cs &&
      isIsoDateChars (cs.drop delegatedOvernightPrefixChars.length))

@[expose] def isValidBand2Auth (s : String) : Bool :=
  isValidBand2AuthChars s.toList

@[expose] def hexDigitVal (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then
    some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then
    some (c.toNat - 'a'.toNat + 10)
  else
    none

@[expose] def natDecimalAux : Nat → Nat → List Char → List Char
  | 0, _, acc => acc
  | fuel + 1, n, acc =>
    let d := Char.ofNat ('0'.toNat + n % 10)
    if n < 10 then d :: acc else natDecimalAux fuel (n / 10) (d :: acc)

@[expose] def natDecimal (n : Nat) : String :=
  String.ofList (natDecimalAux 32 n [])

@[expose] def hex16ToUInt64Decimal (digest : String) : Option String :=
  let prefix16 := digest.toList.take 16
  if prefix16.length != 16 then
    none
  else
    let rec loop (acc : Nat) : List Char → Option Nat
      | [] => some acc
      | c :: rest =>
        match hexDigitVal c with
        | some v => loop (acc * 16 + v) rest
        | none => none
    (loop 0 prefix16).map natDecimal

@[expose] def formatSeedIndex (idx : Nat) : String :=
  if idx < 10 then "0" ++ natDecimal idx else natDecimal idx

def expectedBand2Seed (slug : String) (protocolRevision idx : Nat) : Except String String :=
  let preimage := s!"acorn/{slug}/r{protocolRevision}/seed-{formatSeedIndex idx}"
  let digest := AcornArtifactCache.sha256String preimage
  match hex16ToUInt64Decimal digest with
  | some seedStr => .ok seedStr
  | none => .error s!"study-audit: malformed SHA-256 digest for {preimage}"

@[expose] def splitContentLines (content : String) : List String :=
  let raw := content.splitOn "\n"
  let stripped := match raw.reverse with
    | "" :: restRev => restRev.reverse
    | _ => raw
  stripped.map fun line =>
    match line.toList.reverse with
    | '\r' :: restRev => String.ofList restRev.reverse
    | _ => line

@[expose] def validateRawManifestLine (line : String) : Bool :=
  let cs := line.toList
  if cs.length < 67 then
    false
  else
    let hexPart := cs.take 64
    let sepAndPath := cs.drop 64
    hexPart.all isLowerHexChar &&
      match sepAndPath with
      | ' ' :: ' ' :: p :: rest | ' ' :: '*' :: p :: rest =>
        let pathChars := p :: rest
        let parts := splitSlashChars pathChars
        p != '/' &&
          pathChars.all (fun c => ' ' ≤ c && c ≤ '~') &&
          !(parts.any fun seg => seg.isEmpty || seg == ['.'] || seg == ['.', '.'])
      | _ => false

@[expose] def validateRawManifestContent (path content : String) : Except String Unit :=
  let lines := splitContentLines content
  if lines.isEmpty then
    .error s!"{path}: raw-manifest.sha256 must not be empty"
  else
    let rec loop (lineNo : Nat) : List String → Except String Unit
      | [] => .ok ()
      | line :: rest =>
        if validateRawManifestLine line then
          loop (lineNo + 1) rest
        else
          .error s!"{path}:{lineNo}: malformed SHA-256 manifest line"
    loop 1 lines

@[expose] def validateSeedsAgainstExpected (path : String) (expected actual : List String) :
    Except String Unit :=
  if actual.length != expected.length then
    .error s!"{path}: seed count {actual.length} differs from declared {expected.length}"
  else
    let rec loop (idx : Nat) : List String → List String → Except String Unit
      | [], [] => .ok ()
      | exp :: exps, act :: acts =>
        if exp == act then
          loop (idx + 1) exps acts
        else
          .error s!"{path}: seed[{idx}] value '{act}' differs from deterministic SHA-256 preimage '{exp}'"
      | _, _ => .error s!"{path}: seed list length mismatch"
    loop 0 expected actual

@[expose] def checkGlobalSeedDisjointness (sources : List (String × List String)) :
    Except String Unit :=
  let rec checkLines (file : String) (seen : List (String × String)) :
      List String → Except String (List (String × String))
    | [] => .ok seen
    | line :: rest =>
      if !isDecimalDigits line then
        .error s!"{file}: non-canonical decimal seed '{line}'"
      else
        match seen.find? (fun p => p.1 == line) with
        | some (_, prevFile) =>
          .error s!"{file}: duplicate seed '{line}' already used in {prevFile}"
        | none => checkLines file ((line, file) :: seen) rest
  let rec loop (seen : List (String × String)) : List (String × List String) → Except String Unit
    | [] => .ok ()
    | (file, lines) :: rest =>
      if lines.isEmpty then
        .error s!"{file}: seeds.txt must not be empty"
      else
        match checkLines file seen lines with
        | .error msg => .error msg
        | .ok seen' => loop seen' rest
  loop [] sources

@[expose] def hasDuplicateString : List String → Bool
  | [] => false
  | x :: rest => rest.contains x || hasDuplicateString rest

@[expose] def checkStudiesPure
    (band2Studies : List Band2StudyRecord) (classBSlugs : List String)
    (pins : List CompletedBand2Pin := immutableCompletedBand2Pins)
    (legacySeeds : List LegacySeedRecord := [])
    (legacyPins : List LegacySeedPin := immutableLegacySeedPins) :
    Except String Unit :=
  if hasDuplicateString (band2Studies.map (·.studyId)) then
    .error "study-audit: duplicate Band-2 study_id"
  else if hasDuplicateString classBSlugs then
    .error "study-audit: duplicate Class-B dossier slug"
  else
    let rec checkBand2List : List Band2StudyRecord → Except String Unit
      | [] => .ok ()
      | s :: rest =>
        if !isValidSlug s.studyId then
          .error s!"study-audit: invalid Band-2 study_id '{s.studyId}'"
        else if s.protocolRevision == 0 then
          .error s!"study-audit: {s.studyId} protocol_revision must be >= 1"
        else if !isLowerHexLen 40 s.evaluatedCommit then
          .error s!"study-audit: {s.studyId} evaluated_commit must be 40 lowercase hex chars"
        else if s.acceptanceStanding != "none" then
          .error s!"study-audit: Band-2 study {s.studyId} must have acceptance_standing 'none'"
        else if !isValidBand2Auth s.ownerRunAuthorization then
          .error s!"study-audit: {s.studyId} has invalid owner_run_authorization '{s.ownerRunAuthorization}'"
        else if s.status == .completed && s.ownerRunAuthorization == "pending" then
          .error s!"study-audit: completed Band-2 study {s.studyId} cannot have owner_run_authorization 'pending'"
        else if !s.stage2IsolationOk then
          .error s!"study-audit: {s.studyId} failed stage2_isolation invariants"
        else if s.status == .completed && (!s.hasResultsFile || !s.hasValidRawManifest) then
          .error s!"study-audit: completed Band-2 study {s.studyId} requires tracked results.md and valid raw-manifest.sha256"
        else
          checkBand2List rest
    match checkBand2List band2Studies with
    | .error msg => .error msg
    | .ok () =>
      let preReg := band2Studies.filter (·.status == .preRegistered)
      if preReg.length > 1 then
        let names := String.intercalate ", " (preReg.map (·.studyId))
        .error s!"study-audit: orphan-study lock tripped: {preReg.length} Band-2 studies are pre_registered ({names}); complete prior study with results.md and raw-manifest.sha256 before opening another"
      else
        let rec checkPins : List CompletedBand2Pin → Except String Unit
          | [] => .ok ()
          | pin :: rest =>
            match band2Studies.find? (fun s => s.studyId == pin.studyId) with
            | none =>
              .error s!"study-audit: immutable completed Band-2 study '{pin.studyId}' is missing"
            | some s =>
              if s.status != .completed then
                .error s!"study-audit: immutable completed Band-2 study '{pin.studyId}' must remain completed"
              else if s.protocolRevision != pin.protocolRevision then
                .error s!"study-audit: immutable Band-2 study '{pin.studyId}' protocol_revision was modified"
              else if s.seedCount != pin.seedCount then
                .error s!"study-audit: immutable Band-2 study '{pin.studyId}' seed_count was modified"
              else if s.evaluatedCommit != pin.evaluatedCommit then
                .error s!"study-audit: immutable Band-2 study '{pin.studyId}' evaluated_commit was modified"
              else if s.seedsSha256 != pin.seedsSha256 then
                .error s!"study-audit: immutable Band-2 study '{pin.studyId}' seeds.txt digest was modified"
              else if s.rawManifestSha256 != some pin.rawManifestSha256 then
                .error s!"study-audit: immutable Band-2 study '{pin.studyId}' raw-manifest.sha256 digest was modified"
              else
                checkPins rest
        let rec checkLegacyPins : List LegacySeedPin → Except String Unit
          | [] => .ok ()
          | pin :: rest =>
            match legacySeeds.find? (fun r => r.studyId == pin.studyId) with
            | none =>
              .error s!"study-audit: immutable legacy study '{pin.studyId}' requires tracked seeds.txt"
            | some r =>
              if r.seedCount != pin.seedCount then
                .error s!"study-audit: immutable legacy study '{pin.studyId}' seeds.txt count was modified"
              else if r.seedsSha256 != pin.seedsSha256 then
                .error s!"study-audit: immutable legacy study '{pin.studyId}' seeds.txt digest was modified"
              else
                checkLegacyPins rest
        match checkPins pins with
        | .error msg => .error msg
        | .ok () => checkLegacyPins legacyPins

private def getReqField (context : String) (obj : Std.TreeMap.Raw String Json compare)
    (key : String) : Except String Json :=
  match obj.get? key with
  | some v => .ok v
  | none => .error s!"{context}: missing required key '{key}'"

private def jsonExactNat (context : String) (j : Json) : Except String Nat :=
  match j with
  | .num n =>
    if n.exponent == 0 && n.mantissa ≥ 0 then
      .ok n.mantissa.toNat
    else
      .error s!"{context}: expected non-negative integer"
  | _ => .error s!"{context}: expected non-negative integer"

private def jsonExactStr (context : String) (j : Json) : Except String String :=
  match j with
  | .str s => .ok s
  | _ => .error s!"{context}: expected string"

private def jsonExactBool (context : String) (j : Json) : Except String Bool :=
  match j with
  | .bool b => .ok b
  | _ => .error s!"{context}: expected boolean"

private def parseStudyStatus (path s : String) : Except String StudyStatus :=
  if s == "pre_registered" then .ok .preRegistered
  else if s == "completed" then .ok .completed
  else .error s!"{path}: invalid study status '{s}'"

private def checkStage2Isolation (path : String) (obj : Std.TreeMap.Raw String Json compare) :
    Except String Bool := do
  let isoObj ← (← getReqField path obj "stage2_isolation").getObj?
  let drv ← jsonExactStr s!"{path}.stage2_isolation.driver_location"
    (← getReqField s!"{path}.stage2_isolation" isoObj "driver_location")
  let inRepo ← jsonExactBool s!"{path}.stage2_isolation.in_repo_test_harnesses"
    (← getReqField s!"{path}.stage2_isolation" isoObj "in_repo_test_harnesses")
  let policy ← jsonExactStr s!"{path}.stage2_isolation.tests_as_evidence_policy"
    (← getReqField s!"{path}.stage2_isolation" isoObj "tests_as_evidence_policy")
  let arc ← jsonExactBool s!"{path}.stage2_isolation.arc_agi_3_included"
    (← getReqField s!"{path}.stage2_isolation" isoObj "arc_agi_3_included")
  let md ← jsonExactBool s!"{path}.stage2_isolation.microduck_included"
    (← getReqField s!"{path}.stage2_isolation" isoObj "microduck_included")
  let blind ← jsonExactBool s!"{path}.stage2_isolation.blind_stage2_worlds_included"
    (← getReqField s!"{path}.stage2_isolation" isoObj "blind_stage2_worlds_included")
  let tune ← jsonExactBool s!"{path}.stage2_isolation.hyperparameter_tuning_allowed"
    (← getReqField s!"{path}.stage2_isolation" isoObj "hyperparameter_tuning_allowed")
  let neg ← jsonExactBool s!"{path}.stage2_isolation.negative_results_published_verbatim"
    (← getReqField s!"{path}.stage2_isolation" isoObj "negative_results_published_verbatim")
  return drv == "strictly_outside_acorn_repository" &&
    !inRepo && policy == "forbid" && !arc && !md && !blind && !tune && neg

def check (tracked : Array String) (repoRoot : System.FilePath := ".") : IO Unit := do
  unless AcornArtifactCache.sha256VectorsHold do
    throw (IO.userError "study-audit: SHA-256 startup self-check failed")
  let trackedSet : Std.HashSet String := tracked.foldl (fun s p => s.insert p) {}
  let indexRel := "docs/studies/README.md"
  let mut studySlugs : Array String := #[]
  let mut seenStudySlugs : Std.HashSet String := {}
  let mut classBSlugs : Array String := #[]
  let mut seenClassBSlugs : Std.HashSet String := {}
  let mut classBFilesBySlug : Std.HashMap String (Array String) := {}
  for path in tracked do
    if path.startsWith "docs/studies/" then
      if path == indexRel then
        pure ()
      else
        let parts := path.splitOn "/"
        match parts with
        | "docs" :: "studies" :: "class-b" :: slug :: _ :: _ =>
          unless isValidSlug slug do
            throw (IO.userError s!"study-audit: invalid Class-B slug '{slug}' in {path}")
          unless seenClassBSlugs.contains slug do
            seenClassBSlugs := seenClassBSlugs.insert slug
            classBSlugs := classBSlugs.push slug
          let prev := (classBFilesBySlug.get? slug).getD #[]
          classBFilesBySlug := classBFilesBySlug.insert slug (prev.push path)
        | "docs" :: "studies" :: "class-b" :: _ =>
          throw (IO.userError s!"study-audit: stray file directly under docs/studies/class-b/: {path}")
        | "docs" :: "studies" :: slug :: _ :: _ =>
          unless isValidSlug slug do
            throw (IO.userError s!"study-audit: invalid study slug '{slug}' in {path}")
          unless seenStudySlugs.contains slug do
            seenStudySlugs := seenStudySlugs.insert slug
            studySlugs := studySlugs.push slug
        | _ =>
          throw (IO.userError s!"study-audit: stray top-level file under docs/studies/: {path}")
  let mut band2Studies : List Band2StudyRecord := []
  let mut legacySeeds : List LegacySeedRecord := []
  let mut allSeedSources : List (String × List String) := []
  for slug in studySlugs.qsort (· < ·) do
    let manifestRel := s!"docs/studies/{slug}/study-manifest.json"
    let seedsRel := s!"docs/studies/{slug}/seeds.txt"
    if trackedSet.contains manifestRel then
      let mJson ← IO.ofExcept (Json.parse (← IO.FS.readFile (repoRoot / manifestRel)))
      let mObj ← IO.ofExcept mJson.getObj?
      let schemaVer ← IO.ofExcept (jsonExactNat s!"{manifestRel}.schema_version"
        (← IO.ofExcept (getReqField manifestRel mObj "schema_version")))
      unless schemaVer == 1 do
        throw (IO.userError s!"{manifestRel}: unsupported schema_version {schemaVer}")
      let studyId ← IO.ofExcept (jsonExactStr s!"{manifestRel}.study_id"
        (← IO.ofExcept (getReqField manifestRel mObj "study_id")))
      unless studyId == slug do
        throw (IO.userError s!"{manifestRel}: study_id '{studyId}' differs from directory '{slug}'")
      let protocolRev ← IO.ofExcept (jsonExactNat s!"{manifestRel}.protocol_revision"
        (← IO.ofExcept (getReqField manifestRel mObj "protocol_revision")))
      let band ← IO.ofExcept (jsonExactStr s!"{manifestRel}.band"
        (← IO.ofExcept (getReqField manifestRel mObj "band")))
      let statusStr ← IO.ofExcept (jsonExactStr s!"{manifestRel}.status"
        (← IO.ofExcept (getReqField manifestRel mObj "status")))
      let status ← IO.ofExcept (parseStudyStatus manifestRel statusStr)
      let evaluatedCommit ← IO.ofExcept (jsonExactStr s!"{manifestRel}.evaluated_commit"
        (← IO.ofExcept (getReqField manifestRel mObj "evaluated_commit")))
      let protoFile ← IO.ofExcept (jsonExactStr s!"{manifestRel}.protocol_file"
        (← IO.ofExcept (getReqField manifestRel mObj "protocol_file")))
      let expectedProto := s!"docs/studies/{slug}/protocol.md"
      unless protoFile == expectedProto && trackedSet.contains expectedProto do
        throw (IO.userError s!"{manifestRel}: protocol_file must be tracked '{expectedProto}'")
      if band == "band2_diagnostic" then
        let acceptanceStanding ← IO.ofExcept (jsonExactStr s!"{manifestRel}.acceptance_standing"
          (← IO.ofExcept (getReqField manifestRel mObj "acceptance_standing")))
        let ownerRunAuth ← IO.ofExcept (jsonExactStr s!"{manifestRel}.owner_run_authorization"
          (← IO.ofExcept (getReqField manifestRel mObj "owner_run_authorization")))
        let seedsFile ← IO.ofExcept (jsonExactStr s!"{manifestRel}.seeds_file"
          (← IO.ofExcept (getReqField manifestRel mObj "seeds_file")))
        unless seedsFile == seedsRel && trackedSet.contains seedsRel do
          throw (IO.userError s!"{manifestRel}: seeds_file must be tracked '{seedsRel}'")
        let seedCount ← IO.ofExcept (jsonExactNat s!"{manifestRel}.seed_count"
          (← IO.ofExcept (getReqField manifestRel mObj "seed_count")))
        unless seedCount > 0 do
          throw (IO.userError s!"{manifestRel}: seed_count must be > 0")
        let stage2IsoOk ← IO.ofExcept (checkStage2Isolation manifestRel mObj)
        let seedsText ← IO.FS.readFile (repoRoot / seedsRel)
        let actualSeeds := splitContentLines seedsText
        let seedsSha256 := AcornArtifactCache.sha256String seedsText
        let mut expectedSeeds : List String := []
        for idx in [:seedCount] do
          expectedSeeds := (← IO.ofExcept (expectedBand2Seed slug protocolRev idx)) :: expectedSeeds
        IO.ofExcept (validateSeedsAgainstExpected seedsRel expectedSeeds.reverse actualSeeds)
        allSeedSources := (seedsRel, actualSeeds) :: allSeedSources
        let resultsRel := s!"docs/studies/{slug}/results.md"
        let rawRel := s!"docs/studies/{slug}/raw-manifest.sha256"
        let mut hasResults := false
        let mut hasValidRaw := false
        let mut rawSha? : Option String := none
        if status == .completed then
          let resField ← IO.ofExcept (jsonExactStr s!"{manifestRel}.results_file"
            (← IO.ofExcept (getReqField manifestRel mObj "results_file")))
          let rawField ← IO.ofExcept (jsonExactStr s!"{manifestRel}.raw_manifest_file"
            (← IO.ofExcept (getReqField manifestRel mObj "raw_manifest_file")))
          unless resField == resultsRel && trackedSet.contains resultsRel do
            throw (IO.userError s!"{manifestRel}: completed study requires tracked results_file '{resultsRel}'")
          unless rawField == rawRel && trackedSet.contains rawRel do
            throw (IO.userError s!"{manifestRel}: completed study requires tracked raw_manifest_file '{rawRel}'")
          hasResults := true
          let rawText ← IO.FS.readFile (repoRoot / rawRel)
          IO.ofExcept (validateRawManifestContent rawRel rawText)
          hasValidRaw := true
          rawSha? := some (AcornArtifactCache.sha256String rawText)
        band2Studies := {
          studyId
          protocolRevision := protocolRev
          seedCount
          status
          evaluatedCommit
          acceptanceStanding
          ownerRunAuthorization := ownerRunAuth
          stage2IsolationOk := stage2IsoOk
          seedsSha256
          hasResultsFile := hasResults
          hasValidRawManifest := hasValidRaw
          rawManifestSha256 := rawSha?
        } :: band2Studies
      else if band == "band3_stage2" then
        unless isLowerHexLen 40 evaluatedCommit do
          throw (IO.userError s!"{manifestRel}: evaluated_commit must be 40 lowercase hex chars")
        if trackedSet.contains seedsRel then
          let seedsText ← IO.FS.readFile (repoRoot / seedsRel)
          allSeedSources := (seedsRel, splitContentLines seedsText) :: allSeedSources
      else
        throw (IO.userError s!"{manifestRel}: unsupported study band '{band}'")
    else if legacyPreManifestStudySlugs.contains slug then
      if trackedSet.contains seedsRel then
        let seedsText ← IO.FS.readFile (repoRoot / seedsRel)
        let actualSeeds := splitContentLines seedsText
        allSeedSources := (seedsRel, actualSeeds) :: allSeedSources
        legacySeeds := {
          studyId := slug
          seedCount := actualSeeds.length
          seedsSha256 := AcornArtifactCache.sha256String seedsText
        } :: legacySeeds
    else
      throw (IO.userError s!"study-audit: study directory docs/studies/{slug}/ lacks required study-manifest.json")
  IO.ofExcept (checkGlobalSeedDisjointness allSeedSources.reverse)
  let sortedClassB := (classBSlugs.qsort (· < ·)).toList
  for slug in sortedClassB do
    let rawRel := s!"docs/studies/class-b/{slug}/raw-manifest.sha256"
    unless trackedSet.contains rawRel do
      throw (IO.userError s!"study-audit: Class-B dossier docs/studies/class-b/{slug}/ requires tracked raw-manifest.sha256")
    let rawText ← IO.FS.readFile (repoRoot / rawRel)
    IO.ofExcept (validateRawManifestContent rawRel rawText)
    let files := ((classBFilesBySlug.get? slug).getD #[]).toList
    unless files.any (·.endsWith ".md") do
      throw (IO.userError s!"study-audit: Class-B dossier docs/studies/class-b/{slug}/ requires a tracked Markdown dossier")
  IO.ofExcept (checkStudiesPure band2Studies.reverse sortedClassB
    immutableCompletedBand2Pins legacySeeds.reverse immutableLegacySeedPins)

private def sampleCommit : String := "692dd2aa4084062199c637b54edb64b71843e839"

private def sampleSha : String := "f9536964d760158947531bde7e93dcb156aac7d747a79c571987130f12c1deb5"

private def sampleSeedsSha : String := "199a7482f123e4989a64ea1ef169f4386f9c1bc09bddea7fda89ef626336fda6"

private def samplePreRegStudy (slug auth : String) : Band2StudyRecord := {
  studyId := slug
  protocolRevision := 1
  seedCount := 20
  status := .preRegistered
  evaluatedCommit := sampleCommit
  acceptanceStanding := "none"
  ownerRunAuthorization := auth
  stage2IsolationOk := true
  seedsSha256 := sampleSeedsSha
  hasResultsFile := false
  hasValidRawManifest := false
  rawManifestSha256 := none
}

private def sampleCompletedStudy (slug auth : String) : Band2StudyRecord := {
  studyId := slug
  protocolRevision := 1
  seedCount := 20
  status := .completed
  evaluatedCommit := sampleCommit
  acceptanceStanding := "none"
  ownerRunAuthorization := auth
  stage2IsolationOk := true
  seedsSha256 := sampleSeedsSha
  hasResultsFile := true
  hasValidRawManifest := true
  rawManifestSha256 := some sampleSha
}

private theorem selfCheck_studyAudit_charConstants :
    String.ofList pendingAuthChars = "pending" ∧
    String.ofList refereedAuthChars = "refereed" ∧
    String.ofList standingRefereedAdr0011Chars = "standing_refereed_adr0011" ∧
    String.ofList authorizedPrefixChars = "authorized_" ∧
    String.ofList delegatedOvernightPrefixChars = "delegated_overnight_" :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

private def sampleCommitChars : List Char :=
  ['6', '9', '2', 'd', 'd', '2', 'a', 'a', '4', '0', '8', '4', '0', '6', '2', '1', '9', '9', 'c', '6',
   '3', '7', 'b', '5', '4', 'e', 'd', 'b', '6', '4', 'b', '7', '1', '8', '4', '3', 'e', '8', '3', '9']

private def sampleShaChars : List Char :=
  ['f', '9', '5', '3', '6', '9', '6', '4', 'd', '7', '6', '0', '1', '5', '8', '9',
   '4', '7', '5', '3', '1', 'b', 'd', 'e', '7', 'e', '9', '3', 'd', 'c', 'b', '1',
   '5', '6', 'a', 'a', 'c', '7', 'd', '7', '4', '7', 'a', '7', '9', 'c', '5', '7',
   '1', '9', '8', '7', '1', '3', '0', 'f', '1', '2', 'c', '1', 'd', 'e', 'b', '5']

private theorem sampleCommit_toList : sampleCommit.toList = sampleCommitChars :=
  String.toList_ofList

private theorem sampleSha_toList : sampleSha.toList = sampleShaChars :=
  String.toList_ofList

private def sampleSeedsShaChars : List Char :=
  ['1', '9', '9', 'a', '7', '4', '8', '2', 'f', '1', '2', '3', 'e', '4', '9', '8',
   '9', 'a', '6', '4', 'e', 'a', '1', 'e', 'f', '1', '6', '9', 'f', '4', '3', '8',
   '6', 'f', '9', 'c', '1', 'b', 'c', '0', '9', 'b', 'd', 'd', 'e', 'a', '7', 'f',
   'd', 'a', '8', '9', 'e', 'f', '6', '2', '6', '3', '3', '6', 'f', 'd', 'a', '6']

private theorem sampleSeedsSha_toList : sampleSeedsSha.toList = sampleSeedsShaChars :=
  String.toList_ofList

private theorem sampleCommit_isLowerHexLen : isLowerHexLen 40 sampleCommit = true := by
  unfold isLowerHexLen
  rw [sampleCommit_toList]
  decide +kernel

private theorem auth_pending_valid : isValidBand2Auth "pending" = true := by
  have h : ("pending").toList = pendingAuthChars := String.toList_ofList
  unfold isValidBand2Auth; rw [h]; decide +kernel

private theorem auth_refereed_valid : isValidBand2Auth "refereed" = true := by
  have h : ("refereed").toList = refereedAuthChars := String.toList_ofList
  unfold isValidBand2Auth; rw [h]; decide +kernel

private theorem auth_standing11_valid : isValidBand2Auth "standing_refereed_adr0011" = true := by
  have h : ("standing_refereed_adr0011").toList = standingRefereedAdr0011Chars := String.toList_ofList
  unfold isValidBand2Auth; rw [h]; decide +kernel

private theorem auth_2026_12_10_valid : isValidBand2Auth "authorized_2026-12-10" = true := by
  have h : ("authorized_2026-12-10").toList =
      authorizedPrefixChars ++ ['2', '0', '2', '6', '-', '1', '2', '-', '1', '0'] :=
    String.toList_ofList
  unfold isValidBand2Auth; rw [h]; decide +kernel

private theorem auth_delegated_valid : isValidBand2Auth "delegated_overnight_2026-12-11" = true := by
  have h : ("delegated_overnight_2026-12-11").toList =
      delegatedOvernightPrefixChars ++ ['2', '0', '2', '6', '-', '1', '2', '-', '1', '1'] :=
    String.toList_ofList
  unfold isValidBand2Auth; rw [h]; decide +kernel

private theorem ne_of_headChar_ne {a b : String} {la lb : List Char}
    (ha : a.toList = la) (hb : b.toList = lb) (hne : la.head? ≠ lb.head?) : a ≠ b := by
  intro heq
  apply hne
  rw [← ha, ← hb, heq]

private theorem selfCheck_studyAudit_primitives :
    isValidSlug "r2a2cap-or4-band2-diagnostic" = true ∧
    isValidSlug "BadSlug" = false ∧
    isValidSlug "../x" = false ∧
    isValidBand2Auth "pending" = true ∧
    isValidBand2Auth "refereed" = true ∧
    isValidBand2Auth "standing_refereed_adr0011" = true ∧
    isValidBand2Auth "authorized_2026-12-10" = true ∧
    isValidBand2Auth "delegated_overnight_2026-12-11" = true ∧
    isValidBand2Auth "authorized_2026-12" = false ∧
    isValidBand2Auth "delegated_overnight_2026-12" = false ∧
    isValidBand2Auth "self_approved" = false ∧
    formatSeedIndex 0 = "00" ∧
    formatSeedIndex 9 = "09" ∧
    formatSeedIndex 19 = "19" ∧
    hex16ToUInt64Decimal "d2aab38b82d0a057000000000000000000000000000000000000000000000000" =
      some "15180142905782214743" ∧
    hex16ToUInt64Decimal "0924e661367896d8000000000000000000000000000000000000000000000000" =
      some "658904750703023832" ∧
    validateRawManifestLine (sampleSha ++ "  runs/A/summary.json") = true ∧
    validateRawManifestLine (sampleSha ++ " *runs/A/summary.json") = true ∧
    validateRawManifestLine (sampleSha ++ "  ../escape") = false ∧
    validateRawManifestLine "not-a-sha  runs/A/summary.json" = false ∧
    isDecimalDigits "0" = true ∧
    isDecimalDigits "658904750703023832" = true ∧
    isDecimalDigits "" = false ∧
    isDecimalDigits "00" = false ∧
    isDecimalDigits "01" = false ∧
    isDecimalDigits "00658904750703023832" = false ∧
    (checkGlobalSeedDisjointness [("a", ["0", "2"]), ("b", ["3", "4"])]).isOk = true ∧
    (checkGlobalSeedDisjointness [("a", ["1", "2"]), ("b", ["2", "4"])]).isOk = false ∧
    (checkGlobalSeedDisjointness [("a", ["1", "2"]), ("b", ["01", "4"])]).isOk = false := by
  have hSlug :
      ("r2a2cap-or4-band2-diagnostic").toList =
        ['r', '2', 'a', '2', 'c', 'a', 'p', '-', 'o', 'r', '4', '-', 'b', 'a', 'n', 'd', '2', '-',
         'd', 'i', 'a', 'g', 'n', 'o', 's', 't', 'i', 'c'] :=
    String.toList_ofList
  have hAuthBad :
      ("authorized_2026-12").toList =
        authorizedPrefixChars ++ ['2', '0', '2', '6', '-', '1', '2'] :=
    String.toList_ofList
  have hDelBad :
      ("delegated_overnight_2026-12").toList =
        delegatedOvernightPrefixChars ++ ['2', '0', '2', '6', '-', '1', '2'] :=
    String.toList_ofList
  have hSelfApp :
      ("self_approved").toList =
        ['s', 'e', 'l', 'f', '_', 'a', 'p', 'p', 'r', 'o', 'v', 'e', 'd'] :=
    String.toList_ofList
  have hHex1 :
      ("d2aab38b82d0a057000000000000000000000000000000000000000000000000").toList =
        ['d', '2', 'a', 'a', 'b', '3', '8', 'b', '8', '2', 'd', '0', 'a', '0', '5', '7'] ++
          List.replicate 48 '0' :=
    String.toList_ofList
  have hHex2 :
      ("0924e661367896d8000000000000000000000000000000000000000000000000").toList =
        ['0', '9', '2', '4', 'e', '6', '6', '1', '3', '6', '7', '8', '9', '6', 'd', '8'] ++
          List.replicate 48 '0' :=
    String.toList_ofList
  have hHex1Eq :
      hex16ToUInt64Decimal "d2aab38b82d0a057000000000000000000000000000000000000000000000000" =
        some "15180142905782214743" := by
    unfold hex16ToUInt64Decimal
    rw [hHex1]
    rfl
  have hHex2Eq :
      hex16ToUInt64Decimal "0924e661367896d8000000000000000000000000000000000000000000000000" =
        some "658904750703023832" := by
    unfold hex16ToUInt64Decimal
    rw [hHex2]
    rfl
  have hRun1 :
      ("  runs/A/summary.json").toList =
        [' ', ' ', 'r', 'u', 'n', 's', '/', 'A', '/', 's', 'u', 'm', 'm', 'a', 'r', 'y', '.', 'j', 's', 'o', 'n'] :=
    String.toList_ofList
  have hRun2 :
      (" *runs/A/summary.json").toList =
        [' ', '*', 'r', 'u', 'n', 's', '/', 'A', '/', 's', 'u', 'm', 'm', 'a', 'r', 'y', '.', 'j', 's', 'o', 'n'] :=
    String.toList_ofList
  have hEsc :
      ("  ../escape").toList = [' ', ' ', '.', '.', '/', 'e', 's', 'c', 'a', 'p', 'e'] :=
    String.toList_ofList
  have hNotSha :
      ("not-a-sha  runs/A/summary.json").toList =
        ['n', 'o', 't', '-', 'a', '-', 's', 'h', 'a', ' ', ' ', 'r', 'u', 'n', 's', '/', 'A', '/',
         's', 'u', 'm', 'm', 'a', 'r', 'y', '.', 'j', 's', 'o', 'n'] :=
    String.toList_ofList
  have hDec1 :
      ("658904750703023832").toList =
        ['6', '5', '8', '9', '0', '4', '7', '5', '0', '7', '0', '3', '0', '2', '3', '8', '3', '2'] :=
    String.toList_ofList
  have hDec2 :
      ("00658904750703023832").toList =
        ['0', '0', '6', '5', '8', '9', '0', '4', '7', '5', '0', '7', '0', '3', '0', '2', '3', '8', '3', '2'] :=
    String.toList_ofList
  refine ⟨by unfold isValidSlug; rw [hSlug]; decide +kernel,
    by decide +kernel, by decide +kernel,
    auth_pending_valid, auth_refereed_valid, auth_standing11_valid,
    auth_2026_12_10_valid, auth_delegated_valid,
    by unfold isValidBand2Auth; rw [hAuthBad]; decide +kernel,
    by unfold isValidBand2Auth; rw [hDelBad]; decide +kernel,
    by unfold isValidBand2Auth; rw [hSelfApp]; decide +kernel,
    by rfl, by rfl, by rfl, hHex1Eq, hHex2Eq,
    by unfold validateRawManifestLine; rw [String.toList_append, sampleSha_toList, hRun1]; decide +kernel,
    by unfold validateRawManifestLine; rw [String.toList_append, sampleSha_toList, hRun2]; decide +kernel,
    by unfold validateRawManifestLine; rw [String.toList_append, sampleSha_toList, hEsc]; decide +kernel,
    by unfold validateRawManifestLine; rw [hNotSha]; decide +kernel,
    by decide +kernel,
    by unfold isDecimalDigits; rw [hDec1]; decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel,
    by unfold isDecimalDigits; rw [hDec2]; decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem checkBand2List_cons_ok (s : Band2StudyRecord) (rest : List Band2StudyRecord)
    (hSlug : isValidSlug s.studyId = true)
    (hRev : (s.protocolRevision == 0) = false)
    (hCommit : isLowerHexLen 40 s.evaluatedCommit = true)
    (hStand : (s.acceptanceStanding != "none") = false)
    (hAuth : isValidBand2Auth s.ownerRunAuthorization = true)
    (hNotPending : (s.status == .completed && s.ownerRunAuthorization == "pending") = false)
    (hIso : s.stage2IsolationOk = true)
    (hFiles : (s.status == .completed && (!s.hasResultsFile || !s.hasValidRawManifest)) = false) :
    checkStudiesPure.checkBand2List (s :: rest) = checkStudiesPure.checkBand2List rest := by
  conv => lhs; unfold checkStudiesPure.checkBand2List
  simp only [hSlug, hRev, hCommit, hStand, hAuth, hNotPending, hIso, hFiles,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte]

private theorem studyStatus_completed_beq_pre :
    (StudyStatus.completed == StudyStatus.preRegistered) = false := rfl

private theorem studyStatus_pre_beq_pre :
    (StudyStatus.preRegistered == StudyStatus.preRegistered) = true := rfl

private theorem studyStatus_completed_bne_completed :
    (StudyStatus.completed != StudyStatus.completed) = false := rfl

private theorem checkStudiesPure_singleton_completed_ok (s : Band2StudyRecord)
    (hSlug : isValidSlug s.studyId = true)
    (hRev : (s.protocolRevision == 0) = false)
    (hCommit : isLowerHexLen 40 s.evaluatedCommit = true)
    (hStand : (s.acceptanceStanding != "none") = false)
    (hAuth : isValidBand2Auth s.ownerRunAuthorization = true)
    (hAuthNe : (s.ownerRunAuthorization == "pending") = false)
    (hStatus : s.status = .completed)
    (hIso : s.stage2IsolationOk = true)
    (hRes : s.hasResultsFile = true)
    (hRaw : s.hasValidRawManifest = true) :
    (checkStudiesPure [s] [] [] [] []).isOk = true := by
  have hB : checkStudiesPure.checkBand2List [s] = .ok () := by
    rw [checkBand2List_cons_ok s [] hSlug hRev hCommit hStand hAuth
      (by simp [hStatus, hAuthNe]) hIso (by simp [hStatus, hRes, hRaw])]
    rfl
  unfold checkStudiesPure
  simp only [hasDuplicateString, List.map_cons, List.map_nil, List.contains_nil, Bool.false_or,
    Bool.false_eq_true, ↓reduceIte, hB, List.filter_cons, List.filter_nil, hStatus,
    studyStatus_completed_beq_pre, List.length_nil, gt_iff_lt, Nat.not_lt_zero,
    checkStudiesPure.checkPins, checkStudiesPure.checkLegacyPins]
  rfl

private theorem checkStudiesPure_singleton_completed_pending_err (s : Band2StudyRecord)
    (hStatus : s.status = .completed)
    (hAuth : s.ownerRunAuthorization = "pending")
    (classB : List String) (pins : List CompletedBand2Pin)
    (legacy : List LegacySeedRecord) (legacyPins : List LegacySeedPin) :
    (checkStudiesPure [s] classB pins legacy legacyPins).isOk = false := by
  have hPend : (s.status == .completed && s.ownerRunAuthorization == "pending") = true := by
    simp only [hStatus, hAuth, beq_self_eq_true, Bool.and_true]; rfl
  have hB : (checkStudiesPure.checkBand2List [s]).isOk = false := by
    unfold checkStudiesPure.checkBand2List
    by_cases h1 : (!isValidSlug s.studyId) = true
    · simp only [h1, ↓reduceIte]; rfl
    · simp only [h1]
      by_cases h2 : (s.protocolRevision == 0) = true
      · simp only [h2, ↓reduceIte]; rfl
      · simp only [h2]
        by_cases h3 : (!isLowerHexLen 40 s.evaluatedCommit) = true
        · simp only [h3, ↓reduceIte]; rfl
        · simp only [h3]
          by_cases h4 : (s.acceptanceStanding != "none") = true
          · simp only [h4, ↓reduceIte]; rfl
          · simp only [h4]
            by_cases h5 : (!isValidBand2Auth s.ownerRunAuthorization) = true
            · simp only [h5, ↓reduceIte]; rfl
            · simp only [h5, hPend, ↓reduceIte]; rfl
  unfold checkStudiesPure
  by_cases hDupB : hasDuplicateString classB = true
  · simp only [hasDuplicateString, List.map_cons, List.map_nil, List.contains_nil, Bool.false_or,
      Bool.false_eq_true, ↓reduceIte, hDupB]; rfl
  · simp only [hasDuplicateString, List.map_cons, List.map_nil, List.contains_nil, Bool.false_or,
      Bool.false_eq_true, ↓reduceIte, hDupB]
    cases hEq : checkStudiesPure.checkBand2List [s] with
    | error _ => rfl
    | ok _ =>
      rw [hEq] at hB
      exact nomatch hB

private theorem checkStudiesPure_two_preReg_err (s1 s2 : Band2StudyRecord)
    (h1 : s1.status = .preRegistered) (h2 : s2.status = .preRegistered)
    (classB : List String) (pins : List CompletedBand2Pin)
    (legacy : List LegacySeedRecord) (legacyPins : List LegacySeedPin) :
    (checkStudiesPure [s1, s2] classB pins legacy legacyPins).isOk = false := by
  unfold checkStudiesPure
  by_cases hDup1 : hasDuplicateString (List.map (fun x => x.studyId) [s1, s2]) = true
  · simp only [hDup1, ↓reduceIte]; rfl
  · simp only [hDup1]
    by_cases hDup2 : hasDuplicateString classB = true
    · simp only [hDup2, ↓reduceIte]; rfl
    · simp only [hDup2]
      cases checkStudiesPure.checkBand2List [s1, s2] with
      | error _ => rfl
      | ok _ =>
        have hTwo : (2 : Nat) > 1 := by decide
        simp only [List.filter_cons, List.filter_nil, h1, h2, studyStatus_pre_beq_pre,
          ↓reduceIte, List.length_cons, List.length_nil, hTwo]
        rfl

private theorem checkStudiesPure_dup_classB_err (studies : List Band2StudyRecord) (slug : String)
    (pins : List CompletedBand2Pin)
    (legacy : List LegacySeedRecord) (legacyPins : List LegacySeedPin) :
    (checkStudiesPure studies [slug, slug] pins legacy legacyPins).isOk = false := by
  unfold checkStudiesPure
  by_cases hDup1 : hasDuplicateString (studies.map (·.studyId)) = true
  · simp only [hDup1, ↓reduceIte]; rfl
  · simp only [hDup1, ↓reduceIte, hasDuplicateString, List.contains_cons, beq_self_eq_true,
      Bool.true_or]
    rfl

private theorem selfCheck_studyAudit_orphan_and_auth :
    let okOnePre := checkStudiesPure
      [sampleCompletedStudy "s0" "authorized_2026-12-10", samplePreRegStudy "s1" "refereed"]
      ["or4-fix"] [] [] []
    let twoPre := checkStudiesPure
      [samplePreRegStudy "s1" "pending", samplePreRegStudy "s2" "refereed"] [] [] [] []
    let completedPending := checkStudiesPure
      [sampleCompletedStudy "s0" "pending"] [] [] [] []
    let completedRefereed := checkStudiesPure
      [sampleCompletedStudy "s0" "refereed"] [] [] [] []
    let completedStanding11 := checkStudiesPure
      [sampleCompletedStudy "s0" "standing_refereed_adr0011"] [] [] [] []
    let completedDelegated := checkStudiesPure
      [sampleCompletedStudy "s0" "delegated_overnight_2026-12-11"] [] [] [] []
    let dupClassB := checkStudiesPure [] ["or4-fix", "or4-fix"] [] [] []
    okOnePre.isOk = true ∧
    twoPre.isOk = false ∧
    completedPending.isOk = false ∧
    completedRefereed.isOk = true ∧
    completedStanding11.isOk = true ∧
    completedDelegated.isOk = true ∧
    dupClassB.isOk = false := by
  dsimp only
  have hPendNeAuth : ("authorized_2026-12-10" == "pending") = false :=
    beq_false_of_ne (ne_of_headChar_ne
      (String.toList_ofList : ("authorized_2026-12-10").toList =
        authorizedPrefixChars ++ ['2', '0', '2', '6', '-', '1', '2', '-', '1', '0'])
      (String.toList_ofList : ("pending").toList = pendingAuthChars)
      (by decide +kernel))
  have hPendNeRef : ("refereed" == "pending") = false := by decide +kernel
  have hPendNe11 : ("standing_refereed_adr0011" == "pending") = false :=
    beq_false_of_ne (ne_of_headChar_ne
      (String.toList_ofList : ("standing_refereed_adr0011").toList = standingRefereedAdr0011Chars)
      (String.toList_ofList : ("pending").toList = pendingAuthChars)
      (by decide +kernel))
  have hPendNeDel : ("delegated_overnight_2026-12-11" == "pending") = false :=
    beq_false_of_ne (ne_of_headChar_ne
      (String.toList_ofList : ("delegated_overnight_2026-12-11").toList =
        delegatedOvernightPrefixChars ++ ['2', '0', '2', '6', '-', '1', '2', '-', '1', '1'])
      (String.toList_ofList : ("pending").toList = pendingAuthChars)
      (by decide +kernel))
  have hSlug0 : isValidSlug "s0" = true := by decide +kernel
  have hSlug1 : isValidSlug "s1" = true := by decide +kernel
  have hStand : ("none" != "none") = false := bne_self_eq_false "none"
  have hOkOnePre :
      (checkStudiesPure
        [sampleCompletedStudy "s0" "authorized_2026-12-10", samplePreRegStudy "s1" "refereed"]
        ["or4-fix"] [] [] []).isOk = true := by
    have hB : checkStudiesPure.checkBand2List
        [sampleCompletedStudy "s0" "authorized_2026-12-10", samplePreRegStudy "s1" "refereed"] = .ok () := by
      rw [checkBand2List_cons_ok (sampleCompletedStudy "s0" "authorized_2026-12-10")
        [samplePreRegStudy "s1" "refereed"] hSlug0 rfl sampleCommit_isLowerHexLen
        hStand auth_2026_12_10_valid (by simp only [sampleCompletedStudy, hPendNeAuth, Bool.and_false]) rfl rfl]
      rw [checkBand2List_cons_ok (samplePreRegStudy "s1" "refereed") [] hSlug1 rfl
        sampleCommit_isLowerHexLen hStand auth_refereed_valid rfl rfl rfl]
      rfl
    unfold checkStudiesPure
    have hDup1 : hasDuplicateString ["s0", "s1"] = false := by decide +kernel
    have hDup2 : hasDuplicateString ["or4-fix"] = false := by decide +kernel
    rw [hB]
    simp only [List.map_cons, List.map_nil, sampleCompletedStudy, samplePreRegStudy, hDup1, hDup2,
      Bool.false_eq_true, ↓reduceIte, List.filter_cons, List.filter_nil,
      studyStatus_completed_beq_pre, studyStatus_pre_beq_pre, List.length_cons, List.length_nil,
      gt_iff_lt, Nat.lt_irrefl, checkStudiesPure.checkPins, checkStudiesPure.checkLegacyPins]
    rfl
  refine ⟨hOkOnePre,
    checkStudiesPure_two_preReg_err (samplePreRegStudy "s1" "pending")
      (samplePreRegStudy "s2" "refereed") rfl rfl [] [] [] [],
    checkStudiesPure_singleton_completed_pending_err (sampleCompletedStudy "s0" "pending")
      rfl rfl [] [] [] [],
    checkStudiesPure_singleton_completed_ok (sampleCompletedStudy "s0" "refereed")
      hSlug0 rfl sampleCommit_isLowerHexLen hStand auth_refereed_valid hPendNeRef rfl rfl rfl rfl,
    checkStudiesPure_singleton_completed_ok (sampleCompletedStudy "s0" "standing_refereed_adr0011")
      hSlug0 rfl sampleCommit_isLowerHexLen hStand auth_standing11_valid hPendNe11 rfl rfl rfl rfl,
    checkStudiesPure_singleton_completed_ok (sampleCompletedStudy "s0" "delegated_overnight_2026-12-11")
      hSlug0 rfl sampleCommit_isLowerHexLen hStand auth_delegated_valid hPendNeDel rfl rfl rfl rfl,
    checkStudiesPure_dup_classB_err [] "or4-fix" [] [] []⟩

private theorem checkStudiesPure_singleton_pins_eval (s : Band2StudyRecord)
    (pin : CompletedBand2Pin) (legacy : List LegacySeedRecord) (lpin : LegacySeedPin)
    (hSlug : isValidSlug s.studyId = true)
    (hRev : (s.protocolRevision == 0) = false)
    (hCommit : isLowerHexLen 40 s.evaluatedCommit = true)
    (hStand : (s.acceptanceStanding != "none") = false)
    (hAuth : isValidBand2Auth s.ownerRunAuthorization = true)
    (hAuthNe : (s.ownerRunAuthorization == "pending") = false)
    (hStatus : s.status = .completed)
    (hIso : s.stage2IsolationOk = true)
    (hRes : s.hasResultsFile = true)
    (hRaw : s.hasValidRawManifest = true) :
    checkStudiesPure [s] [] [pin] legacy [lpin] =
      match checkStudiesPure.checkPins [s] [pin] with
      | .error msg => .error msg
      | .ok () => checkStudiesPure.checkLegacyPins legacy [lpin] := by
  have hB : checkStudiesPure.checkBand2List [s] = .ok () := by
    rw [checkBand2List_cons_ok s [] hSlug hRev hCommit hStand hAuth
      (by simp only [hStatus, hAuthNe, Bool.and_false]) hIso (by simp only [hStatus, hRes, hRaw]; rfl)]
    rfl
  unfold checkStudiesPure
  simp only [hasDuplicateString, List.map_cons, List.map_nil, List.contains_nil, Bool.false_or,
    Bool.false_eq_true, ↓reduceIte, hB, List.filter_cons, List.filter_nil, hStatus,
    studyStatus_completed_beq_pre, List.length_nil, gt_iff_lt, Nat.not_lt_zero]

private theorem checkPins_singleton_ok (s : Band2StudyRecord) (pin : CompletedBand2Pin)
    (hId : s.studyId = pin.studyId) (hStatus : s.status = .completed)
    (hRev : s.protocolRevision = pin.protocolRevision) (hCnt : s.seedCount = pin.seedCount)
    (hCom : s.evaluatedCommit = pin.evaluatedCommit) (hSeeds : s.seedsSha256 = pin.seedsSha256)
    (hRaw : s.rawManifestSha256 = some pin.rawManifestSha256) :
    checkStudiesPure.checkPins [s] [pin] = .ok () := by
  unfold checkStudiesPure.checkPins
  simp only [List.find?, hId, beq_self_eq_true, hStatus, studyStatus_completed_bne_completed,
    hRev, hCnt, hCom, hSeeds, hRaw, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  rfl

private theorem checkPins_singleton_err_of_raw (s : Band2StudyRecord) (pin : CompletedBand2Pin)
    (hId : s.studyId = pin.studyId)
    (hRaw : (s.rawManifestSha256 != some pin.rawManifestSha256) = true) :
    (checkStudiesPure.checkPins [s] [pin]).isOk = false := by
  unfold checkStudiesPure.checkPins
  simp only [List.find?, hId, beq_self_eq_true]
  by_cases h1 : (s.status != .completed) = true
  · simp only [h1, ↓reduceIte]; rfl
  · simp only [h1]
    by_cases h2 : (s.protocolRevision != pin.protocolRevision) = true
    · simp only [h2, ↓reduceIte]; rfl
    · simp only [h2]
      by_cases h3 : (s.seedCount != pin.seedCount) = true
      · simp only [h3, ↓reduceIte]; rfl
      · simp only [h3]
        by_cases h4 : (s.evaluatedCommit != pin.evaluatedCommit) = true
        · simp only [h4, ↓reduceIte]; rfl
        · simp only [h4]
          by_cases h5 : (s.seedsSha256 != pin.seedsSha256) = true
          · simp only [h5, ↓reduceIte]; rfl
          · simp only [h5, hRaw, ↓reduceIte]; rfl

private theorem checkPins_singleton_err_of_rev (s : Band2StudyRecord) (pin : CompletedBand2Pin)
    (hId : s.studyId = pin.studyId)
    (hRev : (s.protocolRevision != pin.protocolRevision) = true) :
    (checkStudiesPure.checkPins [s] [pin]).isOk = false := by
  unfold checkStudiesPure.checkPins
  simp only [List.find?, hId, beq_self_eq_true]
  by_cases h1 : (s.status != .completed) = true
  · simp only [h1, ↓reduceIte]; rfl
  · simp only [h1, hRev, ↓reduceIte]; rfl

private theorem checkPins_singleton_err_of_cnt (s : Band2StudyRecord) (pin : CompletedBand2Pin)
    (hId : s.studyId = pin.studyId)
    (hCnt : (s.seedCount != pin.seedCount) = true) :
    (checkStudiesPure.checkPins [s] [pin]).isOk = false := by
  unfold checkStudiesPure.checkPins
  simp only [List.find?, hId, beq_self_eq_true]
  by_cases h1 : (s.status != .completed) = true
  · simp only [h1, ↓reduceIte]; rfl
  · simp only [h1]
    by_cases h2 : (s.protocolRevision != pin.protocolRevision) = true
    · simp only [h2, ↓reduceIte]; rfl
    · simp only [h2, hCnt, ↓reduceIte]; rfl

private theorem checkPins_singleton_err_of_seeds (s : Band2StudyRecord) (pin : CompletedBand2Pin)
    (hId : s.studyId = pin.studyId)
    (hSeeds : (s.seedsSha256 != pin.seedsSha256) = true) :
    (checkStudiesPure.checkPins [s] [pin]).isOk = false := by
  unfold checkStudiesPure.checkPins
  simp only [List.find?, hId, beq_self_eq_true]
  by_cases h1 : (s.status != .completed) = true
  · simp only [h1, ↓reduceIte]; rfl
  · simp only [h1]
    by_cases h2 : (s.protocolRevision != pin.protocolRevision) = true
    · simp only [h2, ↓reduceIte]; rfl
    · simp only [h2]
      by_cases h3 : (s.seedCount != pin.seedCount) = true
      · simp only [h3, ↓reduceIte]; rfl
      · simp only [h3]
        by_cases h4 : (s.evaluatedCommit != pin.evaluatedCommit) = true
        · simp only [h4, ↓reduceIte]; rfl
        · simp only [h4, hSeeds, ↓reduceIte]; rfl

private theorem checkLegacyPins_singleton_ok (r : LegacySeedRecord) (pin : LegacySeedPin)
    (hId : r.studyId = pin.studyId) (hCnt : r.seedCount = pin.seedCount)
    (hSeeds : r.seedsSha256 = pin.seedsSha256) :
    checkStudiesPure.checkLegacyPins [r] [pin] = .ok () := by
  unfold checkStudiesPure.checkLegacyPins
  simp only [List.find?, hId, beq_self_eq_true, hCnt, hSeeds, bne_self_eq_false,
    Bool.false_eq_true, ↓reduceIte]
  rfl

private theorem checkLegacyPins_singleton_err_of_cnt (r : LegacySeedRecord) (pin : LegacySeedPin)
    (hId : r.studyId = pin.studyId) (hCnt : (r.seedCount != pin.seedCount) = true) :
    (checkStudiesPure.checkLegacyPins [r] [pin]).isOk = false := by
  unfold checkStudiesPure.checkLegacyPins
  simp only [List.find?, hId, beq_self_eq_true, hCnt, ↓reduceIte]
  rfl

private theorem checkLegacyPins_singleton_err_of_seeds (r : LegacySeedRecord) (pin : LegacySeedPin)
    (hId : r.studyId = pin.studyId) (hSeeds : (r.seedsSha256 != pin.seedsSha256) = true) :
    (checkStudiesPure.checkLegacyPins [r] [pin]).isOk = false := by
  unfold checkStudiesPure.checkLegacyPins
  simp only [List.find?, hId, beq_self_eq_true]
  by_cases h1 : (r.seedCount != pin.seedCount) = true
  · simp only [h1, ↓reduceIte]; rfl
  · simp only [h1, hSeeds, ↓reduceIte]; rfl

private theorem checkStudiesPure_singleton_pins_err (s : Band2StudyRecord)
    (pin : CompletedBand2Pin) (legacy : List LegacySeedRecord) (lpin : LegacySeedPin)
    (hSlug : isValidSlug s.studyId = true)
    (hRev : (s.protocolRevision == 0) = false)
    (hCommit : isLowerHexLen 40 s.evaluatedCommit = true)
    (hStand : (s.acceptanceStanding != "none") = false)
    (hAuth : isValidBand2Auth s.ownerRunAuthorization = true)
    (hAuthNe : (s.ownerRunAuthorization == "pending") = false)
    (hStatus : s.status = .completed)
    (hIso : s.stage2IsolationOk = true)
    (hRes : s.hasResultsFile = true)
    (hRaw : s.hasValidRawManifest = true)
    (hPinErr : (checkStudiesPure.checkPins [s] [pin]).isOk = false) :
    (checkStudiesPure [s] [] [pin] legacy [lpin]).isOk = false := by
  rw [checkStudiesPure_singleton_pins_eval s pin legacy lpin hSlug hRev hCommit hStand hAuth
    hAuthNe hStatus hIso hRes hRaw]
  cases h : checkStudiesPure.checkPins [s] [pin] with
  | error _ => rfl
  | ok _ =>
    rw [h] at hPinErr
    exact nomatch hPinErr

private theorem selfCheck_studyAudit_historical_seed_pins :
    let baseStudy := sampleCompletedStudy "s0" "authorized_2026-12-10"
    let band2Pin : CompletedBand2Pin := {
      studyId := "s0"
      protocolRevision := 1
      seedCount := 20
      evaluatedCommit := sampleCommit
      seedsSha256 := sampleSeedsSha
      rawManifestSha256 := sampleSha
    }
    let badSha := "0000000000000000000000000000000000000000000000000000000000000000"
    let legacyPin : LegacySeedPin := {
      studyId := "first-pass-vs-chance"
      seedCount := 20
      seedsSha256 := sampleSeedsSha
    }
    let legacyOk : LegacySeedRecord := {
      studyId := "first-pass-vs-chance"
      seedCount := 20
      seedsSha256 := sampleSeedsSha
    }
    (checkStudiesPure [baseStudy] [] [band2Pin] [legacyOk] [legacyPin]).isOk = true ∧
    (checkStudiesPure
      [{ baseStudy with rawManifestSha256 := some badSha }] [] [band2Pin] [legacyOk] [legacyPin]).isOk = false ∧
    (checkStudiesPure
      [{ baseStudy with protocolRevision := 2 }] [] [band2Pin] [legacyOk] [legacyPin]).isOk = false ∧
    (checkStudiesPure
      [{ baseStudy with seedCount := 1 }] [] [band2Pin] [legacyOk] [legacyPin]).isOk = false ∧
    (checkStudiesPure
      [{ baseStudy with seedsSha256 := badSha }] [] [band2Pin] [legacyOk] [legacyPin]).isOk = false ∧
    (checkStudiesPure
      [baseStudy] [] [band2Pin] [] [legacyPin]).isOk = false ∧
    (checkStudiesPure
      [baseStudy] [] [band2Pin] [{ legacyOk with seedCount := 19 }] [legacyPin]).isOk = false ∧
    (checkStudiesPure
      [baseStudy] [] [band2Pin] [{ legacyOk with seedsSha256 := badSha }] [legacyPin]).isOk = false := by
  intro baseStudy band2Pin badSha legacyPin legacyOk
  have hBadToList : badSha.toList = List.replicate 64 '0' := String.toList_ofList
  have hBadNeShaRaw : badSha ≠ sampleSha :=
    ne_of_headChar_ne hBadToList sampleSha_toList (by decide +kernel)
  have hBadNeSha : (some badSha != some sampleSha) = true :=
    bne_iff_ne.mpr (fun h => hBadNeShaRaw (Option.some.inj h))
  have hBadNeSeeds : (badSha != sampleSeedsSha) = true :=
    bne_iff_ne.mpr (ne_of_headChar_ne hBadToList sampleSeedsSha_toList (by decide +kernel))
  have hPendNeAuth : ("authorized_2026-12-10" == "pending") = false :=
    beq_false_of_ne (ne_of_headChar_ne
      (String.toList_ofList : ("authorized_2026-12-10").toList =
        authorizedPrefixChars ++ ['2', '0', '2', '6', '-', '1', '2', '-', '1', '0'])
      (String.toList_ofList : ("pending").toList = pendingAuthChars)
      (by decide +kernel))
  have hSlug0 : isValidSlug "s0" = true := by decide +kernel
  have hStand : ("none" != "none") = false := bne_self_eq_false "none"
  have hPinOk : checkStudiesPure.checkPins [baseStudy] [band2Pin] = .ok () :=
    checkPins_singleton_ok baseStudy band2Pin rfl rfl rfl rfl rfl rfl rfl
  have hLegOk : checkStudiesPure.checkLegacyPins [legacyOk] [legacyPin] = .ok () :=
    checkLegacyPins_singleton_ok legacyOk legacyPin rfl rfl rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [checkStudiesPure_singleton_pins_eval baseStudy band2Pin [legacyOk] legacyPin
      hSlug0 rfl sampleCommit_isLowerHexLen hStand auth_2026_12_10_valid hPendNeAuth rfl rfl rfl rfl,
      hPinOk, hLegOk]
    rfl
  · exact checkStudiesPure_singleton_pins_err { baseStudy with rawManifestSha256 := some badSha }
      band2Pin [legacyOk] legacyPin hSlug0 rfl sampleCommit_isLowerHexLen hStand
      auth_2026_12_10_valid hPendNeAuth rfl rfl rfl rfl
      (checkPins_singleton_err_of_raw _ band2Pin rfl hBadNeSha)
  · exact checkStudiesPure_singleton_pins_err { baseStudy with protocolRevision := 2 }
      band2Pin [legacyOk] legacyPin hSlug0 rfl sampleCommit_isLowerHexLen hStand
      auth_2026_12_10_valid hPendNeAuth rfl rfl rfl rfl
      (checkPins_singleton_err_of_rev _ band2Pin rfl rfl)
  · exact checkStudiesPure_singleton_pins_err { baseStudy with seedCount := 1 }
      band2Pin [legacyOk] legacyPin hSlug0 rfl sampleCommit_isLowerHexLen hStand
      auth_2026_12_10_valid hPendNeAuth rfl rfl rfl rfl
      (checkPins_singleton_err_of_cnt _ band2Pin rfl rfl)
  · exact checkStudiesPure_singleton_pins_err { baseStudy with seedsSha256 := badSha }
      band2Pin [legacyOk] legacyPin hSlug0 rfl sampleCommit_isLowerHexLen hStand
      auth_2026_12_10_valid hPendNeAuth rfl rfl rfl rfl
      (checkPins_singleton_err_of_seeds _ band2Pin rfl hBadNeSeeds)
  · rw [checkStudiesPure_singleton_pins_eval baseStudy band2Pin [] legacyPin
      hSlug0 rfl sampleCommit_isLowerHexLen hStand auth_2026_12_10_valid hPendNeAuth rfl rfl rfl rfl,
      hPinOk]
    rfl
  · rw [checkStudiesPure_singleton_pins_eval baseStudy band2Pin [{ legacyOk with seedCount := 19 }] legacyPin
      hSlug0 rfl sampleCommit_isLowerHexLen hStand auth_2026_12_10_valid hPendNeAuth rfl rfl rfl rfl,
      hPinOk]
    exact checkLegacyPins_singleton_err_of_cnt _ legacyPin rfl rfl
  · rw [checkStudiesPure_singleton_pins_eval baseStudy band2Pin [{ legacyOk with seedsSha256 := badSha }] legacyPin
      hSlug0 rfl sampleCommit_isLowerHexLen hStand auth_2026_12_10_valid hPendNeAuth rfl rfl rfl rfl,
      hPinOk]
    exact checkLegacyPins_singleton_err_of_seeds _ legacyPin rfl hBadNeSeeds

end AcornStudyAudit
