module

import AcornTools.ArtifactCache

public section

namespace AcornStudyAudit
open Lean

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

inductive StudyStatus where
  | preRegistered
  | completed
  deriving DecidableEq

@[expose] def StudyStatus.beq : StudyStatus → StudyStatus → Bool
  | .preRegistered, .preRegistered => true
  | .preRegistered, .completed => false
  | .completed, .preRegistered => false
  | .completed, .completed => true

instance : BEq StudyStatus := ⟨StudyStatus.beq⟩

structure IsoDate where
  raw : String
  valid : isIsoDateChars raw.toList = true
  deriving DecidableEq

@[expose] def IsoDate.beq (a b : IsoDate) : Bool :=
  a.raw == b.raw

instance : BEq IsoDate := ⟨IsoDate.beq⟩

@[expose] def parseIsoDateChars (cs : List Char) : Option IsoDate :=
  if h : isIsoDateChars cs = true then
    some ⟨String.ofList cs, by rw [String.toList_ofList]; exact h⟩
  else
    none

structure Sha256Digest where
  raw : String
  valid : isLowerHexLen 64 raw = true
  deriving DecidableEq

@[expose] def Sha256Digest.beq (a b : Sha256Digest) : Bool :=
  a.raw == b.raw

instance : BEq Sha256Digest := ⟨Sha256Digest.beq⟩

@[expose] def parseSha256Digest (s : String) : Option Sha256Digest :=
  if h : isLowerHexLen 64 s = true then
    some ⟨s, h⟩
  else
    none

inductive CompletedBand2Auth where
  | refereed
  | standingRefereedAdr0011
  | authorizedDate (date : IsoDate)
  | delegatedOvernightDate (date : IsoDate)
  deriving DecidableEq

@[expose] def CompletedBand2Auth.beq (a b : CompletedBand2Auth) : Bool :=
  match a with
  | .refereed =>
    match b with
    | .refereed => true
    | .standingRefereedAdr0011 | .authorizedDate _ | .delegatedOvernightDate _ => false
  | .standingRefereedAdr0011 =>
    match b with
    | .standingRefereedAdr0011 => true
    | .refereed | .authorizedDate _ | .delegatedOvernightDate _ => false
  | .authorizedDate d1 =>
    match b with
    | .authorizedDate d2 => d1 == d2
    | .refereed | .standingRefereedAdr0011 | .delegatedOvernightDate _ => false
  | .delegatedOvernightDate d1 =>
    match b with
    | .delegatedOvernightDate d2 => d1 == d2
    | .refereed | .standingRefereedAdr0011 | .authorizedDate _ => false

instance : BEq CompletedBand2Auth := ⟨CompletedBand2Auth.beq⟩

@[expose] def CompletedBand2Auth.toString : CompletedBand2Auth → String
  | .refereed => String.ofList refereedAuthChars
  | .standingRefereedAdr0011 => String.ofList standingRefereedAdr0011Chars
  | .authorizedDate date => String.ofList authorizedPrefixChars ++ date.raw
  | .delegatedOvernightDate date => String.ofList delegatedOvernightPrefixChars ++ date.raw

inductive Band2Auth where
  | pending
  | authorized (auth : CompletedBand2Auth)
  deriving DecidableEq

@[expose] def Band2Auth.beq : Band2Auth → Band2Auth → Bool
  | .pending, .pending => true
  | .pending, .authorized _ => false
  | .authorized _, .pending => false
  | .authorized a, .authorized b => a == b

instance : BEq Band2Auth := ⟨Band2Auth.beq⟩

@[expose] def Band2Auth.asCompleted? : Band2Auth → Option CompletedBand2Auth
  | .pending => none
  | .authorized auth => some auth

@[expose] def Band2Auth.toString : Band2Auth → String
  | .pending => String.ofList pendingAuthChars
  | .authorized auth => auth.toString

@[expose] def parseBand2AuthChars (cs : List Char) : Option Band2Auth :=
  if cs == pendingAuthChars then
    some .pending
  else if cs == refereedAuthChars then
    some (.authorized .refereed)
  else if cs == standingRefereedAdr0011Chars then
    some (.authorized .standingRefereedAdr0011)
  else if authorizedPrefixChars.isPrefixOf cs then
    (parseIsoDateChars (cs.drop authorizedPrefixChars.length)).map
      fun d => .authorized (.authorizedDate d)
  else if delegatedOvernightPrefixChars.isPrefixOf cs then
    (parseIsoDateChars (cs.drop delegatedOvernightPrefixChars.length)).map
      fun d => .authorized (.delegatedOvernightDate d)
  else
    none

@[expose] def parseBand2Auth (s : String) : Option Band2Auth :=
  parseBand2AuthChars s.toList

@[expose] def parseCompletedBand2Auth (s : String) : Option CompletedBand2Auth :=
  (parseBand2Auth s).bind Band2Auth.asCompleted?

inductive Band2Lifecycle where
  | preRegistered (auth : Band2Auth)
  | completed (auth : CompletedBand2Auth) (rawManifestSha256 : Sha256Digest)
  deriving DecidableEq

@[expose] def Band2Lifecycle.beq : Band2Lifecycle → Band2Lifecycle → Bool
  | .preRegistered a, .preRegistered b => a == b
  | .preRegistered _, .completed _ _ => false
  | .completed _ _, .preRegistered _ => false
  | .completed a1 d1, .completed a2 d2 => a1 == a2 && d1 == d2

instance : BEq Band2Lifecycle := ⟨Band2Lifecycle.beq⟩

@[expose] def Band2Lifecycle.isPreRegistered : Band2Lifecycle → Bool
  | .preRegistered _ => true
  | .completed _ _ => false

structure Band2StudyRecord where
  studyId : String
  protocolRevision : Nat
  seedCount : Nat
  lifecycle : Band2Lifecycle
  evaluatedCommit : String
  acceptanceStanding : String
  stage2IsolationOk : Bool
  seedsSha256 : String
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
    rawManifestSha256 := "16cf041f3cf48405645837a2309afdf508d3e70f69868a8bc866d39fc592d58e" },
  { studyId := "v2-3-or1-cslu-band2-diagnostic"
    protocolRevision := 1
    seedCount := 20
    evaluatedCommit := "42a2c6cc85650242f497f9ffd9116b6bb1447add"
    seedsSha256 := "6a48bd0716208330755f17531de191257238c6379110206405ebb5c7ecc5681d"
    rawManifestSha256 := "cdd5ecb58d98a1bdcec52d1a19d14ba4a87272626e20bfdfed4f9649a145f8cc" },
  { studyId := "v2-3-post662-band2-diagnostic"
    protocolRevision := 1
    seedCount := 20
    evaluatedCommit := "87ba24f8f5b2437fe67578c3243d2a67a4873a19"
    seedsSha256 := "2a8ee02cd9b58ce3723164bc049c94e4453b1bf75359f6d232092073c567154d"
    rawManifestSha256 := "d0dd4f715a7ae2e2de3ac96d0e356cad54de081a0aaaf113b5bc9248e7c1b57c" },
  { studyId := "v2-4-or2-or3-band2-diagnostic"
    protocolRevision := 1
    seedCount := 20
    evaluatedCommit := "94b55fbabd0893fe4b796b640942b5df8d2f7e96"
    seedsSha256 := "b05f7d55045f23d095b92ad675634ca860997fc451f7ddbe68f00f753674ebb7"
    rawManifestSha256 := "f6239cea7fdd27e7d74fd16d5bf1f54f4d7e6e066c55568ab976ac12cf7e2deb" },
  { studyId := "v2-4-stage1b-autfactor-band2-diagnostic"
    protocolRevision := 1
    seedCount := 20
    evaluatedCommit := "9541d1eef0f909836b04ed6b4047ea2bbfce9fd4"
    seedsSha256 := "a06f49aafabec68725e39f3532ac3d837bc5b517ef6b1877ac77a20ae42cedbd"
    rawManifestSha256 := "a5966dafd46860ea0f16f1bedf7d5841bc23319cb095c6c48dc19414a6fb4e86" }
]

@[expose] def immutableLegacySeedPins : List LegacySeedPin := [
  { studyId := "first-pass-vs-chance"
    seedCount := 20
    seedsSha256 := "2bb577cc5e7ad9813de9215cd4c7d160b77782540a6c2bcffe73d78257c976df" },
  { studyId := "repeated-visits-vs-chance"
    seedCount := 20
    seedsSha256 := "c7cc8452dfd50dc95924b718aba2f44a5568a7f3d17f608d3044c5ddca048c85" }
]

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

@[expose] def studyResultsRelPath (slug : String) : String :=
  s!"docs/studies/{slug}/results.md"

@[expose] def studyRawManifestRelPath (slug : String) : String :=
  s!"docs/studies/{slug}/raw-manifest.sha256"

structure RawCompletedArtifacts where
  resultsFile : String
  resultsTracked : Bool
  rawManifestFile : String
  rawManifestTracked : Bool
  rawManifestContent : String
  rawManifestSha256 : String
  deriving BEq, DecidableEq

@[expose] def parseStudyStatus (path s : String) : Except String StudyStatus :=
  if s == "pre_registered" then .ok .preRegistered
  else if s == "completed" then .ok .completed
  else .error s!"{path}: invalid study status '{s}'"

@[expose] def decodeBand2Lifecycle
    (context slug : String)
    (status : StudyStatus)
    (ownerRunAuth : String)
    (completedArtifacts? : Option RawCompletedArtifacts) :
    Except String Band2Lifecycle :=
  match parseBand2Auth ownerRunAuth with
  | none =>
    .error s!"{context}: {slug} has invalid owner_run_authorization '{ownerRunAuth}'"
  | some auth =>
    match status with
    | .preRegistered =>
      match completedArtifacts? with
      | none => .ok (.preRegistered auth)
      | some _ =>
        .error s!"{context}: pre_registered Band-2 study {slug} cannot carry completed artifacts"
    | .completed =>
      match auth with
      | .pending =>
        .error s!"{context}: completed Band-2 study {slug} cannot have owner_run_authorization 'pending'"
      | .authorized completedAuth =>
        match completedArtifacts? with
        | none =>
          .error s!"{context}: completed Band-2 study {slug} requires tracked results.md and raw-manifest.sha256"
        | some art =>
          let resultsRel := studyResultsRelPath slug
          let rawRel := studyRawManifestRelPath slug
          if art.resultsFile != resultsRel || !art.resultsTracked then
            .error s!"{context}: completed study requires tracked results_file '{resultsRel}'"
          else if art.rawManifestFile != rawRel || !art.rawManifestTracked then
            .error s!"{context}: completed study requires tracked raw_manifest_file '{rawRel}'"
          else
            match validateRawManifestContent rawRel art.rawManifestContent with
            | .error msg => .error msg
            | .ok () =>
              match parseSha256Digest art.rawManifestSha256 with
              | none =>
                .error s!"{context}: completed Band-2 study {slug} requires 64-char lowercase hex raw-manifest.sha256 digest"
              | some digest =>
                .ok (.completed completedAuth digest)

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
        else if !s.stage2IsolationOk then
          .error s!"study-audit: {s.studyId} failed stage2_isolation invariants"
        else
          checkBand2List rest
    match checkBand2List band2Studies with
    | .error msg => .error msg
    | .ok () =>
      let preReg := band2Studies.filter (fun s => s.lifecycle.isPreRegistered)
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
              match s.lifecycle with
              | .preRegistered _ =>
                .error s!"study-audit: immutable completed Band-2 study '{pin.studyId}' must remain completed"
              | .completed _ rawManifestSha256 =>
                if s.protocolRevision != pin.protocolRevision then
                  .error s!"study-audit: immutable Band-2 study '{pin.studyId}' protocol_revision was modified"
                else if s.seedCount != pin.seedCount then
                  .error s!"study-audit: immutable Band-2 study '{pin.studyId}' seed_count was modified"
                else if s.evaluatedCommit != pin.evaluatedCommit then
                  .error s!"study-audit: immutable Band-2 study '{pin.studyId}' evaluated_commit was modified"
                else if s.seedsSha256 != pin.seedsSha256 then
                  .error s!"study-audit: immutable Band-2 study '{pin.studyId}' seeds.txt digest was modified"
                else if rawManifestSha256.raw != pin.rawManifestSha256 then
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
        let completedArtifacts? : Option RawCompletedArtifacts ←
          match status with
          | .preRegistered => pure none
          | .completed =>
            let resField ← IO.ofExcept (jsonExactStr s!"{manifestRel}.results_file"
              (← IO.ofExcept (getReqField manifestRel mObj "results_file")))
            let rawField ← IO.ofExcept (jsonExactStr s!"{manifestRel}.raw_manifest_file"
              (← IO.ofExcept (getReqField manifestRel mObj "raw_manifest_file")))
            let resultsRel := studyResultsRelPath slug
            let rawRel := studyRawManifestRelPath slug
            let resultsTracked := trackedSet.contains resultsRel
            let rawTracked := trackedSet.contains rawRel
            let (rawText, rawSha) ←
              if rawField == rawRel && rawTracked then
                let text ← IO.FS.readFile (repoRoot / rawRel)
                pure (text, AcornArtifactCache.sha256String text)
              else
                pure ("", "")
            pure (some {
              resultsFile := resField
              resultsTracked
              rawManifestFile := rawField
              rawManifestTracked := rawTracked
              rawManifestContent := rawText
              rawManifestSha256 := rawSha
            })
        let lifecycle ← IO.ofExcept
          (decodeBand2Lifecycle manifestRel slug status ownerRunAuth completedArtifacts?)
        band2Studies := {
          studyId
          protocolRevision := protocolRev
          seedCount
          lifecycle
          evaluatedCommit
          acceptanceStanding
          stage2IsolationOk := stage2IsoOk
          seedsSha256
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

end AcornStudyAudit
