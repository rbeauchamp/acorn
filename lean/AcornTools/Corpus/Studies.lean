module

import AcornTools.ArtifactCache

public section

namespace AcornStudyAudit
open Lean

inductive BudgetStatus where
  | active
  | frozen
  deriving BEq, DecidableEq

inductive HistoryEvent where
  | band2PreRegistration
  | classBPromotion
  | freeze
  | ownerCheckpointReset
  deriving BEq, DecidableEq

inductive StudyStatus where
  | preRegistered
  | completed
  deriving BEq, DecidableEq

structure BudgetCaps where
  maxBand2Cycles : Nat
  maxClassBPrs : Nat
  maxClassBPrsPerOr : Nat
  maxClassBConstantsPerPr : Nat
  maxClassBConstantsTotal : Nat
  maxPhase0BatchesPerOr : Nat
  maxPhase0CpuHoursPerOr : Nat
  maxBand2CoreHours : Nat
  maxBand2WallHours : Nat
  maxStackedUnreviewedPrs : Nat
  deriving BEq, DecidableEq

structure BudgetCounters where
  band2Cycles : Nat
  classBPrs : Nat
  classBConstants : Nat
  classBByOr : List (String × Nat)
  deriving BEq, DecidableEq

structure BudgetHistoryEntry where
  event : HistoryEvent
  ref : String
  url : String
  orId : Option String
  constants : Option Nat
  deriving BEq, DecidableEq

structure AutonomousBudget where
  schemaVersion : Nat
  status : BudgetStatus
  ownerCheckpointUrl : String
  caps : BudgetCaps
  counters : BudgetCounters
  history : List BudgetHistoryEntry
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

@[expose] def isAsciiDigitByte (b : UInt8) : Bool :=
  '0'.toUInt8 ≤ b && b ≤ '9'.toUInt8

@[expose] def isLowerHexByte (b : UInt8) : Bool :=
  isAsciiDigitByte b || ('a'.toUInt8 ≤ b && b ≤ 'f'.toUInt8)

@[expose] def isVisibleAsciiByte (b : UInt8) : Bool :=
  '!'.toUInt8 ≤ b && b ≤ '~'.toUInt8

@[expose] def dropPrefixBytes : List UInt8 → List UInt8 → Option (List UInt8)
  | [], bs => some bs
  | p :: ps, b :: bs => if p == b then dropPrefixBytes ps bs else none
  | _ :: _, [] => none

@[expose] def isDecimalDigits (s : String) : Bool :=
  match s.toByteArray.data.toList with
  | [] => false
  | [b] => isAsciiDigitByte b
  | b :: rest => b != '0'.toUInt8 && isAsciiDigitByte b && rest.all isAsciiDigitByte

@[expose] def isLowerHexLen (n : Nat) (s : String) : Bool :=
  let rec loop : Nat → List UInt8 → Bool
    | 0, [] => true
    | k + 1, b :: rest => isLowerHexByte b && loop k rest
    | _, _ => false
  loop n s.toByteArray.data.toList

@[expose] def isValidSlug (s : String) : Bool :=
  match s.toByteArray.data.toList with
  | [] => false
  | b :: rest =>
    (('a'.toUInt8 ≤ b && b ≤ 'z'.toUInt8) || isAsciiDigitByte b) &&
      rest.all fun ch =>
        ('a'.toUInt8 ≤ ch && ch ≤ 'z'.toUInt8) || isAsciiDigitByte ch ||
          ch == '-'.toUInt8 || ch == '_'.toUInt8

@[expose] def isValidOrId (s : String) : Bool :=
  match s.toByteArray.data.toList with
  | b0 :: b1 :: b2 :: d :: rest =>
    b0 == 'O'.toUInt8 && b1 == 'R'.toUInt8 && b2 == '-'.toUInt8 &&
      ('1'.toUInt8 ≤ d && d ≤ '9'.toUInt8) && rest.all isAsciiDigitByte
  | _ => false

@[expose] def githubUrlPrefixBytes : List UInt8 :=
  "https://github.com/".toByteArray.data.toList

@[expose] def isValidGitHubUrl (s : String) : Bool :=
  match dropPrefixBytes githubUrlPrefixBytes s.toByteArray.data.toList with
  | some (b :: rest) => isVisibleAsciiByte b && rest.all isVisibleAsciiByte
  | _ => false

@[expose] def isValidNonEmptyToken (s : String) : Bool :=
  match s.toByteArray.data.toList with
  | [] => false
  | b :: rest => isVisibleAsciiByte b && rest.all isVisibleAsciiByte

@[expose] def isIsoDateBytes : List UInt8 → Bool
  | [y1, y2, y3, y4, sep1, m1, m2, sep2, d1, d2] =>
    sep1 == '-'.toUInt8 && sep2 == '-'.toUInt8 &&
      isAsciiDigitByte y1 && isAsciiDigitByte y2 && isAsciiDigitByte y3 && isAsciiDigitByte y4 &&
      isAsciiDigitByte m1 && isAsciiDigitByte m2 &&
      isAsciiDigitByte d1 && isAsciiDigitByte d2
  | _ => false

@[expose] def authPrefixBytes : List UInt8 :=
  "authorized_".toByteArray.data.toList

@[expose] def delegatedPrefixBytes : List UInt8 :=
  "delegated_overnight_".toByteArray.data.toList

@[expose] def isValidBand2Auth (s : String) : Bool :=
  if s == "pending" || s == "standing_refereed_adr0011" then
    true
  else
    let bs := s.toByteArray.data.toList
    match dropPrefixBytes authPrefixBytes bs with
    | some rest => isIsoDateBytes rest
    | none =>
      match dropPrefixBytes delegatedPrefixBytes bs with
      | some rest => isIsoDateBytes rest
      | none => false

@[expose] def hexDigitByteVal (b : UInt8) : Option Nat :=
  if '0'.toUInt8 ≤ b && b ≤ '9'.toUInt8 then
    some (b.toNat - '0'.toNat)
  else if 'a'.toUInt8 ≤ b && b ≤ 'f'.toUInt8 then
    some (b.toNat - 'a'.toNat + 10)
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
  let rec loop : Nat → Nat → List UInt8 → Option Nat
    | 0, acc, _ => some acc
    | _ + 1, _, [] => none
    | rem + 1, acc, b :: rest =>
      match hexDigitByteVal b with
      | some v => loop rem (acc * 16 + v) rest
      | none => none
  (loop 16 0 digest.toByteArray.data.toList).map natDecimal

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

@[expose] def dropHexBytes : Nat → List UInt8 → Option (List UInt8)
  | 0, bs => some bs
  | n + 1, b :: bs => if isLowerHexByte b then dropHexBytes n bs else none
  | _ + 1, [] => none

@[expose] def checkManifestPathBytesAux : List UInt8 → Nat → Bool → Bool
  | [], segLen, allDots => !(segLen == 0 || (allDots && segLen ≤ 2))
  | b :: rest, segLen, allDots =>
    if !(' '.toUInt8 ≤ b && b ≤ '~'.toUInt8) then
      false
    else if b == '/'.toUInt8 then
      if segLen == 0 || (allDots && segLen ≤ 2) then
        false
      else
        checkManifestPathBytesAux rest 0 true
    else
      checkManifestPathBytesAux rest (segLen + 1) (allDots && b == '.'.toUInt8)

@[expose] def validateRawManifestLine (line : String) : Bool :=
  match dropHexBytes 64 line.toByteArray.data.toList with
  | some (s1 :: s2 :: p :: rest) =>
    s1 == ' '.toUInt8 && (s2 == ' '.toUInt8 || s2 == '*'.toUInt8) &&
      p != '/'.toUInt8 && checkManifestPathBytesAux (p :: rest) 0 true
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

@[expose] def eventsAfterLastReset (history : List BudgetHistoryEntry) : List BudgetHistoryEntry :=
  let rec takeRev (acc : List BudgetHistoryEntry) : List BudgetHistoryEntry → List BudgetHistoryEntry
    | [] => acc
    | entry :: rest =>
      if entry.event == .ownerCheckpointReset then acc else takeRev (entry :: acc) rest
  takeRev [] history.reverse

@[expose] def lookupOrCount (entries : List (String × Nat)) (orId : String) : Nat :=
  match entries.find? (fun p => p.1 == orId) with
  | some (_, n) => n
  | none => 0

@[expose] def countHistoryByOr (entries : List BudgetHistoryEntry) (orId : String) : Nat :=
  (entries.filter fun e => e.event == .classBPromotion && e.orId == some orId).length

@[expose] def hasDuplicateString : List String → Bool
  | [] => false
  | x :: rest => rest.contains x || hasDuplicateString rest

@[expose] def checkCapsPure (caps : BudgetCaps) : Except String Unit :=
  if caps.maxBand2Cycles == 0 then
    .error "autonomous-budget.json: caps.max_band2_cycles must be > 0"
  else if caps.maxClassBPrs == 0 then
    .error "autonomous-budget.json: caps.max_class_b_prs must be > 0"
  else if caps.maxClassBPrsPerOr == 0 then
    .error "autonomous-budget.json: caps.max_class_b_prs_per_or must be > 0"
  else if caps.maxClassBPrsPerOr > caps.maxClassBPrs then
    .error "autonomous-budget.json: caps.max_class_b_prs_per_or exceeds max_class_b_prs"
  else if caps.maxClassBConstantsPerPr == 0 then
    .error "autonomous-budget.json: caps.max_class_b_constants_per_pr must be > 0"
  else if caps.maxClassBConstantsTotal == 0 then
    .error "autonomous-budget.json: caps.max_class_b_constants_total must be > 0"
  else if caps.maxClassBConstantsPerPr > caps.maxClassBConstantsTotal then
    .error "autonomous-budget.json: caps.max_class_b_constants_per_pr exceeds max_class_b_constants_total"
  else if caps.maxPhase0BatchesPerOr == 0 then
    .error "autonomous-budget.json: caps.max_phase0_batches_per_or must be > 0"
  else if caps.maxPhase0CpuHoursPerOr == 0 then
    .error "autonomous-budget.json: caps.max_phase0_cpu_hours_per_or must be > 0"
  else if caps.maxBand2CoreHours == 0 then
    .error "autonomous-budget.json: caps.max_band2_core_hours must be > 0"
  else if caps.maxBand2WallHours == 0 then
    .error "autonomous-budget.json: caps.max_band2_wall_hours must be > 0"
  else if caps.maxStackedUnreviewedPrs == 0 then
    .error "autonomous-budget.json: caps.max_stacked_unreviewed_prs must be > 0"
  else
    .ok ()

@[expose] def checkCountersPure (caps : BudgetCaps) (counters : BudgetCounters) :
    Except String Unit :=
  if counters.band2Cycles > caps.maxBand2Cycles then
    .error s!"autonomous-budget.json: counters.band2_cycles ({counters.band2Cycles}) exceeds cap ({caps.maxBand2Cycles})"
  else if counters.classBPrs > caps.maxClassBPrs then
    .error s!"autonomous-budget.json: counters.class_b_prs ({counters.classBPrs}) exceeds cap ({caps.maxClassBPrs})"
  else if counters.classBConstants > caps.maxClassBConstantsTotal then
    .error s!"autonomous-budget.json: counters.class_b_constants ({counters.classBConstants}) exceeds cap ({caps.maxClassBConstantsTotal})"
  else if counters.classBConstants > counters.classBPrs * caps.maxClassBConstantsPerPr then
    .error "autonomous-budget.json: counters.class_b_constants exceeds counters.class_b_prs * caps.max_class_b_constants_per_pr"
  else if hasDuplicateString (counters.classBByOr.map Prod.fst) then
    .error "autonomous-budget.json: duplicate OR key in counters.class_b_by_or"
  else
    let rec checkByOr (sum : Nat) : List (String × Nat) → Except String Unit
      | [] =>
        if sum == counters.classBPrs then
          .ok ()
        else
          .error s!"autonomous-budget.json: sum(counters.class_b_by_or) ({sum}) differs from counters.class_b_prs ({counters.classBPrs})"
      | (orId, cnt) :: rest =>
        if !isValidOrId orId then
          .error s!"autonomous-budget.json: invalid OR bottleneck key '{orId}' in counters.class_b_by_or"
        else if cnt > caps.maxClassBPrsPerOr then
          .error s!"autonomous-budget.json: counters.class_b_by_or[{orId}] ({cnt}) exceeds cap ({caps.maxClassBPrsPerOr})"
        else
          checkByOr (sum + cnt) rest
    checkByOr 0 counters.classBByOr

@[expose] def checkHistoryEntryPure (caps : BudgetCaps) (entry : BudgetHistoryEntry) :
    Except String Unit :=
  if !isValidNonEmptyToken entry.ref then
    .error "autonomous-budget.json: history entry ref must be a non-empty token"
  else if !isValidGitHubUrl entry.url then
    .error s!"autonomous-budget.json: history entry '{entry.ref}' url must start with https://github.com/"
  else
    match entry.event with
    | .classBPromotion =>
      match entry.orId, entry.constants with
      | some orId, some c =>
        if !isValidOrId orId then
          .error s!"autonomous-budget.json: class_b_promotion '{entry.ref}' has invalid or_id '{orId}'"
        else if c == 0 || c > caps.maxClassBConstantsPerPr then
          .error s!"autonomous-budget.json: class_b_promotion '{entry.ref}' constants ({c}) outside 1..{caps.maxClassBConstantsPerPr}"
        else
          .ok ()
      | _, _ =>
        .error s!"autonomous-budget.json: class_b_promotion '{entry.ref}' requires or_id and constants"
    | .band2PreRegistration | .freeze | .ownerCheckpointReset =>
      if entry.orId.isSome || entry.constants.isSome then
        .error s!"autonomous-budget.json: non-class-b history entry '{entry.ref}' must not carry or_id or constants"
      else
        .ok ()

@[expose] def checkFreezeStateMachine : Bool → List BudgetHistoryEntry → Except String Unit
  | _, [] => .ok ()
  | false, entry :: rest =>
    match entry.event with
    | .freeze => checkFreezeStateMachine true rest
    | .band2PreRegistration | .classBPromotion | .ownerCheckpointReset =>
      checkFreezeStateMachine false rest
  | true, entry :: rest =>
    match entry.event with
    | .ownerCheckpointReset => checkFreezeStateMachine false rest
    | .freeze =>
      .error "autonomous-budget.json: duplicate 'freeze' entry without an intervening 'owner_checkpoint_reset'"
    | .band2PreRegistration | .classBPromotion =>
      .error "autonomous-budget.json: post-freeze autonomous allocation is forbidden without an 'owner_checkpoint_reset'"

@[expose] def checkHistoryPure (budget : AutonomousBudget) : Except String Unit :=
  let rec checkEntries : List BudgetHistoryEntry → Except String Unit
    | [] => .ok ()
    | e :: rest =>
      match checkHistoryEntryPure budget.caps e with
      | .error msg => .error msg
      | .ok () => checkEntries rest
  match checkEntries budget.history with
  | .error msg => .error msg
  | .ok () =>
    match checkFreezeStateMachine false budget.history with
    | .error msg => .error msg
    | .ok () =>
      let band2Refs := (budget.history.filter (·.event == .band2PreRegistration)).map (·.ref)
      let classBRefs := (budget.history.filter (·.event == .classBPromotion)).map (·.ref)
      if hasDuplicateString band2Refs then
        .error "autonomous-budget.json: duplicate band2_pre_registration ref in history"
      else if hasDuplicateString classBRefs then
        .error "autonomous-budget.json: duplicate class_b_promotion ref in history"
      else
        let activeTail := eventsAfterLastReset budget.history
        let tailBand2 := (activeTail.filter (·.event == .band2PreRegistration)).length
        let tailClassBEntries := activeTail.filter (·.event == .classBPromotion)
        let tailClassBPrs := tailClassBEntries.length
        let tailClassBConsts := tailClassBEntries.foldl (fun acc e => acc + e.constants.getD 0) 0
        let tailFreezes := (activeTail.filter (·.event == .freeze)).length
        if tailBand2 != budget.counters.band2Cycles then
          .error s!"autonomous-budget.json: post-reset band2_pre_registration history count ({tailBand2}) differs from counters.band2_cycles ({budget.counters.band2Cycles})"
        else if tailClassBPrs != budget.counters.classBPrs then
          .error s!"autonomous-budget.json: post-reset class_b_promotion history count ({tailClassBPrs}) differs from counters.class_b_prs ({budget.counters.classBPrs})"
        else if tailClassBConsts != budget.counters.classBConstants then
          .error s!"autonomous-budget.json: post-reset class_b_promotion constants sum ({tailClassBConsts}) differs from counters.class_b_constants ({budget.counters.classBConstants})"
        else
          let rec checkByOrMatches : List (String × Nat) → Except String Unit
            | [] => .ok ()
            | (orId, cnt) :: rest =>
              let hCnt := countHistoryByOr tailClassBEntries orId
              if cnt == hCnt then
                checkByOrMatches rest
              else
                .error s!"autonomous-budget.json: counters.class_b_by_or[{orId}] ({cnt}) differs from post-reset history count ({hCnt})"
          match checkByOrMatches budget.counters.classBByOr with
          | .error msg => .error msg
          | .ok () =>
            let rec checkTailOrCovered : List BudgetHistoryEntry → Except String Unit
              | [] => .ok ()
              | e :: rest =>
                match e.orId with
                | some orId =>
                  let declared := lookupOrCount budget.counters.classBByOr orId
                  let actual := countHistoryByOr tailClassBEntries orId
                  if declared == actual then
                    checkTailOrCovered rest
                  else
                    .error s!"autonomous-budget.json: OR key '{orId}' in history lacks matching counters.class_b_by_or entry"
                | none => checkTailOrCovered rest
            match checkTailOrCovered tailClassBEntries with
            | .error msg => .error msg
            | .ok () =>
              match budget.status with
              | .active =>
                if tailFreezes == 0 then
                  .ok ()
                else
                  .error "autonomous-budget.json: status 'active' cannot follow an unreset 'freeze' entry (requires owner_checkpoint_reset)"
              | .frozen =>
                match activeTail.getLast? with
                | some lastEntry =>
                  if lastEntry.event == .freeze && tailFreezes == 1 then
                    .ok ()
                  else
                    .error "autonomous-budget.json: status 'frozen' requires history to end with a single unreset 'freeze' entry"
                | none =>
                  .error "autonomous-budget.json: status 'frozen' requires a recorded 'freeze' entry in history"

@[expose] def checkBudgetPure (budget : AutonomousBudget) : Except String Unit :=
  if budget.schemaVersion != 1 then
    .error s!"autonomous-budget.json: unsupported schema_version {budget.schemaVersion}"
  else if !isValidGitHubUrl budget.ownerCheckpointUrl then
    .error "autonomous-budget.json: owner_checkpoint_url must be a valid https://github.com/... URL"
  else
    match checkCapsPure budget.caps with
    | .error msg => .error msg
    | .ok () =>
      match checkCountersPure budget.caps budget.counters with
      | .error msg => .error msg
      | .ok () => checkHistoryPure budget

@[expose] def checkStudiesAndBudgetPure (budget : AutonomousBudget)
    (band2Studies : List Band2StudyRecord) (classBSlugs : List String)
    (pins : List CompletedBand2Pin := immutableCompletedBand2Pins)
    (legacySeeds : List LegacySeedRecord := [])
    (legacyPins : List LegacySeedPin := immutableLegacySeedPins) :
    Except String Unit :=
  match checkBudgetPure budget with
  | .error msg => .error msg
  | .ok () =>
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
          let standingRefs := (budget.history.filter (·.event == .band2PreRegistration)).map (·.ref)
          let classBHistoryRefs := (budget.history.filter (·.event == .classBPromotion)).map (·.ref)
          let standingStudies :=
            (band2Studies.filter (·.ownerRunAuthorization == "standing_refereed_adr0011")).map (·.studyId)
          match standingStudies.find? (fun slug => !standingRefs.contains slug) with
          | some missingSlug =>
            .error s!"study-audit: standing_refereed_adr0011 study '{missingSlug}' lacks a band2_pre_registration entry in docs/studies/autonomous-budget.json"
          | none =>
            match standingRefs.find? (fun ref => !standingStudies.contains ref) with
            | some orphanRef =>
              .error s!"study-audit: history band2_pre_registration '{orphanRef}' has no matching standing_refereed_adr0011 Band-2 study"
            | none =>
              match classBSlugs.find? (fun slug => !classBHistoryRefs.contains slug) with
              | some missingSlug =>
                .error s!"study-audit: Class-B dossier 'docs/studies/class-b/{missingSlug}/' lacks a class_b_promotion entry in docs/studies/autonomous-budget.json"
              | none =>
                match classBHistoryRefs.find? (fun ref => !classBSlugs.contains ref) with
                | some orphanRef =>
                  .error s!"study-audit: history class_b_promotion '{orphanRef}' has no matching dossier under docs/studies/class-b/{orphanRef}/"
                | none =>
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

private def checkAllowedKeys (context : String) (obj : Std.TreeMap.Raw String Json compare)
    (allowed : List String) : Except String Unit := do
  for (k, _) in obj.toList do
    unless allowed.contains k do
      throw s!"{context}: unknown key '{k}'"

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

private def parseBudgetStatus (s : String) : Except String BudgetStatus :=
  if s == "active" then .ok .active
  else if s == "frozen" then .ok .frozen
  else .error s!"autonomous-budget.json: invalid status '{s}' (expected 'active' or 'frozen')"

private def parseHistoryEvent (s : String) : Except String HistoryEvent :=
  if s == "band2_pre_registration" then .ok .band2PreRegistration
  else if s == "class_b_promotion" then .ok .classBPromotion
  else if s == "freeze" then .ok .freeze
  else if s == "owner_checkpoint_reset" then .ok .ownerCheckpointReset
  else .error s!"autonomous-budget.json: invalid history event '{s}'"

private def parseStudyStatus (path s : String) : Except String StudyStatus :=
  if s == "pre_registered" then .ok .preRegistered
  else if s == "completed" then .ok .completed
  else .error s!"{path}: invalid study status '{s}'"

private def parseAutonomousBudgetJson (json : Json) : Except String AutonomousBudget := do
  let obj ← json.getObj?
  checkAllowedKeys "autonomous-budget.json" obj
    ["schema_version", "status", "owner_checkpoint_url", "caps", "counters", "history"]
  let schemaVersion ← jsonExactNat "autonomous-budget.json.schema_version"
    (← getReqField "autonomous-budget.json" obj "schema_version")
  let statusStr ← jsonExactStr "autonomous-budget.json.status"
    (← getReqField "autonomous-budget.json" obj "status")
  let status ← parseBudgetStatus statusStr
  let ownerCheckpointUrl ← jsonExactStr "autonomous-budget.json.owner_checkpoint_url"
    (← getReqField "autonomous-budget.json" obj "owner_checkpoint_url")
  let capsObj ← (← getReqField "autonomous-budget.json" obj "caps").getObj?
  checkAllowedKeys "autonomous-budget.json.caps" capsObj [
    "max_band2_cycles",
    "max_class_b_prs",
    "max_class_b_prs_per_or",
    "max_class_b_constants_per_pr",
    "max_class_b_constants_total",
    "max_phase0_batches_per_or",
    "max_phase0_cpu_hours_per_or",
    "max_band2_core_hours",
    "max_band2_wall_hours",
    "max_stacked_unreviewed_prs"
  ]
  let maxBand2Cycles ← jsonExactNat "caps.max_band2_cycles" (← getReqField "caps" capsObj "max_band2_cycles")
  let maxClassBPrs ← jsonExactNat "caps.max_class_b_prs" (← getReqField "caps" capsObj "max_class_b_prs")
  let maxClassBPrsPerOr ← jsonExactNat "caps.max_class_b_prs_per_or" (← getReqField "caps" capsObj "max_class_b_prs_per_or")
  let maxClassBConstantsPerPr ← jsonExactNat "caps.max_class_b_constants_per_pr" (← getReqField "caps" capsObj "max_class_b_constants_per_pr")
  let maxClassBConstantsTotal ← jsonExactNat "caps.max_class_b_constants_total" (← getReqField "caps" capsObj "max_class_b_constants_total")
  let maxPhase0BatchesPerOr ← jsonExactNat "caps.max_phase0_batches_per_or" (← getReqField "caps" capsObj "max_phase0_batches_per_or")
  let maxPhase0CpuHoursPerOr ← jsonExactNat "caps.max_phase0_cpu_hours_per_or" (← getReqField "caps" capsObj "max_phase0_cpu_hours_per_or")
  let maxBand2CoreHours ← jsonExactNat "caps.max_band2_core_hours" (← getReqField "caps" capsObj "max_band2_core_hours")
  let maxBand2WallHours ← jsonExactNat "caps.max_band2_wall_hours" (← getReqField "caps" capsObj "max_band2_wall_hours")
  let maxStackedUnreviewedPrs ← jsonExactNat "caps.max_stacked_unreviewed_prs" (← getReqField "caps" capsObj "max_stacked_unreviewed_prs")
  let caps : BudgetCaps := {
    maxBand2Cycles, maxClassBPrs, maxClassBPrsPerOr, maxClassBConstantsPerPr,
    maxClassBConstantsTotal, maxPhase0BatchesPerOr, maxPhase0CpuHoursPerOr,
    maxBand2CoreHours, maxBand2WallHours, maxStackedUnreviewedPrs
  }
  let ctrObj ← (← getReqField "autonomous-budget.json" obj "counters").getObj?
  checkAllowedKeys "autonomous-budget.json.counters" ctrObj
    ["band2_cycles", "class_b_prs", "class_b_constants", "class_b_by_or"]
  let byOrObj ← (← getReqField "counters" ctrObj "class_b_by_or").getObj?
  let mut byOr : List (String × Nat) := []
  for (k, v) in byOrObj.toList do
    let cnt ← jsonExactNat s!"counters.class_b_by_or.{k}" v
    byOr := (k, cnt) :: byOr
  let band2Cycles ← jsonExactNat "counters.band2_cycles" (← getReqField "counters" ctrObj "band2_cycles")
  let classBPrs ← jsonExactNat "counters.class_b_prs" (← getReqField "counters" ctrObj "class_b_prs")
  let classBConstants ← jsonExactNat "counters.class_b_constants" (← getReqField "counters" ctrObj "class_b_constants")
  let counters : BudgetCounters := {
    band2Cycles, classBPrs, classBConstants, classBByOr := byOr.reverse
  }
  let histArr ← (← getReqField "autonomous-budget.json" obj "history").getArr?
  let mut hist : List BudgetHistoryEntry := []
  for item in histArr do
    let hObj ← item.getObj?
    checkAllowedKeys "autonomous-budget.json.history[]" hObj
      ["event", "ref", "url", "or_id", "constants"]
    let eventStr ← jsonExactStr "history[].event" (← getReqField "history[]" hObj "event")
    let event ← parseHistoryEvent eventStr
    let ref ← jsonExactStr "history[].ref" (← getReqField "history[]" hObj "ref")
    let url ← jsonExactStr "history[].url" (← getReqField "history[]" hObj "url")
    let orId ← match hObj.get? "or_id" with
      | some v => pure (some (← jsonExactStr "history[].or_id" v))
      | none => pure none
    let constants ← match hObj.get? "constants" with
      | some v => pure (some (← jsonExactNat "history[].constants" v))
      | none => pure none
    hist := { event, ref, url, orId, constants } :: hist
  return { schemaVersion, status, ownerCheckpointUrl, caps, counters, history := hist.reverse }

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
  let budgetRel := "docs/studies/autonomous-budget.json"
  let indexRel := "docs/studies/README.md"
  unless trackedSet.contains budgetRel do
    throw (IO.userError s!"study-audit: missing required tracked file {budgetRel}")
  let budgetJson ← IO.ofExcept (Json.parse (← IO.FS.readFile (repoRoot / budgetRel)))
  let budget ← IO.ofExcept (parseAutonomousBudgetJson budgetJson)
  let mut studySlugs : Array String := #[]
  let mut seenStudySlugs : Std.HashSet String := {}
  let mut classBSlugs : Array String := #[]
  let mut seenClassBSlugs : Std.HashSet String := {}
  let mut classBFilesBySlug : Std.HashMap String (Array String) := {}
  for path in tracked do
    if path.startsWith "docs/studies/" then
      if path == budgetRel || path == indexRel then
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
  IO.ofExcept (checkStudiesAndBudgetPure budget band2Studies.reverse sortedClassB
    immutableCompletedBand2Pins legacySeeds.reverse immutableLegacySeedPins)

private def sampleCaps : BudgetCaps := {
  maxBand2Cycles := 2
  maxClassBPrs := 2
  maxClassBPrsPerOr := 1
  maxClassBConstantsPerPr := 2
  maxClassBConstantsTotal := 3
  maxPhase0BatchesPerOr := 6
  maxPhase0CpuHoursPerOr := 25
  maxBand2CoreHours := 160
  maxBand2WallHours := 14
  maxStackedUnreviewedPrs := 3
}

private def sampleCleanBudget : AutonomousBudget := {
  schemaVersion := 1
  status := .active
  ownerCheckpointUrl := "https://github.com/rbeauchamp/acorn/issues/606"
  caps := sampleCaps
  counters := { band2Cycles := 0, classBPrs := 0, classBConstants := 0, classBByOr := [] }
  history := []
}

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

private theorem selfCheck_studyAudit_primitives :
    isValidSlug "r2a2cap-or4-band2-diagnostic" = true ∧
    isValidSlug "BadSlug" = false ∧
    isValidSlug "../x" = false ∧
    isValidOrId "OR-4" = true ∧
    isValidOrId "OR-12" = true ∧
    isValidOrId "OR-0" = false ∧
    isValidOrId "or-4" = false ∧
    isValidGitHubUrl "https://github.com/rbeauchamp/acorn/issues/606" = true ∧
    isValidGitHubUrl "https://github.com/" = false ∧
    isValidGitHubUrl "http://github.com/rbeauchamp/acorn/issues/606" = false ∧
    isValidBand2Auth "pending" = true ∧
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
  decide

private theorem selfCheck_studyAudit_budget_and_orphan_lock :
    let okOnePre := checkStudiesAndBudgetPure sampleCleanBudget
      [sampleCompletedStudy "s0" "authorized_2026-12-10", samplePreRegStudy "s1" "pending"] [] [] [] []
    let twoPre := checkStudiesAndBudgetPure sampleCleanBudget
      [samplePreRegStudy "s1" "pending", samplePreRegStudy "s2" "pending"] [] [] [] []
    let completedPending := checkStudiesAndBudgetPure sampleCleanBudget
      [sampleCompletedStudy "s0" "pending"] [] [] [] []
    let completedDelegated := checkStudiesAndBudgetPure sampleCleanBudget
      [sampleCompletedStudy "s0" "delegated_overnight_2026-12-11"] [] [] [] []
    let standingOkBudget : AutonomousBudget := {
      sampleCleanBudget with
      counters := { band2Cycles := 1, classBPrs := 1, classBConstants := 2, classBByOr := [("OR-4", 1)] }
      history := [
        { event := .band2PreRegistration, ref := "s1", url := "https://github.com/rbeauchamp/acorn/pull/610", orId := none, constants := none },
        { event := .classBPromotion, ref := "or4-fix", url := "https://github.com/rbeauchamp/acorn/pull/611", orId := some "OR-4", constants := some 2 }
      ]
    }
    let overCapBudget : AutonomousBudget := {
      sampleCleanBudget with
      counters := { band2Cycles := 3, classBPrs := 0, classBConstants := 0, classBByOr := [] }
    }
    let frozenWithPrior : AutonomousBudget := {
      standingOkBudget with
      status := .frozen
      history := standingOkBudget.history ++ [
        { event := .freeze, ref := "breach-1", url := "https://github.com/rbeauchamp/acorn/issues/620", orId := none, constants := none }
      ]
    }
    let frozenPostAlloc : AutonomousBudget := {
      frozenWithPrior with
      counters := { band2Cycles := 2, classBPrs := 1, classBConstants := 2, classBByOr := [("OR-4", 1)] }
      history := frozenWithPrior.history ++ [
        { event := .band2PreRegistration, ref := "s2", url := "https://github.com/rbeauchamp/acorn/pull/621", orId := none, constants := none }
      ]
    }
    let frozenPostAllocRefreeze : AutonomousBudget := {
      frozenPostAlloc with
      history := frozenPostAlloc.history ++ [
        { event := .freeze, ref := "breach-2", url := "https://github.com/rbeauchamp/acorn/issues/622", orId := none, constants := none }
      ]
    }
    let unfreezeWithoutReset : AutonomousBudget := {
      frozenWithPrior with
      status := .active
    }
    let resetAfterFreeze : AutonomousBudget := {
      sampleCleanBudget with
      history := frozenWithPrior.history ++ [
        { event := .ownerCheckpointReset, ref := "owner-reset-1", url := "https://github.com/rbeauchamp/acorn/issues/625", orId := none, constants := none }
      ]
    }
    let frozenUnrecordedClassB := checkStudiesAndBudgetPure
      { sampleCleanBudget with
        status := .frozen
        history := [{ event := .freeze, ref := "breach-0", url := "https://github.com/rbeauchamp/acorn/issues/620", orId := none, constants := none }] }
      [] ["sneaky-class-b"] [] [] []
    okOnePre.isOk = true ∧
    twoPre.isOk = false ∧
    completedPending.isOk = false ∧
    completedDelegated.isOk = true ∧
    (checkStudiesAndBudgetPure standingOkBudget
      [samplePreRegStudy "s1" "standing_refereed_adr0011"] ["or4-fix"] [] [] []).isOk = true ∧
    (checkStudiesAndBudgetPure sampleCleanBudget
      [samplePreRegStudy "s1" "standing_refereed_adr0011"] [] [] [] []).isOk = false ∧
    (checkStudiesAndBudgetPure overCapBudget [] [] [] [] []).isOk = false ∧
    (checkStudiesAndBudgetPure frozenWithPrior
      [samplePreRegStudy "s1" "standing_refereed_adr0011"] ["or4-fix"] [] [] []).isOk = true ∧
    (checkStudiesAndBudgetPure frozenPostAlloc
      [sampleCompletedStudy "s1" "standing_refereed_adr0011",
        samplePreRegStudy "s2" "standing_refereed_adr0011"] ["or4-fix"] [] [] []).isOk = false ∧
    (checkStudiesAndBudgetPure frozenPostAllocRefreeze
      [sampleCompletedStudy "s1" "standing_refereed_adr0011",
        samplePreRegStudy "s2" "standing_refereed_adr0011"] ["or4-fix"] [] [] []).isOk = false ∧
    (checkStudiesAndBudgetPure unfreezeWithoutReset
      [samplePreRegStudy "s1" "standing_refereed_adr0011"] ["or4-fix"] [] [] []).isOk = false ∧
    (checkStudiesAndBudgetPure resetAfterFreeze
      [sampleCompletedStudy "s1" "standing_refereed_adr0011"] ["or4-fix"] [] [] []).isOk = true ∧
    frozenUnrecordedClassB.isOk = false := by
  decide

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
    (checkStudiesAndBudgetPure sampleCleanBudget [baseStudy] [] [band2Pin] [legacyOk] [legacyPin]).isOk = true ∧
    (checkStudiesAndBudgetPure sampleCleanBudget
      [{ baseStudy with rawManifestSha256 := some badSha }] [] [band2Pin] [legacyOk] [legacyPin]).isOk = false ∧
    (checkStudiesAndBudgetPure sampleCleanBudget
      [{ baseStudy with protocolRevision := 2 }] [] [band2Pin] [legacyOk] [legacyPin]).isOk = false ∧
    (checkStudiesAndBudgetPure sampleCleanBudget
      [{ baseStudy with seedCount := 1 }] [] [band2Pin] [legacyOk] [legacyPin]).isOk = false ∧
    (checkStudiesAndBudgetPure sampleCleanBudget
      [{ baseStudy with seedsSha256 := badSha }] [] [band2Pin] [legacyOk] [legacyPin]).isOk = false ∧
    (checkStudiesAndBudgetPure sampleCleanBudget
      [baseStudy] [] [band2Pin] [] [legacyPin]).isOk = false ∧
    (checkStudiesAndBudgetPure sampleCleanBudget
      [baseStudy] [] [band2Pin] [{ legacyOk with seedCount := 19 }] [legacyPin]).isOk = false ∧
    (checkStudiesAndBudgetPure sampleCleanBudget
      [baseStudy] [] [band2Pin] [{ legacyOk with seedsSha256 := badSha }] [legacyPin]).isOk = false := by
  decide

end AcornStudyAudit
