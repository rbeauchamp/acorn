module

public import AcornTools.Corpus.Studies

namespace AcornStudyAudit

public def sampleCommit : String := "692dd2aa4084062199c637b54edb64b71843e839"

public def sampleSha : String := "f9536964d760158947531bde7e93dcb156aac7d747a79c571987130f12c1deb5"

public def sampleSeedsSha : String := "199a7482f123e4989a64ea1ef169f4386f9c1bc09bddea7fda89ef626336fda6"

public def samplePreRegStudy (slug auth : String) : Band2StudyRecord := {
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

public def sampleCompletedStudy (slug auth : String) : Band2StudyRecord := {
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

public theorem selfCheck_studyAudit_charConstants :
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

public theorem selfCheck_studyAudit_primitives :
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

public theorem selfCheck_studyAudit_orphan_and_auth :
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
  rfl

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

public theorem selfCheck_studyAudit_historical_seed_pins :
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
