module

public import AcornTools.Corpus.Studies

namespace AcornStudyAudit

public def sampleCommit : String := "692dd2aa4084062199c637b54edb64b71843e839"

public def sampleSha : String := "f9536964d760158947531bde7e93dcb156aac7d747a79c571987130f12c1deb5"

public def sampleBadSha : String := "0000000000000000000000000000000000000000000000000000000000000000"

public def sampleSeedsSha : String := "199a7482f123e4989a64ea1ef169f4386f9c1bc09bddea7fda89ef626336fda6"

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

private theorem sampleBadSha_toList : sampleBadSha.toList = List.replicate 64 '0' :=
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

private theorem sampleSha_isLowerHexLen : isLowerHexLen 64 sampleSha = true := by
  unfold isLowerHexLen
  rw [sampleSha_toList]
  decide +kernel

private theorem sampleBadSha_isLowerHexLen : isLowerHexLen 64 sampleBadSha = true := by
  unfold isLowerHexLen
  rw [sampleBadSha_toList]
  decide +kernel

public def sampleAuthDate : IsoDate :=
  ⟨"2026-12-10", by
    have h : ("2026-12-10").toList = ['2', '0', '2', '6', '-', '1', '2', '-', '1', '0'] :=
      String.toList_ofList
    rw [h]
    decide +kernel⟩

public def sampleDelegatedDate : IsoDate :=
  ⟨"2026-12-11", by
    have h : ("2026-12-11").toList = ['2', '0', '2', '6', '-', '1', '2', '-', '1', '1'] :=
      String.toList_ofList
    rw [h]
    decide +kernel⟩

public def sampleShaDigest : Sha256Digest :=
  ⟨sampleSha, sampleSha_isLowerHexLen⟩

public def sampleBadShaDigest : Sha256Digest :=
  ⟨sampleBadSha, sampleBadSha_isLowerHexLen⟩

public def samplePreRegStudy (slug : String) (auth : Band2Auth) : Band2StudyRecord := {
  studyId := slug
  protocolRevision := 1
  seedCount := 20
  lifecycle := .preRegistered auth
  evaluatedCommit := sampleCommit
  acceptanceStanding := "none"
  stage2IsolationOk := true
  seedsSha256 := sampleSeedsSha
}

public def sampleCompletedStudy (slug : String) (auth : CompletedBand2Auth)
    (rawSha : Sha256Digest := sampleShaDigest) : Band2StudyRecord := {
  studyId := slug
  protocolRevision := 1
  seedCount := 20
  lifecycle := .completed auth rawSha
  evaluatedCommit := sampleCommit
  acceptanceStanding := "none"
  stage2IsolationOk := true
  seedsSha256 := sampleSeedsSha
}

private theorem list_isPrefixOf_append (l1 l2 : List Char) :
    l1.isPrefixOf (l1 ++ l2) = true := by
  induction l1 with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.cons_append, List.isPrefixOf_cons_cons, beq_self_eq_true, Bool.true_and]
    exact ih

private theorem list_beq_false_of_headChar_ne {a b : List Char} (hne : a.head? ≠ b.head?) :
    (a == b) = false := by
  apply beq_false_of_ne
  intro h
  apply hne
  rw [h]

private theorem parseIsoDateChars_of_isoDate (d : IsoDate) :
    parseIsoDateChars d.raw.toList = some d := by
  unfold parseIsoDateChars
  simp only [d.valid, ↓reduceDIte]
  cases d with
  | mk raw valid =>
    congr 1
    simp only [IsoDate.mk.injEq]
    exact String.ofList_toList

private theorem parseBand2Auth_pending : parseBand2Auth "pending" = some .pending := by
  have h : ("pending").toList = pendingAuthChars := String.toList_ofList
  unfold parseBand2Auth
  rw [h]
  rfl

private theorem parseBand2Auth_refereed : parseBand2Auth "refereed" = some (.authorized .refereed) := by
  have h : ("refereed").toList = refereedAuthChars := String.toList_ofList
  unfold parseBand2Auth
  rw [h]
  rfl

private theorem parseBand2Auth_standing11 :
    parseBand2Auth "standing_refereed_adr0011" = some (.authorized .standingRefereedAdr0011) := by
  have h : ("standing_refereed_adr0011").toList = standingRefereedAdr0011Chars := String.toList_ofList
  unfold parseBand2Auth
  rw [h]
  rfl

private theorem parseBand2Auth_2026_12_10 :
    parseBand2Auth "authorized_2026-12-10" = some (.authorized (.authorizedDate sampleAuthDate)) := by
  have h : ("authorized_2026-12-10").toList =
      authorizedPrefixChars ++ ['2', '0', '2', '6', '-', '1', '2', '-', '1', '0'] :=
    String.toList_ofList
  unfold parseBand2Auth
  rw [h]
  rfl

private theorem parseBand2Auth_delegated :
    parseBand2Auth "delegated_overnight_2026-12-11" =
      some (.authorized (.delegatedOvernightDate sampleDelegatedDate)) := by
  have h : ("delegated_overnight_2026-12-11").toList =
      delegatedOvernightPrefixChars ++ ['2', '0', '2', '6', '-', '1', '2', '-', '1', '1'] :=
    String.toList_ofList
  unfold parseBand2Auth
  rw [h]
  rfl

public theorem parseCompletedBand2Auth_roundtrip (a : CompletedBand2Auth) :
    parseCompletedBand2Auth a.toString = some a := by
  cases a with
  | refereed =>
    unfold parseCompletedBand2Auth CompletedBand2Auth.toString
    change (parseBand2Auth "refereed").bind Band2Auth.asCompleted? = some .refereed
    rw [parseBand2Auth_refereed]
    rfl
  | standingRefereedAdr0011 =>
    unfold parseCompletedBand2Auth CompletedBand2Auth.toString
    change (parseBand2Auth "standing_refereed_adr0011").bind Band2Auth.asCompleted? =
      some .standingRefereedAdr0011
    rw [parseBand2Auth_standing11]
    rfl
  | authorizedDate d =>
    unfold parseCompletedBand2Auth parseBand2Auth CompletedBand2Auth.toString
    rw [String.toList_append, String.toList_ofList]
    unfold parseBand2AuthChars
    have hNePend : (authorizedPrefixChars ++ d.raw.toList == pendingAuthChars) = false :=
      list_beq_false_of_headChar_ne (by simp [authorizedPrefixChars, pendingAuthChars])
    have hNeRef : (authorizedPrefixChars ++ d.raw.toList == refereedAuthChars) = false :=
      list_beq_false_of_headChar_ne (by simp [authorizedPrefixChars, refereedAuthChars])
    have hNe11 : (authorizedPrefixChars ++ d.raw.toList == standingRefereedAdr0011Chars) = false :=
      list_beq_false_of_headChar_ne (by simp [authorizedPrefixChars, standingRefereedAdr0011Chars])
    have hPfx : authorizedPrefixChars.isPrefixOf (authorizedPrefixChars ++ d.raw.toList) = true :=
      list_isPrefixOf_append authorizedPrefixChars d.raw.toList
    rw [hNePend, hNeRef, hNe11, hPfx]
    simp only [Bool.false_eq_true, ↓reduceIte, List.drop_left, parseIsoDateChars_of_isoDate]
    rfl
  | delegatedOvernightDate d =>
    unfold parseCompletedBand2Auth parseBand2Auth CompletedBand2Auth.toString
    rw [String.toList_append, String.toList_ofList]
    unfold parseBand2AuthChars
    have hNePend : (delegatedOvernightPrefixChars ++ d.raw.toList == pendingAuthChars) = false :=
      list_beq_false_of_headChar_ne (by simp [delegatedOvernightPrefixChars, pendingAuthChars])
    have hNeRef : (delegatedOvernightPrefixChars ++ d.raw.toList == refereedAuthChars) = false :=
      list_beq_false_of_headChar_ne (by simp [delegatedOvernightPrefixChars, refereedAuthChars])
    have hNe11 :
        (delegatedOvernightPrefixChars ++ d.raw.toList == standingRefereedAdr0011Chars) = false :=
      list_beq_false_of_headChar_ne (by simp [delegatedOvernightPrefixChars, standingRefereedAdr0011Chars])
    have hNotAuth :
        authorizedPrefixChars.isPrefixOf (delegatedOvernightPrefixChars ++ d.raw.toList) = false := by
      simp [authorizedPrefixChars, delegatedOvernightPrefixChars, List.isPrefixOf_cons_cons]
    have hPfx :
        delegatedOvernightPrefixChars.isPrefixOf (delegatedOvernightPrefixChars ++ d.raw.toList) = true :=
      list_isPrefixOf_append delegatedOvernightPrefixChars d.raw.toList
    rw [hNePend, hNeRef, hNe11, hNotAuth, hPfx]
    simp only [Bool.false_eq_true, ↓reduceIte, List.drop_left, parseIsoDateChars_of_isoDate]
    rfl

public theorem parseBand2Auth_roundtrip (a : Band2Auth) :
    parseBand2Auth a.toString = some a := by
  cases a with
  | pending =>
    unfold Band2Auth.toString
    exact parseBand2Auth_pending
  | authorized ca =>
    have h := parseCompletedBand2Auth_roundtrip ca
    unfold parseCompletedBand2Auth at h
    unfold Band2Auth.toString
    cases hP : parseBand2Auth ca.toString with
    | none =>
      rw [hP] at h
      exact nomatch h
    | some parsed =>
      rw [hP] at h
      cases parsed with
      | pending => exact nomatch h
      | authorized ca' =>
        simp only [Option.bind_some, Band2Auth.asCompleted?, Option.some.injEq] at h
        rw [h]

public theorem decodeBand2Lifecycle_invalid_auth_err
    (context slug : String) (status : StudyStatus) (auth : String)
    (art? : Option RawCompletedArtifacts)
    (hInvalid : parseBand2Auth auth = none) :
    (decodeBand2Lifecycle context slug status auth art?).isOk = false := by
  unfold decodeBand2Lifecycle
  rw [hInvalid]
  rfl

public theorem decodeBand2Lifecycle_completed_pending_err
    (context slug : String) (art? : Option RawCompletedArtifacts) :
    (decodeBand2Lifecycle context slug .completed "pending" art?).isOk = false := by
  unfold decodeBand2Lifecycle
  rw [parseBand2Auth_pending]
  rfl

public theorem decodeBand2Lifecycle_preRegistered_rejects_artifacts
    (context slug auth : String) (art : RawCompletedArtifacts) :
    (decodeBand2Lifecycle context slug .preRegistered auth (some art)).isOk = false := by
  unfold decodeBand2Lifecycle
  cases parseBand2Auth auth with
  | none => rfl
  | some _ => rfl

public theorem decodeBand2Lifecycle_completed_requires_artifacts
    (context slug auth : String) :
    (decodeBand2Lifecycle context slug .completed auth none).isOk = false := by
  unfold decodeBand2Lifecycle
  cases parseBand2Auth auth with
  | none => rfl
  | some a =>
    cases a with
    | pending => rfl
    | authorized _ => rfl

public theorem decodeBand2Lifecycle_completed_requires_tracked_results
    (context slug auth : String) (art : RawCompletedArtifacts)
    (hUntracked : art.resultsTracked = false) :
    (decodeBand2Lifecycle context slug .completed auth (some art)).isOk = false := by
  unfold decodeBand2Lifecycle
  cases parseBand2Auth auth with
  | none => rfl
  | some a =>
    cases a with
    | pending => rfl
    | authorized _ =>
      simp only [hUntracked, Bool.not_false, Bool.or_true, ↓reduceIte]
      rfl

public theorem decodeBand2Lifecycle_completed_requires_tracked_rawManifest
    (context slug auth : String) (art : RawCompletedArtifacts)
    (hUntracked : art.rawManifestTracked = false) :
    (decodeBand2Lifecycle context slug .completed auth (some art)).isOk = false := by
  unfold decodeBand2Lifecycle
  cases parseBand2Auth auth with
  | none => rfl
  | some a =>
    cases a with
    | pending => rfl
    | authorized _ =>
      by_cases hRes : (art.resultsFile != studyResultsRelPath slug || !art.resultsTracked) = true
      · simp only [hRes, ↓reduceIte]; rfl
      · simp only [hRes, hUntracked, Bool.not_false, Bool.or_true, Bool.false_eq_true, ↓reduceIte]; rfl

public theorem decodeBand2Lifecycle_completed_requires_valid_rawManifest
    (context slug auth : String) (art : RawCompletedArtifacts) (msg : String)
    (hBad : validateRawManifestContent (studyRawManifestRelPath slug) art.rawManifestContent = .error msg) :
    (decodeBand2Lifecycle context slug .completed auth (some art)).isOk = false := by
  unfold decodeBand2Lifecycle
  cases parseBand2Auth auth with
  | none => rfl
  | some a =>
    cases a with
    | pending => rfl
    | authorized _ =>
      by_cases hRes : (art.resultsFile != studyResultsRelPath slug || !art.resultsTracked) = true
      · simp only [hRes, ↓reduceIte]; rfl
      · simp only [hRes, Bool.false_eq_true, ↓reduceIte]
        by_cases hRaw :
            (art.rawManifestFile != studyRawManifestRelPath slug || !art.rawManifestTracked) = true
        · simp only [hRaw, ↓reduceIte]; rfl
        · simp only [hRaw, hBad, Bool.false_eq_true, ↓reduceIte]; rfl

public theorem decodeBand2Lifecycle_completed_requires_sha256
    (context slug auth : String) (art : RawCompletedArtifacts)
    (hBadSha : isLowerHexLen 64 art.rawManifestSha256 = false) :
    (decodeBand2Lifecycle context slug .completed auth (some art)).isOk = false := by
  unfold decodeBand2Lifecycle
  cases parseBand2Auth auth with
  | none => rfl
  | some a =>
    cases a with
    | pending => rfl
    | authorized _ =>
      by_cases hRes : (art.resultsFile != studyResultsRelPath slug || !art.resultsTracked) = true
      · simp only [hRes, ↓reduceIte]; rfl
      · simp only [hRes, Bool.false_eq_true, ↓reduceIte]
        by_cases hRaw :
            (art.rawManifestFile != studyRawManifestRelPath slug || !art.rawManifestTracked) = true
        · simp only [hRaw, ↓reduceIte]; rfl
        · simp only [hRaw, Bool.false_eq_true, ↓reduceIte]
          cases validateRawManifestContent (studyRawManifestRelPath slug) art.rawManifestContent with
          | error _ => rfl
          | ok _ =>
            unfold parseSha256Digest
            simp only [hBadSha, Bool.false_eq_true, ↓reduceDIte]
            rfl

public theorem decodeBand2Lifecycle_completed_sound
    (context slug auth : String) (art? : Option RawCompletedArtifacts) (lc : Band2Lifecycle)
    (hOk : decodeBand2Lifecycle context slug .completed auth art? = .ok lc) :
    ∃ ca digest art,
      lc = .completed ca digest ∧
      parseCompletedBand2Auth auth = some ca ∧
      art? = some art ∧
      art.resultsFile = studyResultsRelPath slug ∧
      art.resultsTracked = true ∧
      art.rawManifestFile = studyRawManifestRelPath slug ∧
      art.rawManifestTracked = true ∧
      validateRawManifestContent (studyRawManifestRelPath slug) art.rawManifestContent = .ok () ∧
      art.rawManifestSha256 = digest.raw := by
  unfold decodeBand2Lifecycle at hOk
  cases hAuth : parseBand2Auth auth with
  | none =>
    rw [hAuth] at hOk
    exact nomatch hOk
  | some a =>
    rw [hAuth] at hOk
    cases a with
    | pending => exact nomatch hOk
    | authorized ca =>
      cases art? with
      | none => exact nomatch hOk
      | some art =>
        by_cases hRes : (art.resultsFile != studyResultsRelPath slug || !art.resultsTracked) = true
        · simp only [hRes, ↓reduceIte] at hOk
          exact nomatch hOk
        · simp only [hRes, Bool.false_eq_true, ↓reduceIte] at hOk
          by_cases hRaw :
              (art.rawManifestFile != studyRawManifestRelPath slug || !art.rawManifestTracked) = true
          · simp only [hRaw, ↓reduceIte] at hOk
            exact nomatch hOk
          · simp only [hRaw, Bool.false_eq_true, ↓reduceIte] at hOk
            cases hVal : validateRawManifestContent (studyRawManifestRelPath slug) art.rawManifestContent with
            | error _ =>
              rw [hVal] at hOk
              exact nomatch hOk
            | ok _ =>
              rw [hVal] at hOk
              cases hDig : parseSha256Digest art.rawManifestSha256 with
              | none =>
                rw [hDig] at hOk
                exact nomatch hOk
              | some digest =>
                rw [hDig] at hOk
                cases hOk
                have hResParts :
                    art.resultsFile = studyResultsRelPath slug ∧ art.resultsTracked = true := by
                  cases hRf : (art.resultsFile != studyResultsRelPath slug) <;>
                    cases hRt : art.resultsTracked <;>
                    simp only [hRf, hRt, Bool.not_false, Bool.not_true, Bool.or_true,
                      Bool.or_false, Bool.false_eq_true, not_true_eq_false] at hRes
                  exact ⟨of_decide_eq_true (by simpa [bne] using hRf), rfl⟩
                have hRawParts :
                    art.rawManifestFile = studyRawManifestRelPath slug ∧ art.rawManifestTracked = true := by
                  cases hMf : (art.rawManifestFile != studyRawManifestRelPath slug) <;>
                    cases hMt : art.rawManifestTracked <;>
                    simp only [hMf, hMt, Bool.not_false, Bool.not_true, Bool.or_true,
                      Bool.or_false, Bool.false_eq_true, not_true_eq_false] at hRaw
                  exact ⟨of_decide_eq_true (by simpa [bne] using hMf), rfl⟩
                have hShaEq : art.rawManifestSha256 = digest.raw := by
                  unfold parseSha256Digest at hDig
                  split at hDig
                  · cases hDig; rfl
                  · exact nomatch hDig
                refine ⟨ca, digest, art, rfl, ?_, rfl, hResParts.1, hResParts.2,
                  hRawParts.1, hRawParts.2, hVal, hShaEq⟩
                unfold parseCompletedBand2Auth
                rw [hAuth]
                rfl

private theorem ne_of_headChar_ne {a b : String} {la lb : List Char}
    (ha : a.toList = la) (hb : b.toList = lb) (hne : la.head? ≠ lb.head?) : a ≠ b := by
  intro heq
  apply hne
  rw [← ha, ← hb, heq]

public theorem selfCheck_studyAudit_primitives :
    isValidSlug "r2a2cap-or4-band2-diagnostic" = true ∧
    isValidSlug "BadSlug" = false ∧
    isValidSlug "../x" = false ∧
    parseBand2Auth "pending" = some .pending ∧
    parseBand2Auth "refereed" = some (.authorized .refereed) ∧
    parseBand2Auth "standing_refereed_adr0011" = some (.authorized .standingRefereedAdr0011) ∧
    parseBand2Auth "authorized_2026-12-10" = some (.authorized (.authorizedDate sampleAuthDate)) ∧
    parseBand2Auth "delegated_overnight_2026-12-11" =
      some (.authorized (.delegatedOvernightDate sampleDelegatedDate)) ∧
    parseCompletedBand2Auth "pending" = none ∧
    parseCompletedBand2Auth "refereed" = some .refereed ∧
    parseCompletedBand2Auth "standing_refereed_adr0011" = some .standingRefereedAdr0011 ∧
    parseCompletedBand2Auth "authorized_2026-12-10" = some (.authorizedDate sampleAuthDate) ∧
    parseCompletedBand2Auth "delegated_overnight_2026-12-11" =
      some (.delegatedOvernightDate sampleDelegatedDate) ∧
    parseBand2Auth "authorized_2026-12" = none ∧
    parseBand2Auth "delegated_overnight_2026-12" = none ∧
    parseBand2Auth "self_approved" = none ∧
    parseStudyStatus "m" "pre_registered" = .ok .preRegistered ∧
    parseStudyStatus "m" "completed" = .ok .completed ∧
    (parseStudyStatus "m" "draft").isOk = false ∧
    parseSha256Digest sampleSha = some sampleShaDigest ∧
    parseSha256Digest "not-a-sha" = none ∧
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
  have hNotShaShort :
      ("not-a-sha").toList = ['n', 'o', 't', '-', 'a', '-', 's', 'h', 'a'] :=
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
    parseBand2Auth_pending, parseBand2Auth_refereed, parseBand2Auth_standing11,
    parseBand2Auth_2026_12_10, parseBand2Auth_delegated,
    by unfold parseCompletedBand2Auth; rw [parseBand2Auth_pending]; rfl,
    by unfold parseCompletedBand2Auth; rw [parseBand2Auth_refereed]; rfl,
    by unfold parseCompletedBand2Auth; rw [parseBand2Auth_standing11]; rfl,
    by unfold parseCompletedBand2Auth; rw [parseBand2Auth_2026_12_10]; rfl,
    by unfold parseCompletedBand2Auth; rw [parseBand2Auth_delegated]; rfl,
    by unfold parseBand2Auth; rw [hAuthBad]; rfl,
    by unfold parseBand2Auth; rw [hDelBad]; rfl,
    by unfold parseBand2Auth; rw [hSelfApp]; rfl,
    by unfold parseStudyStatus; simp only [beq_self_eq_true, ↓reduceIte],
    by
      unfold parseStudyStatus
      have hNe : ("completed" == "pre_registered") = false := by decide +kernel
      simp only [hNe, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte],
    by decide +kernel,
    by unfold parseSha256Digest; simp only [sampleSha_isLowerHexLen, ↓reduceDIte]; rfl,
    by
      unfold parseSha256Digest
      have hF : isLowerHexLen 64 "not-a-sha" = false := by
        unfold isLowerHexLen; rw [hNotShaShort]; decide +kernel
      simp only [hF, Bool.false_eq_true, ↓reduceDIte],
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
    (hIso : s.stage2IsolationOk = true) :
    checkStudiesPure.checkBand2List (s :: rest) = checkStudiesPure.checkBand2List rest := by
  conv => lhs; unfold checkStudiesPure.checkBand2List
  simp only [hSlug, hRev, hCommit, hStand, hIso, Bool.not_true, Bool.false_eq_true, ↓reduceIte]

private theorem checkStudiesPure_singleton_completed_ok (s : Band2StudyRecord)
    (auth : CompletedBand2Auth) (rawSha : Sha256Digest)
    (hSlug : isValidSlug s.studyId = true)
    (hRev : (s.protocolRevision == 0) = false)
    (hCommit : isLowerHexLen 40 s.evaluatedCommit = true)
    (hStand : (s.acceptanceStanding != "none") = false)
    (hLifecycle : s.lifecycle = .completed auth rawSha)
    (hIso : s.stage2IsolationOk = true) :
    (checkStudiesPure [s] [] [] [] []).isOk = true := by
  have hB : checkStudiesPure.checkBand2List [s] = .ok () := by
    rw [checkBand2List_cons_ok s [] hSlug hRev hCommit hStand hIso]
    rfl
  unfold checkStudiesPure
  simp only [hasDuplicateString, List.map_cons, List.map_nil, List.contains_nil, Bool.false_or,
    Bool.false_eq_true, ↓reduceIte, hB, List.filter_cons, List.filter_nil, hLifecycle,
    Band2Lifecycle.isPreRegistered, List.length_nil, gt_iff_lt, Nat.not_lt_zero,
    checkStudiesPure.checkPins, checkStudiesPure.checkLegacyPins]
  rfl

private theorem checkStudiesPure_two_preReg_err (s1 s2 : Band2StudyRecord)
    (a1 a2 : Band2Auth)
    (h1 : s1.lifecycle = .preRegistered a1) (h2 : s2.lifecycle = .preRegistered a2)
    (classB : List String) (pins : List CompletedBand2Pin)
    (legacy : List LegacySeedRecord) (legacyPins : List LegacySeedPin) :
    (checkStudiesPure [s1, s2] classB pins legacy legacyPins).isOk = false := by
  unfold checkStudiesPure
  by_cases hDup1 : hasDuplicateString (List.map (fun x => x.studyId) [s1, s2]) = true
  · simp only [hDup1, ↓reduceIte]; rfl
  · simp only [hDup1, Bool.false_eq_true, ↓reduceIte]
    by_cases hDup2 : hasDuplicateString classB = true
    · simp only [hDup2, ↓reduceIte]; rfl
    · simp only [hDup2, Bool.false_eq_true, ↓reduceIte]
      cases checkStudiesPure.checkBand2List [s1, s2] with
      | error _ => rfl
      | ok _ =>
        have hTwo : (2 : Nat) > 1 := by decide
        simp only [List.filter_cons, List.filter_nil, h1, h2, Band2Lifecycle.isPreRegistered,
          ↓reduceIte, List.length_cons, List.length_nil, hTwo]
        rfl

private theorem checkStudiesPure_dup_classB_err (studies : List Band2StudyRecord) (slug : String)
    (pins : List CompletedBand2Pin)
    (legacy : List LegacySeedRecord) (legacyPins : List LegacySeedPin) :
    (checkStudiesPure studies [slug, slug] pins legacy legacyPins).isOk = false := by
  unfold checkStudiesPure
  by_cases hDup1 : hasDuplicateString (studies.map (·.studyId)) = true
  · simp only [hDup1, ↓reduceIte]; rfl
  · simp only [hDup1, Bool.false_eq_true, ↓reduceIte, hasDuplicateString, List.contains_cons,
      beq_self_eq_true, Bool.true_or]
    rfl

public theorem decodeBand2Lifecycle_completed_ok
    (context slug : String) (auth : CompletedBand2Auth)
    (art : RawCompletedArtifacts) (digest : Sha256Digest)
    (hResFile : art.resultsFile = studyResultsRelPath slug)
    (hResTracked : art.resultsTracked = true)
    (hRawFile : art.rawManifestFile = studyRawManifestRelPath slug)
    (hRawTracked : art.rawManifestTracked = true)
    (hValid : validateRawManifestContent (studyRawManifestRelPath slug) art.rawManifestContent = .ok ())
    (hSha : art.rawManifestSha256 = digest.raw) :
    decodeBand2Lifecycle context slug .completed auth.toString (some art) =
      .ok (.completed auth digest) := by
  have hAuth : parseBand2Auth auth.toString = some (.authorized auth) :=
    parseBand2Auth_roundtrip (.authorized auth)
  unfold decodeBand2Lifecycle
  rw [hAuth]
  dsimp only
  rw [hResFile, hResTracked, hRawFile, hRawTracked, hValid, hSha]
  simp only [bne_self_eq_false, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
    parseSha256Digest, digest.valid, ↓reduceDIte]

public theorem decodeBand2Lifecycle_preRegistered_ok
    (context slug : String) (auth : Band2Auth) :
    decodeBand2Lifecycle context slug .preRegistered auth.toString none =
      .ok (.preRegistered auth) := by
  unfold decodeBand2Lifecycle
  rw [parseBand2Auth_roundtrip auth]

public theorem selfCheck_studyAudit_orphan_and_auth :
    let okOnePre := checkStudiesPure
      [sampleCompletedStudy "s0" (.authorizedDate sampleAuthDate),
       samplePreRegStudy "s1" (.authorized .refereed)]
      ["or4-fix"] [] [] []
    let twoPre := checkStudiesPure
      [samplePreRegStudy "s1" .pending, samplePreRegStudy "s2" (.authorized .refereed)] [] [] [] []
    let completedRefereed := checkStudiesPure
      [sampleCompletedStudy "s0" .refereed] [] [] [] []
    let completedStanding11 := checkStudiesPure
      [sampleCompletedStudy "s0" .standingRefereedAdr0011] [] [] [] []
    let completedDelegated := checkStudiesPure
      [sampleCompletedStudy "s0" (.delegatedOvernightDate sampleDelegatedDate)] [] [] [] []
    let dupClassB := checkStudiesPure [] ["or4-fix", "or4-fix"] [] [] []
    okOnePre.isOk = true ∧
    twoPre.isOk = false ∧
    completedRefereed.isOk = true ∧
    completedStanding11.isOk = true ∧
    completedDelegated.isOk = true ∧
    dupClassB.isOk = false ∧
    (∀ a : Band2Auth, parseBand2Auth a.toString = some a) ∧
    (∀ a : CompletedBand2Auth, parseCompletedBand2Auth a.toString = some a) ∧
    (∀ ctx slug auth,
      decodeBand2Lifecycle ctx slug .preRegistered auth.toString none = .ok (.preRegistered auth)) ∧
    (∀ ctx slug auth art digest,
      art.resultsFile = studyResultsRelPath slug →
      art.resultsTracked = true →
      art.rawManifestFile = studyRawManifestRelPath slug →
      art.rawManifestTracked = true →
      validateRawManifestContent (studyRawManifestRelPath slug) art.rawManifestContent = .ok () →
      art.rawManifestSha256 = digest.raw →
      decodeBand2Lifecycle ctx slug .completed auth.toString (some art) =
        .ok (.completed auth digest)) ∧
    (∀ ctx slug status auth art?, parseBand2Auth auth = none →
      (decodeBand2Lifecycle ctx slug status auth art?).isOk = false) ∧
    (∀ ctx slug art?, (decodeBand2Lifecycle ctx slug .completed "pending" art?).isOk = false) ∧
    (∀ ctx slug auth art, (decodeBand2Lifecycle ctx slug .preRegistered auth (some art)).isOk = false) ∧
    (∀ ctx slug auth, (decodeBand2Lifecycle ctx slug .completed auth none).isOk = false) ∧
    (∀ ctx slug auth art, art.resultsTracked = false →
      (decodeBand2Lifecycle ctx slug .completed auth (some art)).isOk = false) ∧
    (∀ ctx slug auth art, art.rawManifestTracked = false →
      (decodeBand2Lifecycle ctx slug .completed auth (some art)).isOk = false) ∧
    (∀ ctx slug auth art msg,
      validateRawManifestContent (studyRawManifestRelPath slug) art.rawManifestContent = .error msg →
      (decodeBand2Lifecycle ctx slug .completed auth (some art)).isOk = false) ∧
    (∀ ctx slug auth art, isLowerHexLen 64 art.rawManifestSha256 = false →
      (decodeBand2Lifecycle ctx slug .completed auth (some art)).isOk = false) ∧
    (∀ ctx slug auth art? lc, decodeBand2Lifecycle ctx slug .completed auth art? = .ok lc →
      ∃ ca digest art,
        lc = .completed ca digest ∧
        parseCompletedBand2Auth auth = some ca ∧
        art? = some art ∧
        art.resultsFile = studyResultsRelPath slug ∧
        art.resultsTracked = true ∧
        art.rawManifestFile = studyRawManifestRelPath slug ∧
        art.rawManifestTracked = true ∧
        validateRawManifestContent (studyRawManifestRelPath slug) art.rawManifestContent = .ok () ∧
        art.rawManifestSha256 = digest.raw) := by
  dsimp only
  have hSlug0 : isValidSlug "s0" = true := by decide +kernel
  have hSlug1 : isValidSlug "s1" = true := by decide +kernel
  have hStand : ("none" != "none") = false := bne_self_eq_false "none"
  have hOkOnePre :
      (checkStudiesPure
        [sampleCompletedStudy "s0" (.authorizedDate sampleAuthDate),
         samplePreRegStudy "s1" (.authorized .refereed)]
        ["or4-fix"] [] [] []).isOk = true := by
    have hB : checkStudiesPure.checkBand2List
        [sampleCompletedStudy "s0" (.authorizedDate sampleAuthDate),
         samplePreRegStudy "s1" (.authorized .refereed)] = .ok () := by
      rw [checkBand2List_cons_ok (sampleCompletedStudy "s0" (.authorizedDate sampleAuthDate))
        [samplePreRegStudy "s1" (.authorized .refereed)] hSlug0 rfl sampleCommit_isLowerHexLen
        hStand rfl]
      rw [checkBand2List_cons_ok (samplePreRegStudy "s1" (.authorized .refereed)) [] hSlug1 rfl
        sampleCommit_isLowerHexLen hStand rfl]
      rfl
    unfold checkStudiesPure
    have hDup1 : hasDuplicateString ["s0", "s1"] = false := by decide +kernel
    have hDup2 : hasDuplicateString ["or4-fix"] = false := by decide +kernel
    rw [hB]
    simp only [List.map_cons, List.map_nil, sampleCompletedStudy, samplePreRegStudy, hDup1, hDup2,
      Bool.false_eq_true, ↓reduceIte, List.filter_cons, List.filter_nil,
      Band2Lifecycle.isPreRegistered, List.length_cons, List.length_nil,
      gt_iff_lt, Nat.lt_irrefl, checkStudiesPure.checkPins, checkStudiesPure.checkLegacyPins]
    rfl
  refine ⟨hOkOnePre,
    checkStudiesPure_two_preReg_err (samplePreRegStudy "s1" .pending)
      (samplePreRegStudy "s2" (.authorized .refereed)) .pending (.authorized .refereed)
      rfl rfl [] [] [] [],
    checkStudiesPure_singleton_completed_ok (sampleCompletedStudy "s0" .refereed)
      .refereed sampleShaDigest hSlug0 rfl sampleCommit_isLowerHexLen hStand rfl rfl,
    checkStudiesPure_singleton_completed_ok (sampleCompletedStudy "s0" .standingRefereedAdr0011)
      .standingRefereedAdr0011 sampleShaDigest hSlug0 rfl sampleCommit_isLowerHexLen hStand rfl rfl,
    checkStudiesPure_singleton_completed_ok
      (sampleCompletedStudy "s0" (.delegatedOvernightDate sampleDelegatedDate))
      (.delegatedOvernightDate sampleDelegatedDate) sampleShaDigest
      hSlug0 rfl sampleCommit_isLowerHexLen hStand rfl rfl,
    checkStudiesPure_dup_classB_err [] "or4-fix" [] [] [],
    parseBand2Auth_roundtrip,
    parseCompletedBand2Auth_roundtrip,
    decodeBand2Lifecycle_preRegistered_ok,
    decodeBand2Lifecycle_completed_ok,
    decodeBand2Lifecycle_invalid_auth_err,
    decodeBand2Lifecycle_completed_pending_err,
    decodeBand2Lifecycle_preRegistered_rejects_artifacts,
    decodeBand2Lifecycle_completed_requires_artifacts,
    decodeBand2Lifecycle_completed_requires_tracked_results,
    decodeBand2Lifecycle_completed_requires_tracked_rawManifest,
    decodeBand2Lifecycle_completed_requires_valid_rawManifest,
    decodeBand2Lifecycle_completed_requires_sha256,
    decodeBand2Lifecycle_completed_sound⟩

private theorem checkStudiesPure_singleton_pins_eval (s : Band2StudyRecord)
    (pin : CompletedBand2Pin) (legacy : List LegacySeedRecord) (lpin : LegacySeedPin)
    (hSlug : isValidSlug s.studyId = true)
    (hRev : (s.protocolRevision == 0) = false)
    (hCommit : isLowerHexLen 40 s.evaluatedCommit = true)
    (hStand : (s.acceptanceStanding != "none") = false)
    (hIso : s.stage2IsolationOk = true) :
    checkStudiesPure [s] [] [pin] legacy [lpin] =
      match checkStudiesPure.checkPins [s] [pin] with
      | .error msg => .error msg
      | .ok () => checkStudiesPure.checkLegacyPins legacy [lpin] := by
  have hB : checkStudiesPure.checkBand2List [s] = .ok () := by
    rw [checkBand2List_cons_ok s [] hSlug hRev hCommit hStand hIso]
    rfl
  unfold checkStudiesPure
  have hPreLen : (List.filter (fun x => x.lifecycle.isPreRegistered) [s]).length ≤ 1 := by
    cases h : s.lifecycle.isPreRegistered <;> simp [h]
  have hNotGt : ¬ (List.filter (fun x => x.lifecycle.isPreRegistered) [s]).length > 1 :=
    Nat.not_lt.mpr hPreLen
  simp only [hasDuplicateString, List.map_cons, List.map_nil, List.contains_nil, Bool.false_or,
    Bool.false_eq_true, ↓reduceIte, hB, hNotGt]
  rfl

private theorem checkPins_singleton_ok (s : Band2StudyRecord) (pin : CompletedBand2Pin)
    (auth : CompletedBand2Auth) (rawSha : Sha256Digest)
    (hId : s.studyId = pin.studyId) (hLifecycle : s.lifecycle = .completed auth rawSha)
    (hRev : s.protocolRevision = pin.protocolRevision) (hCnt : s.seedCount = pin.seedCount)
    (hCom : s.evaluatedCommit = pin.evaluatedCommit) (hSeeds : s.seedsSha256 = pin.seedsSha256)
    (hRaw : rawSha.raw = pin.rawManifestSha256) :
    checkStudiesPure.checkPins [s] [pin] = .ok () := by
  unfold checkStudiesPure.checkPins
  simp only [List.find?, hId, beq_self_eq_true, hLifecycle,
    hRev, hCnt, hCom, hSeeds, hRaw, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  rfl

private theorem checkPins_singleton_err_of_preReg (s : Band2StudyRecord) (pin : CompletedBand2Pin)
    (auth : Band2Auth)
    (hId : s.studyId = pin.studyId)
    (hLifecycle : s.lifecycle = .preRegistered auth) :
    (checkStudiesPure.checkPins [s] [pin]).isOk = false := by
  unfold checkStudiesPure.checkPins
  simp only [List.find?, hId, beq_self_eq_true, hLifecycle]
  rfl

private theorem checkPins_singleton_err_of_raw (s : Band2StudyRecord) (pin : CompletedBand2Pin)
    (auth : CompletedBand2Auth) (rawSha : Sha256Digest)
    (hId : s.studyId = pin.studyId)
    (hLifecycle : s.lifecycle = .completed auth rawSha)
    (hRaw : (rawSha.raw != pin.rawManifestSha256) = true) :
    (checkStudiesPure.checkPins [s] [pin]).isOk = false := by
  unfold checkStudiesPure.checkPins
  simp only [List.find?, hId, beq_self_eq_true, hLifecycle]
  by_cases h2 : (s.protocolRevision != pin.protocolRevision) = true
  · simp only [h2, ↓reduceIte]; rfl
  · simp only [h2, Bool.false_eq_true, ↓reduceIte]
    by_cases h3 : (s.seedCount != pin.seedCount) = true
    · simp only [h3, ↓reduceIte]; rfl
    · simp only [h3, Bool.false_eq_true, ↓reduceIte]
      by_cases h4 : (s.evaluatedCommit != pin.evaluatedCommit) = true
      · simp only [h4, ↓reduceIte]; rfl
      · simp only [h4, Bool.false_eq_true, ↓reduceIte]
        by_cases h5 : (s.seedsSha256 != pin.seedsSha256) = true
        · simp only [h5, ↓reduceIte]; rfl
        · simp only [h5, hRaw, Bool.false_eq_true, ↓reduceIte]; rfl

private theorem checkPins_singleton_err_of_rev (s : Band2StudyRecord) (pin : CompletedBand2Pin)
    (hId : s.studyId = pin.studyId)
    (hRev : (s.protocolRevision != pin.protocolRevision) = true) :
    (checkStudiesPure.checkPins [s] [pin]).isOk = false := by
  unfold checkStudiesPure.checkPins
  simp only [List.find?, hId, beq_self_eq_true]
  cases s.lifecycle with
  | preRegistered _ => rfl
  | completed _ _ =>
    simp only [hRev, ↓reduceIte]
    rfl

private theorem checkPins_singleton_err_of_cnt (s : Band2StudyRecord) (pin : CompletedBand2Pin)
    (hId : s.studyId = pin.studyId)
    (hCnt : (s.seedCount != pin.seedCount) = true) :
    (checkStudiesPure.checkPins [s] [pin]).isOk = false := by
  unfold checkStudiesPure.checkPins
  simp only [List.find?, hId, beq_self_eq_true]
  cases s.lifecycle with
  | preRegistered _ => rfl
  | completed _ _ =>
    by_cases h2 : (s.protocolRevision != pin.protocolRevision) = true
    · simp only [h2, ↓reduceIte]; rfl
    · simp only [h2, hCnt, Bool.false_eq_true, ↓reduceIte]; rfl

private theorem checkPins_singleton_err_of_seeds (s : Band2StudyRecord) (pin : CompletedBand2Pin)
    (hId : s.studyId = pin.studyId)
    (hSeeds : (s.seedsSha256 != pin.seedsSha256) = true) :
    (checkStudiesPure.checkPins [s] [pin]).isOk = false := by
  unfold checkStudiesPure.checkPins
  simp only [List.find?, hId, beq_self_eq_true]
  cases s.lifecycle with
  | preRegistered _ => rfl
  | completed _ _ =>
    by_cases h2 : (s.protocolRevision != pin.protocolRevision) = true
    · simp only [h2, ↓reduceIte]; rfl
    · simp only [h2, Bool.false_eq_true, ↓reduceIte]
      by_cases h3 : (s.seedCount != pin.seedCount) = true
      · simp only [h3, ↓reduceIte]; rfl
      · simp only [h3, Bool.false_eq_true, ↓reduceIte]
        by_cases h4 : (s.evaluatedCommit != pin.evaluatedCommit) = true
        · simp only [h4, ↓reduceIte]; rfl
        · simp only [h4, hSeeds, Bool.false_eq_true, ↓reduceIte]; rfl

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
  · simp only [h1, hSeeds, Bool.false_eq_true, ↓reduceIte]; rfl

private theorem checkStudiesPure_singleton_pins_err (s : Band2StudyRecord)
    (pin : CompletedBand2Pin) (legacy : List LegacySeedRecord) (lpin : LegacySeedPin)
    (hSlug : isValidSlug s.studyId = true)
    (hRev : (s.protocolRevision == 0) = false)
    (hCommit : isLowerHexLen 40 s.evaluatedCommit = true)
    (hStand : (s.acceptanceStanding != "none") = false)
    (hIso : s.stage2IsolationOk = true)
    (hPinErr : (checkStudiesPure.checkPins [s] [pin]).isOk = false) :
    (checkStudiesPure [s] [] [pin] legacy [lpin]).isOk = false := by
  rw [checkStudiesPure_singleton_pins_eval s pin legacy lpin hSlug hRev hCommit hStand hIso]
  cases h : checkStudiesPure.checkPins [s] [pin] with
  | error _ => rfl
  | ok _ =>
    rw [h] at hPinErr
    exact nomatch hPinErr

public theorem selfCheck_studyAudit_historical_seed_pins :
    let baseStudy := sampleCompletedStudy "s0" (.authorizedDate sampleAuthDate)
    let band2Pin : CompletedBand2Pin := {
      studyId := "s0"
      protocolRevision := 1
      seedCount := 20
      evaluatedCommit := sampleCommit
      seedsSha256 := sampleSeedsSha
      rawManifestSha256 := sampleSha
    }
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
      [{ baseStudy with lifecycle := .completed (.authorizedDate sampleAuthDate) sampleBadShaDigest }]
      [] [band2Pin] [legacyOk] [legacyPin]).isOk = false ∧
    (checkStudiesPure
      [{ baseStudy with lifecycle := .preRegistered (.authorized (.authorizedDate sampleAuthDate)) }]
      [] [band2Pin] [legacyOk] [legacyPin]).isOk = false ∧
    (checkStudiesPure
      [{ baseStudy with protocolRevision := 2 }] [] [band2Pin] [legacyOk] [legacyPin]).isOk = false ∧
    (checkStudiesPure
      [{ baseStudy with seedCount := 1 }] [] [band2Pin] [legacyOk] [legacyPin]).isOk = false ∧
    (checkStudiesPure
      [{ baseStudy with seedsSha256 := sampleBadSha }] [] [band2Pin] [legacyOk] [legacyPin]).isOk = false ∧
    (checkStudiesPure
      [baseStudy] [] [band2Pin] [] [legacyPin]).isOk = false ∧
    (checkStudiesPure
      [baseStudy] [] [band2Pin] [{ legacyOk with seedCount := 19 }] [legacyPin]).isOk = false ∧
    (checkStudiesPure
      [baseStudy] [] [band2Pin] [{ legacyOk with seedsSha256 := sampleBadSha }] [legacyPin]).isOk = false := by
  intro baseStudy band2Pin legacyPin legacyOk
  have hBadNeSha : (sampleBadSha != sampleSha) = true :=
    bne_iff_ne.mpr (ne_of_headChar_ne sampleBadSha_toList sampleSha_toList (by decide +kernel))
  have hBadNeSeeds : (sampleBadSha != sampleSeedsSha) = true :=
    bne_iff_ne.mpr (ne_of_headChar_ne sampleBadSha_toList sampleSeedsSha_toList (by decide +kernel))
  have hSlug0 : isValidSlug "s0" = true := by decide +kernel
  have hStand : ("none" != "none") = false := bne_self_eq_false "none"
  have hPinOk : checkStudiesPure.checkPins [baseStudy] [band2Pin] = .ok () :=
    checkPins_singleton_ok baseStudy band2Pin (.authorizedDate sampleAuthDate) sampleShaDigest
      rfl rfl rfl rfl rfl rfl rfl
  have hLegOk : checkStudiesPure.checkLegacyPins [legacyOk] [legacyPin] = .ok () :=
    checkLegacyPins_singleton_ok legacyOk legacyPin rfl rfl rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [checkStudiesPure_singleton_pins_eval baseStudy band2Pin [legacyOk] legacyPin
      hSlug0 rfl sampleCommit_isLowerHexLen hStand rfl, hPinOk, hLegOk]
    rfl
  · exact checkStudiesPure_singleton_pins_err
      { baseStudy with lifecycle := .completed (.authorizedDate sampleAuthDate) sampleBadShaDigest }
      band2Pin [legacyOk] legacyPin hSlug0 rfl sampleCommit_isLowerHexLen hStand rfl
      (checkPins_singleton_err_of_raw _ band2Pin (.authorizedDate sampleAuthDate) sampleBadShaDigest
        rfl rfl hBadNeSha)
  · exact checkStudiesPure_singleton_pins_err
      { baseStudy with lifecycle := .preRegistered (.authorized (.authorizedDate sampleAuthDate)) }
      band2Pin [legacyOk] legacyPin hSlug0 rfl sampleCommit_isLowerHexLen hStand rfl
      (checkPins_singleton_err_of_preReg _ band2Pin (.authorized (.authorizedDate sampleAuthDate))
        rfl rfl)
  · exact checkStudiesPure_singleton_pins_err { baseStudy with protocolRevision := 2 }
      band2Pin [legacyOk] legacyPin hSlug0 rfl sampleCommit_isLowerHexLen hStand rfl
      (checkPins_singleton_err_of_rev _ band2Pin rfl rfl)
  · exact checkStudiesPure_singleton_pins_err { baseStudy with seedCount := 1 }
      band2Pin [legacyOk] legacyPin hSlug0 rfl sampleCommit_isLowerHexLen hStand rfl
      (checkPins_singleton_err_of_cnt _ band2Pin rfl rfl)
  · exact checkStudiesPure_singleton_pins_err { baseStudy with seedsSha256 := sampleBadSha }
      band2Pin [legacyOk] legacyPin hSlug0 rfl sampleCommit_isLowerHexLen hStand rfl
      (checkPins_singleton_err_of_seeds _ band2Pin rfl hBadNeSeeds)
  · rw [checkStudiesPure_singleton_pins_eval baseStudy band2Pin [] legacyPin
      hSlug0 rfl sampleCommit_isLowerHexLen hStand rfl, hPinOk]
    rfl
  · rw [checkStudiesPure_singleton_pins_eval baseStudy band2Pin [{ legacyOk with seedCount := 19 }] legacyPin
      hSlug0 rfl sampleCommit_isLowerHexLen hStand rfl, hPinOk]
    exact checkLegacyPins_singleton_err_of_cnt _ legacyPin rfl rfl
  · rw [checkStudiesPure_singleton_pins_eval baseStudy band2Pin [{ legacyOk with seedsSha256 := sampleBadSha }] legacyPin
      hSlug0 rfl sampleCommit_isLowerHexLen hStand rfl, hPinOk]
    exact checkLegacyPins_singleton_err_of_seeds _ legacyPin rfl hBadNeSeeds

end AcornStudyAudit
