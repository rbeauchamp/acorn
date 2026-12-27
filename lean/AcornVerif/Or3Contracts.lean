module

public import AcornVerif.Or3Work
public import AcornVerif.Or2Contracts
public import AcornVerif.PortableLnWideError
public import AcornAgentV2.State
public import AcornContractsVerif.CurrentDivision

public section

namespace AcornVerif.Or3Contracts

open Acorn Acorn.Checkpoint Acorn.Poly Acorn.Wire Acorn.R2A2Cap Acorn.Or2 Acorn.Or3
open AcornVerif.CurrentFloat AcornVerif.CurrentOrder AcornVerif.CurrentArithmetic
open AcornVerif.CurrentOperations AcornVerif.CurrentRounding AcornVerif.CurrentDivision
open AcornVerif.PortableErrorBase

theorem or3Envelope_exact (w : WireInterface) :
    (∀ s : { s : Or3State // Or3WellFormed w s },
      or3DecodeState w (or3EncodeState w s) = .ok s) ∧
    (∀ (bytes : List UInt8) (s : { s : Or3State // Or3WellFormed w s }),
      or3DecodeState w bytes = .ok s → bytes = or3EncodeState w s) ∧
    (∀ s : { s : Or3State // Or3WellFormed w s },
      (or3EncodeState w s).length ≤ or3MaxEnvelopeBytes w) ∧
    (∀ s : { s : Or3State // Or3WellFormed w s },
      (or3EncodeState w s).length ≤ 76000024) := by
  refine ⟨or3Envelope_roundtrip w, or3Envelope_canonical w,
    or3EncodeState_length_le_maxEnvelopeBytes w, fun s => ?_⟩
  have h1 := or3EncodeState_length_le_maxEnvelopeBytes w s
  have h2 := or3MaxPayloadBytes_le_76mb w
  have hHdr : envelopeHeaderBytes = 24 := rfl
  have hSpec : (or3EnvelopeSpec w).maxPayloadBytes = or3MaxPayloadBytes w := rfl
  unfold or3MaxEnvelopeBytes at h1
  omega

theorem or3Envelope_rejects_badMagic (w : WireInterface) (magic : UInt64) (rest : List UInt8)
    (hBad : magic ≠ envelopeMagicWord) :
    or3DecodeState w (u64Codec.encode magic ++ rest) = .error .invalidMagic :=
  decodeEnvelopeExact_rejects_badMagic (or3EnvelopeSpec w) (or3StateFormat w) magic rest hBad

theorem or3Envelope_rejects_badVersion (w : WireInterface) (version : UInt32)
    (rest : List UInt8) (hBad : version ≠ or3EnvelopeVersion) :
    or3DecodeState w
      (u64Codec.encode envelopeMagicWord ++ u32Codec.encode version ++ rest) =
      .error .unsupportedVersion :=
  decodeEnvelopeExact_rejects_badVersion (or3EnvelopeSpec w) (or3StateFormat w) version rest hBad

theorem or3Envelope_rejects_badSchemaTag (w : WireInterface) (schemaTag : UInt64)
    (rest : List UInt8) (hBad : schemaTag ≠ or3SchemaTag) :
    or3DecodeState w
      (u64Codec.encode envelopeMagicWord ++ u32Codec.encode or3EnvelopeVersion ++
        u64Codec.encode schemaTag ++ rest) =
      .error .schemaMismatch :=
  decodeEnvelopeExact_rejects_badSchemaTag (or3EnvelopeSpec w) (or3StateFormat w)
    schemaTag rest hBad

theorem or3Envelope_rejects_legacyFamilyTag (w : WireInterface) (rest : List UInt8) :
    or3DecodeState w
      (u64Codec.encode envelopeMagicWord ++ u32Codec.encode or3EnvelopeVersion ++
        u64Codec.encode or3FamilyId ++ rest) =
      .error .schemaMismatch :=
  or3Envelope_rejects_badSchemaTag w or3FamilyId rest (by decide)

theorem or3Envelope_rejects_or2SchemaTag (w : WireInterface) (rest : List UInt8) :
    or3DecodeState w
      (u64Codec.encode envelopeMagicWord ++ u32Codec.encode or3EnvelopeVersion ++
        u64Codec.encode or2SchemaTag ++ rest) =
      .error .schemaMismatch :=
  or3Envelope_rejects_badSchemaTag w or2SchemaTag rest (by decide)

theorem or3Envelope_rejects_csluSchemaTag (w : WireInterface) (rest : List UInt8) :
    or3DecodeState w
      (u64Codec.encode envelopeMagicWord ++ u32Codec.encode or3EnvelopeVersion ++
        u64Codec.encode Acorn.Cslu.csluSchemaTag ++ rest) =
      .error .schemaMismatch :=
  or3Envelope_rejects_badSchemaTag w Acorn.Cslu.csluSchemaTag rest (by decide)

theorem or3Envelope_rejects_r2a2CapSchemaTag (w : WireInterface) (rest : List UInt8) :
    or3DecodeState w
      (u64Codec.encode envelopeMagicWord ++ u32Codec.encode or3EnvelopeVersion ++
        u64Codec.encode Acorn.R2A2Cap.r2a2CapSchemaTag ++ rest) =
      .error .schemaMismatch :=
  or3Envelope_rejects_badSchemaTag w Acorn.R2A2Cap.r2a2CapSchemaTag rest (by decide)

theorem or3Envelope_rejects_csluOr2Or3SchemaTag (w : WireInterface) (rest : List UInt8) :
    or3DecodeState w
      (u64Codec.encode envelopeMagicWord ++ u32Codec.encode or3EnvelopeVersion ++
        u64Codec.encode csluOr2Or3SchemaTag ++ rest) =
      .error .schemaMismatch :=
  or3Envelope_rejects_badSchemaTag w csluOr2Or3SchemaTag rest (by decide)

theorem or3Envelope_rejects_oversizedPayload (w : WireInterface) (payloadLen : UInt32)
    (rest : List UInt8) (hBig : or3MaxPayloadBytes w < payloadLen.toNat) :
    or3DecodeState w
      (u64Codec.encode envelopeMagicWord ++ u32Codec.encode or3EnvelopeVersion ++
        u64Codec.encode or3SchemaTag ++ u32Codec.encode payloadLen ++ rest) =
      .error .payloadTooLarge :=
  decodeEnvelopeExact_rejects_oversizedPayload (or3EnvelopeSpec w) (or3StateFormat w)
    payloadLen rest hBig

theorem or3Envelope_rejects_truncatedPayload (w : WireInterface) (payloadLen : UInt32)
    (short : List UInt8)
    (hAdmit : payloadLen.toNat ≤ or3MaxPayloadBytes w)
    (hShort : short.length < payloadLen.toNat) :
    or3DecodeState w
      (u64Codec.encode envelopeMagicWord ++ u32Codec.encode or3EnvelopeVersion ++
        u64Codec.encode or3SchemaTag ++ u32Codec.encode payloadLen ++ short) =
      .error .truncatedPayload :=
  decodeEnvelopeExact_rejects_truncatedPayload (or3EnvelopeSpec w) (or3StateFormat w)
    payloadLen short hAdmit hShort

theorem or3Envelope_rejects_trailingBytes (w : WireInterface)
    (s : { s : Or3State // Or3WellFormed w s })
    (extra : List UInt8) (hNonempty : extra ≠ []) :
    or3DecodeState w (or3EncodeState w s ++ extra) = .error .trailingBytes :=
  decodeEnvelopeExact_rejects_trailingBytes (or3EnvelopeSpec w)
    (or3StateFormat_boundedExact w)
    (Nat.le_of_eq (or3StateFormat_maxBytes_eq w)) s extra hNonempty

theorem or3Envelope_rejects_stale_spec (w : WireInterface) (stale : EnvelopeSpec)
    (payloadLen : UInt32) (payload : List UInt8)
    (hDiff : stale.version ≠ or3EnvelopeVersion ∨ stale.schemaTag ≠ or3SchemaTag) :
    or3DecodeState w
      (envelopeHeaderFormat.encode ⟨stale.version, stale.schemaTag, payloadLen⟩ ++ payload) =
      if stale.version ≠ or3EnvelopeVersion then .error .unsupportedVersion
      else .error .schemaMismatch :=
  decodeEnvelopeExact_rejects_stale_spec (or3EnvelopeSpec w) stale (or3StateFormat w)
    payloadLen payload hDiff

theorem or3SchemaTag_disjoint :
    or3SchemaTag = 0x3e066f456d60d8cb ∧
    or3SchemaTag ≠ or3FamilyId ∧
    or3SchemaTag ≠ or2SchemaTag ∧
    or3SchemaTag ≠ Acorn.Cslu.csluSchemaTag ∧
    or3SchemaTag ≠ Acorn.R2A2Cap.r2a2CapSchemaTag ∧
    or3SchemaTag ≠ csluOr2Or3SchemaTag ∧
    or3SchemaTag ∉ Acorn.V2.Agent.allActiveSchemaTags ∧
    or3SchemaTag ∉ Acorn.V2.Agent.retiredLegacySchemaTags ∧
    (or3SchemaTag :: csluOr2Or3SchemaTag :: or2SchemaTag :: Acorn.Cslu.csluSchemaTag ::
      Acorn.R2A2Cap.r2a2CapSchemaTag :: Acorn.V2.Agent.allActiveSchemaTags).Nodup := by
  refine ⟨rfl, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide⟩

theorem csluOr2Or3Envelope_exact (w : WireInterface) :
    (∀ snap : CsluOr2Or3Snapshot w,
      csluOr2Or3DecodeSnapshot w (csluOr2Or3EncodeSnapshot w snap) = .ok snap) ∧
    (∀ (bytes : List UInt8) (snap : CsluOr2Or3Snapshot w),
      csluOr2Or3DecodeSnapshot w bytes = .ok snap → bytes = csluOr2Or3EncodeSnapshot w snap) ∧
    (∀ snap : CsluOr2Or3Snapshot w,
      (csluOr2Or3EncodeSnapshot w snap).length ≤ csluOr2Or3MaxEnvelopeBytes w) ∧
    (∀ snap : CsluOr2Or3Snapshot w,
      (csluOr2Or3EncodeSnapshot w snap).length ≤ 145000024) := by
  refine ⟨csluOr2Or3Envelope_roundtrip w, csluOr2Or3Envelope_canonical w,
    csluOr2Or3EncodeSnapshot_length_le_maxEnvelopeBytes w, fun snap => ?_⟩
  have h1 := csluOr2Or3EncodeSnapshot_length_le_maxEnvelopeBytes w snap
  have h2 := csluOr2Or3MaxPayloadBytes_le_145mb w
  have hHdr : envelopeHeaderBytes = 24 := rfl
  have hSpec : (csluOr2Or3EnvelopeSpec w).maxPayloadBytes = csluOr2Or3MaxPayloadBytes w := rfl
  unfold csluOr2Or3MaxEnvelopeBytes at h1
  omega

theorem csluOr2Or3Envelope_rejects_badMagic (w : WireInterface) (magic : UInt64)
    (rest : List UInt8) (hBad : magic ≠ envelopeMagicWord) :
    csluOr2Or3DecodeSnapshot w (u64Codec.encode magic ++ rest) = .error .invalidMagic :=
  decodeEnvelopeExact_rejects_badMagic (csluOr2Or3EnvelopeSpec w) (csluOr2Or3StateFormat w)
    magic rest hBad

theorem csluOr2Or3Envelope_rejects_badVersion (w : WireInterface) (version : UInt32)
    (rest : List UInt8) (hBad : version ≠ csluOr2Or3EnvelopeVersion) :
    csluOr2Or3DecodeSnapshot w
      (u64Codec.encode envelopeMagicWord ++ u32Codec.encode version ++ rest) =
      .error .unsupportedVersion :=
  decodeEnvelopeExact_rejects_badVersion (csluOr2Or3EnvelopeSpec w) (csluOr2Or3StateFormat w)
    version rest hBad

theorem csluOr2Or3Envelope_rejects_badSchemaTag (w : WireInterface) (schemaTag : UInt64)
    (rest : List UInt8) (hBad : schemaTag ≠ csluOr2Or3SchemaTag) :
    csluOr2Or3DecodeSnapshot w
      (u64Codec.encode envelopeMagicWord ++ u32Codec.encode csluOr2Or3EnvelopeVersion ++
        u64Codec.encode schemaTag ++ rest) =
      .error .schemaMismatch :=
  decodeEnvelopeExact_rejects_badSchemaTag (csluOr2Or3EnvelopeSpec w) (csluOr2Or3StateFormat w)
    schemaTag rest hBad

theorem csluOr2Or3Envelope_rejects_legacyFamilyTag (w : WireInterface) (rest : List UInt8) :
    csluOr2Or3DecodeSnapshot w
      (u64Codec.encode envelopeMagicWord ++ u32Codec.encode csluOr2Or3EnvelopeVersion ++
        u64Codec.encode csluOr2Or3FamilyId ++ rest) =
      .error .schemaMismatch :=
  csluOr2Or3Envelope_rejects_badSchemaTag w csluOr2Or3FamilyId rest (by decide)

theorem csluOr2Or3Envelope_rejects_or3SchemaTag (w : WireInterface) (rest : List UInt8) :
    csluOr2Or3DecodeSnapshot w
      (u64Codec.encode envelopeMagicWord ++ u32Codec.encode csluOr2Or3EnvelopeVersion ++
        u64Codec.encode or3SchemaTag ++ rest) =
      .error .schemaMismatch :=
  csluOr2Or3Envelope_rejects_badSchemaTag w or3SchemaTag rest (by decide)

theorem csluOr2Or3Envelope_rejects_or2SchemaTag (w : WireInterface) (rest : List UInt8) :
    csluOr2Or3DecodeSnapshot w
      (u64Codec.encode envelopeMagicWord ++ u32Codec.encode csluOr2Or3EnvelopeVersion ++
        u64Codec.encode or2SchemaTag ++ rest) =
      .error .schemaMismatch :=
  csluOr2Or3Envelope_rejects_badSchemaTag w or2SchemaTag rest (by decide)

theorem csluOr2Or3Envelope_rejects_csluSchemaTag (w : WireInterface) (rest : List UInt8) :
    csluOr2Or3DecodeSnapshot w
      (u64Codec.encode envelopeMagicWord ++ u32Codec.encode csluOr2Or3EnvelopeVersion ++
        u64Codec.encode Acorn.Cslu.csluSchemaTag ++ rest) =
      .error .schemaMismatch :=
  csluOr2Or3Envelope_rejects_badSchemaTag w Acorn.Cslu.csluSchemaTag rest (by decide)

theorem csluOr2Or3Envelope_rejects_r2a2CapSchemaTag (w : WireInterface) (rest : List UInt8) :
    csluOr2Or3DecodeSnapshot w
      (u64Codec.encode envelopeMagicWord ++ u32Codec.encode csluOr2Or3EnvelopeVersion ++
        u64Codec.encode Acorn.R2A2Cap.r2a2CapSchemaTag ++ rest) =
      .error .schemaMismatch :=
  csluOr2Or3Envelope_rejects_badSchemaTag w Acorn.R2A2Cap.r2a2CapSchemaTag rest (by decide)

theorem csluOr2Or3Envelope_rejects_oversizedPayload (w : WireInterface) (payloadLen : UInt32)
    (rest : List UInt8) (hBig : csluOr2Or3MaxPayloadBytes w < payloadLen.toNat) :
    csluOr2Or3DecodeSnapshot w
      (u64Codec.encode envelopeMagicWord ++ u32Codec.encode csluOr2Or3EnvelopeVersion ++
        u64Codec.encode csluOr2Or3SchemaTag ++ u32Codec.encode payloadLen ++ rest) =
      .error .payloadTooLarge :=
  decodeEnvelopeExact_rejects_oversizedPayload (csluOr2Or3EnvelopeSpec w) (csluOr2Or3StateFormat w)
    payloadLen rest hBig

theorem csluOr2Or3Envelope_rejects_truncatedPayload (w : WireInterface) (payloadLen : UInt32)
    (short : List UInt8)
    (hAdmit : payloadLen.toNat ≤ csluOr2Or3MaxPayloadBytes w)
    (hShort : short.length < payloadLen.toNat) :
    csluOr2Or3DecodeSnapshot w
      (u64Codec.encode envelopeMagicWord ++ u32Codec.encode csluOr2Or3EnvelopeVersion ++
        u64Codec.encode csluOr2Or3SchemaTag ++ u32Codec.encode payloadLen ++ short) =
      .error .truncatedPayload :=
  decodeEnvelopeExact_rejects_truncatedPayload (csluOr2Or3EnvelopeSpec w) (csluOr2Or3StateFormat w)
    payloadLen short hAdmit hShort

theorem csluOr2Or3Envelope_rejects_trailingBytes (w : WireInterface)
    (snap : CsluOr2Or3Snapshot w) (extra : List UInt8) (hNonempty : extra ≠ []) :
    csluOr2Or3DecodeSnapshot w (csluOr2Or3EncodeSnapshot w snap ++ extra) = .error .trailingBytes :=
  decodeEnvelopeExact_rejects_trailingBytes (csluOr2Or3EnvelopeSpec w)
    (csluOr2Or3StateFormat_boundedExact w)
    (Nat.le_of_eq (csluOr2Or3StateFormat_maxBytes_eq w)) snap extra hNonempty

theorem csluOr2Or3Envelope_rejects_stale_spec (w : WireInterface) (stale : EnvelopeSpec)
    (payloadLen : UInt32) (payload : List UInt8)
    (hDiff : stale.version ≠ csluOr2Or3EnvelopeVersion ∨
      stale.schemaTag ≠ csluOr2Or3SchemaTag) :
    csluOr2Or3DecodeSnapshot w
      (envelopeHeaderFormat.encode ⟨stale.version, stale.schemaTag, payloadLen⟩ ++ payload) =
      if stale.version ≠ csluOr2Or3EnvelopeVersion then .error .unsupportedVersion
      else .error .schemaMismatch :=
  decodeEnvelopeExact_rejects_stale_spec (csluOr2Or3EnvelopeSpec w) stale (csluOr2Or3StateFormat w)
    payloadLen payload hDiff

theorem csluOr2Or3SchemaTag_disjoint :
    csluOr2Or3SchemaTag = 0x7201f476adeefc76 ∧
    csluOr2Or3SchemaTag ≠ csluOr2Or3FamilyId ∧
    csluOr2Or3SchemaTag ≠ or3SchemaTag ∧
    csluOr2Or3SchemaTag ≠ or2SchemaTag ∧
    csluOr2Or3SchemaTag ≠ Acorn.Cslu.csluSchemaTag ∧
    csluOr2Or3SchemaTag ≠ Acorn.R2A2Cap.r2a2CapSchemaTag ∧
    csluOr2Or3SchemaTag ∉ Acorn.V2.Agent.allActiveSchemaTags ∧
    csluOr2Or3SchemaTag ∉ Acorn.V2.Agent.retiredLegacySchemaTags ∧
    (csluOr2Or3SchemaTag :: or3SchemaTag :: or2SchemaTag :: Acorn.Cslu.csluSchemaTag ::
      Acorn.R2A2Cap.r2a2CapSchemaTag :: Acorn.V2.Agent.allActiveSchemaTags).Nodup := by
  refine ⟨rfl, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide⟩

@[expose] noncomputable def realPolicyPi {a : Nat} (eps : ℝ) (legal tied : Fin a → Bool)
    (i : Fin a) : ℝ :=
  let nLegal : ℝ := ((Finset.univ.filter (fun j : Fin a => legal j = true)).card : ℝ)
  let nTied : ℝ :=
    ((Finset.univ.filter (fun j : Fin a => legal j = true ∧ tied j = true)).card : ℝ)
  if legal i = true then
    (if tied i = true then (1 - eps) / nTied else 0) + eps / nLegal
  else 0

theorem prevPolicyPi_probDist {a : Nat} (eps : ℝ) (legal tied : Fin a → Bool)
    (hEpsPos : 0 < eps) (hEpsLt1 : eps < 1)
    (hWitness : ∃ j : Fin a, legal j = true ∧ tied j = true) :
    (∀ i, 0 ≤ realPolicyPi eps legal tied i) ∧
    (∀ i, legal i = false → realPolicyPi eps legal tied i = 0) ∧
    (∀ i, legal i = true → 0 < realPolicyPi eps legal tied i) ∧
    (∑ i : Fin a, realPolicyPi eps legal tied i = 1) := by
  obtain ⟨j0, hjL, hjT⟩ := hWitness
  let sLegal : Finset (Fin a) := Finset.univ.filter (fun j : Fin a => legal j = true)
  let sTied : Finset (Fin a) :=
    Finset.univ.filter (fun j : Fin a => legal j = true ∧ tied j = true)
  have hLegalPosNat : 0 < sLegal.card :=
    Finset.card_pos.mpr ⟨j0, Finset.mem_filter.mpr ⟨Finset.mem_univ j0, hjL⟩⟩
  have hTiedPosNat : 0 < sTied.card :=
    Finset.card_pos.mpr ⟨j0, Finset.mem_filter.mpr ⟨Finset.mem_univ j0, ⟨hjL, hjT⟩⟩⟩
  have hLegalPos : (0 : ℝ) < (sLegal.card : ℝ) := Nat.cast_pos.mpr hLegalPosNat
  have hTiedPos : (0 : ℝ) < (sTied.card : ℝ) := Nat.cast_pos.mpr hTiedPosNat
  have hEpsDivPos : 0 < eps / (sLegal.card : ℝ) := div_pos hEpsPos hLegalPos
  have hGrdDivPos : 0 < (1 - eps) / (sTied.card : ℝ) := div_pos (sub_pos.mpr hEpsLt1) hTiedPos
  dsimp only [sLegal, sTied] at hEpsDivPos hGrdDivPos
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    unfold realPolicyPi
    dsimp only
    by_cases hL : legal i = true
    · simp only [hL, ↓reduceIte]
      by_cases hT : tied i = true
      · simp only [hT, ↓reduceIte]; linarith
      · simp [hT]; linarith
    · simp [hL]
  · intro i hF
    unfold realPolicyPi
    simp [hF]
  · intro i hL
    unfold realPolicyPi
    dsimp only
    simp only [hL, ↓reduceIte]
    by_cases hT : tied i = true
    · simp only [hT, ↓reduceIte]; linarith
    · simp [hT]; linarith
  · have hSplit : ∀ i : Fin a,
        realPolicyPi eps legal tied i =
          (if legal i = true ∧ tied i = true then (1 - eps) / (sTied.card : ℝ) else 0) +
          (if legal i = true then eps / (sLegal.card : ℝ) else 0) := by
      intro i
      unfold realPolicyPi
      dsimp only [sLegal, sTied]
      by_cases hL : legal i = true
      · by_cases hT : tied i = true
        · simp [hL, hT]
        · simp [hL, hT]
      · simp [hL]
    simp_rw [hSplit, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, nsmul_eq_mul]
    have h1 : (sTied.card : ℝ) * ((1 - eps) / (sTied.card : ℝ)) = 1 - eps :=
      mul_div_cancel₀ _ (ne_of_gt hTiedPos)
    have h2 : (sLegal.card : ℝ) * (eps / (sLegal.card : ℝ)) = eps :=
      mul_div_cancel₀ _ (ne_of_gt hLegalPos)
    change (sTied.card : ℝ) * ((1 - eps) / (sTied.card : ℝ)) +
      (sLegal.card : ℝ) * (eps / (sLegal.card : ℝ)) = 1
    rw [h1, h2]
    ring

@[expose] noncomputable def realQTiltWeight {a : Nat} (o e : Fin a → ℝ) (prior : ℝ)
    (i : Fin a) : ℝ :=
  (o i + prior) / (e i + prior)

@[expose] noncomputable def realQTilt {a : Nat} (o e pi : Fin a → ℝ) (prior : ℝ)
    (i : Fin a) : ℝ :=
  (realQTiltWeight o e prior i * pi i) / (∑ j : Fin a, realQTiltWeight o e prior j * pi j)

theorem qTilt_probDist {a : Nat} (o e pi : Fin a → ℝ) (prior : ℝ)
    (hPriorPos : 0 < prior)
    (hO : ∀ i, 0 ≤ o i) (hE : ∀ i, 0 ≤ e i)
    (hPiNn : ∀ i, 0 ≤ pi i) (hPiSum : ∑ i : Fin a, pi i = 1) :
    0 < (∑ j : Fin a, realQTiltWeight o e prior j * pi j) ∧
    (∀ i, 0 ≤ realQTilt o e pi prior i) ∧
    (∀ i, pi i = 0 → realQTilt o e pi prior i = 0) ∧
    (∀ i, 0 < pi i → 0 < realQTilt o e pi prior i) ∧
    (∑ i : Fin a, realQTilt o e pi prior i = 1) := by
  have hWPos : ∀ i, 0 < realQTiltWeight o e prior i := fun i =>
    div_pos (by linarith [hO i]) (by linarith [hE i])
  have hTermNn : ∀ i, 0 ≤ realQTiltWeight o e prior i * pi i := fun i =>
    mul_nonneg (hWPos i).le (hPiNn i)
  have hExPos : ∃ j : Fin a, 0 < pi j := by
    by_contra hAll
    push Not at hAll
    have hZero : ∀ j : Fin a, pi j = 0 := fun j => le_antisymm (hAll j) (hPiNn j)
    have hS0 : ∑ j : Fin a, pi j = 0 := Finset.sum_eq_zero (fun j _ => hZero j)
    linarith
  obtain ⟨j0, hj0⟩ := hExPos
  have hDenPos : 0 < ∑ j : Fin a, realQTiltWeight o e prior j * pi j := by
    have hSingle : 0 < realQTiltWeight o e prior j0 * pi j0 := mul_pos (hWPos j0) hj0
    exact lt_of_lt_of_le hSingle
      (Finset.single_le_sum (fun j _ => hTermNn j) (Finset.mem_univ j0))
  refine ⟨hDenPos, ?_, ?_, ?_, ?_⟩
  · intro i
    exact div_nonneg (hTermNn i) hDenPos.le
  · intro i h0
    unfold realQTilt
    rw [h0, mul_zero, zero_div]
  · intro i hP
    exact div_pos (mul_pos (hWPos i) hP) hDenPos
  · unfold realQTilt
    simp only [div_eq_mul_inv, ← Finset.sum_mul]
    exact mul_inv_cancel₀ (ne_of_gt hDenPos)

theorem evtL_eVariable_unit_expectation {a : Nat} (pi q : Fin a → ℝ)
    (hPiNn : ∀ i, 0 ≤ pi i)
    (hQSum : ∑ i : Fin a, q i = 1)
    (hQPos : ∀ i, 0 < pi i → 0 < q i)
    (hAbsCont : ∀ i, pi i = 0 → q i = 0) :
    ∑ i ∈ Finset.univ.filter (fun j : Fin a => 0 < pi j),
      pi i * Real.exp (Real.log (q i) - Real.log (pi i)) = 1 := by
  have hTerm : ∀ i ∈ Finset.univ.filter (fun j : Fin a => 0 < pi j),
      pi i * Real.exp (Real.log (q i) - Real.log (pi i)) = q i := by
    intro i hi
    have hPiPos : 0 < pi i := (Finset.mem_filter.mp hi).2
    have hQiPos : 0 < q i := hQPos i hPiPos
    rw [Real.exp_sub, Real.exp_log hQiPos, Real.exp_log hPiPos]
    exact mul_div_cancel₀ (q i) (ne_of_gt hPiPos)
  rw [Finset.sum_congr rfl hTerm]
  have hFilterEq : ∑ i ∈ Finset.univ.filter (fun j : Fin a => 0 < pi j), q i =
      ∑ i : Fin a, q i := by
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro i _ hNotMem
    have hNotPos : ¬ (0 < pi i) := fun hP =>
      hNotMem (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hP⟩)
    exact hAbsCont i (le_antisymm (not_lt.mp hNotPos) (hPiNn i))
  rw [hFilterEq, hQSum]

theorem evtL_neg_kl_nonpos {a : Nat} (pi q : Fin a → ℝ)
    (hPiNn : ∀ i, 0 ≤ pi i) (hPiSum : ∑ i : Fin a, pi i = 1)
    (hQSum : ∑ i : Fin a, q i = 1)
    (hQPos : ∀ i, 0 < pi i → 0 < q i)
    (hAbsCont : ∀ i, pi i = 0 → q i = 0) :
    ∑ i ∈ Finset.univ.filter (fun j : Fin a => 0 < pi j),
      pi i * (Real.log (q i) - Real.log (pi i)) ≤ 0 := by
  let S := Finset.univ.filter (fun j : Fin a => 0 < pi j)
  have hBound : ∀ i ∈ S, pi i * (Real.log (q i) - Real.log (pi i)) ≤ q i - pi i := by
    intro i hi
    have hPiPos : 0 < pi i := (Finset.mem_filter.mp hi).2
    have hQiPos : 0 < q i := hQPos i hPiPos
    have hRatioPos : 0 < q i / pi i := div_pos hQiPos hPiPos
    have hLogEq : Real.log (q i) - Real.log (pi i) = Real.log (q i / pi i) :=
      (Real.log_div (ne_of_gt hQiPos) (ne_of_gt hPiPos)).symm
    rw [hLogEq]
    have hIneq := Real.log_le_sub_one_of_pos hRatioPos
    have hMul := mul_le_mul_of_nonneg_left hIneq hPiPos.le
    rw [mul_sub, mul_div_cancel₀ (q i) (ne_of_gt hPiPos), mul_one] at hMul
    exact hMul
  have hSumLe :
      ∑ i ∈ S, pi i * (Real.log (q i) - Real.log (pi i)) ≤ ∑ i ∈ S, (q i - pi i) :=
    Finset.sum_le_sum hBound
  have hSumQ : ∑ i ∈ S, q i = ∑ i : Fin a, q i := by
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro i _ hNotMem
    have hNotPos : ¬ (0 < pi i) := fun hP =>
      hNotMem (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hP⟩)
    exact hAbsCont i (le_antisymm (not_lt.mp hNotPos) (hPiNn i))
  have hSumPi : ∑ i ∈ S, pi i = ∑ i : Fin a, pi i := by
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro i _ hNotMem
    have hNotPos : ¬ (0 < pi i) := fun hP =>
      hNotMem (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hP⟩)
    exact le_antisymm (not_lt.mp hNotPos) (hPiNn i)
  rw [Finset.sum_sub_distrib, hSumQ, hSumPi, hQSum, hPiSum, sub_self] at hSumLe
  exact hSumLe

theorem realQTilt_eVariable_unit_expectation_and_neg_kl_nonpos {a : Nat}
    (eps prior : ℝ) (legal tied : Fin a → Bool) (o e : Fin a → ℝ)
    (hEpsPos : 0 < eps) (hEpsLt1 : eps < 1) (hPriorPos : 0 < prior)
    (hWitness : ∃ j : Fin a, legal j = true ∧ tied j = true)
    (hO : ∀ i, 0 ≤ o i) (hE : ∀ i, 0 ≤ e i) :
    let pi := realPolicyPi eps legal tied
    let q := realQTilt o e pi prior
    (∑ i ∈ Finset.univ.filter (fun j : Fin a => 0 < pi j),
      pi i * Real.exp (Real.log (q i) - Real.log (pi i)) = 1) ∧
    (∑ i ∈ Finset.univ.filter (fun j : Fin a => 0 < pi j),
      pi i * (Real.log (q i) - Real.log (pi i)) ≤ 0) := by
  dsimp only
  obtain ⟨hPiNn, _, _, hPiSum⟩ := prevPolicyPi_probDist eps legal tied hEpsPos hEpsLt1 hWitness
  obtain ⟨_, _, hQZero, hQPos, hQSum⟩ := qTilt_probDist o e (realPolicyPi eps legal tied) prior
    hPriorPos hO hE hPiNn hPiSum
  exact ⟨evtL_eVariable_unit_expectation _ _ hPiNn hQSum hQPos hQZero,
    evtL_neg_kl_nonpos _ _ hPiNn hPiSum hQSum hQPos hQZero⟩

theorem lnWide64_evtL_step_error (qTiltPa piPa : Binary64)
    (hqFin : qTiltPa.Finite) (hpFin : piPa.Finite)
    (hqS1 : or3S1Min64.less qTiltPa = true) (hqHi : (numerical64 qTiltPa : ℝ) ≤ 1)
    (hpS1 : or3S1Min64.less piPa = true) (hpHi : (numerical64 piPa : ℝ) ≤ 1) :
    let lq := PortableTrig.lnWide64 qTiltPa
    let lp := PortableTrig.lnWide64 piPa
    let gEvt := or2Sub64 lq lp
    lq.Finite ∧ lp.Finite ∧ gEvt.Finite ∧
    |(numerical64 lq : ℝ) - Real.log (numerical64 qTiltPa : ℝ)| ≤ (2 : ℝ) ^ (-34 : Int) ∧
    |(numerical64 lp : ℝ) - Real.log (numerical64 piPa : ℝ)| ≤ (2 : ℝ) ^ (-34 : Int) ∧
    |((numerical64 lq : ℝ) - (numerical64 lp : ℝ)) -
      (Real.log (numerical64 qTiltPa : ℝ) - Real.log (numerical64 piPa : ℝ))| ≤
        (2 : ℝ) ^ (-33 : Int) ∧
    |(numerical64 gEvt : ℝ) -
      (Real.log (numerical64 qTiltPa : ℝ) - Real.log (numerical64 piPa : ℝ))| ≤
        (2 : ℝ) ^ (-32 : Int) := by
  have hqErr := AcornVerif.PortableLnWideError.lnWide64_error_on_s1Min_unit qTiltPa hqFin hqS1 hqHi
  have hpErr := AcornVerif.PortableLnWideError.lnWide64_error_on_s1Min_unit piPa hpFin hpS1 hpHi
  have hDiffExact :
      |((numerical64 (PortableTrig.lnWide64 qTiltPa) : ℝ) -
        (numerical64 (PortableTrig.lnWide64 piPa) : ℝ)) -
       (Real.log (numerical64 qTiltPa : ℝ) - Real.log (numerical64 piPa : ℝ))| ≤
      (2 : ℝ) ^ (-33 : Int) := by
    have hRew :
        ((numerical64 (PortableTrig.lnWide64 qTiltPa) : ℝ) -
          (numerical64 (PortableTrig.lnWide64 piPa) : ℝ)) -
        (Real.log (numerical64 qTiltPa : ℝ) - Real.log (numerical64 piPa : ℝ)) =
        ((numerical64 (PortableTrig.lnWide64 qTiltPa) : ℝ) -
          Real.log (numerical64 qTiltPa : ℝ)) +
        (-((numerical64 (PortableTrig.lnWide64 piPa) : ℝ) -
          Real.log (numerical64 piPa : ℝ))) := by
      ring
    rw [hRew]
    have hTri := abs_add_le
      ((numerical64 (PortableTrig.lnWide64 qTiltPa) : ℝ) - Real.log (numerical64 qTiltPa : ℝ))
      (-((numerical64 (PortableTrig.lnWide64 piPa) : ℝ) - Real.log (numerical64 piPa : ℝ)))
    rw [abs_neg] at hTri
    have hSum : (2 : ℝ) ^ (-34 : Int) + (2 : ℝ) ^ (-34 : Int) = (2 : ℝ) ^ (-33 : Int) := by
      norm_num
    linarith
  have hS1GtPow : (2 : ℚ) ^ (-20 : Int) < numerical64 or3S1Min64 := by
    change (2 : ℚ) ^ (-20 : Int) <
      (1 : ℚ) * ((2 ^ 52 + (0x3eb0c6f7a0b5ed8d % 2 ^ 52) : Nat) : ℚ) *
        (2 : ℚ) ^ ((1003 : Int) - 1023 - 52)
    norm_num
  have hLog2 : Real.log 2 < 7 / 10 := by
    have hExp : (2 : ℝ) < Real.exp (7 / 10) := by
      have hQuad := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 7 / 10) 4
      simp [Finset.sum_range_succ, Nat.factorial] at hQuad
      linarith
    exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr hExp
  have hBoundMag : ∀ (v : Binary64), v.Finite → or3S1Min64.less v = true →
      (numerical64 v : ℝ) ≤ 1 →
      |(numerical64 (PortableTrig.lnWide64 v) : ℝ) - Real.log (numerical64 v : ℝ)| ≤
        (2 : ℝ) ^ (-34 : Int) →
      |numerical64 (PortableTrig.lnWide64 v)| ≤ 1090 := by
    intro v hvFin hvS1 hvHi hvErr
    have hS1Fin : or3S1Min64.Finite := by decide
    have hvGt : numerical64 or3S1Min64 < numerical64 v := by
      rw [numerical64_less or3S1Min64 v hS1Fin hvFin] at hvS1
      exact of_decide_eq_true hvS1
    have hvGtPow : (2 : ℚ) ^ (-20 : Int) < numerical64 v := lt_trans hS1GtPow hvGt
    have hvPos : 0 < numerical64 v := lt_trans (by positivity) hvGtPow
    have hvPosR : (0 : ℝ) < (numerical64 v : ℝ) := by exact_mod_cast hvPos
    have hvGtR : (2 : ℝ) ^ (-20 : Int) < (numerical64 v : ℝ) := by
      have h := Rat.cast_lt (K := ℝ).mpr hvGtPow
      simpa only [Rat.cast_zpow, Rat.cast_ofNat] using h
    have hvLogAbs : |Real.log (numerical64 v : ℝ)| ≤ 16 := by
      rw [abs_of_nonpos (Real.log_nonpos hvPosR.le hvHi)]
      have hL := Real.log_le_log (zpow_pos (by norm_num) (-20 : Int)) hvGtR.le
      rw [Real.log_zpow] at hL
      push_cast at hL
      linarith
    have hvAbsR : |(numerical64 (PortableTrig.lnWide64 v) : ℝ)| ≤ 1090 := by
      have hT := abs_sub_abs_le_abs_sub (numerical64 (PortableTrig.lnWide64 v) : ℝ)
        (Real.log (numerical64 v : ℝ))
      have hSmall : (2 : ℝ) ^ (-34 : Int) ≤ 1 := by norm_num
      linarith
    exact_mod_cast hvAbsR
  have hqMag : |numerical64 (PortableTrig.lnWide64 qTiltPa)| ≤ 1090 :=
    hBoundMag qTiltPa hqFin hqS1 hqHi hqErr.2
  have hpMag : |numerical64 (PortableTrig.lnWide64 piPa)| ≤ 1090 :=
    hBoundMag piPa hpFin hpS1 hpHi hpErr.2
  have hSubBound : |numerical64 (PortableTrig.lnWide64 qTiltPa) -
      numerical64 (PortableTrig.lnWide64 piPa)| ≤ 65536 := by
    have hT := abs_sub (numerical64 (PortableTrig.lnWide64 qTiltPa))
      (numerical64 (PortableTrig.lnWide64 piPa))
    linarith
  have hSubProof := binary64_sub_finite_error (PortableTrig.lnWide64 qTiltPa)
    (PortableTrig.lnWide64 piPa) hqErr.1 hpErr.1 hSubBound
  have hSubR : |(numerical64 (or2Sub64 (PortableTrig.lnWide64 qTiltPa)
      (PortableTrig.lnWide64 piPa)) : ℝ) -
      ((numerical64 (PortableTrig.lnWide64 qTiltPa) : ℝ) -
        (numerical64 (PortableTrig.lnWide64 piPa) : ℝ))| ≤ (1 : ℝ) / 137438953472 := by
    have hQ := Rat.cast_le (K := ℝ).mpr hSubProof.2
    simpa only [or2Sub64, Rat.cast_abs, Rat.cast_sub, Rat.cast_div, Rat.cast_one,
      Rat.cast_ofNat] using hQ
  have hTotalErr :
      |(numerical64 (or2Sub64 (PortableTrig.lnWide64 qTiltPa)
        (PortableTrig.lnWide64 piPa)) : ℝ) -
       (Real.log (numerical64 qTiltPa : ℝ) - Real.log (numerical64 piPa : ℝ))| ≤
      (2 : ℝ) ^ (-32 : Int) := by
    have hTri := abs_sub_le
      (numerical64 (or2Sub64 (PortableTrig.lnWide64 qTiltPa) (PortableTrig.lnWide64 piPa)) : ℝ)
      ((numerical64 (PortableTrig.lnWide64 qTiltPa) : ℝ) -
        (numerical64 (PortableTrig.lnWide64 piPa) : ℝ))
      (Real.log (numerical64 qTiltPa : ℝ) - Real.log (numerical64 piPa : ℝ))
    have hNum : (1 : ℝ) / 137438953472 + (2 : ℝ) ^ (-33 : Int) ≤ (2 : ℝ) ^ (-32 : Int) := by
      norm_num
    exact le_trans (le_trans hTri (add_le_add hSubR hDiffExact)) hNum
  exact ⟨hqErr.1, hpErr.1, hSubProof.1, hqErr.2, hpErr.2, hDiffExact, hTotalErr⟩

theorem Or3_onceOnlyNoReplay (w : WireInterface) :
    (∀ s : { s : Or3State // Or3WellFormed w s },
      (or3EncodeState w s).length ≤ or3MaxEnvelopeBytes w ∧
      or3MaxEnvelopeBytes w ≤ 76000024) ∧
    (∀ s₁ s₂ : { s : Or3State // Or3WellFormed w s },
      or3EncodeState w s₁ = or3EncodeState w s₂ → s₁ = s₂) ∧
    (∀ (st : Or3State) (qVals : Array Binary32) (mask : ActionMask w.iface.maxActions)
      (curScal : Array Binary32) (planActive : Bool) (curNode : UInt16) (action : Nat),
      let st' := (or3PostStepCosted (Or3Config.forWire w) st qVals mask curScal
        planActive curNode action).val
      st'.disc.prevPolicyPi = (recordPolicyPiCosted qVals mask).val ∧
      st'.fifo.prevScalBuf = curScal ∧
      st'.fifo.stepIdx = satIncU64 st.fifo.stepIdx) ∧
    (∀ (st : Or3State), Or3WellFormed w st →
      st.disc.ctrl.size = cMax ∧
      st.disc.prevPolicyPi.size = w.iface.maxActions.word.toNat ∧
      st.nodes.nodeKey.size = nStatesFor w.iface.maxActions.word.toNat ∧
      st.nodes.nodeKey.size ≤ 4096 ∧
      st.edges.edgeQ0.size = nEdgesFor w.iface.maxActions.word.toNat ∧
      st.edges.edgeQ0.size ≤ 262144 ∧
      st.fifo.fifoQ.size = qCap ∧
      st.fifo.prevScalBuf.size = scalCountFor w) := by
  refine ⟨fun s => ⟨or3EncodeState_length_le_maxEnvelopeBytes w s, by
      have h := or3MaxPayloadBytes_le_76mb w
      have hHdr : envelopeHeaderBytes = 24 := rfl
      have hSpec : (or3EnvelopeSpec w).maxPayloadBytes = or3MaxPayloadBytes w := rfl
      unfold or3MaxEnvelopeBytes; omega⟩,
    fun s₁ s₂ hEq => by
      have h1 := or3Envelope_roundtrip w s₁
      have h2 := or3Envelope_roundtrip w s₂
      rw [hEq] at h1
      rw [h1] at h2
      cases h2; rfl,
    fun st qVals mask curScal planActive curNode action => by
      dsimp only
      unfold or3PostStepCosted
      rcases st with ⟨disc, nodes, edges, fifo⟩
      rcases fifo with ⟨si, fq, fh, ft, fc, hpn, pn, png, pap, psb⟩
      simp only [or3CostedBind_val, CostedWith.op_val]
      split <;> exact ⟨trivial, rfl, rfl⟩,
    fun st hWf =>
      ⟨hWf.discWf.ctrlSize, hWf.discWf.prevPolicyPiSize,
        hWf.nodesWf.nodeKeySize, hWf.nodesWf.nodeKeySize.symm ▸ nStatesFor_le_4096 _,
        hWf.edgesWf.edgeQ0Size, hWf.edgesWf.edgeQ0Size.symm ▸ nEdgesFor_le w.actionsBounded,
        hWf.fifoWf.fifoQSize, hWf.fifoWf.prevScalSize⟩⟩

private def or3MaxFinite64 : Binary64 := ⟨0x7fefffffffffffff⟩
private def or3MaxFinite32 : Binary32 := ⟨0x7f7fffff⟩
private def or3EvtEps64 : Binary64 := or2Widen (or2Admit32 or3EvtEps)

private theorem or3MaxFinite64_finite : or3MaxFinite64.Finite := by decide
private theorem or3MaxFinite32_finite : or3MaxFinite32.Finite := by decide
private theorem or3EvtEps64_finite : or3EvtEps64.Finite := by decide
private theorem or3Four64_finite : or3Four64.Finite := by decide
private theorem or3TStale64_finite : or3TStale64.Finite := by decide
private theorem or3One64_finite : PortableTrig.one64.Finite := by decide
private theorem or3Zero64_finite : PortableTrig.zero64.Finite := by decide
private theorem or3S1Min64_finite : or3S1Min64.Finite := by decide

private theorem or3One64_val : numerical64 PortableTrig.one64 = 1 := by
  have h : PortableTrig.one64 = Binary64.ofUInt64 1 := by decide
  rw [h, numerical64_ofUInt64 1 (by decide)]; rfl

private theorem or3Four64_val : numerical64 or3Four64 = 4 := by
  have h : or3Four64 = Binary64.ofUInt64 4 := by decide
  rw [h, numerical64_ofUInt64 4 (by decide)]; rfl

private theorem or3TStale64_val : numerical64 or3TStale64 = 512 := by
  have h : or3TStale64 = Binary64.ofUInt64 512 := by decide
  rw [h, numerical64_ofUInt64 512 (by decide)]; rfl

private theorem or3EvtEps64_pos : 0 < numerical64 or3EvtEps64 := by
  have h := numerical64_less PortableTrig.zero64 or3EvtEps64 or3Zero64_finite or3EvtEps64_finite
  have hb : PortableTrig.zero64.less or3EvtEps64 = true := by decide
  have h0 : numerical64 PortableTrig.zero64 = 0 := by decide
  rw [hb, h0] at h
  exact of_decide_eq_true h.symm

private theorem or3EvtEps64_le_one : (numerical64 or3EvtEps64 : ℝ) ≤ 1 := by
  have h := numerical64_less or3EvtEps64 PortableTrig.one64 or3EvtEps64_finite or3One64_finite
  have hb : or3EvtEps64.less PortableTrig.one64 = true := by decide
  rw [hb, or3One64_val] at h
  have hq : numerical64 or3EvtEps64 < 1 := of_decide_eq_true h.symm
  exact le_of_lt (by exact_mod_cast hq)

private theorem or3S1Min64_pos : 0 < numerical64 or3S1Min64 := by
  have h := numerical64_less PortableTrig.zero64 or3S1Min64 or3Zero64_finite or3S1Min64_finite
  have hb : PortableTrig.zero64.less or3S1Min64 = true := by decide
  have h0 : numerical64 PortableTrig.zero64 = 0 := by decide
  rw [hb, h0] at h
  exact of_decide_eq_true h.symm

private theorem nonneg64_finite' {x : Binary64} (hx : Nonneg64 x) : x.Finite := by
  have hLt : x.bits.toNat < 0x7ff0000000000000 := hx
  change x.bits.toNat &&& 0x7fffffffffffffff < 0x7ff0000000000000
  have hLe : x.bits.toNat &&& 0x7fffffffffffffff ≤ x.bits.toNat := Nat.and_le_left
  omega

private theorem nonneg64_numerical_nonneg {x : Binary64} (hx : Nonneg64 x) :
    0 ≤ numerical64 x := by
  have hFin := nonneg64_finite' hx
  have h0 : numerical64 PortableTrig.zero64 = 0 := by decide
  rw [← h0, numerical64_order PortableTrig.zero64 x or3Zero64_finite hFin]
  have hLt : x.bits.toNat < 0x7ff0000000000000 := hx
  unfold Binary64.key
  have hZ : PortableTrig.zero64.bits = 0 := rfl
  have hPosX : (x.bits &&& 0x8000000000000000 != 0) = false := by
    have hAnd : (x.bits &&& 0x8000000000000000).toNat = 0 := by
      rw [UInt64.toNat_and]
      have hZero : ∀ n : Nat, n < 2 ^ 63 → n &&& 2 ^ 63 = 0 := by
        intro n hn
        apply Nat.eq_of_testBit_eq
        intro i
        rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
        by_cases hi : 63 = i
        · subst hi; simp [Nat.testBit_lt_two_pow hn]
        · simp [hi]
      exact hZero x.bits.toNat (by omega)
    have hEq0 : (x.bits &&& 0x8000000000000000) = 0 := UInt64.toNat_inj.mp hAnd
    rw [hEq0]; decide
  simp only [hZ, hPosX, Bool.false_eq_true, ↓reduceIte]
  have hZNeg : ((0 : UInt64) &&& 0x8000000000000000 != 0) = false := by decide
  simp only [hZNeg, Bool.false_eq_true, ↓reduceIte]
  exact Int.ofNat_le.mpr (Nat.zero_le _)

private theorem numerical64_le_maxFinite64' {x : Binary64} (hx : x.Finite) :
    numerical64 x ≤ numerical64 or3MaxFinite64 := by
  rw [numerical64_order x or3MaxFinite64 hx or3MaxFinite64_finite]
  change x.magnitude < 0x7ff0000000000000 at hx
  unfold Binary64.key or3MaxFinite64
  have hPosM : ((0x7fefffffffffffff : UInt64) &&& 0x8000000000000000 != 0) = false := by decide
  have hMaskM : ((0x7fefffffffffffff : UInt64).toNat &&& 0x7fffffffffffffff) =
      0x7fefffffffffffff := by decide
  by_cases hNeg : (x.bits &&& 0x8000000000000000 != 0) = true
  · simp only [hNeg, hPosM, Bool.false_eq_true, ↓reduceIte]; omega
  · simp only [hNeg, hPosM, Bool.false_eq_true, ↓reduceIte]
    have hMag : x.magnitude = x.bits.toNat &&& 0x7fffffffffffffff := rfl
    have hLtNat : x.bits.toNat &&& 0x7fffffffffffffff < 0x7ff0000000000000 := by
      rw [← hMag]; exact hx
    have hLeNat : x.bits.toNat &&& 0x7fffffffffffffff ≤
        (0x7fefffffffffffff : UInt64).toNat &&& 0x7fffffffffffffff := by
      rw [hMaskM]; omega
    exact Int.ofNat_le.mpr hLeNat

private theorem model_fits_of_pos_lt_pow1024 (u : Float.Model.UnpackedFloat)
    (hNorm : ModelNormalized Float.Model.Format.binary64 u)
    (hPos : (0 : ℝ) < (unpackedValue u : ℝ))
    (hLt : (unpackedValue u : ℝ) < (2 : ℝ) ^ (1024 : Int)) :
    ModelFits Float.Model.Format.binary64 u := by
  have hUFin : u.isFinite = true := model_normalized_finite Float.Model.Format.binary64 u hNorm
  cases hU : u with
  | notANumber => rw [hU] at hUFin; cases hUFin
  | infinity _ => rw [hU] at hUFin; cases hUFin
  | zero _ => trivial
  | finite s m e hp =>
    rw [hU] at hNorm hPos hLt
    unfold ModelFits
    have hExpBound : e ≤ 971 := by
      by_contra hGt
      push Not at hGt
      have hmGe : (2 : Nat) ^ Float.Model.Format.binary64.mantissaBitsWithoutImplicit ≤ m := by
        rcases hNorm with ⟨_, _, hNormM⟩
        rcases hNormM with hSubEq | hGe
        · change e = -1074 at hSubEq; omega
        · exact hGe
      have hPow : (2 : ℝ) ^ (52 : Int) ≤ (m : ℝ) := by
        have hm52 : (2 : Nat) ^ 52 ≤ m := hmGe
        rw [show (52 : Int) = ((52 : Nat) : Int) from rfl, zpow_natCast]
        exact_mod_cast hm52
      have hEGe : (972 : Int) ≤ e := by omega
      have hEPow : (2 : ℝ) ^ (972 : Int) ≤ (2 : ℝ) ^ e :=
        zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hEGe
      have hAbsVal : |(unpackedValue (Float.Model.UnpackedFloat.finite s m e hp) : ℝ)| =
          (m : ℝ) * (2 : ℝ) ^ e := by
        have hq := model_finite_abs s m e hp
        rw [← Rat.cast_abs, hq]; push_cast; rfl
      have hValGe : (2 : ℝ) ^ (1024 : Int) ≤
          |(unpackedValue (Float.Model.UnpackedFloat.finite s m e hp) : ℝ)| := by
        rw [hAbsVal]
        have hMul := mul_le_mul hPow hEPow (by positivity) (by positivity)
        have hComb :
            (2 : ℝ) ^ (52 : Int) * (2 : ℝ) ^ (972 : Int) = (2 : ℝ) ^ (1024 : Int) := by
          rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
        exact le_trans hComb.symm.le hMul
      rw [abs_of_pos hPos] at hValGe
      exact not_lt_of_ge hValGe hLt
    change (e + 1023 + 52).toNat + 1 < 2 ^ 11
    omega

private theorem or3MaxFinite64_eq :
    (numerical64 or3MaxFinite64 : ℝ) = ((2 ^ 53 - 1 : Nat) : ℝ) * (2 : ℝ) ^ (971 : Int) := by
  have hF := numerical64_fieldUnits or3MaxFinite64 or3MaxFinite64_finite
  rw [model_word64_sign] at hF
  have hSign :
      signCoefficient (if (or3MaxFinite64.bits &&& 0x8000000000000000 != 0) = true then
        Float.Model.UnpackedFloat.Sign.negative
      else Float.Model.UnpackedFloat.Sign.positive) = 1 := by decide
  have hMag : or3MaxFinite64.magnitude = 0x7fefffffffffffff := by decide
  have hUnits : fieldUnits 52 0x7fefffffffffffff = (2 ^ 53 - 1) * 2 ^ 2045 := by
    unfold fieldUnits
    have hDiv : 0x7fefffffffffffff / 2 ^ 52 = 2046 := by decide
    have hMod : 0x7fefffffffffffff % 2 ^ 52 = 2 ^ 52 - 1 := by decide
    have hNe : (2046 : Nat) ≠ 0 := by decide
    rw [hDiv, hMod, ite_eq_right_iff.mpr fun h => absurd h hNe]
    have hCoeff : 2 ^ 52 + (2 ^ 52 - 1) = 2 ^ 53 - 1 := by decide
    rw [hCoeff]
  have hNumQ :
      numerical64 or3MaxFinite64 = ((2 ^ 53 - 1 : Nat) : ℚ) * (2 : ℚ) ^ (971 : Int) := by
    rw [hF, hSign, hMag, one_mul, hUnits, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
      ← zpow_natCast (2 : ℚ) 2045, mul_assoc, ← zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0),
      show ((2045 : Nat) : Int) + (-1074 : Int) = 971 from rfl]
  rw [hNumQ, Rat.cast_mul, Rat.cast_natCast, Rat.cast_zpow, Rat.cast_ofNat]

private theorem or3MaxFinite64_lt_pow1024 :
    (numerical64 or3MaxFinite64 : ℝ) < (2 : ℝ) ^ (1024 : Int) := by
  rw [or3MaxFinite64_eq]
  have hLt : ((2 ^ 53 - 1 : Nat) : ℝ) < (2 : ℝ) ^ (53 : Int) := by norm_num
  have hMul := mul_lt_mul_of_pos_right hLt (zpow_pos (by norm_num : (0 : ℝ) < 2) (971 : Int))
  have hComb : (2 : ℝ) ^ (53 : Int) * (2 : ℝ) ^ (971 : Int) = (2 : ℝ) ^ (1024 : Int) := by
    rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), show (53 : Int) + 971 = 1024 from rfl]
  exact lt_of_lt_of_eq hMul hComb

private theorem roundNearestEven_or3MaxFinite64_add_one :
    roundNearestEven Float.Model.Format.binary64 ((numerical64 or3MaxFinite64 : ℝ) + 1) =
    (numerical64 or3MaxFinite64 : ℝ) := by
  set b : ℝ := (numerical64 or3MaxFinite64 : ℝ) + 1
  have hBVal : b = ((2 ^ 53 - 1 : Nat) : ℝ) * (2 : ℝ) ^ (971 : Int) + 1 := by
    dsimp only [b]; rw [or3MaxFinite64_eq]
  have h2Pow971Pos : (0 : ℝ) < (2 : ℝ) ^ (971 : Int) := zpow_pos (by norm_num) 971
  have h2Pow971Ge2 : (2 : ℝ) ≤ (2 : ℝ) ^ (971 : Int) := by
    have h := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : (1 : Int) ≤ 971)
    rw [zpow_one] at h; exact h
  have hLo : (2 : ℝ) ^ (1023 : Int) ≤ b := by
    rw [hBVal]
    have h52 : (2 : ℝ) ^ (52 : Int) ≤ ((2 ^ 53 - 1 : Nat) : ℝ) := by norm_num
    have hMul := mul_le_mul_of_nonneg_right h52 h2Pow971Pos.le
    have hComb : (2 : ℝ) ^ (52 : Int) * (2 : ℝ) ^ (971 : Int) = (2 : ℝ) ^ (1023 : Int) := by
      rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), show (52 : Int) + 971 = 1023 from rfl]
    rw [hComb] at hMul
    exact le_trans hMul (le_add_of_nonneg_right zero_le_one)
  have hHi : b < (2 : ℝ) ^ (1024 : Int) := by
    rw [hBVal]
    have hEq : ((2 ^ 53 - 1 : Nat) : ℝ) = (2 : ℝ) ^ (53 : Int) - 1 := by norm_num
    rw [hEq, sub_mul, one_mul]
    have hComb : (2 : ℝ) ^ (53 : Int) * (2 : ℝ) ^ (971 : Int) = (2 : ℝ) ^ (1024 : Int) := by
      rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), show (53 : Int) + 971 = 1024 from rfl]
    rw [hComb]
    have h1Lt : (1 : ℝ) < (2 : ℝ) ^ (971 : Int) := lt_of_lt_of_le (by norm_num) h2Pow971Ge2
    have hSub : (2 : ℝ) ^ (1024 : Int) - (2 : ℝ) ^ (971 : Int) + 1 =
        (2 : ℝ) ^ (1024 : Int) - ((2 : ℝ) ^ (971 : Int) - 1) := by ring
    rw [hSub]
    exact sub_lt_self _ (sub_pos.mpr h1Lt)
  have hBPos : 0 < b := lt_of_lt_of_le (zpow_pos (by norm_num) 1023) hLo
  have hBNe : b ≠ 0 := ne_of_gt hBPos
  have hBin : binade b = 1023 :=
    binade_eq_of_bounds b 1023 (by rw [abs_of_pos hBPos]; exact hLo)
      (by rw [abs_of_pos hBPos]; exact hHi)
  have hCexp : cexp Float.Model.Format.binary64 b = 971 := by
    unfold cexp
    rw [ite_eq_right_iff.mpr fun h => absurd h hBNe, hBin]
    decide
  have hScaled : b * (2 : ℝ) ^ (-971 : Int) =
      (((2 ^ 53 - 1 : Nat) : Int) : ℝ) + (2 : ℝ) ^ (-971 : Int) := by
    rw [hBVal, add_mul, one_mul, mul_assoc, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
      show (971 : Int) + (-971 : Int) = 0 from rfl, zpow_zero, mul_one, Int.cast_natCast]
  have hTinyPos : (0 : ℝ) < (2 : ℝ) ^ (-971 : Int) := zpow_pos (by norm_num) (-971)
  have hTinyLtHalf : (2 : ℝ) ^ (-971 : Int) < 1 / 2 := by
    have h := zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) (by omega : (-971 : Int) < -1)
    simpa [zpow_neg_one] using h
  have hFloor : ⌊b * (2 : ℝ) ^ (-971 : Int)⌋ = ((2 ^ 53 - 1 : Nat) : Int) := by
    rw [hScaled, Int.floor_eq_iff]; constructor <;> linarith
  have hFrac :
      b * (2 : ℝ) ^ (-971 : Int) - (⌊b * (2 : ℝ) ^ (-971 : Int)⌋ : ℝ) < 1 / 2 := by
    rw [hFloor, hScaled]; linarith
  unfold roundNearestEven
  rw [hCexp, nearestEvenInt_eq_floor_of_frac_lt_half _ hFrac, hFloor, Int.cast_natCast,
    or3MaxFinite64_eq]

private theorem binary64_add_small_pos_finite_and_ge (x c : Binary64)
    (hxFin : x.Finite) (hxNn : 0 ≤ numerical64 x)
    (hcFin : c.Finite) (hcPos : 0 < numerical64 c)
    (hSumLe :
      (numerical64 x : ℝ) + (numerical64 c : ℝ) ≤ (numerical64 or3MaxFinite64 : ℝ) + 1) :
    (or2Add64 x c).Finite ∧
    numerical64 c ≤ numerical64 (or2Add64 x c) ∧
    0 < numerical64 (or2Add64 x c) := by
  have hxNnR : (0 : ℝ) ≤ (numerical64 x : ℝ) := by exact_mod_cast hxNn
  have hcSelf : roundNearestEven Float.Model.Format.binary64 (numerical64 c : ℝ) =
      (numerical64 c : ℝ) :=
    roundNearestEven_exact64 c hcFin
  have hRneLo : (numerical64 c : ℝ) ≤
      roundNearestEven Float.Model.Format.binary64
        ((numerical64 x : ℝ) + (numerical64 c : ℝ)) := by
    rw [← hcSelf]
    exact roundNearestEven_mono Float.Model.Format.binary64 (by linarith)
  have hRneHi : roundNearestEven Float.Model.Format.binary64
      ((numerical64 x : ℝ) + (numerical64 c : ℝ)) ≤ (numerical64 or3MaxFinite64 : ℝ) := by
    rw [← roundNearestEven_or3MaxFinite64_add_one]
    exact roundNearestEven_mono Float.Model.Format.binary64 hSumLe
  have hLn := (canonical64 x hxFin).2.1
  have hRn := (canonical64 c hcFin).2.1
  let u := Float.Model.UnpackedFloat.add Float.Model.Format.binary64 (decoded64 x) (decoded64 c)
  have hNorm : ModelNormalized Float.Model.Format.binary64 u :=
    model_add_normalized Float.Model.Format.binary64 _ _ hLn hRn
  have hVal : (unpackedValue u : ℝ) =
      roundNearestEven Float.Model.Format.binary64
        ((numerical64 x : ℝ) + (numerical64 c : ℝ)) :=
    unpackedValue_add_roundNearestEven Float.Model.Format.binary64 _ _ hLn hRn
  have hcPosR : (0 : ℝ) < (numerical64 c : ℝ) := by exact_mod_cast hcPos
  have hFits : ModelFits Float.Model.Format.binary64 u :=
    model_fits_of_pos_lt_pow1024 u hNorm
      (lt_of_lt_of_le hcPosR (hVal ▸ hRneLo))
      (lt_of_le_of_lt (hVal ▸ hRneHi) or3MaxFinite64_lt_pow1024)
  have hAddFin : (x.add c).Finite := by
    have hDec : decoded64 (x.add c) = u := model_add64_decoded x c hxFin hcFin hNorm hFits
    exact (model_decoded64_finite _).mp
      (hDec ▸ model_normalized_finite Float.Model.Format.binary64 u hNorm)
  have hAdmitEq : or2Add64 x c = x.add c := rfl
  have hAddEq := binary64_add_roundNearestEven x c hxFin hcFin hAddFin
  have hGeR : (numerical64 c : ℝ) ≤ (numerical64 (or2Add64 x c) : ℝ) := by
    rw [hAdmitEq, hAddEq]; exact hRneLo
  have hGeQ : numerical64 c ≤ numerical64 (or2Add64 x c) := by exact_mod_cast hGeR
  exact ⟨hAdmitEq ▸ hAddFin, hGeQ, lt_of_lt_of_le hcPos hGeQ⟩

private theorem rewardReliability_denom_guards (rVar : Binary32) :
    let denom := or2Add64 PortableTrig.one64 (or2Mul64 or3Four64 (or2Widen (or2AdmitNonneg32 rVar)))
    denom.Finite ∧ 1 ≤ numerical64 denom ∧ 0 < numerical64 denom ∧
      numerical64 denom ≠ 0 := by
  let rv := flushSub32 (or2AdmitNonneg32 rVar)
  have hRvNn : Nonneg32 rv := by
    dsimp only [rv]
    unfold flushSub32
    split
    · exact or2Zero32_nonneg
    · exact or2AdmitNonneg32_nonneg rVar
  have hRvFin : rv.Finite := by
    have hLt : rv.bits.toNat < 0x7f800000 := hRvNn
    change rv.bits.toNat &&& 0x7fffffff < 0x7f800000
    have hLe : rv.bits.toNat &&& 0x7fffffff ≤ rv.bits.toNat := Nat.and_le_left
    omega
  have hRvNotNeg : ¬rv.Negative := by
    have hLt : rv.bits.toNat < 0x7f800000 := hRvNn
    unfold Binary32.Negative
    omega
  have hRvGe0 : 0 ≤ numerical32 rv := by
    have h0 : numerical32 Binary32.zero = 0 := by decide
    rw [← h0, numerical32_order Binary32.zero rv (by decide) hRvFin]
    unfold Binary32.key
    have hZNotNeg : ¬Binary32.zero.Negative := by decide
    simp only [hZNotNeg, hRvNotNeg, ↓reduceIte]
    exact Int.ofNat_le.mpr (Nat.zero_le _)
  have hRvLeMax : numerical32 rv ≤ numerical32 or3MaxFinite32 := by
    rw [numerical32_order rv or3MaxFinite32 hRvFin or3MaxFinite32_finite]
    have hLt : rv.bits.toNat < 0x7f800000 := hRvNn
    unfold Binary32.key
    have hMNotNeg : ¬or3MaxFinite32.Negative := by decide
    simp only [hRvNotNeg, hMNotNeg, ↓reduceIte]
    have hMagM : or3MaxFinite32.magnitude = 0x7f7fffff := by decide
    have hMagRv : rv.magnitude ≤ rv.bits.toNat := Nat.and_le_left
    rw [hMagM]
    exact Int.ofNat_le.mpr (by omega)
  have hMax32Lt : (numerical32 or3MaxFinite32 : ℝ) < (2 : ℝ) ^ (128 : Int) := by
    have hWFin : (Conversion.widen or3MaxFinite32).Finite :=
      Conversion.widen_finite or3MaxFinite32 or3MaxFinite32_finite
    have hWVal : numerical64 (Conversion.widen or3MaxFinite32) = numerical32 or3MaxFinite32 :=
      numerical_widen_exact or3MaxFinite32 or3MaxFinite32_finite
    let pow128 : Binary64 := ⟨0x47f0000000000000⟩
    have hPFin : pow128.Finite := by decide
    have hLess : (Conversion.widen or3MaxFinite32).less pow128 = true := by decide
    have hLtQ : numerical64 (Conversion.widen or3MaxFinite32) < numerical64 pow128 := by
      rw [numerical64_less _ _ hWFin hPFin] at hLess
      exact of_decide_eq_true hLess
    have hPowVal : numerical64 pow128 = (2 : ℚ) ^ (128 : Int) := by
      have hF := numerical64_fieldUnits pow128 hPFin
      rw [model_word64_sign] at hF
      have hSign : signCoefficient
          (if (pow128.bits &&& 0x8000000000000000 != 0) = true then
            Float.Model.UnpackedFloat.Sign.negative
          else Float.Model.UnpackedFloat.Sign.positive) = 1 := by
        decide
      have hMag : pow128.magnitude = 0x47f0000000000000 := by decide
      have hUnits : fieldUnits 52 0x47f0000000000000 = 2 ^ 52 * 2 ^ 1150 := by
        unfold fieldUnits
        have hDiv : 0x47f0000000000000 / 2 ^ 52 = 1151 := by decide
        have hMod : 0x47f0000000000000 % 2 ^ 52 = 0 := by decide
        have hNe : (1151 : Nat) ≠ 0 := by decide
        rw [hDiv, hMod, ite_eq_right_iff.mpr fun h => absurd h hNe, Nat.add_zero]
      rw [hF, hSign, hMag, one_mul, hUnits, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
        Nat.cast_ofNat, ← zpow_natCast (2 : ℚ) 52, ← zpow_natCast (2 : ℚ) 1150,
        ← zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0),
        ← zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]
      rfl
    rw [hWVal, hPowVal] at hLtQ
    have hR := Rat.cast_lt (K := ℝ).mpr hLtQ
    simpa only [Rat.cast_zpow, Rat.cast_ofNat] using hR
  let wv := or2Widen (or2AdmitNonneg32 rVar)
  have hwEq : wv = Conversion.widen rv := rfl
  have hwFin : wv.Finite := hwEq ▸ Conversion.widen_finite rv hRvFin
  have hwVal : numerical64 wv = numerical32 rv := hwEq ▸ numerical_widen_exact rv hRvFin
  have hwGe0 : 0 ≤ numerical64 wv := hwVal ▸ hRvGe0
  have hwLt : (numerical64 wv : ℝ) < (2 : ℝ) ^ (128 : Int) := by
    have hLeR : (numerical64 wv : ℝ) ≤ (numerical32 or3MaxFinite32 : ℝ) := by
      rw [hwVal]; exact_mod_cast hRvLeMax
    exact lt_of_le_of_lt hLeR hMax32Lt
  let prod := or2Mul64 or3Four64 wv
  have hProdFin : prod.Finite ∧ 0 ≤ numerical64 prod ∧
      (numerical64 prod : ℝ) ≤ (2 : ℝ) ^ (131 : Int) := by
    have hMulFin : (or3Four64.mul wv).Finite ∧ 0 ≤ numerical64 (or3Four64.mul wv) ∧
        (numerical64 (or3Four64.mul wv) : ℝ) ≤ (2 : ℝ) ^ (131 : Int) := by
      have hLn := (canonical64 or3Four64 or3Four64_finite).2.1
      have hRn := (canonical64 wv hwFin).2.1
      let u := Float.Model.UnpackedFloat.mul Float.Model.Format.binary64
        (decoded64 or3Four64) (decoded64 wv)
      have hNorm : ModelNormalized Float.Model.Format.binary64 u :=
        model_mul_normalized Float.Model.Format.binary64 _ _ hLn hRn
      have hVal : (unpackedValue u : ℝ) =
          roundNearestEven Float.Model.Format.binary64
            ((numerical64 or3Four64 : ℝ) * (numerical64 wv : ℝ)) :=
        unpackedValue_mul_roundNearestEven Float.Model.Format.binary64 _ _ hLn hRn
      have hExNn : (0 : ℝ) ≤ (numerical64 or3Four64 : ℝ) * (numerical64 wv : ℝ) := by
        rw [or3Four64_val]; exact mul_nonneg (by norm_num) (by exact_mod_cast hwGe0)
      have hExLt :
          (numerical64 or3Four64 : ℝ) * (numerical64 wv : ℝ) ≤ (2 : ℝ) ^ (130 : Int) := by
        rw [or3Four64_val, Rat.cast_ofNat]
        have h4 : (4 : ℝ) * (2 : ℝ) ^ (128 : Int) = (2 : ℝ) ^ (130 : Int) := by
          rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : Int) by norm_num,
            ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), show (2 : Int) + 128 = 130 from rfl]
        linarith
      have hRneNn : (0 : ℝ) ≤ (unpackedValue u : ℝ) := by
        rw [hVal, ← roundNearestEven_zero Float.Model.Format.binary64]
        exact roundNearestEven_mono Float.Model.Format.binary64 hExNn
      have hPow131Exact : roundNearestEven Float.Model.Format.binary64 ((2 : ℝ) ^ (131 : Int)) =
          (2 : ℝ) ^ (131 : Int) := by
        have h := roundNearestEven_dyadic_exact Float.Model.Format.binary64 1 131
          (by decide) (by decide)
        simpa using h
      have hRneHi : (unpackedValue u : ℝ) ≤ (2 : ℝ) ^ (131 : Int) := by
        rw [hVal, ← hPow131Exact]
        have h130Le : (2 : ℝ) ^ (130 : Int) ≤ (2 : ℝ) ^ (131 : Int) :=
          zpow_le_zpow_right₀ (by norm_num) (by omega)
        exact roundNearestEven_mono Float.Model.Format.binary64 (le_trans hExLt h130Le)
      have hFits : ModelFits Float.Model.Format.binary64 u := by
        by_cases hPos : (0 : ℝ) < (unpackedValue u : ℝ)
        · have hLt1024 : (2 : ℝ) ^ (131 : Int) < (2 : ℝ) ^ (1024 : Int) :=
            zpow_lt_zpow_right₀ (by norm_num) (by omega)
          exact model_fits_of_pos_lt_pow1024 u hNorm hPos (lt_of_le_of_lt hRneHi hLt1024)
        · have hZero : (unpackedValue u : ℝ) = 0 := le_antisymm (not_lt.mp hPos) hRneNn
          cases hU : u with
          | notANumber =>
            have hF := model_normalized_finite Float.Model.Format.binary64 u hNorm
            rw [hU] at hF; cases hF
          | infinity _ =>
            have hF := model_normalized_finite Float.Model.Format.binary64 u hNorm
            rw [hU] at hF; cases hF
          | zero _ => trivial
          | finite s m e hp =>
            rw [hU] at hZero
            have hNz : (unpackedValue (Float.Model.UnpackedFloat.finite s m e hp) : ℝ) ≠ 0 := by
              have hAbs := model_finite_abs s m e hp
              intro hz
              rw [← Rat.cast_zero (α := ℝ)] at hz
              have hQ0 : unpackedValue (Float.Model.UnpackedFloat.finite s m e hp) = 0 :=
                (Rat.cast_inj (α := ℝ)).mp hz
              rw [hQ0, abs_zero] at hAbs
              have hmPos : (0 : ℚ) < (m : ℚ) := Nat.cast_pos.mpr hp
              have hP := mul_pos hmPos (zpow_pos (by norm_num : (0 : ℚ) < 2) e)
              linarith
            exact absurd hZero hNz
      have hFin : (or3Four64.mul wv).Finite := by
        have hDec : decoded64 (or3Four64.mul wv) = u :=
          model_mul64_decoded or3Four64 wv or3Four64_finite hwFin hNorm hFits
        exact (model_decoded64_finite _).mp
          (hDec ▸ model_normalized_finite Float.Model.Format.binary64 u hNorm)
      have hEq := binary64_mul_roundNearestEven or3Four64 wv or3Four64_finite hwFin hFin
      refine ⟨hFin, ?_, ?_⟩
      · have hR : (0 : ℝ) ≤ (numerical64 (or3Four64.mul wv) : ℝ) := by
          rw [hEq, ← hVal]; exact hRneNn
        exact_mod_cast hR
      · rw [hEq, ← hVal]; exact hRneHi
    have hZeroCase : PortableTrig.zero64.Finite ∧ 0 ≤ numerical64 PortableTrig.zero64 ∧
        (numerical64 PortableTrig.zero64 : ℝ) ≤ (2 : ℝ) ^ (131 : Int) := by
      have h0 : numerical64 PortableTrig.zero64 = 0 := by decide
      refine ⟨or3Zero64_finite, by rw [h0], ?_⟩
      rw [h0, Rat.cast_zero]
      exact zpow_nonneg (by norm_num) _
    dsimp only [prod]
    unfold or2Mul64
    dsimp only
    split
    · exact hZeroCase
    · split
      · exact hZeroCase
      · exact hMulFin
  have hAddComm : or2Add64 PortableTrig.one64 prod = or2Add64 prod PortableTrig.one64 := by
    change PortableTrig.one64.add prod = prod.add PortableTrig.one64
    have hSumLe : (numerical64 prod : ℝ) + (numerical64 PortableTrig.one64 : ℝ) ≤
        (numerical64 or3MaxFinite64 : ℝ) + 1 := by
      have hLe := numerical64_le_maxFinite64' hProdFin.1
      rw [or3One64_val, Rat.cast_one]
      have hLeR : (numerical64 prod : ℝ) ≤ (numerical64 or3MaxFinite64 : ℝ) := by
        exact_mod_cast hLe
      linarith
    have hA := binary64_add_small_pos_finite_and_ge prod PortableTrig.one64 hProdFin.1 hProdFin.2.1
      or3One64_finite (by rw [or3One64_val]; norm_num) hSumLe
    have hB : (PortableTrig.one64.add prod).Finite := by
      have hLn := (canonical64 PortableTrig.one64 or3One64_finite).2.1
      have hRn := (canonical64 prod hProdFin.1).2.1
      let u := Float.Model.UnpackedFloat.add Float.Model.Format.binary64
        (decoded64 PortableTrig.one64) (decoded64 prod)
      have hNorm := model_add_normalized Float.Model.Format.binary64 _ _ hLn hRn
      have hVal : (unpackedValue u : ℝ) =
          roundNearestEven Float.Model.Format.binary64
            ((numerical64 PortableTrig.one64 : ℝ) + (numerical64 prod : ℝ)) :=
        unpackedValue_add_roundNearestEven Float.Model.Format.binary64 _ _ hLn hRn
      have hOneRne : roundNearestEven Float.Model.Format.binary64 (1 : ℝ) = 1 := by
        have h := roundNearestEven_exact64 PortableTrig.one64 or3One64_finite
        rwa [or3One64_val, Rat.cast_one] at h
      have hRneLo : (1 : ℝ) ≤ (unpackedValue u : ℝ) := by
        rw [hVal, or3One64_val, Rat.cast_one, ← hOneRne]
        have hNnR : (0 : ℝ) ≤ (numerical64 prod : ℝ) := by exact_mod_cast hProdFin.2.1
        exact roundNearestEven_mono Float.Model.Format.binary64 (by linarith)
      have hRneHi : (unpackedValue u : ℝ) ≤ (numerical64 or3MaxFinite64 : ℝ) := by
        rw [hVal, ← roundNearestEven_or3MaxFinite64_add_one]
        exact roundNearestEven_mono Float.Model.Format.binary64 (by linarith)
      have hFits := model_fits_of_pos_lt_pow1024 u hNorm (lt_of_lt_of_le zero_lt_one hRneLo)
        (lt_of_le_of_lt hRneHi or3MaxFinite64_lt_pow1024)
      have hDec :=
        model_add64_decoded PortableTrig.one64 prod or3One64_finite hProdFin.1 hNorm hFits
      exact (model_decoded64_finite _).mp
        (hDec ▸ model_normalized_finite Float.Model.Format.binary64 u hNorm)
    have hVal1 :=
      binary64_add_roundNearestEven PortableTrig.one64 prod or3One64_finite hProdFin.1 hB
    have hVal2 :=
      binary64_add_roundNearestEven prod PortableTrig.one64 hProdFin.1 or3One64_finite hA.1
    rw [add_comm] at hVal1
    have hNumEq : numerical64 (PortableTrig.one64.add prod) =
        numerical64 (prod.add PortableTrig.one64) :=
      (Rat.cast_inj (α := ℝ)).mp (hVal1.trans hVal2.symm)
    have hPos1 : 0 < numerical64 (PortableTrig.one64.add prod) := by
      rw [hNumEq]; exact hA.2.2
    have hOrd1 := (numerical64_order (PortableTrig.one64.add prod)
      (prod.add PortableTrig.one64) hB hA.1).mp (le_of_eq hNumEq)
    have hOrd2 := (numerical64_order (prod.add PortableTrig.one64)
      (PortableTrig.one64.add prod) hA.1 hB).mp (le_of_eq hNumEq.symm)
    have hKeyEq : (PortableTrig.one64.add prod).key = (prod.add PortableTrig.one64).key :=
      le_antisymm hOrd1 hOrd2
    have hNotNeg : ∀ z : Binary64, z.Finite → 0 < numerical64 z →
        (z.bits &&& 0x8000000000000000 != 0) = false := by
      intro z hzFin hzPos
      by_contra hNeg
      have hNegT : (z.bits &&& 0x8000000000000000 != 0) = true := by
        cases hB' : (z.bits &&& 0x8000000000000000 != 0)
        · exact absurd hB' hNeg
        · rfl
      have hF := numerical64_fieldUnits z hzFin
      rw [model_word64_sign, ite_eq_left hNegT] at hF
      simp only [signCoefficient, neg_mul, one_mul] at hF
      have hNn : (0 : ℚ) ≤ (fieldUnits 52 z.magnitude : ℚ) * (2 : ℚ) ^ (-1074 : Int) :=
        mul_nonneg (Nat.cast_nonneg _) (zpow_nonneg (by norm_num) _)
      linarith
    have hN1 := hNotNeg _ hB hPos1
    have hN2 : ((prod.add PortableTrig.one64).bits &&& 0x8000000000000000 != 0) = false :=
      hNotNeg _ hA.1 hA.2.2
    unfold Binary64.key at hKeyEq
    simp only [hN1, hN2, Bool.false_eq_true, ↓reduceIte] at hKeyEq
    have hMagEq : (PortableTrig.one64.add prod).bits.toNat &&& 0x7fffffffffffffff =
        (prod.add PortableTrig.one64).bits.toNat &&& 0x7fffffffffffffff := Int.ofNat.inj hKeyEq
    have hTopZero : ∀ z : Binary64, (z.bits &&& 0x8000000000000000 != 0) = false →
        z.bits.toNat &&& 0x7fffffffffffffff = z.bits.toNat := by
      intro z hz
      have hAnd0 : z.bits &&& 0x8000000000000000 = 0 := by
        simpa [bne_iff_ne] using hz
      have hBit63 : (z.bits.toNat &&& 2 ^ 63) = 0 := congrArg UInt64.toNat hAnd0
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_and]
      by_cases hi : i < 63
      · have hMask : (0x7fffffffffffffff : Nat).testBit i = true := by
          have : (0x7fffffffffffffff : Nat) = 2 ^ 63 - 1 := rfl
          rw [this, Nat.testBit_two_pow_sub_one]; exact decide_eq_true hi
        rw [hMask, Bool.and_true]
      · by_cases hi63 : i = 63
        · subst hi63
          have hT : (z.bits.toNat &&& 2 ^ 63).testBit 63 = false := by rw [hBit63]; rfl
          rw [Nat.testBit_and, Nat.testBit_two_pow_self, Bool.and_true] at hT
          rw [hT, Bool.false_and]
        · have hLt : z.bits.toNat < 2 ^ 64 := z.bits.toNat_lt
          have hGe : 64 ≤ i := by omega
          have hOut : z.bits.toNat.testBit i = false :=
            Nat.testBit_lt_two_pow (lt_of_lt_of_le hLt (Nat.pow_le_pow_right (by omega) hGe))
          rw [hOut, Bool.false_and]
    rw [hTopZero _ hN1, hTopZero _ hN2] at hMagEq
    cases h1 : PortableTrig.one64.add prod
    cases h2 : prod.add PortableTrig.one64
    rw [h1, h2] at hMagEq
    exact congrArg Binary64.mk (UInt64.toNat_inj.mp hMagEq)
  have hSumLe : (numerical64 prod : ℝ) + (numerical64 PortableTrig.one64 : ℝ) ≤
      (numerical64 or3MaxFinite64 : ℝ) + 1 := by
    have hLe := numerical64_le_maxFinite64' hProdFin.1
    rw [or3One64_val, Rat.cast_one]
    have hLeR : (numerical64 prod : ℝ) ≤ (numerical64 or3MaxFinite64 : ℝ) := by
      exact_mod_cast hLe
    linarith
  have hRes := binary64_add_small_pos_finite_and_ge prod PortableTrig.one64 hProdFin.1 hProdFin.2.1
    or3One64_finite (by rw [or3One64_val]; norm_num) hSumLe
  rw [or3One64_val] at hRes
  change (or2Add64 PortableTrig.one64 prod).Finite ∧
    1 ≤ numerical64 (or2Add64 PortableTrig.one64 prod) ∧
    0 < numerical64 (or2Add64 PortableTrig.one64 prod) ∧
    numerical64 (or2Add64 PortableTrig.one64 prod) ≠ 0
  rw [hAddComm]
  exact ⟨hRes.1, hRes.2.1, hRes.2.2, ne_of_gt hRes.2.2⟩

private theorem or2Div64_finite_of_bound (a b : Binary64) (haFin : a.Finite) (hbFin : b.Finite)
    (hbNe : numerical64 b ≠ 0) (hBound : |numerical64 a / numerical64 b| ≤ 65536) :
    (or2Div64 a b).Finite := by
  unfold or2Div64
  dsimp only
  split
  · exact or3Zero64_finite
  · split
    · exact or3Zero64_finite
    · exact (binary64_div_finite_error a b haFin hbFin hbNe hBound).1

private theorem nonneg32_finite' {x : Binary32} (hx : Nonneg32 x) : x.Finite := by
  have hLt : x.bits.toNat < 0x7f800000 := hx
  change x.bits.toNat &&& 0x7fffffff < 0x7f800000
  have hLe : x.bits.toNat &&& 0x7fffffff ≤ x.bits.toNat := Nat.and_le_left
  omega

private theorem getB64_nonneg {arr : Array Binary64} (hAll : Or2ArrayAll Nonneg64 arr)
    (idx : Nat) : Nonneg64 (getB64 arr idx) := by
  unfold getB64
  split
  · exact hAll idx ‹_›
  · exact or2Zero64_nonneg

private theorem policyPiCounts_bounds {maxActions : Word.Count} (qVals : Array Binary32)
    (mask : ActionMask maxActions) (qMax : Binary32) :
    let cnt := (policyPiCountsCosted qVals mask qMax).val
    1 ≤ cnt.nLegal ∧ cnt.nLegal ≤ maxActions.word.toNat ∧ cnt.nTied ≤ cnt.nLegal := by
  dsimp only
  obtain ⟨a0, ha0⟩ := mask.nonempty
  suffices hInv :
      let cnt := (policyPiCountsCosted qVals mask qMax).val
      cnt.nLegal ≤ maxActions.word.toNat ∧ cnt.nTied ≤ cnt.nLegal ∧
      (a0.val < maxActions.word.toNat → 1 ≤ cnt.nLegal) from
    ⟨hInv.2.2 a0.isLt, hInv.1, hInv.2.1⟩
  dsimp only
  unfold policyPiCountsCosted
  refine or3FoldNatCosted_inv
    (fun k (acc : PolicyPiCounts) =>
      acc.nLegal ≤ k ∧ acc.nTied ≤ acc.nLegal ∧ (a0.val < k → 1 ≤ acc.nLegal))
    maxActions.word.toNat (PolicyPiCounts.mk 0 0) _
    ⟨Nat.le_refl 0, Nat.le_refl 0, fun h => absurd h (Nat.not_lt_zero _)⟩ ?_
  intro k acc hk ⟨hL, hT, hA⟩
  rw [CostedWith.op_val]
  simp only [hk, ↓reduceDIte]
  cases hAl : mask.allowed[k]'hk
  · simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨by omega, hT, fun hLt => ?_⟩
    by_cases hEq : a0.val = k
    · exfalso
      have hFin : a0 = ⟨k, hk⟩ := Fin.ext hEq
      rw [hFin] at ha0
      exact Bool.false_ne_true (hAl.symm.trans ha0)
    · exact hA (by omega)
  · simp only [↓reduceIte]
    split
    · exact ⟨by omega, by omega, fun _ => by omega⟩
    · exact ⟨by omega, by omega, fun _ => by omega⟩

private theorem smallNat_toBinary64_guards {n : Nat} (hnLo : 1 ≤ n) (hnHi : n ≤ 4096) :
    let d := Binary64.ofUInt64 n.toUInt64
    d.Finite ∧ numerical64 d = (n : ℚ) ∧ 0 < numerical64 d ∧ numerical64 d ≠ 0 := by
  have hNat : n.toUInt64.toNat = n := by
    rw [UInt64.toNat_ofNat']; omega
  have hSmall : n.toUInt64.toNat < 2 ^ 53 := by omega
  have hFin : (Binary64.ofUInt64 n.toUInt64).Finite :=
    Nat.lt_of_le_of_lt Nat.and_le_left (ofUInt64_word_bound n.toUInt64 hSmall)
  have hVal : numerical64 (Binary64.ofUInt64 n.toUInt64) = (n : ℚ) := by
    rw [numerical64_ofUInt64 n.toUInt64 hSmall, hNat]
  have hPos : 0 < numerical64 (Binary64.ofUInt64 n.toUInt64) := by
    rw [hVal]; exact Nat.cast_pos.mpr (by omega)
  exact ⟨hFin, hVal, hPos, ne_of_gt hPos⟩

private theorem updatePlannerReward_preserves_wf' (w : WireInterface) (wfStep : UInt64)
    (nodes : Or3GraphNodes) (edges : Or3GraphEdges) (prevScal : Array Binary32)
    (prevNode : UInt16) (ei : Nat) (stepIdx : UInt64) (rewNorm : Binary32)
    (hN : Or3NodesWellFormed w wfStep nodes) (hE : Or3EdgesWellFormed w edges) :
    let rw := (updatePlannerRewardCosted (Or3Config.forWire w) nodes edges prevScal prevNode
      ei stepIdx rewNorm).val
    Or3NodesWellFormed w wfStep rw.1 ∧ Or3EdgesWellFormed w rw.2 := by
  dsimp only
  unfold updatePlannerRewardCosted
  rw [CostedWith.ite_val]
  split
  · rw [CostedWith.op_val]; exact ⟨hN, hE⟩
  · rw [or3CostedBind_val, or3CostedBind_val, CostedWith.op_val]
    have hN2 : ∀ (v : Binary32), Nonneg32 v →
        Or3NodesWellFormed w wfStep
          (if 2 ≤ (satIncVisit (getU8 edges.edgeVisits ei)).toNat
           then { nodes with nodeRVar := setB32 nodes.nodeRVar prevNode.toNat v }
           else nodes) := by
      intro v hv
      split
      · exact { hN with
          nodeRVarSize := (setB32_size _ _ _).trans hN.nodeRVarSize
          nodeRVarNonneg := or2ArrayAll_setB32 hN.nodeRVarNonneg _ hv }
      · exact hN
    have hRs :
        ∀ (stepRs : Binary64),
        let rs' := (CostedWith.ite (decide (0 < (Or3Config.forWire w).scalCount))
          (fun _ => updateEdgeRsCosted (Or3Config.forWire w).scalCount
            (ei * (Or3Config.forWire w).scalCount) edges.edgeRs prevScal stepRs)
          (fun _ => CostedWith.op .edgeUpdate edges.edgeRs)).val
        rs'.size = nEdgesFor w.iface.maxActions.word.toNat * scalCountFor w ∧
        Or2ArrayAll Binary32.Finite rs' := by
      intro stepRs
      rw [CostedWith.ite_val]
      split
      · unfold updateEdgeRsCosted
        exact or3FoldNatCosted_const_inv
          (fun arr : Array Binary32 =>
            arr.size = nEdgesFor w.iface.maxActions.word.toNat * scalCountFor w ∧
            Or2ArrayAll Binary32.Finite arr)
          (Or3Config.forWire w).scalCount edges.edgeRs _ ⟨hE.edgeRsSize, hE.edgeRsFinite⟩
          (fun _ arr _ ⟨hS, hFi⟩ => by
            rw [CostedWith.op_val]
            split
            · exact ⟨hS, hFi⟩
            · exact ⟨(setB32_size _ _ _).trans hS,
                or2ArrayAll_setB32 hFi _ (or3ProjectTd_finite _)⟩)
      · rw [CostedWith.op_val]; exact ⟨hE.edgeRsSize, hE.edgeRsFinite⟩
    exact ⟨hN2 _ (or2AdmitNonneg32_nonneg _),
      { hE with
        edgeVisitsSize := (setU8_size _ _ _).trans hE.edgeVisitsSize
        edgeVisitsValid := or3ArrayAll_setU8 hE.edgeVisitsValid _ (satIncVisit_le _)
        edgeLastStepSize := (setU64_size _ _ _).trans hE.edgeLastStepSize
        edgeR0Size := (setB32_size _ _ _).trans hE.edgeR0Size
        edgeR0Finite := or2ArrayAll_setB32 hE.edgeR0Finite _ (or3ProjectTd_finite _)
        edgeRVarSize := (setB32_size _ _ _).trans hE.edgeRVarSize
        edgeRVarNonneg := or2ArrayAll_setB32 hE.edgeRVarNonneg _ (or2AdmitNonneg32_nonneg _)
        edgeRsSize := (hRs _).1
        edgeRsFinite := (hRs _).2 }⟩

theorem Or3_zeroFlags_domainGuards :
    (∀ (w : WireInterface) (qVals : Array Binary32) (mask : ActionMask w.iface.maxActions),
      let qMax := (policyPiQMaxCosted qVals mask (or3FirstLegalCosted mask).val.val).val
      let cnt := (policyPiCountsCosted qVals mask qMax).val
      let dL := Binary64.ofUInt64 cnt.nLegal.toUInt64
      let pi := (recordPolicyPiCosted qVals mask).val
      1 ≤ cnt.nLegal ∧ cnt.nLegal ≤ w.iface.maxActions.word.toNat ∧
      cnt.nTied ≤ cnt.nLegal ∧
      dL.Finite ∧ numerical64 dL = (cnt.nLegal : ℚ) ∧
      0 < numerical64 dL ∧ numerical64 dL ≠ 0 ∧
      (0 < cnt.nTied →
        let dT := Binary64.ofUInt64 cnt.nTied.toUInt64
        dT.Finite ∧ numerical64 dT = (cnt.nTied : ℚ) ∧
        0 < numerical64 dT ∧ numerical64 dT ≠ 0) ∧
      pi.size = w.iface.maxActions.word.toNat ∧ Or2ArrayAll Nonneg64 pi) ∧
    (∀ (actCount aBase pa a : Nat) (evtO evtE prevPi : Array Binary64),
      Or2ArrayAll Nonneg64 evtE →
      let epsPrior64 := or2Widen (or2Admit32 or3EvtEps)
      let denom := or2Add64 (getB64 evtE (aBase + a)) epsPrior64
      let ts := (computeTiltSumsCosted actCount aBase pa epsPrior64 evtO evtE prevPi).val
      denom.Finite ∧ numerical64 epsPrior64 ≤ numerical64 denom ∧
      0 < numerical64 denom ∧ numerical64 denom ≠ 0 ∧
      (ts.sumUn.Finite → or3S1Min64.less ts.sumUn = true →
        0 < numerical64 ts.sumUn ∧ numerical64 ts.sumUn ≠ 0)) ∧
    (∀ (nEvt actCount slot pa : Nat) (cGen : UInt32) (om64 : Binary64)
      (stepIdx evalEvt : UInt64) (evtL : Binary64) (ev : EvtArrays) (prevPi : Array Binary64),
      stepIdx ≠ 0 →
      (evalEvt.toNat ≤ stepIdx.toNat - 1 ∨ stepIdx = or2U64Max) →
      evtL.Finite →
      ev.evtO.size = nEvt → Or2ArrayAll Nonneg64 ev.evtO →
      ev.evtE.size = nEvt → Or2ArrayAll Nonneg64 ev.evtE →
      ev.evtGen.size = nEvt →
      Or2ArrayAll Nonneg64 prevPi →
      let r := (updateSlotEvtCosted actCount slot pa cGen om64 evalEvt evtL ev prevPi).val
      r.evtL.Finite ∧ Or2ArrayAll Nonneg64 r.evtO ∧ Or2ArrayAll Nonneg64 r.evtE ∧
      (let piPa := getB64 prevPi pa
       or3S1Min64.less piPa = true →
         0 < numerical64 piPa ∧ (PortableTrig.lnWide64 piPa).Finite) ∧
      (∀ qTiltPa : Binary64, qTiltPa.Finite → PortableTrig.zero64.less qTiltPa = true →
        0 < numerical64 qTiltPa ∧ (PortableTrig.lnWide64 qTiltPa).Finite)) ∧
    (∀ (stepIdx : UInt64) (c : Or3CtrlChan)
      (tauCh64 tauSq64 halfTau64 stayHi64 stayLo64 : Binary64),
      Or3CtrlChan.WellFormed stepIdx c →
      Or3CtrlChan.WellFormed stepIdx
        (updateCtrlChanFlags c tauCh64 tauSq64 halfTau64 stayHi64 stayLo64) ∧
      (or3S1Min64.less c.stayS1 = true →
        0 < numerical64 c.stayS1 ∧ numerical64 c.stayS1 ≠ 0)) ∧
    (∀ (rVar : Binary32),
      let denom :=
        or2Add64 PortableTrig.one64 (or2Mul64 or3Four64 (or2Widen (or2AdmitNonneg32 rVar)))
      denom.Finite ∧ 1 ≤ numerical64 denom ∧ 0 < numerical64 denom ∧
      numerical64 denom ≠ 0 ∧ (rewardReliability rVar).Finite) ∧
    (∀ (visits : UInt8) (stepIdx lastStep : UInt64),
      let nov := evalEdgeNov visits stepIdx lastStep
      nov.Finite ∧ Nonneg32 nov ∧
      (lastStep ≤ stepIdx → (stepIdx - lastStep).toNat < 2 ^ 53 →
        let a64 := Binary64.ofUInt64 (stepIdx - lastStep)
        let d64 := or2Add64 a64 or3TStale64
        d64.Finite ∧ 512 ≤ numerical64 d64 ∧ 0 < numerical64 d64 ∧ numerical64 d64 ≠ 0 ∧
        (or2Div64 a64 d64).Finite)) ∧
    (∀ (w : WireInterface) (wfStep : UInt64) (nodes : Or3GraphNodes) (edges : Or3GraphEdges)
      (prevScal : Array Binary32) (prevNode : UInt16) (ei : Nat) (stepIdx : UInt64)
      (rewNorm : Binary32),
      Or3NodesWellFormed w wfStep nodes →
      Or3EdgesWellFormed w edges →
      let cfg := Or3Config.forWire w
      let st := (computePlannerRewStatsCosted cfg.scalCount (ei * cfg.scalCount)
        edges.edgeRs prevScal).val
      let sNormSafe :=
        if PortableTrig.one64.less st.sNorm64 then st.sNorm64 else PortableTrig.one64
      let rw := (updatePlannerRewardCosted cfg nodes edges prevScal prevNode ei stepIdx rewNorm).val
      (st.sNorm64.Finite →
        sNormSafe.Finite ∧ 1 ≤ numerical64 sNormSafe ∧ numerical64 sNormSafe ≠ 0) ∧
      Or3NodesWellFormed w wfStep rw.1 ∧ Or3EdgesWellFormed w rw.2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro w qVals mask
    have hActLe : w.iface.maxActions.word.toNat ≤ 4096 := w.actionsBounded
    have hCnt := policyPiCounts_bounds qVals mask
      (policyPiQMaxCosted qVals mask (or3FirstLegalCosted mask).val.val).val
    have hDL := smallNat_toBinary64_guards hCnt.1 (Nat.le_trans hCnt.2.1 hActLe)
    have hPi := recordPolicyPi_preserves_wf qVals mask
    refine ⟨hCnt.1, hCnt.2.1, hCnt.2.2, hDL.1, hDL.2.1, hDL.2.2.1, hDL.2.2.2, ?_, hPi.1, hPi.2⟩
    intro hTiedPos
    exact smallNat_toBinary64_guards hTiedPos
      (Nat.le_trans hCnt.2.2 (Nat.le_trans hCnt.2.1 hActLe))
  · intro actCount aBase pa a evtO evtE prevPi hENn
    have hNn := getB64_nonneg hENn (aBase + a)
    have hFin := nonneg64_finite' hNn
    have hGe0 := nonneg64_numerical_nonneg hNn
    have hLeMax := numerical64_le_maxFinite64' hFin
    have hSumLe :
        (numerical64 (getB64 evtE (aBase + a)) : ℝ) + (numerical64 or3EvtEps64 : ℝ) ≤
        (numerical64 or3MaxFinite64 : ℝ) + 1 := by
      have hLeR : (numerical64 (getB64 evtE (aBase + a)) : ℝ) ≤
          (numerical64 or3MaxFinite64 : ℝ) := by exact_mod_cast hLeMax
      linarith [or3EvtEps64_le_one]
    have hRes := binary64_add_small_pos_finite_and_ge (getB64 evtE (aBase + a)) or3EvtEps64
      hFin hGe0 or3EvtEps64_finite or3EvtEps64_pos hSumLe
    refine ⟨hRes.1, hRes.2.1, hRes.2.2, ne_of_gt hRes.2.2, fun hSFin hSLt => ?_⟩
    rw [numerical64_less or3S1Min64 _ or3S1Min64_finite hSFin] at hSLt
    have hPos := lt_trans or3S1Min64_pos (of_decide_eq_true hSLt)
    exact ⟨hPos, ne_of_gt hPos⟩
  · intro nEvt actCount slot pa cGen om64 stepIdx evalEvt evtL ev prevPi
      hStep hEvB hLFin hOS hON hES hEN hGS hPiNn
    have hUpd := updateSlotEvt_preserves nEvt actCount slot pa cGen om64 stepIdx evalEvt evtL
      ev prevPi hStep hEvB hLFin hOS hON hES hEN hGS
    refine ⟨hUpd.2.2.2.2.2.2, hUpd.2.1, hUpd.2.2.2.1, ?_, ?_⟩
    · dsimp only
      intro hLt
      have hPiFin := nonneg64_finite' (getB64_nonneg hPiNn pa)
      have hLnFin := AcornVerif.PortableLnWideError.lnWide64_finite_of_s1Min _ hPiFin hLt
      rw [numerical64_less or3S1Min64 _ or3S1Min64_finite hPiFin] at hLt
      exact ⟨lt_trans or3S1Min64_pos (of_decide_eq_true hLt), hLnFin⟩
    · intro qTiltPa hFin hLt
      rw [numerical64_less PortableTrig.zero64 qTiltPa or3Zero64_finite hFin] at hLt
      have h0 : numerical64 PortableTrig.zero64 = 0 := by decide
      rw [h0] at hLt
      have hPos := of_decide_eq_true hLt
      exact ⟨hPos,
        AcornVerif.PortableLnWideError.lnWide64_finite_of_pos_finite qTiltPa hFin hPos⟩
  · intro stepIdx c tauCh64 tauSq64 halfTau64 stayHi64 stayLo64 hC
    refine ⟨updateCtrlChanFlags_wf stepIdx c tauCh64 tauSq64 halfTau64 stayHi64 stayLo64 hC, ?_⟩
    intro hLt
    have hS1Fin := nonneg64_finite' hC.2.2.2.1
    rw [numerical64_less or3S1Min64 c.stayS1 or3S1Min64_finite hS1Fin] at hLt
    have hPos := lt_trans or3S1Min64_pos (of_decide_eq_true hLt)
    exact ⟨hPos, ne_of_gt hPos⟩
  · intro rVar
    have hDen := rewardReliability_denom_guards rVar
    have hBound :
        |numerical64 PortableTrig.one64 /
          numerical64 (or2Add64 PortableTrig.one64
            (or2Mul64 or3Four64 (or2Widen (or2AdmitNonneg32 rVar))))| ≤ 65536 := by
      rw [or3One64_val]
      have hDivNn : 0 ≤ (1 : ℚ) / numerical64 (or2Add64 PortableTrig.one64
          (or2Mul64 or3Four64 (or2Widen (or2AdmitNonneg32 rVar)))) :=
        div_nonneg zero_le_one hDen.2.2.1.le
      rw [abs_of_nonneg hDivNn]
      have hLe1 : (1 : ℚ) / numerical64 (or2Add64 PortableTrig.one64
          (or2Mul64 or3Four64 (or2Widen (or2AdmitNonneg32 rVar)))) ≤ 1 :=
        (div_le_one hDen.2.2.1).mpr hDen.2.1
      linarith
    have hRelFin : (rewardReliability rVar).Finite :=
      or2Div64_finite_of_bound PortableTrig.one64 _ or3One64_finite hDen.1 hDen.2.2.2 hBound
    exact ⟨hDen.1, hDen.2.1, hDen.2.2.1, hDen.2.2.2, hRelFin⟩
  · intro visits stepIdx lastStep
    have hNovNn : Nonneg32 (evalEdgeNov visits stepIdx lastStep) := by
      unfold evalEdgeNov
      split
      · exact or3One32_nonneg
      · dsimp only
        by_cases hA : ((if lastStep ≤ stepIdx then stepIdx - lastStep else 0) == 0) = true
        · rw [ite_eq_left hA]; exact or2Zero32_nonneg
        · rw [ite_eq_right hA]; exact or2AdmitNonneg32_nonneg _
    refine ⟨nonneg32_finite' hNovNn, hNovNn, fun _ hAge => ?_⟩
    let age := stepIdx - lastStep
    have hAgeFin : (Binary64.ofUInt64 age).Finite :=
      Nat.lt_of_le_of_lt Nat.and_le_left (ofUInt64_word_bound age hAge)
    have hAgeVal : numerical64 (Binary64.ofUInt64 age) = (age.toNat : ℚ) :=
      numerical64_ofUInt64 age hAge
    have hAgeNn : 0 ≤ numerical64 (Binary64.ofUInt64 age) := by
      rw [hAgeVal]; exact Nat.cast_nonneg _
    have hSumLe : (numerical64 (Binary64.ofUInt64 age) : ℝ) + (numerical64 or3TStale64 : ℝ) ≤
        (numerical64 or3MaxFinite64 : ℝ) + 1 := by
      rw [hAgeVal, or3TStale64_val, or3MaxFinite64_eq]
      have hAgeR : ((age.toNat : ℚ) : ℝ) < (2 : ℝ) ^ (53 : Int) := by
        rw [Rat.cast_natCast, show (53 : Int) = ((53 : Nat) : Int) from rfl, zpow_natCast]
        exact_mod_cast hAge
      have hPow : (2 : ℝ) ^ (53 : Int) + 512 ≤
          ((2 ^ 53 - 1 : Nat) : ℝ) * (2 : ℝ) ^ (971 : Int) + 1 := by
        have h971 : (4 : ℝ) ≤ (2 : ℝ) ^ (971 : Int) := by
          have h := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
            (by omega : (2 : Int) ≤ 971)
          rwa [show (2 : ℝ) ^ (2 : Int) = 4 by norm_num] at h
        have hBase : (0 : ℝ) ≤ ((2 ^ 53 - 1 : Nat) : ℝ) := by norm_num
        have hM := mul_le_mul_of_nonneg_left h971 hBase
        have hSmall : (2 : ℝ) ^ (53 : Int) + 512 ≤ ((2 ^ 53 - 1 : Nat) : ℝ) * 4 + 1 := by
          norm_num
        exact le_trans hSmall (add_le_add hM le_rfl)
      rw [Rat.cast_ofNat]
      linarith
    have hRes := binary64_add_small_pos_finite_and_ge (Binary64.ofUInt64 age) or3TStale64
      hAgeFin hAgeNn or3TStale64_finite (by rw [or3TStale64_val]; norm_num) hSumLe
    rw [or3TStale64_val] at hRes
    have hAgeLeD : numerical64 (Binary64.ofUInt64 age) ≤
        numerical64 (or2Add64 (Binary64.ofUInt64 age) or3TStale64) := by
      have hEq := binary64_add_roundNearestEven (Binary64.ofUInt64 age) or3TStale64
        hAgeFin or3TStale64_finite hRes.1
      have hSelf := roundNearestEven_exact64 (Binary64.ofUInt64 age) hAgeFin
      have hR : (numerical64 (Binary64.ofUInt64 age) : ℝ) ≤
          (numerical64 (or2Add64 (Binary64.ofUInt64 age) or3TStale64) : ℝ) := by
        change (numerical64 (Binary64.ofUInt64 age) : ℝ) ≤
          (numerical64 ((Binary64.ofUInt64 age).add or3TStale64) : ℝ)
        rw [hEq, ← hSelf]
        refine roundNearestEven_mono Float.Model.Format.binary64 ?_
        rw [or3TStale64_val, Rat.cast_ofNat]
        linarith
      exact_mod_cast hR
    have hDivBound :
        |numerical64 (Binary64.ofUInt64 age) /
          numerical64 (or2Add64 (Binary64.ofUInt64 age) or3TStale64)| ≤ 65536 := by
      have hDivNn : 0 ≤ numerical64 (Binary64.ofUInt64 age) /
          numerical64 (or2Add64 (Binary64.ofUInt64 age) or3TStale64) :=
        div_nonneg hAgeNn hRes.2.2.le
      rw [abs_of_nonneg hDivNn]
      have hLe1 : numerical64 (Binary64.ofUInt64 age) /
          numerical64 (or2Add64 (Binary64.ofUInt64 age) or3TStale64) ≤ 1 :=
        (div_le_one hRes.2.2).mpr hAgeLeD
      linarith
    have hDivFin := or2Div64_finite_of_bound (Binary64.ofUInt64 age)
      (or2Add64 (Binary64.ofUInt64 age) or3TStale64) hAgeFin hRes.1 (ne_of_gt hRes.2.2) hDivBound
    exact ⟨hRes.1, hRes.2.1, hRes.2.2, ne_of_gt hRes.2.2, hDivFin⟩
  · intro w wfStep nodes edges prevScal prevNode ei stepIdx rewNorm hN hE
    have hRw := updatePlannerReward_preserves_wf' w wfStep nodes edges prevScal prevNode
      ei stepIdx rewNorm hN hE
    exact ⟨fun hFin => AcornVerif.Or2Contracts.Or2_zeroFlags_domainGuards.2.1 _ hFin,
      hRw.1, hRw.2⟩

private theorem u64_xor_cancel_right' (a b c : UInt64) (h : a ^^^ c = b ^^^ c) : a = b := by
  have h1 := congrArg (fun x => x ^^^ c) h
  simpa [UInt64.xor_assoc] using h1

private theorem u64_xor_cancel_left' (a b c : UInt64) (h : c ^^^ a = c ^^^ b) : a = b := by
  rw [UInt64.xor_comm c a, UInt64.xor_comm c b] at h
  exact u64_xor_cancel_right' a b c h

private theorem u64_add_cancel_right' (a b c : UInt64) (h : a + c = b + c) : a = b := by
  have h1 := congrArg (fun x => x - c) h
  simpa using h1

theorem naCellHash_injective_val (v₁ v₂ : UInt64) (h : naCellHash v₁ = naCellHash v₂) :
    v₁ = v₂ := by
  unfold naCellHash at h
  exact u64_xor_cancel_right' v₁ v₂ _ (Acorn.Rng.mix64_injective _ _ h)

theorem trCellHash_injective_val (v₁ v₂ : UInt64) (pa : Nat)
    (h : trCellHash v₁ pa = trCellHash v₂ pa) : v₁ = v₂ := by
  unfold trCellHash at h
  exact u64_xor_cancel_right' v₁ v₂ _ (Acorn.Rng.mix64_injective _ _ h)

theorem ctrlChanHashPart_injective_chId (c₁ c₂ : UInt64)
    (h : ctrlChanHashPart c₁ = ctrlChanHashPart c₂) : c₁ = c₂ := by
  unfold ctrlChanHashPart at h
  exact u64_add_cancel_right' c₁ c₂ _ (Acorn.Rng.mix64_injective _ _ h)

theorem stateKeyChanPart_injective_val (ch v₁ v₂ : UInt64)
    (h : stateKeyChanPart ch v₁ = stateKeyChanPart ch v₂) : v₁ = v₂ := by
  unfold stateKeyChanPart at h
  have h1 := Acorn.Rng.mix64_injective _ _ h
  have h2 := u64_xor_cancel_left' _ _ ch h1
  have h3 := Acorn.Rng.mix64_injective _ _ h2
  exact u64_add_cancel_right' v₁ v₂ _ h3

theorem stateKeyChanPart_injective_chId (ch₁ ch₂ v : UInt64)
    (h : stateKeyChanPart ch₁ v = stateKeyChanPart ch₂ v) : ch₁ = ch₂ := by
  unfold stateKeyChanPart at h
  exact u64_xor_cancel_right' ch₁ ch₂ _ (Acorn.Rng.mix64_injective _ _ h)

private theorem foldl_xor_shift (xs : List UInt64) (acc : UInt64) :
    xs.foldl (· ^^^ ·) acc = acc ^^^ xs.foldl (· ^^^ ·) 0 := by
  induction xs generalizing acc with
  | nil => simp
  | cons x rest ih =>
    simp only [List.foldl_cons, UInt64.zero_xor]
    rw [ih (acc ^^^ x), ih x, UInt64.xor_assoc]

theorem xorFold_perm_invariant {l₁ l₂ : List UInt64} (hPerm : l₁.Perm l₂) (init : UInt64) :
    l₁.foldl (· ^^^ ·) init = l₂.foldl (· ^^^ ·) init := by
  induction hPerm generalizing init with
  | nil => rfl
  | cons x _ ih =>
    simp only [List.foldl_cons]
    exact ih (init ^^^ x)
  | swap x y rest =>
    simp only [List.foldl_cons]
    have hSwap : (init ^^^ y) ^^^ x = (init ^^^ x) ^^^ y := by
      rw [UInt64.xor_assoc, UInt64.xor_comm y x, ← UInt64.xor_assoc]
    rw [hSwap]
  | trans _ _ ih1 ih2 => exact (ih1 init).trans (ih2 init)

private theorem computeStateKey_val_eq_foldl (or2Chans : Array Or2ChanInfo)
    (ctrl : Array Or3CtrlChan)
    (curPresent : Array Bool) (curSlotVal : Array UInt64)
    (ctrlChans : Array UInt16) (activeSetHash : UInt64) :
    (computeStateKeyCosted or2Chans ctrl curPresent curSlotVal ctrlChans activeSetHash).val =
      Acorn.Rng.mix64
        ((ctrlChans.toList.map fun slot =>
          let oc := getChan or2Chans slot.toNat
          let cc := getCtrlChan ctrl slot.toNat
          if decide (slot.toNat < cMax) && getBool curPresent slot.toNat &&
              oc.valid && cc.inState then
            stateKeyChanPart oc.chId (getU64 curSlotVal slot.toNat)
          else 0).foldl (· ^^^ ·) ((0x517cc1b727220a95 : UInt64) ^^^ activeSetHash)) := by
  unfold computeStateKeyCosted
  rw [or3CostedBind_val, CostedWith.op_val]
  congr 1
  let partFn : UInt16 → UInt64 := fun slot =>
    let oc := getChan or2Chans slot.toNat
    let cc := getCtrlChan ctrl slot.toNat
    if decide (slot.toNat < cMax) && getBool curPresent slot.toNat &&
        oc.valid && cc.inState then
      stateKeyChanPart oc.chId (getU64 curSlotVal slot.toNat)
    else 0
  have hStep : ∀ (rem i : Nat) (acc : UInt64), i + rem = ctrlChans.size →
      (or3FoldNatRecCosted rem i acc fun h k =>
        let slot := (getU16 ctrlChans k).toNat
        let oc := getChan or2Chans slot
        let cc := getCtrlChan ctrl slot
        let next :=
          if decide (slot < cMax) && getBool curPresent slot && oc.valid && cc.inState then
            h ^^^ stateKeyChanPart oc.chId (getU64 curSlotVal slot)
          else h
        CostedWith.op .stateKey next).val =
      ((ctrlChans.toList.drop i).map partFn).foldl (· ^^^ ·) acc := by
    intro rem
    induction rem with
    | zero =>
      intro i acc hEq
      unfold or3FoldNatRecCosted
      rw [CostedWith.op_val]
      have hLen : ctrlChans.toList.length ≤ i := by rw [Array.length_toList]; omega
      rw [List.drop_eq_nil_of_le hLen]; rfl
    | succ rem ih =>
      intro i acc hEq
      unfold or3FoldNatRecCosted
      rw [CostedWith.charge_val, or3CostedBind_val, CostedWith.op_val]
      have hi : i < ctrlChans.size := by omega
      have hDrop : ctrlChans.toList.drop i = ctrlChans[i]'hi :: ctrlChans.toList.drop (i + 1) := by
        have hLtL : i < ctrlChans.toList.length := by rw [Array.length_toList]; exact hi
        rw [List.drop_eq_getElem_cons hLtL]; rfl
      rw [hDrop, List.map_cons, List.foldl_cons]
      have hGet : getU16 ctrlChans i = ctrlChans[i]'hi := by
        unfold getU16; simp only [hi, ↓reduceDIte]
      rw [ih (i + 1) _ (by omega)]
      congr 1
      dsimp only [partFn]
      rw [hGet]
      split
      · rfl
      · exact UInt64.xor_zero.symm
  unfold or3FoldNatCosted
  have h0 := hStep ctrlChans.size 0 ((0x517cc1b727220a95 : UInt64) ^^^ activeSetHash) (by omega)
  simpa only [List.drop_zero] using h0

theorem computeStateKey_order_independent (or2Chans : Array Or2ChanInfo) (ctrl : Array Or3CtrlChan)
    (curPresent : Array Bool) (curSlotVal : Array UInt64)
    (cc₁ cc₂ : Array UInt16) (activeSetHash : UInt64)
    (hPerm : cc₁.toList.Perm cc₂.toList) :
    (computeStateKeyCosted or2Chans ctrl curPresent curSlotVal cc₁ activeSetHash).val =
    (computeStateKeyCosted or2Chans ctrl curPresent curSlotVal cc₂ activeSetHash).val := by
  rw [computeStateKey_val_eq_foldl, computeStateKey_val_eq_foldl]
  congr 1
  exact xorFold_perm_invariant (hPerm.map _) ((0x517cc1b727220a95 : UInt64) ^^^ activeSetHash)

theorem Or3_relabel64_invariant :
    (∀ v₁ v₂, naCellHash v₁ = naCellHash v₂ → v₁ = v₂) ∧
    (∀ v₁ v₂ pa, trCellHash v₁ pa = trCellHash v₂ pa → v₁ = v₂) ∧
    (∀ c₁ c₂, ctrlChanHashPart c₁ = ctrlChanHashPart c₂ → c₁ = c₂) ∧
    (∀ ch v₁ v₂, stateKeyChanPart ch v₁ = stateKeyChanPart ch v₂ → v₁ = v₂) ∧
    (∀ ch₁ ch₂ v, stateKeyChanPart ch₁ v = stateKeyChanPart ch₂ v → ch₁ = ch₂) ∧
    (∀ (or2Chans : Array Or2ChanInfo) (ctrl : Array Or3CtrlChan)
      (curPresent : Array Bool) (curSlotVal : Array UInt64)
      (cc₁ cc₂ : Array UInt16) (activeSetHash : UInt64),
      cc₁.toList.Perm cc₂.toList →
      (computeStateKeyCosted or2Chans ctrl curPresent curSlotVal cc₁ activeSetHash).val =
      (computeStateKeyCosted or2Chans ctrl curPresent curSlotVal cc₂ activeSetHash).val) :=
  ⟨naCellHash_injective_val, trCellHash_injective_val, ctrlChanHashPart_injective_chId,
    stateKeyChanPart_injective_val, stateKeyChanPart_injective_chId,
    computeStateKey_order_independent⟩

theorem or3_relabel64_set_collision_boundary :
    (∃ v₁ v₂ : UInt64,
      v₁ ≠ v₂ ∧
      trCellHash v₁ 0 ≠ trCellHash v₂ 0 ∧
      (trCellHash v₁ 0 &&& (ctrlSets - 1).toUInt64) =
        (trCellHash v₂ 0 &&& (ctrlSets - 1).toUInt64)) ∧
    (∃ v₁ v₂ : UInt64,
      v₁ ≠ v₂ ∧
      naCellHash v₁ ≠ naCellHash v₂ ∧
      (naCellHash v₁ &&& (noActSets - 1).toUInt64) =
        (naCellHash v₂ &&& (noActSets - 1).toUInt64)) ∧
    (∃ v₁ v₂ : UInt64,
      v₁ ≠ v₂ ∧
      stateKeyChanPart 1 v₁ ≠ stateKeyChanPart 1 v₂ ∧
      (stateKeyChanPart 1 v₁ &&& (nSetsFor 64 - 1).toUInt64) =
        (stateKeyChanPart 1 v₂ &&& (nSetsFor 64 - 1).toUInt64)) :=
  ⟨⟨0, 6, by decide, by decide, by decide⟩,
   ⟨1, 3, by decide, by decide, by decide⟩,
   ⟨3, 44, by decide, by decide, by decide⟩⟩

end AcornVerif.Or3Contracts
