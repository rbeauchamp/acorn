module

public import AcornVerif.Or3Work
public import AcornVerif.Or2Contracts
public import AcornVerif.CsluEquiv
public import AcornContractsVerif.OnceOnly

public section

namespace AcornVerif.Or3Contracts

open Acorn Acorn.Checkpoint Acorn.Poly Acorn.Wire Acorn.R2A2Cap Acorn.Or2 Acorn.Or3
open AcornVerif.OnceOnly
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
      (or3EncodeState w s).length ≤ 95000024) := by
  refine ⟨or3Envelope_roundtrip w, or3Envelope_canonical w,
    or3EncodeState_length_le_maxEnvelopeBytes w, fun s => ?_⟩
  have h1 := or3EncodeState_length_le_maxEnvelopeBytes w s
  have h2 := or3MaxPayloadBytes_le_95mb w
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

theorem or3Envelope_rejects_preStage1BVersion (w : WireInterface) (rest : List UInt8) :
    or3DecodeState w
      (u64Codec.encode envelopeMagicWord ++ u32Codec.encode or3PreStage1BEnvelopeVersion ++ rest) =
      .error .unsupportedVersion :=
  or3Envelope_rejects_badVersion w or3PreStage1BEnvelopeVersion rest (by decide)

theorem or3Envelope_rejects_preStage1BSchemaTag (w : WireInterface) (rest : List UInt8) :
    or3DecodeState w
      (u64Codec.encode envelopeMagicWord ++ u32Codec.encode or3EnvelopeVersion ++
        u64Codec.encode or3PreStage1BSchemaTag ++ rest) =
      .error .schemaMismatch :=
  or3Envelope_rejects_badSchemaTag w or3PreStage1BSchemaTag rest (by decide)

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
    or3SchemaTag = 0xedd81a0281f60f98 ∧
    or3SchemaTag ≠ or3PreStage1BSchemaTag ∧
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
    by decide, by decide⟩

theorem csluOr2Or3Envelope_exact (w : WireInterface) :
    (∀ snap : CsluOr2Or3Snapshot w,
      csluOr2Or3DecodeSnapshot w (csluOr2Or3EncodeSnapshot w snap) = .ok snap) ∧
    (∀ (bytes : List UInt8) (snap : CsluOr2Or3Snapshot w),
      csluOr2Or3DecodeSnapshot w bytes = .ok snap → bytes = csluOr2Or3EncodeSnapshot w snap) ∧
    (∀ snap : CsluOr2Or3Snapshot w,
      (csluOr2Or3EncodeSnapshot w snap).length ≤ csluOr2Or3MaxEnvelopeBytes w) ∧
    (∀ snap : CsluOr2Or3Snapshot w,
      (csluOr2Or3EncodeSnapshot w snap).length ≤ 164000024) := by
  refine ⟨csluOr2Or3Envelope_roundtrip w, csluOr2Or3Envelope_canonical w,
    csluOr2Or3EncodeSnapshot_length_le_maxEnvelopeBytes w, fun snap => ?_⟩
  have h1 := csluOr2Or3EncodeSnapshot_length_le_maxEnvelopeBytes w snap
  have h2 := csluOr2Or3MaxPayloadBytes_le_164mb w
  have hHdr : envelopeHeaderBytes = 24 := rfl
  have hSpec : (csluOr2Or3EnvelopeSpec w).maxPayloadBytes = csluOr2Or3MaxPayloadBytes w := rfl
  unfold csluOr2Or3MaxEnvelopeBytes at h1
  omega

theorem csluOr2Or3State_checkpoint_roundtrip_equiv (w : WireInterface)
    (s : CsluOr2Or3State w) (hWf : CsluOr2Or3WellFormed w s) :
    ∃ bytes : List UInt8,
      csluOr2Or3EncodeState w s hWf.or2Wf hWf.or3Wf = some bytes ∧
      bytes.length ≤ (csluOr2Or3WireFactory.envelope w).maxStateBytes.toNat ∧
      ∃ s' : CsluOr2Or3State w,
        csluOr2Or3DecodeState w bytes = .ok s' ∧
        CsluOr2Or3WellFormed w s' ∧
        Acorn.Cslu.CsluStateEquiv w s'.cslu s.cslu ∧
        s'.or2 = s.or2 ∧
        s'.or3 = s.or3 := by
  obtain ⟨cs, hOf, hEq⟩ := Acorn.Cslu.CsluSnapshot.ofState_wellFormed_some w s.cslu hWf.csluWf
  let snap : CsluOr2Or3Snapshot w := (cs, (⟨s.or2, hWf.or2Wf⟩, ⟨s.or3, hWf.or3Wf⟩))
  refine ⟨csluOr2Or3EncodeSnapshot w snap, ?_,
    csluOr2Or3EncodeSnapshot_length_le_wireEnvelope w snap,
    csluOr2Or3SnapshotToState w snap, ?_,
    ⟨cs.toState_wellFormed w, hWf.or2Wf, hWf.or3Wf⟩, hEq, rfl, rfl⟩
  · unfold csluOr2Or3EncodeState csluOr2Or3SnapshotOfState
    rw [hOf]
    rfl
  · unfold csluOr2Or3DecodeState
    rw [csluOr2Or3Envelope_roundtrip w snap]
    rfl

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

theorem csluOr2Or3Envelope_rejects_preStage1BVersion (w : WireInterface) (rest : List UInt8) :
    csluOr2Or3DecodeSnapshot w
      (u64Codec.encode envelopeMagicWord ++
        u32Codec.encode csluOr2Or3PreStage1BEnvelopeVersion ++ rest) =
      .error .unsupportedVersion :=
  csluOr2Or3Envelope_rejects_badVersion w csluOr2Or3PreStage1BEnvelopeVersion rest (by decide)

theorem csluOr2Or3Envelope_rejects_preStage1BSchemaTag (w : WireInterface) (rest : List UInt8) :
    csluOr2Or3DecodeSnapshot w
      (u64Codec.encode envelopeMagicWord ++ u32Codec.encode csluOr2Or3EnvelopeVersion ++
        u64Codec.encode csluOr2Or3PreStage1BSchemaTag ++ rest) =
      .error .schemaMismatch :=
  csluOr2Or3Envelope_rejects_badSchemaTag w csluOr2Or3PreStage1BSchemaTag rest (by decide)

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
    csluOr2Or3SchemaTag = 0xb8edfb97ed71b476 ∧
    csluOr2Or3SchemaTag ≠ csluOr2Or3PreStage1BSchemaTag ∧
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
    by decide, by decide⟩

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

theorem lnWide64_gEvt_step_error_on_s1Min_unit (qTiltPa piPa : Binary64)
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

structure Or3Learned where
  ctrl : Array Or3CtrlChan
  evtO : Array Binary64
  evtE : Array Binary64
  evtGen : Array UInt32
  trTag : Array UInt32
  trGen : Array UInt32
  trPred : Array UInt64
  trLru : Array UInt64
  naTag : Array UInt32
  naGen : Array UInt32
  naPred : Array UInt64
  naLru : Array UInt64
  everOverflowed : Bool
  autChg : Array UInt16
  autPTries : Array UInt16
  autQRev : Array UInt16
  autRTries : Array UInt16
  autAdm : Array UInt8
  autGen : Array UInt32
  graphGen : UInt32
  confirmedCtrlEvents : UInt64
  compositeControllable : Bool
  graphDetHit : Binary32
  graphDetSeen : UInt64
  nodeKey : Array UInt64
  nodeGen : Array UInt32
  nodeLru : Array UInt64
  nodeVExp : Array Binary32
  nodeRVar : Array Binary32
  nodeInQ : Array UInt8
  nodeInHead : Array UInt8
  inEdges : Array Or3InEdge
  edges : Or3GraphEdges

structure Or3Credit where
  fifoQ : Array UInt16
  fifoHead : UInt32
  fifoTail : UInt32
  fifoCount : UInt32

structure Or3Pending where
  prevPolicyPi : Array Binary64
  hasPrevNode : Bool
  prevNode : UInt16
  prevNodeGen : UInt32
  prevActPlan : UInt32
  prevScalBuf : Array Binary32

structure Or3Auxiliary where
  stepIdx : UInt64
  ctrlChans : Array UInt16
  activeSetHash : UInt64
  diagNodeEvictions : UInt64
  diagGraphResets : UInt64
  diagPlanBackups : UInt64

@[expose] def or3MemoryPartition : MemoryPartition Or3State where
  Learned := Or3Learned
  Credit := Or3Credit
  Pending := Or3Pending
  Auxiliary := Or3Auxiliary
  learned s :=
    { ctrl := s.disc.ctrl
      evtO := s.disc.evtO
      evtE := s.disc.evtE
      evtGen := s.disc.evtGen
      trTag := s.disc.trTag
      trGen := s.disc.trGen
      trPred := s.disc.trPred
      trLru := s.disc.trLru
      naTag := s.disc.naTag
      naGen := s.disc.naGen
      naPred := s.disc.naPred
      naLru := s.disc.naLru
      everOverflowed := s.disc.everOverflowed
      autChg := s.disc.autChg
      autPTries := s.disc.autPTries
      autQRev := s.disc.autQRev
      autRTries := s.disc.autRTries
      autAdm := s.disc.autAdm
      autGen := s.disc.autGen
      graphGen := s.nodes.graphGen
      confirmedCtrlEvents := s.nodes.confirmedCtrlEvents
      compositeControllable := s.nodes.compositeControllable
      graphDetHit := s.nodes.graphDetHit
      graphDetSeen := s.nodes.graphDetSeen
      nodeKey := s.nodes.nodeKey
      nodeGen := s.nodes.nodeGen
      nodeLru := s.nodes.nodeLru
      nodeVExp := s.nodes.nodeVExp
      nodeRVar := s.nodes.nodeRVar
      nodeInQ := s.nodes.nodeInQ
      nodeInHead := s.nodes.nodeInHead
      inEdges := s.nodes.inEdges
      edges := s.edges }
  credit s :=
    { fifoQ := s.fifo.fifoQ
      fifoHead := s.fifo.fifoHead
      fifoTail := s.fifo.fifoTail
      fifoCount := s.fifo.fifoCount }
  pending s :=
    { prevPolicyPi := s.disc.prevPolicyPi
      hasPrevNode := s.fifo.hasPrevNode
      prevNode := s.fifo.prevNode
      prevNodeGen := s.fifo.prevNodeGen
      prevActPlan := s.fifo.prevActPlan
      prevScalBuf := s.fifo.prevScalBuf }
  auxiliary s :=
    { stepIdx := s.fifo.stepIdx
      ctrlChans := s.disc.ctrlChans
      activeSetHash := s.disc.activeSetHash
      diagNodeEvictions := s.nodes.diagNodeEvictions
      diagGraphResets := s.nodes.diagGraphResets
      diagPlanBackups := s.nodes.diagPlanBackups }
  sealed := by
    rintro
      ⟨⟨ct1, eo1, ee1, eg1, pp1, tt1, tg1, tp1, tl1, nt1, ng1, np1, nl1, cc1, ah1,
        ov1, ac1, apt1, aqr1, art1, aa1, ag1⟩,
       ⟨gg1, ce1, co1, dh1, ds1, de1, dr1, db1, nk1, ngen1, nlru1, nv1, nr1, niq1, nih1, ie1⟩,
       ed1,
       ⟨si1, fq1, fh1, ft1, fc1, hpn1, pn1, png1, pap1, psb1⟩⟩
      ⟨⟨ct2, eo2, ee2, eg2, pp2, tt2, tg2, tp2, tl2, nt2, ng2, np2, nl2, cc2, ah2,
        ov2, ac2, apt2, aqr2, art2, aa2, ag2⟩,
       ⟨gg2, ce2, co2, dh2, ds2, de2, dr2, db2, nk2, ngen2, nlru2, nv2, nr2, niq2, nih2, ie2⟩,
       ed2,
       ⟨si2, fq2, fh2, ft2, fc2, hpn2, pn2, png2, pap2, psb2⟩⟩
      hL hC hP hA
    cases hL; cases hC; cases hP; cases hA; rfl

theorem Or3_onceOnlyNoReplay (w : WireInterface) :
    (∀ s : { s : Or3State // Or3WellFormed w s },
      (or3EncodeState w s).length ≤ or3MaxEnvelopeBytes w ∧
      or3MaxEnvelopeBytes w ≤ 95000024) ∧
    (∀ s₁ s₂ : { s : Or3State // Or3WellFormed w s },
      or3EncodeState w s₁ = or3EncodeState w s₂ → s₁ = s₂) ∧
    (∀ (st : Or3State) (qVals : Array Binary32) (mask : ActionMask w.iface.maxActions)
      (curScal : Array Binary32) (planActive : Bool) (curNode : UInt16) (action : Nat),
      let cfg := Or3Config.forWire w
      let st' := (or3PostStepCosted cfg st qVals mask curScal planActive curNode action).val
      let canPrev := planActive && decide (curNode.toNat < cfg.nStates) &&
        decide (action < cfg.actCount)
      or3MemoryPartition.pending st' =
        { prevPolicyPi := (recordPolicyPiCosted qVals mask).val
          hasPrevNode := canPrev
          prevNode := if canPrev then curNode else 0
          prevNodeGen := if canPrev then getU32 st.nodes.nodeGen curNode.toNat else 0
          prevActPlan := if canPrev then action.toUInt32 else 0
          prevScalBuf := curScal } ∧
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
      have h := or3MaxPayloadBytes_le_95mb w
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
      unfold or3PostStepCosted or3MemoryPartition
      rcases st with ⟨disc, nodes, edges, fifo⟩
      rcases fifo with ⟨si, fq, fh, ft, fc, hpn, pn, png, pap, psb⟩
      simp only [or3CostedBind_val, CostedWith.op_val]
      cases (planActive && decide (curNode.toNat < (Or3Config.forWire w).nStates) &&
          decide (action < (Or3Config.forWire w).actCount)) <;>
        exact ⟨rfl, rfl⟩,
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

private theorem unpacked_ofBits64_nonfinite (x : Binary64) (hNot : ¬ x.Finite) :
    ((Float.Model.ofBits x.bits).unpack).isFinite = false := by
  have hDecNot : (decoded64 x).isFinite = false := by
    cases h : (decoded64 x).isFinite
    · rfl
    · exact absurd ((model_decoded64_finite x).mp h) hNot
  change (Float.Model.UnpackedFloat.unpack Float.Model.Format.binary64
    (Float.Model.UnpackedFloat.pack Float.Model.Format.binary64 (decoded64 x))).isFinite = false
  cases hU : decoded64 x with
  | notANumber => decide
  | infinity s => cases s <;> decide
  | zero _ => rw [hU] at hDecNot; cases hDecNot
  | finite _ _ _ _ => rw [hU] at hDecNot; cases hDecNot

private theorem unpacked_add_nonfinite_left (u v : Float.Model.UnpackedFloat)
    (hu : u.isFinite = false) :
    (Float.Model.UnpackedFloat.add Float.Model.Format.binary64 u v).isFinite = false := by
  cases u with
  | notANumber => rfl
  | infinity s =>
    cases v with
    | notANumber => rfl
    | infinity s2 =>
      unfold Float.Model.UnpackedFloat.add
      cases s <;> cases s2 <;> rfl
    | zero _ => rfl
    | finite _ _ _ _ => rfl
  | zero _ => cases hu
  | finite _ _ _ _ => cases hu

private theorem unpacked_add_nonfinite_right (u v : Float.Model.UnpackedFloat)
    (hv : v.isFinite = false) :
    (Float.Model.UnpackedFloat.add Float.Model.Format.binary64 u v).isFinite = false := by
  cases u with
  | notANumber => rfl
  | infinity s =>
    cases v with
    | notANumber => rfl
    | infinity s2 =>
      unfold Float.Model.UnpackedFloat.add
      cases s <;> cases s2 <;> rfl
    | zero _ => cases hv
    | finite _ _ _ _ => cases hv
  | zero _ =>
    cases v with
    | notANumber => rfl
    | infinity _ => rfl
    | zero _ => cases hv
    | finite _ _ _ _ => cases hv
  | finite _ _ _ _ =>
    cases v with
    | notANumber => rfl
    | infinity _ => rfl
    | zero _ => cases hv
    | finite _ _ _ _ => cases hv

private theorem unpacked_mul_nonfinite_left (u v : Float.Model.UnpackedFloat)
    (hu : u.isFinite = false) :
    (Float.Model.UnpackedFloat.mul Float.Model.Format.binary64 u v).isFinite = false := by
  cases u with
  | notANumber => rfl
  | infinity s =>
    cases v with
    | notANumber => rfl
    | infinity s2 => cases s <;> cases s2 <;> rfl
    | zero _ => rfl
    | finite s2 _ _ _ => cases s <;> cases s2 <;> rfl
  | zero _ => cases hu
  | finite _ _ _ _ => cases hu

private theorem unpacked_mul_nonfinite_right (u v : Float.Model.UnpackedFloat)
    (hv : v.isFinite = false) :
    (Float.Model.UnpackedFloat.mul Float.Model.Format.binary64 u v).isFinite = false := by
  cases u with
  | notANumber => rfl
  | infinity s =>
    cases v with
    | notANumber => rfl
    | infinity s2 => cases s <;> cases s2 <;> rfl
    | zero _ => cases hv
    | finite _ _ _ _ => cases hv
  | zero _ =>
    cases v with
    | notANumber => rfl
    | infinity _ => rfl
    | zero _ => cases hv
    | finite _ _ _ _ => cases hv
  | finite s1 _ _ _ =>
    cases v with
    | notANumber => rfl
    | infinity s2 => cases s1 <;> cases s2 <;> rfl
    | zero _ => cases hv
    | finite _ _ _ _ => cases hv

private theorem unpacked_pack_nonfinite64 (u : Float.Model.UnpackedFloat)
    (hu : u.isFinite = false) :
    (Float.Model.UnpackedFloat.unpack Float.Model.Format.binary64
      (Float.Model.UnpackedFloat.pack Float.Model.Format.binary64 u)).isFinite = false := by
  cases u with
  | notANumber => decide
  | infinity s => cases s <;> decide
  | zero _ => cases hu
  | finite _ _ _ _ => cases hu

private theorem binary64_add_finite_operands (x y : Binary64) (h : (x.add y).Finite) :
    x.Finite ∧ y.Finite := by
  have hFin : (decoded64 (x.add y)).isFinite = true := (model_decoded64_finite _).mpr h
  constructor
  · by_contra hx
    have hNon := unpacked_pack_nonfinite64 _
      (unpacked_add_nonfinite_left (Float.Model.ofBits x.bits).unpack
        (Float.Model.ofBits y.bits).unpack (unpacked_ofBits64_nonfinite x hx))
    change (Float.Model.UnpackedFloat.unpack Float.Model.Format.binary64
      (Float.Model.UnpackedFloat.pack Float.Model.Format.binary64
        (Float.Model.UnpackedFloat.add Float.Model.Format.binary64
          (Float.Model.ofBits x.bits).unpack
          (Float.Model.ofBits y.bits).unpack))).isFinite = true at hFin
    rw [hNon] at hFin; cases hFin
  · by_contra hy
    have hNon := unpacked_pack_nonfinite64 _
      (unpacked_add_nonfinite_right (Float.Model.ofBits x.bits).unpack
        (Float.Model.ofBits y.bits).unpack (unpacked_ofBits64_nonfinite y hy))
    change (Float.Model.UnpackedFloat.unpack Float.Model.Format.binary64
      (Float.Model.UnpackedFloat.pack Float.Model.Format.binary64
        (Float.Model.UnpackedFloat.add Float.Model.Format.binary64
          (Float.Model.ofBits x.bits).unpack
          (Float.Model.ofBits y.bits).unpack))).isFinite = true at hFin
    rw [hNon] at hFin; cases hFin

private theorem binary64_mul_finite_operands (x y : Binary64) (h : (x.mul y).Finite) :
    x.Finite ∧ y.Finite := by
  have hFin : (decoded64 (x.mul y)).isFinite = true := (model_decoded64_finite _).mpr h
  constructor
  · by_contra hx
    have hNon := unpacked_pack_nonfinite64 _
      (unpacked_mul_nonfinite_left (Float.Model.ofBits x.bits).unpack
        (Float.Model.ofBits y.bits).unpack (unpacked_ofBits64_nonfinite x hx))
    change (Float.Model.UnpackedFloat.unpack Float.Model.Format.binary64
      (Float.Model.UnpackedFloat.pack Float.Model.Format.binary64
        (Float.Model.UnpackedFloat.mul Float.Model.Format.binary64
          (Float.Model.ofBits x.bits).unpack
          (Float.Model.ofBits y.bits).unpack))).isFinite = true at hFin
    rw [hNon] at hFin; cases hFin
  · by_contra hy
    have hNon := unpacked_pack_nonfinite64 _
      (unpacked_mul_nonfinite_right (Float.Model.ofBits x.bits).unpack
        (Float.Model.ofBits y.bits).unpack (unpacked_ofBits64_nonfinite y hy))
    change (Float.Model.UnpackedFloat.unpack Float.Model.Format.binary64
      (Float.Model.UnpackedFloat.pack Float.Model.Format.binary64
        (Float.Model.UnpackedFloat.mul Float.Model.Format.binary64
          (Float.Model.ofBits x.bits).unpack
          (Float.Model.ofBits y.bits).unpack))).isFinite = true at hFin
    rw [hNon] at hFin; cases hFin

private theorem or2Div64_nonneg_of_finite (a b : Binary64) (haFin : a.Finite) (hbFin : b.Finite)
    (haNn : 0 ≤ numerical64 a) (hbPos : 0 < numerical64 b) (hDivFin : (or2Div64 a b).Finite) :
    0 ≤ numerical64 (or2Div64 a b) := by
  have h0 : numerical64 PortableTrig.zero64 = 0 := by decide
  unfold or2Div64 at hDivFin ⊢
  dsimp only at hDivFin ⊢
  split at hDivFin
  · rename_i h1
    rw [ite_eq_left_iff.mpr fun h => absurd h1 h, h0]
  · rename_i h1
    rw [ite_eq_right_iff.mpr fun h => absurd h h1]
    split at hDivFin
    · rename_i h2
      rw [ite_eq_left_iff.mpr fun h => absurd h2 h, h0]
    · rename_i h2
      rw [ite_eq_right_iff.mpr fun h => absurd h h2]
      have hEq := binary64_div_roundNearestEven a b haFin hbFin (ne_of_gt hbPos) hDivFin
      have hRatioNn : (0 : ℝ) ≤ (numerical64 a : ℝ) / (numerical64 b : ℝ) :=
        div_nonneg (by exact_mod_cast haNn) (by exact_mod_cast hbPos.le)
      have hR : (0 : ℝ) ≤ (numerical64 (a.div b) : ℝ) := by
        rw [hEq, ← roundNearestEven_zero Float.Model.Format.binary64]
        exact roundNearestEven_mono Float.Model.Format.binary64 hRatioNn
      exact_mod_cast hR

private theorem or2Div64_le_one_of_le (a b : Binary64) (haFin : a.Finite) (hbFin : b.Finite)
    (haNn : 0 ≤ numerical64 a) (hbPos : 0 < numerical64 b)
    (hLe : numerical64 a ≤ numerical64 b) :
    (or2Div64 a b).Finite ∧ 0 ≤ numerical64 (or2Div64 a b) ∧
    numerical64 (or2Div64 a b) ≤ 1 := by
  have hDivNnQ : 0 ≤ numerical64 a / numerical64 b := div_nonneg haNn hbPos.le
  have hDivLe1Q : numerical64 a / numerical64 b ≤ 1 := (div_le_one hbPos).mpr hLe
  have hBound : |numerical64 a / numerical64 b| ≤ 65536 := by
    rw [abs_of_nonneg hDivNnQ]; linarith
  have hFin := or2Div64_finite_of_bound a b haFin hbFin (ne_of_gt hbPos) hBound
  have hNn := or2Div64_nonneg_of_finite a b haFin hbFin haNn hbPos hFin
  refine ⟨hFin, hNn, ?_⟩
  have h0 : numerical64 PortableTrig.zero64 = 0 := by decide
  unfold or2Div64 at hFin ⊢
  dsimp only at hFin ⊢
  split at hFin
  · rename_i h1
    rw [ite_eq_left_iff.mpr fun h => absurd h1 h, h0]; norm_num
  · rename_i h1
    rw [ite_eq_right_iff.mpr fun h => absurd h h1]
    split at hFin
    · rename_i h2
      rw [ite_eq_left_iff.mpr fun h => absurd h2 h, h0]; norm_num
    · rename_i h2
      rw [ite_eq_right_iff.mpr fun h => absurd h h2]
      have hEq := binary64_div_roundNearestEven a b haFin hbFin (ne_of_gt hbPos) hFin
      have hOneExact : roundNearestEven Float.Model.Format.binary64 (1 : ℝ) = 1 := by
        have h := roundNearestEven_exact64 PortableTrig.one64 or3One64_finite
        rwa [or3One64_val, Rat.cast_one] at h
      have hR : (numerical64 (a.div b) : ℝ) ≤ 1 := by
        rw [hEq, ← hOneExact]
        have hRatioLe1 : (numerical64 a : ℝ) / (numerical64 b : ℝ) ≤ 1 := by
          have h := Rat.cast_le (K := ℝ).mpr hDivLe1Q
          simpa only [Rat.cast_div, Rat.cast_one] using h
        exact roundNearestEven_mono Float.Model.Format.binary64 hRatioLe1
      exact_mod_cast hR

theorem computeTiltSums_qTilt_bounds (actCount aBase pa : Nat)
    (evtO evtE prevPi : Array Binary64)
    (hONn : Or2ArrayAll Nonneg64 evtO) (hENn : Or2ArrayAll Nonneg64 evtE)
    (hPiNn : Or2ArrayAll Nonneg64 prevPi) (hPa : pa < actCount) :
    let epsPrior64 := or2Widen (or2Admit32 or3EvtEps)
    let ts := (computeTiltSumsCosted actCount aBase pa epsPrior64 evtO evtE prevPi).val
    (ts.sumUn.Finite →
      0 ≤ numerical64 ts.sumUn ∧ ts.unPa.Finite ∧
      0 ≤ numerical64 ts.unPa ∧ numerical64 ts.unPa ≤ numerical64 ts.sumUn) ∧
    (isFiniteBits64 ts.sumUn.bits && isFiniteBits64 ts.unPa.bits &&
      or3S1Min64.less ts.sumUn && or3S1Min64.less ts.unPa = true →
      let qTiltPa := or2Div64 ts.unPa ts.sumUn
      ts.sumUn.Finite ∧ 0 < numerical64 ts.sumUn ∧ numerical64 ts.sumUn ≠ 0 ∧
      ts.unPa.Finite ∧ 0 < numerical64 ts.unPa ∧
      numerical64 ts.unPa ≤ numerical64 ts.sumUn ∧
      qTiltPa.Finite ∧ 0 ≤ numerical64 qTiltPa ∧ numerical64 qTiltPa ≤ 1 ∧
      (isFiniteBits64 qTiltPa.bits && PortableTrig.zero64.less qTiltPa = true →
        0 < numerical64 qTiltPa ∧ (PortableTrig.lnWide64 qTiltPa).Finite)) := by
  have hMain :
      let epsPrior64 := or2Widen (or2Admit32 or3EvtEps)
      let ts := (computeTiltSumsCosted actCount aBase pa epsPrior64 evtO evtE prevPi).val
      ts.sumUn.Finite →
        0 ≤ numerical64 ts.sumUn ∧ ts.unPa.Finite ∧
        0 ≤ numerical64 ts.unPa ∧ numerical64 ts.unPa ≤ numerical64 ts.sumUn := by
    dsimp only
    suffices hInv :
        let epsPrior64 := or2Widen (or2Admit32 or3EvtEps)
        let ts := (computeTiltSumsCosted actCount aBase pa epsPrior64 evtO evtE prevPi).val
        ts.sumUn.Finite →
          0 ≤ numerical64 ts.sumUn ∧
          (pa < actCount →
            ts.unPa.Finite ∧ 0 ≤ numerical64 ts.unPa ∧
            numerical64 ts.unPa ≤ numerical64 ts.sumUn) by
      intro hFin
      have hr := hInv hFin
      exact ⟨hr.1, hr.2 hPa⟩
    dsimp only
    unfold computeTiltSumsCosted
    refine or3FoldNatCosted_inv
      (fun k (acc : TiltSumAcc) =>
        acc.sumUn.Finite →
          0 ≤ numerical64 acc.sumUn ∧
          (pa < k →
            acc.unPa.Finite ∧ 0 ≤ numerical64 acc.unPa ∧
            numerical64 acc.unPa ≤ numerical64 acc.sumUn))
      actCount (TiltSumAcc.mk PortableTrig.zero64 PortableTrig.zero64) _
      (fun _ => ⟨by
          have h0 : numerical64 PortableTrig.zero64 = 0 := by decide
          rw [h0],
        fun h => absurd h (Nat.not_lt_zero _)⟩) ?_
    intro k acc hk ih hNextFin
    rw [CostedWith.op_val] at hNextFin ⊢
    dsimp only at hNextFin ⊢
    let epsPrior64 := or2Widen (or2Admit32 or3EvtEps)
    let num := or2Add64 (getB64 evtO (aBase + k)) epsPrior64
    let den := or2Add64 (getB64 evtE (aBase + k)) epsPrior64
    let wa := or2Div64 num den
    let piK := getB64 prevPi k
    let ua := or2Mul64 wa piK
    have hOps := binary64_add_finite_operands acc.sumUn ua hNextFin
    have hAcc := ih hOps.1
    have hNumG : num.Finite ∧ 0 < numerical64 num := by
      have hNn := getB64_nonneg hONn (aBase + k)
      have hFin := nonneg64_finite' hNn
      have hGe0 := nonneg64_numerical_nonneg hNn
      have hLeMax := numerical64_le_maxFinite64' hFin
      have hSumLe : (numerical64 (getB64 evtO (aBase + k)) : ℝ) +
          (numerical64 or3EvtEps64 : ℝ) ≤
          (numerical64 or3MaxFinite64 : ℝ) + 1 := by
        have hLeR : (numerical64 (getB64 evtO (aBase + k)) : ℝ) ≤
            (numerical64 or3MaxFinite64 : ℝ) := by exact_mod_cast hLeMax
        linarith [or3EvtEps64_le_one]
      have hR := binary64_add_small_pos_finite_and_ge (getB64 evtO (aBase + k)) or3EvtEps64
        hFin hGe0 or3EvtEps64_finite or3EvtEps64_pos hSumLe
      exact ⟨hR.1, hR.2.2⟩
    have hDenG : den.Finite ∧ 0 < numerical64 den := by
      have hNn := getB64_nonneg hENn (aBase + k)
      have hFin := nonneg64_finite' hNn
      have hGe0 := nonneg64_numerical_nonneg hNn
      have hLeMax := numerical64_le_maxFinite64' hFin
      have hSumLe : (numerical64 (getB64 evtE (aBase + k)) : ℝ) +
          (numerical64 or3EvtEps64 : ℝ) ≤
          (numerical64 or3MaxFinite64 : ℝ) + 1 := by
        have hLeR : (numerical64 (getB64 evtE (aBase + k)) : ℝ) ≤
            (numerical64 or3MaxFinite64 : ℝ) := by exact_mod_cast hLeMax
        linarith [or3EvtEps64_le_one]
      have hR := binary64_add_small_pos_finite_and_ge (getB64 evtE (aBase + k)) or3EvtEps64
        hFin hGe0 or3EvtEps64_finite or3EvtEps64_pos hSumLe
      exact ⟨hR.1, hR.2.2⟩
    have hUaNn : 0 ≤ numerical64 ua := by
      have h0 : numerical64 PortableTrig.zero64 = 0 := by decide
      have hUaFin : ua.Finite := hOps.2
      dsimp only [ua] at hUaFin ⊢
      unfold or2Mul64 at hUaFin ⊢
      dsimp only at hUaFin ⊢
      split at hUaFin
      · rename_i h1
        rw [ite_eq_left_iff.mpr fun h => absurd h1 h, h0]
      · rename_i h1
        rw [ite_eq_right_iff.mpr fun h => absurd h h1]
        split at hUaFin
        · rename_i h2
          rw [ite_eq_left_iff.mpr fun h => absurd h2 h, h0]
        · rename_i h2
          rw [ite_eq_right_iff.mpr fun h => absurd h h2]
          have hMOps := binary64_mul_finite_operands wa piK hUaFin
          have hWaNn := or2Div64_nonneg_of_finite num den hNumG.1 hDenG.1 hNumG.2.le hDenG.2 hMOps.1
          have hPiKNn := nonneg64_numerical_nonneg (getB64_nonneg hPiNn k)
          have hEq := binary64_mul_roundNearestEven wa piK hMOps.1 hMOps.2 hUaFin
          have hR : (0 : ℝ) ≤ (numerical64 (wa.mul piK) : ℝ) := by
            rw [hEq, ← roundNearestEven_zero Float.Model.Format.binary64]
            exact roundNearestEven_mono Float.Model.Format.binary64
              (mul_nonneg (by exact_mod_cast hWaNn) (by exact_mod_cast hPiKNn))
          exact_mod_cast hR
    have hAddEq := binary64_add_roundNearestEven acc.sumUn ua hOps.1 hOps.2 hNextFin
    have hAccLe : numerical64 acc.sumUn ≤ numerical64 (or2Add64 acc.sumUn ua) := by
      have hSelf := roundNearestEven_exact64 acc.sumUn hOps.1
      have hR : (numerical64 acc.sumUn : ℝ) ≤ (numerical64 (acc.sumUn.add ua) : ℝ) := by
        rw [hAddEq, ← hSelf]
        have hUaR : (0 : ℝ) ≤ (numerical64 ua : ℝ) := by exact_mod_cast hUaNn
        exact roundNearestEven_mono Float.Model.Format.binary64 (by linarith)
      exact_mod_cast hR
    have hUaLe : numerical64 ua ≤ numerical64 (or2Add64 acc.sumUn ua) := by
      have hSelf := roundNearestEven_exact64 ua hOps.2
      have hR : (numerical64 ua : ℝ) ≤ (numerical64 (acc.sumUn.add ua) : ℝ) := by
        rw [hAddEq, ← hSelf]
        have hAccR : (0 : ℝ) ≤ (numerical64 acc.sumUn : ℝ) := by exact_mod_cast hAcc.1
        exact roundNearestEven_mono Float.Model.Format.binary64 (by linarith)
      exact_mod_cast hR
    refine ⟨le_trans hAcc.1 hAccLe, fun hLt => ?_⟩
    by_cases hEq : k = pa
    · subst hEq
      simp only [beq_self_eq_true, ↓reduceIte]
      exact ⟨hOps.2, hUaNn, hUaLe⟩
    · have hBeq : (k == pa) = false := beq_eq_false_iff_ne.mpr hEq
      simp only [hBeq, Bool.false_eq_true, ↓reduceIte]
      have hPrev := hAcc.2 (by omega)
      exact ⟨hPrev.1, hPrev.2.1, le_trans hPrev.2.2 hAccLe⟩
  refine ⟨hMain, ?_⟩
  dsimp only
  intro hCond
  let ts := (computeTiltSumsCosted actCount aBase pa
    (or2Widen (or2Admit32 or3EvtEps)) evtO evtE prevPi).val
  have h1 : isFiniteBits64 ts.sumUn.bits = true ∧ isFiniteBits64 ts.unPa.bits = true ∧
      or3S1Min64.less ts.sumUn = true ∧ or3S1Min64.less ts.unPa = true := by
    simp only [Bool.and_eq_true] at hCond
    exact ⟨hCond.1.1.1, hCond.1.1.2, hCond.1.2, hCond.2⟩
  have hSumFin := (isFiniteBits64_iff _).mp h1.1
  have hUnFin := (isFiniteBits64_iff _).mp h1.2.1
  have hSumPos : 0 < numerical64 ts.sumUn := by
    have hL := h1.2.2.1
    rw [numerical64_less or3S1Min64 _ or3S1Min64_finite hSumFin] at hL
    exact lt_trans or3S1Min64_pos (of_decide_eq_true hL)
  have hUnPos : 0 < numerical64 ts.unPa := by
    have hL := h1.2.2.2
    rw [numerical64_less or3S1Min64 _ or3S1Min64_finite hUnFin] at hL
    exact lt_trans or3S1Min64_pos (of_decide_eq_true hL)
  have hRel := hMain hSumFin
  have hDiv := or2Div64_le_one_of_le _ _ hUnFin hSumFin hRel.2.2.1 hSumPos hRel.2.2.2
  refine ⟨hSumFin, hSumPos, ne_of_gt hSumPos, hUnFin, hUnPos, hRel.2.2.2,
    hDiv.1, hDiv.2.1, hDiv.2.2, fun hQCond => ?_⟩
  simp only [Bool.and_eq_true] at hQCond
  have hQLt := hQCond.2
  rw [numerical64_less PortableTrig.zero64 _ or3Zero64_finite hDiv.1] at hQLt
  have h0 : numerical64 PortableTrig.zero64 = 0 := by decide
  rw [h0] at hQLt
  have hQPos := of_decide_eq_true hQLt
  exact ⟨hQPos,
    AcornVerif.PortableLnWideError.lnWide64_finite_of_pos_finite _ hDiv.1 hQPos⟩

private theorem binary32_sub_self_zero (q : Binary32) (hq : q.Finite) :
    (q.sub q).Finite ∧ numerical32 (q.sub q) = 0 := by
  have hNorm := model_sub_normalized Float.Model.Format.binary32 _ _
    (canonical32 q hq).2.1 (canonical32 q hq).2.1
  let u := Float.Model.UnpackedFloat.sub Float.Model.Format.binary32 (decoded32 q) (decoded32 q)
  have hVal : (unpackedValue u : ℝ) = 0 := by
    have hR := unpackedValue_sub_roundNearestEven Float.Model.Format.binary32 _ _
      (canonical32 q hq).2.1 (canonical32 q hq).2.1
    rw [sub_self, roundNearestEven_zero] at hR
    exact hR
  have hFits : ModelFits Float.Model.Format.binary32 u := by
    cases hU : u with
    | notANumber =>
      have hF := model_normalized_finite Float.Model.Format.binary32 u hNorm
      rw [hU] at hF; cases hF
    | infinity _ =>
      have hF := model_normalized_finite Float.Model.Format.binary32 u hNorm
      rw [hU] at hF; cases hF
    | zero _ => trivial
    | finite s m e hp =>
      rw [hU] at hVal
      have hAbs := model_finite_abs s m e hp
      rw [← Rat.cast_zero (α := ℝ)] at hVal
      have hQ0 : unpackedValue (Float.Model.UnpackedFloat.finite s m e hp) = 0 :=
        (Rat.cast_inj (α := ℝ)).mp hVal
      rw [hQ0, abs_zero] at hAbs
      have hmPos : (0 : ℚ) < (m : ℚ) := Nat.cast_pos.mpr hp
      have hP := mul_pos hmPos (zpow_pos (by norm_num : (0 : ℚ) < 2) e)
      linarith
  have hDec : decoded32 (q.sub q) = u := by
    change Float.Model.UnpackedFloat.unpack Float.Model.Format.binary32
      (Float.Model.UnpackedFloat.pack Float.Model.Format.binary32
        (Float.Model.UnpackedFloat.sub Float.Model.Format.binary32
          (Float32.Model.ofBits q.bits).unpack (Float32.Model.ofBits q.bits).unpack)) = u
    rw [model_ofBits32_decoded q hq]
    exact model_unpack_pack_normalized Float.Model.Format.binary32 u hNorm hFits
  have hFin : (q.sub q).Finite :=
    (model_decoded32_finite _).mp
      (hDec ▸ model_normalized_finite Float.Model.Format.binary32 u hNorm)
  have hNum : numerical32 (q.sub q) = 0 := by
    have hR : (numerical32 (q.sub q) : ℝ) = 0 := by
      change (unpackedValue (decoded32 (q.sub q)) : ℝ) = 0
      rw [hDec]; exact hVal
    exact (Rat.cast_inj (α := ℝ)).mp (by simpa using hR)
  exact ⟨hFin, hNum⟩

private theorem or3SelectTie32_self (q : Binary32) (hq : q.Finite) :
    or3SelectTie32 q q = true := by
  have hSub := binary32_sub_self_zero q hq
  have hF1 : isFiniteBits32 q.bits = true := (isFiniteBits32_iff_or2 q).mpr hq
  have hF2 : isFiniteBits32 (q.sub q).bits = true := (isFiniteBits32_iff_or2 (q.sub q)).mpr hSub.1
  have hLoFin : or3TieWindow.negate.Finite := by decide
  have hHiFin : or3TieWindow.Finite := by decide
  have hLoLt : or3TieWindow.negate.less Binary32.zero = true := by decide
  have hHiGt : Binary32.zero.less or3TieWindow = true := by decide
  have hZ0 : numerical32 Binary32.zero = 0 := by decide
  have hZFin : Binary32.zero.Finite := by decide
  have hLoNeg : numerical32 or3TieWindow.negate < 0 := by
    rw [numerical32_less _ _ hLoFin hZFin, hZ0] at hLoLt
    exact of_decide_eq_true hLoLt
  have hHiPos : 0 < numerical32 or3TieWindow := by
    rw [numerical32_less _ _ hZFin hHiFin, hZ0] at hHiGt
    exact of_decide_eq_true hHiGt
  have hNotLo : (q.sub q).less or3TieWindow.negate = false := by
    rw [numerical32_less _ _ hSub.1 hLoFin, hSub.2]
    exact decide_eq_false (not_lt_of_ge hLoNeg.le)
  have hNotHi : or3TieWindow.less (q.sub q) = false := by
    rw [numerical32_less _ _ hHiFin hSub.1, hSub.2]
    exact decide_eq_false (not_lt_of_ge hHiPos.le)
  unfold or3SelectTie32
  simp only [hF1, hF2, hNotLo, hNotHi, Bool.not_true, Bool.not_false, Bool.or_self,
    Bool.false_eq_true, ↓reduceIte, Bool.and_self]

private theorem or3FirstLegal_allowed {maxActions : Word.Count}
    (mask : ActionMask maxActions) :
    mask.allowed[(or3FirstLegalCosted mask).val] = true := by
  have hRec : ∀ (rem i : Nat), i + rem = maxActions.word.toNat →
      (∀ k (hk : k < maxActions.word.toNat), k < i → mask.allowed[k]'hk = false) →
      match (or3FindLegalRecCosted mask.allowed rem i).val with
      | some a => mask.allowed[a] = true
      | none => ∀ k (hk : k < maxActions.word.toNat), mask.allowed[k]'hk = false := by
    intro rem
    induction rem with
    | zero =>
      intro i hEq hPrev
      unfold or3FindLegalRecCosted
      rw [CostedWith.op_val]
      intro k hk
      exact hPrev k hk (by omega)
    | succ r ih =>
      intro i hEq hPrev
      unfold or3FindLegalRecCosted
      rw [CostedWith.charge_val]
      have hi : i < maxActions.word.toNat := by omega
      simp only [hi, ↓reduceDIte]
      cases hAl : mask.allowed[i]'hi
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact ih (i + 1) (by omega) fun k hk hLt => by
          by_cases hE : k = i
          · subst hE; exact hAl
          · exact hPrev k hk (by omega)
      · simp only [↓reduceIte, CostedWith.op_val]
        exact hAl
  have h0 := hRec maxActions.word.toNat 0 (by omega) (fun _ _ h => absurd h (Nat.not_lt_zero _))
  cases hF : (or3FindLegalRecCosted mask.allowed maxActions.word.toNat 0).val with
  | some a =>
    have hVal : (or3FirstLegalCosted mask).val = a := by
      unfold or3FirstLegalCosted
      rw [or3CostedBind_val, hF, CostedWith.op_val]
    rw [hF] at h0
    exact (congrArg (fun x : Fin maxActions.word.toNat => mask.allowed[x]) hVal).trans h0
  | none =>
    rw [hF] at h0
    obtain ⟨a0, ha0⟩ := mask.nonempty
    have hf := h0 a0.val a0.isLt
    have ht : mask.allowed[a0.val]'a0.isLt = true := ha0
    rw [hf] at ht
    cases ht

private theorem policyPiQMax_attained {maxActions : Word.Count} (qVals : Array Binary32)
    (mask : ActionMask maxActions) (fl : Fin maxActions.word.toNat)
    (hFl : mask.allowed[fl] = true) :
    ∃ j : Fin maxActions.word.toNat,
      mask.allowed[j] = true ∧
      getB32 qVals j.val = (policyPiQMaxCosted qVals mask fl.val).val := by
  unfold policyPiQMaxCosted
  refine or3FoldNatCosted_const_inv
    (fun best : Binary32 => ∃ j : Fin maxActions.word.toNat,
      mask.allowed[j] = true ∧ getB32 qVals j.val = best)
    maxActions.word.toNat (getB32 qVals fl.val) _ ⟨fl, hFl, rfl⟩ ?_
  intro k best hk ih
  rw [CostedWith.op_val]
  simp only [hk, ↓reduceDIte]
  cases hAl : mask.allowed[k]'hk
  · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih
  · simp only [↓reduceIte]
    split
    · exact ⟨⟨k, hk⟩, hAl, rfl⟩
    · exact ih

theorem recordPolicyPi_nTied_pos_and_le_one (w : WireInterface)
    (qVals : Array Binary32) (mask : ActionMask w.iface.maxActions)
    (hQFin : Or2ArrayAll Binary32.Finite qVals) :
    let qMax := (policyPiQMaxCosted qVals mask (or3FirstLegalCosted mask).val.val).val
    let cnt := (policyPiCountsCosted qVals mask qMax).val
    let pi := (recordPolicyPiCosted qVals mask).val
    1 ≤ cnt.nTied ∧ cnt.nTied ≤ cnt.nLegal ∧
    pi.size = w.iface.maxActions.word.toNat ∧
    Or2ArrayAll Nonneg64 pi ∧
    (∀ i (hi : i < pi.size), 0 ≤ numerical64 (pi[i]'hi) ∧ numerical64 (pi[i]'hi) ≤ 1) := by
  dsimp only
  have hFl := or3FirstLegal_allowed mask
  obtain ⟨j0, hj0Al, hj0Eq⟩ :=
    policyPiQMax_attained qVals mask (or3FirstLegalCosted mask).val hFl
  have hQMaxFin :
      (policyPiQMaxCosted qVals mask (or3FirstLegalCosted mask).val.val).val.Finite := by
    rw [← hj0Eq]
    exact getB32_prop hQFin (by decide) j0.val
  have hCntB := policyPiCounts_bounds qVals mask
    (policyPiQMaxCosted qVals mask (or3FirstLegalCosted mask).val.val).val
  have hTiedPos : 1 ≤ (policyPiCountsCosted qVals mask
      (policyPiQMaxCosted qVals mask (or3FirstLegalCosted mask).val.val).val).val.nTied := by
    suffices hInv :
        j0.val < w.iface.maxActions.word.toNat →
        1 ≤ (policyPiCountsCosted qVals mask
          (policyPiQMaxCosted qVals mask (or3FirstLegalCosted mask).val.val).val).val.nTied from
      hInv j0.isLt
    unfold policyPiCountsCosted
    refine or3FoldNatCosted_inv (fun k (acc : PolicyPiCounts) => j0.val < k → 1 ≤ acc.nTied)
      w.iface.maxActions.word.toNat (PolicyPiCounts.mk 0 0) _
      (fun h => absurd h (Nat.not_lt_zero _)) ?_
    intro k acc hk ih hLt
    rw [CostedWith.op_val]
    simp only [hk, ↓reduceDIte]
    by_cases hEq : j0.val = k
    · have hAlK : mask.allowed[k]'hk = true := by
        have hFin : j0 = ⟨k, hk⟩ := Fin.ext hEq
        simpa [hFin] using hj0Al
      have hTieK : or3SelectTie32 (getB32 qVals k)
          (policyPiQMaxCosted qVals mask (or3FirstLegalCosted mask).val.val).val = true := by
        rw [← hEq, hj0Eq]
        exact or3SelectTie32_self _ hQMaxFin
      simp only [hAlK, hTieK, ↓reduceIte]
      omega
    · have hPrev := ih (by omega)
      cases hAl : mask.allowed[k]'hk
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact hPrev
      · simp only [↓reduceIte]; split <;> omega
  have hPiWf := recordPolicyPi_preserves_wf qVals mask
  refine ⟨hTiedPos, hCntB.2.2, hPiWf.1, hPiWf.2, ?_⟩
  let eps64 := or2Widen (or2Admit32 or3Epsilon)
  let omEps64 := or2Sub64 PortableTrig.one64 eps64
  have hEpsFin : eps64.Finite := by decide
  have hOmEpsFin : omEps64.Finite := by decide
  have hEpsPos : 0 < numerical64 eps64 := by
    have h := numerical64_less PortableTrig.zero64 eps64 or3Zero64_finite hEpsFin
    have hb : PortableTrig.zero64.less eps64 = true := by decide
    have h0 : numerical64 PortableTrig.zero64 = 0 := by decide
    rw [hb, h0] at h; exact of_decide_eq_true h.symm
  have hOmEpsPos : 0 < numerical64 omEps64 := by
    have h := numerical64_less PortableTrig.zero64 omEps64 or3Zero64_finite hOmEpsFin
    have hb : PortableTrig.zero64.less omEps64 = true := by decide
    have h0 : numerical64 PortableTrig.zero64 = 0 := by decide
    rw [hb, h0] at h; exact of_decide_eq_true h.symm
  have hEpsSum1 : numerical64 eps64 + numerical64 omEps64 = 1 := by
    have hAdd : or2Add64 eps64 omEps64 = PortableTrig.one64 := by decide
    have hE := binary64_add_roundNearestEven eps64 omEps64 hEpsFin hOmEpsFin
      (by change (or2Add64 eps64 omEps64).Finite; rw [hAdd]; exact or3One64_finite)
    have hEpsExact : numerical64 eps64 = (13421773 : ℚ) / 268435456 := by
      have hF := numerical64_fieldUnits eps64 hEpsFin
      rw [model_word64_sign] at hF
      have hSign : signCoefficient (if (eps64.bits &&& 0x8000000000000000 != 0) = true then
          Float.Model.UnpackedFloat.Sign.negative else
          Float.Model.UnpackedFloat.Sign.positive) = 1 := by
        decide
      have hMag : eps64.magnitude = 0x3fa99999a0000000 := by decide
      have hUnits : fieldUnits 52 0x3fa99999a0000000 = 13421773 * 2 ^ 1046 := by
        unfold fieldUnits
        dsimp only
        have hD : 0x3fa99999a0000000 / 2 ^ 52 = 1018 := by decide
        have hM : 0x3fa99999a0000000 % 2 ^ 52 = 2702159883796480 := by decide
        have hNe : (1018 : Nat) ≠ 0 := by decide
        rw [hD, hM, ite_eq_right_iff.mpr fun h => absurd h hNe]
        have hC : 2 ^ 52 + 2702159883796480 = 13421773 * 2 ^ 29 := by decide
        rw [hC, mul_assoc, ← pow_add]
      rw [hF, hSign, hMag, one_mul, hUnits, Nat.cast_mul, Nat.cast_pow]
      change ((13421773 : ℚ) * (2 : ℚ) ^ 1046) * (2 : ℚ) ^ (-1074 : Int) =
        13421773 / 268435456
      rw [← zpow_natCast (2 : ℚ) 1046, mul_assoc,
        ← zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0),
        show ((1046 : Nat) : Int) + (-1074 : Int) = -28 from rfl]
      norm_num
    have hOmExact : numerical64 omEps64 = (255013683 : ℚ) / 268435456 := by
      have hSub := binary64_sub_roundNearestEven PortableTrig.one64 eps64 or3One64_finite hEpsFin
        hOmEpsFin
      have hDiff : (numerical64 PortableTrig.one64 : ℝ) - (numerical64 eps64 : ℝ) =
          ((255013683 : Int) : ℝ) * (2 : ℝ) ^ (-28 : Int) := by
        rw [or3One64_val, hEpsExact]; norm_num
      have hRne := roundNearestEven_dyadic_exact Float.Model.Format.binary64 255013683 (-28)
        (by decide) (by decide)
      rw [hDiff, hRne] at hSub
      have hQ : (numerical64 omEps64 : ℝ) = (((255013683 : ℚ) / 268435456 : ℚ) : ℝ) := by
        rw [show (numerical64 omEps64 : ℝ) =
            (numerical64 (PortableTrig.one64.sub eps64) : ℝ) from rfl,
          hSub]
        norm_num
      exact (Rat.cast_inj (α := ℝ)).mp hQ
    rw [hEpsExact, hOmExact]; norm_num
  have hActLe : w.iface.maxActions.word.toNat ≤ 4096 := w.actionsBounded
  have hDL := smallNat_toBinary64_guards hCntB.1 (Nat.le_trans hCntB.2.1 hActLe)
  have hDT := smallNat_toBinary64_guards hTiedPos
    (Nat.le_trans hCntB.2.2 (Nat.le_trans hCntB.2.1 hActLe))
  have hDivLe : ∀ (x d : Binary64), x.Finite → 0 < numerical64 x → numerical64 x ≤ 1 →
      d.Finite → 1 ≤ numerical64 d →
      (or2Div64 x d).Finite ∧ 0 ≤ numerical64 (or2Div64 x d) ∧
      numerical64 (or2Div64 x d) ≤ numerical64 x := by
    intro x d hxFin hxPos hxLe1 hdFin hdGe1
    have hdPos : 0 < numerical64 d := lt_of_lt_of_le zero_lt_one hdGe1
    have hRatioLe : numerical64 x / numerical64 d ≤ numerical64 x :=
      div_le_self hxPos.le hdGe1
    have hDiv := or2Div64_le_one_of_le x d hxFin hdFin hxPos.le hdPos (le_trans hxLe1 hdGe1)
    refine ⟨hDiv.1, hDiv.2.1, ?_⟩
    have h0 : numerical64 PortableTrig.zero64 = 0 := by decide
    have hDivFin : (or2Div64 x d).Finite := hDiv.1
    unfold or2Div64 at hDivFin ⊢
    dsimp only at hDivFin ⊢
    split at hDivFin
    · rename_i h1
      rw [ite_eq_left_iff.mpr fun h => absurd h1 h, h0]; exact hxPos.le
    · rename_i h1
      rw [ite_eq_right_iff.mpr fun h => absurd h h1]
      split at hDivFin
      · rename_i h2
        rw [ite_eq_left_iff.mpr fun h => absurd h2 h, h0]; exact hxPos.le
      · rename_i h2
        rw [ite_eq_right_iff.mpr fun h => absurd h h2]
        have hEq := binary64_div_roundNearestEven x d hxFin hdFin (ne_of_gt hdPos) hDivFin
        have hSelf := roundNearestEven_exact64 x hxFin
        have hRatR : (numerical64 x : ℝ) / (numerical64 d : ℝ) ≤ (numerical64 x : ℝ) := by
          have h := Rat.cast_le (K := ℝ).mpr hRatioLe
          simpa only [Rat.cast_div] using h
        have hR : (numerical64 (x.div d) : ℝ) ≤ (numerical64 x : ℝ) :=
          calc (numerical64 (x.div d) : ℝ)
              = roundNearestEven Float.Model.Format.binary64
                  ((numerical64 x : ℝ) / (numerical64 d : ℝ)) := hEq
            _ ≤ roundNearestEven Float.Model.Format.binary64 (numerical64 x : ℝ) :=
                roundNearestEven_mono Float.Model.Format.binary64 hRatR
            _ = (numerical64 x : ℝ) := hSelf
        exact_mod_cast hR
  have hEpsLe1 : numerical64 eps64 ≤ 1 := by linarith
  have hOmEpsLe1 : numerical64 omEps64 ≤ 1 := by linarith
  let cnt := (policyPiCountsCosted qVals mask
    (policyPiQMaxCosted qVals mask (or3FirstLegalCosted mask).val.val).val).val
  have hPExp := hDivLe eps64 (Binary64.ofUInt64 cnt.nLegal.toUInt64) hEpsFin hEpsPos hEpsLe1
    hDL.1 (by rw [hDL.2.1]; exact_mod_cast hCntB.1)
  have hPGrd := hDivLe omEps64 (Binary64.ofUInt64 cnt.nTied.toUInt64) hOmEpsFin hOmEpsPos hOmEpsLe1
    hDT.1 (by rw [hDT.2.1]; exact_mod_cast hTiedPos)
  have h0Val : numerical64 PortableTrig.zero64 = 0 := by decide
  have hPExpLe1 : numerical64 (or2AdmitNonneg64
      (or2Div64 eps64 (Binary64.ofUInt64 cnt.nLegal.toUInt64))) ≤ 1 := by
    unfold or2AdmitNonneg64
    split
    · exact le_trans hPExp.2.2 hEpsLe1
    · rw [h0Val]; norm_num
  have hPTiedLe1 : numerical64 (or2AdmitNonneg64
      (or2Add64 (or2Div64 eps64 (Binary64.ofUInt64 cnt.nLegal.toUInt64))
        (or2Div64 omEps64 (Binary64.ofUInt64 cnt.nTied.toUInt64)))) ≤ 1 := by
    unfold or2AdmitNonneg64
    split
    · rename_i hCond
      have hAddFin : (or2Add64 (or2Div64 eps64 (Binary64.ofUInt64 cnt.nLegal.toUInt64))
          (or2Div64 omEps64 (Binary64.ofUInt64 cnt.nTied.toUInt64))).Finite :=
        nonneg64_finite' hCond
      have hAddEq := binary64_add_roundNearestEven _ _ hPExp.1 hPGrd.1 hAddFin
      have hOneExact : roundNearestEven Float.Model.Format.binary64 (1 : ℝ) = 1 := by
        have h := roundNearestEven_exact64 PortableTrig.one64 or3One64_finite
        rwa [or3One64_val, Rat.cast_one] at h
      have hSumLe1 : (numerical64 (or2Div64 eps64 (Binary64.ofUInt64 cnt.nLegal.toUInt64)) : ℝ) +
          (numerical64 (or2Div64 omEps64 (Binary64.ofUInt64 cnt.nTied.toUInt64)) : ℝ) ≤ 1 := by
        have hQ : numerical64 (or2Div64 eps64 (Binary64.ofUInt64 cnt.nLegal.toUInt64)) +
            numerical64 (or2Div64 omEps64 (Binary64.ofUInt64 cnt.nTied.toUInt64)) ≤ 1 := by
          linarith [hPExp.2.2, hPGrd.2.2, hEpsSum1]
        have hR := Rat.cast_le (K := ℝ).mpr hQ
        simpa only [Rat.cast_add, Rat.cast_one] using hR
      have hR : (numerical64 ((or2Div64 eps64 (Binary64.ofUInt64 cnt.nLegal.toUInt64)).add
          (or2Div64 omEps64 (Binary64.ofUInt64 cnt.nTied.toUInt64))) : ℝ) ≤ 1 := by
        rw [hAddEq, ← hOneExact]
        exact roundNearestEven_mono Float.Model.Format.binary64 hSumLe1
      exact_mod_cast hR
    · rw [h0Val]; norm_num
  have hAllLe1 :
      Or2ArrayAll (fun x => numerical64 x ≤ 1) (recordPolicyPiCosted qVals mask).val := by
    unfold recordPolicyPiCosted
    simp only [or3CostedBind_val]
    refine or3FoldNatCosted_const_inv (Or2ArrayAll (fun x => numerical64 x ≤ 1))
      w.iface.maxActions.word.toNat (Array.mkEmpty w.iface.maxActions.word.toNat) _
      or2ArrayAll_empty ?_
    intro k out hk hOut
    rw [CostedWith.op_val]
    refine or2ArrayAll_push hOut ?_
    simp only [hk, ↓reduceDIte]
    have hLPos : 0 < (policyPiCountsCosted qVals mask
        (policyPiQMaxCosted qVals mask (or3FirstLegalCosted mask).val.val).val).val.nLegal :=
      Nat.lt_of_lt_of_le Nat.zero_lt_one hCntB.1
    have hTPos : 0 < (policyPiCountsCosted qVals mask
        (policyPiQMaxCosted qVals mask (or3FirstLegalCosted mask).val.val).val).val.nTied :=
      Nat.lt_of_lt_of_le Nat.zero_lt_one hTiedPos
    split
    · split
      · exact hPTiedLe1
      · exact hPExpLe1
    · rw [h0Val]; norm_num
  intro i hi
  exact ⟨nonneg64_numerical_nonneg (hPiWf.2 i hi), hAllLe1 i hi⟩

private theorem finite32_widen_sq_bound (x : Binary32) (hx : x.Finite) :
    let x64 := or2Widen x
    let sq := or2Mul64 x64 x64
    sq.Finite ∧ 0 ≤ numerical64 sq ∧ (numerical64 sq : ℝ) ≤ (2 : ℝ) ^ (257 : Int) := by
  have hFlushFin : (flushSub32 x).Finite := by
    unfold flushSub32
    split
    · exact nonneg32_finite' or2Zero32_nonneg
    · exact hx
  have hWFin : (or2Widen x).Finite := Conversion.widen_finite (flushSub32 x) hFlushFin
  have hWVal : numerical64 (or2Widen x) = numerical32 (flushSub32 x) :=
    numerical_widen_exact (flushSub32 x) hFlushFin
  have hAbs32Lt : |numerical32 (flushSub32 x)| < (2 : ℚ) ^ (128 : Int) := by
    have hMagLe : (flushSub32 x).magnitude ≤ 0x7f7fffff := by
      have hLt : (flushSub32 x).magnitude < 0x7f800000 := hFlushFin
      omega
    have hAbsF : |numerical32 (flushSub32 x)| =
        (fieldUnits 23 (flushSub32 x).magnitude : ℚ) * (2 : ℚ) ^ (-149 : Int) := by
      have hF := numerical32_fieldUnits (flushSub32 x) hFlushFin
      rw [hF, abs_mul, abs_mul]
      have hSignAbs : |signCoefficient (Float.Model.UnpackedFloat.Sign.ofBitVec
          (Float.Model.UnpackedFloat.unpackSign (spec := Float.Model.Format.binary32)
            (flushSub32 x).bits.toBitVec))| = 1 := by
        cases Float.Model.UnpackedFloat.Sign.ofBitVec
          (Float.Model.UnpackedFloat.unpackSign (spec := Float.Model.Format.binary32)
            (flushSub32 x).bits.toBitVec) <;> decide
      rw [hSignAbs, one_mul, abs_of_nonneg (Nat.cast_nonneg _),
        abs_of_nonneg (zpow_nonneg (by norm_num) _)]
    have hFuMono : fieldUnits 23 (flushSub32 x).magnitude ≤ fieldUnits 23 0x7f7fffff := by
      unfold fieldUnits
      dsimp only
      have hD1 : (flushSub32 x).magnitude / 2 ^ 23 ≤ 254 := by omega
      have hD2 : 0x7f7fffff / 2 ^ 23 = 254 := by decide
      have hM2 : 0x7f7fffff % 2 ^ 23 = 2 ^ 23 - 1 := by decide
      have h254 : (if (254 : Nat) = 0 then (2 ^ 23 - 1) else
          (2 ^ 23 + (2 ^ 23 - 1)) * 2 ^ (254 - 1)) =
          (2 ^ 23 + (2 ^ 23 - 1)) * 2 ^ (254 - 1) := by decide
      rw [hD2, hM2, h254]
      by_cases hZ : (flushSub32 x).magnitude / 2 ^ 23 = 0
      · rw [ite_eq_left_iff.mpr fun h => absurd hZ h]
        have hModLt : (flushSub32 x).magnitude % 2 ^ 23 < 2 ^ 23 := Nat.mod_lt _ (by decide)
        have hPow : 1 ≤ 2 ^ (254 - 1) := Nat.one_le_pow _ _ (by decide)
        calc (flushSub32 x).magnitude % 2 ^ 23
            ≤ 2 ^ 23 + (2 ^ 23 - 1) := by omega
          _ ≤ (2 ^ 23 + (2 ^ 23 - 1)) * 2 ^ (254 - 1) := Nat.le_mul_of_pos_right _ hPow
      · rw [ite_eq_right_iff.mpr fun h => absurd h hZ]
        have hModLe : (flushSub32 x).magnitude % 2 ^ 23 ≤ 2 ^ 23 - 1 := by
          have := Nat.mod_lt (flushSub32 x).magnitude (by decide : 0 < 2 ^ 23); omega
        exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by decide) (by omega))
    have hMaxLt :
        (fieldUnits 23 0x7f7fffff : ℚ) * (2 : ℚ) ^ (-149 : Int) < (2 : ℚ) ^ (128 : Int) := by
      have hFu : fieldUnits 23 0x7f7fffff = (2 ^ 24 - 1) * 2 ^ 253 := by
        unfold fieldUnits
        have hD : 0x7f7fffff / 2 ^ 23 = 254 := by decide
        have hM : 0x7f7fffff % 2 ^ 23 = 2 ^ 23 - 1 := by decide
        rw [hD, hM, ite_eq_right_iff.mpr (by decide)]
        have hC : 2 ^ 23 + (2 ^ 23 - 1) = 2 ^ 24 - 1 := by decide
        rw [hC]
      rw [hFu, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast (2 : ℚ) 253,
        mul_assoc, ← zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0),
        show ((253 : Nat) : Int) + (-149 : Int) = 104 from rfl]
      have hL : ((2 ^ 24 - 1 : Nat) : ℚ) < (2 : ℚ) ^ (24 : Int) := by norm_num
      have hM := mul_lt_mul_of_pos_right hL (zpow_pos (by norm_num : (0 : ℚ) < 2) (104 : Int))
      have hC : (2 : ℚ) ^ (24 : Int) * (2 : ℚ) ^ (104 : Int) = (2 : ℚ) ^ (128 : Int) := by
        rw [← zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]; norm_num
      exact lt_of_lt_of_eq hM hC
    rw [hAbsF]
    have hLeQ : (fieldUnits 23 (flushSub32 x).magnitude : ℚ) * (2 : ℚ) ^ (-149 : Int) ≤
        (fieldUnits 23 0x7f7fffff : ℚ) * (2 : ℚ) ^ (-149 : Int) :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hFuMono) (zpow_nonneg (by norm_num) _)
    exact lt_of_le_of_lt hLeQ hMaxLt
  have hAbsWR : |(numerical64 (or2Widen x) : ℝ)| < (2 : ℝ) ^ (128 : Int) := by
    rw [hWVal, ← Rat.cast_abs]
    have h := Rat.cast_lt (K := ℝ).mpr hAbs32Lt
    simpa only [Rat.cast_zpow, Rat.cast_ofNat] using h
  have hSqNn : (0 : ℝ) ≤ (numerical64 (or2Widen x) : ℝ) * (numerical64 (or2Widen x) : ℝ) :=
    mul_self_nonneg _
  have hSqLt : (numerical64 (or2Widen x) : ℝ) * (numerical64 (or2Widen x) : ℝ) <
      (2 : ℝ) ^ (256 : Int) := by
    have hEq : (numerical64 (or2Widen x) : ℝ) * (numerical64 (or2Widen x) : ℝ) =
        |(numerical64 (or2Widen x) : ℝ)| * |(numerical64 (or2Widen x) : ℝ)| := by
      rw [← abs_mul, abs_of_nonneg (mul_self_nonneg _)]
    rw [hEq]
    have hM := mul_lt_mul'' hAbsWR hAbsWR (abs_nonneg _) (abs_nonneg _)
    have hC : (2 : ℝ) ^ (128 : Int) * (2 : ℝ) ^ (128 : Int) = (2 : ℝ) ^ (256 : Int) := by
      rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
    exact lt_of_lt_of_eq hM hC
  have hMulFin : ((or2Widen x).mul (or2Widen x)).Finite ∧
      0 ≤ numerical64 ((or2Widen x).mul (or2Widen x)) ∧
      (numerical64 ((or2Widen x).mul (or2Widen x)) : ℝ) ≤ (2 : ℝ) ^ (257 : Int) := by
    have hLn := (canonical64 (or2Widen x) hWFin).2.1
    let u := Float.Model.UnpackedFloat.mul Float.Model.Format.binary64
      (decoded64 (or2Widen x)) (decoded64 (or2Widen x))
    have hNorm := model_mul_normalized Float.Model.Format.binary64 _ _ hLn hLn
    have hVal : (unpackedValue u : ℝ) =
        roundNearestEven Float.Model.Format.binary64
          ((numerical64 (or2Widen x) : ℝ) * (numerical64 (or2Widen x) : ℝ)) :=
      unpackedValue_mul_roundNearestEven Float.Model.Format.binary64 _ _ hLn hLn
    have hRneNn : (0 : ℝ) ≤ (unpackedValue u : ℝ) := by
      rw [hVal, ← roundNearestEven_zero Float.Model.Format.binary64]
      exact roundNearestEven_mono Float.Model.Format.binary64 hSqNn
    have hPow257 : roundNearestEven Float.Model.Format.binary64 ((2 : ℝ) ^ (257 : Int)) =
        (2 : ℝ) ^ (257 : Int) := by
      have h := roundNearestEven_dyadic_exact Float.Model.Format.binary64 1 257
        (by decide) (by decide)
      simpa using h
    have hRneHi : (unpackedValue u : ℝ) ≤ (2 : ℝ) ^ (257 : Int) := by
      rw [hVal, ← hPow257]
      have h256Le : (2 : ℝ) ^ (256 : Int) ≤ (2 : ℝ) ^ (257 : Int) :=
        zpow_le_zpow_right₀ (by norm_num) (by omega)
      exact roundNearestEven_mono Float.Model.Format.binary64 (le_trans hSqLt.le h256Le)
    have hFits : ModelFits Float.Model.Format.binary64 u := by
      by_cases hPos : (0 : ℝ) < (unpackedValue u : ℝ)
      · have hLt1024 : (2 : ℝ) ^ (257 : Int) < (2 : ℝ) ^ (1024 : Int) :=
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
          have hAbs := model_finite_abs s m e hp
          rw [← Rat.cast_zero (α := ℝ)] at hZero
          have hQ0 : unpackedValue (Float.Model.UnpackedFloat.finite s m e hp) = 0 :=
            (Rat.cast_inj (α := ℝ)).mp hZero
          rw [hQ0, abs_zero] at hAbs
          have hmPos : (0 : ℚ) < (m : ℚ) := Nat.cast_pos.mpr hp
          have hP := mul_pos hmPos (zpow_pos (by norm_num : (0 : ℚ) < 2) e)
          linarith
    have hFin : ((or2Widen x).mul (or2Widen x)).Finite := by
      have hDec := model_mul64_decoded (or2Widen x) (or2Widen x) hWFin hWFin hNorm hFits
      exact (model_decoded64_finite _).mp
        (hDec ▸ model_normalized_finite Float.Model.Format.binary64 u hNorm)
    have hEq := binary64_mul_roundNearestEven (or2Widen x) (or2Widen x) hWFin hWFin hFin
    refine ⟨hFin, ?_, ?_⟩
    · have hR : (0 : ℝ) ≤ (numerical64 ((or2Widen x).mul (or2Widen x)) : ℝ) := by
        rw [hEq, ← hVal]; exact hRneNn
      exact_mod_cast hR
    · rw [hEq, ← hVal]; exact hRneHi
  dsimp only
  unfold or2Mul64
  dsimp only
  have hZCase : PortableTrig.zero64.Finite ∧ 0 ≤ numerical64 PortableTrig.zero64 ∧
      (numerical64 PortableTrig.zero64 : ℝ) ≤ (2 : ℝ) ^ (257 : Int) := by
    have h0 : numerical64 PortableTrig.zero64 = 0 := by decide
    refine ⟨or3Zero64_finite, by rw [h0], ?_⟩
    rw [h0, Rat.cast_zero]; exact zpow_nonneg (by norm_num) _
  split
  · exact hZCase
  · split
    · exact hZCase
    · exact hMulFin

theorem computePlannerRewStats_sNorm_guards (scalCount sOff : Nat)
    (edgeRs prevScal : Array Binary32)
    (hScLe : scalCount ≤ 8) (hPrevFin : Or2ArrayAll Binary32.Finite prevScal) :
    let st := (computePlannerRewStatsCosted scalCount sOff edgeRs prevScal).val
    st.sNorm64.Finite ∧ 1 ≤ numerical64 st.sNorm64 ∧ numerical64 st.sNorm64 ≠ 0 := by
  dsimp only
  suffices hInv :
      let st := (computePlannerRewStatsCosted scalCount sOff edgeRs prevScal).val
      st.sNorm64.Finite ∧ 1 ≤ numerical64 st.sNorm64 ∧
      (numerical64 st.sNorm64 : ℝ) ≤ (2 : ℝ) ^ (260 + scalCount : Int) by
    exact ⟨hInv.1, hInv.2.1, ne_of_gt (lt_of_lt_of_le zero_lt_one hInv.2.1)⟩
  dsimp only
  unfold computePlannerRewStatsCosted
  refine or3FoldNatCosted_inv
    (fun k (acc : PlannerRewAcc) =>
      acc.sNorm64.Finite ∧ 1 ≤ numerical64 acc.sNorm64 ∧
      (numerical64 acc.sNorm64 : ℝ) ≤ (2 : ℝ) ^ (260 + k : Int))
    scalCount (PlannerRewAcc.mk PortableTrig.one64 PortableTrig.zero64) _
    ⟨or3One64_finite, by rw [or3One64_val], by
      rw [or3One64_val, Rat.cast_one]
      have h := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
        (by omega : (0 : Int) ≤ 260 + 0)
      simpa using h⟩ ?_
  intro k acc hk ⟨hFin, hGe1, hHi⟩
  rw [CostedWith.op_val]
  dsimp only
  split
  · have hStep : (2 : ℝ) ^ (260 + k : Int) ≤ (2 : ℝ) ^ (260 + (k + 1) : Int) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    exact ⟨hFin, hGe1, le_trans hHi hStep⟩
  · have hSjFin : (getB32 prevScal k).Finite := getB32_prop hPrevFin (by decide) k
    have hSq := finite32_widen_sq_bound (getB32 prevScal k) hSjFin
    let sq := or2Mul64 (or2Widen (getB32 prevScal k)) (or2Widen (getB32 prevScal k))
    have hLn := (canonical64 acc.sNorm64 hFin).2.1
    have hRn := (canonical64 sq hSq.1).2.1
    let u := Float.Model.UnpackedFloat.add Float.Model.Format.binary64
      (decoded64 acc.sNorm64) (decoded64 sq)
    have hNorm := model_add_normalized Float.Model.Format.binary64 _ _ hLn hRn
    have hVal : (unpackedValue u : ℝ) =
        roundNearestEven Float.Model.Format.binary64
          ((numerical64 acc.sNorm64 : ℝ) + (numerical64 sq : ℝ)) :=
      unpackedValue_add_roundNearestEven Float.Model.Format.binary64 _ _ hLn hRn
    have hOneExact : roundNearestEven Float.Model.Format.binary64 (1 : ℝ) = 1 := by
      have h := roundNearestEven_exact64 PortableTrig.one64 or3One64_finite
      rwa [or3One64_val, Rat.cast_one] at h
    have hRneLo : (1 : ℝ) ≤ (unpackedValue u : ℝ) := by
      rw [hVal, ← hOneExact]
      have hGe1R : (1 : ℝ) ≤ (numerical64 acc.sNorm64 : ℝ) := by exact_mod_cast hGe1
      have hSqR : (0 : ℝ) ≤ (numerical64 sq : ℝ) := by exact_mod_cast hSq.2.1
      exact roundNearestEven_mono Float.Model.Format.binary64 (by linarith)
    have hPowExact : roundNearestEven Float.Model.Format.binary64
        ((2 : ℝ) ^ (260 + (k + 1) : Int)) = (2 : ℝ) ^ (260 + (k + 1) : Int) := by
      have h := roundNearestEven_dyadic_exact Float.Model.Format.binary64 1 (260 + (k + 1))
        (by decide) (by change (-1074 : Int) ≤ 260 + ↑(k + 1); omega)
      simpa using h
    have hSumLe : (numerical64 acc.sNorm64 : ℝ) + (numerical64 sq : ℝ) ≤
        (2 : ℝ) ^ (260 + ((k + 1 : Nat) : Int)) := by
      have hSqLe : (2 : ℝ) ^ (257 : Int) ≤ (2 : ℝ) ^ (260 + (k : Int)) :=
        zpow_le_zpow_right₀ (by norm_num) (by omega)
      have hDouble : (2 : ℝ) ^ (260 + (k : Int)) + (2 : ℝ) ^ (260 + (k : Int)) =
          (2 : ℝ) ^ (260 + ((k + 1 : Nat) : Int)) := by
        rw [show (260 + ((k + 1 : Nat) : Int)) = (260 + (k : Int)) + 1 by omega,
          zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]
        ring
      linarith [hSq.2.2]
    have hRneHi : (unpackedValue u : ℝ) ≤ (2 : ℝ) ^ (260 + (k + 1) : Int) := by
      rw [hVal, ← hPowExact]
      exact roundNearestEven_mono Float.Model.Format.binary64 hSumLe
    have hLt1024 : (2 : ℝ) ^ (260 + (k + 1) : Int) < (2 : ℝ) ^ (1024 : Int) :=
      zpow_lt_zpow_right₀ (by norm_num) (by omega)
    have hFits := model_fits_of_pos_lt_pow1024 u hNorm
      (lt_of_lt_of_le zero_lt_one hRneLo) (lt_of_le_of_lt hRneHi hLt1024)
    have hAddFin : (or2Add64 acc.sNorm64 sq).Finite := by
      have hDec := model_add64_decoded acc.sNorm64 sq hFin hSq.1 hNorm hFits
      exact (model_decoded64_finite _).mp
        (hDec ▸ model_normalized_finite Float.Model.Format.binary64 u hNorm)
    have hEq := binary64_add_roundNearestEven acc.sNorm64 sq hFin hSq.1 hAddFin
    refine ⟨hAddFin, ?_, ?_⟩
    · have hR : (1 : ℝ) ≤ (numerical64 (or2Add64 acc.sNorm64 sq) : ℝ) := by
        change (1 : ℝ) ≤ (numerical64 (acc.sNorm64.add sq) : ℝ)
        rw [hEq, ← hVal]; exact hRneLo
      exact_mod_cast hR
    · change (numerical64 (acc.sNorm64.add sq) : ℝ) ≤ _
      rw [hEq, ← hVal]; exact hRneHi

theorem Or3_zeroFlags_domainGuards :
    (∀ (w : WireInterface) (qVals : Array Binary32) (mask : ActionMask w.iface.maxActions),
      Or2ArrayAll Binary32.Finite qVals →
      let qMax := (policyPiQMaxCosted qVals mask (or3FirstLegalCosted mask).val.val).val
      let cnt := (policyPiCountsCosted qVals mask qMax).val
      let dL := Binary64.ofUInt64 cnt.nLegal.toUInt64
      let dT := Binary64.ofUInt64 cnt.nTied.toUInt64
      let pi := (recordPolicyPiCosted qVals mask).val
      1 ≤ cnt.nLegal ∧ cnt.nLegal ≤ w.iface.maxActions.word.toNat ∧
      1 ≤ cnt.nTied ∧ cnt.nTied ≤ cnt.nLegal ∧
      dL.Finite ∧ numerical64 dL = (cnt.nLegal : ℚ) ∧
      0 < numerical64 dL ∧ numerical64 dL ≠ 0 ∧
      dT.Finite ∧ numerical64 dT = (cnt.nTied : ℚ) ∧
      0 < numerical64 dT ∧ numerical64 dT ≠ 0 ∧
      pi.size = w.iface.maxActions.word.toNat ∧ Or2ArrayAll Nonneg64 pi ∧
      (∀ i (hi : i < pi.size), 0 ≤ numerical64 (pi[i]'hi) ∧ numerical64 (pi[i]'hi) ≤ 1)) ∧
    (∀ (actCount aBase pa a : Nat) (evtO evtE prevPi : Array Binary64),
      Or2ArrayAll Nonneg64 evtO → Or2ArrayAll Nonneg64 evtE →
      Or2ArrayAll Nonneg64 prevPi → pa < actCount →
      let epsPrior64 := or2Widen (or2Admit32 or3EvtEps)
      let denom := or2Add64 (getB64 evtE (aBase + a)) epsPrior64
      let ts := (computeTiltSumsCosted actCount aBase pa epsPrior64 evtO evtE prevPi).val
      denom.Finite ∧ numerical64 epsPrior64 ≤ numerical64 denom ∧
      0 < numerical64 denom ∧ numerical64 denom ≠ 0 ∧
      (isFiniteBits64 ts.sumUn.bits && isFiniteBits64 ts.unPa.bits &&
        or3S1Min64.less ts.sumUn && or3S1Min64.less ts.unPa = true →
        let qTiltPa := or2Div64 ts.unPa ts.sumUn
        ts.sumUn.Finite ∧ 0 < numerical64 ts.sumUn ∧ numerical64 ts.sumUn ≠ 0 ∧
        ts.unPa.Finite ∧ 0 < numerical64 ts.unPa ∧
        numerical64 ts.unPa ≤ numerical64 ts.sumUn ∧
        qTiltPa.Finite ∧ 0 ≤ numerical64 qTiltPa ∧ numerical64 qTiltPa ≤ 1)) ∧
    (∀ (nEvt actCount slot pa : Nat) (cGen : UInt32) (om64 : Binary64)
      (stepIdx evalEvt : UInt64) (evtL : Binary64) (ev : EvtArrays) (prevPi : Array Binary64),
      stepIdx ≠ 0 →
      (evalEvt.toNat ≤ stepIdx.toNat - 1 ∨ stepIdx = or2U64Max) →
      evtL.Finite →
      slot < cMax → pa < actCount →
      ev.evtO.size = nEvt → Or2ArrayAll Nonneg64 ev.evtO →
      ev.evtE.size = nEvt → Or2ArrayAll Nonneg64 ev.evtE →
      ev.evtGen.size = nEvt →
      Or2ArrayAll Nonneg64 prevPi →
      let aBase := slot * actCount
      let ev1 := (CostedWith.ite (getU32 ev.evtGen aBase != cGen)
        (fun _ => resetSlotEvtCosted actCount aBase cGen ev.evtO ev.evtE ev.evtGen)
        (fun _ => CostedWith.op .discoverUpdate ev)).val
      let ts := (computeTiltSumsCosted actCount aBase pa (or2Widen (or2Admit32 or3EvtEps))
        ev1.evtO ev1.evtE prevPi).val
      let qTiltPa := or2Div64 ts.unPa ts.sumUn
      let r := (updateSlotEvtCosted actCount slot pa cGen om64 evalEvt evtL ev prevPi).val
      r.evtL.Finite ∧ Or2ArrayAll Nonneg64 r.evtO ∧ Or2ArrayAll Nonneg64 r.evtE ∧
      (let piPa := getB64 prevPi pa
       or3S1Min64.less piPa = true →
         0 < numerical64 piPa ∧ (PortableTrig.lnWide64 piPa).Finite ∧
         (isFiniteBits64 ts.sumUn.bits && isFiniteBits64 ts.unPa.bits &&
           or3S1Min64.less ts.sumUn && or3S1Min64.less ts.unPa = true →
           qTiltPa.Finite ∧ 0 ≤ numerical64 qTiltPa ∧ numerical64 qTiltPa ≤ 1 ∧
           (isFiniteBits64 qTiltPa.bits && PortableTrig.zero64.less qTiltPa = true →
             0 < numerical64 qTiltPa ∧ (PortableTrig.lnWide64 qTiltPa).Finite)))) ∧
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
      Or2ArrayAll Binary32.Finite prevScal →
      let cfg := Or3Config.forWire w
      let st := (computePlannerRewStatsCosted cfg.scalCount (ei * cfg.scalCount)
        edges.edgeRs prevScal).val
      let sNormSafe :=
        if PortableTrig.one64.less st.sNorm64 then st.sNorm64 else PortableTrig.one64
      let rw := (updatePlannerRewardCosted cfg nodes edges prevScal prevNode ei stepIdx rewNorm).val
      st.sNorm64.Finite ∧ sNormSafe.Finite ∧ 1 ≤ numerical64 sNormSafe ∧
      numerical64 sNormSafe ≠ 0 ∧
      Or3NodesWellFormed w wfStep rw.1 ∧ Or3EdgesWellFormed w rw.2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro w qVals mask hQFin
    have hActLe : w.iface.maxActions.word.toNat ≤ 4096 := w.actionsBounded
    have hCnt := policyPiCounts_bounds qVals mask
      (policyPiQMaxCosted qVals mask (or3FirstLegalCosted mask).val.val).val
    have hPi := recordPolicyPi_nTied_pos_and_le_one w qVals mask hQFin
    have hDL := smallNat_toBinary64_guards hCnt.1 (Nat.le_trans hCnt.2.1 hActLe)
    have hDT := smallNat_toBinary64_guards hPi.1
      (Nat.le_trans hCnt.2.2 (Nat.le_trans hCnt.2.1 hActLe))
    exact ⟨hCnt.1, hCnt.2.1, hPi.1, hCnt.2.2,
      hDL.1, hDL.2.1, hDL.2.2.1, hDL.2.2.2,
      hDT.1, hDT.2.1, hDT.2.2.1, hDT.2.2.2,
      hPi.2.2.1, hPi.2.2.2.1, hPi.2.2.2.2⟩
  · intro actCount aBase pa a evtO evtE prevPi hONn hENn hPiNn hPa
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
    have hTs := (computeTiltSums_qTilt_bounds actCount aBase pa evtO evtE prevPi
      hONn hENn hPiNn hPa).2
    refine ⟨hRes.1, hRes.2.1, hRes.2.2, ne_of_gt hRes.2.2, fun hCond => ?_⟩
    have hT := hTs hCond
    exact ⟨hT.1, hT.2.1, hT.2.2.1, hT.2.2.2.1, hT.2.2.2.2.1, hT.2.2.2.2.2.1,
      hT.2.2.2.2.2.2.1, hT.2.2.2.2.2.2.2.1, hT.2.2.2.2.2.2.2.2.1⟩
  · intro nEvt actCount slot pa cGen om64 stepIdx evalEvt evtL ev prevPi
      hStep hEvB hLFin _ hPa hOS hON hES hEN hGS hPiNn
    have hUpd := updateSlotEvt_preserves nEvt actCount slot pa cGen om64 stepIdx evalEvt evtL
      ev prevPi hStep hEvB hLFin hOS hON hES hEN hGS
    have hEv1Nn :
        let aBase := slot * actCount
        let ev1 := (CostedWith.ite (getU32 ev.evtGen aBase != cGen)
          (fun _ => resetSlotEvtCosted actCount aBase cGen ev.evtO ev.evtE ev.evtGen)
          (fun _ => CostedWith.op .discoverUpdate ev)).val
        Or2ArrayAll Nonneg64 ev1.evtO ∧ Or2ArrayAll Nonneg64 ev1.evtE := by
      dsimp only
      rw [CostedWith.ite_val]
      split
      · unfold resetSlotEvtCosted
        exact or3FoldNatCosted_const_inv
          (fun acc : EvtArrays => Or2ArrayAll Nonneg64 acc.evtO ∧ Or2ArrayAll Nonneg64 acc.evtE)
          actCount ev _ ⟨hON, hEN⟩
          (fun _ acc _ ⟨ho, he⟩ => by
            rw [CostedWith.op_val]
            exact ⟨or3ArrayAll_setB64 ho _ or2Zero64_nonneg,
              or3ArrayAll_setB64 he _ or2Zero64_nonneg⟩)
      · rw [CostedWith.op_val]; exact ⟨hON, hEN⟩
    refine ⟨hUpd.2.2.2.2.2.2, hUpd.2.1, hUpd.2.2.2.1, ?_⟩
    dsimp only
    intro hLt
    have hPiFin := nonneg64_finite' (getB64_nonneg hPiNn pa)
    have hLnFin := AcornVerif.PortableLnWideError.lnWide64_finite_of_s1Min _ hPiFin hLt
    rw [numerical64_less or3S1Min64 _ or3S1Min64_finite hPiFin] at hLt
    refine ⟨lt_trans or3S1Min64_pos (of_decide_eq_true hLt), hLnFin, fun hCond => ?_⟩
    have hT := (computeTiltSums_qTilt_bounds actCount (slot * actCount) pa _ _ prevPi
      hEv1Nn.1 hEv1Nn.2 hPiNn hPa).2 hCond
    exact ⟨hT.2.2.2.2.2.2.1, hT.2.2.2.2.2.2.2.1, hT.2.2.2.2.2.2.2.2.1, hT.2.2.2.2.2.2.2.2.2⟩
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
  · intro w wfStep nodes edges prevScal prevNode ei stepIdx rewNorm hN hE hPrevFin
    have hRw := updatePlannerReward_preserves_wf' w wfStep nodes edges prevScal prevNode
      ei stepIdx rewNorm hN hE
    have hSN := computePlannerRewStats_sNorm_guards (Or3Config.forWire w).scalCount
      (ei * (Or3Config.forWire w).scalCount) edges.edgeRs prevScal
      (Nat.min_le_left _ _) hPrevFin
    have hSafe :
        let sNormSafe :=
          if PortableTrig.one64.less
            (computePlannerRewStatsCosted (Or3Config.forWire w).scalCount
              (ei * (Or3Config.forWire w).scalCount) edges.edgeRs prevScal).val.sNorm64 then
            (computePlannerRewStatsCosted (Or3Config.forWire w).scalCount
              (ei * (Or3Config.forWire w).scalCount) edges.edgeRs prevScal).val.sNorm64
          else PortableTrig.one64
        sNormSafe.Finite ∧ 1 ≤ numerical64 sNormSafe ∧ numerical64 sNormSafe ≠ 0 := by
      dsimp only; split
      · exact hSN
      · exact ⟨or3One64_finite, by rw [or3One64_val], by rw [or3One64_val]; norm_num⟩
    exact ⟨hSN.1, hSafe.1, hSafe.2.1, hSafe.2.2, hRw.1, hRw.2⟩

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
              oc.valid && cc.inState && cc.gen == oc.gen then
            stateKeyChanPart oc.chId (getU64 curSlotVal slot.toNat)
          else 0).foldl (· ^^^ ·) ((0x517cc1b727220a95 : UInt64) ^^^ activeSetHash)) := by
  unfold computeStateKeyCosted
  rw [or3CostedBind_val, CostedWith.op_val]
  congr 1
  let partFn : UInt16 → UInt64 := fun slot =>
    let oc := getChan or2Chans slot.toNat
    let cc := getCtrlChan ctrl slot.toNat
    if decide (slot.toNat < cMax) && getBool curPresent slot.toNat &&
        oc.valid && cc.inState && cc.gen == oc.gen then
      stateKeyChanPart oc.chId (getU64 curSlotVal slot.toNat)
    else 0
  have hStep : ∀ (rem i : Nat) (acc : UInt64), i + rem = ctrlChans.size →
      (or3FoldNatRecCosted rem i acc fun h k =>
        let slot := (getU16 ctrlChans k).toNat
        let oc := getChan or2Chans slot
        let cc := getCtrlChan ctrl slot
        let next :=
          if decide (slot < cMax) && getBool curPresent slot &&
              oc.valid && cc.inState && cc.gen == oc.gen then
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

theorem or3_rule1_relabel64_exact_invariant (f : UInt64 → UInt64)
    (hInj : Function.Injective f)
    (cfg : Or3Config) (or2Chans : Array Or2ChanInfo) (stepIdx : UInt64) (pa : Nat)
    (lu64 om64 : Binary64) (disc : Or3DiscoverState) (prevPresent : Array Bool)
    (prevTokVal : Array UInt64) (ct : Or2PrevTok) :
    let acc1 : StateChanLoopAcc := ⟨disc, ⟨prevPresent, prevTokVal⟩⟩
    let acc2 : StateChanLoopAcc := ⟨disc, ⟨prevPresent, prevTokVal.map f⟩⟩
    let ct2 : Or2PrevTok := { ct with val := f ct.val }
    let r1 := (updateOneStateChanCosted cfg or2Chans stepIdx pa lu64 om64 acc1 ct).val.disc
    let r2 := (updateOneStateChanCosted cfg or2Chans stepIdx pa lu64 om64 acc2 ct2).val.disc
    let s := ct.slot.toNat
    (s < prevTokVal.size →
      (getCtrlChan r1.ctrl s).staySeen = (getCtrlChan r2.ctrl s).staySeen ∧
      (getCtrlChan r1.ctrl s).stayM = (getCtrlChan r2.ctrl s).stayM ∧
      (getCtrlChan r1.ctrl s).stayS1 = (getCtrlChan r2.ctrl s).stayS1 ∧
      (getCtrlChan r1.ctrl s).evalEvt = (getCtrlChan r2.ctrl s).evalEvt ∧
      (getCtrlChan r1.ctrl s).evtL = (getCtrlChan r2.ctrl s).evtL ∧
      r1.evtO = r2.evtO ∧ r1.evtE = r2.evtE ∧ r1.evtGen = r2.evtGen) := by
  dsimp only
  intro hLt
  have hMapVal : getU64 (prevTokVal.map f) ct.slot.toNat = f (getU64 prevTokVal ct.slot.toNat) := by
    unfold getU64
    have hLtM : ct.slot.toNat < (prevTokVal.map f).size := by rw [Array.size_map]; exact hLt
    simp only [hLt, hLtM, ↓reduceDIte, Array.getElem_map]
  have hChanged : (f ct.val != f (getU64 prevTokVal ct.slot.toNat)) =
      (ct.val != getU64 prevTokVal ct.slot.toNat) := by
    by_cases hE : ct.val = getU64 prevTokVal ct.slot.toNat
    · rw [hE, bne_self_eq_false, bne_self_eq_false]
    · have hNeF : f ct.val ≠ f (getU64 prevTokVal ct.slot.toNat) := fun hf => hE (hInj hf)
      have h1 : (f ct.val != f (getU64 prevTokVal ct.slot.toNat)) = true := bne_iff_ne.mpr hNeF
      have h2 : (ct.val != getU64 prevTokVal ct.slot.toNat) = true := bne_iff_ne.mpr hE
      rw [h1, h2]
  unfold updateOneStateChanCosted
  dsimp only
  by_cases hSkip : (decide (cMax ≤ ct.slot.toNat) || decide (cfg.actCount ≤ pa) ||
      !getBool prevPresent ct.slot.toNat || !(getChan or2Chans ct.slot.toNat).valid ||
      (getChan or2Chans ct.slot.toNat).gen == 0) = true
  · simp only [CostedWith.ite_val, hSkip, ↓reduceIte, CostedWith.op_val, and_self]
  · simp only [CostedWith.ite_val, hSkip, Bool.false_eq_true, ↓reduceIte]
    by_cases hReset : ((getCtrlChan disc.ctrl ct.slot.toNat).gen !=
        (getChan or2Chans ct.slot.toNat).gen) = true
    · simp only [hReset, ↓reduceIte, or3CostedBind_val, CostedWith.op_val, and_self]
    · simp only [hReset, Bool.false_eq_true, ↓reduceIte, or3CostedBind_val, CostedWith.op_val]
      rw [hMapVal, hChanged]
      generalize (if (ct.val != getU64 prevTokVal ct.slot.toNat) = true then
        (updateSlotEvtCosted cfg.actCount ct.slot.toNat pa (getChan or2Chans ct.slot.toNat).gen
          om64 (getCtrlChan disc.ctrl ct.slot.toNat).evalEvt
          (getCtrlChan disc.ctrl ct.slot.toNat).evtL
          (EvtArrays.mk disc.evtO disc.evtE disc.evtGen) disc.prevPolicyPi).val
        else
          { evtO := disc.evtO, evtE := disc.evtE, evtGen := disc.evtGen,
            evalEvt := (getCtrlChan disc.ctrl ct.slot.toNat).evalEvt,
            evtL := (getCtrlChan disc.ctrl ct.slot.toNat).evtL }) = evOut
      generalize (updateSlotRule2 _ _ _) = rA
      generalize (updateSlotRule2 _ _ _) = rB
      unfold setCtrlChan getCtrlChan
      by_cases hi : ct.slot.toNat < disc.ctrl.size
      · simp only [hi, ↓reduceDIte, Array.size_set, Array.getElem_set_self, and_self]
      · simp only [hi, ↓reduceDIte, and_self]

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
      (computeStateKeyCosted or2Chans ctrl curPresent curSlotVal cc₂ activeSetHash).val) ∧
    (∀ (f : UInt64 → UInt64), Function.Injective f →
      ∀ (cfg : Or3Config) (or2Chans : Array Or2ChanInfo) (stepIdx : UInt64) (pa : Nat)
        (lu64 om64 : Binary64) (disc : Or3DiscoverState) (prevPresent : Array Bool)
        (prevTokVal : Array UInt64) (ct : Or2PrevTok),
        ct.slot.toNat < prevTokVal.size →
        let r1 := (updateOneStateChanCosted cfg or2Chans stepIdx pa lu64 om64
          ⟨disc, ⟨prevPresent, prevTokVal⟩⟩ ct).val.disc
        let r2 := (updateOneStateChanCosted cfg or2Chans stepIdx pa lu64 om64
          ⟨disc, ⟨prevPresent, prevTokVal.map f⟩⟩ { ct with val := f ct.val }).val.disc
        (getCtrlChan r1.ctrl ct.slot.toNat).staySeen =
          (getCtrlChan r2.ctrl ct.slot.toNat).staySeen ∧
        (getCtrlChan r1.ctrl ct.slot.toNat).stayM = (getCtrlChan r2.ctrl ct.slot.toNat).stayM ∧
        (getCtrlChan r1.ctrl ct.slot.toNat).stayS1 = (getCtrlChan r2.ctrl ct.slot.toNat).stayS1 ∧
        (getCtrlChan r1.ctrl ct.slot.toNat).evalEvt =
          (getCtrlChan r2.ctrl ct.slot.toNat).evalEvt ∧
        (getCtrlChan r1.ctrl ct.slot.toNat).evtL = (getCtrlChan r2.ctrl ct.slot.toNat).evtL ∧
        r1.evtO = r2.evtO ∧ r1.evtE = r2.evtE ∧ r1.evtGen = r2.evtGen) :=
  ⟨naCellHash_injective_val, trCellHash_injective_val, ctrlChanHashPart_injective_chId,
    stateKeyChanPart_injective_val, stateKeyChanPart_injective_chId,
    computeStateKey_order_independent,
    fun f hInj cfg or2Chans stepIdx pa lu64 om64 disc prevPresent prevTokVal ct hLt =>
      or3_rule1_relabel64_exact_invariant f hInj cfg or2Chans stepIdx pa lu64 om64 disc
        prevPresent prevTokVal ct hLt⟩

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
      let ch := #[{ Or2ChanInfo.empty with valid := true, chId := 1 }]
      let ctrl := #[{ Or3CtrlChan.empty with inState := true }]
      let pres := #[true]
      let cc := #[(0 : UInt16)]
      let ah := ctrlChanHashPart 1
      let k₁ := (computeStateKeyCosted ch ctrl pres #[v₁] cc ah).val
      let k₂ := (computeStateKeyCosted ch ctrl pres #[v₂] cc ah).val
      v₁ ≠ v₂ ∧
      k₁ ≠ k₂ ∧
      (k₁ &&& (nSetsFor 64 - 1).toUInt64) = (k₂ &&& (nSetsFor 64 - 1).toUInt64)) := by
  refine ⟨⟨0, 6, by decide, by decide, by decide⟩,
    ⟨1, 3, by decide, by decide, by decide⟩,
    ⟨2, 4, ?_⟩⟩
  dsimp only
  rw [computeStateKey_val_eq_foldl, computeStateKey_val_eq_foldl]
  exact ⟨by decide, by decide, by decide⟩

theorem autScale30_exact :
    autScale30.Finite ∧ numerical64 autScale30 = (2 ^ 30 : Nat) := by
  have hEq : autScale30 = Binary64.ofUInt64 (2 ^ 30 : Nat).toUInt64 := by decide
  refine ⟨by decide, ?_⟩
  rw [hEq, numerical64_ofUInt64 _ (by decide)]
  rfl

theorem passesHoeffdingHalf_exact_binary64 (val cnt : UInt16) (minEval nEffMax : Nat)
    (tauSqScaled64 : Binary64) (hNEff : nEffMax ≤ 65535) :
    (autEmaHalf < val →
      let diff : UInt64 := (2 * val.toNat - autEmaOne.toNat).toUInt64
      let nEff : UInt64 := (min cnt.toNat nEffMax).toUInt64
      (diff * diff * nEff).toNat =
        (2 * val.toNat - autEmaOne.toNat) ^ 2 * min cnt.toNat nEffMax ∧
      (diff * diff * nEff).toNat < 2 ^ 53 ∧
      (Binary64.ofUInt64 (diff * diff * nEff)).Finite ∧
      numerical64 (Binary64.ofUInt64 (diff * diff * nEff)) =
        (((2 * val.toNat - autEmaOne.toNat) ^ 2 * min cnt.toNat nEffMax : Nat) : ℚ)) ∧
    (tauSqScaled64.Finite →
      (passesHoeffdingHalf val cnt minEval nEffMax tauSqScaled64 = true ↔
        minEval ≤ cnt.toNat ∧ autEmaHalf < val ∧
        numerical64 tauSqScaled64 <
          (((2 * val.toNat - autEmaOne.toNat) ^ 2 * min cnt.toNat nEffMax : Nat) : ℚ))) := by
  have hValLt : val.toNat < 65536 := val.toNat_lt
  have hCntLt : cnt.toNat < 65536 := cnt.toNat_lt
  have hOne : autEmaOne.toNat = 32768 := rfl
  have hHalf : autEmaHalf.toNat = 16384 := rfl
  have hCore : autEmaHalf < val →
      let diff : UInt64 := (2 * val.toNat - autEmaOne.toNat).toUInt64
      let nEff : UInt64 := (min cnt.toNat nEffMax).toUInt64
      (diff * diff * nEff).toNat =
        (2 * val.toNat - autEmaOne.toNat) ^ 2 * min cnt.toNat nEffMax ∧
      (diff * diff * nEff).toNat < 2 ^ 53 ∧
      (Binary64.ofUInt64 (diff * diff * nEff)).Finite ∧
      numerical64 (Binary64.ofUInt64 (diff * diff * nEff)) =
        (((2 * val.toNat - autEmaOne.toNat) ^ 2 * min cnt.toNat nEffMax : Nat) : ℚ) := by
    intro _
    dsimp only
    set d := 2 * val.toNat - autEmaOne.toNat
    set e := min cnt.toNat nEffMax
    have hdLe : d ≤ 98302 := by omega
    have heLe : e ≤ 65535 := by omega
    have hdU : d.toUInt64.toNat = d := by
      rw [Nat.toUInt64, UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
    have heU : e.toUInt64.toNat = e := by
      rw [Nat.toUInt64, UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
    have hDD : d * d ≤ 98302 * 98302 := Nat.mul_le_mul hdLe hdLe
    have hDDE : d * d * e ≤ 98302 * 98302 * 65535 := Nat.mul_le_mul hDD heLe
    have hDDLt : d * d < 2 ^ 64 := Nat.lt_of_le_of_lt hDD (by decide)
    have hDDELt53 : d * d * e < 2 ^ 53 := Nat.lt_of_le_of_lt hDDE (by decide)
    have hDDELt64 : d * d * e < 2 ^ 64 := Nat.lt_trans hDDELt53 (by decide)
    have hProd1 : (d.toUInt64 * d.toUInt64).toNat = d * d := by
      rw [UInt64.toNat_mul, hdU]; exact Nat.mod_eq_of_lt hDDLt
    have hProd : (d.toUInt64 * d.toUInt64 * e.toUInt64).toNat = d ^ 2 * e := by
      rw [UInt64.toNat_mul, hProd1, heU, Nat.mod_eq_of_lt hDDELt64, sq]
    have hLt53 : (d.toUInt64 * d.toUInt64 * e.toUInt64).toNat < 2 ^ 53 := by
      rw [hProd, sq]; exact hDDELt53
    have hFin : (Binary64.ofUInt64 (d.toUInt64 * d.toUInt64 * e.toUInt64)).Finite :=
      Nat.lt_of_le_of_lt Nat.and_le_left (ofUInt64_word_bound _ hLt53)
    have hNum : numerical64 (Binary64.ofUInt64 (d.toUInt64 * d.toUInt64 * e.toUInt64)) =
        ((d ^ 2 * e : Nat) : ℚ) := by
      rw [numerical64_ofUInt64 _ hLt53, hProd]
    exact ⟨hProd, hLt53, hFin, hNum⟩
  refine ⟨hCore, fun hTauFin => ?_⟩
  unfold passesHoeffdingHalf
  by_cases hSkip : (decide (cnt.toNat < minEval) || decide (val ≤ autEmaHalf)) = true
  · simp only [hSkip, ↓reduceIte, Bool.false_eq_true, false_iff]
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hSkip
    rintro ⟨hGe, hGt, _⟩
    rcases hSkip with hLt | hLe
    · omega
    · rw [UInt16.lt_iff_toNat_lt] at hGt
      rw [UInt16.le_iff_toNat_le] at hLe
      omega
  · simp only [hSkip, Bool.false_eq_true, ↓reduceIte]
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt] at hSkip
    obtain ⟨hGe, hNotLe⟩ := hSkip
    have hGt : autEmaHalf < val := by
      rw [UInt16.lt_iff_toNat_lt]
      rw [UInt16.le_iff_toNat_le] at hNotLe
      omega
    have hC := hCore hGt
    rw [numerical64_less tauSqScaled64 _ hTauFin hC.2.2.1, hC.2.2.2, decide_eq_true_iff]
    exact ⟨fun h => ⟨hGe, hGt, h⟩, fun h => h.2.2⟩

private theorem or3Binary64_finite_not_nan (x : Binary64) (hFin : x.Finite) :
    x.isNaN = false := by
  unfold Binary64.Finite Binary64.magnitude at hFin
  unfold Binary64.isNaN
  have hC : (0x7ff0000000000000 : UInt64).toNat = 0x7ff0000000000000 := rfl
  exact decide_eq_false (by rw [gt_iff_lt, UInt64.lt_iff_toNat_lt, hC]; omega)

private theorem or3Binary64_exp_eq_mag_div (x : Binary64) :
    ((x.bits >>> 52) &&& 0x7ff).toNat = x.magnitude / 2 ^ 52 := by
  change ((x.bits >>> 52) &&& 0x7ff).toNat = (x.bits.toNat &&& 0x7fffffffffffffff) / 2 ^ 52
  rw [UInt64.toNat_and, UInt64.toNat_shiftRight, show (52 : UInt64).toNat % 64 = 52 from rfl,
    Nat.shiftRight_eq_div_pow, show (0x7ff : UInt64).toNat = 2 ^ 11 - 1 from rfl,
    show (0x7fffffffffffffff : Nat) = 2 ^ 63 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    Nat.and_two_pow_sub_one_eq_mod]
  have hLt64 := x.bits.toNat_lt
  omega

private theorem or3Binary64_exp_ge_of_ge_32nd {x : Binary64} (hFin : x.Finite)
    (hGe : (1 / 32 : ℚ) ≤ numerical64 x) :
    0x3fa ≤ ((x.bits >>> 52) &&& 0x7ff).toNat := by
  have hCFin : (⟨0x3fa0000000000000⟩ : Binary64).Finite := by decide
  have hCVal : numerical64 (⟨0x3fa0000000000000⟩ : Binary64) = 1 / 32 := by
    have hDef : numerical64 (⟨0x3fa0000000000000⟩ : Binary64) =
        1 * (4503599627370496 : ℚ) * (2 : ℚ) ^ (-57 : Int) := rfl
    rw [hDef]; norm_num
  have hOrd := numerical64_order ⟨0x3fa0000000000000⟩ x hCFin hFin
  rw [hCVal] at hOrd
  have hKey : Binary64.key ⟨0x3fa0000000000000⟩ ≤ Binary64.key x := hOrd.mp hGe
  unfold Binary64.key at hKey
  have hCNeg : ((0x3fa0000000000000 : UInt64) &&& 0x8000000000000000 != 0) = false := by decide
  have hCMag : (⟨0x3fa0000000000000⟩ : Binary64).magnitude = 0x3fa0000000000000 := rfl
  simp only [hCNeg, hCMag, Bool.false_eq_true, ↓reduceIte] at hKey
  have hXNotNeg : (x.bits &&& 0x8000000000000000 != 0) = false := by
    by_cases hN : (x.bits &&& 0x8000000000000000 != 0) = true
    · simp only [hN, ↓reduceIte] at hKey
      have hNegLe : -(Int.ofNat x.magnitude) ≤ 0 := by omega
      have hPos : (0 : Int) < Int.ofNat 0x3fa0000000000000 := by decide
      omega
    · exact Bool.eq_false_iff.mpr hN
  simp only [hXNotNeg, Bool.false_eq_true, ↓reduceIte] at hKey
  have hMagGe : 0x3fa0000000000000 ≤ x.magnitude := Int.ofNat_le.mp hKey
  rw [or3Binary64_exp_eq_mag_div]
  omega

private theorem or3Mul64_eq_mul_of_ge_32nd {a b : Binary64} (ha : a.Finite) (hb : b.Finite)
    (haGe : (1 / 32 : ℚ) ≤ numerical64 a) (hbGe : (1 / 32 : ℚ) ≤ numerical64 b) :
    or2Mul64 a b = a.mul b := by
  unfold or2Mul64
  let ea : UInt64 := (a.bits >>> 52) &&& 0x7ff
  let eb : UInt64 := (b.bits >>> 52) &&& 0x7ff
  have hEaGe : 0x3fa ≤ ea.toNat := or3Binary64_exp_ge_of_ge_32nd ha haGe
  have hEbGe : 0x3fa ≤ eb.toNat := or3Binary64_exp_ge_of_ge_32nd hb hbGe
  have hEaLt : ea.toNat < 0x7ff := by
    have hF : a.magnitude < 0x7ff0000000000000 := ha
    have hD : ea.toNat = a.magnitude / 2 ^ 52 := or3Binary64_exp_eq_mag_div a
    omega
  have hEbLt : eb.toNat < 0x7ff := by
    have hF : b.magnitude < 0x7ff0000000000000 := hb
    have hD : eb.toNat = b.magnitude / 2 ^ 52 := or3Binary64_exp_eq_mag_div b
    omega
  have hEaNe0 : (ea == 0) = false :=
    beq_false_of_ne (fun h => by have h0 : ea.toNat = 0 := congrArg UInt64.toNat h; omega)
  have hEbNe0 : (eb == 0) = false :=
    beq_false_of_ne (fun h => by have h0 : eb.toNat = 0 := congrArg UInt64.toNat h; omega)
  have hNotSumLe : ¬ (ea + eb ≤ (1024 : UInt64)) := by
    rw [UInt64.le_iff_toNat_le, UInt64.toNat_add]
    have hC : (1024 : UInt64).toNat = 1024 := rfl
    rw [hC, Nat.mod_eq_of_lt (by omega)]
    omega
  have hSumB : decide (ea + eb ≤ (1024 : UInt64)) = false := decide_eq_false hNotSumLe
  change (if ((ea == 0 && decide (eb < 0x7ff)) || (eb == 0 && decide (ea < 0x7ff))) then _
    else if (decide ((0 : UInt64) < ea) && decide (ea < 0x7ff) && decide ((0 : UInt64) < eb) &&
      decide (eb < 0x7ff) && decide (ea + eb ≤ (1024 : UInt64))) then _ else _) = _
  simp only [hEaNe0, hEbNe0, hSumB, Bool.false_and, Bool.and_false, Bool.or_self,
    Bool.false_eq_true, ↓reduceIte]

theorem autTauSqScaled64_finite (nBound : Nat) (hNb : nBound ≤ cMax) :
    let tauCh64 := bonferroniThreshold64 (2 * max 2 nBound)
    let tauSq64 := or2Mul64 tauCh64 tauCh64
    let tauSqScaled64 := or2Mul64 tauSq64 autScale30
    tauCh64.Finite ∧ tauSq64.Finite ∧ tauSqScaled64.Finite ∧
    0 < numerical64 tauSqScaled64 := by
  set nTests := 2 * max 2 nBound
  have hNLo : 4 ≤ nTests := by dsimp only [nTests]; omega
  have hNHi : nTests ≤ 1024 := by
    dsimp only [nTests]; have hc : cMax = 512 := rfl; omega
  have hNSafe : max 2 nTests = nTests := Nat.max_eq_right (by omega)
  let w64 := UInt64.ofNat nTests
  let n64 := Binary64.ofUInt64 w64
  have hwNat : w64.toNat = nTests := by
    dsimp only [w64]; rw [UInt64.toNat_ofNat']; omega
  have hwBound : w64.toNat < 2 ^ 53 := by omega
  have hNFin : n64.Finite :=
    Nat.lt_of_le_of_lt Nat.and_le_left (ofUInt64_word_bound w64 hwBound)
  have hNNum : numerical64 n64 = (nTests : ℚ) := by
    rw [numerical64_ofUInt64 w64 hwBound, hwNat]
  have hNGe4 : (4 : ℚ) ≤ numerical64 n64 := by rw [hNNum]; exact_mod_cast hNLo
  have hNPos : 0 < numerical64 n64 := by linarith
  have hNExpGe : 0x3fa ≤ ((n64.bits >>> 52) &&& 0x7ff).toNat :=
    or3Binary64_exp_ge_of_ge_32nd hNFin (by linarith)
  have hNNorm : (((n64.bits >>> 52) &&& 0x7ff) : UInt64) ≠ 0 := by
    intro hZ
    have h0 : ((n64.bits >>> 52) &&& 0x7ff).toNat = 0 := congrArg UInt64.toNat hZ
    omega
  have hLn := AcornVerif.PortableLnWideError.lnWide64_normal_rel_error n64 hNFin hNPos hNNorm
  have hLogLo : (1 : ℝ) < Real.log (numerical64 n64 : ℝ) := by
    have hExpLt4 : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
    have h4Le : (4 : ℝ) ≤ (numerical64 n64 : ℝ) := by rw [hNNum]; exact_mod_cast hNLo
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le hExpLt4 h4Le)
  have hLogHi : Real.log (numerical64 n64 : ℝ) < 11 := by
    have h2LtE : (2 : ℝ) < Real.exp 1 := by
      have h := Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num)
      linarith
    have hPowLt : (2 : ℝ) ^ (11 : Nat) < Real.exp 11 := by
      have h1 : (2 : ℝ) ^ (11 : Nat) < (Real.exp 1) ^ (11 : Nat) :=
        pow_lt_pow_left₀ h2LtE (by norm_num) (by decide)
      rwa [← Real.exp_natCast_mul, show ((11 : Nat) : ℝ) * (1 : ℝ) = 11 by norm_num] at h1
    have hNLeR : (numerical64 n64 : ℝ) ≤ 1024 := by rw [hNNum]; exact_mod_cast hNHi
    have h1024Lt : (1024 : ℝ) < (2 : ℝ) ^ (11 : Nat) := by norm_num
    rw [← Real.log_exp 11]
    exact Real.log_lt_log (by exact_mod_cast hNPos) (by linarith)
  let lnN := PortableTrig.lnWide64 n64
  have hLnAbs :
      |(numerical64 lnN : ℝ) - Real.log (numerical64 n64 : ℝ)| ≤ (2 : ℝ) ^ (-38 : Int) * 11 := by
    have hPosLog : 0 ≤ Real.log (numerical64 n64 : ℝ) := by linarith
    have hB : |(numerical64 lnN : ℝ) - Real.log (numerical64 n64 : ℝ)| ≤
        (2 : ℝ) ^ (-38 : Int) * |Real.log (numerical64 n64 : ℝ)| := hLn.2
    rw [abs_of_nonneg hPosLog] at hB
    exact hB.trans (mul_le_mul_of_nonneg_left hLogHi.le (by positivity))
  have hLnAbsLt : |(numerical64 lnN : ℝ) - Real.log (numerical64 n64 : ℝ)| < 1 / 2 :=
    lt_of_le_of_lt hLnAbs (by norm_num)
  have hLnLoQ : (1 / 2 : ℚ) ≤ numerical64 lnN := by
    have hL := (abs_sub_lt_iff.mp hLnAbsLt).2
    exact Rat.cast_le.mp (show ((1 / 2 : ℚ) : ℝ) ≤ (numerical64 lnN : ℝ) by push_cast; linarith)
  have hLnHiQ : numerical64 lnN ≤ 12 := by
    have hR := (abs_sub_lt_iff.mp hLnAbsLt).1
    exact Rat.cast_le.mp (show (numerical64 lnN : ℝ) ≤ ((12 : ℚ) : ℝ) by push_cast; linarith)
  have hTwoFin : PortableTrig.two64.Finite := by decide
  have hTwoVal : numerical64 PortableTrig.two64 = 2 := by
    have hEq : PortableTrig.two64 = Binary64.ofUInt64 2 := by decide
    rw [hEq, numerical64_ofUInt64 2 (by decide)]
    rfl
  have hTwoLnMulEq : or2Mul64 PortableTrig.two64 lnN = PortableTrig.two64.mul lnN :=
    or3Mul64_eq_mul_of_ge_32nd hTwoFin hLn.1 (by rw [hTwoVal]; norm_num) (by linarith)
  have hTwoLnProdBound : |numerical64 PortableTrig.two64 * numerical64 lnN| ≤ 65536 := by
    rw [hTwoVal, abs_of_nonneg (by linarith)]
    linarith
  have hTwoLn := binary64_mul_finite_error PortableTrig.two64 lnN hTwoFin hLn.1 hTwoLnProdBound
  have hTwoLnLoQ : (1 / 2 : ℚ) ≤ numerical64 (PortableTrig.two64.mul lnN) := by
    have hL := (abs_le.mp hTwoLn.2).1
    rw [hTwoVal] at hL
    linarith
  have hTwoLnHiQ : numerical64 (PortableTrig.two64.mul lnN) ≤ 25 := by
    have hR := (abs_le.mp hTwoLn.2).2
    rw [hTwoVal] at hR
    linarith
  have hTwoLnNotNaN : (PortableTrig.two64.mul lnN).isNaN = false :=
    or3Binary64_finite_not_nan _ hTwoLn.1
  have hTwoLnNotNeg : (PortableTrig.two64.mul lnN).less PortableTrig.zero64 = false := by
    rw [numerical64_less _ PortableTrig.zero64 hTwoLn.1 or3Zero64_finite]
    have hZ0 : numerical64 PortableTrig.zero64 = 0 := by decide
    rw [hZ0]
    exact decide_eq_false (by linarith)
  have hSqrt := AcornVerif.V2.DiagonalRtu.sqrtWide_normal_error (PortableTrig.two64.mul lnN)
    hTwoLn.1
    (le_trans (by norm_num : (2 : ℝ) ^ (-200 : Int) ≤ ((1 / 2 : ℚ) : ℝ))
      (Rat.cast_le.mpr hTwoLnLoQ))
    (le_trans (Rat.cast_le.mpr hTwoLnHiQ)
      (by norm_num : ((25 : ℚ) : ℝ) ≤ (2 : ℝ) ^ (200 : Int)))
  have hBonfEq :
      bonferroniThreshold64 nTests = PortableTrig.sqrtWide (PortableTrig.two64.mul lnN) := by
    unfold bonferroniThreshold64
    simp only [hNSafe]
    change (let lnN' := PortableTrig.lnWide64 n64; let twoLn := or2Mul64 PortableTrig.two64 lnN';
      if twoLn.isNaN || twoLn.less PortableTrig.zero64 then PortableTrig.zero64
      else PortableTrig.sqrtWide twoLn) = _
    dsimp only
    change (if (or2Mul64 PortableTrig.two64 lnN).isNaN ||
        (or2Mul64 PortableTrig.two64 lnN).less PortableTrig.zero64 then PortableTrig.zero64
      else PortableTrig.sqrtWide (or2Mul64 PortableTrig.two64 lnN)) = _
    rw [hTwoLnMulEq, hTwoLnNotNaN, hTwoLnNotNeg]
    rfl
  set tauCh64 := bonferroniThreshold64 nTests
  have hTauFin : tauCh64.Finite := by rw [hBonfEq]; exact hSqrt.1
  have hSqrtLo : (1 / 2 : ℝ) ≤ Real.sqrt (numerical64 (PortableTrig.two64.mul lnN) : ℝ) := by
    have hR : (1 / 4 : ℝ) ≤ (numerical64 (PortableTrig.two64.mul lnN) : ℝ) := by
      have h := Rat.cast_le (K := ℝ).mpr hTwoLnLoQ; push_cast at h; linarith
    have hSq : Real.sqrt (1 / 4 : ℝ) ≤ Real.sqrt (numerical64 (PortableTrig.two64.mul lnN) : ℝ) :=
      Real.sqrt_le_sqrt hR
    have hHalf : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
      rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) * (1 / 2 : ℝ) by norm_num,
        Real.sqrt_mul_self (by norm_num)]
    linarith
  have hSqrtHi : Real.sqrt (numerical64 (PortableTrig.two64.mul lnN) : ℝ) ≤ 5 := by
    have hR : (numerical64 (PortableTrig.two64.mul lnN) : ℝ) ≤ 25 := by
      have h := Rat.cast_le (K := ℝ).mpr hTwoLnHiQ; push_cast at h; linarith
    have hSq : Real.sqrt (numerical64 (PortableTrig.two64.mul lnN) : ℝ) ≤ Real.sqrt 25 :=
      Real.sqrt_le_sqrt hR
    have hFive : Real.sqrt (25 : ℝ) = 5 := by
      rw [show (25 : ℝ) = (5 : ℝ) * (5 : ℝ) by norm_num, Real.sqrt_mul_self (by norm_num)]
    linarith
  have hTauErr :
      |(numerical64 tauCh64 : ℝ) - Real.sqrt (numerical64 (PortableTrig.two64.mul lnN) : ℝ)| ≤
        (2 : ℝ) ^ (-33 : Int) * 5 := by
    rw [hBonfEq]
    exact hSqrt.2.2.trans (mul_le_mul_of_nonneg_left hSqrtHi (by positivity))
  have hTauErrLt :
      |(numerical64 tauCh64 : ℝ) - Real.sqrt (numerical64 (PortableTrig.two64.mul lnN) : ℝ)| <
        1 / 4 := lt_of_le_of_lt hTauErr (by norm_num)
  have hTauLoQ : (1 / 4 : ℚ) ≤ numerical64 tauCh64 := by
    have hL := (abs_sub_lt_iff.mp hTauErrLt).2
    exact Rat.cast_le.mp (show ((1 / 4 : ℚ) : ℝ) ≤ (numerical64 tauCh64 : ℝ) by push_cast; linarith)
  have hTauHiQ : numerical64 tauCh64 ≤ 6 := by
    have hR := (abs_sub_lt_iff.mp hTauErrLt).1
    exact Rat.cast_le.mp (show (numerical64 tauCh64 : ℝ) ≤ ((6 : ℚ) : ℝ) by push_cast; linarith)
  set tauSq64 := or2Mul64 tauCh64 tauCh64
  have hTauSqEq : tauSq64 = tauCh64.mul tauCh64 :=
    or3Mul64_eq_mul_of_ge_32nd hTauFin hTauFin (by linarith) (by linarith)
  have hTauSqBound : |numerical64 tauCh64 * numerical64 tauCh64| ≤ 65536 := by
    rw [abs_of_nonneg (mul_nonneg (by linarith) (by linarith))]
    nlinarith
  have hTauSq := binary64_mul_finite_error tauCh64 tauCh64 hTauFin hTauFin hTauSqBound
  have hTauSqFin : tauSq64.Finite := by rw [hTauSqEq]; exact hTauSq.1
  have hTauSqLoQ : (1 / 32 : ℚ) ≤ numerical64 tauSq64 := by
    rw [hTauSqEq]
    have hL := (abs_le.mp hTauSq.2).1
    nlinarith
  have hTauSqHiQ : numerical64 tauSq64 ≤ 37 := by
    rw [hTauSqEq]
    have hR := (abs_le.mp hTauSq.2).2
    nlinarith
  set tauSqScaled64 := or2Mul64 tauSq64 autScale30
  have hScaleExact := autScale30_exact
  have hScaledEq : tauSqScaled64 = tauSq64.mul autScale30 :=
    or3Mul64_eq_mul_of_ge_32nd hTauSqFin hScaleExact.1 hTauSqLoQ
      (by rw [hScaleExact.2]; norm_num)
  have hLnN := (canonical64 tauSq64 hTauSqFin).2.1
  have hRnN := (canonical64 autScale30 hScaleExact.1).2.1
  let u := Float.Model.UnpackedFloat.mul Float.Model.Format.binary64
    (decoded64 tauSq64) (decoded64 autScale30)
  have hUNorm : ModelNormalized Float.Model.Format.binary64 u :=
    model_mul_normalized Float.Model.Format.binary64 _ _ hLnN hRnN
  have hUVal : (unpackedValue u : ℝ) =
      roundNearestEven Float.Model.Format.binary64
        ((numerical64 tauSq64 : ℝ) * (numerical64 autScale30 : ℝ)) :=
    unpackedValue_mul_roundNearestEven Float.Model.Format.binary64 _ _ hLnN hRnN
  have hProdLo :
      (2 : ℝ) ^ (25 : Int) ≤ (numerical64 tauSq64 : ℝ) * (numerical64 autScale30 : ℝ) := by
    have hSqR : ((1 / 32 : ℚ) : ℝ) ≤ (numerical64 tauSq64 : ℝ) := Rat.cast_le.mpr hTauSqLoQ
    rw [hScaleExact.2]
    push_cast at hSqR ⊢
    linarith
  have hProdHi :
      (numerical64 tauSq64 : ℝ) * (numerical64 autScale30 : ℝ) ≤ (2 : ℝ) ^ (36 : Int) := by
    have hSqR : (numerical64 tauSq64 : ℝ) ≤ ((37 : ℚ) : ℝ) := Rat.cast_le.mpr hTauSqHiQ
    rw [hScaleExact.2]
    push_cast at hSqR ⊢
    linarith
  have hPow25Exact : roundNearestEven Float.Model.Format.binary64 ((2 : ℝ) ^ (25 : Int)) =
      (2 : ℝ) ^ (25 : Int) := by
    have h := roundNearestEven_dyadic_exact Float.Model.Format.binary64 1 25
      (by decide) (by decide)
    simpa using h
  have hPow36Exact : roundNearestEven Float.Model.Format.binary64 ((2 : ℝ) ^ (36 : Int)) =
      (2 : ℝ) ^ (36 : Int) := by
    have h := roundNearestEven_dyadic_exact Float.Model.Format.binary64 1 36
      (by decide) (by decide)
    simpa using h
  have hULo : (2 : ℝ) ^ (25 : Int) ≤ (unpackedValue u : ℝ) := by
    rw [hUVal, ← hPow25Exact]
    exact roundNearestEven_mono Float.Model.Format.binary64 hProdLo
  have hUHi : (unpackedValue u : ℝ) ≤ (2 : ℝ) ^ (36 : Int) := by
    rw [hUVal, ← hPow36Exact]
    exact roundNearestEven_mono Float.Model.Format.binary64 hProdHi
  have hUPos : (0 : ℝ) < (unpackedValue u : ℝ) := lt_of_lt_of_le (by norm_num) hULo
  have hUFits : ModelFits Float.Model.Format.binary64 u :=
    model_fits_of_pos_lt_pow1024 u hUNorm hUPos
      (lt_of_le_of_lt hUHi (zpow_lt_zpow_right₀ (by norm_num) (by omega)))
  have hScaledFin : tauSqScaled64.Finite := by
    rw [hScaledEq]
    have hDec := model_mul64_decoded tauSq64 autScale30 hTauSqFin hScaleExact.1 hUNorm hUFits
    exact (model_decoded64_finite _).mp
      (hDec ▸ model_normalized_finite Float.Model.Format.binary64 u hUNorm)
  have hScaledPos : 0 < numerical64 tauSqScaled64 := by
    have hMulFin : (tauSq64.mul autScale30).Finite := by rwa [← hScaledEq]
    have hR : (0 : ℝ) < (numerical64 tauSqScaled64 : ℝ) := by
      rw [hScaledEq,
        binary64_mul_roundNearestEven tauSq64 autScale30 hTauSqFin hScaleExact.1 hMulFin,
        ← hUVal]
      exact hUPos
    exact_mod_cast hR
  exact ⟨hTauFin, hTauSqFin, hScaledFin, hScaledPos⟩

theorem qRev_iid_distractor_le_quarter {m : Nat} (q : Fin m → ℝ) (p : ℝ)
    (hqNn : ∀ y, 0 ≤ q y) (hqSum : ∑ y, q y = 1) (hpNn : 0 ≤ p) (hpLe : p ≤ 1) :
    p * ∑ y, (q y) ^ 2 * (1 - q y) ≤ 1 / 4 := by
  have hTerm : ∀ y : Fin m, (q y) ^ 2 * (1 - q y) ≤ q y * (1 / 4) := fun y => by
    have hQuad : q y * (1 - q y) ≤ 1 / 4 := by nlinarith [sq_nonneg (q y - 1 / 2)]
    have hMul := mul_le_mul_of_nonneg_left hQuad (hqNn y)
    linarith
  have hSumLe : ∑ y, (q y) ^ 2 * (1 - q y) ≤ 1 / 4 := by
    calc ∑ y, (q y) ^ 2 * (1 - q y)
        ≤ ∑ y, q y * (1 / 4) := Finset.sum_le_sum (fun y _ => hTerm y)
      _ = (∑ y, q y) * (1 / 4) := by rw [← Finset.sum_mul]
      _ = 1 / 4 := by rw [hqSum, one_mul]
  have hSumNn : 0 ≤ ∑ y, (q y) ^ 2 * (1 - q y) := by
    apply Finset.sum_nonneg
    intro y _
    have hLe1 : q y ≤ 1 := by
      have hSingle : q y ≤ ∑ z, q z :=
        Finset.single_le_sum (fun z _ => hqNn z) (Finset.mem_univ y)
      linarith
    exact mul_nonneg (sq_nonneg (q y)) (by linarith)
  nlinarith

theorem Or3_stage1b_autfactor_contracts :
    (∀ val cnt obs shift, (updateAutEma val cnt obs shift).1.toNat ≤ autEmaOne.toNat) ∧
    (autScale30.Finite ∧ numerical64 autScale30 = (2 ^ 30 : Nat)) ∧
    (∀ val cnt minEval nEffMax tauSqScaled64, nEffMax ≤ 65535 → tauSqScaled64.Finite →
      (passesHoeffdingHalf val cnt minEval nEffMax tauSqScaled64 = true ↔
        minEval ≤ cnt.toNat ∧ autEmaHalf < val ∧
        numerical64 tauSqScaled64 <
          (((2 * val.toNat - autEmaOne.toNat) ^ 2 * min cnt.toNat nEffMax : Nat) : ℚ))) ∧
    (∀ nBound, nBound ≤ cMax →
      let tauCh64 := bonferroniThreshold64 (2 * max 2 nBound)
      let tauSq64 := or2Mul64 tauCh64 tauCh64
      let tauSqScaled64 := or2Mul64 tauSq64 autScale30
      tauCh64.Finite ∧ tauSq64.Finite ∧ tauSqScaled64.Finite ∧
      0 < numerical64 tauSqScaled64) ∧
    (∀ (m : Nat) (q : Fin m → ℝ) (p : ℝ),
      (∀ y, 0 ≤ q y) → (∑ y, q y = 1) → 0 ≤ p → p ≤ 1 →
      p * ∑ y, (q y) ^ 2 * (1 - q y) ≤ 1 / 4) ∧
    (∀ (actCount : Nat) (or2Chans : Array Or2ChanInfo) (or2NChans : UInt16)
      (disc : Or3DiscoverState),
      disc.everOverflowed = false →
      let rb := (rebuildCtrlChansCosted actCount or2Chans or2NChans disc).val
      let v24 := rebuildCtrlChansV24 or2Chans or2NChans disc.ctrl disc.activeSetHash
      rb.1.ctrl = v24.1 ∧ rb.1.ctrlChans = v24.2.1 ∧
      rb.1.activeSetHash = v24.2.2.1 ∧ rb.2 = v24.2.2.2 ∧
      rb.1.everOverflowed = false) :=
  ⟨updateAutEma_le_one,
   autScale30_exact,
   fun val cnt minEval nEffMax tauSqScaled64 hN hF =>
     (passesHoeffdingHalf_exact_binary64 val cnt minEval nEffMax tauSqScaled64 hN).2 hF,
   autTauSqScaled64_finite,
   fun _ q p hqNn hqSum hpNn hpLe => qRev_iid_distractor_le_quarter q p hqNn hqSum hpNn hpLe,
   fun actCount or2Chans or2NChans disc hS0 =>
     let h := rebuildCtrlChans_stage0_exact_nonregression actCount or2Chans or2NChans disc hS0
     ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩⟩

end AcornVerif.Or3Contracts
