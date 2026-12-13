module

public import AcornAgentV2.State
public import AcornPrimitives.CsluCodec
public import AcornVerif.CsluEquiv
public import AcornVerif.CsluWork
public import AcornVerif.R2A2CapContracts
public import AcornVerif.Intent.WorldInterface
public import AcornVerif.Intent.OneStream

@[expose] public section

namespace AcornVerif.CsluContracts

open LeanIntent
open Acorn Acorn.Checkpoint Acorn.Poly Acorn.Wire Acorn.Cslu
open AcornVerif.Intent AcornVerif.Intent.WorldInterface AcornVerif.Intent.OneStream

theorem csluEnvelope_exact (w : WireInterface) :
    (∀ snap : CsluSnapshot w,
      csluDecodeSnapshot w (csluEncodeSnapshot w snap) = .ok snap) ∧
    (∀ (bytes : List UInt8) (snap : CsluSnapshot w),
      csluDecodeSnapshot w bytes = .ok snap → bytes = csluEncodeSnapshot w snap) ∧
    (∀ snap : CsluSnapshot w,
      (csluEncodeSnapshot w snap).length ≤ csluMaxEnvelopeBytes w) ∧
    (∀ snap : CsluSnapshot w,
      (csluEncodeSnapshot w snap).length ≤
        (csluWireFactory.envelope w).maxStateBytes.toNat) :=
  ⟨csluEnvelope_roundtrip w, csluEnvelope_canonical w,
    csluEncodeSnapshot_length_le_maxEnvelopeBytes w,
    csluEncodeSnapshot_length_le_wireEnvelope w⟩

theorem csluState_checkpoint_roundtrip_equiv (w : WireInterface) (s : WireState w)
    (hWf : WellFormedState w s) :
    ∃ bytes : List UInt8,
      csluEncodeState w s = some bytes ∧
      bytes.length ≤ (csluWireFactory.envelope w).maxStateBytes.toNat ∧
      ∃ s' : WireState w,
        csluDecodeState w bytes = .ok s' ∧
        WellFormedState w s' ∧
        CsluStateEquiv w s' s := by
  obtain ⟨snap, hOf, hEq⟩ := CsluSnapshot.ofState_wellFormed_some w s hWf
  refine ⟨csluEncodeSnapshot w snap, ?_, csluEncodeSnapshot_length_le_wireEnvelope w snap,
    snap.toState w, ?_, snap.toState_wellFormed w, hEq⟩
  · unfold csluEncodeState
    rw [hOf]
    rfl
  · unfold csluDecodeState
    rw [csluEnvelope_roundtrip w snap]
    rfl

theorem csluEnvelope_rejects_badMagic (w : WireInterface) (magic : UInt64) (rest : List UInt8)
    (hBad : magic ≠ envelopeMagicWord) :
    csluDecodeSnapshot w (u64Codec.encode magic ++ rest) = .error .invalidMagic :=
  decodeEnvelopeExact_rejects_badMagic (csluEnvelopeSpec w) (csluStateFormat w)
    magic rest hBad

theorem csluEnvelope_rejects_badVersion (w : WireInterface) (version : UInt32)
    (rest : List UInt8) (hBad : version ≠ csluEnvelopeVersion) :
    csluDecodeSnapshot w
      (u64Codec.encode envelopeMagicWord ++ u32Codec.encode version ++ rest) =
      .error .unsupportedVersion :=
  decodeEnvelopeExact_rejects_badVersion (csluEnvelopeSpec w) (csluStateFormat w)
    version rest hBad

theorem csluEnvelope_rejects_badSchemaTag (w : WireInterface) (schemaTag : UInt64)
    (rest : List UInt8) (hBad : schemaTag ≠ csluSchemaTag) :
    csluDecodeSnapshot w
      (u64Codec.encode envelopeMagicWord ++ u32Codec.encode csluEnvelopeVersion ++
        u64Codec.encode schemaTag ++ rest) =
      .error .schemaMismatch :=
  decodeEnvelopeExact_rejects_badSchemaTag (csluEnvelopeSpec w) (csluStateFormat w)
    schemaTag rest hBad

theorem csluEnvelope_rejects_legacyFamilyTag (w : WireInterface) (rest : List UInt8) :
    csluDecodeSnapshot w
      (u64Codec.encode envelopeMagicWord ++ u32Codec.encode csluEnvelopeVersion ++
        u64Codec.encode csluFamilyId ++ rest) =
      .error .schemaMismatch :=
  csluEnvelope_rejects_badSchemaTag w csluFamilyId rest (by decide)

theorem csluEnvelope_rejects_r2a2CapSchemaTag (w : WireInterface) (rest : List UInt8) :
    csluDecodeSnapshot w
      (u64Codec.encode envelopeMagicWord ++ u32Codec.encode csluEnvelopeVersion ++
        u64Codec.encode Acorn.R2A2Cap.r2a2CapSchemaTag ++ rest) =
      .error .schemaMismatch :=
  csluEnvelope_rejects_badSchemaTag w Acorn.R2A2Cap.r2a2CapSchemaTag rest (by decide)

theorem csluEnvelope_rejects_oversizedPayload (w : WireInterface) (payloadLen : UInt32)
    (rest : List UInt8) (hBig : csluMaxPayloadBytes w.iface.maxActions.word.toNat < payloadLen.toNat) :
    csluDecodeSnapshot w
      (u64Codec.encode envelopeMagicWord ++ u32Codec.encode csluEnvelopeVersion ++
        u64Codec.encode csluSchemaTag ++ u32Codec.encode payloadLen ++ rest) =
      .error .payloadTooLarge :=
  decodeEnvelopeExact_rejects_oversizedPayload (csluEnvelopeSpec w) (csluStateFormat w)
    payloadLen rest hBig

theorem csluEnvelope_rejects_truncatedPayload (w : WireInterface) (payloadLen : UInt32)
    (short : List UInt8)
    (hAdmit : payloadLen.toNat ≤ csluMaxPayloadBytes w.iface.maxActions.word.toNat)
    (hShort : short.length < payloadLen.toNat) :
    csluDecodeSnapshot w
      (u64Codec.encode envelopeMagicWord ++ u32Codec.encode csluEnvelopeVersion ++
        u64Codec.encode csluSchemaTag ++ u32Codec.encode payloadLen ++ short) =
      .error .truncatedPayload :=
  decodeEnvelopeExact_rejects_truncatedPayload (csluEnvelopeSpec w) (csluStateFormat w)
    payloadLen short hAdmit hShort

theorem csluEnvelope_rejects_trailingBytes (w : WireInterface) (snap : CsluSnapshot w)
    (extra : List UInt8) (hNonempty : extra ≠ []) :
    csluDecodeSnapshot w (csluEncodeSnapshot w snap ++ extra) = .error .trailingBytes :=
  decodeEnvelopeExact_rejects_trailingBytes (csluEnvelopeSpec w)
    (csluStateFormat_boundedExact w)
    (Nat.le_of_eq (csluStateFormat_maxBytes_eq w)) snap extra hNonempty

theorem csluEnvelope_rejects_stale_spec (w : WireInterface) (stale : EnvelopeSpec)
    (payloadLen : UInt32) (payload : List UInt8)
    (hDiff : stale.version ≠ csluEnvelopeVersion ∨ stale.schemaTag ≠ csluSchemaTag) :
    csluDecodeSnapshot w
      (envelopeHeaderFormat.encode ⟨stale.version, stale.schemaTag, payloadLen⟩ ++ payload) =
      if stale.version ≠ csluEnvelopeVersion then .error .unsupportedVersion
      else .error .schemaMismatch :=
  decodeEnvelopeExact_rejects_stale_spec (csluEnvelopeSpec w) stale (csluStateFormat w)
    payloadLen payload hDiff

theorem csluEnvelope_rejects_mutated_prev (w : WireInterface) :
    ∃ (ctx : WireLayout.Ctx) (curPrev : WireLayout),
      csluPrevLayout = WireLayout.exact curPrev ∧
      (csluStateFormat_boundedExact w).layout = WireLayout.exact (ctx.fill curPrev) ∧
      ∀ (altPrev : WireLayout),
        altPrev.hash ≠ curPrev.hash →
        ∀ (rest : List UInt8),
          csluDecodeSnapshot w
            (u64Codec.encode envelopeMagicWord ++
              u32Codec.encode csluEnvelopeVersion ++
              u64Codec.encode
                (schemaTagOf csluFamilyId csluEnvelopeVersion (ctx.fill altPrev)) ++
              rest) =
            .error .schemaMismatch := by
  rcases csluStateLayout_has_prev_ctx with ⟨ctx, curPrev, hPrev, _, hFill⟩
  have hLayout : (csluStateFormat_boundedExact w).layout = WireLayout.exact (ctx.fill curPrev) :=
    (csluStateFormat_layout_eq w).trans hFill
  have hTag : (csluEnvelopeSpec w).schemaTag =
      schemaTagOf csluFamilyId csluEnvelopeVersion (ctx.fill curPrev) :=
    EnvelopeSpec.schemaTag_eq_of_layout (csluEnvelopeSpec w) (csluStateFormat_boundedExact w)
      (ctx.fill curPrev) hLayout (csluStateFormat_layout_eq w).symm
  refine ⟨ctx, curPrev, hPrev, hLayout, fun altPrev hHashNe rest => ?_⟩
  have hNe : schemaTagOf csluFamilyId csluEnvelopeVersion (ctx.fill altPrev) ≠
      (csluEnvelopeSpec w).schemaTag := by
    rw [hTag]
    exact schemaTagOf_ctx_ne csluFamilyId csluEnvelopeVersion ctx altPrev curPrev hHashNe
  exact decodeEnvelopeExact_rejects_badSchemaTag (csluEnvelopeSpec w) (csluStateFormat w)
    (schemaTagOf csluFamilyId csluEnvelopeVersion (ctx.fill altPrev)) rest hNe

theorem csluSchemaTag_distinct_from_active_v2_r2a2_and_family :
    csluSchemaTag = 0x7c47f194c46488ff ∧
    csluSchemaTag ≠ csluFamilyId ∧
    csluSchemaTag ≠ Acorn.R2A2Cap.r2a2CapSchemaTag ∧
    csluSchemaTag ∉ Acorn.V2.Agent.allActiveSchemaTags ∧
    (csluSchemaTag :: Acorn.R2A2Cap.r2a2CapSchemaTag :: Acorn.V2.Agent.allActiveSchemaTags).Nodup := by
  refine ⟨rfl, by decide, by decide, by decide, by decide⟩

theorem csluEnvelope_rejects_negative_sigmaR (w : WireInterface)
    (baseSeed : UInt64) (rng : Acorn.CompactTrunk.NonZeroXoshiro)
    (stepCount : Fin csluStepCountCap)
    (gt0 gt1 : Acorn.DiagonalRtu.Finite32)
    (badSigma : Binary32) (hNeg : badSigma.Negative) (tail : List UInt8)
    (hLen : (u64Codec.format.encode baseSeed ++
        Acorn.CompactTrunk.xoshiroFormat.encode rng ++
        (Format.fin 3 csluStepCountCap).encode stepCount ++
        Acorn.DiagonalRtu.finite32Format.encode gt0 ++
        Acorn.DiagonalRtu.finite32Format.encode gt1 ++
        binary32Codec.encode badSigma ++ tail).length ≤
      csluMaxPayloadBytes w.iface.maxActions.word.toNat) :
    let payload :=
      u64Codec.format.encode baseSeed ++
        Acorn.CompactTrunk.xoshiroFormat.encode rng ++
        (Format.fin 3 csluStepCountCap).encode stepCount ++
        Acorn.DiagonalRtu.finite32Format.encode gt0 ++
        Acorn.DiagonalRtu.finite32Format.encode gt1 ++
        binary32Codec.encode badSigma ++ tail
    csluDecodeSnapshot w
      (envelopeHeaderFormat.encode
          ⟨csluEnvelopeVersion, csluSchemaTag, payload.length.toUInt32⟩ ++ payload) =
      .error .invalidPayload := by
  intro payload
  let env : Envelope (csluEnvelopeSpec w) := ⟨payload, hLen⟩
  have hEnvDec : decodeEnvelopeBytes (csluEnvelopeSpec w)
      (envelopeHeaderFormat.encode
          ⟨csluEnvelopeVersion, csluSchemaTag, payload.length.toUInt32⟩ ++ payload) =
      .ok (env, []) := by
    rw [decodeEnvelopeBytes_ok_iff]
    simpa only [envelopeFormat, admittedEnvelopeHeaderFormat, Format.filterMap,
      csluEnvelopeSpec, List.append_nil] using
      (envelopeFormat_exact (csluEnvelopeSpec w)).lawful env []
  have hSeed := (Format.ofCodecBounded u64Codec_boundedCanonical).exact.lawful baseSeed
    (Acorn.CompactTrunk.xoshiroFormat.encode rng ++
      ((Format.fin 3 csluStepCountCap).encode stepCount ++
        (Acorn.DiagonalRtu.finite32Format.encode gt0 ++
          (Acorn.DiagonalRtu.finite32Format.encode gt1 ++
            (binary32Codec.encode badSigma ++ tail)))))
  have hXosh := Acorn.CompactTrunk.xoshiroFormat_boundedExact.exact.lawful rng
    ((Format.fin 3 csluStepCountCap).encode stepCount ++
      (Acorn.DiagonalRtu.finite32Format.encode gt0 ++
        (Acorn.DiagonalRtu.finite32Format.encode gt1 ++
          (binary32Codec.encode badSigma ++ tail))))
  have hSc : (Format.fin 3 csluStepCountCap).decode
      ((Format.fin 3 csluStepCountCap).encode stepCount ++
        (Acorn.DiagonalRtu.finite32Format.encode gt0 ++
          (Acorn.DiagonalRtu.finite32Format.encode gt1 ++
            (binary32Codec.encode badSigma ++ tail)))) =
      some (stepCount,
        Acorn.DiagonalRtu.finite32Format.encode gt0 ++
          (Acorn.DiagonalRtu.finite32Format.encode gt1 ++
            (binary32Codec.encode badSigma ++ tail))) :=
    (Format.fin_boundedExact 3 csluStepCountCap (by decide)).exact.lawful stepCount _
  have hGt0 := Acorn.DiagonalRtu.finite32Format_boundedExact.exact.lawful gt0
    (Acorn.DiagonalRtu.finite32Format.encode gt1 ++ (binary32Codec.encode badSigma ++ tail))
  have hGt1 := Acorn.DiagonalRtu.finite32Format_boundedExact.exact.lawful gt1
    (binary32Codec.encode badSigma ++ tail)
  have hSigNone : Acorn.R2A2Cap.nonnegFinite32Format.decode (binary32Codec.encode badSigma ++ tail) = none :=
    Acorn.R2A2Cap.nonnegFinite32Format_decode_refuses_negative badSigma tail hNeg
  have hMetaNone : csluMetaFormat.decode payload = none := by
    have hAssoc : payload =
        u64Codec.format.encode baseSeed ++
          (Acorn.CompactTrunk.xoshiroFormat.encode rng ++
            ((Format.fin 3 csluStepCountCap).encode stepCount ++
              (Acorn.DiagonalRtu.finite32Format.encode gt0 ++
                (Acorn.DiagonalRtu.finite32Format.encode gt1 ++
                  (binary32Codec.encode badSigma ++ tail))))) := by
      simp only [payload, List.append_assoc]
    rw [hAssoc]
    unfold csluMetaFormat Format.pair
    dsimp only
    simp only [hSeed, hXosh, hSc, hGt0, hGt1, hSigNone, bind, Option.bind]
  have hStateNone : (csluStateFormat w).decode payload = none := by
    unfold csluStateFormat Format.map Format.filterMap Format.pair
    dsimp only
    rw [hMetaNone]
    rfl
  unfold csluDecodeSnapshot decodeEnvelopeExact
  rw [hEnvDec]
  simp only [List.isEmpty_nil, ↓reduceIte, decodeEnvelopePayloadExact, env, hStateNone,
    bind, Except.bind]

theorem csluEnvelope_rejects_negZero_sigmaR (w : WireInterface)
    (baseSeed : UInt64) (rng : Acorn.CompactTrunk.NonZeroXoshiro)
    (stepCount : Fin csluStepCountCap)
    (gt0 gt1 : Acorn.DiagonalRtu.Finite32) (tail : List UInt8)
    (hLen : (u64Codec.format.encode baseSeed ++
        Acorn.CompactTrunk.xoshiroFormat.encode rng ++
        (Format.fin 3 csluStepCountCap).encode stepCount ++
        Acorn.DiagonalRtu.finite32Format.encode gt0 ++
        Acorn.DiagonalRtu.finite32Format.encode gt1 ++
        binary32Codec.encode ⟨0x80000000⟩ ++ tail).length ≤
      csluMaxPayloadBytes w.iface.maxActions.word.toNat) :
    let payload :=
      u64Codec.format.encode baseSeed ++
        Acorn.CompactTrunk.xoshiroFormat.encode rng ++
        (Format.fin 3 csluStepCountCap).encode stepCount ++
        Acorn.DiagonalRtu.finite32Format.encode gt0 ++
        Acorn.DiagonalRtu.finite32Format.encode gt1 ++
        binary32Codec.encode ⟨0x80000000⟩ ++ tail
    csluDecodeSnapshot w
      (envelopeHeaderFormat.encode
          ⟨csluEnvelopeVersion, csluSchemaTag, payload.length.toUInt32⟩ ++ payload) =
      .error .invalidPayload :=
  csluEnvelope_rejects_negative_sigmaR w baseSeed rng stepCount gt0 gt1 ⟨0x80000000⟩ (by decide)
    tail hLen

theorem csluRecUnitScaleVector_rejects_negative (pref : List Acorn.R2A2Cap.NonnegFinite32)
    (hLt : pref.length < csluMemUnits) (bad : Binary32) (hNeg : bad.Negative) (tail : List UInt8) :
    (Acorn.R2A2Cap.nonnegFinite32Format.vector csluMemUnits).decode
      (pref.flatMap Acorn.R2A2Cap.nonnegFinite32Format.encode ++ binary32Codec.encode bad ++ tail) = none :=
  AcornVerif.R2A2CapContracts.nonnegFinite32Format_vector_rejects_negative csluMemUnits pref hLt bad hNeg tail

theorem csluRecUnitScaleVector_rejects_negZero (pref : List Acorn.R2A2Cap.NonnegFinite32)
    (hLt : pref.length < csluMemUnits) (tail : List UInt8) :
    (Acorn.R2A2Cap.nonnegFinite32Format.vector csluMemUnits).decode
      (pref.flatMap Acorn.R2A2Cap.nonnegFinite32Format.encode ++
        binary32Codec.encode ⟨0x80000000⟩ ++ tail) = none :=
  AcornVerif.R2A2CapContracts.nonnegFinite32Format_vector_rejects_negZero csluMemUnits pref hLt tail

theorem csluRecSlotScaleVector_rejects_negative (pref : List Acorn.R2A2Cap.NonnegFinite32)
    (hLt : pref.length < csluMemSlots) (bad : Binary32) (hNeg : bad.Negative) (tail : List UInt8) :
    (Acorn.R2A2Cap.nonnegFinite32Format.vector csluMemSlots).decode
      (pref.flatMap Acorn.R2A2Cap.nonnegFinite32Format.encode ++ binary32Codec.encode bad ++ tail) = none :=
  AcornVerif.R2A2CapContracts.nonnegFinite32Format_vector_rejects_negative csluMemSlots pref hLt bad hNeg tail

theorem csluRecSlotScaleVector_rejects_negZero (pref : List Acorn.R2A2Cap.NonnegFinite32)
    (hLt : pref.length < csluMemSlots) (tail : List UInt8) :
    (Acorn.R2A2Cap.nonnegFinite32Format.vector csluMemSlots).decode
      (pref.flatMap Acorn.R2A2Cap.nonnegFinite32Format.encode ++
        binary32Codec.encode ⟨0x80000000⟩ ++ tail) = none :=
  AcornVerif.R2A2CapContracts.nonnegFinite32Format_vector_rejects_negZero csluMemSlots pref hLt tail

def runRawTrace (w : WireInterface) :
    WireState w → List (PolyPercept w.iface) → List (PolyAction w.iface) × WireState w
  | s, [] => ([], s)
  | s, p :: ps =>
    let out := csluWireFactory.step w s p
    let rest := runRawTrace w out.2 ps
    (out.1 :: rest.1, rest.2)

def csluCheckpointCycle (w : WireInterface) (snap : CsluSnapshot w) : CsluSnapshot w :=
  match csluDecodeSnapshot w (csluEncodeSnapshot w snap) with
  | .ok restored => restored
  | .error _ => csluSnapshotInit w 0

theorem csluCheckpointCycle_eq (w : WireInterface) (snap : CsluSnapshot w) :
    csluCheckpointCycle w snap = snap := by
  unfold csluCheckpointCycle
  rw [csluEnvelope_roundtrip w snap]

def runCheckpointedTrace (w : WireInterface) :
    CsluSnapshot w → List (PolyPercept w.iface) →
      List (PolyAction w.iface) × CsluSnapshot w
  | snap, [] => ([], csluCheckpointCycle w snap)
  | snap, p :: ps =>
    let restored := csluCheckpointCycle w snap
    let out := csluSnapshotStep w restored p
    let rest := runCheckpointedTrace w out.2 ps
    (out.1 :: rest.1, rest.2)

theorem cslu_checkpoint_resume_trace_bisim (w : WireInterface)
    (ps : List (PolyPercept w.iface)) :
    ∀ (snap : CsluSnapshot w) (s : WireState w),
      CsluStateEquiv w (snap.toState w) s →
      (runCheckpointedTrace w snap ps).1 = (runRawTrace w s ps).1 ∧
      CsluStateEquiv w ((runCheckpointedTrace w snap ps).2.toState w) (runRawTrace w s ps).2 := by
  induction ps with
  | nil =>
    intro snap s hEq
    unfold runCheckpointedTrace runRawTrace
    rw [csluCheckpointCycle_eq w snap]
    exact ⟨rfl, hEq⟩
  | cons p ps ih =>
    intro snap s hEq
    unfold runCheckpointedTrace runRawTrace
    dsimp only
    rw [csluCheckpointCycle_eq w snap]
    have hStep := csluSnapshotStep_equiv w snap s p hEq
    have hRest := ih (csluSnapshotStep w snap p).2 (csluWireFactory.step w s p).2 hStep.2
    exact ⟨by rw [hStep.1, hRest.1], hRest.2⟩

theorem cslu_checkpoint_resume_trace_eq (w : WireInterface) (seed : UInt64)
    (ps : List (PolyPercept w.iface)) :
    (runCheckpointedTrace w (csluSnapshotInit w seed) ps).1 =
      (runRawTrace w (csluWireFactory.init w seed) ps).1 ∧
    CsluStateEquiv w ((runCheckpointedTrace w (csluSnapshotInit w seed) ps).2.toState w)
      (runRawTrace w (csluWireFactory.init w seed) ps).2 :=
  cslu_checkpoint_resume_trace_bisim w ps (csluSnapshotInit w seed)
    (csluWireFactory.init w seed) (csluSnapshotInit_equiv w seed)

theorem cslu_stepCosted_exact_and_poly (w : WireInterface) (state : WireState w)
    (percept : PolyPercept w.iface) :
    (stepCosted w state percept).val = csluWireFactory.step w state percept ∧
    (∀ κ : CostsOf CsluSite,
      (stepCosted w state percept).Within κ
        (csluStepWork κ state.cfg w.iface.maxTokens w.iface.maxScalars
          w.iface.maxActions.word.toNat)) ∧
    (WellFormedState w state →
      (stepCosted w state percept).Within (fun _ => 1) (csluWireStepUnitWorkBound w)) :=
  ⟨stepCosted_val_eq_factory w state percept,
    fun κ => csluStepCosted_within w state percept κ,
    fun hWf => csluStepCosted_wire_linear w state percept hWf.cfgEq⟩

theorem csluWireFactory_envelope_maxStepWorkUnits_eq (w : WireInterface) :
    (csluWireFactory.envelope w).maxStepWorkUnits.toNat = csluWireStepUnitWorkBound w := by
  rw [csluWireFactory_envelope_eq]
  unfold csluEnvelope Config.forWire defaultUnitWork csluWireStepUnitWorkBound
  have h1 : w.iface.maxTokens ≤ Acorn.Wire.maxWireTokens := w.tokensBounded
  have h2 : w.iface.maxScalars ≤ Acorn.Wire.maxWireScalars := w.scalarsBounded
  have h3 : w.iface.maxActions.word.toNat ≤ Acorn.Wire.maxWireActions := w.actionsBounded
  unfold Acorn.Wire.maxWireTokens at h1
  unfold Acorn.Wire.maxWireScalars at h2
  unfold Acorn.Wire.maxWireActions at h3
  have hFits : 2 * (w.iface.maxTokens + w.iface.maxScalars) +
      2000 * w.iface.maxActions.word.toNat + 50000 < 2 ^ 64 := by omega
  change (UInt64.ofNat (2 * (w.iface.maxTokens + w.iface.maxScalars) +
      2000 * w.iface.maxActions.word.toNat + 50000)).toNat = _
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hFits]
  omega

theorem csluWireFactory_envelope_stepWork_sound (w : WireInterface) (state : WireState w)
    (percept : PolyPercept w.iface) (hWf : WellFormedState w state) :
    (stepCosted w state percept).Within (fun _ => 1)
      (csluWireFactory.envelope w).maxStepWorkUnits.toNat := by
  rw [csluWireFactory_envelope_maxStepWorkUnits_eq w]
  exact csluStepCosted_wire_linear w state percept hWf.cfgEq

theorem cslu_runRawTrace_preserves_wellFormed (w : WireInterface)
    (ps : List (PolyPercept w.iface)) :
    ∀ s : WireState w, WellFormedState w s → WellFormedState w (runRawTrace w s ps).2 := by
  induction ps with
  | nil => intro s hWf; exact hWf
  | cons p ps ih =>
    intro s hWf
    unfold runRawTrace
    dsimp only
    rw [csluWireFactory_step_eq]
    exact ih _ (csluStep_preserves_wellFormed w s p hWf)

theorem cslu_reachable_wellFormed_and_linear_work (w : WireInterface) (seed : UInt64)
    (ps : List (PolyPercept w.iface)) (nextP : PolyPercept w.iface) :
    let reached := (runRawTrace w (csluWireFactory.init w seed) ps).2
    WellFormedState w reached ∧
    (stepCosted w reached nextP).Within (fun _ => 1) (csluWireStepUnitWorkBound w) := by
  have hWf : WellFormedState w (runRawTrace w (csluWireFactory.init w seed) ps).2 :=
    cslu_runRawTrace_preserves_wellFormed w ps (csluWireFactory.init w seed)
      (csluWireInit_wellFormed w seed)
  exact ⟨hWf, csluStepCosted_wire_linear w _ nextP hWf.cfgEq⟩

theorem csluWireFactory_meets_worldInterface_for_all (w : WireInterface) (seed : UInt64)
    (W : AcornVerif.R2A2CapContracts.R2A2CapPolyWireWorld w) :
    worldInterface.Meets
      (AcornVerif.R2A2CapContracts.r2a2CapWireWorldSystem w seed W csluWireFactory) :=
  AcornVerif.R2A2CapContracts.r2a2CapWireWorldSystem_meets w seed W csluWireFactory
    fun state s => csluWireFactory_legal w state (W.perceptOf s)

theorem csluWireFactory_session_openPayload_ok (w : WireInterface) (seed : UInt64) :
    Session.openPayload csluWireFactory
        (openingMessageFormat.encode (.handshake ⟨currentProtocolVersion, w, seed⟩)) =
      .ok (.opened w
        ((agentMessageFormat w).encode
          (.handshakeAck ⟨currentProtocolVersion, csluWireFactory.agentId,
            csluWireFactory.buildId, csluWireFactory.envelope w⟩))
        (.active (csluWireFactory.init w seed) 0)) :=
  AcornVerif.R2A2CapContracts.factory_session_openPayload_ok csluWireFactory w seed
    (csluWireFactory_admitInterface_eq w)

theorem csluWireFactory_session_handshake_ok (w : WireInterface) (seed : UInt64) :
    Session.step (csluWireFactory.opsFor w) .awaitingHandshake
        (.handshake ⟨currentProtocolVersion, w, seed⟩) =
      .ok (.handshakeAck ⟨currentProtocolVersion, csluWireFactory.agentId,
          csluWireFactory.buildId, csluWireFactory.envelope w⟩,
        .active (csluWireFactory.init w seed) 0) := by
  simp only [Session.step, PolyWireFactory.opsFor, bne_self_eq_false, Bool.false_eq_true,
    ↓reduceIte]

theorem csluWireFactory_session_step_matches (w : WireInterface) (seed : UInt64)
    (W : AcornVerif.R2A2CapContracts.R2A2CapPolyWireWorld w) (state : WireState w)
    (stepIndex : UInt64) (s : W.State) :
    let ans := (AcornVerif.R2A2CapContracts.r2a2CapWireWorldSystem w seed W csluWireFactory).act
      state (W.observe s, W.reward s)
    Session.step (csluWireFactory.opsFor w) (.active state stepIndex.toNat)
        (.stepPercept ⟨stepIndex, W.perceptOf s⟩) =
      .ok (.stepAction ⟨stepIndex, ans.1⟩, .active ans.2 (stepIndex.toNat + 1)) := by
  have hLegal : (W.mask s).allowed[(csluWireFactory.step w state
      ⟨W.obs s, W.mask s, W.encodeReward (W.reward s), W.signals s⟩).1] = true :=
    csluWireFactory_legal w state (W.perceptOf s)
  simp only [Session.step, PolyWireFactory.opsFor, bne_self_eq_false, Bool.false_eq_true,
    ↓reduceIte, AcornVerif.R2A2CapContracts.r2a2CapWireWorldSystem, couple,
    AcornVerif.R2A2CapContracts.r2a2CapWorldAgent,
    AcornVerif.R2A2CapContracts.R2A2CapPolyWireWorld.observe,
    AcornVerif.R2A2CapContracts.R2A2CapPolyWireWorld.perceptOf, hLegal]

theorem csluWireFactory_session_close_ok (w : WireInterface) (state : WireState w)
    (stepCount : Nat) (reason : CloseReason) :
    Session.step (csluWireFactory.opsFor w) (.active state stepCount)
        (.close ⟨stepCount.toUInt64, reason⟩) =
      .ok (.close ⟨stepCount.toUInt64, reason⟩, .closed stepCount reason) :=
  rfl

def csluWorldView (factory : PolyWireFactory WireState) : WorldInterface.System :=
  AcornVerif.R2A2CapContracts.r2a2CapWireWorldSystem
    AcornVerif.R2A2CapContracts.r2a2CapMaskWireInterface 0
    AcornVerif.R2A2CapContracts.r2a2CapMaskWireWorld factory

theorem csluWireFactory_meets_worldInterface_maskCycle :
    worldInterface.Meets (csluWorldView csluWireFactory) :=
  csluWireFactory_meets_worldInterface_for_all
    AcornVerif.R2A2CapContracts.r2a2CapMaskWireInterface 0
    AcornVerif.R2A2CapContracts.r2a2CapMaskWireWorld

private theorem csluMaskAct_cases
    (a : PolyAction AcornVerif.R2A2CapContracts.r2a2CapMaskInterface) :
    a = AcornVerif.R2A2CapContracts.r2a2CapMaskAct0 ∨
    a = AcornVerif.R2A2CapContracts.r2a2CapMaskAct1 ∨
    a = AcornVerif.R2A2CapContracts.r2a2CapMaskAct2 := by
  rcases a with ⟨v, hv⟩
  change v < 3 at hv
  have hCases : v = 0 ∨ v = 1 ∨ v = 2 := by omega
  rcases hCases with rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

theorem csluWireFactory_changesActions_maskCycle :
    ∃ (ins : Nat → (csluWorldView csluWireFactory).Input)
      (t₁ t₂ : Nat) (s₁ s₂ : (csluWorldView csluWireFactory).State)
      (m₁ m₂ : (csluWorldView csluWireFactory).Memory)
      (a : (csluWorldView csluWireFactory).Act),
      (csluWorldView csluWireFactory).Reaches ins t₁ s₁ m₁ ∧
      (csluWorldView csluWireFactory).Reaches ins t₂ s₂ m₂ ∧
      (csluWorldView csluWireFactory).available s₁ a ∧
      ¬ (csluWorldView csluWireFactory).available s₂ a := by
  let sys := csluWorldView csluWireFactory
  have hMeets := csluWireFactory_meets_worldInterface_maskCycle
  have hTake0 : sys.Takes neverStop 0 (.playing false) sys.initial := takes_first rfl
  have hLegal0 : sys.available (.playing false)
      (sys.answer (.playing false) sys.initial (neverStop 0)).1 :=
    (worldInterface_meets.mp hMeets).2.2.1 neverStop 0 (.playing false) sys.initial hTake0
  have hReach1 : sys.Reaches neverStop 1
      (AcornVerif.R2A2CapContracts.r2a2CapMaskStep (.playing false)
        (sys.answer (.playing false) sys.initial (neverStop 0)).1)
      (sys.answer (.playing false) sys.initial (neverStop 0)).2 :=
    .next hTake0.1 hTake0.2
  rcases csluMaskAct_cases (sys.answer (.playing false) sys.initial (neverStop 0)).1 with
    hA | hA | hA
  · rw [hA] at hReach1
    exact ⟨neverStop, 0, 1, .playing false, .locked, sys.initial, _,
      AcornVerif.R2A2CapContracts.r2a2CapMaskAct0, .start, hReach1,
      show PolyAction.Legal AcornVerif.R2A2CapContracts.r2a2CapMaskPlaying
        AcornVerif.R2A2CapContracts.r2a2CapMaskAct0 by decide,
      show ¬ PolyAction.Legal AcornVerif.R2A2CapContracts.r2a2CapMaskLocked
        AcornVerif.R2A2CapContracts.r2a2CapMaskAct0 by decide⟩
  · rw [hA] at hReach1
    exact ⟨neverStop, 0, 1, .playing false, .gameOver, sys.initial, _,
      AcornVerif.R2A2CapContracts.r2a2CapMaskAct0, .start, hReach1,
      show PolyAction.Legal AcornVerif.R2A2CapContracts.r2a2CapMaskPlaying
        AcornVerif.R2A2CapContracts.r2a2CapMaskAct0 by decide,
      show ¬ PolyAction.Legal AcornVerif.R2A2CapContracts.r2a2CapMaskGameOver
        AcornVerif.R2A2CapContracts.r2a2CapMaskAct0 by decide⟩
  · rw [hA] at hLegal0
    exact absurd hLegal0
      (show ¬ PolyAction.Legal AcornVerif.R2A2CapContracts.r2a2CapMaskPlaying
        AcornVerif.R2A2CapContracts.r2a2CapMaskAct2 by decide)

def constAct0CsluFactory : PolyWireFactory WireState where
  agentId := csluWireFactory.agentId
  buildId := csluWireFactory.buildId
  envelope := csluWireFactory.envelope
  admitInterface := csluWireFactory.admitInterface
  init := csluWireFactory.init
  step w m p := (⟨0, w.iface.maxActions.positive⟩, (csluWireFactory.step w m p).2)

private theorem csluWorldView_refutes_constAct0_aux
    (m0 m1 : WireState AcornVerif.R2A2CapContracts.r2a2CapMaskWireInterface)
    (hInit : constAct0CsluFactory.init AcornVerif.R2A2CapContracts.r2a2CapMaskWireInterface 0 = m0)
    (hStep0 : constAct0CsluFactory.step AcornVerif.R2A2CapContracts.r2a2CapMaskWireInterface m0
      (AcornVerif.R2A2CapContracts.r2a2CapMaskWireWorld.perceptOf (.playing false)) =
      (AcornVerif.R2A2CapContracts.r2a2CapMaskAct0, m1)) :
    ¬ worldInterface.Meets (csluWorldView constAct0CsluFactory) := by
  intro hMeets
  let sys := csluWorldView constAct0CsluFactory
  have hAnsAvail := (worldInterface_meets.mp hMeets).2.2.1
  have hReach0 : sys.Reaches neverStop 0 (.playing false) m0 := by
    rw [← hInit]
    exact .start
  have hTake0 : sys.Takes neverStop 0 (.playing false) m0 := ⟨hReach0, rfl⟩
  have hReach1 : sys.Reaches neverStop 1 .locked m1 := by
    have hNext := System.Reaches.next hTake0.1 hTake0.2
    have hAct : sys.answer (.playing false) m0 (neverStop 0) =
        (AcornVerif.R2A2CapContracts.r2a2CapMaskAct0, m1) := hStep0
    change sys.Reaches neverStop 1
      (AcornVerif.R2A2CapContracts.r2a2CapMaskStep (.playing false)
        (sys.answer (.playing false) m0 (neverStop 0)).1)
      (sys.answer (.playing false) m0 (neverStop 0)).2 at hNext
    rw [hAct] at hNext
    exact hNext
  have hTake1 : sys.Takes neverStop 1 .locked m1 := ⟨hReach1, rfl⟩
  have hLeg1 := hAnsAvail neverStop 1 .locked m1 hTake1
  have hAct1 : (sys.answer .locked m1 (neverStop 1)).1 =
      AcornVerif.R2A2CapContracts.r2a2CapMaskAct0 := rfl
  rw [hAct1] at hLeg1
  exact absurd hLeg1
    (show ¬ PolyAction.Legal AcornVerif.R2A2CapContracts.r2a2CapMaskLocked
      AcornVerif.R2A2CapContracts.r2a2CapMaskAct0 by decide)

theorem csluWorldView_refutes_constAct0 :
    ¬ worldInterface.Meets (csluWorldView constAct0CsluFactory) :=
  csluWorldView_refutes_constAct0_aux
    (csluWireFactory.init AcornVerif.R2A2CapContracts.r2a2CapMaskWireInterface 0)
    (csluWireFactory.step AcornVerif.R2A2CapContracts.r2a2CapMaskWireInterface
      (csluWireFactory.init AcornVerif.R2A2CapContracts.r2a2CapMaskWireInterface 0)
      (AcornVerif.R2A2CapContracts.r2a2CapMaskWireWorld.perceptOf (.playing false))).2
    rfl rfl

private def allBytes : List UInt8 :=
  (List.range 256).map UInt8.ofNat

private theorem mem_allBytes (b : UInt8) : b ∈ allBytes := by
  unfold allBytes
  refine List.mem_map.mpr ⟨b.toNat, List.mem_range.mpr b.toNat_lt, ?_⟩
  exact UInt8.ofNat_toNat

private def byteListsOfLength : Nat → List (List UInt8)
  | 0 => [[]]
  | n + 1 =>
    allBytes.flatMap fun b =>
      (byteListsOfLength n).map fun rest => b :: rest

private theorem mem_byteListsOfLength : ∀ (xs : List UInt8), xs ∈ byteListsOfLength xs.length
  | [] => List.mem_cons_self
  | b :: rest => by
    simp only [List.length_cons, byteListsOfLength, List.mem_flatMap, List.mem_map]
    exact ⟨b, mem_allBytes b, rest, mem_byteListsOfLength rest, rfl⟩

private def byteListsUpTo : Nat → List (List UInt8)
  | 0 => byteListsOfLength 0
  | n + 1 => byteListsUpTo n ++ byteListsOfLength (n + 1)

private theorem mem_byteListsUpTo :
    ∀ (n : Nat) (xs : List UInt8), xs.length ≤ n → xs ∈ byteListsUpTo n
  | 0, xs, h => by
    cases xs with
    | nil => exact List.mem_cons_self
    | cons _ _ => simp at h
  | n + 1, xs, h => by
    unfold byteListsUpTo
    rw [List.mem_append]
    by_cases hEq : xs.length = n + 1
    · right
      rw [← hEq]
      exact mem_byteListsOfLength xs
    · left
      exact mem_byteListsUpTo n xs (by omega)

private def allCsluSnapshots (w : WireInterface) : List (CsluSnapshot w) :=
  (byteListsUpTo (csluMaxPayloadBytes w.iface.maxActions.word.toNat)).filterMap fun bs =>
    match (csluStateFormat w).decode bs with
    | some (snap, []) => some snap
    | _ => none

private theorem mem_allCsluSnapshots (w : WireInterface) (snap : CsluSnapshot w) :
    snap ∈ allCsluSnapshots w := by
  unfold allCsluSnapshots
  refine List.mem_filterMap.mpr ⟨(csluStateFormat w).encode snap, ?_, ?_⟩
  · have hB := (csluStateFormat_boundedExact w).encodedBounded snap
    rw [csluStateFormat_maxBytes_eq w] at hB
    exact mem_byteListsUpTo _ _ hB
  · have hDec := (csluStateFormat_boundedExact w).exact.lawful snap []
    rw [List.append_nil] at hDec
    rw [hDec]

theorem csluSnapshot_finite (w : WireInterface) :
    ∃ L : List (CsluSnapshot w), ∀ snap : CsluSnapshot w, snap ∈ L :=
  ⟨allCsluSnapshots w, mem_allCsluSnapshots w⟩

structure CsluSnapshotWireFactory where
  envelope : WireInterface → ResourceEnvelope
  init : (w : WireInterface) → UInt64 → CsluSnapshot w
  step : (w : WireInterface) → CsluSnapshot w → PolyPercept w.iface →
    PolyAction w.iface × CsluSnapshot w

def csluSnapshotFactory : CsluSnapshotWireFactory where
  envelope := csluWireFactory.envelope
  init := csluSnapshotInit
  step := csluSnapshotStep

def resumeFallbackCsluSnapshot {w : WireInterface} (m : CsluSnapshot w) : CsluSnapshot w :=
  let cm := m.coreMeta
  let sc' : Fin csluStepCountCap :=
    if cm.2.2.1.val = 0 then ⟨1, by decide⟩ else ⟨0, by decide⟩
  { m with coreMeta := (cm.1, (cm.2.1, (sc', cm.2.2.2))) }

theorem resumeFallbackCsluSnapshot_ne {w : WireInterface} (m : CsluSnapshot w) :
    resumeFallbackCsluSnapshot m ≠ m := by
  intro hEq
  have hSc := congrArg (fun s : CsluSnapshot w => s.coreMeta.2.2.1.val) hEq
  unfold resumeFallbackCsluSnapshot at hSc
  dsimp only at hSc
  by_cases h0 : m.coreMeta.2.2.1.val = 0
  · simp only [h0, ↓reduceIte] at hSc
    omega
  · simp only [h0, ↓reduceIte] at hSc
    omega

def csluWireResume (w : WireInterface) (factory : CsluSnapshotWireFactory)
    (m : CsluSnapshot w) : CsluSnapshot w :=
  let bytes := csluEncodeSnapshot w m
  if bytes.length ≤ (factory.envelope w).maxStateBytes.toNat then
    match csluDecodeSnapshot w bytes with
    | .ok restored => restored
    | .error _ => resumeFallbackCsluSnapshot m
  else
    resumeFallbackCsluSnapshot m

theorem csluWireResume_eq (w : WireInterface) (m : CsluSnapshot w) :
    csluWireResume w csluSnapshotFactory m = m := by
  unfold csluWireResume csluSnapshotFactory
  dsimp only
  have hBound := csluEncodeSnapshot_length_le_wireEnvelope w m
  simp only [hBound, ↓reduceIte, csluEnvelope_roundtrip]

def csluObservedUpdates (w : WireInterface) {W : WorldInterface.World}
    (perceptOf : W.Obs × Rat → PolyPercept w.iface)
    (factory : CsluSnapshotWireFactory) (m : CsluSnapshot w) (pair : W.Obs × Rat) :
    List OneStream.Update :=
  let next := (factory.step w m (perceptOf pair)).2
  if m.prev.isSome && next.prev.isNone then
    [.reset]
  else if next.prev.isSome then
    let sc := m.coreMeta.2.2.1.val
    let nsc := next.coreMeta.2.2.1.val
    if sc < csluStepCountCap - 1 then
      List.replicate (nsc - sc) (.learn (.stream 0))
    else if nsc == 6000 then
      [.learn (.stream 0)]
    else
      []
  else
    []

theorem csluObservedUpdates_eq (w : WireInterface) {W : WorldInterface.World}
    (perceptOf : W.Obs × Rat → PolyPercept w.iface)
    (m : CsluSnapshot w) (pair : W.Obs × Rat) :
    csluObservedUpdates w perceptOf csluSnapshotFactory m pair =
      [.learn (.stream 0)] := by
  have hPrevSome := csluSnapshotStep_prev_isSome w m (perceptOf pair)
  have hPrevNone : (csluSnapshotStep w m (perceptOf pair)).2.prev.isNone = false := by
    cases h : (csluSnapshotStep w m (perceptOf pair)).2.prev <;> simp [h] at hPrevSome ⊢
  have hStepC := csluSnapshotStep_stepCount w m (perceptOf pair)
  have hStepVal : (csluSnapshotStep w m (perceptOf pair)).2.coreMeta.2.2.1.val =
      (satStepCount (m.coreMeta.2.2.1.val + 1)).val := by
    rw [hStepC]
  unfold csluObservedUpdates csluSnapshotFactory
  dsimp only
  rw [hPrevNone, hPrevSome, hStepVal]
  simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  have hLt : m.coreMeta.2.2.1.val < csluStepCountCap := m.coreMeta.2.2.1.isLt
  unfold csluStepCountCap at hLt ⊢
  by_cases hSmall : m.coreMeta.2.2.1.val < 326000 - 1
  · have hDiff : (satStepCount (m.coreMeta.2.2.1.val + 1)).val - m.coreMeta.2.2.1.val = 1 := by
      unfold satStepCount csluStepPeriod
      dsimp only
      split <;> omega
    simp only [hSmall, ↓reduceIte, hDiff, List.replicate_one]
  · have hEqMax : m.coreMeta.2.2.1.val = 325999 := by omega
    have hWrap : (satStepCount (m.coreMeta.2.2.1.val + 1)).val = 6000 := by
      rw [hEqMax]
      decide
    simp only [hSmall, ↓reduceIte, hWrap, beq_self_eq_true]

def csluWireWork (w : WireInterface) {W : WorldInterface.World}
    (perceptOf : W.Obs × Rat → PolyPercept w.iface)
    (overflowPenalty : W.Obs × Rat → Nat)
    (factory : CsluSnapshotWireFactory) (m : CsluSnapshot w) (pair : W.Obs × Rat) : Nat :=
  let maxWork := (factory.envelope w).maxStepWorkUnits.toNat
  let ups := csluObservedUpdates w perceptOf factory m pair
  if ups.length ≤ maxWork then csluWireStepUnitWorkBound w else overflowPenalty pair

theorem csluWireWork_eq (w : WireInterface) {W : WorldInterface.World}
    (perceptOf : W.Obs × Rat → PolyPercept w.iface)
    (overflowPenalty : W.Obs × Rat → Nat)
    (m : CsluSnapshot w) (pair : W.Obs × Rat) :
    csluWireWork w perceptOf overflowPenalty csluSnapshotFactory m pair =
      csluWireStepUnitWorkBound w := by
  have hEnvPos : 1 ≤ (csluWireFactory.envelope w).maxStepWorkUnits.toNat := by
    rw [csluWireFactory_envelope_maxStepWorkUnits_eq w]
    unfold csluWireStepUnitWorkBound
    omega
  unfold csluWireWork
  dsimp only
  rw [csluObservedUpdates_eq w perceptOf m pair]
  change (if 1 ≤ (csluWireFactory.envelope w).maxStepWorkUnits.toNat then
    csluWireStepUnitWorkBound w else overflowPenalty pair) = csluWireStepUnitWorkBound w
  simp only [hEnvPos, ↓reduceIte]

def csluOneStreamAgent (w : WireInterface) (seed : UInt64)
    (W : WorldInterface.World) (perceptOf : W.Obs × Rat → PolyPercept w.iface)
    (decodeAct : PolyAction w.iface → W.Act) (factory : CsluSnapshotWireFactory) :
    WorldInterface.Agent W.Obs W.Act where
  Memory := CsluSnapshot w
  initial := factory.init w seed
  act m pair :=
    let out := factory.step w m (perceptOf pair)
    (decodeAct out.1, out.2)

def csluOneStreamView (w : WireInterface) (seed : UInt64)
    (W : WorldInterface.World) (perceptOf : W.Obs × Rat → PolyPercept w.iface)
    (decodeAct : PolyAction w.iface → W.Act) (overflowPenalty : W.Obs × Rat → Nat)
    (factory : CsluSnapshotWireFactory) : OneStream.Learner :=
  OneStream.learner W
    (csluOneStreamAgent w seed W perceptOf decodeAct factory)
    (csluObservedUpdates w perceptOf factory)
    (csluWireWork w perceptOf overflowPenalty factory)
    (csluWireResume w factory)

theorem csluWireFactory_meets_oneStream_for_all (w : WireInterface) (seed : UInt64)
    (W : WorldInterface.World) (perceptOf : W.Obs × Rat → PolyPercept w.iface)
    (decodeAct : PolyAction w.iface → W.Act) (overflowPenalty : W.Obs × Rat → Nat) :
    oneStream.Meets
      (csluOneStreamView w seed W perceptOf decodeAct overflowPenalty csluSnapshotFactory) := by
  refine OneStream.learner_meets W
    (csluOneStreamAgent w seed W perceptOf decodeAct csluSnapshotFactory)
    (csluObservedUpdates w perceptOf csluSnapshotFactory)
    (csluWireWork w perceptOf overflowPenalty csluSnapshotFactory)
    (csluWireResume w csluSnapshotFactory)
    ?_ ?_ ?_ (csluSnapshot_finite w) ?_ ?_ ?_ (csluWireResume_eq w)
  · intro m pair
    change CsluSnapshot w at m
    rw [csluObservedUpdates_eq w perceptOf m pair]
    decide
  · intro m pair d hMem
    change CsluSnapshot w at m
    rw [csluObservedUpdates_eq w perceptOf m pair] at hMem
    exact OneStream.Update.learn.inj (List.mem_singleton.mp hMem)
  · refine ⟨csluWireStepUnitWorkBound w, fun m pair => ?_⟩
    change CsluSnapshot w at m
    rw [csluWireWork_eq w perceptOf overflowPenalty m pair,
      csluObservedUpdates_eq w perceptOf m pair]
    refine ⟨Nat.le_refl _, ?_⟩
    unfold csluWireStepUnitWorkBound
    simp only [List.length_singleton]
    omega
  · exact Or.inl fun m pair => by
      change CsluSnapshot w at m
      rw [csluObservedUpdates_eq w perceptOf m pair]
      exact ⟨.stream 0, List.mem_singleton_self _⟩
  · exact Or.inr fun m pair hMem => by
      change CsluSnapshot w at m
      rw [csluObservedUpdates_eq w perceptOf m pair] at hMem
      exact nomatch List.mem_singleton.mp hMem
  · intro m pair hMem
    change CsluSnapshot w at m
    rw [csluObservedUpdates_eq w perceptOf m pair] at hMem
    exact nomatch List.mem_singleton.mp hMem

theorem csluOneStreamView_stepCosted_within_work (w : WireInterface) (seed : UInt64)
    (W : WorldInterface.World) (perceptOf : W.Obs × Rat → PolyPercept w.iface)
    (decodeAct : PolyAction w.iface → W.Act) (overflowPenalty : W.Obs × Rat → Nat)
    (m : CsluSnapshot w) (pair : W.Obs × Rat) :
    (stepCosted w (m.toState w) (perceptOf pair)).Within (fun _ => 1)
      ((csluOneStreamView w seed W perceptOf decodeAct overflowPenalty
          csluSnapshotFactory).work m pair) := by
  change (stepCosted w (m.toState w) (perceptOf pair)).Within (fun _ => 1)
    (csluWireWork w perceptOf overflowPenalty csluSnapshotFactory m pair)
  rw [csluWireWork_eq w perceptOf overflowPenalty m pair]
  exact csluStepCosted_wire_linear w (m.toState w) (perceptOf pair) (m.toState_wellFormed w).cfgEq

theorem csluOneStreamView_step_bisimulates_raw (w : WireInterface) (seed : UInt64)
    (W : WorldInterface.World) (perceptOf : W.Obs × Rat → PolyPercept w.iface)
    (decodeAct : PolyAction w.iface → W.Act) (overflowPenalty : W.Obs × Rat → Nat)
    (m : CsluSnapshot w) (s : WireState w) (pair : W.Obs × Rat)
    (hEq : CsluStateEquiv w (m.toState w) s) :
    let out := (csluOneStreamView w seed W perceptOf decodeAct overflowPenalty
      csluSnapshotFactory).act m pair
    let rawOut := csluWireFactory.step w s (perceptOf pair)
    out.1 = decodeAct rawOut.1 ∧ CsluStateEquiv w (out.2.toState w) rawOut.2 := by
  have hStep := csluSnapshotStep_equiv w m s (perceptOf pair) hEq
  exact ⟨congrArg decodeAct hStep.1, hStep.2⟩

def csluStdOneStreamView (factory : CsluSnapshotWireFactory) : OneStream.Learner :=
  csluOneStreamView
    AcornVerif.R2A2CapContracts.r2a2CapOneStreamWireInterface 0
    AcornVerif.R2A2CapContracts.r2a2CapOneStreamWorld
    AcornVerif.R2A2CapContracts.r2a2CapOneStreamPerceptOf id (fun pair => pair.1) factory

theorem csluStdOneStreamView_meets :
    oneStream.Meets (csluStdOneStreamView csluSnapshotFactory) :=
  csluWireFactory_meets_oneStream_for_all
    AcornVerif.R2A2CapContracts.r2a2CapOneStreamWireInterface 0
    AcornVerif.R2A2CapContracts.r2a2CapOneStreamWorld
    AcornVerif.R2A2CapContracts.r2a2CapOneStreamPerceptOf id (fun pair => pair.1)

def badEnvelopeCsluFactory : CsluSnapshotWireFactory where
  envelope _ := ⟨0, 0⟩
  init := csluSnapshotInit
  step := csluSnapshotStep

def resettingCsluFactory : CsluSnapshotWireFactory where
  envelope := csluWireFactory.envelope
  init := csluSnapshotInit
  step w m p :=
    if m.prev.isSome then (p.available.firstLegal, csluSnapshotInit w 0)
    else csluSnapshotStep w m p

def learnsOnceCsluFactory : CsluSnapshotWireFactory where
  envelope := csluWireFactory.envelope
  init := csluSnapshotInit
  step w m p :=
    if m.prev.isSome then (p.available.firstLegal, m)
    else csluSnapshotStep w m p

def doubleLearningCsluFactory : CsluSnapshotWireFactory where
  envelope := csluWireFactory.envelope
  init := csluSnapshotInit
  step w m p :=
    let out := csluSnapshotStep w m p
    if m.prev.isSome then
      let cm := out.2.coreMeta
      (out.1, { out.2 with coreMeta := (cm.1, (cm.2.1, (satStepCount (m.coreMeta.2.2.1.val + 2), cm.2.2.2))) })
    else out

def zeroWorkEnvelopeCsluFactory : CsluSnapshotWireFactory where
  envelope w := ⟨(csluWireFactory.envelope w).maxStateBytes, 0⟩
  init := csluSnapshotInit
  step := csluSnapshotStep

private theorem csluOneStream_refutes_badEnvelope_aux
    (m0 : CsluSnapshot AcornVerif.R2A2CapContracts.r2a2CapOneStreamWireInterface)
    (hInit : badEnvelopeCsluFactory.init AcornVerif.R2A2CapContracts.r2a2CapOneStreamWireInterface 0 = m0) :
    ¬ oneStream.Meets (csluStdOneStreamView badEnvelopeCsluFactory) := by
  intro hMeets
  have hResume := (oneStream_meets.mp hMeets).2.2.2.2.2.2.2
  have hStop : (csluStdOneStreamView badEnvelopeCsluFactory).Stops stopAtOnce 0
      AcornVerif.R2A2CapContracts.r2a2CapOneStreamWorld.start m0 := by
    refine ⟨?_, rfl⟩
    rw [← hInit]
    exact .start
  have hEq := hResume stopAtOnce 0 AcornVerif.R2A2CapContracts.r2a2CapOneStreamWorld.start m0 hStop
  have hPos := csluEncodeSnapshot_length_pos AcornVerif.R2A2CapContracts.r2a2CapOneStreamWireInterface m0
  have hNotLe : ¬ (csluEncodeSnapshot AcornVerif.R2A2CapContracts.r2a2CapOneStreamWireInterface m0).length ≤ 0 := by omega
  change csluWireResume AcornVerif.R2A2CapContracts.r2a2CapOneStreamWireInterface badEnvelopeCsluFactory m0 = m0 at hEq
  unfold csluWireResume badEnvelopeCsluFactory at hEq
  dsimp only at hEq
  change (if (csluEncodeSnapshot AcornVerif.R2A2CapContracts.r2a2CapOneStreamWireInterface m0).length ≤ 0 then _ else _) = m0 at hEq
  simp only [hNotLe, ↓reduceIte] at hEq
  exact resumeFallbackCsluSnapshot_ne m0 hEq

theorem csluOneStream_refutes_badEnvelope :
    ¬ oneStream.Meets (csluStdOneStreamView badEnvelopeCsluFactory) :=
  csluOneStream_refutes_badEnvelope_aux
    (csluSnapshotInit AcornVerif.R2A2CapContracts.r2a2CapOneStreamWireInterface 0) rfl

private theorem cslu_step1_reaches_of_agree_step0 (factory : CsluSnapshotWireFactory)
    (m0 : CsluSnapshot AcornVerif.R2A2CapContracts.r2a2CapOneStreamWireInterface)
    (out0 : PolyAction AcornVerif.R2A2CapContracts.r2a2CapOneStreamPolyInterface ×
      CsluSnapshot AcornVerif.R2A2CapContracts.r2a2CapOneStreamWireInterface)
    (hInit : factory.init AcornVerif.R2A2CapContracts.r2a2CapOneStreamWireInterface 0 = m0)
    (hStep0 : factory.step AcornVerif.R2A2CapContracts.r2a2CapOneStreamWireInterface m0
      (AcornVerif.R2A2CapContracts.r2a2CapOneStreamPerceptOf
        (AcornVerif.R2A2CapContracts.r2a2CapOneStreamWorld.observe
          AcornVerif.R2A2CapContracts.r2a2CapOneStreamWorld.start,
        AcornVerif.R2A2CapContracts.r2a2CapOneStreamWorld.reward
          AcornVerif.R2A2CapContracts.r2a2CapOneStreamWorld.start)) = out0) :
    (csluStdOneStreamView factory).Takes neverStop 1
      (AcornVerif.R2A2CapContracts.r2a2CapOneStreamWorld.step
        AcornVerif.R2A2CapContracts.r2a2CapOneStreamWorld.start out0.1) out0.2 := by
  have hReach0 : (csluStdOneStreamView factory).Reaches neverStop 0
      AcornVerif.R2A2CapContracts.r2a2CapOneStreamWorld.start m0 := by
    rw [← hInit]
    exact .start
  have hNext := System.Reaches.next hReach0 (show (csluStdOneStreamView factory).goesOn
    AcornVerif.R2A2CapContracts.r2a2CapOneStreamWorld.start m0 (neverStop 0) = true from rfl)
  change (csluStdOneStreamView factory).Reaches neverStop 1
    (AcornVerif.R2A2CapContracts.r2a2CapOneStreamWorld.step
      AcornVerif.R2A2CapContracts.r2a2CapOneStreamWorld.start
      (factory.step AcornVerif.R2A2CapContracts.r2a2CapOneStreamWireInterface m0
        (AcornVerif.R2A2CapContracts.r2a2CapOneStreamPerceptOf
          (AcornVerif.R2A2CapContracts.r2a2CapOneStreamWorld.observe
            AcornVerif.R2A2CapContracts.r2a2CapOneStreamWorld.start,
          AcornVerif.R2A2CapContracts.r2a2CapOneStreamWorld.reward
            AcornVerif.R2A2CapContracts.r2a2CapOneStreamWorld.start))).1)
    (factory.step AcornVerif.R2A2CapContracts.r2a2CapOneStreamWireInterface m0
      (AcornVerif.R2A2CapContracts.r2a2CapOneStreamPerceptOf
        (AcornVerif.R2A2CapContracts.r2a2CapOneStreamWorld.observe
          AcornVerif.R2A2CapContracts.r2a2CapOneStreamWorld.start,
        AcornVerif.R2A2CapContracts.r2a2CapOneStreamWorld.reward
          AcornVerif.R2A2CapContracts.r2a2CapOneStreamWorld.start))).2 at hNext
  rw [hStep0] at hNext
  exact ⟨hNext, rfl⟩

private theorem csluOneStream_refutes_resetting_aux
    (m0 : CsluSnapshot AcornVerif.R2A2CapContracts.r2a2CapOneStreamWireInterface)
    (out0 : PolyAction AcornVerif.R2A2CapContracts.r2a2CapOneStreamPolyInterface ×
      CsluSnapshot AcornVerif.R2A2CapContracts.r2a2CapOneStreamWireInterface)
    (hInit : resettingCsluFactory.init AcornVerif.R2A2CapContracts.r2a2CapOneStreamWireInterface 0 = m0)
    (hM0None : m0.prev = none)
    (hOut0 : csluSnapshotStep AcornVerif.R2A2CapContracts.r2a2CapOneStreamWireInterface m0
      (AcornVerif.R2A2CapContracts.r2a2CapOneStreamPerceptOf
        (AcornVerif.R2A2CapContracts.r2a2CapOneStreamWorld.observe
          AcornVerif.R2A2CapContracts.r2a2CapOneStreamWorld.start,
        AcornVerif.R2A2CapContracts.r2a2CapOneStreamWorld.reward
          AcornVerif.R2A2CapContracts.r2a2CapOneStreamWorld.start)) = out0)
    (hM1Some : out0.2.prev.isSome = true) :
    ¬ oneStream.Meets (csluStdOneStreamView resettingCsluFactory) := by
  intro hMeets
  have hNoReset := (oneStream_meets.mp hMeets).2.2.2.2.2.1
  have hStep0 : resettingCsluFactory.step AcornVerif.R2A2CapContracts.r2a2CapOneStreamWireInterface m0
      (AcornVerif.R2A2CapContracts.r2a2CapOneStreamPerceptOf
        (AcornVerif.R2A2CapContracts.r2a2CapOneStreamWorld.observe
          AcornVerif.R2A2CapContracts.r2a2CapOneStreamWorld.start,
        AcornVerif.R2A2CapContracts.r2a2CapOneStreamWorld.reward
          AcornVerif.R2A2CapContracts.r2a2CapOneStreamWorld.start)) = out0 := by
    unfold resettingCsluFactory
    dsimp only
    rw [hM0None]
    exact hOut0
  have hTakes1 := cslu_step1_reaches_of_agree_step0 resettingCsluFactory m0 out0 hInit hStep0
  have hNotMem := hNoReset neverStop 1
    (AcornVerif.R2A2CapContracts.r2a2CapOneStreamWorld.step
      AcornVerif.R2A2CapContracts.r2a2CapOneStreamWorld.start out0.1) out0.2 hTakes1
  apply hNotMem
  change OneStream.Update.reset ∈
    csluObservedUpdates AcornVerif.R2A2CapContracts.r2a2CapOneStreamWireInterface
      AcornVerif.R2A2CapContracts.r2a2CapOneStreamPerceptOf
      resettingCsluFactory out0.2 _
  unfold csluObservedUpdates resettingCsluFactory
  dsimp only
  simp only [hM1Some, ↓reduceIte, csluSnapshotInit_prev_none, Option.isNone_none, Bool.and_self]
  exact List.mem_singleton_self _

theorem csluOneStream_refutes_resetting :
    ¬ oneStream.Meets (csluStdOneStreamView resettingCsluFactory) :=
  csluOneStream_refutes_resetting_aux
    (csluSnapshotInit AcornVerif.R2A2CapContracts.r2a2CapOneStreamWireInterface 0)
    (csluSnapshotStep AcornVerif.R2A2CapContracts.r2a2CapOneStreamWireInterface
      (csluSnapshotInit AcornVerif.R2A2CapContracts.r2a2CapOneStreamWireInterface 0)
      (AcornVerif.R2A2CapContracts.r2a2CapOneStreamPerceptOf
        (AcornVerif.R2A2CapContracts.r2a2CapOneStreamWorld.observe
          AcornVerif.R2A2CapContracts.r2a2CapOneStreamWorld.start,
        AcornVerif.R2A2CapContracts.r2a2CapOneStreamWorld.reward
          AcornVerif.R2A2CapContracts.r2a2CapOneStreamWorld.start)))
    rfl (csluSnapshotInit_prev_none _ _) rfl (csluSnapshotStep_prev_isSome _ _ _)

private theorem csluOneStream_refutes_learnsOnce_aux
    (m0 : CsluSnapshot AcornVerif.R2A2CapContracts.r2a2CapOneStreamWireInterface)
    (out0 : PolyAction AcornVerif.R2A2CapContracts.r2a2CapOneStreamPolyInterface ×
      CsluSnapshot AcornVerif.R2A2CapContracts.r2a2CapOneStreamWireInterface)
    (hInit : learnsOnceCsluFactory.init AcornVerif.R2A2CapContracts.r2a2CapOneStreamWireInterface 0 = m0)
    (hM0None : m0.prev = none)
    (hOut0 : csluSnapshotStep AcornVerif.R2A2CapContracts.r2a2CapOneStreamWireInterface m0
      (AcornVerif.R2A2CapContracts.r2a2CapOneStreamPerceptOf
        (AcornVerif.R2A2CapContracts.r2a2CapOneStreamWorld.observe
          AcornVerif.R2A2CapContracts.r2a2CapOneStreamWorld.start,
        AcornVerif.R2A2CapContracts.r2a2CapOneStreamWorld.reward
          AcornVerif.R2A2CapContracts.r2a2CapOneStreamWorld.start)) = out0)
    (hM1Some : out0.2.prev.isSome = true)
    (hM1Step : out0.2.coreMeta.2.2.1.val = 1) :
    ¬ oneStream.Meets (csluStdOneStreamView learnsOnceCsluFactory) := by
  intro hMeets
  have hEvery := (oneStream_meets.mp hMeets).2.2.2.1
  have hStep0Eq : learnsOnceCsluFactory.step AcornVerif.R2A2CapContracts.r2a2CapOneStreamWireInterface m0
      (AcornVerif.R2A2CapContracts.r2a2CapOneStreamPerceptOf
        (AcornVerif.R2A2CapContracts.r2a2CapOneStreamWorld.observe
          AcornVerif.R2A2CapContracts.r2a2CapOneStreamWorld.start,
        AcornVerif.R2A2CapContracts.r2a2CapOneStreamWorld.reward
          AcornVerif.R2A2CapContracts.r2a2CapOneStreamWorld.start)) =
      csluSnapshotStep AcornVerif.R2A2CapContracts.r2a2CapOneStreamWireInterface m0
        (AcornVerif.R2A2CapContracts.r2a2CapOneStreamPerceptOf
          (AcornVerif.R2A2CapContracts.r2a2CapOneStreamWorld.observe
            AcornVerif.R2A2CapContracts.r2a2CapOneStreamWorld.start,
          AcornVerif.R2A2CapContracts.r2a2CapOneStreamWorld.reward
            AcornVerif.R2A2CapContracts.r2a2CapOneStreamWorld.start)) := by
    unfold learnsOnceCsluFactory
    dsimp only
    rw [hM0None]
    rfl
  have hStep0 := hStep0Eq.trans hOut0
  have hTakes0 : (csluStdOneStreamView learnsOnceCsluFactory).Takes neverStop 0
      AcornVerif.R2A2CapContracts.r2a2CapOneStreamWorld.start m0 := by
    rw [← hInit]
    exact takes_first rfl
  have hLearns0 : OneStream.Update.learn (.stream 0) ∈
      (csluStdOneStreamView learnsOnceCsluFactory).stepUpdates
        AcornVerif.R2A2CapContracts.r2a2CapOneStreamWorld.start m0 (neverStop 0) := by
    change OneStream.Update.learn (.stream 0) ∈
      csluObservedUpdates AcornVerif.R2A2CapContracts.r2a2CapOneStreamWireInterface
        AcornVerif.R2A2CapContracts.r2a2CapOneStreamPerceptOf
        learnsOnceCsluFactory m0
        (AcornVerif.R2A2CapContracts.r2a2CapOneStreamWorld.observe
          AcornVerif.R2A2CapContracts.r2a2CapOneStreamWorld.start,
        AcornVerif.R2A2CapContracts.r2a2CapOneStreamWorld.reward
          AcornVerif.R2A2CapContracts.r2a2CapOneStreamWorld.start)
    unfold csluObservedUpdates
    dsimp only
    rw [hStep0Eq]
    have hEq := csluObservedUpdates_eq AcornVerif.R2A2CapContracts.r2a2CapOneStreamWireInterface
      AcornVerif.R2A2CapContracts.r2a2CapOneStreamPerceptOf m0
      (AcornVerif.R2A2CapContracts.r2a2CapOneStreamWorld.observe
        AcornVerif.R2A2CapContracts.r2a2CapOneStreamWorld.start,
      AcornVerif.R2A2CapContracts.r2a2CapOneStreamWorld.reward
        AcornVerif.R2A2CapContracts.r2a2CapOneStreamWorld.start)
    unfold csluObservedUpdates csluSnapshotFactory at hEq
    dsimp only at hEq
    rw [hEq]
    exact List.mem_singleton_self _
  have hTakes1 := cslu_step1_reaches_of_agree_step0 learnsOnceCsluFactory m0 out0 hInit hStep0
  obtain ⟨d, hd⟩ := hEvery
    ⟨neverStop, 0, AcornVerif.R2A2CapContracts.r2a2CapOneStreamWorld.start, m0, .stream 0, hTakes0, hLearns0⟩
    neverStop 1
    (AcornVerif.R2A2CapContracts.r2a2CapOneStreamWorld.step
      AcornVerif.R2A2CapContracts.r2a2CapOneStreamWorld.start out0.1) out0.2 hTakes1
  change OneStream.Update.learn d ∈
    csluObservedUpdates AcornVerif.R2A2CapContracts.r2a2CapOneStreamWireInterface
      AcornVerif.R2A2CapContracts.r2a2CapOneStreamPerceptOf
      learnsOnceCsluFactory out0.2 _ at hd
  have hM1None : out0.2.prev.isNone = false := by
    cases h : out0.2.prev <;> simp [h] at hM1Some ⊢
  unfold csluObservedUpdates learnsOnceCsluFactory csluStepCountCap at hd
  dsimp only at hd
  simp only [hM1Some, hM1None, hM1Step, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
    Nat.sub_self, List.replicate_zero] at hd
  exact nomatch hd

theorem csluOneStream_refutes_learnsOnce :
    ¬ oneStream.Meets (csluStdOneStreamView learnsOnceCsluFactory) := by
  refine csluOneStream_refutes_learnsOnce_aux
    (csluSnapshotInit AcornVerif.R2A2CapContracts.r2a2CapOneStreamWireInterface 0)
    (csluSnapshotStep AcornVerif.R2A2CapContracts.r2a2CapOneStreamWireInterface
      (csluSnapshotInit AcornVerif.R2A2CapContracts.r2a2CapOneStreamWireInterface 0)
      (AcornVerif.R2A2CapContracts.r2a2CapOneStreamPerceptOf
        (AcornVerif.R2A2CapContracts.r2a2CapOneStreamWorld.observe
          AcornVerif.R2A2CapContracts.r2a2CapOneStreamWorld.start,
        AcornVerif.R2A2CapContracts.r2a2CapOneStreamWorld.reward
          AcornVerif.R2A2CapContracts.r2a2CapOneStreamWorld.start)))
    rfl (csluSnapshotInit_prev_none _ _) rfl (csluSnapshotStep_prev_isSome _ _ _) ?_
  rw [csluSnapshotStep_stepCount, csluSnapshotInit_stepCount]
  rfl

private theorem csluOneStream_refutes_doubleLearning_aux
    (m0 : CsluSnapshot AcornVerif.R2A2CapContracts.r2a2CapOneStreamWireInterface)
    (out0 : PolyAction AcornVerif.R2A2CapContracts.r2a2CapOneStreamPolyInterface ×
      CsluSnapshot AcornVerif.R2A2CapContracts.r2a2CapOneStreamWireInterface)
    (hInit : doubleLearningCsluFactory.init AcornVerif.R2A2CapContracts.r2a2CapOneStreamWireInterface 0 = m0)
    (hM0None : m0.prev = none)
    (hOut0 : csluSnapshotStep AcornVerif.R2A2CapContracts.r2a2CapOneStreamWireInterface m0
      (AcornVerif.R2A2CapContracts.r2a2CapOneStreamPerceptOf
        (AcornVerif.R2A2CapContracts.r2a2CapOneStreamWorld.observe
          AcornVerif.R2A2CapContracts.r2a2CapOneStreamWorld.start,
        AcornVerif.R2A2CapContracts.r2a2CapOneStreamWorld.reward
          AcornVerif.R2A2CapContracts.r2a2CapOneStreamWorld.start)) = out0)
    (hM1Some : out0.2.prev.isSome = true)
    (hM1Step : out0.2.coreMeta.2.2.1.val = 1) :
    ¬ oneStream.Meets (csluStdOneStreamView doubleLearningCsluFactory) := by
  intro hMeets
  have hOnce := (oneStream_meets.mp hMeets).1
  have hStep0 : doubleLearningCsluFactory.step AcornVerif.R2A2CapContracts.r2a2CapOneStreamWireInterface m0
      (AcornVerif.R2A2CapContracts.r2a2CapOneStreamPerceptOf
        (AcornVerif.R2A2CapContracts.r2a2CapOneStreamWorld.observe
          AcornVerif.R2A2CapContracts.r2a2CapOneStreamWorld.start,
        AcornVerif.R2A2CapContracts.r2a2CapOneStreamWorld.reward
          AcornVerif.R2A2CapContracts.r2a2CapOneStreamWorld.start)) = out0 := by
    unfold doubleLearningCsluFactory
    dsimp only
    rw [hM0None]
    exact hOut0
  have hTakes1 := cslu_step1_reaches_of_agree_step0 doubleLearningCsluFactory m0 out0 hInit hStep0
  have hLc := (hOnce neverStop 1
    (AcornVerif.R2A2CapContracts.r2a2CapOneStreamWorld.step
      AcornVerif.R2A2CapContracts.r2a2CapOneStreamWorld.start out0.1) out0.2 hTakes1).1
  change learnCount
    (csluObservedUpdates AcornVerif.R2A2CapContracts.r2a2CapOneStreamWireInterface
      AcornVerif.R2A2CapContracts.r2a2CapOneStreamPerceptOf
      doubleLearningCsluFactory out0.2
      (AcornVerif.R2A2CapContracts.r2a2CapOneStreamWorld.observe
        (AcornVerif.R2A2CapContracts.r2a2CapOneStreamWorld.step
          AcornVerif.R2A2CapContracts.r2a2CapOneStreamWorld.start out0.1),
      AcornVerif.R2A2CapContracts.r2a2CapOneStreamWorld.reward
        (AcornVerif.R2A2CapContracts.r2a2CapOneStreamWorld.step
          AcornVerif.R2A2CapContracts.r2a2CapOneStreamWorld.start out0.1))) ≤ 1
    at hLc
  have hNextSome := csluSnapshotStep_prev_isSome AcornVerif.R2A2CapContracts.r2a2CapOneStreamWireInterface out0.2
    (AcornVerif.R2A2CapContracts.r2a2CapOneStreamPerceptOf
      (AcornVerif.R2A2CapContracts.r2a2CapOneStreamWorld.observe
        (AcornVerif.R2A2CapContracts.r2a2CapOneStreamWorld.step
          AcornVerif.R2A2CapContracts.r2a2CapOneStreamWorld.start out0.1),
      AcornVerif.R2A2CapContracts.r2a2CapOneStreamWorld.reward
        (AcornVerif.R2A2CapContracts.r2a2CapOneStreamWorld.step
          AcornVerif.R2A2CapContracts.r2a2CapOneStreamWorld.start out0.1)))
  have hNextNone : (csluSnapshotStep AcornVerif.R2A2CapContracts.r2a2CapOneStreamWireInterface out0.2
      (AcornVerif.R2A2CapContracts.r2a2CapOneStreamPerceptOf
        (AcornVerif.R2A2CapContracts.r2a2CapOneStreamWorld.observe
          (AcornVerif.R2A2CapContracts.r2a2CapOneStreamWorld.step
            AcornVerif.R2A2CapContracts.r2a2CapOneStreamWorld.start out0.1),
        AcornVerif.R2A2CapContracts.r2a2CapOneStreamWorld.reward
          (AcornVerif.R2A2CapContracts.r2a2CapOneStreamWorld.step
            AcornVerif.R2A2CapContracts.r2a2CapOneStreamWorld.start out0.1)))).2.prev.isNone = false := by
    cases h : (csluSnapshotStep AcornVerif.R2A2CapContracts.r2a2CapOneStreamWireInterface out0.2 _).2.prev <;>
      simp [h] at hNextSome ⊢
  unfold csluObservedUpdates doubleLearningCsluFactory csluStepCountCap at hLc
  dsimp only at hLc
  simp only [hM1Some, ↓reduceIte, hNextNone, hNextSome, Bool.and_false, Bool.false_eq_true,
    hM1Step] at hLc
  have hLt : 1 < 326000 - 1 := by decide
  have hEval : learnCount (List.replicate ((satStepCount (1 + 2)).val - 1) (OneStream.Update.learn (.stream 0))) = 2 := by
    decide
  simp only [hLt, ↓reduceIte] at hLc
  rw [hEval] at hLc
  omega

theorem csluOneStream_refutes_doubleLearning :
    ¬ oneStream.Meets (csluStdOneStreamView doubleLearningCsluFactory) := by
  refine csluOneStream_refutes_doubleLearning_aux
    (csluSnapshotInit AcornVerif.R2A2CapContracts.r2a2CapOneStreamWireInterface 0)
    (csluSnapshotStep AcornVerif.R2A2CapContracts.r2a2CapOneStreamWireInterface
      (csluSnapshotInit AcornVerif.R2A2CapContracts.r2a2CapOneStreamWireInterface 0)
      (AcornVerif.R2A2CapContracts.r2a2CapOneStreamPerceptOf
        (AcornVerif.R2A2CapContracts.r2a2CapOneStreamWorld.observe
          AcornVerif.R2A2CapContracts.r2a2CapOneStreamWorld.start,
        AcornVerif.R2A2CapContracts.r2a2CapOneStreamWorld.reward
          AcornVerif.R2A2CapContracts.r2a2CapOneStreamWorld.start)))
    rfl (csluSnapshotInit_prev_none _ _) rfl (csluSnapshotStep_prev_isSome _ _ _) ?_
  rw [csluSnapshotStep_stepCount, csluSnapshotInit_stepCount]
  rfl

private theorem cslu_zeroWork_reaches_ge :
    ∀ t : Nat, ∃ (s : Nat) (m : CsluSnapshot AcornVerif.R2A2CapContracts.r2a2CapOneStreamWireInterface),
      t ≤ s ∧
      (csluStdOneStreamView zeroWorkEnvelopeCsluFactory).Takes neverStop t s m
  | 0 => ⟨0, csluSnapshotInit AcornVerif.R2A2CapContracts.r2a2CapOneStreamWireInterface 0,
      Nat.le_refl 0, takes_first rfl⟩
  | t + 1 => by
    obtain ⟨s, m, hGe, hTake⟩ := cslu_zeroWork_reaches_ge t
    have hNext := System.Reaches.next hTake.1 hTake.2
    refine ⟨AcornVerif.R2A2CapContracts.r2a2CapOneStreamWorld.step s
      ((csluStdOneStreamView zeroWorkEnvelopeCsluFactory).answer s m (neverStop t)).1,
      ((csluStdOneStreamView zeroWorkEnvelopeCsluFactory).answer s m (neverStop t)).2,
      ?_, ⟨hNext, rfl⟩⟩
    unfold AcornVerif.R2A2CapContracts.r2a2CapOneStreamWorld
    dsimp only
    omega

private theorem zeroWorkEnvelopeCsluFactory_maxStep (w : WireInterface) :
    (zeroWorkEnvelopeCsluFactory.envelope w).maxStepWorkUnits = 0 := rfl

private theorem csluObservedUpdates_zeroWork_eq (w : WireInterface) {W : WorldInterface.World}
    (perceptOf : W.Obs × Rat → PolyPercept w.iface)
    (m : CsluSnapshot w) (pair : W.Obs × Rat) :
    csluObservedUpdates w perceptOf zeroWorkEnvelopeCsluFactory m pair =
      csluObservedUpdates w perceptOf csluSnapshotFactory m pair := by
  unfold csluObservedUpdates zeroWorkEnvelopeCsluFactory csluSnapshotFactory
  rfl

theorem csluOneStream_refutes_zeroWorkEnvelope :
    ¬ oneStream.Meets (csluStdOneStreamView zeroWorkEnvelopeCsluFactory) := by
  intro hMeets
  obtain ⟨B, hB⟩ := (oneStream_meets.mp hMeets).2.1
  obtain ⟨s, m, hGe, hTake⟩ := cslu_zeroWork_reaches_ge (B + 1)
  have hWork := (hB neverStop (B + 1) s m hTake).1
  change csluWireWork AcornVerif.R2A2CapContracts.r2a2CapOneStreamWireInterface
    AcornVerif.R2A2CapContracts.r2a2CapOneStreamPerceptOf
    (fun pair => pair.1) zeroWorkEnvelopeCsluFactory m
    (s, AcornVerif.R2A2CapContracts.r2a2CapOneStreamWorld.reward s) ≤ B
    at hWork
  have hUps : csluObservedUpdates AcornVerif.R2A2CapContracts.r2a2CapOneStreamWireInterface
      AcornVerif.R2A2CapContracts.r2a2CapOneStreamPerceptOf
      zeroWorkEnvelopeCsluFactory m
      (s, AcornVerif.R2A2CapContracts.r2a2CapOneStreamWorld.reward s) = [.learn (.stream 0)] := by
    rw [csluObservedUpdates_zeroWork_eq]
    exact csluObservedUpdates_eq AcornVerif.R2A2CapContracts.r2a2CapOneStreamWireInterface
      AcornVerif.R2A2CapContracts.r2a2CapOneStreamPerceptOf m _
  unfold csluWireWork at hWork
  dsimp only at hWork
  rw [hUps, zeroWorkEnvelopeCsluFactory_maxStep] at hWork
  have hZero : ¬ ([Update.learn (Datum.stream 0)].length ≤ (0 : UInt64).toNat) := by decide
  simp only [hZero, ↓reduceIte] at hWork
  omega

end AcornVerif.CsluContracts
