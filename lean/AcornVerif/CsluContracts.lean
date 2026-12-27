module

public import AcornVerif.CsluEquiv
public import AcornVerif.CsluWork
public import AcornVerif.R2A2CapContracts
import AcornContractsVerif.CurrentRounding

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
    (rest : List UInt8)
    (hBig : csluMaxPayloadBytes w.iface.maxActions.word.toNat < payloadLen.toNat) :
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
    (csluSchemaTag :: Acorn.R2A2Cap.r2a2CapSchemaTag ::
      Acorn.V2.Agent.allActiveSchemaTags).Nodup := by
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
  have hSigNone :
      Acorn.R2A2Cap.nonnegFinite32Format.decode (binary32Codec.encode badSigma ++ tail) = none :=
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
      (pref.flatMap Acorn.R2A2Cap.nonnegFinite32Format.encode ++
        binary32Codec.encode bad ++ tail) = none :=
  AcornVerif.R2A2CapContracts.nonnegFinite32Format_vector_rejects_negative csluMemUnits pref
    hLt bad hNeg tail

theorem csluRecUnitScaleVector_rejects_negZero (pref : List Acorn.R2A2Cap.NonnegFinite32)
    (hLt : pref.length < csluMemUnits) (tail : List UInt8) :
    (Acorn.R2A2Cap.nonnegFinite32Format.vector csluMemUnits).decode
      (pref.flatMap Acorn.R2A2Cap.nonnegFinite32Format.encode ++
        binary32Codec.encode ⟨0x80000000⟩ ++ tail) = none :=
  AcornVerif.R2A2CapContracts.nonnegFinite32Format_vector_rejects_negZero csluMemUnits pref hLt tail

theorem csluRecSlotScaleVector_rejects_negative (pref : List Acorn.R2A2Cap.NonnegFinite32)
    (hLt : pref.length < csluMemSlots) (bad : Binary32) (hNeg : bad.Negative) (tail : List UInt8) :
    (Acorn.R2A2Cap.nonnegFinite32Format.vector csluMemSlots).decode
      (pref.flatMap Acorn.R2A2Cap.nonnegFinite32Format.encode ++
        binary32Codec.encode bad ++ tail) = none :=
  AcornVerif.R2A2CapContracts.nonnegFinite32Format_vector_rejects_negative csluMemSlots pref
    hLt bad hNeg tail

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
      (out.1, { out.2 with
        coreMeta := (cm.1, (cm.2.1, (satStepCount (m.coreMeta.2.2.1.val + 2), cm.2.2.2))) })
    else out

def zeroWorkEnvelopeCsluFactory : CsluSnapshotWireFactory where
  envelope w := ⟨(csluWireFactory.envelope w).maxStateBytes, 0⟩
  init := csluSnapshotInit
  step := csluSnapshotStep

private theorem csluOneStream_refutes_badEnvelope_aux
    (m0 : CsluSnapshot AcornVerif.R2A2CapContracts.r2a2CapOneStreamWireInterface)
    (hInit : badEnvelopeCsluFactory.init
      AcornVerif.R2A2CapContracts.r2a2CapOneStreamWireInterface 0 = m0) :
    ¬ oneStream.Meets (csluStdOneStreamView badEnvelopeCsluFactory) := by
  intro hMeets
  have hResume := (oneStream_meets.mp hMeets).2.2.2.2.2.2.2
  have hStop : (csluStdOneStreamView badEnvelopeCsluFactory).Stops stopAtOnce 0
      AcornVerif.R2A2CapContracts.r2a2CapOneStreamWorld.start m0 := by
    refine ⟨?_, rfl⟩
    rw [← hInit]
    exact .start
  have hEq := hResume stopAtOnce 0 AcornVerif.R2A2CapContracts.r2a2CapOneStreamWorld.start m0 hStop
  have hPos := csluEncodeSnapshot_length_pos
    AcornVerif.R2A2CapContracts.r2a2CapOneStreamWireInterface m0
  have hNotLe : ¬ (csluEncodeSnapshot
      AcornVerif.R2A2CapContracts.r2a2CapOneStreamWireInterface m0).length ≤ 0 := by omega
  change csluWireResume AcornVerif.R2A2CapContracts.r2a2CapOneStreamWireInterface
    badEnvelopeCsluFactory m0 = m0 at hEq
  unfold csluWireResume badEnvelopeCsluFactory at hEq
  dsimp only at hEq
  change (if (csluEncodeSnapshot
      AcornVerif.R2A2CapContracts.r2a2CapOneStreamWireInterface m0).length ≤ 0
    then _ else _) = m0 at hEq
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
    (hInit : resettingCsluFactory.init
      AcornVerif.R2A2CapContracts.r2a2CapOneStreamWireInterface 0 = m0)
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
  have hStep0 : resettingCsluFactory.step
      AcornVerif.R2A2CapContracts.r2a2CapOneStreamWireInterface m0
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
    (hInit : learnsOnceCsluFactory.init
      AcornVerif.R2A2CapContracts.r2a2CapOneStreamWireInterface 0 = m0)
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
  have hStep0Eq : learnsOnceCsluFactory.step
      AcornVerif.R2A2CapContracts.r2a2CapOneStreamWireInterface m0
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
    ⟨neverStop, 0, AcornVerif.R2A2CapContracts.r2a2CapOneStreamWorld.start,
      m0, .stream 0, hTakes0, hLearns0⟩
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
    (hInit : doubleLearningCsluFactory.init
      AcornVerif.R2A2CapContracts.r2a2CapOneStreamWireInterface 0 = m0)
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
  have hStep0 : doubleLearningCsluFactory.step
      AcornVerif.R2A2CapContracts.r2a2CapOneStreamWireInterface m0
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
  have hNextSome := csluSnapshotStep_prev_isSome
    AcornVerif.R2A2CapContracts.r2a2CapOneStreamWireInterface out0.2
    (AcornVerif.R2A2CapContracts.r2a2CapOneStreamPerceptOf
      (AcornVerif.R2A2CapContracts.r2a2CapOneStreamWorld.observe
        (AcornVerif.R2A2CapContracts.r2a2CapOneStreamWorld.step
          AcornVerif.R2A2CapContracts.r2a2CapOneStreamWorld.start out0.1),
      AcornVerif.R2A2CapContracts.r2a2CapOneStreamWorld.reward
        (AcornVerif.R2A2CapContracts.r2a2CapOneStreamWorld.step
          AcornVerif.R2A2CapContracts.r2a2CapOneStreamWorld.start out0.1)))
  have hNextNone : (csluSnapshotStep
      AcornVerif.R2A2CapContracts.r2a2CapOneStreamWireInterface out0.2
      (AcornVerif.R2A2CapContracts.r2a2CapOneStreamPerceptOf
        (AcornVerif.R2A2CapContracts.r2a2CapOneStreamWorld.observe
          (AcornVerif.R2A2CapContracts.r2a2CapOneStreamWorld.step
            AcornVerif.R2A2CapContracts.r2a2CapOneStreamWorld.start out0.1),
        AcornVerif.R2A2CapContracts.r2a2CapOneStreamWorld.reward
          (AcornVerif.R2A2CapContracts.r2a2CapOneStreamWorld.step
            AcornVerif.R2A2CapContracts.r2a2CapOneStreamWorld.start
              out0.1)))).2.prev.isNone = false := by
    cases h : (csluSnapshotStep
        AcornVerif.R2A2CapContracts.r2a2CapOneStreamWireInterface out0.2 _).2.prev <;>
      simp [h] at hNextSome ⊢
  unfold csluObservedUpdates doubleLearningCsluFactory csluStepCountCap at hLc
  dsimp only at hLc
  simp only [hM1Some, ↓reduceIte, hNextNone, hNextSome, Bool.and_false, Bool.false_eq_true,
    hM1Step] at hLc
  have hLt : 1 < 326000 - 1 := by decide
  have hEval : learnCount
      (List.replicate ((satStepCount (1 + 2)).val - 1) (OneStream.Update.learn (.stream 0))) =
      2 := by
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
    ∀ t : Nat,
      ∃ (s : Nat) (m : CsluSnapshot AcornVerif.R2A2CapContracts.r2a2CapOneStreamWireInterface),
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

def gtTieBucketHalfBetter (scale64 : Binary64) (a b : Binary32 × Nat) : Prop :=
  gtTieBucketHalf b.1 scale64 < gtTieBucketHalf a.1 scale64 ∨
    (gtTieBucketHalf b.1 scale64 = gtTieBucketHalf a.1 scale64 ∧ a.2 < b.2)

theorem topKBeats_nonempty_iff (obsDim : Nat) (isVar : Bool) (curIdx cIdx : Nat)
    (curVal cVal : Binary32)
    (hNonEmpty : (if isVar then decide (obsDim ≤ curIdx) else curVal.less .zero) = false) :
    topKBeats obsDim isVar curIdx curVal cIdx cVal = true ↔
      gtTieBucketHalfBetter defaultBankTieScale64 (cVal, cIdx) (curVal, curIdx) := by
  unfold topKBeats gtTieBucketHalfBetter
  dsimp only
  rw [hNonEmpty]
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]

theorem gtTieBucketHalf_strictTotalPreorder (scale64 : Binary64) :
    (∀ x, gtTieBucketHalf x scale64 ≤ gtTieBucketHalf x scale64) ∧
    (∀ x y z, gtTieBucketHalf x scale64 ≤ gtTieBucketHalf y scale64 →
      gtTieBucketHalf y scale64 ≤ gtTieBucketHalf z scale64 →
      gtTieBucketHalf x scale64 ≤ gtTieBucketHalf z scale64) ∧
    (∀ x y, gtTieBucketHalf x scale64 ≤ gtTieBucketHalf y scale64 ∨
      gtTieBucketHalf y scale64 ≤ gtTieBucketHalf x scale64) ∧
    (∀ a, ¬ gtTieBucketHalfBetter scale64 a a) ∧
    (∀ a b, gtTieBucketHalfBetter scale64 a b → ¬ gtTieBucketHalfBetter scale64 b a) ∧
    (∀ a b c, gtTieBucketHalfBetter scale64 a b → gtTieBucketHalfBetter scale64 b c →
      gtTieBucketHalfBetter scale64 a c) ∧
    (∀ a b, a.2 ≠ b.2 → gtTieBucketHalfBetter scale64 a b ∨ gtTieBucketHalfBetter scale64 b a) := by
  refine ⟨fun x => Int.le_refl _, fun x y z h1 h2 => Int.le_trans h1 h2,
    fun x y => Int.le_total _ _, ?_, ?_, ?_, ?_⟩
  · intro a h
    unfold gtTieBucketHalfBetter at h
    omega
  · intro a b h1 h2
    unfold gtTieBucketHalfBetter at h1 h2
    omega
  · intro a b c h1 h2
    unfold gtTieBucketHalfBetter at h1 h2 ⊢
    omega
  · intro a b hNe
    unfold gtTieBucketHalfBetter
    omega

theorem gtTieBucketHalf_centering_witnesses :
    gtTieBucketHalf Binary32.zero defaultBankTieScale64 = 0 ∧
    gtTieBucketHalf ⟨0x3f000000⟩ defaultBankTieScale64 = 100 ∧
    gtTieBucketHalf Binary32.one defaultBankTieScale64 = 200 ∧
    gtTieBucketHalf ⟨0x40000000⟩ defaultBankTieScale64 = 400 ∧
    gtTieBucketHalf ⟨0x40400000⟩ defaultBankTieScale64 = 600 ∧
    gtTieBucketHalf ⟨0x3f7fffff⟩ defaultBankTieScale64 = 200 ∧
    gtTieBucketHalf ⟨0x3f800001⟩ defaultBankTieScale64 = 200 ∧
    gtTieBucket ⟨0x3f7fffff⟩ defaultBankTieScale64 = 199 ∧
    gtTieBucket Binary32.one defaultBankTieScale64 = 200 := by
  decide

private theorem binary64_div_self_eq_one64 (x : Binary64) (hFin : x.Finite)
    (hPos : 0 < AcornVerif.CurrentArithmetic.numerical64 x) :
    x.div x = PortableTrig.one64 := by
  have hOneFin : PortableTrig.one64.Finite := by decide
  have hOneVal : AcornVerif.CurrentArithmetic.numerical64 PortableTrig.one64 = 1 := by
    change (1 : ℚ) * ((2 ^ 52 : Nat) : ℚ) * (2 : ℚ) ^ (-52 : Int) = 1
    rw [one_mul, Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast, ← zpow_add₀ two_ne_zero]
    exact zpow_zero 2
  have hNe : AcornVerif.CurrentArithmetic.numerical64 x ≠ 0 := ne_of_gt hPos
  have hBound : |AcornVerif.CurrentArithmetic.numerical64 x /
      AcornVerif.CurrentArithmetic.numerical64 x| ≤ 65536 := by
    rw [div_self hNe, abs_one]
    exact (by decide : (1 : ℚ) ≤ 65536)
  have hDivFin : (x.div x).Finite :=
    (AcornVerif.CurrentDivision.binary64_div_finite_error x x hFin hFin hNe hBound).1
  have hRound :=
    AcornVerif.CurrentRounding.binary64_div_roundNearestEven x x hFin hFin hNe hDivFin
  have hNeR : (AcornVerif.CurrentArithmetic.numerical64 x : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hNe
  rw [div_self hNeR] at hRound
  have hOneExact :
      AcornVerif.CurrentRounding.roundNearestEven Float.Model.Format.binary64 (1 : ℝ) = 1 := by
    have h := AcornVerif.CurrentRounding.roundNearestEven_exact64 PortableTrig.one64 hOneFin
    rwa [hOneVal, Rat.cast_one] at h
  rw [hOneExact] at hRound
  have hDivVal : AcornVerif.CurrentArithmetic.numerical64 (x.div x) =
      AcornVerif.CurrentArithmetic.numerical64 PortableTrig.one64 := by
    rw [hOneVal]
    exact (Rat.cast_inj (α := ℝ)).mp (by rwa [Rat.cast_one])
  have hKeyLe1 : (x.div x).key ≤ PortableTrig.one64.key :=
    (AcornVerif.CurrentOrder.numerical64_order (x.div x) PortableTrig.one64 hDivFin hOneFin).mp
      (le_of_eq hDivVal)
  have hKeyLe2 : PortableTrig.one64.key ≤ (x.div x).key :=
    (AcornVerif.CurrentOrder.numerical64_order PortableTrig.one64 (x.div x) hOneFin hDivFin).mp
      (le_of_eq hDivVal.symm)
  have hKeyEq : (x.div x).key = PortableTrig.one64.key := Int.le_antisymm hKeyLe1 hKeyLe2
  have hOneKey : PortableTrig.one64.key = (0x3ff0000000000000 : Nat) := by decide
  rw [hOneKey] at hKeyEq
  unfold Binary64.key at hKeyEq
  have hNonNeg : ((x.div x).bits &&& 0x8000000000000000 != 0) = false := by
    cases hb : ((x.div x).bits &&& 0x8000000000000000 != 0)
    · rfl
    · rw [hb, ite_eq_left rfl] at hKeyEq
      omega
  rw [hNonNeg, ite_eq_right Bool.false_ne_true] at hKeyEq
  have hMagEq : (x.div x).magnitude = 0x3ff0000000000000 := Int.ofNat.inj hKeyEq
  have hSign0 : ((x.div x).bits &&& 0x8000000000000000) = 0 := by
    simpa [bne_iff_ne] using hNonNeg
  have hBitsEq : (x.div x).bits = 0x3ff0000000000000 := by
    have hAnd : ((x.div x).bits &&& 0x7fffffffffffffff).toNat = 0x3ff0000000000000 := hMagEq
    have hHi : ((x.div x).bits &&& 0x8000000000000000).toNat = 0 := congrArg UInt64.toNat hSign0
    apply UInt64.eq_of_toBitVec_eq
    apply BitVec.eq_of_toNat_eq
    have hLt := (x.div x).bits.toNat_lt
    have hMod : (x.div x).bits.toNat % 2 ^ 63 = 0x3ff0000000000000 := by
      have h1 := Nat.and_two_pow_sub_one_eq_mod (x.div x).bits.toNat 63
      change (x.div x).bits.toNat &&& (2 ^ 63 - 1) = 0x3ff0000000000000 at hAnd
      omega
    have hDiv : (x.div x).bits.toNat / 2 ^ 63 = 0 := by
      have hq : ((x.div x).bits.toNat &&& 2 ^ 63) / 2 ^ 63 = (x.div x).bits.toNat / 2 ^ 63 := by
        rw [Nat.and_div_two_pow, Nat.div_self (Nat.two_pow_pos 63), Nat.and_one_is_mod,
          Nat.mod_eq_of_lt (by omega)]
      change (x.div x).bits.toNat &&& 2 ^ 63 = 0 at hHi
      rw [hHi, Nat.zero_div] at hq
      exact hq.symm
    change (x.div x).bits.toNat = 0x3ff0000000000000
    omega
  exact congrArg Binary64.mk hBitsEq

theorem sLin_argmax_eq_one (obsDim actCount j : Nat) (wLin : Array Binary32)
    (hEq : getB64 (computeMaxLinCosted obsDim actCount wLin).val.1 j =
      (computeMaxLinCosted obsDim actCount wLin).val.2)
    (hFin : (computeMaxLinCosted obsDim actCount wLin).val.2.Finite)
    (hPos : PortableTrig.zero64.less
      (computeMaxLinCosted obsDim actCount wLin).val.2 = true) :
    (getB64 (computeMaxLinCosted obsDim actCount wLin).val.1 j).div
      (computeMaxLinCosted obsDim actCount wLin).val.2 = PortableTrig.one64 := by
  have hZeroFin : PortableTrig.zero64.Finite := by decide
  have hZeroVal : AcornVerif.CurrentArithmetic.numerical64 PortableTrig.zero64 = 0 := by decide
  have hPosQ : 0 < AcornVerif.CurrentArithmetic.numerical64
      (computeMaxLinCosted obsDim actCount wLin).val.2 := by
    rw [AcornVerif.CurrentOrder.numerical64_less _ _ hZeroFin hFin, hZeroVal,
      decide_eq_true_iff] at hPos
    exact hPos
  rw [hEq]
  exact binary64_div_self_eq_one64 _ hFin hPosQ

private theorem binary64_less_posInf64_of_finite (x : Binary64) (hx : x.Finite) :
    x.less PortableTrig.posInf64 = true := by
  have hxNaN : x.isNaN = false := by
    change decide (0x7ff0000000000000 < x.magnitude) = false
    change x.magnitude < 0x7ff0000000000000 at hx
    simp only [decide_eq_false_iff_not]
    omega
  have hInfNaN : PortableTrig.posInf64.isNaN = false := by decide
  have hInfKey : PortableTrig.posInf64.key = (0x7ff0000000000000 : Int) := by decide
  rw [Binary64.less_eq_key, hxNaN, hInfNaN, Bool.not_false, Bool.true_and, Bool.true_and, hInfKey,
    decide_eq_true_iff]
  unfold Binary64.key
  change x.magnitude < 0x7ff0000000000000 at hx
  split <;> omega

private theorem binary64_posInf64_less_false (x : Binary64)
    (hx : x.Finite ∨ x = PortableTrig.posInf64) :
    PortableTrig.posInf64.less x = false := by
  rcases hx with hFin | rfl
  · have hxNaN : x.isNaN = false := by
      change decide (0x7ff0000000000000 < x.magnitude) = false
      change x.magnitude < 0x7ff0000000000000 at hFin
      simp only [decide_eq_false_iff_not]
      omega
    have hInfNaN : PortableTrig.posInf64.isNaN = false := by decide
    have hInfKey : PortableTrig.posInf64.key = (0x7ff0000000000000 : Int) := by decide
    rw [Binary64.less_eq_key, hInfNaN, hxNaN, Bool.not_false, Bool.true_and, Bool.true_and, hInfKey,
      decide_eq_false_iff_not]
    unfold Binary64.key
    change x.magnitude < 0x7ff0000000000000 at hFin
    split <;> omega
  · decide

private theorem binary64_widen_abs_admit_nonneg (x : Binary32) :
    (Conversion.widen (R2A2Cap.abs32 (R2A2Cap.admit32 x))).Finite ∧
      0 ≤ AcornVerif.CurrentArithmetic.numerical64
        (Conversion.widen (R2A2Cap.abs32 (R2A2Cap.admit32 x))) := by
  have hAdmit : (R2A2Cap.admit32 x).Finite := by
    unfold R2A2Cap.admit32 R2A2Cap.admitWord32
    by_cases h : R2A2Cap.isFiniteBits32 x.bits = true
    · rw [ite_eq_left h]
      have hmag : x.magnitude = x.bits.toNat % 2 ^ 31 := by
        change (x.bits &&& 0x7fffffff).toNat = x.bits.toNat % 2 ^ 31
        rw [UInt32.toNat_and]
        exact Nat.and_two_pow_sub_one_eq_mod _ 31
      have hexp : ((x.bits >>> 23) &&& 0xff).toNat = (x.bits.toNat / 2 ^ 23) % 256 := by
        rw [UInt32.toNat_and, UInt32.toNat_shiftRight]
        change (x.bits.toNat >>> (23 % 32)) &&& 255 = (x.bits.toNat / 2 ^ 23) % 256
        rw [Nat.shiftRight_eq_div_pow]
        exact Nat.and_two_pow_sub_one_eq_mod _ 8
      unfold R2A2Cap.isFiniteBits32 at h
      rw [bne_iff_ne, ne_eq, ← UInt32.toNat_inj, hexp] at h
      unfold Binary32.Finite
      rw [hmag]
      change (x.bits.toNat / 2 ^ 23) % 256 ≠ 255 at h
      omega
    · rw [ite_eq_right h]
      decide
  have hMag : (R2A2Cap.abs32 (R2A2Cap.admit32 x)).magnitude = (R2A2Cap.admit32 x).magnitude := by
    change (((R2A2Cap.admit32 x).bits &&& 0x7fffffff) &&& 0x7fffffff).toNat =
      ((R2A2Cap.admit32 x).bits &&& 0x7fffffff).toNat
    simp only [UInt32.and_assoc, show (0x7fffffff : UInt32) &&& 0x7fffffff = 0x7fffffff from rfl]
  have hAbsFin : (R2A2Cap.abs32 (R2A2Cap.admit32 x)).Finite := by
    unfold Binary32.Finite
    rw [hMag]
    exact hAdmit
  have hWFin : (Conversion.widen (R2A2Cap.abs32 (R2A2Cap.admit32 x))).Finite :=
    Conversion.widen_finite _ hAbsFin
  have hAbsBits : (R2A2Cap.abs32 (R2A2Cap.admit32 x)).bits.toNat < 2 ^ 31 := by
    change ((R2A2Cap.admit32 x).bits &&& 0x7fffffff).toNat < 2 ^ 31
    rw [UInt32.toNat_and]
    exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  have hWSign : (Conversion.widen (R2A2Cap.abs32 (R2A2Cap.admit32 x))).bits.toNat / 2 ^ 63 = 0 := by
    rw [Conversion.widen_sign _ hAbsFin]
    omega
  have hWBit :
      (Conversion.widen (R2A2Cap.abs32 (R2A2Cap.admit32 x))).bits &&& 0x8000000000000000 = 0 := by
    apply UInt64.eq_of_toBitVec_eq
    apply BitVec.eq_of_toNat_eq
    change (Conversion.widen (R2A2Cap.abs32 (R2A2Cap.admit32 x))).bits.toNat &&& 2 ^ 63 = 0
    have hLt : (Conversion.widen (R2A2Cap.abs32 (R2A2Cap.admit32 x))).bits.toNat < 2 ^ 63 := by
      omega
    have hq :
        ((Conversion.widen (R2A2Cap.abs32 (R2A2Cap.admit32 x))).bits.toNat &&& 2 ^ 63) / 2 ^ 63 =
          (Conversion.widen (R2A2Cap.abs32 (R2A2Cap.admit32 x))).bits.toNat / 2 ^ 63 := by
      rw [Nat.and_div_two_pow, Nat.div_self (Nat.two_pow_pos 63), Nat.and_one_is_mod,
        Nat.mod_eq_of_lt (by omega)]
    have hMod :
        ((Conversion.widen (R2A2Cap.abs32 (R2A2Cap.admit32 x))).bits.toNat &&& 2 ^ 63) % 2 ^ 63 =
          0 := by
      have hm := Nat.and_two_pow_sub_one_eq_mod
        ((Conversion.widen (R2A2Cap.abs32 (R2A2Cap.admit32 x))).bits.toNat &&& 2 ^ 63) 63
      rw [← hm, Nat.and_assoc, show (2 ^ 63) &&& (2 ^ 63 - 1) = 0 from by decide, Nat.and_zero]
    omega
  have hZeroFin : PortableTrig.zero64.Finite := by decide
  have hZeroVal : AcornVerif.CurrentArithmetic.numerical64 PortableTrig.zero64 = 0 := by decide
  have hZeroKey : PortableTrig.zero64.key = 0 := by decide
  refine ⟨hWFin, ?_⟩
  rw [← hZeroVal, AcornVerif.CurrentOrder.numerical64_order _ _ hZeroFin hWFin, hZeroKey]
  unfold Binary64.key
  rw [hWBit]
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  exact Int.natCast_nonneg _

private theorem binary64_add_nonneg_or_posInf (a b : Binary64)
    (ha : (a.Finite ∧ 0 ≤ AcornVerif.CurrentArithmetic.numerical64 a) ∨
      a = PortableTrig.posInf64)
    (hbFin : b.Finite) (hb0 : 0 ≤ AcornVerif.CurrentArithmetic.numerical64 b) :
    ((a.add b).Finite ∧ 0 ≤ AcornVerif.CurrentArithmetic.numerical64 (a.add b)) ∨
      a.add b = PortableTrig.posInf64 := by
  have hPackInf : Float.Model.UnpackedFloat.packedInfinity Float.Model.Format.binary64 .positive =
      PortableTrig.posInf64.bits.toBitVec := by decide
  rcases ha with ⟨haFin, ha0⟩ | rfl
  · by_cases hFin : (a.add b).Finite
    · refine Or.inl ⟨hFin, ?_⟩
      have hr := AcornVerif.CurrentRounding.binary64_add_roundNearestEven a b haFin hbFin hFin
      have hNonneg : (0 : ℝ) ≤ (AcornVerif.CurrentArithmetic.numerical64 a : ℝ) +
          (AcornVerif.CurrentArithmetic.numerical64 b : ℝ) :=
        add_nonneg (Rat.cast_nonneg.mpr ha0) (Rat.cast_nonneg.mpr hb0)
      have hR := AcornVerif.CurrentRounding.roundNearestEven_nonneg Float.Model.Format.binary64
        hNonneg
      rw [← hr] at hR
      exact (Rat.cast_nonneg (K := ℝ)).mp hR
    · refine Or.inr ?_
      set u := Float.Model.UnpackedFloat.add Float.Model.Format.binary64
        (AcornVerif.CurrentArithmetic.decoded64 a) (AcornVerif.CurrentArithmetic.decoded64 b)
      have haNorm := (AcornVerif.CurrentRounding.canonical64 a haFin).2.1
      have hbNorm := (AcornVerif.CurrentRounding.canonical64 b hbFin).2.1
      have hNorm : AcornVerif.CurrentArithmetic.ModelNormalized Float.Model.Format.binary64 u :=
        AcornVerif.CurrentRounding.model_add_normalized Float.Model.Format.binary64
          _ _ haNorm hbNorm
      have hBits : (a.add b).bits.toBitVec =
          Float.Model.UnpackedFloat.pack Float.Model.Format.binary64 u := by
        change Float.Model.UnpackedFloat.pack Float.Model.Format.binary64
          (Float.Model.UnpackedFloat.add Float.Model.Format.binary64
            (Float.Model.ofBits a.bits).unpack (Float.Model.ofBits b.bits).unpack) = _
        rw [AcornVerif.CurrentArithmetic.model_ofBits64_decoded a haFin,
          AcornVerif.CurrentArithmetic.model_ofBits64_decoded b hbFin]
      have hNotFits : ¬ AcornVerif.CurrentArithmetic.ModelFits Float.Model.Format.binary64 u := by
        intro hFits
        apply hFin
        apply (AcornVerif.CurrentArithmetic.model_decoded64_finite (a.add b)).mp
        change (Float.Model.UnpackedFloat.unpack Float.Model.Format.binary64
          (a.add b).bits.toBitVec).isFinite = true
        rw [hBits]
        exact (AcornVerif.CurrentRounding.model_pack_fits_iff Float.Model.Format.binary64
          u hNorm).mpr hFits
      have hUVal : (AcornVerif.CurrentArithmetic.unpackedValue u : ℝ) =
          AcornVerif.CurrentRounding.roundNearestEven Float.Model.Format.binary64
            ((AcornVerif.CurrentArithmetic.numerical64 a : ℝ) +
              (AcornVerif.CurrentArithmetic.numerical64 b : ℝ)) :=
        AcornVerif.CurrentRounding.unpackedValue_add_roundNearestEven
          Float.Model.Format.binary64 _ _ haNorm hbNorm
      have hU0 : 0 ≤ AcornVerif.CurrentArithmetic.unpackedValue u := by
        have hR := AcornVerif.CurrentRounding.roundNearestEven_nonneg Float.Model.Format.binary64
          (add_nonneg (Rat.cast_nonneg.mpr ha0) (Rat.cast_nonneg.mpr hb0))
        rw [← hUVal] at hR
        exact (Rat.cast_nonneg (K := ℝ)).mp hR
      cases hu : u with
      | notANumber => rw [hu] at hNorm; exact False.elim hNorm
      | infinity _ => rw [hu] at hNorm; exact False.elim hNorm
      | zero _ => rw [hu] at hNotFits; exact False.elim (hNotFits trivial)
      | finite sign mantissa exponent hpos =>
        cases sign with
        | negative =>
          rw [hu] at hU0
          have hNeg : AcornVerif.CurrentArithmetic.unpackedValue
              (.finite .negative mantissa exponent hpos) < 0 := by
            change (-1 : ℚ) * (mantissa : ℚ) * (2 : ℚ) ^ exponent < 0
            have hm : (0 : ℚ) < (mantissa : ℚ) := Nat.cast_pos.mpr hpos
            have he : (0 : ℚ) < (2 : ℚ) ^ exponent := zpow_pos (by norm_num) _
            nlinarith
          exact False.elim (not_lt_of_ge hU0 hNeg)
        | positive =>
          rw [hu] at hNotFits hBits
          change ¬ (exponent + Float.Model.Format.binary64.exponentBias +
            Float.Model.Format.binary64.mantissaBitsWithoutImplicit).toNat + 1 <
              2 ^ Float.Model.Format.binary64.exponentBits at hNotFits
          have hGe : 2 ^ Float.Model.Format.binary64.exponentBits ≤
              (exponent + Float.Model.Format.binary64.exponentBias +
                Float.Model.Format.binary64.mantissaBitsWithoutImplicit).toNat + 1 := by omega
          have hPack : Float.Model.UnpackedFloat.pack Float.Model.Format.binary64
              (.finite .positive mantissa exponent hpos) =
              Float.Model.UnpackedFloat.packedInfinity Float.Model.Format.binary64 .positive := by
            unfold Float.Model.UnpackedFloat.pack
            exact ite_eq_left hGe
          rw [hPack, hPackInf] at hBits
          exact congrArg Binary64.mk (UInt64.eq_of_toBitVec_eq hBits)
  · refine Or.inr ?_
    have hUnpackInf : (Float.Model.ofBits PortableTrig.posInf64.bits).unpack =
        Float.Model.UnpackedFloat.infinity .positive := rfl
    have hFinB : (AcornVerif.CurrentArithmetic.decoded64 b).isFinite = true :=
      (AcornVerif.CurrentArithmetic.model_decoded64_finite b).mpr hbFin
    have hBits : (PortableTrig.posInf64.add b).bits.toBitVec =
        Float.Model.UnpackedFloat.pack Float.Model.Format.binary64
          (Float.Model.UnpackedFloat.add Float.Model.Format.binary64
            (Float.Model.UnpackedFloat.infinity .positive)
            (AcornVerif.CurrentArithmetic.decoded64 b)) := by
      change Float.Model.UnpackedFloat.pack Float.Model.Format.binary64
        (Float.Model.UnpackedFloat.add Float.Model.Format.binary64
          (Float.Model.ofBits PortableTrig.posInf64.bits).unpack
          (Float.Model.ofBits b.bits).unpack) = _
      rw [hUnpackInf, AcornVerif.CurrentArithmetic.model_ofBits64_decoded b hbFin]
    cases hdb : AcornVerif.CurrentArithmetic.decoded64 b with
    | notANumber => rw [hdb] at hFinB; cases hFinB
    | infinity _ => rw [hdb] at hFinB; cases hFinB
    | zero sb =>
      rw [hdb] at hBits
      have hAdd : Float.Model.UnpackedFloat.add Float.Model.Format.binary64
          (.infinity .positive) (.zero sb) = .infinity .positive := rfl
      rw [hAdd] at hBits
      change (PortableTrig.posInf64.add b).bits.toBitVec =
        Float.Model.UnpackedFloat.packedInfinity Float.Model.Format.binary64 .positive at hBits
      rw [hPackInf] at hBits
      exact congrArg Binary64.mk (UInt64.eq_of_toBitVec_eq hBits)
    | finite sb mb eb hpb =>
      rw [hdb] at hBits
      have hAdd : Float.Model.UnpackedFloat.add Float.Model.Format.binary64
          (.infinity .positive) (.finite sb mb eb hpb) = .infinity .positive := rfl
      rw [hAdd] at hBits
      change (PortableTrig.posInf64.add b).bits.toBitVec =
        Float.Model.UnpackedFloat.packedInfinity Float.Model.Format.binary64 .positive at hBits
      rw [hPackInf] at hBits
      exact congrArg Binary64.mk (UInt64.eq_of_toBitVec_eq hBits)

theorem computeMaxLinCosted_exists_argmax (obsDim actCount : Nat) (wLin : Array Binary32)
    (hFin : (computeMaxLinCosted obsDim actCount wLin).val.2.Finite)
    (hGtFloor : defaultMaxLinFloor64.less
      (computeMaxLinCosted obsDim actCount wLin).val.2 = true) :
    (computeMaxLinCosted obsDim actCount wLin).val.1.size = obsDim ∧
    (∀ i < obsDim,
      (getB64 (computeMaxLinCosted obsDim actCount wLin).val.1 i).Finite ∧
      (computeMaxLinCosted obsDim actCount wLin).val.2.less
        (getB64 (computeMaxLinCosted obsDim actCount wLin).val.1 i) = false) ∧
    ∃ j < obsDim,
      getB64 (computeMaxLinCosted obsDim actCount wLin).val.1 j =
        (computeMaxLinCosted obsDim actCount wLin).val.2 ∧
      (getB64 (computeMaxLinCosted obsDim actCount wLin).val.1 j).div
        (computeMaxLinCosted obsDim actCount wLin).val.2 = PortableTrig.one64 := by
  have hFloorFin : defaultMaxLinFloor64.Finite := by decide
  have hInfNotFin : ¬ PortableTrig.posInf64.Finite := by decide
  have hInner (j : Nat) :
      let s64 := (R2A2Cap.foldNatCosted actCount PortableTrig.zero64 fun s a =>
        let wi := R2A2Cap.abs32 (R2A2Cap.admit32 (R2A2Cap.getB32 wLin (a * obsDim + j)))
        CostedWith.op .utilUpdate (s.add (Conversion.widen wi))).val
      (s64.Finite ∧ 0 ≤ AcornVerif.CurrentArithmetic.numerical64 s64) ∨
        s64 = PortableTrig.posInf64 := by
    refine foldNatCosted_bounded_apply
      (P := fun _ s => (s.Finite ∧ 0 ≤ AcornVerif.CurrentArithmetic.numerical64 s) ∨
        s = PortableTrig.posInf64)
      (Q := fun s => (s.Finite ∧ 0 ≤ AcornVerif.CurrentArithmetic.numerical64 s) ∨
        s = PortableTrig.posInf64)
      actCount PortableTrig.zero64 _
      (Or.inl ⟨by decide, by decide⟩)
      (fun a s _ hs => by
        rw [CostedWith.op_val]
        have hw := binary64_widen_abs_admit_nonneg (R2A2Cap.getB32 wLin (a * obsDim + j))
        exact binary64_add_nonneg_or_posInf s _ hs hw.1 hw.2)
      (fun _ h => h)
  have hInv :
      let res := (computeMaxLinCosted obsDim actCount wLin).val
      res.1.size = obsDim ∧
        (res.2.Finite ∨ res.2 = PortableTrig.posInf64) ∧
        (res.2 = defaultMaxLinFloor64 ∨ ∃ j < obsDim, getB64 res.1 j = res.2) ∧
        (res.2.Finite → ∀ i < obsDim,
          (getB64 res.1 i).Finite ∧ res.2.less (getB64 res.1 i) = false) := by
    unfold computeMaxLinCosted
    refine foldNatCosted_bounded_apply
      (P := fun k (p : Array Binary64 × Binary64) =>
        p.1.size = k ∧
        (p.2.Finite ∨ p.2 = PortableTrig.posInf64) ∧
        (p.2 = defaultMaxLinFloor64 ∨ ∃ j < k, getB64 p.1 j = p.2) ∧
        (p.2.Finite → ∀ i < k, (getB64 p.1 i).Finite ∧ p.2.less (getB64 p.1 i) = false))
      (Q := fun p =>
        p.1.size = obsDim ∧
        (p.2.Finite ∨ p.2 = PortableTrig.posInf64) ∧
        (p.2 = defaultMaxLinFloor64 ∨ ∃ j < obsDim, getB64 p.1 j = p.2) ∧
        (p.2.Finite → ∀ i < obsDim, (getB64 p.1 i).Finite ∧ p.2.less (getB64 p.1 i) = false))
      obsDim (Array.mkEmpty obsDim, defaultMaxLinFloor64) _
      ⟨rfl, Or.inl hFloorFin, Or.inl rfl, fun _ _ hi => False.elim (Nat.not_lt_zero _ hi)⟩
      (fun k ⟨arr, maxL⟩ _ ⟨hSz, hMaxKind, hMax, hLe⟩ => by
        dsimp only at hSz hMaxKind hMax hLe ⊢
        rw [← CostedWith.bind_eq, CostedWith.bind_val, CostedWith.op_val]
        set s64 := (R2A2Cap.foldNatCosted actCount PortableTrig.zero64 fun s a =>
          let wi := R2A2Cap.abs32 (R2A2Cap.admit32 (R2A2Cap.getB32 wLin (a * obsDim + k)))
          CostedWith.op .utilUpdate (s.add (Conversion.widen wi))).val
        have hsKind : s64.Finite ∨ s64 = PortableTrig.posInf64 :=
          (hInner k).elim (fun h => Or.inl h.1) Or.inr
        refine ⟨by rw [Array.size_push, hSz], ?_, ?_, ?_⟩
        · dsimp only
          split
          · exact hsKind
          · exact hMaxKind
        · dsimp only
          split
          · refine Or.inr ⟨k, Nat.lt_succ_self k, ?_⟩
            unfold getB64
            rw [dite_eq_left (by rw [Array.size_push, hSz]; exact Nat.lt_succ_self k)]
            simp only [← hSz, Array.getElem_push_eq]
          · rcases hMax with hFl | ⟨j, hj, hGet⟩
            · exact Or.inl hFl
            · refine Or.inr ⟨j, Nat.lt_succ_of_lt hj, ?_⟩
              unfold getB64 at hGet ⊢
              have hj1 : j < arr.size := hSz.symm ▸ hj
              rw [dite_eq_left hj1] at hGet
              rw [dite_eq_left (by rw [Array.size_push]; exact Nat.lt_succ_of_lt hj1),
                Array.getElem_push_lt hj1]
              exact hGet
        · intro hmFin i hi
          dsimp only at hmFin ⊢
          have hMaxFin : maxL.Finite := by
            rcases hMaxKind with hF | rfl
            · exact hF
            · rw [binary64_posInf64_less_false s64 hsKind] at hmFin
              exact False.elim (hInfNotFin hmFin)
          have hsFin : s64.Finite := by
            rcases hsKind with hF | hsInf
            · exact hF
            · rw [hsInf, binary64_less_posInf64_of_finite maxL hMaxFin] at hmFin
              exact False.elim (hInfNotFin hmFin)
          by_cases hik : i < k
          · have hi1 : i < arr.size := hSz.symm ▸ hik
            have hGetEq : getB64 (arr.push s64) i = getB64 arr i := by
              unfold getB64
              rw [dite_eq_left (by rw [Array.size_push]; exact Nat.lt_succ_of_lt hi1),
                dite_eq_left hi1, Array.getElem_push_lt hi1]
            rw [hGetEq]
            have ⟨hiFin, hiLe⟩ := hLe hMaxFin i hik
            refine ⟨hiFin, ?_⟩
            by_cases hLt : maxL.less s64 = true
            · rw [ite_eq_left hLt]
              rw [AcornVerif.CurrentOrder.numerical64_less _ _ hMaxFin hiFin,
                decide_eq_false_iff_not] at hiLe
              rw [AcornVerif.CurrentOrder.numerical64_less _ _ hMaxFin hsFin,
                decide_eq_true_iff] at hLt
              rw [AcornVerif.CurrentOrder.numerical64_less _ _ hsFin hiFin,
                decide_eq_false_iff_not]
              exact not_lt_of_ge (le_of_lt (lt_of_le_of_lt (not_lt.mp hiLe) hLt))
            · rw [ite_eq_right hLt]
              exact hiLe
          · have hikEq : i = k := by omega
            subst hikEq
            have hGetEq : getB64 (arr.push s64) i = s64 := by
              unfold getB64
              rw [dite_eq_left (by rw [Array.size_push, hSz]; exact Nat.lt_succ_self i)]
              simp only [← hSz, Array.getElem_push_eq]
            rw [hGetEq]
            refine ⟨hsFin, ?_⟩
            by_cases hLt : maxL.less s64 = true
            · rw [ite_eq_left hLt]
              rw [AcornVerif.CurrentOrder.numerical64_less _ _ hsFin hsFin,
                decide_eq_false_iff_not]
              exact lt_irrefl _
            · rw [ite_eq_right hLt]
              exact Bool.eq_false_iff.mpr hLt)
      (fun _ h => h)
  rcases hInv with ⟨hSz, _, hAtt, hMaxAll⟩
  refine ⟨hSz, hMaxAll hFin, ?_⟩
  rcases hAtt with hFl | ⟨j, hj, hGet⟩
  · exfalso
    rw [hFl] at hGtFloor
    have hSelf : defaultMaxLinFloor64.less defaultMaxLinFloor64 = false := by decide
    rw [hSelf] at hGtFloor
    exact Bool.false_ne_true hGtFloor
  · have hZeroFin : PortableTrig.zero64.Finite := by decide
    have hZeroVal : AcornVerif.CurrentArithmetic.numerical64 PortableTrig.zero64 = 0 := by decide
    have hFloorPos :
        (0 : ℚ) < AcornVerif.CurrentArithmetic.numerical64 defaultMaxLinFloor64 := by
      change (0 : ℚ) < (1 : ℚ) * ((2 ^ 52 + (0x3f847ae147ae147b % 2 ^ 52) : Nat) : ℚ) *
        (2 : ℚ) ^ ((1016 : Int) - 1023 - 52)
      norm_num
    have hMaxGt : AcornVerif.CurrentArithmetic.numerical64 defaultMaxLinFloor64 <
        AcornVerif.CurrentArithmetic.numerical64
          (computeMaxLinCosted obsDim actCount wLin).val.2 := by
      rw [AcornVerif.CurrentOrder.numerical64_less _ _ hFloorFin hFin,
        decide_eq_true_iff] at hGtFloor
      exact hGtFloor
    have hPos64 : PortableTrig.zero64.less
        (computeMaxLinCosted obsDim actCount wLin).val.2 = true := by
      rw [AcornVerif.CurrentOrder.numerical64_less _ _ hZeroFin hFin, hZeroVal, decide_eq_true_iff]
      exact lt_trans hFloorPos hMaxGt
    exact ⟨j, hj, hGet, sLin_argmax_eq_one obsDim actCount j wLin hGet hFin hPos64⟩

end AcornVerif.CsluContracts
