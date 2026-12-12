module

public import AcornAgentV2.State
public import AcornPrimitives.R2A2CapCodec
public import AcornVerif.R2A2CapEquiv
public import AcornVerif.Intent.WorldInterface
public import AcornVerif.Intent.OneStream

@[expose] public section

namespace AcornVerif.R2A2CapContracts

open LeanIntent
open Acorn Acorn.Checkpoint Acorn.Poly Acorn.Wire Acorn.R2A2Cap
open AcornVerif.Intent AcornVerif.Intent.WorldInterface AcornVerif.Intent.OneStream

theorem r2a2CapEnvelope_exact (w : WireInterface) :
    (∀ snap : R2A2CapSnapshot w,
      r2a2CapDecodeSnapshot w (r2a2CapEncodeSnapshot w snap) = .ok snap) ∧
    (∀ (bytes : List UInt8) (snap : R2A2CapSnapshot w),
      r2a2CapDecodeSnapshot w bytes = .ok snap → bytes = r2a2CapEncodeSnapshot w snap) ∧
    (∀ snap : R2A2CapSnapshot w,
      (r2a2CapEncodeSnapshot w snap).length ≤ r2a2CapMaxEnvelopeBytes w) ∧
    (∀ snap : R2A2CapSnapshot w,
      (r2a2CapEncodeSnapshot w snap).length ≤
        (r2a2CapWireFactory.envelope w).maxStateBytes.toNat) :=
  ⟨r2a2CapEnvelope_roundtrip w, r2a2CapEnvelope_canonical w,
    r2a2CapEncodeSnapshot_length_le_maxEnvelopeBytes w,
    r2a2CapEncodeSnapshot_length_le_wireEnvelope w⟩

theorem r2a2CapState_checkpoint_roundtrip_equiv (w : WireInterface) (s : WireState w)
    (hWf : WellFormedState w s) :
    ∃ bytes : List UInt8,
      r2a2CapEncodeState w s = some bytes ∧
      bytes.length ≤ (r2a2CapWireFactory.envelope w).maxStateBytes.toNat ∧
      ∃ s' : WireState w,
        r2a2CapDecodeState w bytes = .ok s' ∧
        WellFormedState w s' ∧
        StateEquiv w s' s := by
  obtain ⟨snap, hOf, hEq⟩ := R2A2CapSnapshot.ofState_wellFormed_some w s hWf
  refine ⟨r2a2CapEncodeSnapshot w snap, ?_, r2a2CapEncodeSnapshot_length_le_wireEnvelope w snap,
    snap.toState w, ?_, snap.toState_wellFormed w, hEq⟩
  · unfold r2a2CapEncodeState
    rw [hOf]
    rfl
  · unfold r2a2CapDecodeState
    rw [r2a2CapEnvelope_roundtrip w snap]
    rfl

theorem r2a2CapEnvelope_rejects_badMagic (w : WireInterface) (magic : UInt64) (rest : List UInt8)
    (hBad : magic ≠ envelopeMagicWord) :
    r2a2CapDecodeSnapshot w (u64Codec.encode magic ++ rest) = .error .invalidMagic :=
  decodeEnvelopeExact_rejects_badMagic (r2a2CapEnvelopeSpec w) (r2a2CapStateFormat w)
    magic rest hBad

theorem r2a2CapEnvelope_rejects_badVersion (w : WireInterface) (version : UInt32)
    (rest : List UInt8) (hBad : version ≠ r2a2CapEnvelopeVersion) :
    r2a2CapDecodeSnapshot w
      (u64Codec.encode envelopeMagicWord ++ u32Codec.encode version ++ rest) =
      .error .unsupportedVersion :=
  decodeEnvelopeExact_rejects_badVersion (r2a2CapEnvelopeSpec w) (r2a2CapStateFormat w)
    version rest hBad

theorem r2a2CapEnvelope_rejects_badSchemaTag (w : WireInterface) (schemaTag : UInt64)
    (rest : List UInt8) (hBad : schemaTag ≠ r2a2CapSchemaTag) :
    r2a2CapDecodeSnapshot w
      (u64Codec.encode envelopeMagicWord ++ u32Codec.encode r2a2CapEnvelopeVersion ++
        u64Codec.encode schemaTag ++ rest) =
      .error .schemaMismatch :=
  decodeEnvelopeExact_rejects_badSchemaTag (r2a2CapEnvelopeSpec w) (r2a2CapStateFormat w)
    schemaTag rest hBad

theorem r2a2CapEnvelope_rejects_legacyFamilyTag (w : WireInterface) (rest : List UInt8) :
    r2a2CapDecodeSnapshot w
      (u64Codec.encode envelopeMagicWord ++ u32Codec.encode r2a2CapEnvelopeVersion ++
        u64Codec.encode r2a2CapFamilyId ++ rest) =
      .error .schemaMismatch :=
  r2a2CapEnvelope_rejects_badSchemaTag w r2a2CapFamilyId rest (by decide)

theorem r2a2CapEnvelope_rejects_oversizedPayload (w : WireInterface) (payloadLen : UInt32)
    (rest : List UInt8) (hBig : r2a2CapMaxPayloadBytes w.iface.maxActions.word.toNat < payloadLen.toNat) :
    r2a2CapDecodeSnapshot w
      (u64Codec.encode envelopeMagicWord ++ u32Codec.encode r2a2CapEnvelopeVersion ++
        u64Codec.encode r2a2CapSchemaTag ++ u32Codec.encode payloadLen ++ rest) =
      .error .payloadTooLarge :=
  decodeEnvelopeExact_rejects_oversizedPayload (r2a2CapEnvelopeSpec w) (r2a2CapStateFormat w)
    payloadLen rest hBig

theorem r2a2CapEnvelope_rejects_truncatedPayload (w : WireInterface) (payloadLen : UInt32)
    (short : List UInt8)
    (hAdmit : payloadLen.toNat ≤ r2a2CapMaxPayloadBytes w.iface.maxActions.word.toNat)
    (hShort : short.length < payloadLen.toNat) :
    r2a2CapDecodeSnapshot w
      (u64Codec.encode envelopeMagicWord ++ u32Codec.encode r2a2CapEnvelopeVersion ++
        u64Codec.encode r2a2CapSchemaTag ++ u32Codec.encode payloadLen ++ short) =
      .error .truncatedPayload :=
  decodeEnvelopeExact_rejects_truncatedPayload (r2a2CapEnvelopeSpec w) (r2a2CapStateFormat w)
    payloadLen short hAdmit hShort

theorem r2a2CapEnvelope_rejects_trailingBytes (w : WireInterface) (snap : R2A2CapSnapshot w)
    (extra : List UInt8) (hNonempty : extra ≠ []) :
    r2a2CapDecodeSnapshot w (r2a2CapEncodeSnapshot w snap ++ extra) = .error .trailingBytes :=
  decodeEnvelopeExact_rejects_trailingBytes (r2a2CapEnvelopeSpec w)
    (r2a2CapStateFormat_boundedExact w)
    (Nat.le_of_eq (r2a2CapStateFormat_maxBytes_eq w)) snap extra hNonempty

theorem r2a2CapEnvelope_rejects_stale_spec (w : WireInterface) (stale : EnvelopeSpec)
    (payloadLen : UInt32) (payload : List UInt8)
    (hDiff : stale.version ≠ r2a2CapEnvelopeVersion ∨ stale.schemaTag ≠ r2a2CapSchemaTag) :
    r2a2CapDecodeSnapshot w
      (envelopeHeaderFormat.encode ⟨stale.version, stale.schemaTag, payloadLen⟩ ++ payload) =
      if stale.version ≠ r2a2CapEnvelopeVersion then .error .unsupportedVersion
      else .error .schemaMismatch :=
  decodeEnvelopeExact_rejects_stale_spec (r2a2CapEnvelopeSpec w) stale (r2a2CapStateFormat w)
    payloadLen payload hDiff

theorem r2a2CapEnvelope_rejects_mutated_prev (w : WireInterface) :
    ∃ (ctx : WireLayout.Ctx) (curPrev : WireLayout),
      prevSnapshotLayout = WireLayout.exact curPrev ∧
      (r2a2CapStateFormat_boundedExact w).layout = WireLayout.exact (ctx.fill curPrev) ∧
      ∀ (altPrev : WireLayout),
        altPrev.hash ≠ curPrev.hash →
        ∀ (rest : List UInt8),
          r2a2CapDecodeSnapshot w
            (u64Codec.encode envelopeMagicWord ++
              u32Codec.encode r2a2CapEnvelopeVersion ++
              u64Codec.encode
                (schemaTagOf r2a2CapFamilyId r2a2CapEnvelopeVersion (ctx.fill altPrev)) ++
              rest) =
            .error .schemaMismatch := by
  rcases r2a2CapStateLayout_has_prev_ctx with ⟨ctx, curPrev, hPrev, _, hFill⟩
  have hLayout : (r2a2CapStateFormat_boundedExact w).layout = WireLayout.exact (ctx.fill curPrev) :=
    (r2a2CapStateFormat_layout_eq w).trans hFill
  have hTag : (r2a2CapEnvelopeSpec w).schemaTag =
      schemaTagOf r2a2CapFamilyId r2a2CapEnvelopeVersion (ctx.fill curPrev) :=
    EnvelopeSpec.schemaTag_eq_of_layout (r2a2CapEnvelopeSpec w) (r2a2CapStateFormat_boundedExact w)
      (ctx.fill curPrev) hLayout (r2a2CapStateFormat_layout_eq w).symm
  refine ⟨ctx, curPrev, hPrev, hLayout, fun altPrev hHashNe rest => ?_⟩
  have hNe : schemaTagOf r2a2CapFamilyId r2a2CapEnvelopeVersion (ctx.fill altPrev) ≠
      (r2a2CapEnvelopeSpec w).schemaTag := by
    rw [hTag]
    exact schemaTagOf_ctx_ne r2a2CapFamilyId r2a2CapEnvelopeVersion ctx altPrev curPrev hHashNe
  exact decodeEnvelopeExact_rejects_badSchemaTag (r2a2CapEnvelopeSpec w) (r2a2CapStateFormat w)
    (schemaTagOf r2a2CapFamilyId r2a2CapEnvelopeVersion (ctx.fill altPrev)) rest hNe

theorem r2a2CapSchemaTag_distinct_from_active_v2_and_family :
    r2a2CapSchemaTag = 0x1b0ae29e650a34d4 ∧
    r2a2CapSchemaTag ≠ r2a2CapFamilyId ∧
    r2a2CapSchemaTag ∉ Acorn.V2.Agent.allActiveSchemaTags ∧
    (r2a2CapSchemaTag :: Acorn.V2.Agent.allActiveSchemaTags).Nodup := by
  refine ⟨rfl, by decide, by decide, by decide⟩

theorem r2a2CapEnvelope_rejects_preOr4SchemaTag (w : WireInterface) (rest : List UInt8) :
    r2a2CapDecodeSnapshot w
      (u64Codec.encode envelopeMagicWord ++ u32Codec.encode r2a2CapEnvelopeVersion ++
        u64Codec.encode 0xc12b68683c7751eb ++ rest) =
      .error .schemaMismatch :=
  r2a2CapEnvelope_rejects_badSchemaTag w 0xc12b68683c7751eb rest (by decide)

theorem r2a2CapEnvelope_rejects_pre605SchemaTag (w : WireInterface) (rest : List UInt8) :
    r2a2CapDecodeSnapshot w
      (u64Codec.encode envelopeMagicWord ++ u32Codec.encode r2a2CapEnvelopeVersion ++
        u64Codec.encode 0xa567645b9b4d61cd ++ rest) =
      .error .schemaMismatch :=
  r2a2CapEnvelope_rejects_badSchemaTag w 0xa567645b9b4d61cd rest (by decide)

theorem r2a2CapEnvelope_rejects_negative_sigmaR (w : WireInterface)
    (rng : Acorn.CompactTrunk.NonZeroXoshiro) (stepCount : Fin r2a2CapMaturityCap)
    (gtAccrual : Acorn.DiagonalRtu.Finite32) (badSigma : Binary32) (hNeg : badSigma.Negative)
    (tail : List UInt8)
    (hLen : (Acorn.CompactTrunk.xoshiroFormat.encode rng ++
        maturityFormat.encode stepCount ++
        Acorn.DiagonalRtu.finite32Format.encode gtAccrual ++
        binary32Codec.encode badSigma ++ tail).length ≤
      r2a2CapMaxPayloadBytes w.iface.maxActions.word.toNat) :
    let payload :=
      Acorn.CompactTrunk.xoshiroFormat.encode rng ++
        maturityFormat.encode stepCount ++
        Acorn.DiagonalRtu.finite32Format.encode gtAccrual ++
        binary32Codec.encode badSigma ++ tail
    r2a2CapDecodeSnapshot w
      (envelopeHeaderFormat.encode
          ⟨r2a2CapEnvelopeVersion, r2a2CapSchemaTag, payload.length.toUInt32⟩ ++ payload) =
      .error .invalidPayload := by
  intro payload
  let env : Envelope (r2a2CapEnvelopeSpec w) := ⟨payload, hLen⟩
  have hEnvDec : decodeEnvelopeBytes (r2a2CapEnvelopeSpec w)
      (envelopeHeaderFormat.encode
          ⟨r2a2CapEnvelopeVersion, r2a2CapSchemaTag, payload.length.toUInt32⟩ ++ payload) =
      .ok (env, []) := by
    rw [decodeEnvelopeBytes_ok_iff]
    simpa only [envelopeFormat, admittedEnvelopeHeaderFormat, Format.filterMap,
      r2a2CapEnvelopeSpec, List.append_nil] using
      (envelopeFormat_exact (r2a2CapEnvelopeSpec w)).lawful env []
  have hXosh := Acorn.CompactTrunk.xoshiroFormat_boundedExact.exact.lawful rng
    (maturityFormat.encode stepCount ++
      (Acorn.DiagonalRtu.finite32Format.encode gtAccrual ++
        (binary32Codec.encode badSigma ++ tail)))
  have hMat : maturityFormat.decode
      (maturityFormat.encode stepCount ++
        (Acorn.DiagonalRtu.finite32Format.encode gtAccrual ++
          (binary32Codec.encode badSigma ++ tail))) =
      some (stepCount,
        Acorn.DiagonalRtu.finite32Format.encode gtAccrual ++
          (binary32Codec.encode badSigma ++ tail)) :=
    (Format.fin_boundedExact 2 r2a2CapMaturityCap (by decide)).exact.lawful stepCount _
  have hGt := Acorn.DiagonalRtu.finite32Format_boundedExact.exact.lawful gtAccrual
    (binary32Codec.encode badSigma ++ tail)
  have hSigNone : nonnegFinite32Format.decode (binary32Codec.encode badSigma ++ tail) = none :=
    nonnegFinite32Format_decode_refuses_negative badSigma tail hNeg
  have hMetaNone : r2a2CapMetaFormat.decode payload = none := by
    have hAssoc : payload =
        Acorn.CompactTrunk.xoshiroFormat.encode rng ++
          (maturityFormat.encode stepCount ++
            (Acorn.DiagonalRtu.finite32Format.encode gtAccrual ++
              (binary32Codec.encode badSigma ++ tail))) := by
      simp only [payload, List.append_assoc]
    rw [hAssoc]
    unfold r2a2CapMetaFormat Format.pair
    dsimp only
    simp only [hXosh, hMat, hGt, hSigNone, bind, Option.bind]
  have hStateNone : (r2a2CapStateFormat w).decode payload = none := by
    unfold r2a2CapStateFormat Format.map Format.filterMap Format.pair
    dsimp only
    rw [hMetaNone]
    rfl
  unfold r2a2CapDecodeSnapshot decodeEnvelopeExact
  rw [hEnvDec]
  simp only [List.isEmpty_nil, ↓reduceIte, decodeEnvelopePayloadExact, env, hStateNone,
    bind, Except.bind]

theorem r2a2CapEnvelope_rejects_negZero_sigmaR (w : WireInterface)
    (rng : Acorn.CompactTrunk.NonZeroXoshiro) (stepCount : Fin r2a2CapMaturityCap)
    (gtAccrual : Acorn.DiagonalRtu.Finite32) (tail : List UInt8)
    (hLen : (Acorn.CompactTrunk.xoshiroFormat.encode rng ++
        maturityFormat.encode stepCount ++
        Acorn.DiagonalRtu.finite32Format.encode gtAccrual ++
        binary32Codec.encode ⟨0x80000000⟩ ++ tail).length ≤
      r2a2CapMaxPayloadBytes w.iface.maxActions.word.toNat) :
    let payload :=
      Acorn.CompactTrunk.xoshiroFormat.encode rng ++
        maturityFormat.encode stepCount ++
        Acorn.DiagonalRtu.finite32Format.encode gtAccrual ++
        binary32Codec.encode ⟨0x80000000⟩ ++ tail
    r2a2CapDecodeSnapshot w
      (envelopeHeaderFormat.encode
          ⟨r2a2CapEnvelopeVersion, r2a2CapSchemaTag, payload.length.toUInt32⟩ ++ payload) =
      .error .invalidPayload :=
  r2a2CapEnvelope_rejects_negative_sigmaR w rng stepCount gtAccrual ⟨0x80000000⟩ (by decide)
    tail hLen

private theorem format_decodeInto_refuses_bad {α : Type} (fmt : Format α)
    (hLaw : fmt.Lawful) (pref : List α) (badBytes tail : List UInt8)
    (hBad : fmt.decode (badBytes ++ tail) = none) :
    ∀ rem rev, fmt.decodeInto (pref.length + (rem + 1))
      (pref.flatMap fmt.encode ++ badBytes ++ tail) rev = none := by
  induction pref with
  | nil =>
    intro rem rev
    simp only [List.length_nil, List.flatMap_nil, List.nil_append,
      Format.decodeInto, hBad, bind, Option.bind]
  | cons hd tl ih =>
    intro rem rev
    have hLen : (hd :: tl).length + (rem + 1) = (tl.length + (rem + 1)) + 1 := by
      simp only [List.length_cons]
      omega
    rw [hLen]
    have hAssoc : (hd :: tl).flatMap fmt.encode ++ badBytes ++ tail =
        fmt.encode hd ++ (tl.flatMap fmt.encode ++ badBytes ++ tail) := by
      simp only [List.flatMap_cons, List.append_assoc]
    rw [hAssoc, Format.decodeInto, hLaw hd _]
    exact ih rem (hd :: rev)

theorem nonnegFinite32Format_vector_rejects_negative (n : Nat) (pref : List NonnegFinite32)
    (hLt : pref.length < n) (bad : Binary32) (hNeg : bad.Negative) (tail : List UInt8) :
    (nonnegFinite32Format.vector n).decode
      (pref.flatMap nonnegFinite32Format.encode ++ binary32Codec.encode bad ++ tail) = none := by
  have hSplit : n = pref.length + ((n - pref.length - 1) + 1) := by omega
  rw [hSplit]
  unfold Format.vector
  dsimp only
  have hNone := format_decodeInto_refuses_bad nonnegFinite32Format
    nonnegFinite32Format_boundedExact.exact.lawful pref (binary32Codec.encode bad) tail
    (nonnegFinite32Format_decode_refuses_negative bad tail hNeg) (n - pref.length - 1) []
  split
  · rfl
  · rename_i hSome
    rw [hNone] at hSome
    contradiction

theorem nonnegFinite32Format_vector_rejects_negZero (n : Nat) (pref : List NonnegFinite32)
    (hLt : pref.length < n) (tail : List UInt8) :
    (nonnegFinite32Format.vector n).decode
      (pref.flatMap nonnegFinite32Format.encode ++
        binary32Codec.encode ⟨0x80000000⟩ ++ tail) = none :=
  nonnegFinite32Format_vector_rejects_negative n pref hLt ⟨0x80000000⟩ (by decide) tail

def runRawTrace (w : WireInterface) :
    WireState w → List (PolyPercept w.iface) → List (PolyAction w.iface) × WireState w
  | s, [] => ([], s)
  | s, p :: ps =>
    let out := r2a2CapWireFactory.step w s p
    let rest := runRawTrace w out.2 ps
    (out.1 :: rest.1, rest.2)

def r2a2CapCheckpointCycle (w : WireInterface) (snap : R2A2CapSnapshot w) : R2A2CapSnapshot w :=
  match r2a2CapDecodeSnapshot w (r2a2CapEncodeSnapshot w snap) with
  | .ok restored => restored
  | .error _ => r2a2CapSnapshotInit w 0

theorem r2a2CapCheckpointCycle_eq (w : WireInterface) (snap : R2A2CapSnapshot w) :
    r2a2CapCheckpointCycle w snap = snap := by
  unfold r2a2CapCheckpointCycle
  rw [r2a2CapEnvelope_roundtrip w snap]

def runCheckpointedTrace (w : WireInterface) :
    R2A2CapSnapshot w → List (PolyPercept w.iface) →
      List (PolyAction w.iface) × R2A2CapSnapshot w
  | snap, [] => ([], r2a2CapCheckpointCycle w snap)
  | snap, p :: ps =>
    let restored := r2a2CapCheckpointCycle w snap
    let out := r2a2CapSnapshotStep w restored p
    let rest := runCheckpointedTrace w out.2 ps
    (out.1 :: rest.1, rest.2)

theorem r2a2Cap_checkpoint_resume_trace_bisim (w : WireInterface)
    (ps : List (PolyPercept w.iface)) :
    ∀ (snap : R2A2CapSnapshot w) (s : WireState w),
      StateEquiv w (snap.toState w) s →
      (runCheckpointedTrace w snap ps).1 = (runRawTrace w s ps).1 ∧
      StateEquiv w ((runCheckpointedTrace w snap ps).2.toState w) (runRawTrace w s ps).2 := by
  induction ps with
  | nil =>
    intro snap s hEq
    unfold runCheckpointedTrace runRawTrace
    rw [r2a2CapCheckpointCycle_eq w snap]
    exact ⟨rfl, hEq⟩
  | cons p ps ih =>
    intro snap s hEq
    unfold runCheckpointedTrace runRawTrace
    dsimp only
    rw [r2a2CapCheckpointCycle_eq w snap]
    have hStep := r2a2CapSnapshotStep_equiv w snap s p hEq
    have hRest := ih (r2a2CapSnapshotStep w snap p).2 (r2a2CapWireFactory.step w s p).2 hStep.2
    exact ⟨by rw [hStep.1, hRest.1], hRest.2⟩

theorem r2a2Cap_checkpoint_resume_trace_eq (w : WireInterface) (seed : UInt64)
    (ps : List (PolyPercept w.iface)) :
    (runCheckpointedTrace w (r2a2CapSnapshotInit w seed) ps).1 =
      (runRawTrace w (r2a2CapWireFactory.init w seed) ps).1 ∧
    StateEquiv w ((runCheckpointedTrace w (r2a2CapSnapshotInit w seed) ps).2.toState w)
      (runRawTrace w (r2a2CapWireFactory.init w seed) ps).2 :=
  r2a2Cap_checkpoint_resume_trace_bisim w ps (r2a2CapSnapshotInit w seed)
    (r2a2CapWireFactory.init w seed) (r2a2CapSnapshotInit_equiv w seed)

theorem r2a2Cap_stepCosted_exact_and_poly (w : WireInterface) (state : WireState w)
    (percept : PolyPercept w.iface) :
    (stepCosted w state percept).val = r2a2CapWireFactory.step w state percept ∧
    (∀ κ : CostsOf R2A2CapSite,
      (stepCosted w state percept).Within κ
        (r2a2CapStepWork κ state.cfg w.iface.maxTokens w.iface.maxScalars
          w.iface.maxActions.word.toNat state.stats.rankUtil.size)) ∧
    (WellFormedState w state →
      (stepCosted w state percept).Within (fun _ => 1) (r2a2CapWireStepUnitWorkBound w)) :=
  ⟨stepCosted_val_eq_factory w state percept,
    fun κ => r2a2CapStepCosted_within w state percept κ,
    fun hWf => r2a2CapStepCosted_wire_linear w state percept hWf⟩

theorem r2a2CapWireFactory_envelope_maxStepWorkUnits_eq (w : WireInterface) :
    (r2a2CapWireFactory.envelope w).maxStepWorkUnits.toNat = r2a2CapWireStepUnitWorkBound w := by
  rw [r2a2CapWireFactory_envelope_eq]
  unfold r2a2CapEnvelope Config.forWire defaultUnitWork r2a2CapWireStepUnitWorkBound
  have h1 : w.iface.maxTokens ≤ Acorn.Wire.maxWireTokens := w.tokensBounded
  have h2 : w.iface.maxScalars ≤ Acorn.Wire.maxWireScalars := w.scalarsBounded
  have h3 : w.iface.maxActions.word.toNat ≤ Acorn.Wire.maxWireActions := w.actionsBounded
  unfold Acorn.Wire.maxWireTokens at h1
  unfold Acorn.Wire.maxWireScalars at h2
  unfold Acorn.Wire.maxWireActions at h3
  have hFits : 2 * (w.iface.maxTokens + w.iface.maxScalars) +
      523 * w.iface.maxActions.word.toNat + 14865 < 2 ^ 64 := by omega
  change (UInt64.ofNat (2 * (w.iface.maxTokens + w.iface.maxScalars) +
      523 * w.iface.maxActions.word.toNat + 14865)).toNat = _
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hFits]
  omega

theorem r2a2CapWireFactory_envelope_stepWork_sound (w : WireInterface) (state : WireState w)
    (percept : PolyPercept w.iface) (hWf : WellFormedState w state) :
    (stepCosted w state percept).Within (fun _ => 1)
      (r2a2CapWireFactory.envelope w).maxStepWorkUnits.toNat := by
  rw [r2a2CapWireFactory_envelope_maxStepWorkUnits_eq w]
  exact r2a2CapStepCosted_wire_linear w state percept hWf

theorem r2a2Cap_wireStepUnitWorkBound_envelope_ratio (w : WireInterface) :
    (r2a2CapWireFactory.envelope w).maxStepWorkUnits.toNat = r2a2CapWireStepUnitWorkBound w ∧
    r2a2CapWireStepUnitWorkBound w ≤
      14 * (r2a2CapWireFactory.envelope w).maxStepWorkUnits.toNat := by
  have hEq := r2a2CapWireFactory_envelope_maxStepWorkUnits_eq w
  exact ⟨hEq, by rw [hEq]; omega⟩

theorem r2a2Cap_runRawTrace_preserves_wellFormed (w : WireInterface)
    (ps : List (PolyPercept w.iface)) :
    ∀ s : WireState w, WellFormedState w s → WellFormedState w (runRawTrace w s ps).2 := by
  induction ps with
  | nil => intro s hWf; exact hWf
  | cons p ps ih =>
    intro s hWf
    unfold runRawTrace
    dsimp only
    rw [r2a2CapWireFactory_step_eq]
    exact ih _ (r2a2CapStep_preserves_wellFormed w s p hWf)

theorem r2a2Cap_reachable_wellFormed_and_linear_work (w : WireInterface) (seed : UInt64)
    (ps : List (PolyPercept w.iface)) (nextP : PolyPercept w.iface) :
    let reached := (runRawTrace w (r2a2CapWireFactory.init w seed) ps).2
    WellFormedState w reached ∧
    (stepCosted w reached nextP).Within (fun _ => 1) (r2a2CapWireStepUnitWorkBound w) := by
  have hWf : WellFormedState w (runRawTrace w (r2a2CapWireFactory.init w seed) ps).2 :=
    r2a2Cap_runRawTrace_preserves_wellFormed w ps (r2a2CapWireFactory.init w seed)
      (r2a2CapWireInit_wellFormed w seed)
  exact ⟨hWf, r2a2CapStepCosted_wire_linear w _ nextP hWf⟩

structure R2A2CapWireObs (iface : PolyInterface) where
  obs : StructuredObs iface.maxTokens iface.maxScalars
  available : ActionMask iface.maxActions
  signals : Vector Binary32 iface.signalCount
  deriving DecidableEq

structure R2A2CapPolyWireWorld (w : WireInterface) where
  State : Type
  start : State
  obs : State → StructuredObs w.iface.maxTokens w.iface.maxScalars
  mask : State → ActionMask w.iface.maxActions
  signals : State → Vector Binary32 w.iface.signalCount
  reward : State → Rat
  encodeReward : Rat → Binary32
  step : State → PolyAction w.iface → State

def R2A2CapPolyWireWorld.observe {w : WireInterface} (W : R2A2CapPolyWireWorld w) (s : W.State) :
    R2A2CapWireObs w.iface :=
  ⟨W.obs s, W.mask s, W.signals s⟩

def R2A2CapPolyWireWorld.perceptOf {w : WireInterface} (W : R2A2CapPolyWireWorld w) (s : W.State) :
    PolyPercept w.iface :=
  ⟨W.obs s, W.mask s, W.encodeReward (W.reward s), W.signals s⟩

def R2A2CapPolyWireWorld.toWorld {w : WireInterface} (W : R2A2CapPolyWireWorld w) :
    WorldInterface.World where
  State := W.State
  Obs := R2A2CapWireObs w.iface
  Act := PolyAction w.iface
  start := W.start
  observe := W.observe
  reward := W.reward
  available s a := PolyAction.Legal (W.mask s) a
  step := W.step

def r2a2CapWorldAgent {AgentState : WireInterface → Type} (w : WireInterface) (seed : UInt64)
    (encodeReward : Rat → Binary32) (factory : PolyWireFactory AgentState) :
    WorldInterface.Agent (R2A2CapWireObs w.iface) (PolyAction w.iface) where
  Memory := AgentState w
  initial := factory.init w seed
  act mem pair :=
    factory.step w mem ⟨pair.1.obs, pair.1.available, encodeReward pair.2, pair.1.signals⟩

def r2a2CapWireWorldSystem {AgentState : WireInterface → Type} (w : WireInterface) (seed : UInt64)
    (W : R2A2CapPolyWireWorld w) (factory : PolyWireFactory AgentState) :
    WorldInterface.System :=
  couple W.toWorld (r2a2CapWorldAgent w seed W.encodeReward factory)

theorem r2a2CapWireWorldSystem_meets {AgentState : WireInterface → Type}
    (w : WireInterface) (seed : UInt64) (W : R2A2CapPolyWireWorld w)
    (factory : PolyWireFactory AgentState)
    (hLegal : ∀ (state : AgentState w) (s : W.State),
      PolyAction.Legal (W.mask s) (factory.step w state (W.perceptOf s)).1) :
    worldInterface.Meets (r2a2CapWireWorldSystem w seed W factory) := by
  refine worldInterface_meets.mpr ⟨fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl,
    fun _ _ s m _ => hLegal m s, fun _ _ s _ _ => (W.mask s).nonempty,
    fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl,
    fun ins t₀ hstop => ⟨t₀, Nat.le_refl _, fun s m h => ?_⟩, ⟨false, rfl⟩⟩
  have hgo : (r2a2CapWireWorldSystem w seed W factory).goesOn s m (ins t₀) = true := h.2
  rw [hstop t₀ (Nat.le_refl _)] at hgo
  exact Bool.noConfusion hgo

theorem r2a2CapWireFactory_meets_worldInterface_for_all (w : WireInterface) (seed : UInt64)
    (W : R2A2CapPolyWireWorld w) :
    worldInterface.Meets (r2a2CapWireWorldSystem w seed W r2a2CapWireFactory) :=
  r2a2CapWireWorldSystem_meets w seed W r2a2CapWireFactory fun state s =>
    r2a2CapWireFactory_legal w state (W.perceptOf s)

private theorem openingHandshake_decodePayloadExact (w : WireInterface) (seed : UInt64) :
    let msg : OpeningMessage := .handshake ⟨currentProtocolVersion, w, seed⟩
    let payload := openingMessageFormat.encode msg
    ¬ maxWirePayloadBytes < payload.length ∧
      decodePayloadExact openingMessageFormat payload = .ok msg := by
  intro msg payload
  have hBound : payload.length ≤ maxWirePayloadBytes :=
    Nat.le_trans (openingMessageFormat_boundedExact.encodedBounded msg)
      (by rw [openingMessageFormat_bounds_maxBytes]; exact openingMessageMaxPayloadBytes_le)
  have hNotGt : ¬ maxWirePayloadBytes < payload.length := Nat.not_lt.mpr hBound
  have hLaw := openingMessageFormat_boundedExact.exact.lawful msg []
  rw [List.append_nil] at hLaw
  refine ⟨hNotGt, ?_⟩
  unfold decodePayloadExact
  simp only [hNotGt, ↓reduceIte]
  dsimp only [payload]
  rw [hLaw]

theorem factory_session_openPayload_ok {AgentState : WireInterface → Type}
    (factory : PolyWireFactory AgentState) (w : WireInterface) (seed : UInt64)
    (hAdmit : factory.admitInterface w = true) :
    Session.openPayload factory
        (openingMessageFormat.encode (.handshake ⟨currentProtocolVersion, w, seed⟩)) =
      .ok (.opened w
        ((agentMessageFormat w).encode
          (.handshakeAck ⟨currentProtocolVersion, factory.agentId, factory.buildId,
            factory.envelope w⟩))
        (.active (factory.init w seed) 0)) := by
  have ⟨hNotGt, hDec⟩ := openingHandshake_decodePayloadExact w seed
  have hTag : (tagHandshake == tagStepPercept) = false := by decide
  unfold Session.openPayload
  simp only [hNotGt, ↓reduceIte]
  have hEnc : openingMessageFormat.encode (.handshake ⟨currentProtocolVersion, w, seed⟩) =
      tagHandshake :: handshakeFormat.encode ⟨currentProtocolVersion, w, seed⟩ := rfl
  rw [hEnc]
  simp only [hTag, Bool.false_eq_true, ↓reduceIte]
  rw [← hEnc, hDec]
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hAdmit, Bool.not_true,
    Session.step, PolyWireFactory.opsFor]

theorem r2a2CapWireFactory_session_openPayload_ok (w : WireInterface) (seed : UInt64) :
    Session.openPayload r2a2CapWireFactory
        (openingMessageFormat.encode (.handshake ⟨currentProtocolVersion, w, seed⟩)) =
      .ok (.opened w
        ((agentMessageFormat w).encode
          (.handshakeAck ⟨currentProtocolVersion, r2a2CapWireFactory.agentId,
            r2a2CapWireFactory.buildId, r2a2CapWireFactory.envelope w⟩))
        (.active (r2a2CapWireFactory.init w seed) 0)) :=
  factory_session_openPayload_ok r2a2CapWireFactory w seed
    (r2a2CapWireFactory_admitInterface_eq w)

theorem r2a2CapWireFactory_session_handshake_ok (w : WireInterface) (seed : UInt64) :
    Session.step (r2a2CapWireFactory.opsFor w) .awaitingHandshake
        (.handshake ⟨currentProtocolVersion, w, seed⟩) =
      .ok (.handshakeAck ⟨currentProtocolVersion, r2a2CapWireFactory.agentId,
          r2a2CapWireFactory.buildId, r2a2CapWireFactory.envelope w⟩,
        .active (r2a2CapWireFactory.init w seed) 0) := by
  simp only [Session.step, PolyWireFactory.opsFor, bne_self_eq_false, Bool.false_eq_true,
    ↓reduceIte]

theorem r2a2CapWireFactory_session_step_matches (w : WireInterface) (seed : UInt64)
    (W : R2A2CapPolyWireWorld w) (state : WireState w) (stepIndex : UInt64) (s : W.State) :
    let ans := (r2a2CapWireWorldSystem w seed W r2a2CapWireFactory).act state
      (W.observe s, W.reward s)
    Session.step (r2a2CapWireFactory.opsFor w) (.active state stepIndex.toNat)
        (.stepPercept ⟨stepIndex, W.perceptOf s⟩) =
      .ok (.stepAction ⟨stepIndex, ans.1⟩, .active ans.2 (stepIndex.toNat + 1)) := by
  have hLegal : (W.mask s).allowed[(r2a2CapWireFactory.step w state
      ⟨W.obs s, W.mask s, W.encodeReward (W.reward s), W.signals s⟩).1] = true :=
    r2a2CapWireFactory_legal w state (W.perceptOf s)
  simp only [Session.step, PolyWireFactory.opsFor, bne_self_eq_false, Bool.false_eq_true,
    ↓reduceIte, r2a2CapWireWorldSystem, couple, r2a2CapWorldAgent, R2A2CapPolyWireWorld.observe,
    R2A2CapPolyWireWorld.perceptOf, hLegal]

theorem r2a2CapWireFactory_session_close_ok (w : WireInterface) (state : WireState w)
    (stepCount : Nat) (reason : CloseReason) :
    Session.step (r2a2CapWireFactory.opsFor w) (.active state stepCount)
        (.close ⟨stepCount.toUInt64, reason⟩) =
      .ok (.close ⟨stepCount.toUInt64, reason⟩, .closed stepCount reason) :=
  rfl

def r2a2CapMaskInterface : PolyInterface :=
  ⟨⟨3, by decide⟩, 1, 0, 0⟩

def r2a2CapMaskWireInterface : WireInterface :=
  ⟨r2a2CapMaskInterface, by decide, by decide, by decide, by decide⟩

def r2a2CapMaskAct0 : PolyAction r2a2CapMaskInterface := ⟨0, by decide⟩
def r2a2CapMaskAct1 : PolyAction r2a2CapMaskInterface := ⟨1, by decide⟩
def r2a2CapMaskAct2 : PolyAction r2a2CapMaskInterface := ⟨2, by decide⟩

inductive R2A2CapMaskWorldState where
  | playing (flag : Bool)
  | locked
  | gameOver
  deriving DecidableEq

def r2a2CapMaskPlaying : ActionMask r2a2CapMaskInterface.maxActions where
  allowed := #v[true, true, false]
  nonempty := ⟨r2a2CapMaskAct0, by decide⟩

def r2a2CapMaskLocked : ActionMask r2a2CapMaskInterface.maxActions where
  allowed := #v[false, true, true]
  nonempty := ⟨r2a2CapMaskAct1, by decide⟩

def r2a2CapMaskGameOver : ActionMask r2a2CapMaskInterface.maxActions where
  allowed := #v[false, false, true]
  nonempty := ⟨r2a2CapMaskAct2, by decide⟩

def r2a2CapMaskObs (s : R2A2CapMaskWorldState) : StructuredObs 1 0 :=
  let tag : UInt64 := match s with
    | .playing _ => 0
    | .locked => 1
    | .gameOver => 2
  { tokens := [⟨0, tag⟩]
    tokensBounded := Nat.le_refl 1
    scalars := #v[]
    scalarMask := #v[] }

def r2a2CapMaskOf : R2A2CapMaskWorldState → ActionMask r2a2CapMaskInterface.maxActions
  | .playing _ => r2a2CapMaskPlaying
  | .locked => r2a2CapMaskLocked
  | .gameOver => r2a2CapMaskGameOver

def r2a2CapMaskReward : R2A2CapMaskWorldState → Rat
  | .playing _ => 0
  | .locked => 1
  | .gameOver => -1

def r2a2CapEncodeTernary (r : Rat) : Binary32 :=
  if r = 1 then Binary32.one
  else if r = -1 then Binary32.one.negate
  else Binary32.zero

def r2a2CapMaskStep (s : R2A2CapMaskWorldState) (a : PolyAction r2a2CapMaskInterface) :
    R2A2CapMaskWorldState :=
  match s with
  | .playing flag =>
    if a.val = 0 then .locked
    else if a.val = 1 then .gameOver
    else .playing (!flag)
  | .locked =>
    if a.val = 1 then .gameOver
    else if a.val = 2 then .playing true
    else .locked
  | .gameOver =>
    if a.val = 2 then .playing false
    else .gameOver

def r2a2CapMaskWireWorld : R2A2CapPolyWireWorld r2a2CapMaskWireInterface where
  State := R2A2CapMaskWorldState
  start := .playing false
  obs := r2a2CapMaskObs
  mask := r2a2CapMaskOf
  signals _ := #v[]
  reward := r2a2CapMaskReward
  encodeReward := r2a2CapEncodeTernary
  step := r2a2CapMaskStep

def r2a2CapWorldView (factory : PolyWireFactory WireState) : WorldInterface.System :=
  r2a2CapWireWorldSystem r2a2CapMaskWireInterface 0 r2a2CapMaskWireWorld factory

theorem r2a2CapWireFactory_meets_worldInterface_maskCycle :
    worldInterface.Meets (r2a2CapWorldView r2a2CapWireFactory) :=
  r2a2CapWireFactory_meets_worldInterface_for_all r2a2CapMaskWireInterface 0 r2a2CapMaskWireWorld

private theorem r2a2CapMaskAct_cases (a : PolyAction r2a2CapMaskInterface) :
    a = r2a2CapMaskAct0 ∨ a = r2a2CapMaskAct1 ∨ a = r2a2CapMaskAct2 := by
  rcases a with ⟨v, hv⟩
  change v < 3 at hv
  have hCases : v = 0 ∨ v = 1 ∨ v = 2 := by omega
  rcases hCases with rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

theorem r2a2CapWireFactory_changesActions_maskCycle :
    ∃ (ins : Nat → (r2a2CapWorldView r2a2CapWireFactory).Input)
      (t₁ t₂ : Nat) (s₁ s₂ : (r2a2CapWorldView r2a2CapWireFactory).State)
      (m₁ m₂ : (r2a2CapWorldView r2a2CapWireFactory).Memory)
      (a : (r2a2CapWorldView r2a2CapWireFactory).Act),
      (r2a2CapWorldView r2a2CapWireFactory).Reaches ins t₁ s₁ m₁ ∧
      (r2a2CapWorldView r2a2CapWireFactory).Reaches ins t₂ s₂ m₂ ∧
      (r2a2CapWorldView r2a2CapWireFactory).available s₁ a ∧
      ¬ (r2a2CapWorldView r2a2CapWireFactory).available s₂ a := by
  let sys := r2a2CapWorldView r2a2CapWireFactory
  have hMeets := r2a2CapWireFactory_meets_worldInterface_maskCycle
  have hTake0 : sys.Takes neverStop 0 (.playing false) sys.initial := takes_first rfl
  have hLegal0 : sys.available (.playing false)
      (sys.answer (.playing false) sys.initial (neverStop 0)).1 :=
    (worldInterface_meets.mp hMeets).2.2.1 neverStop 0 (.playing false) sys.initial hTake0
  have hReach1 : sys.Reaches neverStop 1
      (r2a2CapMaskStep (.playing false) (sys.answer (.playing false) sys.initial (neverStop 0)).1)
      (sys.answer (.playing false) sys.initial (neverStop 0)).2 :=
    .next hTake0.1 hTake0.2
  rcases r2a2CapMaskAct_cases (sys.answer (.playing false) sys.initial (neverStop 0)).1 with
    hA | hA | hA
  · rw [hA] at hReach1
    exact ⟨neverStop, 0, 1, .playing false, .locked, sys.initial, _, r2a2CapMaskAct0,
      .start, hReach1,
      show PolyAction.Legal r2a2CapMaskPlaying r2a2CapMaskAct0 by decide,
      show ¬ PolyAction.Legal r2a2CapMaskLocked r2a2CapMaskAct0 by decide⟩
  · rw [hA] at hReach1
    exact ⟨neverStop, 0, 1, .playing false, .gameOver, sys.initial, _, r2a2CapMaskAct0,
      .start, hReach1,
      show PolyAction.Legal r2a2CapMaskPlaying r2a2CapMaskAct0 by decide,
      show ¬ PolyAction.Legal r2a2CapMaskGameOver r2a2CapMaskAct0 by decide⟩
  · rw [hA] at hLegal0
    exact absurd hLegal0 (show ¬ PolyAction.Legal r2a2CapMaskPlaying r2a2CapMaskAct2 by decide)

def constAct0R2A2CapFactory : PolyWireFactory WireState where
  agentId := r2a2CapWireFactory.agentId
  buildId := r2a2CapWireFactory.buildId
  envelope := r2a2CapWireFactory.envelope
  admitInterface := r2a2CapWireFactory.admitInterface
  init := r2a2CapWireFactory.init
  step w m p := (⟨0, w.iface.maxActions.positive⟩, (r2a2CapWireFactory.step w m p).2)

private theorem r2a2CapWorldView_refutes_constAct0_aux
    (m0 m1 : WireState r2a2CapMaskWireInterface)
    (hInit : constAct0R2A2CapFactory.init r2a2CapMaskWireInterface 0 = m0)
    (hStep0 : constAct0R2A2CapFactory.step r2a2CapMaskWireInterface m0
      (r2a2CapMaskWireWorld.perceptOf (.playing false)) = (r2a2CapMaskAct0, m1)) :
    ¬ worldInterface.Meets (r2a2CapWorldView constAct0R2A2CapFactory) := by
  intro hMeets
  let sys := r2a2CapWorldView constAct0R2A2CapFactory
  have hAnsAvail := (worldInterface_meets.mp hMeets).2.2.1
  have hReach0 : sys.Reaches neverStop 0 (.playing false) m0 := by
    rw [← hInit]
    exact .start
  have hTake0 : sys.Takes neverStop 0 (.playing false) m0 := ⟨hReach0, rfl⟩
  have hReach1 : sys.Reaches neverStop 1 .locked m1 := by
    have hNext := System.Reaches.next hTake0.1 hTake0.2
    have hAct : sys.answer (.playing false) m0 (neverStop 0) = (r2a2CapMaskAct0, m1) := hStep0
    change sys.Reaches neverStop 1
      (r2a2CapMaskStep (.playing false) (sys.answer (.playing false) m0 (neverStop 0)).1)
      (sys.answer (.playing false) m0 (neverStop 0)).2 at hNext
    rw [hAct] at hNext
    exact hNext
  have hTake1 : sys.Takes neverStop 1 .locked m1 := ⟨hReach1, rfl⟩
  have hLeg1 := hAnsAvail neverStop 1 .locked m1 hTake1
  have hAct1 : (sys.answer .locked m1 (neverStop 1)).1 = r2a2CapMaskAct0 := rfl
  rw [hAct1] at hLeg1
  exact absurd hLeg1 (show ¬ PolyAction.Legal r2a2CapMaskLocked r2a2CapMaskAct0 by decide)

theorem r2a2CapWorldView_refutes_constAct0 :
    ¬ worldInterface.Meets (r2a2CapWorldView constAct0R2A2CapFactory) :=
  r2a2CapWorldView_refutes_constAct0_aux
    (r2a2CapWireFactory.init r2a2CapMaskWireInterface 0)
    (r2a2CapWireFactory.step r2a2CapMaskWireInterface
      (r2a2CapWireFactory.init r2a2CapMaskWireInterface 0)
      (r2a2CapMaskWireWorld.perceptOf (.playing false))).2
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

private def allR2A2CapSnapshots (w : WireInterface) : List (R2A2CapSnapshot w) :=
  (byteListsUpTo (r2a2CapMaxPayloadBytes w.iface.maxActions.word.toNat)).filterMap fun bs =>
    match (r2a2CapStateFormat w).decode bs with
    | some (snap, []) => some snap
    | _ => none

private theorem mem_allR2A2CapSnapshots (w : WireInterface) (snap : R2A2CapSnapshot w) :
    snap ∈ allR2A2CapSnapshots w := by
  unfold allR2A2CapSnapshots
  refine List.mem_filterMap.mpr ⟨(r2a2CapStateFormat w).encode snap, ?_, ?_⟩
  · have hB := (r2a2CapStateFormat_boundedExact w).encodedBounded snap
    rw [r2a2CapStateFormat_maxBytes_eq w] at hB
    exact mem_byteListsUpTo _ _ hB
  · have hDec := (r2a2CapStateFormat_boundedExact w).exact.lawful snap []
    rw [List.append_nil] at hDec
    rw [hDec]

theorem r2a2CapSnapshot_finite (w : WireInterface) :
    ∃ L : List (R2A2CapSnapshot w), ∀ snap : R2A2CapSnapshot w, snap ∈ L :=
  ⟨allR2A2CapSnapshots w, mem_allR2A2CapSnapshots w⟩

structure SnapshotWireFactory where
  envelope : WireInterface → ResourceEnvelope
  init : (w : WireInterface) → UInt64 → R2A2CapSnapshot w
  step : (w : WireInterface) → R2A2CapSnapshot w → PolyPercept w.iface →
    PolyAction w.iface × R2A2CapSnapshot w

def r2a2CapSnapshotFactory : SnapshotWireFactory where
  envelope := r2a2CapWireFactory.envelope
  init := r2a2CapSnapshotInit
  step := r2a2CapSnapshotStep

def resumeFallbackSnapshot {w : WireInterface} (m : R2A2CapSnapshot w) : R2A2CapSnapshot w :=
  { m with stepCount := if m.stepCount.val = 0 then ⟨1, by decide⟩ else ⟨0, by decide⟩ }

theorem resumeFallbackSnapshot_ne {w : WireInterface} (m : R2A2CapSnapshot w) :
    resumeFallbackSnapshot m ≠ m := by
  intro hEq
  have hSc := congrArg (fun s : R2A2CapSnapshot w => s.stepCount.val) hEq
  unfold resumeFallbackSnapshot at hSc
  dsimp only at hSc
  by_cases h0 : m.stepCount.val = 0
  · simp only [h0, ↓reduceIte] at hSc
    omega
  · simp only [h0, ↓reduceIte] at hSc
    omega

def r2a2CapWireResume (w : WireInterface) (factory : SnapshotWireFactory)
    (m : R2A2CapSnapshot w) : R2A2CapSnapshot w :=
  let bytes := r2a2CapEncodeSnapshot w m
  if bytes.length ≤ (factory.envelope w).maxStateBytes.toNat then
    match r2a2CapDecodeSnapshot w bytes with
    | .ok restored => restored
    | .error _ => resumeFallbackSnapshot m
  else
    resumeFallbackSnapshot m

theorem r2a2CapWireResume_eq (w : WireInterface) (m : R2A2CapSnapshot w) :
    r2a2CapWireResume w r2a2CapSnapshotFactory m = m := by
  unfold r2a2CapWireResume r2a2CapSnapshotFactory
  dsimp only
  have hBound := r2a2CapEncodeSnapshot_length_le_wireEnvelope w m
  simp only [hBound, ↓reduceIte, r2a2CapEnvelope_roundtrip]

def r2a2CapObservedUpdates (w : WireInterface) {W : WorldInterface.World}
    (perceptOf : W.Obs × Rat → PolyPercept w.iface)
    (factory : SnapshotWireFactory) (m : R2A2CapSnapshot w) (pair : W.Obs × Rat) :
    List OneStream.Update :=
  let next := (factory.step w m (perceptOf pair)).2
  if m.prev.isSome && next.prev.isNone then
    [.reset]
  else if next.prev.isSome then
    if m.stepCount.val < 400 then
      List.replicate (next.stepCount.val - m.stepCount.val) (.learn (.stream 0))
    else if next.stepCount.val == 400 then
      [.learn (.stream 0)]
    else
      []
  else
    []

theorem r2a2CapObservedUpdates_eq (w : WireInterface) {W : WorldInterface.World}
    (perceptOf : W.Obs × Rat → PolyPercept w.iface)
    (m : R2A2CapSnapshot w) (pair : W.Obs × Rat) :
    r2a2CapObservedUpdates w perceptOf r2a2CapSnapshotFactory m pair =
      [.learn (.stream 0)] := by
  have hPrevSome := r2a2CapSnapshotStep_prev_isSome w m (perceptOf pair)
  have hPrevNone : (r2a2CapSnapshotStep w m (perceptOf pair)).2.prev.isNone = false := by
    cases h : (r2a2CapSnapshotStep w m (perceptOf pair)).2.prev <;> simp [h] at hPrevSome ⊢
  have hStepC := r2a2CapSnapshotStep_stepCount w m (perceptOf pair)
  have hStepVal : (r2a2CapSnapshotStep w m (perceptOf pair)).2.stepCount.val =
      min 400 (m.stepCount.val + 1) := by
    rw [hStepC]; rfl
  unfold r2a2CapObservedUpdates r2a2CapSnapshotFactory
  dsimp only
  rw [hPrevNone, hPrevSome, hStepVal]
  simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  have hLt : m.stepCount.val < 401 := m.stepCount.isLt
  by_cases hSmall : m.stepCount.val < 400
  · have hMin : min 400 (m.stepCount.val + 1) - m.stepCount.val = 1 := by omega
    simp only [hSmall, ↓reduceIte, hMin, List.replicate_one]
  · have hEq400 : m.stepCount.val = 400 := by omega
    have hMin : min 400 (m.stepCount.val + 1) = 400 := by omega
    simp only [hSmall, ↓reduceIte, hMin, beq_self_eq_true]

def r2a2CapWireWork (w : WireInterface) {W : WorldInterface.World}
    (perceptOf : W.Obs × Rat → PolyPercept w.iface)
    (overflowPenalty : W.Obs × Rat → Nat)
    (factory : SnapshotWireFactory) (m : R2A2CapSnapshot w) (pair : W.Obs × Rat) : Nat :=
  let maxWork := (factory.envelope w).maxStepWorkUnits.toNat
  let ups := r2a2CapObservedUpdates w perceptOf factory m pair
  if ups.length ≤ maxWork then r2a2CapWireStepUnitWorkBound w else overflowPenalty pair

theorem r2a2CapWireWork_eq (w : WireInterface) {W : WorldInterface.World}
    (perceptOf : W.Obs × Rat → PolyPercept w.iface)
    (overflowPenalty : W.Obs × Rat → Nat)
    (m : R2A2CapSnapshot w) (pair : W.Obs × Rat) :
    r2a2CapWireWork w perceptOf overflowPenalty r2a2CapSnapshotFactory m pair =
      r2a2CapWireStepUnitWorkBound w := by
  have hEnvPos : 1 ≤ (r2a2CapWireFactory.envelope w).maxStepWorkUnits.toNat := by
    rw [r2a2CapWireFactory_envelope_maxStepWorkUnits_eq w]
    unfold r2a2CapWireStepUnitWorkBound
    omega
  unfold r2a2CapWireWork
  dsimp only
  rw [r2a2CapObservedUpdates_eq w perceptOf m pair]
  change (if 1 ≤ (r2a2CapWireFactory.envelope w).maxStepWorkUnits.toNat then
    r2a2CapWireStepUnitWorkBound w else overflowPenalty pair) = r2a2CapWireStepUnitWorkBound w
  simp only [hEnvPos, ↓reduceIte]

def r2a2CapOneStreamAgent (w : WireInterface) (seed : UInt64)
    (W : WorldInterface.World) (perceptOf : W.Obs × Rat → PolyPercept w.iface)
    (decodeAct : PolyAction w.iface → W.Act) (factory : SnapshotWireFactory) :
    WorldInterface.Agent W.Obs W.Act where
  Memory := R2A2CapSnapshot w
  initial := factory.init w seed
  act m pair :=
    let out := factory.step w m (perceptOf pair)
    (decodeAct out.1, out.2)

def r2a2CapOneStreamView (w : WireInterface) (seed : UInt64)
    (W : WorldInterface.World) (perceptOf : W.Obs × Rat → PolyPercept w.iface)
    (decodeAct : PolyAction w.iface → W.Act) (overflowPenalty : W.Obs × Rat → Nat)
    (factory : SnapshotWireFactory) : OneStream.Learner :=
  OneStream.learner W
    (r2a2CapOneStreamAgent w seed W perceptOf decodeAct factory)
    (r2a2CapObservedUpdates w perceptOf factory)
    (r2a2CapWireWork w perceptOf overflowPenalty factory)
    (r2a2CapWireResume w factory)

theorem r2a2CapWireFactory_meets_oneStream_for_all (w : WireInterface) (seed : UInt64)
    (W : WorldInterface.World) (perceptOf : W.Obs × Rat → PolyPercept w.iface)
    (decodeAct : PolyAction w.iface → W.Act) (overflowPenalty : W.Obs × Rat → Nat) :
    oneStream.Meets
      (r2a2CapOneStreamView w seed W perceptOf decodeAct overflowPenalty r2a2CapSnapshotFactory) := by
  refine OneStream.learner_meets W
    (r2a2CapOneStreamAgent w seed W perceptOf decodeAct r2a2CapSnapshotFactory)
    (r2a2CapObservedUpdates w perceptOf r2a2CapSnapshotFactory)
    (r2a2CapWireWork w perceptOf overflowPenalty r2a2CapSnapshotFactory)
    (r2a2CapWireResume w r2a2CapSnapshotFactory)
    ?_ ?_ ?_ (r2a2CapSnapshot_finite w) ?_ ?_ ?_ (r2a2CapWireResume_eq w)
  · intro m pair
    change R2A2CapSnapshot w at m
    rw [r2a2CapObservedUpdates_eq w perceptOf m pair]
    decide
  · intro m pair d hMem
    change R2A2CapSnapshot w at m
    rw [r2a2CapObservedUpdates_eq w perceptOf m pair] at hMem
    exact OneStream.Update.learn.inj (List.mem_singleton.mp hMem)
  · refine ⟨r2a2CapWireStepUnitWorkBound w, fun m pair => ?_⟩
    change R2A2CapSnapshot w at m
    rw [r2a2CapWireWork_eq w perceptOf overflowPenalty m pair,
      r2a2CapObservedUpdates_eq w perceptOf m pair]
    refine ⟨Nat.le_refl _, ?_⟩
    unfold r2a2CapWireStepUnitWorkBound
    simp only [List.length_singleton]
    omega
  · exact Or.inl fun m pair => by
      change R2A2CapSnapshot w at m
      rw [r2a2CapObservedUpdates_eq w perceptOf m pair]
      exact ⟨.stream 0, List.mem_singleton_self _⟩
  · exact Or.inr fun m pair hMem => by
      change R2A2CapSnapshot w at m
      rw [r2a2CapObservedUpdates_eq w perceptOf m pair] at hMem
      exact nomatch List.mem_singleton.mp hMem
  · intro m pair hMem
    change R2A2CapSnapshot w at m
    rw [r2a2CapObservedUpdates_eq w perceptOf m pair] at hMem
    exact nomatch List.mem_singleton.mp hMem

theorem r2a2CapOneStreamView_stepCosted_within_work (w : WireInterface) (seed : UInt64)
    (W : WorldInterface.World) (perceptOf : W.Obs × Rat → PolyPercept w.iface)
    (decodeAct : PolyAction w.iface → W.Act) (overflowPenalty : W.Obs × Rat → Nat)
    (m : R2A2CapSnapshot w) (pair : W.Obs × Rat) :
    (stepCosted w (m.toState w) (perceptOf pair)).Within (fun _ => 1)
      ((r2a2CapOneStreamView w seed W perceptOf decodeAct overflowPenalty
          r2a2CapSnapshotFactory).work m pair) := by
  change (stepCosted w (m.toState w) (perceptOf pair)).Within (fun _ => 1)
    (r2a2CapWireWork w perceptOf overflowPenalty r2a2CapSnapshotFactory m pair)
  rw [r2a2CapWireWork_eq w perceptOf overflowPenalty m pair]
  exact r2a2CapStepCosted_wire_linear w (m.toState w) (perceptOf pair) (m.toState_wellFormed w)

theorem r2a2CapOneStreamView_step_bisimulates_raw (w : WireInterface) (seed : UInt64)
    (W : WorldInterface.World) (perceptOf : W.Obs × Rat → PolyPercept w.iface)
    (decodeAct : PolyAction w.iface → W.Act) (overflowPenalty : W.Obs × Rat → Nat)
    (m : R2A2CapSnapshot w) (s : WireState w) (pair : W.Obs × Rat)
    (hEq : StateEquiv w (m.toState w) s) :
    let out := (r2a2CapOneStreamView w seed W perceptOf decodeAct overflowPenalty
      r2a2CapSnapshotFactory).act m pair
    let rawOut := r2a2CapWireFactory.step w s (perceptOf pair)
    out.1 = decodeAct rawOut.1 ∧ StateEquiv w (out.2.toState w) rawOut.2 := by
  have hStep := r2a2CapSnapshotStep_equiv w m s (perceptOf pair) hEq
  exact ⟨congrArg decodeAct hStep.1, hStep.2⟩

def r2a2CapOneStreamPolyInterface : PolyInterface where
  maxActions := ⟨2, by decide⟩
  maxTokens := 1
  maxScalars := 0
  signalCount := 0

def r2a2CapOneStreamWireInterface : WireInterface where
  iface := r2a2CapOneStreamPolyInterface
  actionsBounded := by decide
  tokensBounded := by decide
  scalarsBounded := by decide
  signalsBounded := by decide

def r2a2CapOneStreamWorld : WorldInterface.World where
  State := Nat
  Obs := Nat
  Act := PolyAction r2a2CapOneStreamPolyInterface
  start := 0
  observe s := s
  reward s := if s % 2 = 0 then 0 else 1
  available _ _ := True
  step s a := s + 1 + a.val

def r2a2CapOneStreamPerceptOf (pair : r2a2CapOneStreamWorld.Obs × Rat) :
    PolyPercept r2a2CapOneStreamWireInterface.iface where
  obs :=
    { tokens := [⟨0, pair.1.toUInt64⟩]
      tokensBounded := Nat.le_refl 1
      scalars := #v[]
      scalarMask := #v[] }
  available := ActionMask.all r2a2CapOneStreamPolyInterface.maxActions
  reward := if pair.2 = 0 then Binary32.zero else Binary32.one
  signals := #v[]

def r2a2CapStdOneStreamView (factory : SnapshotWireFactory) : OneStream.Learner :=
  r2a2CapOneStreamView r2a2CapOneStreamWireInterface 0 r2a2CapOneStreamWorld
    r2a2CapOneStreamPerceptOf id (fun pair => pair.1) factory

theorem r2a2CapStdOneStreamView_meets :
    oneStream.Meets (r2a2CapStdOneStreamView r2a2CapSnapshotFactory) :=
  r2a2CapWireFactory_meets_oneStream_for_all r2a2CapOneStreamWireInterface 0
    r2a2CapOneStreamWorld r2a2CapOneStreamPerceptOf id (fun pair => pair.1)

def badEnvelopeR2A2CapFactory : SnapshotWireFactory where
  envelope _ := ⟨0, 0⟩
  init := r2a2CapSnapshotInit
  step := r2a2CapSnapshotStep

def resettingR2A2CapFactory : SnapshotWireFactory where
  envelope := r2a2CapWireFactory.envelope
  init := r2a2CapSnapshotInit
  step w m p :=
    if m.prev.isSome then (p.available.firstLegal, r2a2CapSnapshotInit w 0)
    else r2a2CapSnapshotStep w m p

def learnsOnceR2A2CapFactory : SnapshotWireFactory where
  envelope := r2a2CapWireFactory.envelope
  init := r2a2CapSnapshotInit
  step w m p :=
    if m.prev.isSome then (p.available.firstLegal, m)
    else r2a2CapSnapshotStep w m p

def doubleLearningR2A2CapFactory : SnapshotWireFactory where
  envelope := r2a2CapWireFactory.envelope
  init := r2a2CapSnapshotInit
  step w m p :=
    let out := r2a2CapSnapshotStep w m p
    if m.prev.isSome then (out.1, { out.2 with stepCount := satMaturity (m.stepCount.val + 2) })
    else out

def zeroWorkEnvelopeR2A2CapFactory : SnapshotWireFactory where
  envelope w := ⟨(r2a2CapWireFactory.envelope w).maxStateBytes, 0⟩
  init := r2a2CapSnapshotInit
  step := r2a2CapSnapshotStep

private theorem r2a2CapOneStream_refutes_badEnvelope_aux
    (m0 : R2A2CapSnapshot r2a2CapOneStreamWireInterface)
    (hInit : badEnvelopeR2A2CapFactory.init r2a2CapOneStreamWireInterface 0 = m0) :
    ¬ oneStream.Meets (r2a2CapStdOneStreamView badEnvelopeR2A2CapFactory) := by
  intro hMeets
  have hResume := (oneStream_meets.mp hMeets).2.2.2.2.2.2.2
  have hStop : (r2a2CapStdOneStreamView badEnvelopeR2A2CapFactory).Stops stopAtOnce 0
      r2a2CapOneStreamWorld.start m0 := by
    refine ⟨?_, rfl⟩
    rw [← hInit]
    exact .start
  have hEq := hResume stopAtOnce 0 r2a2CapOneStreamWorld.start m0 hStop
  have hPos := r2a2CapEncodeSnapshot_length_pos r2a2CapOneStreamWireInterface m0
  have hNotLe : ¬ (r2a2CapEncodeSnapshot r2a2CapOneStreamWireInterface m0).length ≤ 0 := by omega
  change r2a2CapWireResume r2a2CapOneStreamWireInterface badEnvelopeR2A2CapFactory m0 = m0 at hEq
  unfold r2a2CapWireResume badEnvelopeR2A2CapFactory at hEq
  dsimp only at hEq
  change (if (r2a2CapEncodeSnapshot r2a2CapOneStreamWireInterface m0).length ≤ 0 then _ else _) = m0 at hEq
  simp only [hNotLe, ↓reduceIte] at hEq
  exact resumeFallbackSnapshot_ne m0 hEq

theorem r2a2CapOneStream_refutes_badEnvelope :
    ¬ oneStream.Meets (r2a2CapStdOneStreamView badEnvelopeR2A2CapFactory) :=
  r2a2CapOneStream_refutes_badEnvelope_aux (r2a2CapSnapshotInit r2a2CapOneStreamWireInterface 0) rfl

private theorem step1_reaches_of_agree_step0 (factory : SnapshotWireFactory)
    (m0 : R2A2CapSnapshot r2a2CapOneStreamWireInterface)
    (out0 : PolyAction r2a2CapOneStreamPolyInterface ×
      R2A2CapSnapshot r2a2CapOneStreamWireInterface)
    (hInit : factory.init r2a2CapOneStreamWireInterface 0 = m0)
    (hStep0 : factory.step r2a2CapOneStreamWireInterface m0
      (r2a2CapOneStreamPerceptOf (r2a2CapOneStreamWorld.observe r2a2CapOneStreamWorld.start,
        r2a2CapOneStreamWorld.reward r2a2CapOneStreamWorld.start)) = out0) :
    (r2a2CapStdOneStreamView factory).Takes neverStop 1
      (r2a2CapOneStreamWorld.step r2a2CapOneStreamWorld.start out0.1) out0.2 := by
  have hReach0 : (r2a2CapStdOneStreamView factory).Reaches neverStop 0
      r2a2CapOneStreamWorld.start m0 := by
    rw [← hInit]
    exact .start
  have hNext := System.Reaches.next hReach0 (show (r2a2CapStdOneStreamView factory).goesOn
    r2a2CapOneStreamWorld.start m0 (neverStop 0) = true from rfl)
  change (r2a2CapStdOneStreamView factory).Reaches neverStop 1
    (r2a2CapOneStreamWorld.step r2a2CapOneStreamWorld.start
      (factory.step r2a2CapOneStreamWireInterface m0
        (r2a2CapOneStreamPerceptOf (r2a2CapOneStreamWorld.observe r2a2CapOneStreamWorld.start,
          r2a2CapOneStreamWorld.reward r2a2CapOneStreamWorld.start))).1)
    (factory.step r2a2CapOneStreamWireInterface m0
      (r2a2CapOneStreamPerceptOf (r2a2CapOneStreamWorld.observe r2a2CapOneStreamWorld.start,
        r2a2CapOneStreamWorld.reward r2a2CapOneStreamWorld.start))).2 at hNext
  rw [hStep0] at hNext
  exact ⟨hNext, rfl⟩

private theorem r2a2CapOneStream_refutes_resetting_aux
    (m0 : R2A2CapSnapshot r2a2CapOneStreamWireInterface)
    (out0 : PolyAction r2a2CapOneStreamPolyInterface ×
      R2A2CapSnapshot r2a2CapOneStreamWireInterface)
    (hInit : resettingR2A2CapFactory.init r2a2CapOneStreamWireInterface 0 = m0)
    (hM0None : m0.prev = none)
    (hOut0 : r2a2CapSnapshotStep r2a2CapOneStreamWireInterface m0
      (r2a2CapOneStreamPerceptOf (r2a2CapOneStreamWorld.observe r2a2CapOneStreamWorld.start,
        r2a2CapOneStreamWorld.reward r2a2CapOneStreamWorld.start)) = out0)
    (hM1Some : out0.2.prev.isSome = true) :
    ¬ oneStream.Meets (r2a2CapStdOneStreamView resettingR2A2CapFactory) := by
  intro hMeets
  have hNoReset := (oneStream_meets.mp hMeets).2.2.2.2.2.1
  have hStep0 : resettingR2A2CapFactory.step r2a2CapOneStreamWireInterface m0
      (r2a2CapOneStreamPerceptOf (r2a2CapOneStreamWorld.observe r2a2CapOneStreamWorld.start,
        r2a2CapOneStreamWorld.reward r2a2CapOneStreamWorld.start)) = out0 := by
    unfold resettingR2A2CapFactory
    dsimp only
    rw [hM0None]
    exact hOut0
  have hTakes1 := step1_reaches_of_agree_step0 resettingR2A2CapFactory m0 out0 hInit hStep0
  have hNotMem := hNoReset neverStop 1
    (r2a2CapOneStreamWorld.step r2a2CapOneStreamWorld.start out0.1) out0.2 hTakes1
  apply hNotMem
  change OneStream.Update.reset ∈
    r2a2CapObservedUpdates r2a2CapOneStreamWireInterface r2a2CapOneStreamPerceptOf
      resettingR2A2CapFactory out0.2 _
  unfold r2a2CapObservedUpdates resettingR2A2CapFactory
  dsimp only
  simp only [hM1Some, ↓reduceIte, r2a2CapSnapshotInit_prev_none, Option.isNone_none, Bool.and_self]
  exact List.mem_singleton_self _

theorem r2a2CapOneStream_refutes_resetting :
    ¬ oneStream.Meets (r2a2CapStdOneStreamView resettingR2A2CapFactory) :=
  r2a2CapOneStream_refutes_resetting_aux
    (r2a2CapSnapshotInit r2a2CapOneStreamWireInterface 0)
    (r2a2CapSnapshotStep r2a2CapOneStreamWireInterface
      (r2a2CapSnapshotInit r2a2CapOneStreamWireInterface 0)
      (r2a2CapOneStreamPerceptOf (r2a2CapOneStreamWorld.observe r2a2CapOneStreamWorld.start,
        r2a2CapOneStreamWorld.reward r2a2CapOneStreamWorld.start)))
    rfl (r2a2CapSnapshotInit_prev_none _ _) rfl (r2a2CapSnapshotStep_prev_isSome _ _ _)

private theorem r2a2CapOneStream_refutes_learnsOnce_aux
    (m0 : R2A2CapSnapshot r2a2CapOneStreamWireInterface)
    (out0 : PolyAction r2a2CapOneStreamPolyInterface ×
      R2A2CapSnapshot r2a2CapOneStreamWireInterface)
    (hInit : learnsOnceR2A2CapFactory.init r2a2CapOneStreamWireInterface 0 = m0)
    (hM0None : m0.prev = none)
    (hOut0 : r2a2CapSnapshotStep r2a2CapOneStreamWireInterface m0
      (r2a2CapOneStreamPerceptOf (r2a2CapOneStreamWorld.observe r2a2CapOneStreamWorld.start,
        r2a2CapOneStreamWorld.reward r2a2CapOneStreamWorld.start)) = out0)
    (hM1Some : out0.2.prev.isSome = true)
    (hM1Step : out0.2.stepCount.val = 1) :
    ¬ oneStream.Meets (r2a2CapStdOneStreamView learnsOnceR2A2CapFactory) := by
  intro hMeets
  have hEvery := (oneStream_meets.mp hMeets).2.2.2.1
  have hStep0Eq : learnsOnceR2A2CapFactory.step r2a2CapOneStreamWireInterface m0
      (r2a2CapOneStreamPerceptOf (r2a2CapOneStreamWorld.observe r2a2CapOneStreamWorld.start,
        r2a2CapOneStreamWorld.reward r2a2CapOneStreamWorld.start)) =
      r2a2CapSnapshotStep r2a2CapOneStreamWireInterface m0
        (r2a2CapOneStreamPerceptOf (r2a2CapOneStreamWorld.observe r2a2CapOneStreamWorld.start,
          r2a2CapOneStreamWorld.reward r2a2CapOneStreamWorld.start)) := by
    unfold learnsOnceR2A2CapFactory
    dsimp only
    rw [hM0None]
    rfl
  have hStep0 : learnsOnceR2A2CapFactory.step r2a2CapOneStreamWireInterface m0
      (r2a2CapOneStreamPerceptOf (r2a2CapOneStreamWorld.observe r2a2CapOneStreamWorld.start,
        r2a2CapOneStreamWorld.reward r2a2CapOneStreamWorld.start)) = out0 :=
    hStep0Eq.trans hOut0
  have hTakes0 : (r2a2CapStdOneStreamView learnsOnceR2A2CapFactory).Takes neverStop 0
      r2a2CapOneStreamWorld.start m0 := by
    rw [← hInit]
    exact takes_first rfl
  have hLearns0 : OneStream.Update.learn (.stream 0) ∈
      (r2a2CapStdOneStreamView learnsOnceR2A2CapFactory).stepUpdates
        r2a2CapOneStreamWorld.start m0 (neverStop 0) := by
    change OneStream.Update.learn (.stream 0) ∈
      r2a2CapObservedUpdates r2a2CapOneStreamWireInterface r2a2CapOneStreamPerceptOf
        learnsOnceR2A2CapFactory m0
        (r2a2CapOneStreamWorld.observe r2a2CapOneStreamWorld.start,
          r2a2CapOneStreamWorld.reward r2a2CapOneStreamWorld.start)
    unfold r2a2CapObservedUpdates
    dsimp only
    rw [hStep0Eq]
    have hEq := r2a2CapObservedUpdates_eq r2a2CapOneStreamWireInterface r2a2CapOneStreamPerceptOf
      m0 (r2a2CapOneStreamWorld.observe r2a2CapOneStreamWorld.start,
        r2a2CapOneStreamWorld.reward r2a2CapOneStreamWorld.start)
    unfold r2a2CapObservedUpdates r2a2CapSnapshotFactory at hEq
    dsimp only at hEq
    rw [hEq]
    exact List.mem_singleton_self _
  have hTakes1 := step1_reaches_of_agree_step0 learnsOnceR2A2CapFactory m0 out0 hInit hStep0
  obtain ⟨d, hd⟩ := hEvery
    ⟨neverStop, 0, r2a2CapOneStreamWorld.start, m0, .stream 0, hTakes0, hLearns0⟩
    neverStop 1 (r2a2CapOneStreamWorld.step r2a2CapOneStreamWorld.start out0.1) out0.2 hTakes1
  change OneStream.Update.learn d ∈
    r2a2CapObservedUpdates r2a2CapOneStreamWireInterface r2a2CapOneStreamPerceptOf
      learnsOnceR2A2CapFactory out0.2 _ at hd
  have hM1None : out0.2.prev.isNone = false := by
    cases h : out0.2.prev <;> simp [h] at hM1Some ⊢
  unfold r2a2CapObservedUpdates learnsOnceR2A2CapFactory at hd
  dsimp only at hd
  simp only [hM1Some, hM1None, hM1Step, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
    Nat.sub_self, List.replicate_zero] at hd
  exact nomatch hd

theorem r2a2CapOneStream_refutes_learnsOnce :
    ¬ oneStream.Meets (r2a2CapStdOneStreamView learnsOnceR2A2CapFactory) := by
  refine r2a2CapOneStream_refutes_learnsOnce_aux
    (r2a2CapSnapshotInit r2a2CapOneStreamWireInterface 0)
    (r2a2CapSnapshotStep r2a2CapOneStreamWireInterface
      (r2a2CapSnapshotInit r2a2CapOneStreamWireInterface 0)
      (r2a2CapOneStreamPerceptOf (r2a2CapOneStreamWorld.observe r2a2CapOneStreamWorld.start,
        r2a2CapOneStreamWorld.reward r2a2CapOneStreamWorld.start)))
    rfl (r2a2CapSnapshotInit_prev_none _ _) rfl (r2a2CapSnapshotStep_prev_isSome _ _ _) ?_
  rw [r2a2CapSnapshotStep_stepCount, r2a2CapSnapshotInit_stepCount]
  rfl

private theorem r2a2CapOneStream_refutes_doubleLearning_aux
    (m0 : R2A2CapSnapshot r2a2CapOneStreamWireInterface)
    (out0 : PolyAction r2a2CapOneStreamPolyInterface ×
      R2A2CapSnapshot r2a2CapOneStreamWireInterface)
    (hInit : doubleLearningR2A2CapFactory.init r2a2CapOneStreamWireInterface 0 = m0)
    (hM0None : m0.prev = none)
    (hOut0 : r2a2CapSnapshotStep r2a2CapOneStreamWireInterface m0
      (r2a2CapOneStreamPerceptOf (r2a2CapOneStreamWorld.observe r2a2CapOneStreamWorld.start,
        r2a2CapOneStreamWorld.reward r2a2CapOneStreamWorld.start)) = out0)
    (hM1Some : out0.2.prev.isSome = true)
    (hM1Step : out0.2.stepCount.val = 1) :
    ¬ oneStream.Meets (r2a2CapStdOneStreamView doubleLearningR2A2CapFactory) := by
  intro hMeets
  have hOnce := (oneStream_meets.mp hMeets).1
  have hStep0 : doubleLearningR2A2CapFactory.step r2a2CapOneStreamWireInterface m0
      (r2a2CapOneStreamPerceptOf (r2a2CapOneStreamWorld.observe r2a2CapOneStreamWorld.start,
        r2a2CapOneStreamWorld.reward r2a2CapOneStreamWorld.start)) = out0 := by
    unfold doubleLearningR2A2CapFactory
    dsimp only
    rw [hM0None]
    exact hOut0
  have hTakes1 := step1_reaches_of_agree_step0 doubleLearningR2A2CapFactory m0 out0 hInit hStep0
  have hLc := (hOnce neverStop 1
    (r2a2CapOneStreamWorld.step r2a2CapOneStreamWorld.start out0.1) out0.2 hTakes1).1
  change learnCount
    (r2a2CapObservedUpdates r2a2CapOneStreamWireInterface r2a2CapOneStreamPerceptOf
      doubleLearningR2A2CapFactory out0.2
      (r2a2CapOneStreamWorld.observe (r2a2CapOneStreamWorld.step r2a2CapOneStreamWorld.start out0.1),
        r2a2CapOneStreamWorld.reward (r2a2CapOneStreamWorld.step r2a2CapOneStreamWorld.start out0.1))) ≤ 1
    at hLc
  have hNextSome := r2a2CapSnapshotStep_prev_isSome r2a2CapOneStreamWireInterface out0.2
    (r2a2CapOneStreamPerceptOf
      (r2a2CapOneStreamWorld.observe (r2a2CapOneStreamWorld.step r2a2CapOneStreamWorld.start out0.1),
        r2a2CapOneStreamWorld.reward (r2a2CapOneStreamWorld.step r2a2CapOneStreamWorld.start out0.1)))
  have hNextNone : (r2a2CapSnapshotStep r2a2CapOneStreamWireInterface out0.2
      (r2a2CapOneStreamPerceptOf
        (r2a2CapOneStreamWorld.observe (r2a2CapOneStreamWorld.step r2a2CapOneStreamWorld.start out0.1),
          r2a2CapOneStreamWorld.reward (r2a2CapOneStreamWorld.step r2a2CapOneStreamWorld.start out0.1)))).2.prev.isNone = false := by
    cases h : (r2a2CapSnapshotStep r2a2CapOneStreamWireInterface out0.2 _).2.prev <;>
      simp [h] at hNextSome ⊢
  unfold r2a2CapObservedUpdates doubleLearningR2A2CapFactory at hLc
  dsimp only at hLc
  simp only [hM1Some, ↓reduceIte, hNextNone, hNextSome, Bool.and_false, Bool.false_eq_true,
    hM1Step, satMaturity_val] at hLc
  have hLt : 1 < 400 := by decide
  have hEval : learnCount (List.replicate (min 400 (1 + 2) - 1) (OneStream.Update.learn (.stream 0))) = 2 := by
    decide
  simp only [hLt, ↓reduceIte] at hLc
  rw [hEval] at hLc
  omega

theorem r2a2CapOneStream_refutes_doubleLearning :
    ¬ oneStream.Meets (r2a2CapStdOneStreamView doubleLearningR2A2CapFactory) := by
  refine r2a2CapOneStream_refutes_doubleLearning_aux
    (r2a2CapSnapshotInit r2a2CapOneStreamWireInterface 0)
    (r2a2CapSnapshotStep r2a2CapOneStreamWireInterface
      (r2a2CapSnapshotInit r2a2CapOneStreamWireInterface 0)
      (r2a2CapOneStreamPerceptOf (r2a2CapOneStreamWorld.observe r2a2CapOneStreamWorld.start,
        r2a2CapOneStreamWorld.reward r2a2CapOneStreamWorld.start)))
    rfl (r2a2CapSnapshotInit_prev_none _ _) rfl (r2a2CapSnapshotStep_prev_isSome _ _ _) ?_
  rw [r2a2CapSnapshotStep_stepCount, r2a2CapSnapshotInit_stepCount]
  rfl

private theorem zeroWork_reaches_ge :
    ∀ t : Nat, ∃ (s : Nat) (m : R2A2CapSnapshot r2a2CapOneStreamWireInterface),
      t ≤ s ∧
      (r2a2CapStdOneStreamView zeroWorkEnvelopeR2A2CapFactory).Takes neverStop t s m
  | 0 => ⟨0, r2a2CapSnapshotInit r2a2CapOneStreamWireInterface 0, Nat.le_refl 0, takes_first rfl⟩
  | t + 1 => by
    obtain ⟨s, m, hGe, hTake⟩ := zeroWork_reaches_ge t
    have hNext := System.Reaches.next hTake.1 hTake.2
    refine ⟨r2a2CapOneStreamWorld.step s
      ((r2a2CapStdOneStreamView zeroWorkEnvelopeR2A2CapFactory).answer s m (neverStop t)).1,
      ((r2a2CapStdOneStreamView zeroWorkEnvelopeR2A2CapFactory).answer s m (neverStop t)).2,
      ?_, ⟨hNext, rfl⟩⟩
    unfold r2a2CapOneStreamWorld
    dsimp only
    omega

theorem r2a2CapOneStream_refutes_zeroWorkEnvelope :
    ¬ oneStream.Meets (r2a2CapStdOneStreamView zeroWorkEnvelopeR2A2CapFactory) := by
  intro hMeets
  obtain ⟨B, hB⟩ := (oneStream_meets.mp hMeets).2.1
  obtain ⟨s, m, hGe, hTake⟩ := zeroWork_reaches_ge (B + 1)
  have hWork := (hB neverStop (B + 1) s m hTake).1
  change r2a2CapWireWork r2a2CapOneStreamWireInterface r2a2CapOneStreamPerceptOf
    (fun pair => pair.1) zeroWorkEnvelopeR2A2CapFactory m (s, r2a2CapOneStreamWorld.reward s) ≤ B
    at hWork
  have hUps : r2a2CapObservedUpdates r2a2CapOneStreamWireInterface r2a2CapOneStreamPerceptOf
      zeroWorkEnvelopeR2A2CapFactory m (s, r2a2CapOneStreamWorld.reward s) = [.learn (.stream 0)] :=
    r2a2CapObservedUpdates_eq r2a2CapOneStreamWireInterface r2a2CapOneStreamPerceptOf m _
  unfold r2a2CapWireWork at hWork
  dsimp only at hWork
  rw [hUps] at hWork
  change (if 1 ≤ (0 : UInt64).toNat then r2a2CapWireStepUnitWorkBound r2a2CapOneStreamWireInterface
    else s) ≤ B at hWork
  have hZero : ¬ 1 ≤ (0 : UInt64).toNat := by decide
  simp only [hZero, ↓reduceIte] at hWork
  omega

end AcornVerif.R2A2CapContracts
