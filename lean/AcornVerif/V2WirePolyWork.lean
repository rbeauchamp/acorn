module

public import AcornVerif.CsluOr2Or3PolyWork

@[expose] public section

namespace AcornVerif.V2WirePolyWork

open Acorn Acorn.Checkpoint Acorn.Composition Acorn.Features Acorn.Poly Acorn.Wire
open Acorn.V2.Agent
open AcornVerif.Kernel AcornVerif.PolyKernel AcornVerif.OnceOnly AcornVerif.PolyWork
open AcornVerif.Targets.TrackBRung
open AcornVerif.R2A2CapPolyWork AcornVerif.CsluPolyWork AcornVerif.CsluOr2Or3PolyWork
open AcornVerif.V2.AgentV2Core

def v2StateBounds (w : WireInterface) : CodecResourceBounds :=
  (stateFormat_boundedExact (AgentConfig.forWire w)).bounds

def v2EnvelopeBoundedExact (w : WireInterface) :
    (v2EnvelopeFormat (AgentConfig.forWire w)).BoundedExact :=
  taggedFormat_boundedExact (v2EnvelopeSpec (AgentConfig.forWire w))
    (stateFormat_boundedExact (AgentConfig.forWire w))
    (Nat.le_refl _)
    (stateFormat_layout_eq (AgentConfig.forWire w)).symm

def v2EnvelopeBounds (w : WireInterface) : CodecResourceBounds :=
  (v2EnvelopeBoundedExact w).bounds

def v2StateMaxPayloadBytes (w : WireInterface) : Nat :=
  Acorn.Or3.csluOr2Or3MaxPayloadBytes w + 6563 + 2572 * w.iface.maxActions.word.toNat

def v2StateBitsTight (w : WireInterface) : Nat :=
  8 * (v2StateBounds w).maxBytes

def v2EnvelopeBitsTight (w : WireInterface) : Nat :=
  8 * (v2EnvelopeBounds w).maxBytes

theorem v2StateBounds_maxBytes_eq (w : WireInterface) :
    (v2StateBounds w).maxBytes = v2StateMaxPayloadBytes w := by
  have hCore := Acorn.Or3.csluOr2Or3StateFormat_maxBytes_eq w
  have hRtu := Acorn.DiagonalRtu.linearCheckpointFormat_maxBytes
    (AgentConfig.forWire w).rtuUnits (AgentConfig.forWire w).obsDim
  have hPlan := Acorn.V2.SmdpOptionPlanner.smdpPlannerStateFormat_maxBytes
    (AgentConfig.forWire w).plannerConfig
  have hEq :
      (v2StateBounds w).maxBytes =
        (Acorn.Or3.csluOr2Or3StateFormat_boundedExact w).bounds.maxBytes +
        ((Acorn.DiagonalRtu.linearCheckpointFormat_boundedExact
            (AgentConfig.forWire w).rtuUnits (AgentConfig.forWire w).obsDim).bounds.maxBytes +
          ((Acorn.V2.SmdpOptionPlanner.smdpPlannerStateFormat_boundedExact
              (AgentConfig.forWire w).plannerConfig).bounds.maxBytes +
            (Format.option_boundedExact
              (prevStepFormat_boundedExact (AgentConfig.forWire w))).bounds.maxBytes)) := by
    rfl
  rw [hEq, hCore, hRtu, hPlan]
  simp only [v2StateMaxPayloadBytes, AgentConfig.forWire, AgentConfig.obsDim,
    AgentConfig.plannerConfig, AgentConfig.modelConfig, AgentConfig.latentDim,
    AgentConfig.rtuFeatureDim, AgentConfig.maxActions,
    Acorn.DiagonalRtu.linearCheckpointMaxBytes, Acorn.DiagonalRtu.linearCheckpointWords,
    Acorn.V2.SmdpOptionPlanner.smdpOptionModelMaxBytes,
    Acorn.V2.SmdpOptionPlanner.smdpOptionModelWords,
    prevStepFormat_boundedExact, prevStepRawFormat_boundedExact,
    Acorn.V2.LatentActionModel.latentScalarFormat_boundedExact,
    Acorn.V2.LatentActionModel.unitProbFormat_boundedExact,
    Acorn.V2.LatentActionModel.bounded32Format_boundedExact,
    Format.BoundedExact.named, Format.option_boundedExact, Format.map_boundedExact,
    Format.pair_boundedExact, Format.vector_boundedExact, Format.filterMapRange32_boundedExact,
    Format.fin_boundedExact, Format.ofCodecBounded, binary32Codec_boundedCanonical,
    CodecResourceBounds.taggedOption, CodecResourceBounds.wrap, CodecResourceBounds.pair,
    CodecResourceBounds.repeatCount, CodecResourceBounds.fixedBytes]
  omega

theorem v2EnvelopeBounds_maxBytes_eq (w : WireInterface) :
    (v2EnvelopeBounds w).maxBytes = v2MaxEnvelopeBytes (AgentConfig.forWire w) ∧
    (v2EnvelopeBounds w).maxBytes = 24 + v2StateMaxPayloadBytes w := by
  have hDef :
      (v2EnvelopeBounds w).maxBytes = envelopeHeaderBytes + (v2StateBounds w).maxBytes := rfl
  have hMax :
      v2MaxEnvelopeBytes (AgentConfig.forWire w) =
        envelopeHeaderBytes + (v2StateBounds w).maxBytes := rfl
  rw [hDef, hMax, v2StateBounds_maxBytes_eq w]
  exact ⟨rfl, rfl⟩

theorem v2EnvelopeBounds_maxBytes_eq_wireEnvelope (w : WireInterface) :
    (v2EnvelopeBounds w).maxBytes = (v2WireFactory.envelope w).maxStateBytes.toNat := by
  rw [(v2EnvelopeBounds_maxBytes_eq w).1, v2Envelope_maxStateBytes_eq w]

theorem v2StateBitsTight_eq (w : WireInterface) :
    v2StateBitsTight w = 8 * v2StateMaxPayloadBytes w :=
  congrArg (8 * ·) (v2StateBounds_maxBytes_eq w)

theorem v2EnvelopeBitsTight_eq (w : WireInterface) :
    v2EnvelopeBitsTight w = 8 * (24 + v2StateMaxPayloadBytes w) :=
  congrArg (8 * ·) (v2EnvelopeBounds_maxBytes_eq w).2

theorem v2StateBitsTight_lt_v2EnvelopeBitsTight (w : WireInterface) :
    v2StateBitsTight w < v2EnvelopeBitsTight w := by
  rw [v2StateBitsTight_eq w, v2EnvelopeBitsTight_eq w]; omega

theorem v2StateBitsTight_add_eight_eq_plusOne (w : WireInterface) :
    v2StateBitsTight w + 8 = 8 * ((v2StateBounds w).maxBytes + 1) := by
  unfold v2StateBitsTight; omega

def prependBytesCosted {σ : Type} (site : σ) :
    List UInt8 → List UInt8 → CostedWith σ (List UInt8)
  | [], rhs => CostedWith.op site rhs
  | b :: rest, rhs => do
    let tail ← prependBytesCosted site rest rhs
    CostedWith.op site (b :: tail)

theorem prependBytesCosted_val {σ : Type} (site : σ) (rhs : List UInt8) :
    ∀ lhs : List UInt8, (prependBytesCosted site lhs rhs).val = lhs ++ rhs
  | [] => CostedWith.op_val site rhs
  | b :: rest => by
    unfold prependBytesCosted
    rw [CostedWith.bind_val, CostedWith.op_val, prependBytesCosted_val site rhs rest]
    rfl

theorem prependBytesCosted_work {σ : Type} (site : σ) (κ : CostsOf σ) (rhs : List UInt8) :
    ∀ (lhs : List UInt8) (n : Nat),
      (prependBytesCosted site lhs rhs).work κ n ↔ n = (lhs.length + 1) * κ site
  | [], n => by
    unfold prependBytesCosted
    rw [CostedWith.op_work]
    simp only [List.length_nil, Nat.zero_add, Nat.one_mul]
  | b :: rest, n => by
    unfold prependBytesCosted
    rw [CostedWith.bind_work]
    constructor
    · rintro ⟨here, later, hHere, hLater, rfl⟩
      have h1 := (prependBytesCosted_work site κ rhs rest here).mp hHere
      have h2 := (CostedWith.op_work site _ κ later).mp hLater
      rw [h1, h2, List.length_cons]
      simp only [Nat.add_mul, Nat.one_mul]
    · intro hN
      refine ⟨(rest.length + 1) * κ site, κ site,
        (prependBytesCosted_work site κ rhs rest _).mpr rfl,
        (CostedWith.op_work site _ κ _).mpr rfl, ?_⟩
      rw [hN, List.length_cons]
      simp only [Nat.add_mul, Nat.one_mul]

def scanPrefixCosted {σ : Type} (site : σ) : Nat → List UInt8 → CostedWith σ Unit
  | 0, _ => CostedWith.op site ()
  | _ + 1, [] => CostedWith.op site ()
  | k + 1, _ :: rest => do
    let _ ← CostedWith.op site ()
    scanPrefixCosted site k rest

theorem scanPrefixCosted_work {σ : Type} (site : σ) (κ : CostsOf σ) :
    ∀ (k : Nat) (bs : List UInt8) (n : Nat),
      (scanPrefixCosted site k bs).work κ n ↔ n = (min k bs.length + 1) * κ site
  | 0, bs, n => by
    unfold scanPrefixCosted
    rw [CostedWith.op_work]
    simp only [Nat.zero_min, Nat.zero_add, Nat.one_mul]
  | k + 1, [], n => by
    unfold scanPrefixCosted
    rw [CostedWith.op_work]
    simp only [List.length_nil, Nat.min_zero, Nat.zero_add, Nat.one_mul]
  | k + 1, _ :: rest, n => by
    unfold scanPrefixCosted
    rw [CostedWith.bind_work]
    have hMin : min (k + 1) (rest.length + 1) = min k rest.length + 1 := by omega
    constructor
    · rintro ⟨here, later, hHere, hLater, rfl⟩
      have h1 := (CostedWith.op_work site () κ here).mp hHere
      have h2 := (scanPrefixCosted_work site κ k rest later).mp hLater
      rw [h1, h2, List.length_cons, hMin]
      simp only [Nat.add_mul, Nat.one_mul]
      omega
    · intro hN
      refine ⟨κ site, (min k rest.length + 1) * κ site,
        (CostedWith.op_work site () κ _).mpr rfl,
        (scanPrefixCosted_work site κ k rest _).mpr rfl, ?_⟩
      rw [hN, List.length_cons, hMin]
      simp only [Nat.add_mul, Nat.one_mul]
      omega

theorem scanPrefixCosted_within {σ : Type} (site : σ) (κ : CostsOf σ)
    (k : Nat) (bs : List UInt8) :
    (scanPrefixCosted site k bs).Within κ ((k + 1) * κ site) := by
  intro n hWork
  rw [(scanPrefixCosted_work site κ k bs n).mp hWork]
  exact Nat.mul_le_mul_right (κ site) (Nat.add_le_add_right (Nat.min_le_left k bs.length) 1)

def splitExactBytesAccCosted {σ : Type} (site : σ) :
    Nat → List UInt8 → List UInt8 → CostedWith σ (Option (List UInt8 × List UInt8))
  | 0, bytes, rev => CostedWith.op site (some (rev.reverse, bytes))
  | _ + 1, [], _ => CostedWith.op site none
  | k + 1, b :: rest, rev => do
    let _ ← CostedWith.op site ()
    splitExactBytesAccCosted site k rest (b :: rev)

theorem splitExactBytesAccCosted_val {σ : Type} (site : σ) :
    ∀ (k : Nat) (bytes rev : List UInt8),
      (splitExactBytesAccCosted site k bytes rev).val = Format.decodeInto Format.byte k bytes rev
  | 0, bytes, rev => CostedWith.op_val site (some (rev.reverse, bytes))
  | k + 1, [], rev => by
    unfold splitExactBytesAccCosted Format.decodeInto Format.byte Codec.format byteCodec
    exact CostedWith.op_val site none
  | k + 1, b :: rest, rev => by
    unfold splitExactBytesAccCosted Format.decodeInto Format.byte Codec.format byteCodec
    rw [CostedWith.bind_val]
    exact splitExactBytesAccCosted_val site k rest (b :: rev)

theorem splitExactBytesAccCosted_work {σ : Type} (site : σ) (κ : CostsOf σ) :
    ∀ (k : Nat) (bytes rev : List UInt8) (n : Nat),
      (splitExactBytesAccCosted site k bytes rev).work κ n ↔
        n = (min k bytes.length + 1) * κ site
  | 0, bytes, rev, n => by
    unfold splitExactBytesAccCosted
    rw [CostedWith.op_work]
    simp only [Nat.zero_min, Nat.zero_add, Nat.one_mul]
  | k + 1, [], rev, n => by
    unfold splitExactBytesAccCosted
    rw [CostedWith.op_work]
    simp only [List.length_nil, Nat.min_zero, Nat.zero_add, Nat.one_mul]
  | k + 1, b :: rest, rev, n => by
    unfold splitExactBytesAccCosted
    rw [CostedWith.bind_work]
    have hMin : min (k + 1) (rest.length + 1) = min k rest.length + 1 := by omega
    constructor
    · rintro ⟨here, later, hHere, hLater, rfl⟩
      have h1 := (CostedWith.op_work site () κ here).mp hHere
      have h2 := (splitExactBytesAccCosted_work site κ k rest (b :: rev) later).mp hLater
      rw [h1, h2, List.length_cons, hMin]
      simp only [Nat.add_mul, Nat.one_mul]
      omega
    · intro hN
      refine ⟨κ site, (min k rest.length + 1) * κ site,
        (CostedWith.op_work site () κ _).mpr rfl,
        (splitExactBytesAccCosted_work site κ k rest (b :: rev) _).mpr rfl, ?_⟩
      rw [hN, List.length_cons, hMin]
      simp only [Nat.add_mul, Nat.one_mul]
      omega

theorem splitExactBytesAccCosted_within {σ : Type} (site : σ) (κ : CostsOf σ)
    (k : Nat) (bytes rev : List UInt8) :
    (splitExactBytesAccCosted site k bytes rev).Within κ ((k + 1) * κ site) := by
  intro n hWork
  rw [(splitExactBytesAccCosted_work site κ k bytes rev n).mp hWork]
  exact Nat.mul_le_mul_right (κ site) (Nat.add_le_add_right (Nat.min_le_left k bytes.length) 1)

def v2StateEncodeCosted (w : WireInterface) (s : WireState w) : AgentCosted (List UInt8) := do
  let cfg := AgentConfig.forWire w
  let seamOut ←
    prependBytesCosted AgentSite.bridgeStep ((stateSeamFormat cfg).encode (stateSeamOf s)) []
  prependBytesCosted AgentSite.bridgeStep
    ((Acorn.Or3.csluOr2Or3StateFormat w).encode (s.cslu, (s.or2, s.or3))) seamOut

theorem v2StateEncodeCosted_val (w : WireInterface) (s : WireState w) :
    (v2StateEncodeCosted w s).val = (stateFormat (AgentConfig.forWire w)).encode s := by
  unfold v2StateEncodeCosted
  rw [CostedWith.bind_val, prependBytesCosted_val, prependBytesCosted_val, List.append_nil]
  rfl

theorem v2StateEncodeCosted_work (w : WireInterface) (s : WireState w)
    (κ : CostsOf AgentSite) (n : Nat) :
    (v2StateEncodeCosted w s).work κ n ↔
      n = (((stateFormat (AgentConfig.forWire w)).encode s).length + 2) *
        κ AgentSite.bridgeStep := by
  unfold v2StateEncodeCosted
  rw [CostedWith.bind_work]
  have hLen :
      ((stateFormat (AgentConfig.forWire w)).encode s).length =
        ((Acorn.Or3.csluOr2Or3StateFormat w).encode (s.cslu, (s.or2, s.or3))).length +
          ((stateSeamFormat (AgentConfig.forWire w)).encode (stateSeamOf s)).length := by
    simp only [stateFormat, Format.map, Format.filterMap, Format.pair, List.length_append]
    rfl
  constructor
  · rintro ⟨here, later, hHere, hLater, rfl⟩
    have h1 := (prependBytesCosted_work AgentSite.bridgeStep κ [] _ here).mp hHere
    have h2 := (prependBytesCosted_work AgentSite.bridgeStep κ _ _ later).mp hLater
    rw [h1, h2, hLen]
    simp only [Nat.add_mul, Nat.one_mul]
    omega
  · intro hN
    refine ⟨(((stateSeamFormat (AgentConfig.forWire w)).encode (stateSeamOf s)).length + 1) *
        κ AgentSite.bridgeStep,
      (((Acorn.Or3.csluOr2Or3StateFormat w).encode (s.cslu, (s.or2, s.or3))).length + 1) *
        κ AgentSite.bridgeStep,
      (prependBytesCosted_work AgentSite.bridgeStep κ [] _ _).mpr rfl,
      (prependBytesCosted_work AgentSite.bridgeStep κ _ _ _).mpr rfl, ?_⟩
    rw [hN, hLen]
    simp only [Nat.add_mul, Nat.one_mul]
    omega

private theorem v2StateBounds_maxBytes_add_two_le_maxEncodeSteps (w : WireInterface) :
    (v2StateBounds w).maxBytes + 2 ≤ (v2StateBounds w).maxEncodeSteps := by
  have hCore := (Acorn.Or3.csluOr2Or3StateFormat_boundedExact w).bounds.encodeNonTrivial
  have hSeam := (stateSeamFormat_boundedExact (AgentConfig.forWire w)).bounds.encodeNonTrivial
  have hB :
      (v2StateBounds w).maxBytes =
        (Acorn.Or3.csluOr2Or3StateFormat_boundedExact w).bounds.maxBytes +
          (stateSeamFormat_boundedExact (AgentConfig.forWire w)).bounds.maxBytes := rfl
  have hE :
      (v2StateBounds w).maxEncodeSteps =
        (Acorn.Or3.csluOr2Or3StateFormat_boundedExact w).bounds.maxEncodeSteps +
          (stateSeamFormat_boundedExact (AgentConfig.forWire w)).bounds.maxEncodeSteps +
          (Acorn.Or3.csluOr2Or3StateFormat_boundedExact w).bounds.maxBytes + 1 + 1 := rfl
  omega

private theorem v2StateBounds_maxBytes_add_three_le_maxDecodeSteps (w : WireInterface) :
    (v2StateBounds w).maxBytes + 3 ≤ (v2StateBounds w).maxDecodeSteps := by
  let cfg := AgentConfig.forWire w
  have hCore := (Acorn.Or3.csluOr2Or3StateFormat_boundedExact w).bounds.decodeNonTrivial
  have hRtu := (Acorn.DiagonalRtu.linearCheckpointFormat_boundedExact
    cfg.rtuUnits cfg.obsDim).bounds.decodeNonTrivial
  have hPlan := (Acorn.V2.SmdpOptionPlanner.smdpPlannerStateFormat_boundedExact
    cfg.plannerConfig).bounds.decodeNonTrivial
  have hPrev := (Format.option_boundedExact
    (prevStepFormat_boundedExact cfg)).bounds.decodeNonTrivial
  have hB :
      (v2StateBounds w).maxBytes =
        (Acorn.Or3.csluOr2Or3StateFormat_boundedExact w).bounds.maxBytes +
        ((Acorn.DiagonalRtu.linearCheckpointFormat_boundedExact
            cfg.rtuUnits cfg.obsDim).bounds.maxBytes +
          ((Acorn.V2.SmdpOptionPlanner.smdpPlannerStateFormat_boundedExact
              cfg.plannerConfig).bounds.maxBytes +
            (Format.option_boundedExact (prevStepFormat_boundedExact cfg)).bounds.maxBytes)) := rfl
  have hD :
      (v2StateBounds w).maxDecodeSteps =
        (Acorn.Or3.csluOr2Or3StateFormat_boundedExact w).bounds.maxDecodeSteps +
        ((Acorn.DiagonalRtu.linearCheckpointFormat_boundedExact
            cfg.rtuUnits cfg.obsDim).bounds.maxDecodeSteps +
          ((Acorn.V2.SmdpOptionPlanner.smdpPlannerStateFormat_boundedExact
              cfg.plannerConfig).bounds.maxDecodeSteps +
            (Format.option_boundedExact (prevStepFormat_boundedExact cfg)).bounds.maxDecodeSteps +
            1) + 1) + 1 + 1 := rfl
  omega

theorem v2StateEncodeCosted_within (w : WireInterface) (s : WireState w)
    (κ : CostsOf AgentSite) :
    (v2StateEncodeCosted w s).Within κ
      (((v2StateBounds w).maxBytes + 2) * κ AgentSite.bridgeStep) := by
  intro n hWork
  rw [(v2StateEncodeCosted_work w s κ n).mp hWork]
  have hLen := (stateFormat_boundedExact (AgentConfig.forWire w)).encodedBounded s
  exact Nat.mul_le_mul_right (κ AgentSite.bridgeStep) (Nat.add_le_add_right hLen 2)

def v2StateDecodeCosted (w : WireInterface) (bytes : List UInt8) :
    AgentCosted (Option (WireState w × List UInt8)) :=
  let cfg := AgentConfig.forWire w
  let coreCap := (Acorn.Or3.csluOr2Or3StateFormat_boundedExact w).bounds.maxBytes
  let seamCap := (stateSeamFormat_boundedExact cfg).bounds.maxBytes
  match (Acorn.Or3.csluOr2Or3StateFormat w).decode bytes with
  | none => do
    let _ ← scanPrefixCosted AgentSite.bridgeStep coreCap bytes
    CostedWith.op AgentSite.bridgeStep none
  | some (coreVal, mid) => do
    let _ ← scanPrefixCosted AgentSite.bridgeStep (bytes.length - mid.length) bytes
    match (stateSeamFormat cfg).decode mid with
    | none => do
      let _ ← scanPrefixCosted AgentSite.bridgeStep seamCap mid
      CostedWith.op AgentSite.bridgeStep none
    | some (seamVal, rest) => do
      let _ ← scanPrefixCosted AgentSite.bridgeStep (mid.length - rest.length) mid
      CostedWith.op AgentSite.bridgeStep (some (stateOfRaw (coreVal, seamVal), rest))

private theorem stateFormat_decode_eq (w : WireInterface) (bytes : List UInt8) :
    (stateFormat (AgentConfig.forWire w)).decode bytes =
      match (Acorn.Or3.csluOr2Or3StateFormat w).decode bytes with
      | none => none
      | some (coreVal, mid) =>
        match (stateSeamFormat (AgentConfig.forWire w)).decode mid with
        | none => none
        | some (seamVal, rest) => some (stateOfRaw (coreVal, seamVal), rest) := by
  unfold stateFormat Format.map Format.filterMap Format.pair
  change Option.bind
      (Option.bind ((Acorn.Or3.csluOr2Or3StateFormat w).decode bytes)
        (fun a => Option.bind ((stateSeamFormat (AgentConfig.forWire w)).decode a.2)
          (fun b => some ((a.1, b.1), b.2))))
      (fun c => some (@stateOfRaw (AgentConfig.forWire w) c.1, c.2)) = _
  cases (Acorn.Or3.csluOr2Or3StateFormat w).decode bytes with
  | none => rfl
  | some coreFound =>
    dsimp only [Option.bind]
    cases (stateSeamFormat (AgentConfig.forWire w)).decode coreFound.2 with
    | none => rfl
    | some seamFound => rfl

theorem v2StateDecodeCosted_val (w : WireInterface) (bytes : List UInt8) :
    (v2StateDecodeCosted w bytes).val = (stateFormat (AgentConfig.forWire w)).decode bytes := by
  rw [stateFormat_decode_eq]
  unfold v2StateDecodeCosted
  dsimp only
  cases (Acorn.Or3.csluOr2Or3StateFormat w).decode bytes with
  | none =>
    rw [CostedWith.bind_val, CostedWith.op_val]
  | some coreFound =>
    obtain ⟨coreVal, mid⟩ := coreFound
    dsimp only
    rw [CostedWith.bind_val]
    cases (stateSeamFormat (AgentConfig.forWire w)).decode mid with
    | none =>
      rw [CostedWith.bind_val, CostedWith.op_val]
    | some seamFound =>
      obtain ⟨seamVal, rest⟩ := seamFound
      rw [CostedWith.bind_val, CostedWith.op_val]

theorem v2StateDecodeCosted_within (w : WireInterface) (bytes : List UInt8)
    (κ : CostsOf AgentSite) :
    (v2StateDecodeCosted w bytes).Within κ
      (((v2StateBounds w).maxBytes + 3) * κ AgentSite.bridgeStep) := by
  let cfg := AgentConfig.forWire w
  let coreBe := Acorn.Or3.csluOr2Or3StateFormat_boundedExact w
  let seamBe := stateSeamFormat_boundedExact cfg
  have hSum : (v2StateBounds w).maxBytes = coreBe.bounds.maxBytes + seamBe.bounds.maxBytes := rfl
  unfold v2StateDecodeCosted
  dsimp only
  cases hCore : (Acorn.Or3.csluOr2Or3StateFormat w).decode bytes with
  | none =>
    refine (CostedWith.bind_within_all
      (scanPrefixCosted_within AgentSite.bridgeStep κ coreBe.bounds.maxBytes bytes)
      fun _ => CostedWith.op_within AgentSite.bridgeStep none κ).mono ?_
    rw [hSum]
    simp only [Nat.add_mul, Nat.one_mul]
    omega
  | some coreFound =>
    obtain ⟨coreVal, mid⟩ := coreFound
    have hCoreLe : bytes.length - mid.length ≤ coreBe.bounds.maxBytes :=
      coreBe.decoded_consumed_le hCore
    have hCoreScan :
        (scanPrefixCosted AgentSite.bridgeStep (bytes.length - mid.length) bytes).Within κ
          ((coreBe.bounds.maxBytes + 1) * κ AgentSite.bridgeStep) :=
      (scanPrefixCosted_within AgentSite.bridgeStep κ (bytes.length - mid.length) bytes).mono
        (Nat.mul_le_mul_right (κ AgentSite.bridgeStep) (Nat.add_le_add_right hCoreLe 1))
    dsimp only
    cases hSeam : (stateSeamFormat cfg).decode mid with
    | none =>
      refine (CostedWith.bind_within_all hCoreScan fun _ =>
        CostedWith.bind_within_all
          (scanPrefixCosted_within AgentSite.bridgeStep κ seamBe.bounds.maxBytes mid)
          fun _ => CostedWith.op_within AgentSite.bridgeStep none κ).mono ?_
      rw [hSum]
      simp only [Nat.add_mul, Nat.one_mul]
      omega
    | some seamFound =>
      obtain ⟨seamVal, rest⟩ := seamFound
      have hSeamLe : mid.length - rest.length ≤ seamBe.bounds.maxBytes :=
        seamBe.decoded_consumed_le hSeam
      have hSeamScan :
          (scanPrefixCosted AgentSite.bridgeStep (mid.length - rest.length) mid).Within κ
            ((seamBe.bounds.maxBytes + 1) * κ AgentSite.bridgeStep) :=
        (scanPrefixCosted_within AgentSite.bridgeStep κ (mid.length - rest.length) mid).mono
          (Nat.mul_le_mul_right (κ AgentSite.bridgeStep) (Nat.add_le_add_right hSeamLe 1))
      refine (CostedWith.bind_within_all hCoreScan fun _ =>
        CostedWith.bind_within_all hSeamScan
          fun _ => CostedWith.op_within AgentSite.bridgeStep _ κ).mono ?_
      rw [hSum]
      simp only [Nat.add_mul, Nat.one_mul]
      omega

def v2StateExactCodec (w : WireInterface) : ExactCodec (WireState w) AgentSite where
  format := stateFormat (AgentConfig.forWire w)
  exact := (stateFormat_boundedExact (AgentConfig.forWire w)).exact
  budget :=
    { maxBytes := (v2StateBounds w).maxBytes
      encodeWorkBound := (v2StateBounds w).maxEncodeSteps
      decodeWorkBound := (v2StateBounds w).maxDecodeSteps
      memoryBoundBytes := (v2StateBounds w).maxHeapBytes }
  encodedBounded := (stateFormat_boundedExact (AgentConfig.forWire w)).encodedBounded
  encodeCosted := v2StateEncodeCosted w
  decodeCosted := v2StateDecodeCosted w
  encodeMatches := v2StateEncodeCosted_val w
  decodeMatches := v2StateDecodeCosted_val w
  encodeWork κ := ((v2StateBounds w).maxBytes + 2) * κ AgentSite.bridgeStep
  decodeWork κ := ((v2StateBounds w).maxBytes + 3) * κ AgentSite.bridgeStep
  encodeWithin κ s := v2StateEncodeCosted_within w s κ
  decodeWithin κ bs := v2StateDecodeCosted_within w bs κ
  encodeUnitBound := by
    simpa only [Nat.mul_one] using v2StateBounds_maxBytes_add_two_le_maxEncodeSteps w
  decodeUnitBound := by
    simpa only [Nat.mul_one] using v2StateBounds_maxBytes_add_three_le_maxDecodeSteps w

theorem v2StateExactCodec_decode_nil_work (w : WireInterface) :
    ((v2StateExactCodec w).decodeCosted []).work (fun _ => 1) 2 := by
  have hNil : (Acorn.Or3.csluOr2Or3StateFormat w).decode [] = none := by
    cases h : (Acorn.Or3.csluOr2Or3StateFormat w).decode [] with
    | none => rfl
    | some found =>
      have hCan := (Acorn.Or3.csluOr2Or3StateFormat_boundedExact w).exact.canonical [] found.1
        found.2 h
      have hEncLen : 0 < ((Acorn.Or3.csluOr2Or3StateFormat w).encode found.1).length := by
        simp only [Acorn.Or3.csluOr2Or3StateFormat, Acorn.Cslu.csluStateFormat,
          Acorn.Cslu.csluMetaFormat, Format.map, Format.filterMap, Format.pair, Codec.format,
          List.length_append, Codec.u64Codec_length]
        omega
      have hZero := congrArg List.length hCan
      simp only [List.length_nil, List.length_append] at hZero
      omega
  change (v2StateDecodeCosted w []).work (fun _ => 1) 2
  unfold v2StateDecodeCosted
  dsimp only
  rw [hNil, CostedWith.bind_work]
  refine ⟨1, 1,
    (scanPrefixCosted_work AgentSite.bridgeStep (fun _ => 1) _ [] 1).mpr (by simp),
    (CostedWith.op_work AgentSite.bridgeStep none (fun _ => 1) 1).mpr rfl, rfl⟩

def v2EnvelopeEncodeCosted (w : WireInterface) (s : WireState w) : AgentCosted (List UInt8) := do
  let cfg := AgentConfig.forWire w
  let spec := v2EnvelopeSpec cfg
  let payload ← v2StateEncodeCosted w s
  let hdrBytes := envelopeHeaderFormat.encode
    ⟨spec.version, spec.schemaTag, payload.length.toUInt32⟩
  prependBytesCosted AgentSite.bridgeStep hdrBytes payload

theorem v2EnvelopeEncodeCosted_val (w : WireInterface) (s : WireState w) :
    (v2EnvelopeEncodeCosted w s).val = (v2EnvelopeFormat (AgentConfig.forWire w)).encode s := by
  unfold v2EnvelopeEncodeCosted
  rw [CostedWith.bind_val, prependBytesCosted_val, v2StateEncodeCosted_val]
  rfl

theorem v2EnvelopeEncodeCosted_within (w : WireInterface) (s : WireState w)
    (κ : CostsOf AgentSite) :
    (v2EnvelopeEncodeCosted w s).Within κ
      (((v2StateBounds w).maxBytes + 27) * κ AgentSite.bridgeStep) := by
  let cfg := AgentConfig.forWire w
  let spec := v2EnvelopeSpec cfg
  have hPrep : ∀ payload : List UInt8,
      (prependBytesCosted AgentSite.bridgeStep
        (envelopeHeaderFormat.encode ⟨spec.version, spec.schemaTag, payload.length.toUInt32⟩)
        payload).Within κ ((envelopeHeaderBytes + 1) * κ AgentSite.bridgeStep) := by
    intro payload n hWork
    have hEq := (prependBytesCosted_work AgentSite.bridgeStep κ payload _ n).mp hWork
    rw [hEq, envelopeHeaderFormat_encode_length]
  unfold v2EnvelopeEncodeCosted
  refine (CostedWith.bind_within_all (v2StateEncodeCosted_within w s κ) hPrep).mono ?_
  unfold envelopeHeaderBytes
  simp only [Nat.add_mul, Nat.one_mul]
  omega

def v2EnvelopeDecodeCosted (w : WireInterface) (bytes : List UInt8) :
    AgentCosted (Option (WireState w × List UInt8)) :=
  let cfg := AgentConfig.forWire w
  let spec := v2EnvelopeSpec cfg
  do
    let _ ← splitExactBytesAccCosted AgentSite.bridgeStep envelopeHeaderBytes bytes []
    match (admittedEnvelopeHeaderFormat spec).decode bytes with
    | none => CostedWith.op AgentSite.bridgeStep none
    | some (hdr, mid) => do
      let paySplit ← splitExactBytesAccCosted AgentSite.bridgeStep hdr.payloadLength.toNat mid []
      match paySplit with
      | none => CostedWith.op AgentSite.bridgeStep none
      | some (payload, tail) =>
        match (stateFormat cfg).decode payload with
        | some (st, []) => CostedWith.op AgentSite.bridgeStep (some (st, tail))
        | _ => CostedWith.op AgentSite.bridgeStep none

private theorem v2EnvelopeFormat_decode_eq (w : WireInterface) (bytes : List UInt8) :
    (v2EnvelopeFormat (AgentConfig.forWire w)).decode bytes =
      match (admittedEnvelopeHeaderFormat (v2EnvelopeSpec (AgentConfig.forWire w))).decode bytes
      with
      | none => none
      | some (hdr, mid) =>
        match Format.decodeInto Format.byte hdr.payloadLength.toNat mid [] with
        | none => none
        | some (payload, tail) =>
          match (stateFormat (AgentConfig.forWire w)).decode payload with
          | some (st, []) => some (st, tail)
          | _ => none := by
  unfold v2EnvelopeFormat taggedFormat envelopeFormat
  dsimp only [bind, Option.bind]
  cases (admittedEnvelopeHeaderFormat (v2EnvelopeSpec (AgentConfig.forWire w))).decode bytes with
  | none => rfl
  | some hdrFound =>
    dsimp only
    split
    · next hPay =>
      split at hPay
      · next hDec => rw [hDec]
      · cases hPay
    · next _ _ hPay =>
      split at hPay
      · cases hPay
      · next payload tail hDec =>
        cases hPay
        dsimp only
        rw [hDec]
        dsimp only
        cases (stateFormat (AgentConfig.forWire w)).decode payload with
        | none => rfl
        | some r =>
          obtain ⟨st, rest⟩ := r
          cases rest <;> rfl

theorem v2EnvelopeDecodeCosted_val (w : WireInterface) (bytes : List UInt8) :
    (v2EnvelopeDecodeCosted w bytes).val =
      (v2EnvelopeFormat (AgentConfig.forWire w)).decode bytes := by
  rw [v2EnvelopeFormat_decode_eq]
  unfold v2EnvelopeDecodeCosted
  dsimp only
  rw [CostedWith.bind_val]
  cases (admittedEnvelopeHeaderFormat (v2EnvelopeSpec (AgentConfig.forWire w))).decode bytes with
  | none =>
    exact CostedWith.op_val AgentSite.bridgeStep none
  | some hdrFound =>
    obtain ⟨hdr, mid⟩ := hdrFound
    dsimp only
    rw [CostedWith.bind_val, splitExactBytesAccCosted_val]
    cases Format.decodeInto Format.byte hdr.payloadLength.toNat mid [] with
    | none =>
      exact CostedWith.op_val AgentSite.bridgeStep none
    | some payFound =>
      obtain ⟨payload, tail⟩ := payFound
      dsimp only
      cases (stateFormat (AgentConfig.forWire w)).decode payload with
      | none => exact CostedWith.op_val AgentSite.bridgeStep none
      | some innerFound =>
        obtain ⟨st, innerRest⟩ := innerFound
        cases innerRest with
        | nil => exact CostedWith.op_val AgentSite.bridgeStep (some (st, tail))
        | cons _ _ => exact CostedWith.op_val AgentSite.bridgeStep none

theorem v2EnvelopeDecodeCosted_within (w : WireInterface) (bytes : List UInt8)
    (κ : CostsOf AgentSite) :
    (v2EnvelopeDecodeCosted w bytes).Within κ
      (((v2StateBounds w).maxBytes + 27) * κ AgentSite.bridgeStep) := by
  let cfg := AgentConfig.forWire w
  let spec := v2EnvelopeSpec cfg
  have hTail :
      (match (admittedEnvelopeHeaderFormat spec).decode bytes with
      | none => CostedWith.op AgentSite.bridgeStep none
      | some (hdr, mid) => do
        let paySplit ←
          splitExactBytesAccCosted AgentSite.bridgeStep hdr.payloadLength.toNat mid []
        match paySplit with
        | none => CostedWith.op AgentSite.bridgeStep none
        | some (payload, tail) =>
          match (stateFormat cfg).decode payload with
          | some (st, []) => CostedWith.op AgentSite.bridgeStep (some (st, tail))
          | _ => CostedWith.op AgentSite.bridgeStep none).Within κ
        (((v2StateBounds w).maxBytes + 2) * κ AgentSite.bridgeStep) := by
    cases hHdr : (admittedEnvelopeHeaderFormat spec).decode bytes with
    | none =>
      refine (CostedWith.op_within AgentSite.bridgeStep none κ).mono ?_
      exact Nat.le_mul_of_pos_left (κ AgentSite.bridgeStep) (by omega)
    | some hdrFound =>
      obtain ⟨hdr, mid⟩ := hdrFound
      have hPayLe : hdr.payloadLength.toNat ≤ (v2StateBounds w).maxBytes := hdr.lengthBounded
      have hSplit :
          (splitExactBytesAccCosted AgentSite.bridgeStep hdr.payloadLength.toNat mid []).Within κ
            (((v2StateBounds w).maxBytes + 1) * κ AgentSite.bridgeStep) :=
        (splitExactBytesAccCosted_within AgentSite.bridgeStep κ
          hdr.payloadLength.toNat mid []).mono
          (Nat.mul_le_mul_right (κ AgentSite.bridgeStep) (Nat.add_le_add_right hPayLe 1))
      have hFinish : ∀ paySplit : Option (List UInt8 × List UInt8),
          (match paySplit with
          | none => CostedWith.op AgentSite.bridgeStep none
          | some (payload, tail) =>
            match (stateFormat cfg).decode payload with
            | some (st, []) => CostedWith.op AgentSite.bridgeStep (some (st, tail))
            | _ => CostedWith.op AgentSite.bridgeStep none).Within
              κ (κ AgentSite.bridgeStep) := by
        intro paySplit
        cases paySplit with
        | none => exact CostedWith.op_within AgentSite.bridgeStep none κ
        | some payFound =>
          obtain ⟨payload, tail⟩ := payFound
          dsimp only
          cases (stateFormat cfg).decode payload with
          | none => exact CostedWith.op_within AgentSite.bridgeStep none κ
          | some innerFound =>
            obtain ⟨st, innerRest⟩ := innerFound
            cases innerRest with
            | nil => exact CostedWith.op_within AgentSite.bridgeStep (some (st, tail)) κ
            | cons _ _ => exact CostedWith.op_within AgentSite.bridgeStep none κ
      refine (CostedWith.bind_within_all hSplit hFinish).mono ?_
      simp only [Nat.add_mul, Nat.one_mul]
      omega
  unfold v2EnvelopeDecodeCosted
  refine (CostedWith.bind_within_all
    (splitExactBytesAccCosted_within AgentSite.bridgeStep κ envelopeHeaderBytes bytes [])
    (fun _ => hTail)).mono ?_
  unfold envelopeHeaderBytes
  simp only [Nat.add_mul, Nat.one_mul]
  omega

private theorem v2EnvelopeBounds_maxBytes_add_three_le_maxEncodeSteps (w : WireInterface) :
    (v2StateBounds w).maxBytes + 27 ≤ (v2EnvelopeBounds w).maxEncodeSteps := by
  have hS := v2StateBounds_maxBytes_add_two_le_maxEncodeSteps w
  have hE :
      (v2EnvelopeBounds w).maxEncodeSteps =
        (envelopeHeaderBytes + 1) + ((v2StateBounds w).maxEncodeSteps + 2) +
          envelopeHeaderBytes + 1 := rfl
  unfold envelopeHeaderBytes at hE
  omega

private theorem v2EnvelopeBounds_maxBytes_add_three_le_maxDecodeSteps (w : WireInterface) :
    (v2StateBounds w).maxBytes + 27 ≤ (v2EnvelopeBounds w).maxDecodeSteps := by
  have hS := v2StateBounds_maxBytes_add_three_le_maxDecodeSteps w
  have hD :
      (v2EnvelopeBounds w).maxDecodeSteps =
        (envelopeHeaderBytes + 1) + ((v2StateBounds w).maxDecodeSteps + 4) + 1 := rfl
  unfold envelopeHeaderBytes at hD
  omega

def v2EnvelopeExactCodec (w : WireInterface) : ExactCodec (WireState w) AgentSite where
  format := v2EnvelopeFormat (AgentConfig.forWire w)
  exact := (v2EnvelopeBoundedExact w).exact
  budget :=
    { maxBytes := (v2EnvelopeBounds w).maxBytes
      encodeWorkBound := (v2EnvelopeBounds w).maxEncodeSteps
      decodeWorkBound := (v2EnvelopeBounds w).maxDecodeSteps
      memoryBoundBytes := (v2EnvelopeBounds w).maxHeapBytes }
  encodedBounded := (v2EnvelopeBoundedExact w).encodedBounded
  encodeCosted := v2EnvelopeEncodeCosted w
  decodeCosted := v2EnvelopeDecodeCosted w
  encodeMatches := v2EnvelopeEncodeCosted_val w
  decodeMatches := v2EnvelopeDecodeCosted_val w
  encodeWork κ := ((v2StateBounds w).maxBytes + 27) * κ AgentSite.bridgeStep
  decodeWork κ := ((v2StateBounds w).maxBytes + 27) * κ AgentSite.bridgeStep
  encodeWithin κ s := v2EnvelopeEncodeCosted_within w s κ
  decodeWithin κ bs := v2EnvelopeDecodeCosted_within w bs κ
  encodeUnitBound := by
    simpa only [Nat.mul_one] using v2EnvelopeBounds_maxBytes_add_three_le_maxEncodeSteps w
  decodeUnitBound := by
    simpa only [Nat.mul_one] using v2EnvelopeBounds_maxBytes_add_three_le_maxDecodeSteps w

theorem v2EnvelopeExactCodec_decode_nil_work (w : WireInterface) :
    ((v2EnvelopeExactCodec w).decodeCosted []).work (fun _ => 1) 2 := by
  have hNil : (admittedEnvelopeHeaderFormat (v2EnvelopeSpec (AgentConfig.forWire w))).decode [] =
      none := by
    cases h : (admittedEnvelopeHeaderFormat (v2EnvelopeSpec (AgentConfig.forWire w))).decode [] with
    | none => rfl
    | some found =>
      have hCan := (admittedEnvelopeHeaderFormat_boundedExact
        (v2EnvelopeSpec (AgentConfig.forWire w))).exact.canonical [] found.1 found.2 h
      have hLen := congrArg List.length hCan
      rw [List.length_nil, List.length_append, admittedEnvelopeHeaderFormat_encode_length] at hLen
      unfold envelopeHeaderBytes at hLen
      omega
  change (v2EnvelopeDecodeCosted w []).work (fun _ => 1) 2
  unfold v2EnvelopeDecodeCosted
  dsimp only
  rw [CostedWith.bind_work]
  refine ⟨1, 1,
    (splitExactBytesAccCosted_work AgentSite.bridgeStep (fun _ => 1)
      envelopeHeaderBytes [] [] 1).mpr (by simp),
    ?_, rfl⟩
  rw [hNil]
  exact (CostedWith.op_work AgentSite.bridgeStep none (fun _ => 1) 1).mpr rfl

theorem v2EnvelopeExactCodec_encodeDecode_roundtrip (w : WireInterface) (s : WireState w) :
    decodeState (AgentConfig.forWire w) ((v2EnvelopeExactCodec w).encodeCosted s).val = .ok s ∧
    ((v2EnvelopeExactCodec w).decodeCosted (encodeState (AgentConfig.forWire w) s)).val =
      some (s, []) := by
  refine ⟨?_, ?_⟩
  · change decodeState (AgentConfig.forWire w) (v2EnvelopeEncodeCosted w s).val = .ok s
    rw [v2EnvelopeEncodeCosted_val]
    exact v2Envelope_roundtrip (AgentConfig.forWire w) s
  · change (v2EnvelopeDecodeCosted w (encodeState (AgentConfig.forWire w) s)).val = some (s, [])
    rw [v2EnvelopeDecodeCosted_val]
    exact (decodeEnvelopeExact_ok_iff (v2EnvelopeSpec (AgentConfig.forWire w))
      (stateFormat (AgentConfig.forWire w)) (encodeState (AgentConfig.forWire w) s) s).mp
      (v2Envelope_roundtrip (AgentConfig.forWire w) s)

theorem v2WireFactory_factory_legal (w : WireInterface) :
    ∀ (state : WireState w) (percept : PolyPercept w.iface),
      PolyAction.Legal percept.available (v2WireFactory.step w state percept).1 :=
  v2WireFactory_legal w

def v2WireStepCosted (w : WireInterface) (state : WireState w)
    (percept : PolyPercept w.iface) :
    AgentCosted (PolyAction w.iface × WireState w) := do
  let res ← stepCosted (AgentConfig.forWire w) state percept.obs percept.reward
    percept.available percept.signals
  CostedWith.op AgentSite.stepClose (res.1, res.2.1)

theorem v2WireStepCosted_val_eq (w : WireInterface) (state : WireState w)
    (percept : PolyPercept w.iface) :
    (v2WireStepCosted w state percept).val = v2WireFactory.step w state percept := by
  unfold v2WireStepCosted
  rw [CostedWith.bind_val, CostedWith.op_val, v2WireFactory_step_eq, v2WireStep_eq_step]
  have hStep := step_eq_stepCosted_val (AgentConfig.forWire w) state
    percept.obs percept.reward percept.available percept.signals
  exact congrArg (fun r => (r.1, r.2.1)) hStep.symm

theorem v2WireStepCosted_work_iff (w : WireInterface) (state : WireState w)
    (percept : PolyPercept w.iface) (κ : CostsOf AgentSite) (n : Nat) :
    (v2WireStepCosted w state percept).work κ n ↔
      ∃ base,
        (stepCosted (AgentConfig.forWire w) state percept.obs percept.reward
          percept.available percept.signals).work κ base ∧
        n = base + κ AgentSite.stepClose := by
  unfold v2WireStepCosted
  rw [CostedWith.bind_work]
  constructor
  · rintro ⟨here, later, hHere, hLater, rfl⟩
    have hEq := (CostedWith.op_work AgentSite.stepClose _ κ later).mp hLater
    exact ⟨here, hHere, by rw [hEq]⟩
  · rintro ⟨base, hBase, rfl⟩
    exact ⟨base, κ AgentSite.stepClose, hBase,
      (CostedWith.op_work AgentSite.stepClose _ κ _).mpr rfl, rfl⟩

def v2WireStepWork (w : WireInterface) (κ : CostsOf AgentSite) : Nat :=
  v2StepWork (AgentConfig.forWire w) κ + κ AgentSite.stepClose

private theorem v2ForWire_updateRtuWork_unit_le (w : WireInterface) :
    updateRtuWork (AgentConfig.forWire w) (fun _ => 1) ≤ 3300 := by
  have hRtuBack : Acorn.DiagonalRtu.backwardWork (fun _ => 1) 8 32 ≤ 6 * (8 * 32) + 193 :=
    Acorn.DiagonalRtu.backwardWork_unit_bound 8 32
  have hGrad : rtuSeamGradWork (AgentConfig.forWire w) (fun _ => 1) = 139 := by
    unfold rtuSeamGradWork Acorn.V2.AmortizedPlanner.linearEvalWork
      Acorn.V2.LatentActionModel.affineWideWork Acorn.V2.LatentActionModel.dotProductWideWork
      Library.work Library.control Library.passes
    dsimp only [Function.comp_def, AgentConfig.forWire, AgentConfig.latentDim,
      AgentConfig.rtuFeatureDim]
  have hApply : applyRtuParamUpdateWork 8 32 (fun _ => 1) = 1093 := by
    unfold applyRtuParamUpdateWork Library.work Library.control Library.passes
    decide
  have hEq :
      updateRtuWork (AgentConfig.forWire w) (fun _ => 1) =
        rtuSeamGradWork (AgentConfig.forWire w) (fun _ => 1) +
          (Acorn.DiagonalRtu.backwardWork (fun _ => 1) 8 32 +
            applyRtuParamUpdateWork 8 32 (fun _ => 1)) := rfl
  rw [hEq, hGrad, hApply]
  generalize Acorn.DiagonalRtu.backwardWork (fun _ => 1) 8 32 = bw at hRtuBack ⊢
  omega

theorem v2WireStepWork_unit_le_envelope (w : WireInterface) :
    v2WireStepWork w (fun _ => 1) ≤ (v2WireFactory.envelope w).maxStepWorkUnits.toNat := by
  let cfg := AgentConfig.forWire w
  have hCslu := Acorn.Cslu.csluStepWork_forWire_le w
  have hOr2 := Acorn.Or2.Or2_polyWork_unit_linear w
  have hOr3 := Acorn.Or3.Or3_polyWork_unit_linear w
  have hsLe : Acorn.Or2.scalCountFor w ≤ w.iface.maxScalars := Nat.min_le_right _ _
  have hCoreRaw : Acorn.Or3.csluOr2Or3StepWork (fun _ => 1) w ≤
      Acorn.Or3.csluOr2Or3WireStepUnitWorkBound w := by
    unfold Acorn.Or3.csluOr2Or3StepWork Acorn.Or3.csluOr2Or3WireStepUnitWorkBound
    unfold Acorn.Cslu.csluStepWork Acorn.Cslu.csluWireStepUnitWorkBound at hCslu
    dsimp only at hOr2 hOr3 ⊢
    omega
  have hCore :
      csluOr2Or3StepSnapshotWork w (fun _ => 1) ≤
        1061000 * w.iface.maxTokens + 1000 * w.iface.maxScalars +
          115400 * w.iface.maxActions.word.toNat + 30076000 := by
    unfold Acorn.Or3.csluOr2Or3WireStepUnitWorkBound at hCoreRaw
    unfold csluOr2Or3StepSnapshotWork csluSnapshotToStateWork csluStateToSnapshotWork
      csluMapWork csluAdmitWork Acorn.V2.Agent.foldNatWork
    dsimp only [Function.comp_def]
    omega
  clear hCslu hOr2 hOr3 hsLe hCoreRaw
  have hRtuStep := Acorn.DiagonalRtu.linearStepWork_unit_bound cfg.rtuUnits cfg.obsDim
  have hChoose := AcornVerif.V2.SmdpOptionPlanner.smdpChooseOption_work_linear_in_params
    cfg.plannerConfig
  have hSmdp := AcornVerif.V2.SmdpOptionPlanner.smdpStep_work_linear_in_params cfg.plannerConfig
  have hBackLe :
      Acorn.V2.SmdpOptionPlanner.smdpPlanBackupsWorkBound cfg.planBudget
        cfg.plannerConfig.model.actionCount cfg.plannerConfig.model.latentDim (fun _ => 1) ≤
      Acorn.V2.SmdpOptionPlanner.smdpLearnAndPlanWorkBound cfg.plannerConfig (fun _ => 1) := by
    unfold Acorn.V2.SmdpOptionPlanner.smdpLearnAndPlanWorkBound
    change Acorn.V2.SmdpOptionPlanner.smdpPlanBackupsWorkBound cfg.plannerConfig.planBudget
      cfg.plannerConfig.model.actionCount cfg.plannerConfig.model.latentDim (fun _ => 1) ≤ _
    omega
  have hParam := AgentConfig.forWire_paramCount w
  have hModel :
      Acorn.V2.SmdpOptionPlanner.smdpParamCount cfg.plannerConfig =
        153 + 362 * w.iface.maxActions.word.toNat := by
    simp only [cfg, AgentConfig.forWire, AgentConfig.plannerConfig, AgentConfig.modelConfig,
      AgentConfig.latentDim, AgentConfig.rtuFeatureDim, AgentConfig.maxActions,
      Acorn.V2.SmdpOptionPlanner.smdpParamCount]
    omega
  rw [hModel] at hChoose hSmdp
  have hRtuU : cfg.rtuUnits = 8 := rfl
  have hObsD : cfg.obsDim = 32 := rfl
  have hOpt : cfg.optionCount = 4 := rfl
  have hGvf : cfg.gvfCount = 4 := rfl
  have hLat : cfg.latentDim = 16 := rfl
  have hAct : cfg.maxActions.word.toNat = w.iface.maxActions.word.toNat := rfl
  have hEnc :
      encodeAndRtuLatentWork cfg w.iface.maxTokens w.iface.maxScalars (fun _ => 1) ≤
        4 * w.iface.maxTokens + 4 * w.iface.maxScalars + 3000 := by
    unfold encodeAndRtuLatentWork encodeObsWork Library.work Library.control Library.passes
    dsimp only [Function.comp_def]
    rw [hRtuU, hObsD] at hRtuStep
    rw [hRtuU, hObsD, hLat]
    omega
  have hSig :
      defaultStepSignalsWork cfg (fun _ => 1) ≤
        2190 * w.iface.maxActions.word.toNat + 970 := by
    unfold defaultStepSignalsWork defaultTrackEventWork firstLegalActionWork
      Library.work Library.control Library.passes
    dsimp only [Function.comp_def]
    rw [hOpt, hAct]
    omega
  have hUpd : updateRtuWork cfg (fun _ => 1) ≤ 3300 := v2ForWire_updateRtuWork_unit_le w
  have hPlan :
      stepPlannerMaxWork cfg (fun _ => 1) ≤
        278020 * w.iface.maxActions.word.toNat + 125000 := by
    unfold stepPlannerMaxWork stepPlannerNoPrevWork stepPlannerWithPrevWork
      firstLegalActionWork Library.work Library.control Library.passes
    dsimp only [Function.comp_def]
    rw [hGvf, hAct]
    omega
  rw [v2Envelope_maxStepWorkUnits_eq w]
  unfold v2WireStepWork v2StepWork v2StepUnitWorkBound
  change (csluOr2Or3StepSnapshotWork w (fun _ => 1) +
    (encodeAndRtuLatentWork cfg w.iface.maxTokens w.iface.maxScalars (fun _ => 1) +
      (defaultStepSignalsWork cfg (fun _ => 1) + (stepPlannerMaxWork cfg (fun _ => 1) + 1)))) +
    1 + 1 ≤
    896 * cfg.paramCount + 1061006 * w.iface.maxTokens + 1006 * w.iface.maxScalars +
      110000 * cfg.maxActions.word.toNat + 30004096
  rw [hParam, hAct]
  omega

def v2WireCostedPolyAgent (w : WireInterface) (seed : UInt64) : CostedPolyAgent w.iface where
  agent := wireFactoryToPolyAgent v2WireFactory w seed (v2WireFactory_legal w)
  costSite := AgentSite
  stepCosted := v2WireStepCosted w
  stepMatches := v2WireStepCosted_val_eq w

theorem v2WireCostedPolyAgent_agent_eq (w : WireInterface) (seed : UInt64) :
    (v2WireCostedPolyAgent w seed).agent =
      wireFactoryToPolyAgent v2WireFactory w seed (v2WireFactory_legal w) :=
  rfl

theorem v2WireCostedPolyAgent_parametricWorkWithin (w : WireInterface) (seed : UInt64) :
    ParametricWorkWithin (v2WireCostedPolyAgent w seed) (v2WireStepWork w) := by
  intro κ s p n hWork
  rcases (v2WireStepCosted_work_iff w s p κ n).mp hWork with ⟨base, hBase, rfl⟩
  have hLe := v2StepCosted_within (AgentConfig.forWire w) s p.obs p.reward p.available p.signals
    κ base hBase
  unfold v2WireStepWork
  omega

theorem v2WireCostedPolyAgent_workWithin_envelope (w : WireInterface) (seed : UInt64) :
    WorkWithin (v2WireCostedPolyAgent w seed)
      (v2WireFactory.envelope w).maxStepWorkUnits.toNat :=
  (v2WireCostedPolyAgent_parametricWorkWithin w seed).toWorkWithin
    (v2WireStepWork_unit_le_envelope w)

def v2WirePolyWorkAgent (w : WireInterface) (seed : UInt64) : PolyWorkAgent w.iface where
  toCostedPolyAgent := v2WireCostedPolyAgent w seed
  maxWorkPerStep := (v2WireFactory.envelope w).maxStepWorkUnits.toNat
  workWithin := v2WireCostedPolyAgent_workWithin_envelope w seed

def v2WirePolyResourceBudget (w : WireInterface) : PolyResourceBudget where
  maxBytes := (v2StateBounds w).maxBytes
  maxEncodeWork := (v2StateBounds w).maxEncodeSteps
  maxDecodeWork := (v2StateBounds w).maxDecodeSteps
  maxMemoryBytes := (v2StateBounds w).maxHeapBytes
  maxWorkPerStep := (v2WireFactory.envelope w).maxStepWorkUnits.toNat

def v2WireEnvelopePolyResourceBudget (w : WireInterface) : PolyResourceBudget where
  maxBytes := (v2EnvelopeBounds w).maxBytes
  maxEncodeWork := (v2EnvelopeBounds w).maxEncodeSteps
  maxDecodeWork := (v2EnvelopeBounds w).maxDecodeSteps
  maxMemoryBytes := (v2EnvelopeBounds w).maxHeapBytes
  maxWorkPerStep := (v2WireFactory.envelope w).maxStepWorkUnits.toNat

theorem v2WireCostedPolyAgent_codecWithin (w : WireInterface) (seed : UInt64) :
    PolyCodecWithin (v2WireCostedPolyAgent w seed).agent
      (v2StateBounds w).maxBytes (v2StateBounds w).maxEncodeSteps
      (v2StateBounds w).maxDecodeSteps (v2StateBounds w).maxHeapBytes :=
  ⟨AgentSite, v2StateExactCodec w, le_rfl, le_rfl, le_rfl, le_rfl,
    (v2StateBounds w).bytesLeHeap⟩

theorem v2WireCostedPolyAgent_envelopeCodecWithin (w : WireInterface) (seed : UInt64) :
    PolyCodecWithin (v2WireCostedPolyAgent w seed).agent
      (v2EnvelopeBounds w).maxBytes (v2EnvelopeBounds w).maxEncodeSteps
      (v2EnvelopeBounds w).maxDecodeSteps (v2EnvelopeBounds w).maxHeapBytes :=
  ⟨AgentSite, v2EnvelopeExactCodec w, le_rfl, le_rfl, le_rfl, le_rfl,
    (v2EnvelopeBounds w).bytesLeHeap⟩

theorem v2WireCostedPolyAgent_resourceBounded (w : WireInterface) (seed : UInt64) :
    ResourceBoundedPolyAgent (v2WireCostedPolyAgent w seed) (v2WirePolyResourceBudget w) :=
  ⟨v2WireCostedPolyAgent_codecWithin w seed, v2WireCostedPolyAgent_workWithin_envelope w seed⟩

theorem v2WireCostedPolyAgent_envelopeResourceBounded (w : WireInterface) (seed : UInt64) :
    ResourceBoundedPolyAgent (v2WireCostedPolyAgent w seed)
      (v2WireEnvelopePolyResourceBudget w) :=
  ⟨v2WireCostedPolyAgent_envelopeCodecWithin w seed,
    v2WireCostedPolyAgent_workWithin_envelope w seed⟩

theorem v2WireCostedPolyAgent_memoryBitsWithin_tight (w : WireInterface) (seed : UInt64) :
    MemoryBitsWithin (v2WireCostedPolyAgent w seed).agent (v2StateBitsTight w) :=
  (v2WireCostedPolyAgent_resourceBounded w seed).memoryBitsWithin_tight

theorem v2WireCostedPolyAgent_envelopeMemoryBitsWithin_tight (w : WireInterface) (seed : UInt64) :
    MemoryBitsWithin (v2WireCostedPolyAgent w seed).agent (v2EnvelopeBitsTight w) :=
  (v2WireCostedPolyAgent_envelopeResourceBounded w seed).memoryBitsWithin_tight

private theorem bind_work_ge_add_v2 {σ α β : Type} {a : CostedWith σ α}
    {b : α → CostedWith σ β} {κ : CostsOf σ} {lo1 lo2 n : Nat}
    (hWork : (CostedWith.bind a b).work κ n)
    (hLo1 : ∀ m, a.work κ m → lo1 ≤ m) (hLo2 : ∀ m, (b a.val).work κ m → lo2 ≤ m) :
    lo1 + lo2 ≤ n := by
  rw [← CostedWith.bind_eq, CostedWith.bind_work] at hWork
  rcases hWork with ⟨here, later, hA, hB, rfl⟩
  exact Nat.add_le_add (hLo1 here hA) (hLo2 later hB)

private theorem bind_work_ge_right_v2 {σ α β : Type} {a : CostedWith σ α}
    {b : α → CostedWith σ β} {κ : CostsOf σ} {lo n : Nat}
    (hWork : (CostedWith.bind a b).work κ n) (hLo : ∀ m, (b a.val).work κ m → lo ≤ m) :
    lo ≤ n := by
  rw [← CostedWith.bind_eq, CostedWith.bind_work] at hWork
  rcases hWork with ⟨here, later, _, hB, rfl⟩
  exact Nat.le_trans (hLo later hB) (Nat.le_add_left later here)

private theorem mapSite_work_iff_v2 {σ τ α : Type} (f : σ → τ) (c : CostedWith σ α)
    (κ : CostsOf τ) (n : Nat) :
    (c.mapSite f).work κ n ↔ c.work (fun s => κ (f s)) n := by
  obtain ⟨m1, hm1, hu1⟩ := (c.mapSite f).single κ
  obtain ⟨m2, hm2, hu2⟩ := c.single (fun s => κ (f s))
  have hLe1 : m1 ≤ m2 :=
    (CostedWith.mapSite_within_iff f c κ m2).mpr (fun k hk => Nat.le_of_eq (hu2 k hk)) m1 hm1
  have hLe2 : m2 ≤ m1 :=
    (CostedWith.mapSite_within_iff f c κ m1).mp (fun k hk => Nat.le_of_eq (hu1 k hk)) m2 hm2
  have hEq : m1 = m2 := Nat.le_antisymm hLe1 hLe2
  constructor
  · intro h
    have hn : n = m2 := (hu1 n h).trans hEq
    rwa [hn]
  · intro h
    have hn : n = m1 := (hu2 n h).trans hEq.symm
    rwa [hn]

private theorem op_unit_work_ge_one {σ α : Type} (s : σ) (a : α) (m : Nat)
    (h : (CostedWith.op s a).work (fun _ => 1) m) : 1 ≤ m := by
  rw [(CostedWith.op_work s a (fun _ => 1) m).mp h]

private theorem foldNatRecCosted_unit_work_ge {α : Type} :
    ∀ (rem i : Nat) (acc : α)
      (f : α → Nat → CostedWith Acorn.R2A2Cap.R2A2CapSite α) (bodyMin : Nat),
      (∀ a k m, (f a k).work (fun _ => 1) m → bodyMin ≤ m) →
      ∀ n, (Acorn.R2A2Cap.foldNatRecCosted rem i acc f).work (fun _ => 1) n →
        rem * (1 + bodyMin) + 1 ≤ n
  | 0, _, _, _, _, _, n, hWork => by
    unfold Acorn.R2A2Cap.foldNatRecCosted at hWork
    simpa only [Nat.zero_mul, Nat.zero_add] using op_unit_work_ge_one _ _ _ hWork
  | rem + 1, i, acc, f, bodyMin, hf, n, hWork => by
    unfold Acorn.R2A2Cap.foldNatRecCosted at hWork
    rcases (CostedWith.charge_work Acorn.R2A2Cap.R2A2CapSite.visit _ (fun _ => 1) n).mp hWork with
      ⟨later, hBind, hN⟩
    have hPair := bind_work_ge_add_v2 hBind (hf acc i)
      (foldNatRecCosted_unit_work_ge rem (i + 1) _ f bodyMin hf)
    rw [hN, Nat.succ_mul]
    omega

private theorem mapVecToArrCosted_unit_work_ge {α β : Type} (f : α → β) (fallback : β)
    {k : Nat} (v : Vector α k) (n : Nat)
    (hWork : (mapVecToArrCosted f fallback v).work (fun _ => 1) n) :
    2 * k + 1 ≤ n := by
  unfold mapVecToArrCosted Acorn.R2A2Cap.foldNatCosted at hWork
  rw [mapSite_work_iff_v2] at hWork
  have hF := foldNatRecCosted_unit_work_ge k 0 _ _ 1
    (fun _ _ m hm => op_unit_work_ge_one _ _ _ hm) n hWork
  omega

private theorem bind_vec_work_ge {α β γ : Type} {f : α → β} {fb : β} {k : Nat}
    {v : Vector α k} {b : Array β → AgentCosted γ} {lo n : Nat}
    (h : (CostedWith.bind (mapVecToArrCosted f fb v) b).work (fun _ => 1) n)
    (hRest : ∀ m, (b (mapVecToArrCosted f fb v).val).work (fun _ => 1) m → lo ≤ m) :
    (2 * k + 1) + lo ≤ n :=
  bind_work_ge_add_v2 h (mapVecToArrCosted_unit_work_ge f fb v) hRest

private theorem recToStateCosted_unit_work_ge (r : Acorn.Cslu.RecSnapshot) (m : Nat)
    (hm : (recToStateCosted r).work (fun _ => 1) m) : 5018 ≤ m := by
  have hp : ∀ k, (recParamsToStateCosted r.1.1).work (fun _ => 1) k → 1093 ≤ k := by
    intro k hk
    unfold recParamsToStateCosted at hk
    have h := bind_vec_work_ge hk fun _ hk => bind_vec_work_ge hk fun _ hk =>
      bind_vec_work_ge hk fun _ hk => bind_vec_work_ge hk fun _ hk => op_unit_work_ge_one _ _ _ hk
    dsimp only [Acorn.Cslu.csluMemUnits, Acorn.Cslu.csluMemSlots] at h
    omega
  have ht : ∀ k, (recTracesToStateCosted r.1.2).work (fun _ => 1) k → 2185 ≤ k := by
    intro k hk
    unfold recTracesToStateCosted at hk
    have h := bind_vec_work_ge hk fun _ hk => bind_vec_work_ge hk fun _ hk =>
      bind_vec_work_ge hk fun _ hk => bind_vec_work_ge hk fun _ hk =>
      bind_vec_work_ge hk fun _ hk => bind_vec_work_ge hk fun _ hk =>
      bind_vec_work_ge hk fun _ hk => bind_vec_work_ge hk fun _ hk => op_unit_work_ge_one _ _ _ hk
    dsimp only [Acorn.Cslu.csluMemUnits, Acorn.Cslu.csluMemSlots] at h
    omega
  have hd : ∀ k, (recDynToStateCosted r.2.1).work (fun _ => 1) k → 199 ≤ k := by
    intro k hk
    unfold recDynToStateCosted at hk
    have h := bind_vec_work_ge hk fun _ hk => bind_vec_work_ge hk fun _ hk =>
      bind_vec_work_ge hk fun _ hk => bind_vec_work_ge hk fun _ hk =>
      bind_vec_work_ge hk fun _ hk => bind_vec_work_ge hk fun _ hk => op_unit_work_ge_one _ _ _ hk
    dsimp only [Acorn.Cslu.csluMemUnits] at h
    omega
  have hw : ∀ k, (recWiringToStateCosted r.2.2).work (fun _ => 1) k → 1540 ≤ k := by
    intro k hk
    unfold recWiringToStateCosted at hk
    have h := bind_vec_work_ge hk fun _ hk => bind_vec_work_ge hk fun _ hk =>
      bind_vec_work_ge hk fun _ hk => op_unit_work_ge_one _ _ _ hk
    dsimp only [Acorn.Cslu.csluMemSlots] at h
    omega
  unfold recToStateCosted at hm
  have hAll := bind_work_ge_add_v2 hm hp fun _ hm => bind_work_ge_add_v2 hm ht fun _ hm =>
    bind_work_ge_add_v2 hm hd fun _ hm => bind_work_ge_add_v2 hm hw fun _ hm =>
      op_unit_work_ge_one _ _ _ hm
  clear r hp ht hd hw hm
  omega

private theorem propToStateCosted_unit_work_ge {actCount : Nat}
    (p : Acorn.Cslu.ProposerSnapshot actCount) (m : Nat)
    (hm : (propToStateCosted p).work (fun _ => 1) m) :
    518 * actCount + 1529 ≤ m := by
  have htr : ∀ k, (propTracesToStateCosted p.1.1).work (fun _ => 1) k →
      512 * actCount + 392 ≤ k := by
    intro k hk
    unfold propTracesToStateCosted at hk
    have h := bind_vec_work_ge hk fun _ hk => bind_vec_work_ge hk fun _ hk =>
      bind_vec_work_ge hk fun _ hk => bind_vec_work_ge hk fun _ hk =>
      bind_vec_work_ge hk fun _ hk => bind_vec_work_ge hk fun _ hk =>
      bind_vec_work_ge hk fun _ hk => op_unit_work_ge_one _ _ _ hk
    dsimp only [Acorn.Cslu.csluObsDim] at h
    exact Nat.le_trans (by omega) h
  have hv : ∀ k, (propVarToStateCosted p.1.2).work (fun _ => 1) k → 646 ≤ k := by
    intro k hk
    unfold propVarToStateCosted at hk
    have h := bind_vec_work_ge hk fun _ hk => bind_vec_work_ge hk fun _ hk =>
      bind_vec_work_ge hk fun _ hk => bind_vec_work_ge hk fun _ hk =>
      bind_vec_work_ge hk fun _ hk => op_unit_work_ge_one _ _ _ hk
    dsimp only [Acorn.Cslu.csluObsDim] at h
    exact Nat.le_trans (by omega) h
  have htd : ∀ k, (propTdToStateCosted p.2.1).work (fun _ => 1) k → 6 * actCount + 4 ≤ k := by
    intro k hk
    unfold propTdToStateCosted at hk
    have h := bind_vec_work_ge hk fun _ hk => bind_vec_work_ge hk fun _ hk =>
      bind_vec_work_ge hk fun _ hk => op_unit_work_ge_one _ _ _ hk
    exact Nat.le_trans (by omega) h
  have hsc : ∀ k, (propScoresToStateCosted p.2.2).work (fun _ => 1) k → 486 ≤ k := by
    intro k hk
    unfold propScoresToStateCosted at hk
    have h := bind_vec_work_ge hk fun _ hk => bind_vec_work_ge hk fun _ hk =>
      bind_vec_work_ge hk fun _ hk => bind_vec_work_ge hk fun _ hk =>
      bind_vec_work_ge hk fun _ hk => op_unit_work_ge_one _ _ _ hk
    dsimp only [Acorn.Cslu.csluObsDim, Acorn.Cslu.csluTopChans, Acorn.Cslu.csluTopVar] at h
    exact Nat.le_trans (by omega) h
  unfold propToStateCosted at hm
  have hAll : (512 * actCount + 392) + (646 + ((6 * actCount + 4) + (486 + 1))) ≤ m :=
    bind_work_ge_add_v2 hm htr fun _ hm => bind_work_ge_add_v2 hm hv fun _ hm =>
      bind_work_ge_add_v2 hm htd fun _ hm => bind_work_ge_add_v2 hm hsc fun _ hm =>
        op_unit_work_ge_one _ _ _ hm
  have hSum : 518 * actCount + 1529 ≤
      (512 * actCount + 392) + (646 + ((6 * actCount + 4) + (486 + 1))) := by
    clear p htr hv htd hsc hm hAll
    omega
  exact Nat.le_trans hSum hAll

def v2CoreSnapshotMinStepUnitWorkFor (w : WireInterface) : Nat :=
  10614 + 1678 * w.iface.maxActions.word.toNat

def v2CoreSnapshotMinStepUnitWork : Nat := 12292

theorem csluSnapshotToStateCosted_unit_work_ge_for (w : WireInterface)
    (csluCfg : Acorn.Cslu.Config) (snap : Acorn.Cslu.CsluSnapshot w) (n : Nat)
    (hWork : (csluSnapshotToStateCosted w csluCfg snap).work (fun _ => 1) n) :
    10613 + 1678 * w.iface.maxActions.word.toNat ≤ n := by
  have hSp : ∀ m, (sparseToParamsCosted snap.sparse).work (fun _ => 1) m → 2438 ≤ m := by
    intro m hm
    unfold sparseToParamsCosted at hm
    have h := bind_vec_work_ge hm fun _ hm => bind_vec_work_ge hm fun _ hm =>
      bind_vec_work_ge hm fun _ hm => bind_vec_work_ge hm fun _ hm =>
      bind_vec_work_ge hm fun _ hm => op_unit_work_ge_one _ _ _ hm
    dsimp only [Acorn.R2A2Cap.r2a2CapSparseCount, Acorn.R2A2Cap.r2a2CapBankSize] at h
    omega
  have hCr : ∀ m, (crossToStateCosted snap.cross).work (fun _ => 1) m → 1091 ≤ m := by
    intro m hm
    unfold crossToStateCosted at hm
    have h := bind_vec_work_ge hm fun _ hm => bind_vec_work_ge hm fun _ hm =>
      op_unit_work_ge_one _ _ _ hm
    dsimp only [Acorn.Cslu.csluHalfBank, Acorn.R2A2Cap.r2a2CapSparseCount] at h
    omega
  have hHd : ∀ m, (readoutToParamsCosted snap.head).work (fun _ => 1) m →
      1032 * w.iface.maxActions.word.toNat + 13 ≤ m := by
    intro m hm
    unfold readoutToParamsCosted at hm
    have h := bind_vec_work_ge hm fun _ hm => bind_vec_work_ge hm fun _ hm =>
      bind_vec_work_ge hm fun _ hm => bind_vec_work_ge hm fun _ hm =>
      bind_vec_work_ge hm fun _ hm => bind_vec_work_ge hm fun _ hm =>
      bind_vec_work_ge hm fun _ hm => bind_vec_work_ge hm fun _ hm =>
      bind_vec_work_ge hm fun _ hm => bind_vec_work_ge hm fun _ hm =>
      bind_vec_work_ge hm fun _ hm => bind_vec_work_ge hm fun _ hm => op_unit_work_ge_one _ _ _ hm
    dsimp only [Acorn.R2A2Cap.r2a2CapObsDim, Acorn.R2A2Cap.r2a2CapBankSize] at h
    omega
  have hMh : ∀ m, (memHeadToStateCosted snap.memHead).work (fun _ => 1) m →
      128 * w.iface.maxActions.word.toNat + 5 ≤ m := by
    intro m hm
    unfold memHeadToStateCosted at hm
    have h := bind_vec_work_ge hm fun _ hm => bind_vec_work_ge hm fun _ hm =>
      bind_vec_work_ge hm fun _ hm => bind_vec_work_ge hm fun _ hm => op_unit_work_ge_one _ _ _ hm
    dsimp only [Acorn.Cslu.csluMemUnits] at h
    omega
  have hSt : ∀ m, (statsToUnitStatsCosted snap.stats).work (fun _ => 1) m → 517 ≤ m := by
    intro m hm
    unfold statsToUnitStatsCosted at hm
    have h := bind_vec_work_ge hm fun _ hm => bind_vec_work_ge hm fun _ hm =>
      bind_vec_work_ge hm fun _ hm => bind_vec_work_ge hm fun _ hm => op_unit_work_ge_one _ _ _ hm
    dsimp only [Acorn.R2A2Cap.r2a2CapBankSize] at h
    omega
  have hPrev : ∀ m, (optCsluPrevToRecordCosted snap.prev).work (fun _ => 1) m → 1 ≤ m := by
    intro m hm
    unfold optCsluPrevToRecordCosted at hm
    rcases hP : snap.prev with _ | p
    · rw [hP] at hm
      exact op_unit_work_ge_one _ _ _ hm
    · rw [hP] at hm
      exact bind_work_ge_right_v2 hm (op_unit_work_ge_one _ _)
  unfold csluSnapshotToStateCosted at hWork
  have hAll := bind_work_ge_add_v2 hWork hSp fun _ hm => bind_work_ge_add_v2 hm hCr fun _ hm =>
    bind_work_ge_add_v2 hm hHd fun _ hm => bind_work_ge_add_v2 hm hMh fun _ hm =>
    bind_work_ge_add_v2 hm hSt fun _ hm =>
    bind_work_ge_add_v2 hm (recToStateCosted_unit_work_ge snap.mem) fun _ hm =>
    bind_work_ge_add_v2 hm (propToStateCosted_unit_work_ge snap.prop) fun _ hm =>
    bind_work_ge_add_v2 hm hPrev fun _ hm => op_unit_work_ge_one _ _ _ hm
  clear snap csluCfg hSp hCr hHd hMh hSt hPrev hWork
  omega

theorem csluOr2Or3StepSnapshotCosted_unit_work_ge_for (w : WireInterface)
    (csluCfg : Acorn.Cslu.Config) (snap : Acorn.Cslu.CsluSnapshot w)
    (or2 : { s : Acorn.Or2.Or2State // Acorn.Or2.Or2WellFormed w s })
    (or3 : { s : Acorn.Or3.Or3State // Acorn.Or3.Or3WellFormed w s })
    (percept : PolyPercept w.iface) (n : Nat)
    (hWork : (csluOr2Or3StepSnapshotCosted w csluCfg snap or2 or3 percept).work (fun _ => 1) n) :
    v2CoreSnapshotMinStepUnitWorkFor w ≤ n := by
  unfold csluOr2Or3StepSnapshotCosted at hWork
  have hAll := bind_work_ge_add_v2 hWork
    (csluSnapshotToStateCosted_unit_work_ge_for w csluCfg snap)
    (fun _ hm =>
      bind_work_ge_right_v2 hm fun _ hm =>
        bind_work_ge_right_v2 hm fun k hk => by
          have hEq := (CostedWith.op_work AgentSite.bridgeStep _ (fun _ => 1) k).mp hk
          exact Nat.le_of_eq hEq.symm)
  unfold v2CoreSnapshotMinStepUnitWorkFor
  omega

theorem csluOr2Or3StepSnapshotCosted_unit_work_ge (w : WireInterface)
    (csluCfg : Acorn.Cslu.Config) (snap : Acorn.Cslu.CsluSnapshot w)
    (or2 : { s : Acorn.Or2.Or2State // Acorn.Or2.Or2WellFormed w s })
    (or3 : { s : Acorn.Or3.Or3State // Acorn.Or3.Or3WellFormed w s })
    (percept : PolyPercept w.iface) (n : Nat)
    (hWork : (csluOr2Or3StepSnapshotCosted w csluCfg snap or2 or3 percept).work (fun _ => 1) n) :
    v2CoreSnapshotMinStepUnitWork ≤ n := by
  have hFor := csluOr2Or3StepSnapshotCosted_unit_work_ge_for w csluCfg snap or2 or3 percept n hWork
  have hPos : 0 < w.iface.maxActions.word.toNat := w.iface.maxActions.positive
  unfold v2CoreSnapshotMinStepUnitWork v2CoreSnapshotMinStepUnitWorkFor at *
  omega

theorem v2WireStepCosted_unit_work_pos (w : WireInterface) (state : WireState w)
    (percept : PolyPercept w.iface) (n : Nat)
    (hWork : (v2WireStepCosted w state percept).work (fun _ => 1) n) :
    1 ≤ n := by
  rcases (v2WireStepCosted_work_iff w state percept (fun _ => 1) n).mp hWork with ⟨base, _, rfl⟩
  omega

theorem v2WireCostedPolyAgent_not_workWithin_of_stepFloor (w : WireInterface) (seed : UInt64)
    {minStepWork budget : Nat}
    (hStepFloor : ∀ (state : WireState w) (percept : PolyPercept w.iface) (n : Nat),
      (stepCosted (AgentConfig.forWire w) state percept.obs percept.reward
        percept.available percept.signals).work (fun _ => 1) n → minStepWork ≤ n)
    (hLt : budget < minStepWork + 1) :
    ¬ WorkWithin (v2WireCostedPolyAgent w seed) budget := by
  have hOf : ∀ (s0 : (v2WireCostedPolyAgent w seed).agent.Memory) (p0 : PolyPercept w.iface),
      ¬ WorkWithin (v2WireCostedPolyAgent w seed) budget := by
    intro s0 p0
    obtain ⟨n, hWork, _⟩ :=
      ((v2WireCostedPolyAgent w seed).stepCosted s0 p0).single (fun _ => 1)
    rcases (v2WireStepCosted_work_iff w s0 p0 (fun _ => 1) n).mp hWork with ⟨base, hBase, rfl⟩
    have hGe := hStepFloor s0 p0 base hBase
    exact WorkWithin.not_of_witness s0 p0 hWork (by omega)
  exact hOf (v2WireCostedPolyAgent w seed).agent.initial (defaultPolyPercept w.iface)

theorem v2WireCostedPolyAgent_not_workWithin_zero (w : WireInterface) (seed : UInt64) :
    ¬ WorkWithin (v2WireCostedPolyAgent w seed) 0 :=
  v2WireCostedPolyAgent_not_workWithin_of_stepFloor w seed (minStepWork := 0)
    (fun _ _ _ _ => Nat.zero_le _) Nat.zero_lt_one

theorem v2WireCostedPolyAgent_codec_admitted_zeroWork_refused (w : WireInterface) (seed : UInt64) :
    PolyCodecWithin (v2WireCostedPolyAgent w seed).agent
      (v2StateBounds w).maxBytes (v2StateBounds w).maxEncodeSteps
      (v2StateBounds w).maxDecodeSteps (v2StateBounds w).maxHeapBytes ∧
    MemoryBitsWithin (v2WireCostedPolyAgent w seed).agent (v2StateBitsTight w) ∧
    ¬ WorkWithin (v2WireCostedPolyAgent w seed) 0 ∧
    ∀ (maxBytes maxEnc maxDec maxMem : Nat),
      ¬ ResourceBoundedPolyAgent (v2WireCostedPolyAgent w seed)
        ⟨maxBytes, maxEnc, maxDec, maxMem, 0⟩ :=
  ⟨v2WireCostedPolyAgent_codecWithin w seed,
    v2WireCostedPolyAgent_memoryBitsWithin_tight w seed,
    v2WireCostedPolyAgent_not_workWithin_zero w seed,
    fun _ _ _ _ hRes => v2WireCostedPolyAgent_not_workWithin_zero w seed hRes.2⟩

def runV2WireCheckpointedTrace (w : WireInterface) :
    WireState w → List (PolyPercept w.iface) → List (PolyAction w.iface) × WireState w
  | s, [] => ([], resumeState (AgentConfig.forWire w) s)
  | s, p :: ps =>
    let restored := resumeState (AgentConfig.forWire w) s
    let out := v2WireFactory.step w restored p
    let rest := runV2WireCheckpointedTrace w out.2 ps
    (out.1 :: rest.1, rest.2)

theorem v2Wire_checkpoint_resume_trace_eq_from (w : WireInterface)
    (ps : List (PolyPercept w.iface)) :
    ∀ s : WireState w,
      runV2WireCheckpointedTrace w s ps = runFactoryTrace v2WireFactory w s ps := by
  induction ps with
  | nil =>
    intro s
    unfold runV2WireCheckpointedTrace runFactoryTrace
    rw [resumeState_eq (AgentConfig.forWire w) s]
  | cons p ps ih =>
    intro s
    unfold runV2WireCheckpointedTrace runFactoryTrace
    dsimp only
    rw [resumeState_eq (AgentConfig.forWire w) s, ih (v2WireFactory.step w s p).2]

theorem v2Wire_checkpoint_resume_trace_eq (w : WireInterface) (seed : UInt64)
    (ps : List (PolyPercept w.iface)) :
    runV2WireCheckpointedTrace w (v2WireFactory.init w seed) ps =
      runFactoryTrace v2WireFactory w (v2WireFactory.init w seed) ps :=
  v2Wire_checkpoint_resume_trace_eq_from w ps (v2WireFactory.init w seed)

theorem v2WireCostedPolyAgent_resume_roundtrip_eq (w : WireInterface) (seed : UInt64)
    (s : WireState w) :
    (v2WireCostedPolyAgent w seed).resume (resumeState (AgentConfig.forWire w) s) =
      (v2WireCostedPolyAgent w seed).resume s := by
  rw [resumeState_eq (AgentConfig.forWire w) s]

def v2WireTenDoorBeyondCapacity (margin : Nat) :
    BeyondCapacity r2a2CapTenDoorClass r2a2CapTenDoorGoals 1
      (v2StateBitsTight r2a2CapTenDoorWire + margin)
      (v2StateBitsTight r2a2CapTenDoorWire) margin :=
  tenDoorBeyondCapacityOfBits (v2StateBitsTight r2a2CapTenDoorWire) margin

theorem v2WireTenDoor_resourceBoundedKernel_tight (seed : UInt64) :
    ResourceBoundedKernelAgent
      (v2WireCostedPolyAgent r2a2CapTenDoorWire seed).toKernel
      ⟨v2StateBitsTight r2a2CapTenDoorWire,
        (v2WireFactory.envelope r2a2CapTenDoorWire).maxStepWorkUnits.toNat⟩ :=
  ⟨polyCodecWithin_toKernel_memoryWithin_tight
      (v2WireCostedPolyAgent_codecWithin r2a2CapTenDoorWire seed),
    CostedPolyAgent.toKernel_workWithin
      (v2WireCostedPolyAgent_workWithin_envelope r2a2CapTenDoorWire seed)⟩

theorem v2WireFactory_tenDoor_beyondCapacity_unsolved_tight (seed : UInt64)
    (margin cycle : Nat) :
    ∃ assignment : Fin (v2StateBitsTight r2a2CapTenDoorWire + margin + 1) → Fin 10,
      (∀ slot, assignment slot ∈ (v2WireTenDoorBeyondCapacity margin).members) ∧
      ¬ ∀ slot,
        SolvesSlot r2a2CapTenDoorClass r2a2CapTenDoorGoals 1
          (v2StateBitsTight r2a2CapTenDoorWire + margin) assignment
          (wireFactoryToPolyAgent v2WireFactory r2a2CapTenDoorWire seed
            (v2WireFactory_legal r2a2CapTenDoorWire)).toKernel
          cycle slot :=
  beyondCapacity_unsolved_resourceBounded (v2WireTenDoorBeyondCapacity margin)
    (v2WireCostedPolyAgent r2a2CapTenDoorWire seed).toKernel le_rfl
    (v2WireTenDoor_resourceBoundedKernel_tight seed) cycle

theorem v2WireFactory_tenDoor_beyondCapacity_solved_bound_tight (seed : UInt64)
    (margin cycle : Nat)
    (solved : Finset (Fin (v2StateBitsTight r2a2CapTenDoorWire + margin + 1) → Fin 10))
    (each : ∀ assignment ∈ solved, ∀ slot,
      SolvesSlot r2a2CapTenDoorClass r2a2CapTenDoorGoals 1
        (v2StateBitsTight r2a2CapTenDoorWire + margin) assignment
        (wireFactoryToPolyAgent v2WireFactory r2a2CapTenDoorWire seed
          (v2WireFactory_legal r2a2CapTenDoorWire)).toKernel cycle slot) :
    solved.card ≤ 2 ^ (v2StateBitsTight r2a2CapTenDoorWire) *
        1 ^ (v2StateBitsTight r2a2CapTenDoorWire + margin + 1) ∧
      2 ^ margin * solved.card <
        10 ^ (v2StateBitsTight r2a2CapTenDoorWire + margin + 1) := by
  have hB := beyondCapacity_solved_bound_resourceBounded
    (v2WireTenDoorBeyondCapacity margin)
    (v2WireCostedPolyAgent r2a2CapTenDoorWire seed).toKernel le_rfl
    (v2WireTenDoor_resourceBoundedKernel_tight seed) cycle solved each
  have hCard : (v2WireTenDoorBeyondCapacity margin).members.card = 10 := by
    change (Finset.univ : Finset (Fin 10)).card = 10
    exact Fintype.card_fin 10
  have hCov : (v2WireTenDoorBeyondCapacity margin).cover = 1 := rfl
  rw [hCard, hCov] at hB
  exact hB

theorem v2WireFactory_twoStep_reward_adapts (w : WireInterface)
    (hTwo : 2 ≤ w.iface.maxActions.word.toNat) :
    let s0 := v2WireFactory.init w csluGreedySeed
    let s1 := (v2WireFactory.step w s0 (r2a2CapEmptyPercept w .zero)).2
    let s2Pos := (v2WireFactory.step w s1 (r2a2CapEmptyPercept w Binary32.one)).2
    let s2Neg := (v2WireFactory.step w s1 (r2a2CapEmptyPercept w Binary32.one.negate)).2
    (v2WireFactory.step w s2Pos (r2a2CapEmptyPercept w .zero)).1 ≠
      (v2WireFactory.step w s2Neg (r2a2CapEmptyPercept w .zero)).1 :=
  (v2WireFactory_twoStep_reward_adapts_via_csluOr2Or3 w hTwo).1

theorem v2WireCostedPolyAgent_twoStepRewardAdaptScore (w : WireInterface)
    (hTwo : 2 ≤ w.iface.maxActions.word.toNat) :
    twoStepRewardAdaptScore w (v2WireCostedPolyAgent w csluGreedySeed).agent = 1 :=
  (v2WireFactory_twoStep_reward_adapts_via_csluOr2Or3 w hTwo).2

def v2WireWorkClass (w : WireInterface) (hTwo : 2 ≤ w.iface.maxActions.word.toNat) :
    CostedPolyClass w.iface where
  Code := Option Bool
  decode
    | none => v2WireCostedPolyAgent w csluGreedySeed
    | some choice => constChoiceWorkAgent hTwo choice

theorem v2WireWorkClass_tight_inhabited (w : WireInterface)
    (hTwo : 2 ≤ w.iface.maxActions.word.toNat) (choice : Bool)
    {tightWork : Nat} (hTightLo : 1 ≤ tightWork) :
    WithinCostedPolyClass (v2WireWorkClass w hTwo)
      ⟨(v2StateBounds w).maxBytes, (v2StateBounds w).maxEncodeSteps,
        (v2StateBounds w).maxDecodeSteps, (v2StateBounds w).maxHeapBytes,
        tightWork⟩
      (constChoiceWorkAgent hTwo choice) := by
  have hBytes : 1 ≤ (v2StateBounds w).maxBytes := by
    rw [v2StateBounds_maxBytes_eq w]
    unfold v2StateMaxPayloadBytes
    omega
  have hEnc : 1 ≤ (v2StateBounds w).maxEncodeSteps :=
    Nat.le_trans hBytes (v2StateBounds w).encodeNonTrivial
  have hDec : 1 ≤ (v2StateBounds w).maxDecodeSteps :=
    Nat.le_trans hBytes (v2StateBounds w).decodeNonTrivial
  have hBase : ResourceBoundedPolyAgent (constChoiceWorkAgent hTwo choice) ⟨0, 1, 1, 0, 1⟩ := by
    refine ⟨⟨Unit, zeroByteExactCodec, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩, ?_⟩
    intro _ percept
    exact CostedWith.op_within () _ (fun _ => 1)
  refine ⟨hBase.mono ⟨Nat.zero_le _, hEnc, hDec, Nat.zero_le _, hTightLo⟩, some choice, rfl⟩

theorem v2WireWorkClass_loose_inhabited (w : WireInterface)
    (hTwo : 2 ≤ w.iface.maxActions.word.toNat) :
    WithinCostedPolyClass (v2WireWorkClass w hTwo) (v2WirePolyResourceBudget w)
      (v2WireCostedPolyAgent w csluGreedySeed) :=
  ⟨v2WireCostedPolyAgent_resourceBounded w csluGreedySeed, none, rfl⟩

theorem v2Wire_workOnly_classResourceGap_of_stepFloor (w : WireInterface)
    (hTwo : 2 ≤ w.iface.maxActions.word.toNat)
    {minStepWork tightWork : Nat}
    (hStepFloor : ∀ (state : WireState w) (percept : PolyPercept w.iface) (n : Nat),
      (stepCosted (AgentConfig.forWire w) state percept.obs percept.reward
        percept.available percept.signals).work (fun _ => 1) n → minStepWork ≤ n)
    (hTightPos : 1 ≤ tightWork)
    (hTightHi : tightWork < minStepWork + 1) :
    (∃ bounded, WithinCostedPolyClass (v2WireWorkClass w hTwo)
      ⟨(v2StateBounds w).maxBytes, (v2StateBounds w).maxEncodeSteps,
        (v2StateBounds w).maxDecodeSteps, (v2StateBounds w).maxHeapBytes,
        tightWork⟩
      bounded) ∧
    ClassResourceGap (v2WireWorkClass w hTwo) (twoStepRewardAdaptScore w)
      ⟨(v2StateBounds w).maxBytes, (v2StateBounds w).maxEncodeSteps,
        (v2StateBounds w).maxDecodeSteps, (v2StateBounds w).maxHeapBytes,
        tightWork⟩
      (v2WirePolyResourceBudget w) := by
  have hLooseGe : tightWork ≤ (v2WireFactory.envelope w).maxStepWorkUnits.toNat := by
    have hOf : ∀ (s0 : (v2WireCostedPolyAgent w csluGreedySeed).agent.Memory)
        (p0 : PolyPercept w.iface),
        tightWork ≤ (v2WireFactory.envelope w).maxStepWorkUnits.toNat := by
      intro s0 p0
      obtain ⟨n, hWork, _⟩ :=
        ((v2WireCostedPolyAgent w csluGreedySeed).stepCosted s0 p0).single (fun _ => 1)
      have hUpper := v2WireCostedPolyAgent_workWithin_envelope w csluGreedySeed s0 p0 n hWork
      rcases (v2WireStepCosted_work_iff w s0 p0 (fun _ => 1) n).mp hWork with ⟨base, hBase, rfl⟩
      have hLower := hStepFloor s0 p0 base hBase
      omega
    exact hOf (v2WireCostedPolyAgent w csluGreedySeed).agent.initial (defaultPolyPercept w.iface)
  refine ⟨⟨constChoiceWorkAgent hTwo false,
      v2WireWorkClass_tight_inhabited w hTwo false hTightPos⟩,
    ⟨le_rfl, le_rfl, le_rfl, le_rfl, hLooseGe⟩,
    v2WireCostedPolyAgent w csluGreedySeed,
    v2WireWorkClass_loose_inhabited w hTwo, ?_⟩
  intro bounded ⟨hRes, code, hEq⟩
  rw [v2WireCostedPolyAgent_twoStepRewardAdaptScore w hTwo]
  cases code with
  | none =>
    rw [← hEq] at hRes
    exact False.elim
      (v2WireCostedPolyAgent_not_workWithin_of_stepFloor w csluGreedySeed hStepFloor hTightHi
        hRes.2)
  | some choice =>
    rw [← hEq]
    change twoStepRewardAdaptScore w (constChoiceWorkAgent hTwo choice).agent < 1
    unfold twoStepRewardAdaptScore constChoiceWorkAgent
    simp

theorem v2Wire_workOnly_workDependent_of_stepFloor (w : WireInterface)
    (hTwo : 2 ≤ w.iface.maxActions.word.toNat)
    {minStepWork tightWork : Nat}
    (hStepFloor : ∀ (state : WireState w) (percept : PolyPercept w.iface) (n : Nat),
      (stepCosted (AgentConfig.forWire w) state percept.obs percept.reward
        percept.available percept.signals).work (fun _ => 1) n → minStepWork ≤ n)
    (hTightPos : 1 ≤ tightWork)
    (hTightHi : tightWork < minStepWork + 1) :
    (∃ bounded, WithinCostedPolyClass (v2WireWorkClass w hTwo)
      ⟨(v2StateBounds w).maxBytes, (v2StateBounds w).maxEncodeSteps,
        (v2StateBounds w).maxDecodeSteps, (v2StateBounds w).maxHeapBytes,
        tightWork⟩
      bounded) ∧
    ∃ target : ℕ, WorkDependent
      (fun work => ∀ costed : CostedPolyAgent w.iface,
        WithinCostedPolyClass (v2WireWorkClass w hTwo)
          ⟨(v2StateBounds w).maxBytes, (v2StateBounds w).maxEncodeSteps,
            (v2StateBounds w).maxDecodeSteps, (v2StateBounds w).maxHeapBytes,
            work⟩
          costed →
        twoStepRewardAdaptScore w costed.agent < target)
      tightWork (v2WireFactory.envelope w).maxStepWorkUnits.toNat :=
  let hGap := v2Wire_workOnly_classResourceGap_of_stepFloor w hTwo hStepFloor hTightPos hTightHi
  ⟨hGap.1, hGap.2.workDependent Nat.lt_irrefl⟩

end AcornVerif.V2WirePolyWork
