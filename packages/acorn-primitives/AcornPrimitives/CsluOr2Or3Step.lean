module

public import AcornPrimitives.CsluCodec
public import AcornPrimitives.Or3Codec

public section

namespace Acorn.Or3

open Acorn.Or2
open Acorn.R2A2Cap

inductive CsluOr2Or3Site where
  | visit
  | compare
  | read
  | cslu (s : Acorn.Cslu.CsluSite)
  | or2 (s : Acorn.Or2.Or2Site)
  | or3 (s : Acorn.Or3.Or3Site)
  | stepClose
deriving DecidableEq

instance : CostSite CsluOr2Or3Site where
  visit := .visit
  compare := .compare
  read := .read

structure CsluOr2Or3State (w : Acorn.Wire.WireInterface) where
  cslu : Acorn.Cslu.WireState w
  or2 : Acorn.Or2.Or2State
  or3 : Acorn.Or3.Or3State

abbrev CsluOr2Or3Snapshot (w : Acorn.Wire.WireInterface) :=
  Acorn.Cslu.CsluSnapshot w ×
    ({ s : Acorn.Or2.Or2State // Acorn.Or2.Or2WellFormed w s } ×
     { s : Acorn.Or3.Or3State // Acorn.Or3.Or3WellFormed w s })

@[expose, noinline] def csluOr2Or3SnapshotOfState (w : Acorn.Wire.WireInterface)
    (s : CsluOr2Or3State w) (hOr2 : Acorn.Or2.Or2WellFormed w s.or2)
    (hOr3 : Acorn.Or3.Or3WellFormed w s.or3) :
    Option (CsluOr2Or3Snapshot w) :=
  (Acorn.Cslu.CsluSnapshot.ofState w s.cslu).map fun cs =>
    (cs, (⟨s.or2, hOr2⟩, ⟨s.or3, hOr3⟩))

@[expose, noinline] def csluOr2Or3SnapshotToState (w : Acorn.Wire.WireInterface)
    (snap : CsluOr2Or3Snapshot w) : CsluOr2Or3State w :=
  { cslu := Acorn.Cslu.CsluSnapshot.toState w snap.1
    or2 := snap.2.1.val
    or3 := snap.2.2.val }

@[expose] def csluOr2Or3StateFormat (w : Acorn.Wire.WireInterface) :
    Checkpoint.Format (CsluOr2Or3Snapshot w) :=
  Checkpoint.Format.pair
    (Acorn.Cslu.csluStateFormat w)
    (Checkpoint.Format.pair
      (Acorn.Or2.or2StateFormat w)
      (Acorn.Or3.or3StateFormat w))

def csluOr2Or3StateFormat_boundedExact (w : Acorn.Wire.WireInterface) :
    (csluOr2Or3StateFormat w).BoundedExact :=
  Checkpoint.Format.pair_boundedExact
    ((Acorn.Cslu.csluStateFormat_boundedExact w).named 1)
    ((Checkpoint.Format.pair_boundedExact
      ((Acorn.Or2.or2StateFormat_boundedExact w).named 1)
      ((Acorn.Or3.or3StateFormat_boundedExact w).named 2)).named 2)

@[expose] def csluOr2Or3MaxPayloadBytes (w : Acorn.Wire.WireInterface) : Nat :=
  Acorn.Cslu.csluMaxPayloadBytes w.iface.maxActions.word.toNat +
  Acorn.Or2.or2MaxPayloadBytes w +
  Acorn.Or3.or3MaxPayloadBytes w

theorem csluOr2Or3StateFormat_maxBytes_eq (w : Acorn.Wire.WireInterface) :
    (csluOr2Or3StateFormat_boundedExact w).bounds.maxBytes = csluOr2Or3MaxPayloadBytes w := by
  have hDef :
      (csluOr2Or3StateFormat_boundedExact w).bounds.maxBytes =
        (Acorn.Cslu.csluStateFormat_boundedExact w).bounds.maxBytes +
        ((Acorn.Or2.or2StateFormat_boundedExact w).bounds.maxBytes +
         (Acorn.Or3.or3StateFormat_boundedExact w).bounds.maxBytes) := by
    unfold csluOr2Or3StateFormat_boundedExact
    rfl
  rw [hDef, Acorn.Cslu.csluStateFormat_maxBytes_eq, Acorn.Or2.or2StateFormat_maxBytes_eq,
    Acorn.Or3.or3StateFormat_maxBytes_eq]
  unfold csluOr2Or3MaxPayloadBytes
  omega

theorem csluOr2Or3MaxPayloadBytes_le_164mb (w : Acorn.Wire.WireInterface) :
    csluOr2Or3MaxPayloadBytes w ≤ 164000000 := by
  have hAct : w.iface.maxActions.word.toNat ≤ 4096 := w.actionsBounded
  have hCslu : Acorn.Cslu.csluMaxPayloadBytes w.iface.maxActions.word.toNat ≤ 14000000 := by
    unfold Acorn.Cslu.csluMaxPayloadBytes
    omega
  have hOr2 : Acorn.Or2.or2MaxPayloadBytes w ≤ 55000000 := Acorn.Or2.or2MaxPayloadBytes_le_55mb w
  have hOr3 : Acorn.Or3.or3MaxPayloadBytes w ≤ 95000000 := Acorn.Or3.or3MaxPayloadBytes_le_95mb w
  unfold csluOr2Or3MaxPayloadBytes
  omega

theorem csluOr2Or3MaxPayloadBytes_lt_pow32 (w : Acorn.Wire.WireInterface) :
    csluOr2Or3MaxPayloadBytes w < 2 ^ 32 :=
  Nat.lt_of_le_of_lt (csluOr2Or3MaxPayloadBytes_le_164mb w) (by decide)

@[expose] def csluOr2Or3StateLayout : Checkpoint.WireLayout → Prop :=
  Checkpoint.WireLayout.map2 .pair
    (Checkpoint.WireLayout.map1 (.field 1) Acorn.Cslu.csluStateLayout)
    (Checkpoint.WireLayout.map1 (.field 2)
      (Checkpoint.WireLayout.map2 .pair
        (Checkpoint.WireLayout.map1 (.field 1) Acorn.Or2.or2StateLayout)
        (Checkpoint.WireLayout.map1 (.field 2) Acorn.Or3.or3StateLayout)))

theorem csluOr2Or3StateFormat_layout_eq (w : Acorn.Wire.WireInterface) :
    (csluOr2Or3StateFormat_boundedExact w).layout = csluOr2Or3StateLayout := by
  simp only [csluOr2Or3StateLayout, csluOr2Or3StateFormat_boundedExact,
    Acorn.Cslu.csluStateFormat_layout_eq, Acorn.Or2.or2StateFormat_layout_eq,
    Acorn.Or3.or3StateFormat_layout_eq,
    Checkpoint.Format.BoundedExact.named, Checkpoint.Format.pair_boundedExact]

theorem csluOr2Or3StateLayout_specHash :
    Checkpoint.WireLayout.SpecHash csluOr2Or3StateLayout 0x715625bde72a150e := by
  unfold csluOr2Or3StateLayout
  exact Checkpoint.WireLayout.SpecHash.of_eq
    ((Acorn.Cslu.csluStateLayout_specHash.map1_field 1).map2_pair
      (((Acorn.Or2.or2StateLayout_specHash.map1_field 1).map2_pair
        (Acorn.Or3.or3StateLayout_specHash.map1_field 2)).map1_field 2))
    (by decide)

@[expose] def csluOr2Or3FamilyId : UInt64 := 0x434f323353544131

@[expose] def csluOr2Or3PreStage1BEnvelopeVersion : UInt32 := 1

@[expose] def csluOr2Or3PreStage1BSchemaTag : UInt64 := 0x7201f476adeefc76

@[expose] def csluOr2Or3EnvelopeVersion : UInt32 := 2

@[expose] def csluOr2Or3SchemaTag : UInt64 := 0xb8edfb97ed71b476

@[expose] def csluOr2Or3EnvelopeSpec (w : Acorn.Wire.WireInterface) : Checkpoint.EnvelopeSpec where
  familyId := csluOr2Or3FamilyId
  version := csluOr2Or3EnvelopeVersion
  schemaTag := csluOr2Or3SchemaTag
  layout := csluOr2Or3StateLayout
  layoutExact := csluOr2Or3StateLayout_specHash.toLayoutExact _ _ _ (by decide)
  maxPayloadBytes := csluOr2Or3MaxPayloadBytes w
  maxPayloadFits := csluOr2Or3MaxPayloadBytes_lt_pow32 w

@[expose] def csluOr2Or3EnvelopeFormat (w : Acorn.Wire.WireInterface) :
    Checkpoint.Format (CsluOr2Or3Snapshot w) :=
  Checkpoint.taggedFormat (csluOr2Or3EnvelopeSpec w) (csluOr2Or3StateFormat w)

def csluOr2Or3EnvelopeFormat_boundedExact (w : Acorn.Wire.WireInterface) :
    (csluOr2Or3EnvelopeFormat w).BoundedExact :=
  Checkpoint.taggedFormat_boundedExact (csluOr2Or3EnvelopeSpec w)
    (csluOr2Or3StateFormat_boundedExact w)
    (Nat.le_of_eq (csluOr2Or3StateFormat_maxBytes_eq w))
    (csluOr2Or3StateFormat_layout_eq w).symm

@[expose] def csluOr2Or3EncodeSnapshot (w : Acorn.Wire.WireInterface)
    (snap : CsluOr2Or3Snapshot w) : List UInt8 :=
  Checkpoint.encodeEnvelope (csluOr2Or3EnvelopeSpec w) (csluOr2Or3StateFormat w) snap

@[expose] def csluOr2Or3DecodeSnapshot (w : Acorn.Wire.WireInterface)
    (bytes : List UInt8) : Except Checkpoint.EnvelopeError (CsluOr2Or3Snapshot w) :=
  Checkpoint.decodeEnvelopeExact (csluOr2Or3EnvelopeSpec w) (csluOr2Or3StateFormat w) bytes

@[expose] def csluOr2Or3EncodeState (w : Acorn.Wire.WireInterface)
    (s : CsluOr2Or3State w) (hOr2 : Acorn.Or2.Or2WellFormed w s.or2)
    (hOr3 : Acorn.Or3.Or3WellFormed w s.or3) : Option (List UInt8) :=
  (csluOr2Or3SnapshotOfState w s hOr2 hOr3).map (csluOr2Or3EncodeSnapshot w)

@[expose] def csluOr2Or3DecodeState (w : Acorn.Wire.WireInterface)
    (bytes : List UInt8) :
    Except Checkpoint.EnvelopeError (CsluOr2Or3State w) :=
  (csluOr2Or3DecodeSnapshot w bytes).map (csluOr2Or3SnapshotToState w)

@[expose] def csluOr2Or3MaxEnvelopeBytes (w : Acorn.Wire.WireInterface) : Nat :=
  Checkpoint.envelopeHeaderBytes + (csluOr2Or3EnvelopeSpec w).maxPayloadBytes

theorem csluOr2Or3EncodeSnapshot_length_le_maxEnvelopeBytes (w : Acorn.Wire.WireInterface)
    (snap : CsluOr2Or3Snapshot w) :
    (csluOr2Or3EncodeSnapshot w snap).length ≤ csluOr2Or3MaxEnvelopeBytes w := by
  have h := (csluOr2Or3EnvelopeFormat_boundedExact w).encodedBounded snap
  simpa only [csluOr2Or3EncodeSnapshot, Checkpoint.encodeEnvelope, csluOr2Or3EnvelopeFormat,
    csluOr2Or3EnvelopeFormat_boundedExact, csluOr2Or3MaxEnvelopeBytes, csluOr2Or3EnvelopeSpec,
    csluOr2Or3StateFormat_maxBytes_eq,
    Checkpoint.taggedFormat_boundedExact, Checkpoint.CodecResourceBounds.framed,
    Checkpoint.CodecResourceBounds.pair, Checkpoint.CodecResourceBounds.fixedBytes,
    Checkpoint.CodecResourceBounds.wrap] using h

theorem csluOr2Or3Envelope_roundtrip (w : Acorn.Wire.WireInterface)
    (snap : CsluOr2Or3Snapshot w) :
    csluOr2Or3DecodeSnapshot w (csluOr2Or3EncodeSnapshot w snap) = .ok snap :=
  Checkpoint.decodeEnvelopeExact_roundtrip (csluOr2Or3EnvelopeSpec w)
    (csluOr2Or3StateFormat_boundedExact w)
    (Nat.le_of_eq (csluOr2Or3StateFormat_maxBytes_eq w)) snap

theorem csluOr2Or3Envelope_canonical (w : Acorn.Wire.WireInterface)
    (bytes : List UInt8) (snap : CsluOr2Or3Snapshot w)
    (hDec : csluOr2Or3DecodeSnapshot w bytes = .ok snap) :
    bytes = csluOr2Or3EncodeSnapshot w snap :=
  Checkpoint.decodeEnvelopeExact_canonical (csluOr2Or3EnvelopeSpec w)
    (csluOr2Or3StateFormat_boundedExact w)
    (Nat.le_of_eq (csluOr2Or3StateFormat_maxBytes_eq w)) bytes snap hDec

theorem csluOr2Or3EnvelopeSpec_bounds (w : Acorn.Wire.WireInterface) :
    (csluOr2Or3EnvelopeSpec w).maxPayloadBytes = csluOr2Or3MaxPayloadBytes w ∧
    (csluOr2Or3EnvelopeSpec w).maxPayloadBytes ≤ 164000000 ∧
    (csluOr2Or3EnvelopeSpec w).schemaTag = csluOr2Or3SchemaTag ∧
    (csluOr2Or3EnvelopeSpec w).version = csluOr2Or3EnvelopeVersion :=
  ⟨rfl, csluOr2Or3MaxPayloadBytes_le_164mb w, rfl, rfl⟩

structure CsluForwardOut where
  obs : Array Binary32
  fwdG : Array Binary32
  fwdV : Array Binary32
  fwdHNext : Array Binary32
  feats : Array Binary32
  pPre : Array Binary32
  qPre : Array Binary32
  qBase : Array Binary32

structure CsluOr2Or3RewCtx where
  hasPrev : Bool
  prevAct : Nat
  sigmaR' : Binary32
  rewNorm : Binary32

structure CsluOr2Or3SelectOut (maxActions : Word.Count) where
  action : Fin maxActions.word.toNat
  rng1 : Acorn.Rng.Xoshiro256
  qMfAct : Binary32

@[expose, noinline] def csluOr2Or3InitCosted (w : Acorn.Wire.WireInterface)
    (cslu0 : Acorn.Cslu.WireState w) (seed : UInt64) :
    CostedWith CsluOr2Or3Site (CsluOr2Or3State w) :=
  CostedWith.bind ((Acorn.Or2.or2InitCosted (Acorn.Or2.Or2Config.forWire w) seed).mapSite .or2)
    fun or2_0 =>
      CostedWith.bind ((or3InitCosted (Or3Config.forWire w)).mapSite .or3) fun or3_0 =>
        CostedWith.op .stepClose { cslu := cslu0, or2 := or2_0, or3 := or3_0 }

@[expose, noinline] def csluOr2Or3Init (w : Acorn.Wire.WireInterface)
    (seed : UInt64) : CsluOr2Or3State w :=
  (csluOr2Or3InitCosted w (Acorn.Cslu.csluWireFactory.init w seed) seed).val

@[expose, noinline] def csluOr2Or3ComputeRewCtx (w : Acorn.Wire.WireInterface)
    (cslu : Acorn.Cslu.WireState w) (admittedReward : Binary32) : CsluOr2Or3RewCtx :=
  let rOps := Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps cslu.cfg
  match cslu.prev with
  | none =>
    { hasPrev := false, prevAct := 0, sigmaR' := cslu.sigmaR, rewNorm := .zero }
  | some pr =>
    let rn := Acorn.R2A2Cap.applyRewNorm rOps cslu.cfg.baseCfg cslu.sigmaR admittedReward
    { hasPrev := true, prevAct := pr.base.action.val, sigmaR' := rn.1, rewNorm := rn.2 }

@[expose, noinline] def csluForwardStageCosted (w : Acorn.Wire.WireInterface)
    (cslu : Acorn.Cslu.WireState w)
    (rawObs : Acorn.Poly.StructuredObs w.iface.maxTokens w.iface.maxScalars) :
    CostedWith CsluOr2Or3Site CsluForwardOut :=
  let ops := Acorn.Cslu.defaultCsluOps
  let rOps := Acorn.Cslu.r2a2OpsFor ops cslu.cfg
  CostedWith.bind ((Acorn.R2A2Cap.encodeObsCosted rOps cslu.cfg.baseCfg rawObs).mapSite .cslu)
    fun obs =>
      CostedWith.bind ((Acorn.Cslu.recForwardCosted ops cslu.cfg cslu.mem obs).mapSite .cslu)
        fun (fwdG, fwdV, fwdHNext) =>
          CostedWith.bind ((Acorn.Cslu.forwardBankCsluCosted ops cslu obs fwdHNext).mapSite .cslu)
            fun (feats, pPre, qPre) =>
              CostedWith.bind
                ((Acorn.Cslu.evalQValuesCsluCosted ops cslu obs feats fwdHNext).mapSite .cslu)
                fun qBase =>
                  CostedWith.op (.cslu .scalarOp)
                    { obs := obs, fwdG := fwdG, fwdV := fwdV, fwdHNext := fwdHNext,
                      feats := feats, pPre := pPre, qPre := qPre, qBase := qBase }

@[expose, noinline] def csluOr2Or3SelectStageCosted (w : Acorn.Wire.WireInterface)
    (cslu : Acorn.Cslu.WireState w) (qOut qMf : Array Binary32)
    (available : Acorn.Poly.ActionMask w.iface.maxActions) :
    CostedWith CsluOr2Or3Site (CsluOr2Or3SelectOut w.iface.maxActions) :=
  let rOps := Acorn.Cslu.r2a2OpsFor Acorn.Cslu.defaultCsluOps cslu.cfg
  CostedWith.bind
    ((Acorn.R2A2Cap.selectActionRawCosted rOps cslu.cfg.baseCfg qOut available cslu.actRng).mapSite
      .cslu)
    fun (rawAct, rng1) =>
      CostedWith.bind
        ((CostedWith.ite (available.allowed[rawAct] = true)
          (fun _ => CostedWith.pure rawAct)
          (fun _ => Acorn.R2A2Cap.firstLegalCosted available)).mapSite .cslu)
        fun action =>
          CostedWith.op (.cslu .scalarOp)
            { action := action, rng1 := rng1, qMfAct := getB32 qMf action.val }

@[expose, noinline] def csluOr2Or3LearnStageCosted (w : Acorn.Wire.WireInterface)
    (cslu : Acorn.Cslu.WireState w) (or2 : Acorn.Or2.Or2State) (or2Cur : Acorn.Or2.Or2StepCache)
    (rew : CsluOr2Or3RewCtx) (sel : CsluOr2Or3SelectOut w.iface.maxActions) :
    CostedWith CsluOr2Or3Site (Acorn.Cslu.WireState w × Acorn.Or2.Or2State) :=
  let ops := Acorn.Cslu.defaultCsluOps
  let pOps := Acorn.Cslu.defaultProposerOps
  let or2Cfg := Acorn.Or2.Or2Config.forWire w
  match cslu.prev with
  | none =>
    CostedWith.bind
      ((Acorn.Or2.or2PostLearnCosted or2Cfg or2 or2Cur false 0 .zero .zero).mapSite .or2)
      fun or2' =>
        CostedWith.op (.cslu .scalarOp) ({ cslu with actRng := sel.rng1 }, or2')
  | some pr =>
    let tdRaw := Acorn.Cslu.admitCsluOp ops
      (rew.rewNorm.add ((cslu.cfg.baseCfg.gamma.mul sel.qMfAct).sub pr.base.qVal))
    let td := tdRaw.project Acorn.Cslu.defaultTdClip
    CostedWith.bind
      ((Acorn.Cslu.learnFromPrevCsluCosted ops pOps
        { cslu with actRng := sel.rng1, sigmaR := rew.sigmaR' } pr rew.rewNorm sel.qMfAct).mapSite
        .cslu)
      fun cslu2 =>
        CostedWith.bind
          ((Acorn.Or2.or2PostLearnCosted or2Cfg or2 or2Cur true pr.base.action.val
            rew.rewNorm td).mapSite .or2)
          fun or2' =>
            CostedWith.op (.cslu .scalarOp) (cslu2, or2')

@[expose, noinline] def csluOr2Or3StepCosted (w : Acorn.Wire.WireInterface)
    (state : CsluOr2Or3State w) (percept : Acorn.Poly.PolyPercept w.iface) :
    CostedWith CsluOr2Or3Site (Acorn.Poly.PolyAction w.iface × CsluOr2Or3State w) :=
  let ops := Acorn.Cslu.defaultCsluOps
  let pOps := Acorn.Cslu.defaultProposerOps
  let or2Cfg := Acorn.Or2.Or2Config.forWire w
  let or3Cfg := Or3Config.forWire w
  let csluCfg := state.cslu.cfg
  CostedWith.bind (CostedWith.op (.cslu .scalarOp) (Acorn.Cslu.admitCsluOp ops percept.reward))
    fun admittedReward =>
      CostedWith.bind
        (CostedWith.op (.cslu .scalarOp) (csluOr2Or3ComputeRewCtx w state.cslu admittedReward))
        fun rew =>
          CostedWith.bind (csluForwardStageCosted w state.cslu percept.obs) fun fwd =>
            CostedWith.bind ((Acorn.Or2.or2PreLearnCosted or2Cfg state.or2 percept.obs).mapSite .or2)
              fun (or2_1, or2Cur) =>
                CostedWith.bind
                  ((Acorn.Or2.addAllocQCosted or2Cfg or2_1 or2Cur.curFeats fwd.qBase).mapSite .or2)
                  fun qMf =>
                    CostedWith.bind
                      ((or3PrePlanCosted or3Cfg state.or3 or2_1.chan or2_1.prev.prevToks or2Cur
                        rew.hasPrev rew.prevAct rew.rewNorm qMf).mapSite .or3)
                      fun pre =>
                        CostedWith.bind
                          (csluOr2Or3SelectStageCosted w state.cslu pre.qVals qMf percept.available)
                          fun sel =>
                            CostedWith.bind
                              (csluOr2Or3LearnStageCosted w state.cslu or2_1 or2Cur rew sel)
                              fun (cslu2, or2_2) =>
                                CostedWith.bind
                                  ((Acorn.Cslu.stepCorePostLearnCosted ops pOps w cslu2 fwd.obs
                                    fwd.fwdG fwd.fwdV fwd.fwdHNext fwd.feats fwd.pPre fwd.qPre
                                    sel.action sel.qMfAct).mapSite .cslu)
                                  fun (act2, cslu3) =>
                                    CostedWith.bind
                                      ((or3PostStepCosted or3Cfg pre.state pre.qVals percept.available
                                        or2Cur.curScal pre.planActive pre.curNode sel.action.val).mapSite
                                        .or3)
                                      fun or3_2 =>
                                        CostedWith.bind
                                          ((CostedWith.ite (percept.available.allowed[act2] = true)
                                            (fun _ => CostedWith.pure act2)
                                            (fun _ => Acorn.R2A2Cap.firstLegalCosted percept.available)).mapSite
                                            .cslu)
                                          fun actFinal =>
                                            CostedWith.op .stepClose
                                              (actFinal,
                                               { cslu := { cslu3 with cfg := csluCfg }
                                                 or2 := or2_2
                                                 or3 := or3_2 })

@[expose, noinline] def csluOr2Or3Step (w : Acorn.Wire.WireInterface)
    (state : CsluOr2Or3State w) (percept : Acorn.Poly.PolyPercept w.iface) :
    Acorn.Poly.PolyAction w.iface × CsluOr2Or3State w :=
  (csluOr2Or3StepCosted w state percept).val

@[expose] def csluOr2Or3AgentId : Acorn.Wire.BoundedBytes Acorn.Wire.maxAgentIdBytes :=
  ⟨"acorn-cslu-or2-or3".toUTF8.data.toList, by decide⟩

@[expose] def csluOr2Or3BuildId : Acorn.Wire.BoundedBytes Acorn.Wire.maxAgentIdBytes :=
  ⟨"cslu-or2-or3-v1".toUTF8.data.toList, by decide⟩

@[expose] def csluOr2Or3MaxStateBytes (w : Acorn.Wire.WireInterface) : Nat :=
  csluOr2Or3MaxEnvelopeBytes w + 4096

@[expose] def csluOr2Or3WireStepUnitWorkBound (w : Acorn.Wire.WireInterface) : Nat :=
  30000000 + 1061000 * w.iface.maxTokens + 1000 * w.iface.maxScalars +
    110000 * w.iface.maxActions.word.toNat

@[expose] def csluOr2Or3Envelope (w : Acorn.Wire.WireInterface) : Acorn.Wire.ResourceEnvelope :=
  ⟨(csluOr2Or3MaxStateBytes w).toUInt64, (csluOr2Or3WireStepUnitWorkBound w).toUInt64⟩

@[noinline] def csluOr2Or3WireFactory : Acorn.Wire.PolyWireFactory CsluOr2Or3State where
  agentId := csluOr2Or3AgentId
  buildId := csluOr2Or3BuildId
  envelope := csluOr2Or3Envelope
  admitInterface _ := true
  init := csluOr2Or3Init
  step := csluOr2Or3Step

structure CsluOr2Or3Kernel where
  factory : Acorn.Wire.PolyWireFactory CsluOr2Or3State

@[noinline] def csluOr2Or3Kernel : CsluOr2Or3Kernel where
  factory := csluOr2Or3WireFactory

private theorem csluOr2Or3Bind_val {α β : Type} (first : CostedWith CsluOr2Or3Site α)
    (next : α → CostedWith CsluOr2Or3Site β) :
    (CostedWith.bind first next).val = (next first.val).val := by
  rw [← CostedWith.bind_eq]
  exact CostedWith.bind_val first next

theorem csluOr2Or3StepCosted_val (w : Acorn.Wire.WireInterface)
    (state : CsluOr2Or3State w) (percept : Acorn.Poly.PolyPercept w.iface) :
    (csluOr2Or3StepCosted w state percept).val = csluOr2Or3Step w state percept := by
  rfl

theorem csluOr2Or3StepCosted_val_eq_factory (w : Acorn.Wire.WireInterface)
    (state : CsluOr2Or3State w) (percept : Acorn.Poly.PolyPercept w.iface) :
    (csluOr2Or3StepCosted w state percept).val = csluOr2Or3WireFactory.step w state percept := by
  rfl

theorem csluOr2Or3Kernel_factory_eq :
    csluOr2Or3Kernel.factory = csluOr2Or3WireFactory := by
  rfl

theorem csluOr2Or3WireFactory_init_eq (w : Acorn.Wire.WireInterface) (seed : UInt64) :
    csluOr2Or3WireFactory.init w seed = csluOr2Or3Init w seed := by
  rfl

theorem csluOr2Or3WireFactory_envelope_eq (w : Acorn.Wire.WireInterface) :
    csluOr2Or3WireFactory.envelope w = csluOr2Or3Envelope w := by
  rfl

theorem csluOr2Or3WireFactory_step_eq (w : Acorn.Wire.WireInterface)
    (state : CsluOr2Or3State w) (percept : Acorn.Poly.PolyPercept w.iface) :
    csluOr2Or3WireFactory.step w state percept = csluOr2Or3Step w state percept := by
  rfl

theorem csluOr2Or3Step_cfg_eq (w : Acorn.Wire.WireInterface)
    (state : CsluOr2Or3State w) (percept : Acorn.Poly.PolyPercept w.iface) :
    (csluOr2Or3Step w state percept).2.cslu.cfg = state.cslu.cfg := by
  unfold csluOr2Or3Step csluOr2Or3StepCosted
  simp only [csluOr2Or3Bind_val, CostedWith.op_val]

theorem csluOr2Or3Step_legal (w : Acorn.Wire.WireInterface)
    (state : CsluOr2Or3State w) (percept : Acorn.Poly.PolyPercept w.iface) :
    Acorn.Poly.PolyAction.Legal percept.available (csluOr2Or3Step w state percept).1 := by
  unfold Acorn.Poly.PolyAction.Legal csluOr2Or3Step csluOr2Or3StepCosted
  simp only [csluOr2Or3Bind_val, CostedWith.op_val, CostedWith.mapSite_val,
    CostedWith.ite_val, CostedWith.pure_val, Acorn.R2A2Cap.firstLegalCosted_val]
  split
  · assumption
  · exact percept.available.firstLegal_allowed

theorem csluOr2Or3WireFactory_legal (w : Acorn.Wire.WireInterface)
    (state : CsluOr2Or3State w) (percept : Acorn.Poly.PolyPercept w.iface) :
    Acorn.Poly.PolyAction.Legal percept.available
      (csluOr2Or3WireFactory.step w state percept).1 :=
  csluOr2Or3Step_legal w state percept

theorem csluOr2Or3MaxEnvelopeBytes_le_wireEnvelope (w : Acorn.Wire.WireInterface) :
    csluOr2Or3MaxEnvelopeBytes w ≤ (csluOr2Or3WireFactory.envelope w).maxStateBytes.toNat := by
  have hLe : csluOr2Or3MaxPayloadBytes w ≤ 164000000 := csluOr2Or3MaxPayloadBytes_le_164mb w
  have hFits : csluOr2Or3MaxStateBytes w < 2 ^ 64 := by
    unfold csluOr2Or3MaxStateBytes csluOr2Or3MaxEnvelopeBytes csluOr2Or3EnvelopeSpec
      Checkpoint.envelopeHeaderBytes
    dsimp only
    omega
  change csluOr2Or3MaxEnvelopeBytes w ≤ (UInt64.ofNat (csluOr2Or3MaxStateBytes w)).toNat
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hFits]
  unfold csluOr2Or3MaxStateBytes
  omega

theorem csluOr2Or3EncodeSnapshot_length_le_wireEnvelope (w : Acorn.Wire.WireInterface)
    (snap : CsluOr2Or3Snapshot w) :
    (csluOr2Or3EncodeSnapshot w snap).length ≤
      (csluOr2Or3WireFactory.envelope w).maxStateBytes.toNat :=
  Nat.le_trans (csluOr2Or3EncodeSnapshot_length_le_maxEnvelopeBytes w snap)
    (csluOr2Or3MaxEnvelopeBytes_le_wireEnvelope w)

end Acorn.Or3
