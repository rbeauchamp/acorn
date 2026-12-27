module

public import AcornVerif.Or2Work
public import AcornVerif.PortableLnWideError
public import AcornVerif.V2.DiagonalRtu
public import AcornAgentV2.State
public import AcornContractsVerif.OnceOnly

public section

namespace AcornVerif.Or2Contracts

open Acorn Acorn.Checkpoint Acorn.Poly Acorn.Wire Acorn.R2A2Cap Acorn.Or2
open AcornVerif.CurrentFloat AcornVerif.CurrentOrder AcornVerif.CurrentArithmetic
open AcornVerif.CurrentRounding AcornVerif.OnceOnly

theorem or2Envelope_exact (w : WireInterface) :
    (∀ s : { s : Or2State // Or2WellFormed w s },
      or2DecodeState w (or2EncodeState w s) = .ok s) ∧
    (∀ (bytes : List UInt8) (s : { s : Or2State // Or2WellFormed w s }),
      or2DecodeState w bytes = .ok s → bytes = or2EncodeState w s) ∧
    (∀ s : { s : Or2State // Or2WellFormed w s },
      (or2EncodeState w s).length ≤ or2MaxEnvelopeBytes w) ∧
    (∀ s : { s : Or2State // Or2WellFormed w s },
      (or2EncodeState w s).length ≤ 55000024) := by
  refine ⟨or2Envelope_roundtrip w, or2Envelope_canonical w,
    or2EncodeState_length_le_maxEnvelopeBytes w, fun s => ?_⟩
  have h1 := or2EncodeState_length_le_maxEnvelopeBytes w s
  have h2 := or2MaxPayloadBytes_le_55mb w
  have hHdr : envelopeHeaderBytes = 24 := rfl
  have hSpec : (or2EnvelopeSpec w).maxPayloadBytes = or2MaxPayloadBytes w := rfl
  unfold or2MaxEnvelopeBytes at h1
  omega

theorem or2Envelope_rejects_badMagic (w : WireInterface) (magic : UInt64) (rest : List UInt8)
    (hBad : magic ≠ envelopeMagicWord) :
    or2DecodeState w (u64Codec.encode magic ++ rest) = .error .invalidMagic :=
  decodeEnvelopeExact_rejects_badMagic (or2EnvelopeSpec w) (or2StateFormat w) magic rest hBad

theorem or2Envelope_rejects_badVersion (w : WireInterface) (version : UInt32)
    (rest : List UInt8) (hBad : version ≠ or2EnvelopeVersion) :
    or2DecodeState w
      (u64Codec.encode envelopeMagicWord ++ u32Codec.encode version ++ rest) =
      .error .unsupportedVersion :=
  decodeEnvelopeExact_rejects_badVersion (or2EnvelopeSpec w) (or2StateFormat w) version rest hBad

theorem or2Envelope_rejects_badSchemaTag (w : WireInterface) (schemaTag : UInt64)
    (rest : List UInt8) (hBad : schemaTag ≠ or2SchemaTag) :
    or2DecodeState w
      (u64Codec.encode envelopeMagicWord ++ u32Codec.encode or2EnvelopeVersion ++
        u64Codec.encode schemaTag ++ rest) =
      .error .schemaMismatch :=
  decodeEnvelopeExact_rejects_badSchemaTag (or2EnvelopeSpec w) (or2StateFormat w)
    schemaTag rest hBad

theorem or2Envelope_rejects_legacyFamilyTag (w : WireInterface) (rest : List UInt8) :
    or2DecodeState w
      (u64Codec.encode envelopeMagicWord ++ u32Codec.encode or2EnvelopeVersion ++
        u64Codec.encode or2FamilyId ++ rest) =
      .error .schemaMismatch :=
  or2Envelope_rejects_badSchemaTag w or2FamilyId rest (by decide)

theorem or2Envelope_rejects_csluSchemaTag (w : WireInterface) (rest : List UInt8) :
    or2DecodeState w
      (u64Codec.encode envelopeMagicWord ++ u32Codec.encode or2EnvelopeVersion ++
        u64Codec.encode Acorn.Cslu.csluSchemaTag ++ rest) =
      .error .schemaMismatch :=
  or2Envelope_rejects_badSchemaTag w Acorn.Cslu.csluSchemaTag rest (by decide)

theorem or2Envelope_rejects_r2a2CapSchemaTag (w : WireInterface) (rest : List UInt8) :
    or2DecodeState w
      (u64Codec.encode envelopeMagicWord ++ u32Codec.encode or2EnvelopeVersion ++
        u64Codec.encode Acorn.R2A2Cap.r2a2CapSchemaTag ++ rest) =
      .error .schemaMismatch :=
  or2Envelope_rejects_badSchemaTag w Acorn.R2A2Cap.r2a2CapSchemaTag rest (by decide)

theorem or2Envelope_rejects_oversizedPayload (w : WireInterface) (payloadLen : UInt32)
    (rest : List UInt8)
    (hBig : or2MaxPayloadBytes w < payloadLen.toNat) :
    or2DecodeState w
      (u64Codec.encode envelopeMagicWord ++ u32Codec.encode or2EnvelopeVersion ++
        u64Codec.encode or2SchemaTag ++ u32Codec.encode payloadLen ++ rest) =
      .error .payloadTooLarge :=
  decodeEnvelopeExact_rejects_oversizedPayload (or2EnvelopeSpec w) (or2StateFormat w)
    payloadLen rest hBig

theorem or2Envelope_rejects_truncatedPayload (w : WireInterface) (payloadLen : UInt32)
    (short : List UInt8)
    (hAdmit : payloadLen.toNat ≤ or2MaxPayloadBytes w)
    (hShort : short.length < payloadLen.toNat) :
    or2DecodeState w
      (u64Codec.encode envelopeMagicWord ++ u32Codec.encode or2EnvelopeVersion ++
        u64Codec.encode or2SchemaTag ++ u32Codec.encode payloadLen ++ short) =
      .error .truncatedPayload :=
  decodeEnvelopeExact_rejects_truncatedPayload (or2EnvelopeSpec w) (or2StateFormat w)
    payloadLen short hAdmit hShort

theorem or2Envelope_rejects_trailingBytes (w : WireInterface)
    (s : { s : Or2State // Or2WellFormed w s })
    (extra : List UInt8) (hNonempty : extra ≠ []) :
    or2DecodeState w (or2EncodeState w s ++ extra) = .error .trailingBytes :=
  decodeEnvelopeExact_rejects_trailingBytes (or2EnvelopeSpec w)
    (or2StateFormat_boundedExact w)
    (Nat.le_of_eq (or2StateFormat_maxBytes_eq w)) s extra hNonempty

theorem or2Envelope_rejects_stale_spec (w : WireInterface) (stale : EnvelopeSpec)
    (payloadLen : UInt32) (payload : List UInt8)
    (hDiff : stale.version ≠ or2EnvelopeVersion ∨ stale.schemaTag ≠ or2SchemaTag) :
    or2DecodeState w
      (envelopeHeaderFormat.encode ⟨stale.version, stale.schemaTag, payloadLen⟩ ++ payload) =
      if stale.version ≠ or2EnvelopeVersion then .error .unsupportedVersion
      else .error .schemaMismatch :=
  decodeEnvelopeExact_rejects_stale_spec (or2EnvelopeSpec w) stale (or2StateFormat w)
    payloadLen payload hDiff

theorem or2SchemaTag_disjoint :
    or2SchemaTag = 0xe57796661aabc3c5 ∧
    or2SchemaTag ≠ or2FamilyId ∧
    or2SchemaTag ≠ Acorn.Cslu.csluSchemaTag ∧
    or2SchemaTag ≠ Acorn.R2A2Cap.r2a2CapSchemaTag ∧
    or2SchemaTag ∉ Acorn.V2.Agent.allActiveSchemaTags ∧
    or2SchemaTag ∉ Acorn.V2.Agent.retiredLegacySchemaTags ∧
    (or2SchemaTag :: Acorn.Cslu.csluSchemaTag :: Acorn.R2A2Cap.r2a2CapSchemaTag ::
      Acorn.V2.Agent.allActiveSchemaTags).Nodup := by
  refine ⟨rfl, by decide, by decide, by decide, by decide, by decide, by decide⟩

structure Or2Learned where
  baseE0 : Binary64
  baseB0 : Array Binary32
  baseBs : Array Binary32
  chans : Array Or2ChanInfo
  chMap : Array UInt16
  chCellTag : Array UInt32
  chCellGen : Array UInt32
  chCellLru : Array UInt64
  chCellMu0 : Array Binary32
  chCellMus : Array Binary32
  pairs : Array Or2PairSlot
  prCellTag : Array UInt32
  prCellGen : Array UInt32
  prCellLru : Array UInt64
  prCellMu : Array Binary32
  allocKey : Array UInt64
  allocOcc : Array Bool
  allocLru : Array UInt64
  wAlloc : Array Binary32
  betaAlloc : Array Binary32
  vAlloc : Array Binary32

structure Or2Credit where
  hAlloc : Array Binary32

structure Or2Auxiliary where
  stepIdx : UInt64
  hasBaseE0 : Bool
  nChans : UInt16
  admittedChans : Array UInt16
  pairCursor : UInt64
  pairSeed : UInt64
  admittedPairs : Array UInt16
  diagAllocEvictions : UInt64

@[expose] def or2MemoryPartition : MemoryPartition Or2State where
  Learned := Or2Learned
  Credit := Or2Credit
  Pending := Or2PrevCache
  Auxiliary := Or2Auxiliary
  learned s :=
    { baseE0 := s.base.baseE0
      baseB0 := s.base.baseB0
      baseBs := s.base.baseBs
      chans := s.chan.chans
      chMap := s.chan.chMap
      chCellTag := s.chan.chCellTag
      chCellGen := s.chan.chCellGen
      chCellLru := s.chan.chCellLru
      chCellMu0 := s.chan.chCellMu0
      chCellMus := s.chan.chCellMus
      pairs := s.pair.pairs
      prCellTag := s.pair.prCellTag
      prCellGen := s.pair.prCellGen
      prCellLru := s.pair.prCellLru
      prCellMu := s.pair.prCellMu
      allocKey := s.alloc.allocKey
      allocOcc := s.alloc.allocOcc
      allocLru := s.alloc.allocLru
      wAlloc := s.alloc.wAlloc
      betaAlloc := s.alloc.betaAlloc
      vAlloc := s.alloc.vAlloc }
  credit s := { hAlloc := s.alloc.hAlloc }
  pending s := s.prev
  auxiliary s :=
    { stepIdx := s.base.stepIdx
      hasBaseE0 := s.base.hasBaseE0
      nChans := s.chan.nChans
      admittedChans := s.chan.admittedChans
      pairCursor := s.pair.pairCursor
      pairSeed := s.pair.pairSeed
      admittedPairs := s.pair.admittedPairs
      diagAllocEvictions := s.alloc.diagAllocEvictions }
  sealed := by
    rintro ⟨⟨si1, be1, hb1, b01, bs1⟩, ⟨ch1, cm1, nc1, ct1, cg1, cl1, cm01, cms1, ac1⟩,
      ⟨pr1, pt1, pg1, pl1, pm1, pc1, ps1, ap1⟩, ⟨ak1, ao1, al1, wa1, ba1, ha1, va1, de1⟩, pv1⟩
      ⟨⟨si2, be2, hb2, b02, bs2⟩, ⟨ch2, cm2, nc2, ct2, cg2, cl2, cm02, cms2, ac2⟩,
      ⟨pr2, pt2, pg2, pl2, pm2, pc2, ps2, ap2⟩, ⟨ak2, ao2, al2, wa2, ba2, ha2, va2, de2⟩, pv2⟩
      hL hC hP hA
    cases hL; cases hC; cases hP; cases hA; rfl

theorem Or2_onceOnlyNoReplay (w : WireInterface) :
    (∀ s : { s : Or2State // Or2WellFormed w s },
      (or2EncodeState w s).length ≤ or2MaxEnvelopeBytes w ∧
      or2MaxEnvelopeBytes w ≤ 55000024) ∧
    (∀ s₁ s₂ : { s : Or2State // Or2WellFormed w s },
      or2EncodeState w s₁ = or2EncodeState w s₂ → s₁ = s₂) ∧
    (∀ (st : Or2State) (obs : StructuredObs w.iface.maxTokens w.iface.maxScalars),
      (or2PreLearnCosted (Or2Config.forWire w) st obs).val.1.prev = st.prev) ∧
    (∀ (st : Or2State) (cur : Or2StepCache) (hasPrev : Bool) (pa : Nat) (rewNorm td : Binary32),
      (or2PostLearnCosted (Or2Config.forWire w) st cur hasPrev pa rewNorm td).val.prev =
        { prevFeats := cur.curFeats, prevToks := cur.curToks, prevScal := cur.curScal }) ∧
    (∀ (st : Or2State), Or2WellFormed w st →
      st.chan.chans.size = cMax ∧
      st.chan.chMap.size = chMapSize ∧
      st.pair.pairs.size = pPair ∧
      st.alloc.allocKey.size = allocCapFor w.iface.maxActions.word.toNat ∧
      st.alloc.allocKey.size ≤ 4096 ∧
      st.prev.prevToks.size ≤ w.iface.maxTokens ∧
      st.prev.prevFeats.size ≤ maxActiveFeatsFor (scalCountFor w)) := by
  refine ⟨fun s => ⟨or2EncodeState_length_le_maxEnvelopeBytes w s, by
      have h := or2MaxPayloadBytes_le_55mb w
      have hHdr : envelopeHeaderBytes = 24 := rfl
      have hSpec : (or2EnvelopeSpec w).maxPayloadBytes = or2MaxPayloadBytes w := rfl
      unfold or2MaxEnvelopeBytes; omega⟩,
    fun s₁ s₂ hEq => by
      have h1 := or2Envelope_roundtrip w s₁
      have h2 := or2Envelope_roundtrip w s₂
      rw [hEq] at h1
      rw [h1] at h2
      cases h2; rfl,
    fun st obs => by
      unfold or2PreLearnCosted
      rw [or2CostedBind_val, CostedWith.ite_val]
      have hEn : (!(Or2Config.forWire w).enableAlloc) = false := rfl
      simp only [hEn, Bool.false_eq_true, ↓reduceIte, or2CostedBind_val, CostedWith.op_val],
    fun st cur hasPrev pa rewNorm td => by
      unfold or2PostLearnCosted
      rw [CostedWith.ite_val]
      cases hasPrev with
      | false =>
        simp only [Bool.not_false, ↓reduceIte, CostedWith.op_val]
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, or2CostedBind_val]
        rw [CostedWith.ite_val]
        have hEn : (!(Or2Config.forWire w).enableAlloc) = false := rfl
        simp only [hEn, Bool.false_eq_true, ↓reduceIte, or2CostedBind_val, CostedWith.op_val],
    fun st hWf =>
      ⟨hWf.chanWf.chansSize, hWf.chanWf.chMapSizeEq, hWf.pairWf.pairsSize,
        hWf.allocWf.allocKeySize,
        hWf.allocWf.allocKeySize.symm ▸ allocCapFor_le_4096 _,
        hWf.prevWf.prevToksLe, hWf.prevWf.prevFeatsLe⟩⟩

private def maxFinite64 : Binary64 := ⟨0x7fefffffffffffff⟩

private theorem maxFinite64_finite : maxFinite64.Finite := by decide

private theorem or2ZVarEps64_finite : or2ZVarEps64.Finite := by decide

private theorem or2S1Min64_finite : or2S1Min64.Finite := by decide

private theorem or2One64_finite : PortableTrig.one64.Finite := by decide

private theorem or2EtaLin_finite : or2EtaLin.Finite := by decide

private theorem or2Zero32_fin : Binary32.zero.Finite := by decide

private theorem or2Zero64_fin : PortableTrig.zero64.Finite := by decide

private theorem one64_numerical : numerical64 PortableTrig.one64 = 1 := by
  have hEq : PortableTrig.one64 = Binary64.ofUInt64 1 := by decide
  rw [hEq, numerical64_ofUInt64 1 (by decide)]
  rfl

private theorem or2ZVarEps64_pos : 0 < numerical64 or2ZVarEps64 := by
  have h := numerical64_less PortableTrig.zero64 or2ZVarEps64 or2Zero64_fin or2ZVarEps64_finite
  have hLt : PortableTrig.zero64.less or2ZVarEps64 = true := by decide
  rw [hLt] at h
  have h0 : numerical64 PortableTrig.zero64 = 0 := by decide
  rw [h0] at h
  exact of_decide_eq_true h.symm

private theorem or2S1Min64_pos : 0 < numerical64 or2S1Min64 := by
  have h := numerical64_less PortableTrig.zero64 or2S1Min64 or2Zero64_fin or2S1Min64_finite
  have hLt : PortableTrig.zero64.less or2S1Min64 = true := by decide
  rw [hLt] at h
  have h0 : numerical64 PortableTrig.zero64 = 0 := by decide
  rw [h0] at h
  exact of_decide_eq_true h.symm

private theorem or2EtaLin_pos : 0 < numerical32 or2EtaLin := by
  have h := numerical32_less Binary32.zero or2EtaLin or2Zero32_fin or2EtaLin_finite
  have hLt : Binary32.zero.less or2EtaLin = true := by decide
  rw [hLt] at h
  have h0 : numerical32 Binary32.zero = 0 := by decide
  rw [h0] at h
  exact of_decide_eq_true h.symm

private theorem nonneg64_finite {x : Binary64} (hx : Nonneg64 x) : x.Finite := by
  have hLt : x.bits.toNat < 0x7ff0000000000000 := hx
  change x.bits.toNat &&& 0x7fffffffffffffff < 0x7ff0000000000000
  have hLe : x.bits.toNat &&& 0x7fffffffffffffff ≤ x.bits.toNat := Nat.and_le_left
  omega

private theorem numerical64_nonneg_of_Nonneg64 {x : Binary64} (hx : Nonneg64 x) :
    0 ≤ numerical64 x := by
  have hFin := nonneg64_finite hx
  have h0 : numerical64 PortableTrig.zero64 = 0 := by decide
  rw [← h0, numerical64_order PortableTrig.zero64 x or2Zero64_fin hFin]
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

private theorem numerical64_le_maxFinite64 {x : Binary64} (hx : x.Finite) :
    numerical64 x ≤ numerical64 maxFinite64 := by
  rw [numerical64_order x maxFinite64 hx maxFinite64_finite]
  change x.magnitude < 0x7ff0000000000000 at hx
  unfold Binary64.key maxFinite64
  have hPosM : ((0x7fefffffffffffff : UInt64) &&& 0x8000000000000000 != 0) = false := by decide
  have hMaskM : ((0x7fefffffffffffff : UInt64).toNat &&& 0x7fffffffffffffff) =
      0x7fefffffffffffff := by decide
  by_cases hNeg : (x.bits &&& 0x8000000000000000 != 0) = true
  · simp only [hNeg, hPosM, Bool.false_eq_true, ↓reduceIte]
    omega
  · simp only [hNeg, hPosM, Bool.false_eq_true, ↓reduceIte]
    have hMag : x.magnitude = x.bits.toNat &&& 0x7fffffffffffffff := rfl
    have hLtNat : x.bits.toNat &&& 0x7fffffffffffffff < 0x7ff0000000000000 := by
      rw [← hMag]; exact hx
    have hLeNat : x.bits.toNat &&& 0x7fffffffffffffff ≤
        (0x7fefffffffffffff : UInt64).toNat &&& 0x7fffffffffffffff := by
      rw [hMaskM]; omega
    exact Int.ofNat_le.mpr hLeNat

private theorem numerical64_maxFinite64_eq :
    (numerical64 maxFinite64 : ℝ) = ((2 ^ 53 - 1 : Nat) : ℝ) * (2 : ℝ) ^ (971 : Int) := by
  have hF := numerical64_fieldUnits maxFinite64 maxFinite64_finite
  rw [model_word64_sign] at hF
  have hSign :
      signCoefficient (if (maxFinite64.bits &&& 0x8000000000000000 != 0) = true then
        Float.Model.UnpackedFloat.Sign.negative
      else Float.Model.UnpackedFloat.Sign.positive) = 1 := by
    decide
  have hMag : maxFinite64.magnitude = 0x7fefffffffffffff := by decide
  have hUnits : fieldUnits 52 0x7fefffffffffffff = (2 ^ 53 - 1) * 2 ^ 2045 := by
    unfold fieldUnits
    have hDiv : 0x7fefffffffffffff / 2 ^ 52 = 2046 := by decide
    have hMod : 0x7fefffffffffffff % 2 ^ 52 = 2 ^ 52 - 1 := by decide
    have hNe : (2046 : Nat) ≠ 0 := by decide
    rw [hDiv, hMod, ite_eq_right_iff.mpr fun h => absurd h hNe]
    have hCoeff : 2 ^ 52 + (2 ^ 52 - 1) = 2 ^ 53 - 1 := by decide
    rw [hCoeff]
  have hNumQ : numerical64 maxFinite64 = ((2 ^ 53 - 1 : Nat) : ℚ) * (2 : ℚ) ^ (971 : Int) := by
    rw [hF, hSign, hMag, one_mul, hUnits, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
      ← zpow_natCast (2 : ℚ) 2045, mul_assoc, ← zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0),
      show ((2045 : Nat) : Int) + (-1074 : Int) = 971 from rfl]
  rw [hNumQ, Rat.cast_mul, Rat.cast_natCast, Rat.cast_zpow, Rat.cast_ofNat]

private theorem numerical64_maxFinite64_lt_pow1024 :
    (numerical64 maxFinite64 : ℝ) < (2 : ℝ) ^ (1024 : Int) := by
  rw [numerical64_maxFinite64_eq]
  have hLt : ((2 ^ 53 - 1 : Nat) : ℝ) < (2 : ℝ) ^ (53 : Int) := by norm_num
  have hMul := mul_lt_mul_of_pos_right hLt (zpow_pos (by norm_num : (0 : ℝ) < 2) (971 : Int))
  have hComb : (2 : ℝ) ^ (53 : Int) * (2 : ℝ) ^ (971 : Int) = (2 : ℝ) ^ (1024 : Int) := by
    rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), show (53 : Int) + 971 = 1024 from rfl]
  exact lt_of_lt_of_eq hMul hComb

private theorem or2ZVarEps64_lt_one : (numerical64 or2ZVarEps64 : ℝ) < 1 := by
  have hOne : Binary64.ofUInt64 1 = PortableTrig.one64 := by decide
  have hOneFin : PortableTrig.one64.Finite := by decide
  have hOneVal : numerical64 PortableTrig.one64 = 1 := by
    rw [← hOne, numerical64_ofUInt64 1 (by decide)]; rfl
  have hLtQ : numerical64 or2ZVarEps64 < numerical64 PortableTrig.one64 :=
    (numerical64_strict_order or2ZVarEps64 PortableTrig.one64 or2ZVarEps64_finite hOneFin).mpr
      (by decide)
  rw [hOneVal] at hLtQ
  exact_mod_cast hLtQ

private theorem roundNearestEven_maxFinite64_add_one :
    roundNearestEven Float.Model.Format.binary64 ((numerical64 maxFinite64 : ℝ) + 1) =
    (numerical64 maxFinite64 : ℝ) := by
  set b : ℝ := (numerical64 maxFinite64 : ℝ) + 1
  have hBVal : b = ((2 ^ 53 - 1 : Nat) : ℝ) * (2 : ℝ) ^ (971 : Int) + 1 := by
    dsimp only [b]; rw [numerical64_maxFinite64_eq]
  have h2Pow971Pos : (0 : ℝ) < (2 : ℝ) ^ (971 : Int) := zpow_pos (by norm_num) 971
  have h2Pow971Ge2 : (2 : ℝ) ≤ (2 : ℝ) ^ (971 : Int) := by
    have h := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : (1 : Int) ≤ 971)
    rw [zpow_one] at h
    exact h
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
    rw [hScaled, Int.floor_eq_iff]
    constructor <;> linarith
  have hFrac : b * (2 : ℝ) ^ (-971 : Int) - (⌊b * (2 : ℝ) ^ (-971 : Int)⌋ : ℝ) < 1 / 2 := by
    rw [hFloor, hScaled]; linarith
  unfold roundNearestEven
  rw [hCexp, nearestEvenInt_eq_floor_of_frac_lt_half _ hFrac, hFloor, Int.cast_natCast,
    numerical64_maxFinite64_eq]

private theorem binary64_add_eps_finite_and_pos (x : Binary64) (hx : Nonneg64 x) :
    (x.add or2ZVarEps64).Finite ∧
    (or2Add64 x or2ZVarEps64).Finite ∧
    numerical64 or2ZVarEps64 ≤ numerical64 (or2Add64 x or2ZVarEps64) ∧
    0 < numerical64 (or2Add64 x or2ZVarEps64) := by
  have hxFin : x.Finite := nonneg64_finite hx
  have hXNonnegQ : 0 ≤ numerical64 x := numerical64_nonneg_of_Nonneg64 hx
  have hXLeMaxQ : numerical64 x ≤ numerical64 maxFinite64 := numerical64_le_maxFinite64 hxFin
  have hXNonneg : (0 : ℝ) ≤ (numerical64 x : ℝ) := by exact_mod_cast hXNonnegQ
  have hXLeMax : (numerical64 x : ℝ) ≤ (numerical64 maxFinite64 : ℝ) := by exact_mod_cast hXLeMaxQ
  have hEpsSelf : roundNearestEven Float.Model.Format.binary64 (numerical64 or2ZVarEps64 : ℝ) =
      (numerical64 or2ZVarEps64 : ℝ) := by
    have hZ : PortableTrig.zero64.add or2ZVarEps64 = or2ZVarEps64 := by decide
    have hAdd := binary64_add_roundNearestEven PortableTrig.zero64 or2ZVarEps64
      or2Zero64_fin or2ZVarEps64_finite (hZ ▸ or2ZVarEps64_finite)
    have hZ0 : numerical64 PortableTrig.zero64 = 0 := by decide
    rw [hZ, hZ0] at hAdd
    simpa using hAdd.symm
  have hRneLo : (numerical64 or2ZVarEps64 : ℝ) ≤
      roundNearestEven Float.Model.Format.binary64
        ((numerical64 x : ℝ) + (numerical64 or2ZVarEps64 : ℝ)) := by
    rw [← hEpsSelf]
    exact roundNearestEven_mono Float.Model.Format.binary64 (by linarith)
  have hRneHi : roundNearestEven Float.Model.Format.binary64
      ((numerical64 x : ℝ) + (numerical64 or2ZVarEps64 : ℝ)) ≤
      (numerical64 maxFinite64 : ℝ) := by
    rw [← roundNearestEven_maxFinite64_add_one]
    exact roundNearestEven_mono Float.Model.Format.binary64 (by linarith [or2ZVarEps64_lt_one])
  have hLn := (canonical64 x hxFin).2.1
  have hRn := (canonical64 or2ZVarEps64 or2ZVarEps64_finite).2.1
  let u := Float.Model.UnpackedFloat.add Float.Model.Format.binary64
    (decoded64 x) (decoded64 or2ZVarEps64)
  have hNorm : ModelNormalized Float.Model.Format.binary64 u :=
    model_add_normalized Float.Model.Format.binary64 _ _ hLn hRn
  have hVal : (unpackedValue u : ℝ) =
      roundNearestEven Float.Model.Format.binary64
        ((numerical64 x : ℝ) + (numerical64 or2ZVarEps64 : ℝ)) :=
    unpackedValue_add_roundNearestEven Float.Model.Format.binary64 _ _ hLn hRn
  have hFits : ModelFits Float.Model.Format.binary64 u := by
    have hUFin : u.isFinite = true := model_normalized_finite Float.Model.Format.binary64 u hNorm
    have hEpsPosR : (0 : ℝ) < (numerical64 or2ZVarEps64 : ℝ) := by exact_mod_cast or2ZVarEps64_pos
    have hUValPos : (0 : ℝ) < (unpackedValue u : ℝ) := lt_of_lt_of_le hEpsPosR (hVal ▸ hRneLo)
    have hUValLt : (unpackedValue u : ℝ) < (2 : ℝ) ^ (1024 : Int) :=
      lt_of_le_of_lt (hVal ▸ hRneHi) numerical64_maxFinite64_lt_pow1024
    cases hU : u with
    | notANumber => rw [hU] at hUFin; cases hUFin
    | infinity _ => rw [hU] at hUFin; cases hUFin
    | zero _ => trivial
    | finite s m e hp =>
      rw [hU] at hNorm hUValPos hUValLt
      unfold ModelFits
      have hNormCases := hNorm
      unfold ModelNormalized at hNormCases
      have hExpBound : e ≤ 971 := by
        by_contra hGt
        push Not at hGt
        have hmGe : (2 : Nat) ^ Float.Model.Format.binary64.mantissaBitsWithoutImplicit ≤ m := by
          rcases hNormCases with ⟨_, _, hNormM⟩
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
          have hComb : (2 : ℝ) ^ (52 : Int) * (2 : ℝ) ^ (972 : Int) = (2 : ℝ) ^ (1024 : Int) := by
            rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
          exact le_trans hComb.symm.le hMul
        rw [abs_of_pos hUValPos] at hValGe
        exact not_lt_of_ge hValGe hUValLt
      change (e + 1023 + 52).toNat + 1 < 2 ^ 11
      omega
  have hAddFin : (x.add or2ZVarEps64).Finite := by
    have hDec : decoded64 (x.add or2ZVarEps64) = u :=
      model_add64_decoded x or2ZVarEps64 hxFin or2ZVarEps64_finite hNorm hFits
    exact (model_decoded64_finite _).mp
      (hDec ▸ model_normalized_finite Float.Model.Format.binary64 u hNorm)
  have hAdmitEq : or2Add64 x or2ZVarEps64 = x.add or2ZVarEps64 := rfl
  have hAddEq := binary64_add_roundNearestEven x or2ZVarEps64 hxFin or2ZVarEps64_finite hAddFin
  have hGeR : (numerical64 or2ZVarEps64 : ℝ) ≤ (numerical64 (or2Add64 x or2ZVarEps64) : ℝ) := by
    rw [hAdmitEq, hAddEq]; exact hRneLo
  have hGeQ : numerical64 or2ZVarEps64 ≤ numerical64 (or2Add64 x or2ZVarEps64) := by
    exact_mod_cast hGeR
  exact ⟨hAddFin, hAdmitEq ▸ hAddFin, hGeQ, lt_of_lt_of_le or2ZVarEps64_pos hGeQ⟩

private theorem or2NormMin_finite : or2NormMin.Finite := by decide

private theorem or2NormMin_pos : 0 < numerical32 or2NormMin := by
  have h := numerical32_less Binary32.zero or2NormMin or2Zero32_fin or2NormMin_finite
  have hb : Binary32.zero.less or2NormMin = true := by decide
  have h0 : numerical32 Binary32.zero = 0 := by decide
  rw [hb, h0] at h
  exact of_decide_eq_true h.symm

private theorem flushSub32_eq_self_of_not_less_normMin (x : Binary32) (hFin : x.Finite)
    (hGe : x.less or2NormMin = false) :
    flushSub32 x = x ∧ 0 < numerical32 (flushSub32 x) ∧ numerical32 (flushSub32 x) ≠ 0 := by
  have hNumGe : numerical32 or2NormMin ≤ numerical32 x := by
    rw [numerical32_less x or2NormMin hFin or2NormMin_finite] at hGe
    exact not_lt.mp (of_decide_eq_false hGe)
  have hPos : 0 < numerical32 x := lt_of_lt_of_le or2NormMin_pos hNumGe
  have hNotNaN : x.isNaN = false := by
    unfold Binary32.Finite Binary32.magnitude at hFin
    unfold Binary32.isNaN
    have hC : (0x7f800000 : UInt32).toNat = 0x7f800000 := rfl
    exact decide_eq_false (by rw [gt_iff_lt, UInt32.lt_iff_toNat_lt, hC]; omega)
  have hNormNotNaN : or2NormMin.isNaN = false := by decide
  have hNormNeg : (or2NormMin.bits &&& 0x80000000 != 0) = false := by decide
  have hNotLtBits : ¬ (x.bits &&& 0x7fffffff < or2NormMin.bits) := by
    unfold Binary32.less at hGe
    rw [hNotNaN, hNormNotNaN, hNormNeg] at hGe
    have hNormMagEq : or2NormMin.bits &&& 0x7fffffff = or2NormMin.bits := by decide
    rw [hNormMagEq] at hGe
    simp only [Bool.not_false, Bool.true_and, Bool.false_eq_true, ↓reduceIte] at hGe
    by_cases hNeg : (x.bits &&& 0x80000000 != 0) = true
    · simp only [hNeg, ↓reduceIte] at hGe
      have hRmNz : (or2NormMin.bits != 0) = true := by decide
      rw [hRmNz, Bool.or_true] at hGe
      cases hGe
    · simp only [hNeg, Bool.false_eq_true, ↓reduceIte] at hGe
      exact of_decide_eq_false hGe
  have hFlush : flushSub32 x = x := by
    unfold flushSub32
    simp only [hNotLtBits, ↓reduceIte]
  exact ⟨hFlush, by rw [hFlush]; exact hPos, by rw [hFlush]; exact ne_of_gt hPos⟩

private theorem bonferroni_n64_guards (nTests : Nat) (hHi : nTests ≤ or2MaxPairTests) :
    let n64 := Binary64.ofUInt64 (UInt64.ofNat (max 2 nTests))
    n64.Finite ∧
    or2S1Min64.less n64 = true ∧
    PortableTrig.one64.less n64 = true ∧
    (PortableTrig.lnWide64 n64).Finite := by
  let nSafe := max 2 nTests
  have hnLo : 2 ≤ nSafe := Nat.le_max_left 2 nTests
  have hnHi : nSafe ≤ or2MaxPairTests := by
    dsimp only [nSafe]; unfold or2MaxPairTests at hHi ⊢; omega
  let w64 := UInt64.ofNat nSafe
  have hwNat : w64.toNat = nSafe := by
    dsimp only [w64]; rw [UInt64.toNat_ofNat']; unfold or2MaxPairTests at hnHi; omega
  have hwBound : w64.toNat < 2 ^ 53 := by unfold or2MaxPairTests at hnHi; omega
  have hBits : (Binary64.ofUInt64 w64).bits.toNat < 0x7ff0000000000000 :=
    ofUInt64_word_bound w64 hwBound
  have hFin : (Binary64.ofUInt64 w64).Finite := by
    change (Binary64.ofUInt64 w64).bits.toNat &&& 0x7fffffffffffffff < 0x7ff0000000000000
    have hLe : (Binary64.ofUInt64 w64).bits.toNat &&& 0x7fffffffffffffff ≤
        (Binary64.ofUInt64 w64).bits.toNat := Nat.and_le_left
    omega
  have hNum : numerical64 (Binary64.ofUInt64 w64) = (nSafe : ℚ) := by
    rw [numerical64_ofUInt64 w64 hwBound, hwNat]
  have hOneLt : numerical64 PortableTrig.one64 < numerical64 (Binary64.ofUInt64 w64) := by
    rw [hNum, one64_numerical]
    have h2 : (2 : ℚ) ≤ (nSafe : ℚ) := by exact_mod_cast hnLo
    linarith
  have hS1LtOne : numerical64 or2S1Min64 < numerical64 PortableTrig.one64 := by
    have h := numerical64_less or2S1Min64 PortableTrig.one64 or2S1Min64_finite or2One64_finite
    have hb : or2S1Min64.less PortableTrig.one64 = true := by decide
    rw [hb] at h; exact of_decide_eq_true h.symm
  have hS1Lt : or2S1Min64.less (Binary64.ofUInt64 w64) = true := by
    rw [numerical64_less or2S1Min64 _ or2S1Min64_finite hFin]
    exact decide_eq_true (lt_trans hS1LtOne hOneLt)
  have hOneLtB : PortableTrig.one64.less (Binary64.ofUInt64 w64) = true := by
    rw [numerical64_less PortableTrig.one64 _ or2One64_finite hFin]
    exact decide_eq_true hOneLt
  have hLnFin : (PortableTrig.lnWide64 (Binary64.ofUInt64 w64)).Finite :=
    AcornVerif.PortableLnWideError.lnWide64_finite_of_s1Min (Binary64.ofUInt64 w64) hFin hS1Lt
  exact ⟨hFin, hS1Lt, hOneLtB, hLnFin⟩

theorem Or2_zeroFlags_domainGuards :
    (∀ (nTests : Nat), nTests ≤ or2MaxPairTests →
      let n64 := Binary64.ofUInt64 (UInt64.ofNat (max 2 nTests))
      n64.Finite ∧ or2S1Min64.less n64 = true ∧ PortableTrig.one64.less n64 = true ∧
      (PortableTrig.lnWide64 n64).Finite) ∧
    (∀ (shSNorm : Binary64), shSNorm.Finite →
      let sNormSafe := if PortableTrig.one64.less shSNorm then shSNorm else PortableTrig.one64
      sNormSafe.Finite ∧ 1 ≤ numerical64 sNormSafe ∧ numerical64 sNormSafe ≠ 0) ∧
    (∀ (baseE0' : Binary64), Nonneg64 baseE0' →
      let e0Scale := or2Add64 baseE0' or2ZVarEps64
      e0Scale.Finite ∧ numerical64 or2ZVarEps64 ≤ numerical64 e0Scale ∧ numerical64 e0Scale ≠ 0) ∧
    (∀ (s1' : Binary64), s1'.Finite → or2S1Min64.less s1' = true →
      0 < numerical64 s1' ∧ numerical64 s1' ≠ 0) ∧
    (∀ (hatS2 w2' : Binary64), Nonneg64 (or2Mul64 hatS2 w2') →
      let varTerm := or2Add64 (or2Mul64 hatS2 w2') or2ZVarEps64
      varTerm.Finite ∧ numerical64 or2ZVarEps64 ≤ numerical64 varTerm ∧ 0 < numerical64 varTerm) ∧
    (∀ (denom : Binary64), denom.Finite → PortableTrig.zero64.less denom = true →
      0 < numerical64 denom ∧ numerical64 denom ≠ 0) ∧
    (∀ (vNew : Binary32), vNew.Finite → vNew.less or2NormMin = false →
      flushSub32 vNew = vNew ∧
      0 < numerical32 (flushSub32 vNew) ∧ numerical32 (flushSub32 vNew) ≠ 0) ∧
    (∀ (eff : Binary32), eff.Finite → or2EtaLin.less eff = true →
      flushSub32 eff = eff ∧
      0 < numerical32 (flushSub32 eff) ∧ numerical32 (flushSub32 eff) ≠ 0) ∧
    (∀ (scale : Binary32), scale.Finite → Binary32.zero.less scale = true →
      0 < numerical32 scale ∧ (Portable.ln scale).Finite) := by
  refine ⟨bonferroni_n64_guards, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro shSNorm hFin
    dsimp only
    by_cases hLt : PortableTrig.one64.less shSNorm = true
    · simp only [hLt, ↓reduceIte]
      rw [numerical64_less PortableTrig.one64 shSNorm or2One64_finite hFin] at hLt
      have hGt := of_decide_eq_true hLt
      rw [one64_numerical] at hGt
      exact ⟨hFin, le_of_lt hGt, ne_of_gt (lt_trans (by norm_num) hGt)⟩
    · simp only [hLt, Bool.false_eq_true, ↓reduceIte]
      exact ⟨or2One64_finite, by rw [one64_numerical], by rw [one64_numerical]; norm_num⟩
  · intro baseE0' hNn
    have h := binary64_add_eps_finite_and_pos baseE0' hNn
    exact ⟨h.2.1, h.2.2.1, ne_of_gt h.2.2.2⟩
  · intro s1' hFin hLt
    rw [numerical64_less or2S1Min64 s1' or2S1Min64_finite hFin] at hLt
    have hPos := lt_trans or2S1Min64_pos (of_decide_eq_true hLt)
    exact ⟨hPos, ne_of_gt hPos⟩
  · intro hatS2 w2' hNn
    have h := binary64_add_eps_finite_and_pos (or2Mul64 hatS2 w2') hNn
    exact ⟨h.2.1, h.2.2.1, h.2.2.2⟩
  · intro denom hFin hLt
    rw [numerical64_less PortableTrig.zero64 denom or2Zero64_fin hFin] at hLt
    have h0 : numerical64 PortableTrig.zero64 = 0 := by decide
    rw [h0] at hLt
    have hPos := of_decide_eq_true hLt
    exact ⟨hPos, ne_of_gt hPos⟩
  · intro vNew hFin hGe
    exact flushSub32_eq_self_of_not_less_normMin vNew hFin hGe
  · intro eff hFin hLt
    rw [numerical32_less or2EtaLin eff or2EtaLin_finite hFin] at hLt
    have hNormLtEta : numerical32 or2NormMin < numerical32 or2EtaLin := by
      have h := numerical32_less or2NormMin or2EtaLin or2NormMin_finite or2EtaLin_finite
      have hb : or2NormMin.less or2EtaLin = true := by decide
      rw [hb] at h; exact of_decide_eq_true h.symm
    have hNotLtNorm : eff.less or2NormMin = false := by
      rw [numerical32_less eff or2NormMin hFin or2NormMin_finite]
      exact decide_eq_false (not_lt_of_ge (le_of_lt (lt_trans hNormLtEta (of_decide_eq_true hLt))))
    exact flushSub32_eq_self_of_not_less_normMin eff hFin hNotLtNorm
  · intro scale hFin hLt
    rw [numerical32_less Binary32.zero scale or2Zero32_fin hFin] at hLt
    have h0 : numerical32 Binary32.zero = 0 := by decide
    rw [h0] at hLt
    have hPos := of_decide_eq_true hLt
    have hLnErr := AcornVerif.PortableLnError.ln_error scale hFin hPos
    exact ⟨hPos, hLnErr.1⟩

private theorem u64_xor_cancel_right (a b c : UInt64) (h : a ^^^ c = b ^^^ c) : a = b := by
  have h1 := congrArg (fun x => x ^^^ c) h
  simpa [UInt64.xor_assoc] using h1

private theorem u64_xor_cancel_left (a b c : UInt64) (h : c ^^^ a = c ^^^ b) : a = b := by
  rw [UInt64.xor_comm c a, UInt64.xor_comm c b] at h
  exact u64_xor_cancel_right a b c h

private theorem u64_add_cancel_right (a b c : UInt64) (h : a + c = b + c) : a = b := by
  have h1 := congrArg (fun x => x - c) h
  simpa using h1

theorem key1Hash_injective_val (ch v₁ v₂ : UInt64) (h : key1Hash ch v₁ = key1Hash ch v₂) :
    v₁ = v₂ := by
  unfold key1Hash at h
  have h1 := Acorn.Rng.mix64_injective _ _ h
  have h2 := u64_xor_cancel_left _ _ _ h1
  have h3 := Acorn.Rng.mix64_injective _ _ h2
  exact u64_add_cancel_right _ _ _ h3

theorem key2Hash_injective_val_a (ca va₁ va₂ cb vb : UInt64)
    (h : key2Hash ca va₁ cb vb = key2Hash ca va₂ cb vb) : va₁ = va₂ := by
  unfold key2Hash at h
  have h1 := Acorn.Rng.mix64_injective _ _ h
  have h2 := u64_xor_cancel_right _ _ _ h1
  have h3 := u64_xor_cancel_left _ _ _ h2
  have h4 := Acorn.Rng.mix64_injective _ _ h3
  have h5 := u64_xor_cancel_left _ _ _ h4
  have h6 := Acorn.Rng.mix64_injective _ _ h5
  exact u64_add_cancel_right _ _ _ h6

theorem key2Hash_injective_val_b (ca va cb vb₁ vb₂ : UInt64)
    (h : key2Hash ca va cb vb₁ = key2Hash ca va cb vb₂) : vb₁ = vb₂ := by
  unfold key2Hash at h
  have h1 := Acorn.Rng.mix64_injective _ _ h
  have h2 := u64_xor_cancel_left _ _ _ h1
  have h3 := Acorn.Rng.mix64_injective _ _ h2
  have h4 := u64_add_cancel_right _ _ _ h3
  have h5 := Acorn.Rng.mix64_injective _ _ h4
  have h6 := u64_xor_cancel_left _ _ _ h5
  have h7 := Acorn.Rng.mix64_injective _ _ h6
  exact u64_add_cancel_right _ _ _ h7

theorem chanPredHash_injective_val (v₁ v₂ : UInt64) (pa : Nat)
    (h : chanPredHash v₁ pa = chanPredHash v₂ pa) : v₁ = v₂ := by
  unfold chanPredHash at h
  have h1 := Acorn.Rng.mix64_injective _ _ h
  exact u64_xor_cancel_right _ _ _ h1

theorem pairPredHash_injective_val_a (va₁ va₂ vb : UInt64) (pa : Nat)
    (h : pairPredHash va₁ vb pa = pairPredHash va₂ vb pa) : va₁ = va₂ := by
  unfold pairPredHash at h
  have h1 := Acorn.Rng.mix64_injective _ _ h
  have h2 := u64_xor_cancel_right _ _ _ h1
  exact u64_xor_cancel_right _ _ _ h2

theorem pairPredHash_injective_val_b (va vb₁ vb₂ : UInt64) (pa : Nat)
    (h : pairPredHash va vb₁ pa = pairPredHash va vb₂ pa) : vb₁ = vb₂ := by
  unfold pairPredHash at h
  have h1 := Acorn.Rng.mix64_injective _ _ h
  have h2 := u64_xor_cancel_right _ _ _ h1
  have h3 := u64_xor_cancel_left _ _ _ h2
  have h4 := Acorn.Rng.mix64_injective _ _ h3
  exact u64_add_cancel_right _ _ _ h4

@[expose] def relabelTokens (π : UInt64 → UInt64 → UInt64)
    (tokens : List Features.SensorWord) : List Features.SensorWord :=
  tokens.map fun t => { channel := t.channel, value := π t.channel t.value }

@[expose] def relabelObs {maxTokens maxScalars : Nat} (π : UInt64 → UInt64 → UInt64)
    (obs : StructuredObs maxTokens maxScalars) : StructuredObs maxTokens maxScalars :=
  { tokens := relabelTokens π obs.tokens
    scalars := obs.scalars
    scalarMask := obs.scalarMask
    tokensBounded := by rw [relabelTokens, List.length_map]; exact obs.tokensBounded }

theorem registerTokens_relabel_channel_exact (π : UInt64 → UInt64 → UInt64)
    (chan : Or2ChanBank) (pair : Or2PairBank) (stepIdx : UInt64)
    (tokens : List Features.SensorWord) :
    let r1 := (registerTokensCosted chan pair stepIdx tokens).val
    let r2 := (registerTokensCosted chan pair stepIdx (relabelTokens π tokens)).val
    r2.chan = r1.chan ∧
    r2.pair = r1.pair ∧
    r2.curPresent = r1.curPresent ∧
    r2.curToks.size = r1.curToks.size ∧
    (∀ i, i < r1.curToks.size → (getTok r2.curToks i).slot = (getTok r1.curToks i).slot) := by
  unfold registerTokensCosted
  simp only [or2CostedBind_val, or2ReplicateArrayCosted_val, CostedWith.foldl_val]
  suffices hGen : ∀ (ts : List Features.SensorWord) (a1 a2 : RegTokAcc),
      a2.chan = a1.chan → a2.pair = a1.pair → a2.curPresent = a1.curPresent →
      a2.curToks.size = a1.curToks.size →
      (∀ i, i < a1.curToks.size → (getTok a2.curToks i).slot = (getTok a1.curToks i).slot) →
      let o1 := List.foldl (fun a tok => (registerOneTokenCosted stepIdx a tok).val) a1 ts
      let o2 :=
        List.foldl (fun a tok => (registerOneTokenCosted stepIdx a tok).val) a2 (relabelTokens π ts)
      o2.chan = o1.chan ∧ o2.pair = o1.pair ∧ o2.curPresent = o1.curPresent ∧
      o2.curToks.size = o1.curToks.size ∧
      (∀ i, i < o1.curToks.size → (getTok o2.curToks i).slot = (getTok o1.curToks i).slot) by
    exact hGen tokens _ _ rfl rfl rfl rfl (fun _ _ => rfl)
  intro ts
  induction ts with
  | nil =>
    intro a1 a2 hC hP hPr hSz hSl
    exact ⟨hC, hP, hPr, hSz, hSl⟩
  | cons tok rest ih =>
    intro a1 a2 hC hP hPr hSz hSl
    simp only [relabelTokens, List.map_cons, List.foldl_cons]
    generalize hRes : (findOrAllocChanCosted a1.chan a1.pair stepIdx tok.channel).val = res
    let tok1 : Or2PrevTok := { slot := res.slot, val := tok.value }
    let tok2 : Or2PrevTok := { slot := res.slot, val := π tok.channel tok.value }
    have hEq1 : (registerOneTokenCosted stepIdx a1 tok).val =
        { chan := res.chan, pair := res.pair,
          curToks := a1.curToks.push tok1,
          curPresent := setBool a1.curPresent res.slot.toNat true,
          curSlotVal := setU64 a1.curSlotVal res.slot.toNat tok.value } := by
      unfold registerOneTokenCosted; rw [or2CostedBind_val, CostedWith.op_val, hRes]
    have hEq2 : (registerOneTokenCosted stepIdx a2
        { channel := tok.channel, value := π tok.channel tok.value }).val =
        { chan := res.chan, pair := res.pair,
          curToks := a2.curToks.push tok2,
          curPresent := setBool a1.curPresent res.slot.toNat true,
          curSlotVal := setU64 a2.curSlotVal res.slot.toNat (π tok.channel tok.value) } := by
      unfold registerOneTokenCosted
      rw [or2CostedBind_val, CostedWith.op_val, hC, hP, hPr, hRes]
    rw [hEq1, hEq2]
    refine ih _ _ rfl rfl rfl (by simp only [Array.size_push, hSz]) ?_
    intro i hi
    simp only [Array.size_push] at hi
    by_cases hLt : i < a1.curToks.size
    · have hLt2 : i < a2.curToks.size := by rw [hSz]; exact hLt
      unfold getTok
      simp only [Array.size_push, Nat.lt_succ_of_lt hLt, Nat.lt_succ_of_lt hLt2, ↓reduceDIte,
        Array.getElem_push_lt hLt, Array.getElem_push_lt hLt2]
      have hOld := hSl i hLt
      unfold getTok at hOld
      simp only [hLt, hLt2, ↓reduceDIte] at hOld
      exact hOld
    · have hEqI : i = a1.curToks.size := by omega
      subst hEqI
      unfold getTok
      have hLt1 : a1.curToks.size < (a1.curToks.push tok1).size := by rw [Array.size_push]; omega
      have hLt2 : a1.curToks.size < (a2.curToks.push tok2).size := by
        rw [Array.size_push, hSz]; omega
      simp only [hLt1, hLt2, ↓reduceDIte]
      have hG1 : (a1.curToks.push tok1)[a1.curToks.size]'hLt1 = tok1 := Array.getElem_push_eq
      have hG2 : (a2.curToks.push tok2)[a1.curToks.size]'hLt2 = tok2 := by
        simpa only [hSz] using (Array.getElem_push_eq (xs := a2.curToks) (x := tok2))
      rw [hG1, hG2]

theorem evalAllocQ_relabel_invariant (cfg : Or2Config) (st₁ st₂ : Or2State)
    (feats₁ feats₂ : Array Or2ActiveFeat) (baseQ : Array Binary32)
    (hSz : feats₁.size = feats₂.size)
    (hMatch : ∀ i, i < feats₁.size →
      let f₁ := getFeat feats₁ i
      let f₂ := getFeat feats₂ i
      f₁.basis = f₂.basis ∧ f₁.val = f₂.val ∧
      ∀ a, a < cfg.actCount →
        getB32 st₁.alloc.wAlloc
          (f₁.entry.toNat * (cfg.actCount * cfg.basisDim) + a * cfg.basisDim + f₁.basis.toNat) =
        getB32 st₂.alloc.wAlloc
          (f₂.entry.toNat * (cfg.actCount * cfg.basisDim) + a * cfg.basisDim + f₂.basis.toNat)) :
    (evalAllocQCosted cfg st₁ feats₁).val = (evalAllocQCosted cfg st₂ feats₂).val ∧
    (addAllocQCosted cfg st₁ feats₁ baseQ).val = (addAllocQCosted cfg st₂ feats₂ baseQ).val := by
  have hAct : ∀ a init64, a < cfg.actCount →
      (evalAllocQActionCosted st₁.alloc.wAlloc feats₁ (cfg.actCount * cfg.basisDim)
        cfg.basisDim a init64).val =
      (evalAllocQActionCosted st₂.alloc.wAlloc feats₂ (cfg.actCount * cfg.basisDim)
        cfg.basisDim a init64).val := by
    intro a init64 ha
    unfold evalAllocQActionCosted
    rw [or2CostedBind_val, or2CostedBind_val, CostedWith.op_val, CostedWith.op_val]
    congr 1
    have hFold : ∀ (rem i : Nat) (acc : Binary64),
        i + rem ≤ feats₁.size →
        (or2FoldNatRecCosted rem i acc fun q64 k =>
          let f := getFeat feats₁ k
          let idx := f.entry.toNat * (cfg.actCount * cfg.basisDim) + a * cfg.basisDim +
            f.basis.toNat
          let w := getB32 st₁.alloc.wAlloc idx
          let next :=
            if w == .zero then q64 else or2Add64 q64 (or2Mul64 (or2Widen w) (or2Widen f.val))
          CostedWith.op .readoutEval next).val =
        (or2FoldNatRecCosted rem i acc fun q64 k =>
          let f := getFeat feats₂ k
          let idx := f.entry.toNat * (cfg.actCount * cfg.basisDim) + a * cfg.basisDim +
            f.basis.toNat
          let w := getB32 st₂.alloc.wAlloc idx
          let next :=
            if w == .zero then q64 else or2Add64 q64 (or2Mul64 (or2Widen w) (or2Widen f.val))
          CostedWith.op .readoutEval next).val := by
      intro rem
      induction rem with
      | zero =>
        intro i acc _
        unfold or2FoldNatRecCosted
        rw [CostedWith.op_val]
      | succ rem ih =>
        intro i acc hBound
        unfold or2FoldNatRecCosted
        rw [CostedWith.charge_val, CostedWith.charge_val, or2CostedBind_val, or2CostedBind_val,
          CostedWith.op_val, CostedWith.op_val]
        have hi : i < feats₁.size := by omega
        obtain ⟨_, hV, hW⟩ := hMatch i hi
        have hStepEq :
            (let f := getFeat feats₁ i
             let idx := f.entry.toNat * (cfg.actCount * cfg.basisDim) + a * cfg.basisDim +
               f.basis.toNat
             let w := getB32 st₁.alloc.wAlloc idx
             if w == .zero then acc
             else or2Add64 acc (or2Mul64 (or2Widen w) (or2Widen f.val))) =
            (let f := getFeat feats₂ i
             let idx := f.entry.toNat * (cfg.actCount * cfg.basisDim) + a * cfg.basisDim +
               f.basis.toNat
             let w := getB32 st₂.alloc.wAlloc idx
             if w == .zero then acc
             else or2Add64 acc (or2Mul64 (or2Widen w) (or2Widen f.val))) := by
          dsimp only
          rw [hW a ha, hV]
        rw [hStepEq]
        exact ih (i + 1) _ (by omega)
    unfold or2FoldNatCosted
    rw [← hSz]
    exact congrArg or2Narrow (hFold feats₁.size 0 init64 (by omega))
  have hEmpty : feats₁.isEmpty = feats₂.isEmpty := by
    simp only [Array.isEmpty, hSz]
  constructor
  · unfold evalAllocQCosted
    rw [CostedWith.ite_val, CostedWith.ite_val, hEmpty]
    split
    · rfl
    · have hOuter : ∀ (rem i : Nat) (out : Array Binary32),
          i + rem ≤ cfg.actCount →
          (or2FoldNatRecCosted rem i out fun o a =>
            CostedWith.bind (evalAllocQActionCosted st₁.alloc.wAlloc feats₁
              (cfg.actCount * cfg.basisDim) cfg.basisDim a PortableTrig.zero64) fun qA =>
              CostedWith.op .readoutEval (o.push qA)).val =
          (or2FoldNatRecCosted rem i out fun o a =>
            CostedWith.bind (evalAllocQActionCosted st₂.alloc.wAlloc feats₂
              (cfg.actCount * cfg.basisDim) cfg.basisDim a PortableTrig.zero64) fun qA =>
              CostedWith.op .readoutEval (o.push qA)).val := by
        intro rem
        induction rem with
        | zero =>
          intro i out _
          unfold or2FoldNatRecCosted; rw [CostedWith.op_val]
        | succ rem ih =>
          intro i out hB
          unfold or2FoldNatRecCosted
          rw [CostedWith.charge_val, CostedWith.charge_val, or2CostedBind_val, or2CostedBind_val,
            or2CostedBind_val, or2CostedBind_val, CostedWith.op_val, CostedWith.op_val,
            hAct i PortableTrig.zero64 (by omega)]
          exact ih (i + 1) _ (by omega)
      unfold or2FoldNatCosted
      exact hOuter cfg.actCount 0 (Array.mkEmpty cfg.actCount) (by omega)
  · unfold addAllocQCosted
    rw [CostedWith.ite_val, CostedWith.ite_val, hEmpty]
    split
    · rfl
    · have hOuter : ∀ (rem i : Nat) (out : Array Binary32),
          i + rem ≤ cfg.actCount →
          (or2FoldNatRecCosted rem i out fun o a =>
            CostedWith.bind (evalAllocQActionCosted st₁.alloc.wAlloc feats₁
              (cfg.actCount * cfg.basisDim) cfg.basisDim a (or2Widen (getB32 baseQ a))) fun qA =>
              CostedWith.op .readoutEval (o.push qA)).val =
          (or2FoldNatRecCosted rem i out fun o a =>
            CostedWith.bind (evalAllocQActionCosted st₂.alloc.wAlloc feats₂
              (cfg.actCount * cfg.basisDim) cfg.basisDim a (or2Widen (getB32 baseQ a))) fun qA =>
              CostedWith.op .readoutEval (o.push qA)).val := by
        intro rem
        induction rem with
        | zero =>
          intro i out _
          unfold or2FoldNatRecCosted; rw [CostedWith.op_val]
        | succ rem ih =>
          intro i out hB
          unfold or2FoldNatRecCosted
          rw [CostedWith.charge_val, CostedWith.charge_val, or2CostedBind_val, or2CostedBind_val,
            or2CostedBind_val, or2CostedBind_val, CostedWith.op_val, CostedWith.op_val,
            hAct i (or2Widen (getB32 baseQ i)) (by omega)]
          exact ih (i + 1) _ (by omega)
      unfold or2FoldNatCosted
      exact hOuter cfg.actCount 0 (Array.mkEmpty cfg.actCount) (by omega)

theorem Or2_relabel64_invariant :
    (∀ ch v₁ v₂, key1Hash ch v₁ = key1Hash ch v₂ → v₁ = v₂) ∧
    (∀ ca va₁ va₂ cb vb, key2Hash ca va₁ cb vb = key2Hash ca va₂ cb vb → va₁ = va₂) ∧
    (∀ ca va cb vb₁ vb₂, key2Hash ca va cb vb₁ = key2Hash ca va cb vb₂ → vb₁ = vb₂) ∧
    (∀ v₁ v₂ pa, chanPredHash v₁ pa = chanPredHash v₂ pa → v₁ = v₂) ∧
    (∀ va₁ va₂ vb pa, pairPredHash va₁ vb pa = pairPredHash va₂ vb pa → va₁ = va₂) ∧
    (∀ va vb₁ vb₂ pa, pairPredHash va vb₁ pa = pairPredHash va vb₂ pa → vb₁ = vb₂) ∧
    (∀ (π : UInt64 → UInt64 → UInt64) (chan : Or2ChanBank) (pair : Or2PairBank)
      (stepIdx : UInt64) (tokens : List Features.SensorWord),
      (registerTokensCosted chan pair stepIdx (relabelTokens π tokens)).val.chan =
        (registerTokensCosted chan pair stepIdx tokens).val.chan ∧
      (registerTokensCosted chan pair stepIdx (relabelTokens π tokens)).val.pair =
        (registerTokensCosted chan pair stepIdx tokens).val.pair ∧
      (registerTokensCosted chan pair stepIdx (relabelTokens π tokens)).val.curPresent =
        (registerTokensCosted chan pair stepIdx tokens).val.curPresent) :=
  ⟨key1Hash_injective_val, key2Hash_injective_val_a, key2Hash_injective_val_b,
    chanPredHash_injective_val, pairPredHash_injective_val_a, pairPredHash_injective_val_b,
    fun π chan pair stepIdx tokens =>
      let h := registerTokens_relabel_channel_exact π chan pair stepIdx tokens
      ⟨h.1, h.2.1, h.2.2.1⟩⟩

theorem or2_relabel64_set_collision_boundary :
    ∃ v₁ v₂ : UInt64,
      v₁ ≠ v₂ ∧
      chanPredHash v₁ 0 ≠ chanPredHash v₂ 0 ∧
      (chanPredHash v₁ 0 &&& (chPredSets - 1).toUInt64) =
        (chanPredHash v₂ 0 &&& (chPredSets - 1).toUInt64) :=
  ⟨0, 21, by decide, by decide, by decide⟩

theorem or2_idle_lt16_contract (w : WireInterface) (st : Or2State)
    (obs : StructuredObs w.iface.maxTokens w.iface.maxScalars) (baseQ : Array Binary32)
    (hWf : Or2WellFormed w st) (hLt : st.base.stepIdx.toNat < minEvalSeen) :
    let pre := (or2PreLearnCosted (Or2Config.forWire w) st obs).val
    st.chan.admittedChans.size = 0 ∧
    st.pair.admittedPairs.size = 0 ∧
    pre.1.chan.admittedChans.size = 0 ∧
    pre.1.pair.admittedPairs.size = 0 ∧
    pre.2.curFeats.size = 0 ∧
    (evalAllocQCosted (Or2Config.forWire w) pre.1 pre.2.curFeats).val =
      Array.replicate w.iface.maxActions.word.toNat Binary32.zero ∧
    (addAllocQCosted (Or2Config.forWire w) pre.1 pre.2.curFeats baseQ).val = baseQ :=
  or2_idle_lt16 w st obs baseQ hWf hLt

@[expose] def or2WitnessWire : WireInterface :=
  { iface :=
      { maxActions := ⟨1, by decide⟩
        maxTokens := 1
        maxScalars := 0
        signalCount := 0 }
    actionsBounded := by decide
    tokensBounded := by decide
    scalarsBounded := by decide
    signalsBounded := by decide }

@[expose] def or2WitnessObs (val : UInt64) : StructuredObs 1 0 :=
  { tokens := [{ channel := 1, value := val }]
    scalars := Vector.mk #[] rfl
    scalarMask := Vector.mk #[] rfl
    tokensBounded := Nat.le_refl 1 }

private def tau4Const : Binary64 := ⟨4610177804445797704⟩

set_option maxRecDepth 8192 in
private theorem bonferroni_4_eq : bonferroniThreshold64 4 = tau4Const := by decide

private structure WitnessSnap where
  stepIdx : UInt64
  baseE0 : Binary64
  hasBaseE0 : Bool
  baseB0_0 : Binary32
  ch0 : Or2ChanInfo
  nChans : UInt16
  cellTagA : UInt32
  cellGenA : UInt32
  cellLruA : UInt64
  cellMu0A : Binary32
  cellTagB : UInt32
  cellGenB : UInt32
  cellLruB : UInt64
  cellMu0B : Binary32
  prevVal : Option UInt64
  admitted0 : Bool

private def witnessInitSnap : WitnessSnap :=
  { stepIdx := 0
    baseE0 := PortableTrig.zero64
    hasBaseE0 := false
    baseB0_0 := Binary32.zero
    ch0 := Or2ChanInfo.empty
    nChans := 0
    cellTagA := 0
    cellGenA := 0
    cellLruA := 0
    cellMu0A := Binary32.zero
    cellTagB := 0
    cellGenB := 0
    cellLruB := 0
    cellMu0B := Binary32.zero
    prevVal := none
    admitted0 := false }

private def witnessStepSnap (ws : WitnessSnap) (curVal : UInt64) (rewNorm : Binary32) :
    WitnessSnap :=
  let ch0Pre : Or2ChanInfo :=
    if ws.nChans == 0 then
      { Or2ChanInfo.empty with chId := 1, gen := 1, lastSeen := ws.stepIdx, valid := true }
    else
      { ws.ch0 with lastSeen := ws.stepIdx }
  let nChansPre : UInt16 := if ws.nChans == 0 then 1 else ws.nChans
  match ws.prevVal with
  | none =>
    { ws with
      stepIdx := satIncU64 ws.stepIdx
      ch0 := ch0Pre
      nChans := nChansPre
      prevVal := some curVal }
  | some pVal =>
    let y64 := or2Widen ((or2Admit32 rewNorm).project or2TdClip)
    let oldB0 := ws.baseB0_0
    let hatY0 := or2Widen oldB0
    let err0 := or2Sub64 y64 hatY0
    let e0 := or2Mul64 err0 err0
    let ap64 := or2Widen (or2AdmitNonneg32 or2AlphaP)
    let lu64 := or2Widen (or2AdmitNonneg32 or2LambdaU)
    let om64 := or2Sub64 PortableTrig.one64 lu64
    let baseE0' :=
      if !ws.hasBaseE0 then or2AdmitNonneg64 e0
      else or2AdmitNonneg64 (or2Add64 (or2Mul64 om64 ws.baseE0) (or2Mul64 lu64 e0))
    let e0Scale := or2Add64 baseE0' or2ZVarEps64
    let stepB := or2Div64 (or2Mul64 (or2Widen or2AlphaInitBias) err0) PortableTrig.one64
    let baseB0' :=
      (or2Admit32 (or2Narrow (or2Add64 (or2Widen oldB0) stepB))).project or2WeightBound
    let isA := (pVal == 100)
    let tag := if isA then (2106061558 : UInt32) else (2315029218 : UInt32)
    let curTag := if isA then ws.cellTagA else ws.cellTagB
    let curGen := if isA then ws.cellGenA else ws.cellGenB
    let curMu0 := if isA then ws.cellMu0A else ws.cellMu0B
    let hit := (curGen == ch0Pre.gen && curTag == tag)
    let tup :=
      if hit then
        let hatYc := or2Widen curMu0
        let errC := or2Sub64 y64 hatYc
        let ec := or2Mul64 errC errC
        let g := clampUnit64 (or2Div64 (or2Sub64 e0 ec) e0Scale)
        let stepC := or2Div64 (or2Mul64 ap64 errC) PortableTrig.one64
        let mn :=
          (or2Admit32 (or2Narrow (or2Add64 (or2Widen curMu0) stepC))).project or2WeightBound
        (mn, g, satIncU64 ch0Pre.evalSeen)
      else
        let stepC := or2Div64 (or2Mul64 ap64 err0) PortableTrig.one64
        let mn :=
          (or2Admit32 (or2Narrow (or2Add64 (or2Widen oldB0) stepC))).project or2WeightBound
        (mn, PortableTrig.zero64, ch0Pre.evalSeen)
    let muNew := tup.1
    let g64 := tup.2.1
    let evalSeen' := tup.2.2
    let zs := updateZStats g64 lu64 om64
      (ZStats.mk ch0Pre.m ch0Pre.s2 ch0Pre.s1 ch0Pre.w2 ch0Pre.z)
      evalSeen'
    let adm := ch0Pre.valid && decide (minEvalSeen ≤ evalSeen'.toNat) && tau4Const.less zs.z
    let ch0Next : Or2ChanInfo :=
      Or2ChanInfo.mk ch0Pre.chId ch0Pre.gen ch0Pre.lastSeen evalSeen'
        zs.m zs.s2 zs.s1 zs.w2 zs.z ch0Pre.valid adm
    { stepIdx := satIncU64 ws.stepIdx
      baseE0 := baseE0'
      hasBaseE0 := true
      baseB0_0 := baseB0'
      ch0 := ch0Next
      nChans := nChansPre
      cellTagA := if isA then (if hit then ws.cellTagA else tag) else ws.cellTagA
      cellGenA := if isA then (if hit then ws.cellGenA else ch0Pre.gen) else ws.cellGenA
      cellLruA := if isA then ws.stepIdx else ws.cellLruA
      cellMu0A := if isA then muNew else ws.cellMu0A
      cellTagB := if !isA then (if hit then ws.cellTagB else tag) else ws.cellTagB
      cellGenB := if !isA then (if hit then ws.cellGenB else ch0Pre.gen) else ws.cellGenB
      cellLruB := if !isA then ws.stepIdx else ws.cellLruB
      cellMu0B := if !isA then muNew else ws.cellMu0B
      prevVal := some curVal
      admitted0 := adm }

private def witnessRunSnap : Nat → WitnessSnap
  | 0 => witnessInitSnap
  | n + 1 =>
    let prev := witnessRunSnap n
    let curVal : UInt64 := if n % 2 == 0 then 100 else 200
    let prevRew : Binary32 := if (n - 1) % 2 == 0 then Binary32.one else Binary32.one.negate
    witnessStepSnap prev curVal prevRew

private def witnessSnap20 : WitnessSnap :=
  witnessStepSnap (witnessRunSnap 19) 100 Binary32.one

private def witnessSnap21 : WitnessSnap :=
  witnessStepSnap witnessSnap20 100 Binary32.one

private def witnessRunCheck : Nat → WitnessSnap × Bool
  | 0 => (witnessInitSnap, true)
  | n + 1 =>
    let r := witnessRunCheck n
    let curVal : UInt64 := if n % 2 == 0 then 100 else 200
    let prevRew : Binary32 := if (n - 1) % 2 == 0 then Binary32.one else Binary32.one.negate
    (witnessStepSnap r.1 curVal prevRew, r.2 && !r.1.admitted0)

private theorem witnessRunCheck_fst : ∀ n, (witnessRunCheck n).1 = witnessRunSnap n
  | 0 => rfl
  | n + 1 => by
    unfold witnessRunCheck witnessRunSnap
    dsimp only
    rw [witnessRunCheck_fst n]

private theorem witnessRunCheck_snd :
    ∀ n, (witnessRunCheck n).2 = true → ∀ k < n, (witnessRunSnap k).admitted0 = false
  | 0, _, _, hk => by omega
  | n + 1, h, k, hk => by
    unfold witnessRunCheck at h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    by_cases hLt : k < n
    · exact witnessRunCheck_snd n h.1 k hLt
    · have hEq : k = n := by omega
      subst hEq
      rw [← witnessRunCheck_fst k]
      exact h.2

private def witnessSnapsAllOk : Bool :=
  let r19 := witnessRunCheck 19
  let s19 := r19.1
  let s20 := witnessStepSnap s19 100 Binary32.one
  let s21 := witnessStepSnap s20 100 Binary32.one
  r19.2 &&
  s19.admitted0 && s19.ch0.valid && (s19.ch0.chId == 1) && (s19.nChans == 1) &&
  (s19.stepIdx == 19) && (s19.ch0.evalSeen == 16) && (s19.prevVal == some 100) &&
  s20.admitted0 && (s20.nChans == 1) && s20.ch0.valid && (s20.ch0.chId == 1) &&
  (s20.prevVal == some 100) &&
  s21.admitted0 && (s21.nChans == 1) && s21.ch0.valid && (s21.ch0.chId == 1)

set_option maxRecDepth 8192 in
private theorem witnessSnapsAllOk_eq : witnessSnapsAllOk = true := by decide +kernel

private theorem witnessRunSnap_facts :
    (∀ k < 19, (witnessRunSnap k).admitted0 = false) ∧
    (witnessRunSnap 19).admitted0 = true ∧
    (witnessRunSnap 19).ch0.valid = true ∧
    (witnessRunSnap 19).ch0.chId = 1 ∧
    (witnessRunSnap 19).nChans = 1 ∧
    (witnessRunSnap 19).stepIdx = 19 ∧
    (witnessRunSnap 19).ch0.evalSeen = 16 ∧
    (witnessRunSnap 19).prevVal = some 100 ∧
    witnessSnap20.admitted0 = true ∧
    witnessSnap21.admitted0 = true ∧
    witnessSnap20.nChans = 1 ∧ witnessSnap20.ch0.valid = true ∧
    witnessSnap20.ch0.chId = 1 ∧ witnessSnap20.prevVal = some 100 ∧
    witnessSnap21.nChans = 1 ∧ witnessSnap21.ch0.valid = true ∧
    witnessSnap21.ch0.chId = 1 := by
  have h := witnessSnapsAllOk_eq
  unfold witnessSnapsAllOk at h
  dsimp only at h
  rw [witnessRunCheck_fst 19] at h
  change (((((((((((((((((witnessRunCheck 19).2 &&
    (witnessRunSnap 19).admitted0) && (witnessRunSnap 19).ch0.valid) &&
    ((witnessRunSnap 19).ch0.chId == 1)) && ((witnessRunSnap 19).nChans == 1)) &&
    ((witnessRunSnap 19).stepIdx == 19)) && ((witnessRunSnap 19).ch0.evalSeen == 16)) &&
    ((witnessRunSnap 19).prevVal == some 100)) && witnessSnap20.admitted0) &&
    (witnessSnap20.nChans == 1)) && witnessSnap20.ch0.valid) &&
    (witnessSnap20.ch0.chId == 1)) && (witnessSnap20.prevVal == some 100)) &&
    witnessSnap21.admitted0) && (witnessSnap21.nChans == 1)) &&
    witnessSnap21.ch0.valid) && (witnessSnap21.ch0.chId == 1)) = true at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩,
    h14⟩, h15⟩, h16⟩, h17⟩ := h
  exact ⟨witnessRunCheck_snd 19 h1, h2, h3, h4, h5, h6, h7, h8, h9, h14, h10, h11, h12, h13,
    h15, h16, h17⟩

private def MatchesCoreWitness (st : Or2State) (ws : WitnessSnap) : Prop :=
  Or2WellFormed or2WitnessWire st ∧
  st.base.stepIdx = ws.stepIdx ∧
  st.base.baseE0 = ws.baseE0 ∧
  st.base.hasBaseE0 = ws.hasBaseE0 ∧
  getB32 st.base.baseB0 0 = ws.baseB0_0 ∧
  getChan st.chan.chans 0 = ws.ch0 ∧
  st.chan.nChans = ws.nChans ∧
  getU16 st.chan.chMap 193 = (if ws.nChans == 0 then chMapEmpty else 0) ∧
  getU32 st.chan.chCellTag 464 = ws.cellTagA ∧
  getU32 st.chan.chCellGen 464 = ws.cellGenA ∧
  getU64 st.chan.chCellLru 464 = ws.cellLruA ∧
  getB32 st.chan.chCellMu0 464 = ws.cellMu0A ∧
  getU32 st.chan.chCellGen 465 = 0 ∧
  getU64 st.chan.chCellLru 465 = 0 ∧
  getU32 st.chan.chCellTag 398 = ws.cellTagB ∧
  getU32 st.chan.chCellGen 398 = ws.cellGenB ∧
  getU64 st.chan.chCellLru 398 = ws.cellLruB ∧
  getB32 st.chan.chCellMu0 398 = ws.cellMu0B ∧
  getU32 st.chan.chCellGen 399 = 0 ∧
  getU64 st.chan.chCellLru 399 = 0 ∧
  st.chan.admittedChans = (if ws.admitted0 then #[0] else #[]) ∧
  st.pair.admittedPairs = #[] ∧
  st.prev.prevToks = (match ws.prevVal with | none => #[] | some v => #[{ slot := 0, val := v }]) ∧
  st.prev.prevScal = #[] ∧
  (ws.nChans = 0 ∨ ws.nChans = 1) ∧
  (ws.nChans = 0 → ws.ch0.gen = 1) ∧
  (ws.nChans = 1 → ws.ch0.valid = true ∧ ws.ch0.chId = 1 ∧ ws.ch0.gen = 1) ∧
  (ws.cellGenA = 0 ∨ (ws.cellGenA = 1 ∧ ws.cellTagA = 2106061558)) ∧
  (ws.cellGenB = 0 ∨ (ws.cellGenB = 1 ∧ ws.cellTagB = 2315029218))

private def MatchesIdleAlloc (st : Or2State) : Prop :=
  st.prev.prevFeats = #[] ∧
  getBool st.alloc.allocOcc 3508 = false ∧
  getBool st.alloc.allocOcc 3509 = false ∧
  getBool st.alloc.allocOcc 3510 = false ∧
  getBool st.alloc.allocOcc 3511 = false

private theorem getU16_replicate (n : Nat) (v : UInt16) (i : Nat) (hi : i < n) :
    getU16 (Array.replicate n v) i = v := by
  unfold getU16
  simp only [Array.size_replicate, hi, ↓reduceDIte, Array.getElem_replicate]

private theorem getU32_replicate (n : Nat) (v : UInt32) (i : Nat) (hi : i < n) :
    getU32 (Array.replicate n v) i = v := by
  unfold getU32
  simp only [Array.size_replicate, hi, ↓reduceDIte, Array.getElem_replicate]

private theorem getU64_replicate (n : Nat) (v : UInt64) (i : Nat) (hi : i < n) :
    getU64 (Array.replicate n v) i = v := by
  unfold getU64
  simp only [Array.size_replicate, hi, ↓reduceDIte, Array.getElem_replicate]

private theorem getB32_replicate (n : Nat) (v : Binary32) (i : Nat) (hi : i < n) :
    getB32 (Array.replicate n v) i = v := by
  unfold getB32
  simp only [Array.size_replicate, hi, ↓reduceDIte, Array.getElem_replicate]

private theorem getBool_replicate (n : Nat) (v : Bool) (i : Nat) (hi : i < n) :
    getBool (Array.replicate n v) i = v := by
  unfold getBool
  simp only [Array.size_replicate, hi, ↓reduceDIte, Array.getElem_replicate]

private theorem getChan_replicate (n : Nat) (v : Or2ChanInfo) (i : Nat) (hi : i < n) :
    getChan (Array.replicate n v) i = v := by
  unfold getChan
  simp only [Array.size_replicate, hi, ↓reduceDIte, Array.getElem_replicate]

private theorem witnessInit_matches :
    MatchesCoreWitness (or2Init or2WitnessWire 0) witnessInitSnap ∧
    MatchesIdleAlloc (or2Init or2WitnessWire 0) := by
  have hWf := or2Init_wellFormed or2WitnessWire 0
  have hParts :
      let st := or2Init or2WitnessWire 0
      st.base = (or2InitBaseCosted (Or2Config.forWire or2WitnessWire)).val ∧
      st.chan = (or2InitChanBankCosted (Or2Config.forWire or2WitnessWire)).val ∧
      st.pair = (or2InitPairBankCosted 0).val ∧
      st.alloc = (or2InitAllocTableCosted (Or2Config.forWire or2WitnessWire)).val ∧
      st.prev = (or2InitPrevCacheCosted (Or2Config.forWire or2WitnessWire)).val := by
    unfold or2Init or2InitCosted
    simp only [or2CostedBind_val, CostedWith.op_val]
    exact ⟨trivial, trivial, trivial, trivial, trivial⟩
  obtain ⟨hB, hC, hP, hA, hPv⟩ := hParts
  constructor
  · unfold MatchesCoreWitness witnessInitSnap
    refine ⟨hWf, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, Or.inl rfl, (fun _ => by unfold Or2ChanInfo.empty; rfl),
      (fun h => by cases h), Or.inl rfl, Or.inl rfl⟩
    · rw [hB]; unfold or2InitBaseCosted; simp only [or2CostedBind_val, CostedWith.op_val]
    · rw [hB]; unfold or2InitBaseCosted; simp only [or2CostedBind_val, CostedWith.op_val]
    · rw [hB]; unfold or2InitBaseCosted; simp only [or2CostedBind_val, CostedWith.op_val]
    · rw [hB]; unfold or2InitBaseCosted
      simp only [or2CostedBind_val, or2ReplicateArrayCosted_val, CostedWith.op_val]
      exact getB32_replicate _ _ 0 (by decide)
    · rw [hC]; unfold or2InitChanBankCosted
      simp only [or2CostedBind_val, or2ReplicateArrayCosted_val, CostedWith.op_val]
      exact getChan_replicate _ _ 0 (by decide)
    · rw [hC]; unfold or2InitChanBankCosted; simp only [or2CostedBind_val, CostedWith.op_val]
    · rw [hC]; unfold or2InitChanBankCosted
      simp only [or2CostedBind_val, or2ReplicateArrayCosted_val, CostedWith.op_val]
      exact getU16_replicate _ _ 193 (by decide)
    · rw [hC]; unfold or2InitChanBankCosted
      simp only [or2CostedBind_val, or2ReplicateArrayCosted_val, CostedWith.op_val]
      exact getU32_replicate _ _ 464 (by decide)
    · rw [hC]; unfold or2InitChanBankCosted
      simp only [or2CostedBind_val, or2ReplicateArrayCosted_val, CostedWith.op_val]
      exact getU32_replicate _ _ 464 (by decide)
    · rw [hC]; unfold or2InitChanBankCosted
      simp only [or2CostedBind_val, or2ReplicateArrayCosted_val, CostedWith.op_val]
      exact getU64_replicate _ _ 464 (by decide)
    · rw [hC]; unfold or2InitChanBankCosted
      simp only [or2CostedBind_val, or2ReplicateArrayCosted_val, CostedWith.op_val]
      exact getB32_replicate _ _ 464 (by decide)
    · rw [hC]; unfold or2InitChanBankCosted
      simp only [or2CostedBind_val, or2ReplicateArrayCosted_val, CostedWith.op_val]
      exact getU32_replicate _ _ 465 (by decide)
    · rw [hC]; unfold or2InitChanBankCosted
      simp only [or2CostedBind_val, or2ReplicateArrayCosted_val, CostedWith.op_val]
      exact getU64_replicate _ _ 465 (by decide)
    · rw [hC]; unfold or2InitChanBankCosted
      simp only [or2CostedBind_val, or2ReplicateArrayCosted_val, CostedWith.op_val]
      exact getU32_replicate _ _ 398 (by decide)
    · rw [hC]; unfold or2InitChanBankCosted
      simp only [or2CostedBind_val, or2ReplicateArrayCosted_val, CostedWith.op_val]
      exact getU32_replicate _ _ 398 (by decide)
    · rw [hC]; unfold or2InitChanBankCosted
      simp only [or2CostedBind_val, or2ReplicateArrayCosted_val, CostedWith.op_val]
      exact getU64_replicate _ _ 398 (by decide)
    · rw [hC]; unfold or2InitChanBankCosted
      simp only [or2CostedBind_val, or2ReplicateArrayCosted_val, CostedWith.op_val]
      exact getB32_replicate _ _ 398 (by decide)
    · rw [hC]; unfold or2InitChanBankCosted
      simp only [or2CostedBind_val, or2ReplicateArrayCosted_val, CostedWith.op_val]
      exact getU32_replicate _ _ 399 (by decide)
    · rw [hC]; unfold or2InitChanBankCosted
      simp only [or2CostedBind_val, or2ReplicateArrayCosted_val, CostedWith.op_val]
      exact getU64_replicate _ _ 399 (by decide)
    · rw [hC]; unfold or2InitChanBankCosted; simp only [or2CostedBind_val, CostedWith.op_val]; rfl
    · rw [hP]; unfold or2InitPairBankCosted; simp only [or2CostedBind_val, CostedWith.op_val]; rfl
    · rw [hPv]; unfold or2InitPrevCacheCosted; simp only [or2CostedBind_val, CostedWith.op_val]
    · rw [hPv]; unfold or2InitPrevCacheCosted
      simp only [or2CostedBind_val, or2ReplicateArrayCosted_val, CostedWith.op_val]; rfl
  · unfold MatchesIdleAlloc
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hPv]; unfold or2InitPrevCacheCosted; simp only [or2CostedBind_val, CostedWith.op_val]
    · rw [hA]; unfold or2InitAllocTableCosted
      simp only [or2CostedBind_val, or2ReplicateArrayCosted_val, CostedWith.op_val]
      exact getBool_replicate _ _ 3508 (by decide)
    · rw [hA]; unfold or2InitAllocTableCosted
      simp only [or2CostedBind_val, or2ReplicateArrayCosted_val, CostedWith.op_val]
      exact getBool_replicate _ _ 3509 (by decide)
    · rw [hA]; unfold or2InitAllocTableCosted
      simp only [or2CostedBind_val, or2ReplicateArrayCosted_val, CostedWith.op_val]
      exact getBool_replicate _ _ 3510 (by decide)
    · rw [hA]; unfold or2InitAllocTableCosted
      simp only [or2CostedBind_val, or2ReplicateArrayCosted_val, CostedWith.op_val]
      exact getBool_replicate _ _ 3511 (by decide)

private theorem ch1_startIdx :
    ((Acorn.Rng.mix64 1) &&& (chMapSize - 1).toUInt64).toNat = 193 := by decide

private theorem val100_hash_parts :
    let h := chanPredHash 100 0
    (0 * chPredSets + (h &&& (chPredSets - 1).toUInt64).toNat) * chPredWays = 464 ∧
    (h >>> 32).toUInt32 = 2106061558 := by decide

private theorem val200_hash_parts :
    let h := chanPredHash 200 0
    (0 * chPredSets + (h &&& (chPredSets - 1).toUInt64).toNat) * chPredWays = 398 ∧
    (h >>> 32).toUInt32 = 2315029218 := by decide

private theorem key1_1_100_setIdx :
    let k := key1Hash 1 100
    let sets := max 1 (Or2Config.forWire or2WitnessWire).allocSets
    ((k &&& (sets - 1).toUInt64).toNat % sets) * allocWays = 3508 := by decide

private theorem setB32_get_self (arr : Array Binary32) (i : Nat) (v : Binary32)
    (hi : i < arr.size) : getB32 (setB32 arr i v) i = v := by
  unfold getB32 setB32
  simp only [hi, ↓reduceDIte, Array.size_set, Array.getElem_set_self]

private theorem setU16_get_self (arr : Array UInt16) (i : Nat) (v : UInt16)
    (hi : i < arr.size) : getU16 (setU16 arr i v) i = v := by
  unfold getU16 setU16
  simp only [hi, ↓reduceDIte, Array.size_set, Array.getElem_set_self]

private theorem setU32_get_self (arr : Array UInt32) (i : Nat) (v : UInt32)
    (hi : i < arr.size) : getU32 (setU32 arr i v) i = v := by
  unfold getU32 setU32
  simp only [hi, ↓reduceDIte, Array.size_set, Array.getElem_set_self]

private theorem setU32_get_ne (arr : Array UInt32) (i j : Nat) (v : UInt32) (hne : i ≠ j) :
    getU32 (setU32 arr i v) j = getU32 arr j := by
  unfold getU32 setU32
  by_cases hi : i < arr.size
  · simp only [hi, ↓reduceDIte, Array.size_set]
    by_cases hj : j < arr.size
    · simp only [hj, ↓reduceDIte]
      exact Array.getElem_set_ne hi hj hne
    · simp only [hj, ↓reduceDIte]
  · simp only [hi, ↓reduceDIte]

private theorem setU64_get_self (arr : Array UInt64) (i : Nat) (v : UInt64)
    (hi : i < arr.size) : getU64 (setU64 arr i v) i = v := by
  unfold getU64 setU64
  simp only [hi, ↓reduceDIte, Array.size_set, Array.getElem_set_self]

private theorem setU64_get_ne (arr : Array UInt64) (i j : Nat) (v : UInt64) (hne : i ≠ j) :
    getU64 (setU64 arr i v) j = getU64 arr j := by
  unfold getU64 setU64
  by_cases hi : i < arr.size
  · simp only [hi, ↓reduceDIte, Array.size_set]
    by_cases hj : j < arr.size
    · simp only [hj, ↓reduceDIte]
      exact Array.getElem_set_ne hi hj hne
    · simp only [hj, ↓reduceDIte]
  · simp only [hi, ↓reduceDIte]

private theorem setB32_get_ne (arr : Array Binary32) (i j : Nat) (v : Binary32) (hne : i ≠ j) :
    getB32 (setB32 arr i v) j = getB32 arr j := by
  unfold getB32 setB32
  by_cases hi : i < arr.size
  · simp only [hi, ↓reduceDIte, Array.size_set]
    by_cases hj : j < arr.size
    · simp only [hj, ↓reduceDIte]
      exact Array.getElem_set_ne hi hj hne
    · simp only [hj, ↓reduceDIte]
  · simp only [hi, ↓reduceDIte]

private theorem setBool_get_self (arr : Array Bool) (i : Nat) (v : Bool)
    (hi : i < arr.size) : getBool (setBool arr i v) i = v := by
  unfold getBool setBool
  simp only [hi, ↓reduceDIte, Array.size_set, Array.getElem_set_self]

private theorem setBool_get_ne (arr : Array Bool) (i j : Nat) (v : Bool) (hne : i ≠ j) :
    getBool (setBool arr i v) j = getBool arr j := by
  unfold getBool setBool
  by_cases hi : i < arr.size
  · simp only [hi, ↓reduceDIte, Array.size_set]
    by_cases hj : j < arr.size
    · simp only [hj, ↓reduceDIte]
      exact Array.getElem_set_ne hi hj hne
    · simp only [hj, ↓reduceDIte]
  · simp only [hi, ↓reduceDIte]

private theorem setChan_get_self (arr : Array Or2ChanInfo) (i : Nat) (v : Or2ChanInfo)
    (hi : i < arr.size) : getChan (setChan arr i v) i = v := by
  unfold getChan setChan
  simp only [hi, ↓reduceDIte, Array.size_set, Array.getElem_set_self]

private theorem or2FoldNatCosted_zero {α : Type} (init : α)
    (f : α → Nat → CostedWith Or2Site α) :
    (or2FoldNatCosted 0 init f).val = init := by
  unfold or2FoldNatCosted or2FoldNatRecCosted; rw [CostedWith.op_val]

private theorem or2FoldNatCosted_one {α : Type} (init : α)
    (f : α → Nat → CostedWith Or2Site α) :
    (or2FoldNatCosted 1 init f).val = (f init 0).val := by
  unfold or2FoldNatCosted or2FoldNatRecCosted
  rw [CostedWith.charge_val, or2CostedBind_val]
  unfold or2FoldNatRecCosted
  rw [CostedWith.op_val]

private theorem or2FoldNatCosted_of_eq_zero {α : Type} (n : Nat) (hn : n = 0) (init : α)
    (f : α → Nat → CostedWith Or2Site α) :
    (or2FoldNatCosted n init f).val = init := by
  subst hn
  exact or2FoldNatCosted_zero init f

private theorem or2FoldNatCosted_of_eq_one {α : Type} (n : Nat) (hn : n = 1) (init : α)
    (f : α → Nat → CostedWith Or2Site α) :
    (or2FoldNatCosted n init f).val = (f init 0).val := by
  subst hn
  exact or2FoldNatCosted_one init f

private theorem witness_findOrAllocChan1 (st : Or2State) (ws : WitnessSnap)
    (hM : MatchesCoreWitness st ws) :
    let res := (findOrAllocChanCosted st.chan st.pair st.base.stepIdx 1).val
    res.slot = 0 ∧
    res.pair = st.pair ∧
    res.chan.chans.size = cMax ∧
    getChan res.chan.chans 0 =
      (if ws.nChans == 0 then
        { Or2ChanInfo.empty with chId := 1, gen := 1, lastSeen := ws.stepIdx, valid := true }
       else
        { ws.ch0 with lastSeen := ws.stepIdx }) ∧
    res.chan.nChans = (if ws.nChans == 0 then 1 else ws.nChans) ∧
    getU16 res.chan.chMap 193 = 0 ∧
    res.chan.chCellTag = st.chan.chCellTag ∧
    res.chan.chCellGen = st.chan.chCellGen ∧
    res.chan.chCellLru = st.chan.chCellLru ∧
    res.chan.chCellMu0 = st.chan.chCellMu0 ∧
    res.chan.chCellMus = st.chan.chCellMus ∧
    res.chan.admittedChans = st.chan.admittedChans := by
  rcases hM with ⟨hWf, hSi, _, _, _, hCh0, hNc, hMap, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, hNcCases, hNc0Gen, hNc1, _, _⟩
  unfold findOrAllocChanCosted
  rw [or2CostedBind_val, ch1_startIdx]
  have hCh0Lt : 0 < st.chan.chans.size := by rw [hWf.chanWf.chansSize]; decide
  have hMapLt : 193 < st.chan.chMap.size := by rw [hWf.chanWf.chMapSizeEq]; decide
  rcases hNcCases with hNc0 | hNcOne
  · have hMapEmpty : getU16 st.chan.chMap 193 = chMapEmpty := by rw [hMap, hNc0]; rfl
    have hProbe : (probeChMapRecCosted st.chan.chans st.chan.chMap 1 chMapSize 193).val =
        ⟨false, 193⟩ := by
      unfold chMapSize probeChMapRecCosted
      rw [CostedWith.charge_val]
      simp only [hMapEmpty, beq_self_eq_true, ↓reduceIte, CostedWith.op_val]
    rw [hProbe, CostedWith.ite_val]
    simp only [Bool.false_eq_true, ↓reduceIte, CostedWith.ite_val]
    have hLtCMax : decide (st.chan.nChans.toNat < cMax) = true := by rw [hNc, hNc0]; decide
    simp only [hLtCMax, ↓reduceIte, CostedWith.op_val]
    have hN0 : st.chan.nChans.toNat = 0 := by rw [hNc, hNc0]; decide
    refine ⟨by rw [hNc, hNc0]; rfl, trivial, (setChan_size _ _ _).trans hWf.chanWf.chansSize, ?_,
      by rw [hNc, hNc0]; rfl, ?_, trivial, trivial, trivial, trivial, trivial, trivial⟩
    · rw [hN0, setChan_get_self _ _ _ hCh0Lt, hSi, hNc0]; rfl
    · rw [setU16_get_self _ _ _ hMapLt, hNc, hNc0]; rfl
  · have hMap0 : getU16 st.chan.chMap 193 = 0 := by rw [hMap, hNcOne]; rfl
    obtain ⟨hVal1, hId1, _⟩ := hNc1 hNcOne
    have hProbe : (probeChMapRecCosted st.chan.chans st.chan.chMap 1 chMapSize 193).val =
        ⟨true, 0⟩ := by
      unfold chMapSize probeChMapRecCosted
      rw [CostedWith.charge_val, hMap0]
      have hNeEmpty : ¬(((0 : UInt16) == chMapEmpty) = true) := by decide
      have hMatch : (decide ((0 : UInt16).toNat < cMax) &&
          (getChan st.chan.chans (0 : UInt16).toNat).valid &&
          ((getChan st.chan.chans (0 : UInt16).toNat).chId == 1)) = true := by
        change (decide ((0 : UInt16).toNat < cMax) && (getChan st.chan.chans 0).valid &&
          ((getChan st.chan.chans 0).chId == 1)) = true
        rw [hCh0, hVal1, hId1]; decide
      rw [ite_eq_right hNeEmpty]
      dsimp only
      rw [ite_eq_left hMatch, CostedWith.op_val]; rfl
    rw [hProbe, CostedWith.ite_val]
    simp only [↓reduceIte, CostedWith.op_val]
    refine ⟨rfl, trivial, (setChan_size _ _ _).trans hWf.chanWf.chansSize, ?_,
      by rw [hNc, hNcOne]; rfl, hMap0, trivial, trivial, trivial, trivial, trivial, trivial⟩
    rw [setChan_get_self _ _ _ hCh0Lt, hCh0, hSi, hNcOne]; rfl

private theorem witness_core_step_sim (st : Or2State) (ws : WitnessSnap) (curVal : UInt64)
    (rewNorm td : Binary32)
    (hM : MatchesCoreWitness st ws)
    (hPrevDom : ∀ v, ws.prevVal = some v → v = 100 ∨ v = 200) :
    let cfg := Or2Config.forWire or2WitnessWire
    let pre := (or2PreLearnCosted cfg st (or2WitnessObs curVal)).val
    let post := (or2PostLearnCosted cfg pre.1 pre.2 ws.prevVal.isSome 0 rewNorm td).val
    MatchesCoreWitness post (witnessStepSnap ws curVal rewNorm) ∧
    (ws.admitted0 = false → pre.2.curFeats = #[] ∧ pre.1.alloc = st.alloc) ∧
    (st.prev.prevFeats = #[] → post.alloc = pre.1.alloc) := by
  have hM0 := hM
  rcases hM with ⟨hWf, hSi, hBE0, hHBE0, hBB0, hCh0, hNc, hMap,
    hTagA, hGenA, hLruA, hMuA, hGenA1, hLruA1,
    hTagB, hGenB, hLruB, hMuB, hGenB1, hLruB1,
    hAdmCh, hAdmPr, hPrevT, hPrevS, hNcCases, hNc0Gen, hNc1, hGenADom, hGenBDom⟩
  let cfg := Or2Config.forWire or2WitnessWire
  have hPreWf := or2PreLearn_preserves_wf or2WitnessWire st (or2WitnessObs curVal) hWf
  have hPostWf := or2PostLearn_preserves_wf or2WitnessWire
    (or2PreLearnCosted cfg st (or2WitnessObs curVal)).val.1
    (or2PreLearnCosted cfg st (or2WitnessObs curVal)).val.2
    ws.prevVal.isSome 0 rewNorm td hPreWf.1 hPreWf.2.1
  have hFind := witness_findOrAllocChan1 st ws hM0
  generalize hFRes : (findOrAllocChanCosted st.chan st.pair st.base.stepIdx 1).val = fRes at hFind
  have hEn : (!cfg.enableAlloc) = false := rfl
  have hScal : (extractScalarsCosted cfg (or2WitnessObs curVal)).val = #[] := by
    unfold extractScalarsCosted; exact or2FoldNatCosted_zero _ _
  have hReg : (registerTokensCosted st.chan st.pair st.base.stepIdx
      (or2WitnessObs curVal).tokens).val =
      { chan := fRes.chan, pair := st.pair,
        curToks := #[{ slot := 0, val := curVal }],
        curPresent := setBool (Array.replicate cMax false) 0 true,
        curSlotVal := setU64 (Array.replicate cMax 0) 0 curVal } := by
    unfold registerTokensCosted or2WitnessObs
    simp only [or2CostedBind_val, or2ReplicateArrayCosted_val, CostedWith.foldl_val,
      List.foldl_cons, List.foldl_nil]
    unfold registerOneTokenCosted
    rw [or2CostedBind_val, CostedWith.op_val, hFRes]
    change RegTokAcc.mk fRes.chan fRes.pair
      ((#[] : Array Or2PrevTok).push (Or2PrevTok.mk fRes.slot curVal))
      (setBool (Array.replicate cMax false) fRes.slot.toNat true)
      (setU64 (Array.replicate cMax 0) fRes.slot.toNat curVal) = _
    rw [hFind.1, hFind.2.1]; rfl
  generalize hExtRes : (extractActiveFeatsCosted cfg
    { base := st.base, chan := fRes.chan, pair := st.pair, alloc := st.alloc, prev := st.prev }
    (setBool (Array.replicate cMax false) 0 true)
    (setU64 (Array.replicate cMax 0) 0 curVal) #[]).val = extRes
  have hPreEq :
      (or2PreLearnCosted cfg st (or2WitnessObs curVal)).val =
      ({ base := st.base, chan := fRes.chan, pair := st.pair, alloc := extRes.1, prev := st.prev },
       { curFeats := extRes.2,
         curToks := #[{ slot := 0, val := curVal }],
         curScal := #[],
         curPresent := setBool (Array.replicate cMax false) 0 true,
         curSlotVal := setU64 (Array.replicate cMax 0) 0 curVal }) := by
    unfold or2PreLearnCosted
    rw [or2CostedBind_val, CostedWith.ite_val]
    simp only [hEn, Bool.false_eq_true, ↓reduceIte, or2CostedBind_val, CostedWith.op_val]
    rw [hScal, hReg, hExtRes]
  have hIdleExt : ws.admitted0 = false → extRes.2 = #[] ∧ extRes.1 = st.alloc := by
    intro hIdle
    have hAdmEmpty : fRes.chan.admittedChans = #[] := by
      rw [hFind.2.2.2.2.2.2.2.2.2.2.2, hAdmCh, hIdle]; rfl
    have hExtEq : extRes = (st.alloc, #[]) := by
      rw [← hExtRes]
      unfold extractActiveFeatsCosted
      rw [CostedWith.ite_val]
      simp only [hEn, Bool.false_eq_true, ↓reduceIte, or2CostedBind_val]
      have hS1 : (extractSingleFeatsCosted cfg fRes.chan st.alloc
          (setBool (Array.replicate cMax false) 0 true)
          (setU64 (Array.replicate cMax 0) 0 curVal) #[]
          st.base.stepIdx).val = (st.alloc, #[]) := by
        unfold extractSingleFeatsCosted; rw [hAdmEmpty]; exact or2FoldNatCosted_zero _ _
      rw [hS1]
      unfold extractPairFeatsCosted; rw [hAdmPr]; exact or2FoldNatCosted_zero _ _
    rw [hExtEq]; exact ⟨rfl, rfl⟩
  have hNChansPre : fRes.chan.nChans = 1 := by
    rw [hFind.2.2.2.2.1]
    rcases hNcCases with h0 | h1
    · simp [h0]
    · simp [h1]
  have hCh0PreProps : (getChan fRes.chan.chans 0).valid = true ∧
      (getChan fRes.chan.chans 0).chId = 1 ∧ (getChan fRes.chan.chans 0).gen = 1 := by
    rw [hFind.2.2.2.1]
    rcases hNcCases with h0 | h1
    · rw [h0]; exact ⟨rfl, rfl, rfl⟩
    · rw [h1]; exact hNc1 h1
  have hAllocNoopOfEmpty : st.prev.prevFeats = #[] →
      (updateAllocReadoutCosted cfg extRes.1 st.prev.prevFeats 0 td).val = extRes.1 := by
    intro hPf
    unfold updateAllocReadoutCosted
    rw [hPf, CostedWith.ite_val]
    simp only [Array.isEmpty_empty, Bool.or_true, ↓reduceIte, CostedWith.op_val]
  cases hPrevOpt : ws.prevVal with
  | none =>
    dsimp only
    rw [hPreEq] at hPostWf ⊢
    unfold or2PostLearnCosted at hPostWf ⊢
    rw [CostedWith.ite_val] at hPostWf ⊢
    simp only [hPrevOpt, Option.isSome_none, Bool.not_false, ↓reduceIte,
      CostedWith.op_val] at hPostWf ⊢
    refine ⟨?_, hIdleExt, fun _ => trivial⟩
    unfold witnessStepSnap MatchesCoreWitness
    simp only [hPrevOpt]
    refine ⟨hPostWf, by rw [hSi], hBE0, hHBE0, hBB0, hFind.2.2.2.1, hFind.2.2.2.2.1,
      by rw [hFind.2.2.2.2.2.1, ← hFind.2.2.2.2.1, hNChansPre]; rfl,
      by rw [hFind.2.2.2.2.2.2.1]; exact hTagA,
      by rw [hFind.2.2.2.2.2.2.2.1]; exact hGenA,
      by rw [hFind.2.2.2.2.2.2.2.2.1]; exact hLruA,
      by rw [hFind.2.2.2.2.2.2.2.2.2.1]; exact hMuA,
      by rw [hFind.2.2.2.2.2.2.2.1]; exact hGenA1,
      by rw [hFind.2.2.2.2.2.2.2.2.1]; exact hLruA1,
      by rw [hFind.2.2.2.2.2.2.1]; exact hTagB,
      by rw [hFind.2.2.2.2.2.2.2.1]; exact hGenB,
      by rw [hFind.2.2.2.2.2.2.2.2.1]; exact hLruB,
      by rw [hFind.2.2.2.2.2.2.2.2.2.1]; exact hMuB,
      by rw [hFind.2.2.2.2.2.2.2.1]; exact hGenB1,
      by rw [hFind.2.2.2.2.2.2.2.2.1]; exact hLruB1,
      by rw [hFind.2.2.2.2.2.2.2.2.2.2.2]; exact hAdmCh,
      hAdmPr, trivial, trivial,
      Or.inr (by rw [← hFind.2.2.2.2.1]; exact hNChansPre),
      (fun h0 => by rw [← hFind.2.2.2.2.1, hNChansPre] at h0; cases h0),
      (fun _ => by rw [← hFind.2.2.2.1]; exact hCh0PreProps),
      hGenADom, hGenBDom⟩
  | some pVal =>
    dsimp only
    rw [hPreEq] at hPostWf ⊢
    rw [hPrevOpt] at hPostWf
    unfold or2PostLearnCosted at hPostWf ⊢
    rw [CostedWith.ite_val] at hPostWf ⊢
    simp only [Option.isSome_some, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      or2CostedBind_val] at hPostWf ⊢
    rw [CostedWith.ite_val] at hPostWf ⊢
    have hEn0 : (!(Or2Config.forWire or2WitnessWire).enableAlloc) = false := rfl
    simp only [hEn0, Bool.false_eq_true, ↓reduceIte, or2CostedBind_val,
      CostedWith.op_val] at hPostWf ⊢
    have hBase0Lt : 0 < st.base.baseB0.size := by rw [hWf.baseWf.baseB0Size]; decide
    have hBaseEq :
        (updateBaselineCosted cfg st.base st.prev.prevScal 0 rewNorm).val =
        let y64 := or2Widen ((or2Admit32 rewNorm).project or2TdClip)
        let oldB0 := ws.baseB0_0
        let hatY0 := or2Widen oldB0
        let err0 := or2Sub64 y64 hatY0
        let e0 := or2Mul64 err0 err0
        let ap64 := or2Widen (or2AdmitNonneg32 or2AlphaP)
        let lu64 := or2Widen (or2AdmitNonneg32 or2LambdaU)
        let om64 := or2Sub64 PortableTrig.one64 lu64
        let baseE0' :=
          if !ws.hasBaseE0 then or2AdmitNonneg64 e0
          else or2AdmitNonneg64 (or2Add64 (or2Mul64 om64 ws.baseE0) (or2Mul64 lu64 e0))
        let e0Scale := or2Add64 baseE0' or2ZVarEps64
        let stepB := or2Div64 (or2Mul64 (or2Widen or2AlphaInitBias) err0) PortableTrig.one64
        let newB0 :=
          (or2Admit32 (or2Narrow (or2Add64 (or2Widen oldB0) stepB))).project or2WeightBound
        ({ stepIdx := st.base.stepIdx, baseE0 := baseE0', hasBaseE0 := true,
           baseB0 := setB32 st.base.baseB0 0 newB0, baseBs := st.base.baseBs },
         { y64 := y64, hatY0 := hatY0, err0 := err0, e0 := e0, sNorm64 := PortableTrig.one64,
           ap64 := ap64, lu64 := lu64, om64 := om64, e0Scale := e0Scale,
           oldB0 := oldB0, oldBs := #[] }) := by
      unfold updateBaselineCosted
      rw [or2CostedBind_val, or2CostedBind_val, CostedWith.op_val]
      have hSh : (computeSNormAndHatY0Costed cfg.scalCount (0 * cfg.scalCount) st.base.baseBs
          st.prev.prevScal (getB32 st.base.baseB0 0)).val =
          { sNorm64 := PortableTrig.one64, hatY0 := or2Widen ws.baseB0_0, oldBs := #[] } := by
        unfold computeSNormAndHatY0Costed
        rw [or2FoldNatCosted_of_eq_zero cfg.scalCount rfl, hBB0]; rfl
      have hBs : ∀ stepB, (updateBaseBsCosted cfg.scalCount (0 * cfg.scalCount) st.base.baseBs
          st.prev.prevScal stepB).val = st.base.baseBs := fun _ => by
        unfold updateBaseBsCosted; exact or2FoldNatCosted_of_eq_zero cfg.scalCount rfl _ _
      have hOneLess : PortableTrig.one64.less PortableTrig.one64 = false := by decide
      rw [hSh, hBs, hBB0, hBE0, hHBE0]
      simp only [hOneLess, Bool.false_eq_true, ↓reduceIte]; rfl
    generalize hBRes : (updateBaselineCosted cfg st.base st.prev.prevScal 0 rewNorm).val = bRes
      at hBaseEq hPostWf ⊢
    let ctx := bRes.2
    have hChPredCells : fRes.chan.chCellTag.size = chPredCells ∧
        fRes.chan.chCellGen.size = chPredCells ∧
        fRes.chan.chCellLru.size = chPredCells ∧
        fRes.chan.chCellMu0.size = chPredCells := by
      rw [hFind.2.2.2.2.2.2.1, hFind.2.2.2.2.2.2.2.1, hFind.2.2.2.2.2.2.2.2.1,
        hFind.2.2.2.2.2.2.2.2.2.1]
      exact ⟨hWf.chanWf.chCellTagSize, hWf.chanWf.chCellGenSize, hWf.chanWf.chCellLruSize,
        hWf.chanWf.chCellMu0Size⟩
    have hTagA' : getU32 fRes.chan.chCellTag 464 = ws.cellTagA := by
      rw [hFind.2.2.2.2.2.2.1]; exact hTagA
    have hGenA' : getU32 fRes.chan.chCellGen 464 = ws.cellGenA := by
      rw [hFind.2.2.2.2.2.2.2.1]; exact hGenA
    have hLruA' : getU64 fRes.chan.chCellLru 464 = ws.cellLruA := by
      rw [hFind.2.2.2.2.2.2.2.2.1]; exact hLruA
    have hMuA' : getB32 fRes.chan.chCellMu0 464 = ws.cellMu0A := by
      rw [hFind.2.2.2.2.2.2.2.2.2.1]; exact hMuA
    have hGenA1' : getU32 fRes.chan.chCellGen 465 = 0 := by
      rw [hFind.2.2.2.2.2.2.2.1]; exact hGenA1
    have hLruA1' : getU64 fRes.chan.chCellLru 465 = 0 := by
      rw [hFind.2.2.2.2.2.2.2.2.1]; exact hLruA1
    have hTagB' : getU32 fRes.chan.chCellTag 398 = ws.cellTagB := by
      rw [hFind.2.2.2.2.2.2.1]; exact hTagB
    have hGenB' : getU32 fRes.chan.chCellGen 398 = ws.cellGenB := by
      rw [hFind.2.2.2.2.2.2.2.1]; exact hGenB
    have hLruB' : getU64 fRes.chan.chCellLru 398 = ws.cellLruB := by
      rw [hFind.2.2.2.2.2.2.2.2.1]; exact hLruB
    have hMuB' : getB32 fRes.chan.chCellMu0 398 = ws.cellMu0B := by
      rw [hFind.2.2.2.2.2.2.2.2.2.1]; exact hMuB
    have hGenB1' : getU32 fRes.chan.chCellGen 399 = 0 := by
      rw [hFind.2.2.2.2.2.2.2.1]; exact hGenB1
    have hLruB1' : getU64 fRes.chan.chCellLru 399 = 0 := by
      rw [hFind.2.2.2.2.2.2.2.2.1]; exact hLruB1
    have hHitEq : ∀ (cell : Nat),
        (updateChanCellHitCosted cfg.scalCount cell st.base.stepIdx
          (getChan fRes.chan.chans 0).evalSeen ctx st.prev.prevScal
          fRes.chan.chCellTag fRes.chan.chCellGen fRes.chan.chCellLru
          fRes.chan.chCellMu0 fRes.chan.chCellMus).val =
        (let hatYc := or2Widen (getB32 fRes.chan.chCellMu0 cell)
         let errC := or2Sub64 ctx.y64 hatYc
         let ec := or2Mul64 errC errC
         let g := clampUnit64 (or2Div64 (or2Sub64 ctx.e0 ec) ctx.e0Scale)
         let stepC := or2Div64 (or2Mul64 ctx.ap64 errC) ctx.sNorm64
         let muNew := (or2Admit32 (or2Narrow
           (or2Add64 (or2Widen (getB32 fRes.chan.chCellMu0 cell)) stepC))).project or2WeightBound
         { tag := fRes.chan.chCellTag, gen := fRes.chan.chCellGen,
           lru := setU64 fRes.chan.chCellLru cell st.base.stepIdx,
           mu0 := setB32 fRes.chan.chCellMu0 cell muNew,
           mus := fRes.chan.chCellMus, g64 := g, ec := ec,
           evalSeen := satIncU64 (getChan fRes.chan.chans 0).evalSeen }) := by
      intro cell
      unfold updateChanCellHitCosted evalChanCellHatYCosted updateChanCellMusHitCosted
      rw [or2CostedBind_val, or2FoldNatCosted_of_eq_zero cfg.scalCount rfl,
        or2CostedBind_val, or2FoldNatCosted_of_eq_zero cfg.scalCount rfl, CostedWith.op_val]
    have hMissEq : ∀ (cell : Nat) (tag : UInt32),
        (updateChanCellMissCosted cfg.scalCount cell tag (getChan fRes.chan.chans 0).gen
          st.base.stepIdx (getChan fRes.chan.chans 0).evalSeen ctx st.prev.prevScal
          fRes.chan.chCellTag fRes.chan.chCellGen fRes.chan.chCellLru
          fRes.chan.chCellMu0 fRes.chan.chCellMus).val =
        (let stepC := or2Div64 (or2Mul64 ctx.ap64 ctx.err0) ctx.sNorm64
         let muNew := (or2Admit32 (or2Narrow
           (or2Add64 (or2Widen ctx.oldB0) stepC))).project or2WeightBound
         { tag := setU32 fRes.chan.chCellTag cell tag,
           gen := setU32 fRes.chan.chCellGen cell (getChan fRes.chan.chans 0).gen,
           lru := setU64 fRes.chan.chCellLru cell st.base.stepIdx,
           mu0 := setB32 fRes.chan.chCellMu0 cell muNew,
           mus := fRes.chan.chCellMus, g64 := PortableTrig.zero64, ec := ctx.e0,
           evalSeen := (getChan fRes.chan.chans 0).evalSeen }) := by
      intro cell tag
      unfold updateChanCellMissCosted
      rw [or2CostedBind_val, or2FoldNatCosted_of_eq_zero cfg.scalCount rfl, CostedWith.op_val]
    have hChPred :
        let c1 := (updateChanPredictorsCosted cfg fRes.chan st.prev.prevToks st.prev.prevScal
          st.base.stepIdx 0 ctx).val.1
        let ch0Pre := getChan fRes.chan.chans 0
        let isA := (pVal == 100)
        let tag := if isA then (2106061558 : UInt32) else (2315029218 : UInt32)
        let curTag := if isA then ws.cellTagA else ws.cellTagB
        let curGen := if isA then ws.cellGenA else ws.cellGenB
        let curMu0 := if isA then ws.cellMu0A else ws.cellMu0B
        let hit := (curGen == ch0Pre.gen && curTag == tag)
        let tup :=
          if hit then
            let hatYc := or2Widen curMu0
            let errC := or2Sub64 ctx.y64 hatYc
            let ec := or2Mul64 errC errC
            let g := clampUnit64 (or2Div64 (or2Sub64 ctx.e0 ec) ctx.e0Scale)
            let stepC := or2Div64 (or2Mul64 ctx.ap64 errC) ctx.sNorm64
            let mn := (or2Admit32 (or2Narrow
              (or2Add64 (or2Widen curMu0) stepC))).project or2WeightBound
            (mn, g, satIncU64 ch0Pre.evalSeen)
          else
            let stepC := or2Div64 (or2Mul64 ctx.ap64 ctx.err0) ctx.sNorm64
            let mn := (or2Admit32 (or2Narrow
              (or2Add64 (or2Widen ctx.oldB0) stepC))).project or2WeightBound
            (mn, PortableTrig.zero64, ch0Pre.evalSeen)
        let muNew := tup.1
        let g64 := tup.2.1
        let evalSeen' := tup.2.2
        let zs := updateZStats g64 ctx.lu64 ctx.om64
          (ZStats.mk ch0Pre.m ch0Pre.s2 ch0Pre.s1 ch0Pre.w2 ch0Pre.z)
          evalSeen'
        c1.chans.size = cMax ∧
        getChan c1.chans 0 =
          Or2ChanInfo.mk ch0Pre.chId ch0Pre.gen ch0Pre.lastSeen evalSeen'
            zs.m zs.s2 zs.s1 zs.w2 zs.z ch0Pre.valid ch0Pre.admitted ∧
        c1.nChans = 1 ∧
        getU16 c1.chMap 193 = 0 ∧
        getU32 c1.chCellTag 464 =
          (if isA then (if hit then ws.cellTagA else tag) else ws.cellTagA) ∧
        getU32 c1.chCellGen 464 =
          (if isA then (if hit then ws.cellGenA else ch0Pre.gen) else ws.cellGenA) ∧
        getU64 c1.chCellLru 464 = (if isA then ws.stepIdx else ws.cellLruA) ∧
        getB32 c1.chCellMu0 464 = (if isA then muNew else ws.cellMu0A) ∧
        getU32 c1.chCellGen 465 = 0 ∧
        getU64 c1.chCellLru 465 = 0 ∧
        getU32 c1.chCellTag 398 =
          (if !isA then (if hit then ws.cellTagB else tag) else ws.cellTagB) ∧
        getU32 c1.chCellGen 398 =
          (if !isA then (if hit then ws.cellGenB else ch0Pre.gen) else ws.cellGenB) ∧
        getU64 c1.chCellLru 398 = (if !isA then ws.stepIdx else ws.cellLruB) ∧
        getB32 c1.chCellMu0 398 = (if !isA then muNew else ws.cellMu0B) ∧
        getU32 c1.chCellGen 399 = 0 ∧
        getU64 c1.chCellLru 399 = 0 := by
      unfold updateChanPredictorsCosted
      simp only [or2CostedBind_val, or2ReplicateArrayCosted_val, CostedWith.op_val]
      rw [hPrevT, hPrevOpt]
      rw [or2FoldNatCosted_of_eq_one (#[Or2PrevTok.mk 0 pVal] : Array Or2PrevTok).size rfl]
      unfold updateOneChanPredCosted
      have hGet0 : getTok #[Or2PrevTok.mk 0 pVal] 0 = Or2PrevTok.mk 0 pVal := rfl
      rw [hGet0, CostedWith.ite_val]
      have hSkipF : (decide (cMax ≤ (0 : UInt16).toNat) ||
          !(getChan fRes.chan.chans (0 : UInt16).toNat).valid ||
          getBool (Array.replicate cMax false) (0 : UInt16).toNat) = false := by
        change (decide (cMax ≤ 0) || !(getChan fRes.chan.chans 0).valid ||
          getBool (Array.replicate cMax false) 0) = false
        rw [hCh0PreProps.1, getBool_replicate _ _ 0 (by decide)]; decide
      simp only [hSkipF, Bool.false_eq_true, ↓reduceIte]
      have hU16Zero : (0 : UInt16).toNat = 0 := rfl
      rw [hU16Zero]
      have hCellLt464 : 464 < chPredCells := by decide
      have hCellLt398 : 398 < chPredCells := by decide
      have hChF0Lt : 0 < fRes.chan.chans.size := by rw [hFind.2.2.1]; decide
      have hGen1 : (getChan fRes.chan.chans 0).gen = 1 := hCh0PreProps.2.2
      have hBindIteF : ∀ {α β : Type} (b : Bool) (t e : Unit → CostedWith Or2Site α)
          (f : α → CostedWith Or2Site β) (v : α),
          b = false → (e ()).val = v →
          (CostedWith.bind (CostedWith.ite b t e) f).val = (f v).val := by
        intro _ _ b t e f v hb hv; rw [or2CostedBind_val, CostedWith.ite_val, hb]; simp [hv]
      have hBindIteT : ∀ {α β : Type} (b : Bool) (t e : Unit → CostedWith Or2Site α)
          (f : α → CostedWith Or2Site β) (v : α),
          b = true → (t ()).val = v →
          (CostedWith.bind (CostedWith.ite b t e) f).val = (f v).val := by
        intro _ _ b t e f v hb hv; rw [or2CostedBind_val, CostedWith.ite_val, hb]; simp [hv]
      rcases hPrevDom pVal hPrevOpt with rfl | rfl
      · have hBase464 := val100_hash_parts.1
        have hTag100 := val100_hash_parts.2
        have hLookup : lookup2WayCell fRes.chan.chCellTag fRes.chan.chCellGen fRes.chan.chCellLru
            464 (getChan fRes.chan.chans 0).gen 2106061558 =
            ⟨ws.cellGenA == (getChan fRes.chan.chans 0).gen && ws.cellTagA == 2106061558, 0⟩ := by
          unfold lookup2WayCell
          dsimp only
          rw [hGenA', hTagA', hGenA1', hLruA1', hGen1]
          rcases hGenADom with hG0 | ⟨hG1, hT1⟩
          · simp [hG0]
          · simp [hG1, hT1]
        rw [hBase464, hTag100, hLookup]
        rcases hGenADom with hG0 | ⟨hG1, hT1⟩
        · have hHitF : (ws.cellGenA == (getChan fRes.chan.chans 0).gen &&
              ws.cellTagA == 2106061558) = false := by simp [hG0, hGen1]
          rw [hBindIteF _ _ _ _ _ hHitF (by simp only [Nat.add_zero]; exact hMissEq 464 2106061558),
            CostedWith.op_val]
          simp only [beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hHitF]
          have hT464 : 464 < fRes.chan.chCellTag.size := by rw [hChPredCells.1]; exact hCellLt464
          have hG464 : 464 < fRes.chan.chCellGen.size := by rw [hChPredCells.2.1]; exact hCellLt464
          have hL464 : 464 < fRes.chan.chCellLru.size := by
            rw [hChPredCells.2.2.1]; exact hCellLt464
          have hM464 : 464 < fRes.chan.chCellMu0.size := by
            rw [hChPredCells.2.2.2]; exact hCellLt464
          refine ⟨(setChan_size _ _ _).trans hFind.2.2.1, setChan_get_self _ _ _ hChF0Lt,
            hNChansPre, hFind.2.2.2.2.2.1,
            setU32_get_self _ _ _ hT464, setU32_get_self _ _ _ hG464,
            by rw [setU64_get_self _ _ _ hL464, hSi], setB32_get_self _ _ _ hM464,
            by rw [setU32_get_ne _ _ _ _ (by decide), hGenA1'],
            by rw [setU64_get_ne _ _ _ _ (by decide), hLruA1'],
            by rw [setU32_get_ne _ _ _ _ (by decide), hTagB'],
            by rw [setU32_get_ne _ _ _ _ (by decide), hGenB'],
            by rw [setU64_get_ne _ _ _ _ (by decide), hLruB'],
            by rw [setB32_get_ne _ _ _ _ (by decide), hMuB'],
            by rw [setU32_get_ne _ _ _ _ (by decide), hGenB1'],
            by rw [setU64_get_ne _ _ _ _ (by decide), hLruB1']⟩
        · have hHitT : (ws.cellGenA == (getChan fRes.chan.chans 0).gen &&
              ws.cellTagA == 2106061558) = true := by rw [hG1, hT1, hGen1]; decide
          rw [hBindIteT _ _ _ _ _ hHitT (by simp only [Nat.add_zero]; exact hHitEq 464),
            CostedWith.op_val, hMuA']
          simp only [beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hHitT]
          have hL464 : 464 < fRes.chan.chCellLru.size := by
            rw [hChPredCells.2.2.1]; exact hCellLt464
          have hM464 : 464 < fRes.chan.chCellMu0.size := by
            rw [hChPredCells.2.2.2]; exact hCellLt464
          refine ⟨(setChan_size _ _ _).trans hFind.2.2.1, setChan_get_self _ _ _ hChF0Lt,
            hNChansPre, hFind.2.2.2.2.2.1, hTagA', hGenA',
            by rw [setU64_get_self _ _ _ hL464, hSi], setB32_get_self _ _ _ hM464,
            hGenA1', by rw [setU64_get_ne _ _ _ _ (by decide), hLruA1'],
            hTagB', hGenB',
            by rw [setU64_get_ne _ _ _ _ (by decide), hLruB'],
            by rw [setB32_get_ne _ _ _ _ (by decide), hMuB'],
            hGenB1', by rw [setU64_get_ne _ _ _ _ (by decide), hLruB1']⟩
      · have hBase398 := val200_hash_parts.1
        have hTag200 := val200_hash_parts.2
        have h200Ne100 : ((200 : UInt64) == 100) = false := rfl
        have hLookup : lookup2WayCell fRes.chan.chCellTag fRes.chan.chCellGen fRes.chan.chCellLru
            398 (getChan fRes.chan.chans 0).gen 2315029218 =
            ⟨ws.cellGenB == (getChan fRes.chan.chans 0).gen && ws.cellTagB == 2315029218, 0⟩ := by
          unfold lookup2WayCell
          dsimp only
          rw [hGenB', hTagB', hGenB1', hLruB1', hGen1]
          rcases hGenBDom with hG0 | ⟨hG1, hT1⟩
          · simp [hG0]
          · simp [hG1, hT1]
        rw [hBase398, hTag200, hLookup]
        rcases hGenBDom with hG0 | ⟨hG1, hT1⟩
        · have hHitF : (ws.cellGenB == (getChan fRes.chan.chans 0).gen &&
              ws.cellTagB == 2315029218) = false := by simp [hG0, hGen1]
          rw [hBindIteF _ _ _ _ _ hHitF (by simp only [Nat.add_zero]; exact hMissEq 398 2315029218),
            CostedWith.op_val]
          simp only [h200Ne100, Bool.false_eq_true, Bool.not_false, ↓reduceIte, hHitF]
          have hT398 : 398 < fRes.chan.chCellTag.size := by rw [hChPredCells.1]; exact hCellLt398
          have hG398 : 398 < fRes.chan.chCellGen.size := by rw [hChPredCells.2.1]; exact hCellLt398
          have hL398 : 398 < fRes.chan.chCellLru.size := by
            rw [hChPredCells.2.2.1]; exact hCellLt398
          have hM398 : 398 < fRes.chan.chCellMu0.size := by
            rw [hChPredCells.2.2.2]; exact hCellLt398
          refine ⟨(setChan_size _ _ _).trans hFind.2.2.1, setChan_get_self _ _ _ hChF0Lt,
            hNChansPre, hFind.2.2.2.2.2.1,
            by rw [setU32_get_ne _ _ _ _ (by decide), hTagA'],
            by rw [setU32_get_ne _ _ _ _ (by decide), hGenA'],
            by rw [setU64_get_ne _ _ _ _ (by decide), hLruA'],
            by rw [setB32_get_ne _ _ _ _ (by decide), hMuA'],
            by rw [setU32_get_ne _ _ _ _ (by decide), hGenA1'],
            by rw [setU64_get_ne _ _ _ _ (by decide), hLruA1'],
            setU32_get_self _ _ _ hT398, setU32_get_self _ _ _ hG398,
            by rw [setU64_get_self _ _ _ hL398, hSi], setB32_get_self _ _ _ hM398,
            by rw [setU32_get_ne _ _ _ _ (by decide), hGenB1'],
            by rw [setU64_get_ne _ _ _ _ (by decide), hLruB1']⟩
        · have hHitT : (ws.cellGenB == (getChan fRes.chan.chans 0).gen &&
              ws.cellTagB == 2315029218) = true := by rw [hG1, hT1, hGen1]; decide
          rw [hBindIteT _ _ _ _ _ hHitT (by simp only [Nat.add_zero]; exact hHitEq 398),
            CostedWith.op_val, hMuB']
          simp only [h200Ne100, Bool.false_eq_true, Bool.not_false, ↓reduceIte, hHitT]
          have hL398 : 398 < fRes.chan.chCellLru.size := by
            rw [hChPredCells.2.2.1]; exact hCellLt398
          have hM398 : 398 < fRes.chan.chCellMu0.size := by
            rw [hChPredCells.2.2.2]; exact hCellLt398
          refine ⟨(setChan_size _ _ _).trans hFind.2.2.1, setChan_get_self _ _ _ hChF0Lt,
            hNChansPre, hFind.2.2.2.2.2.1, hTagA', hGenA',
            by rw [setU64_get_ne _ _ _ _ (by decide), hLruA'],
            by rw [setB32_get_ne _ _ _ _ (by decide), hMuA'],
            hGenA1', by rw [setU64_get_ne _ _ _ _ (by decide), hLruA1'],
            hTagB', hGenB',
            by rw [setU64_get_self _ _ _ hL398, hSi], setB32_get_self _ _ _ hM398,
            hGenB1', by rw [setU64_get_ne _ _ _ _ (by decide), hLruB1']⟩
    generalize hCRes : (updateChanPredictorsCosted cfg fRes.chan st.prev.prevToks st.prev.prevScal
      st.base.stepIdx 0 ctx).val = cRes at hChPred hPostWf ⊢
    have hRefr :
        let c2 := (refreshAdmittedChansCosted cRes.1).val
        let ch := getChan cRes.1.chans 0
        let adm := ch.valid && decide (minEvalSeen ≤ ch.evalSeen.toNat) && tau4Const.less ch.z
        getChan c2.chans 0 = { ch with admitted := adm } ∧
        c2.nChans = 1 ∧
        getU16 c2.chMap 193 = 0 ∧
        c2.chCellTag = cRes.1.chCellTag ∧
        c2.chCellGen = cRes.1.chCellGen ∧
        c2.chCellLru = cRes.1.chCellLru ∧
        c2.chCellMu0 = cRes.1.chCellMu0 ∧
        c2.admittedChans = (if adm then #[0] else #[]) := by
      unfold refreshAdmittedChansCosted
      rw [or2CostedBind_val]
      have hn1 : min cMax cRes.1.nChans.toNat = 1 := by rw [hChPred.2.2.1]; decide
      have hTests4 : 2 * max 2 (min cMax cRes.1.nChans.toNat) = 4 := by rw [hn1]; decide
      rw [hTests4, bonferroni_4_eq, hn1, or2FoldNatCosted_one, CostedWith.op_val,
        CostedWith.ite_val]
      have hCh0Lt1 : 0 < cRes.1.chans.size := by rw [hChPred.1]; decide
      have hLe16 : ∀ (b : Bool),
          decide ((if b = true then (Array.mkEmpty 1).push (Nat.toUInt16 0)
            else Array.mkEmpty 1).size ≤ kSingMax) = true := by intro b; cases b <;> decide
      rw [hLe16, CostedWith.op_val]
      have hAdmArr : ∀ (b : Bool),
          (if b = true then (Array.mkEmpty 1).push (Nat.toUInt16 0) else Array.mkEmpty 1) =
          (if b = true then #[0] else #[]) := by intro b; cases b <;> rfl
      refine ⟨setChan_get_self _ _ _ hCh0Lt1, hChPred.2.2.1, hChPred.2.2.2.1, rfl, rfl, rfl, rfl,
        hAdmArr _⟩
    generalize hRefrRes : (refreshAdmittedChansCosted cRes.1).val = c2 at hRefr hPostWf ⊢
    have hPairNoop : (updatePairPredictorsCosted cfg c2 st.pair cRes.2 st.base.stepIdx 0
        ctx).val.admittedPairs = #[] := by
      unfold updatePairPredictorsCosted
      rw [CostedWith.ite_val]
      have hLt2 : decide (min cMax c2.nChans.toNat < 2) = true := by rw [hRefr.2.1]; decide
      simp only [hLt2, Bool.or_true, ↓reduceIte, CostedWith.op_val]
    refine ⟨?_, hIdleExt, fun hPf => hAllocNoopOfEmpty hPf⟩
    unfold MatchesCoreWitness witnessStepSnap
    simp only [hPrevOpt]
    let ch0Pre : Or2ChanInfo :=
      if ws.nChans == 0 then
        { Or2ChanInfo.empty with chId := 1, gen := 1, lastSeen := ws.stepIdx, valid := true }
      else { ws.ch0 with lastSeen := ws.stepIdx }
    let y64 := or2Widen ((or2Admit32 rewNorm).project or2TdClip)
    let oldB0 := ws.baseB0_0
    let hatY0 := or2Widen oldB0
    let err0 := or2Sub64 y64 hatY0
    let e0 := or2Mul64 err0 err0
    let ap64 := or2Widen (or2AdmitNonneg32 or2AlphaP)
    let lu64 := or2Widen (or2AdmitNonneg32 or2LambdaU)
    let om64 := or2Sub64 PortableTrig.one64 lu64
    let baseE0' :=
      if !ws.hasBaseE0 then or2AdmitNonneg64 e0
      else or2AdmitNonneg64 (or2Add64 (or2Mul64 om64 ws.baseE0) (or2Mul64 lu64 e0))
    let e0Scale := or2Add64 baseE0' or2ZVarEps64
    let stepB := or2Div64 (or2Mul64 (or2Widen or2AlphaInitBias) err0) PortableTrig.one64
    let baseB0' :=
      (or2Admit32 (or2Narrow (or2Add64 (or2Widen oldB0) stepB))).project or2WeightBound
    have hCtxVal : ctx = Or2UtilCtx.mk y64 hatY0 err0 e0 PortableTrig.one64
        ap64 lu64 om64 e0Scale oldB0 #[] := by
      dsimp only [ctx]; rw [hBaseEq]
    have hB1Val : bRes.1 = Or2BaseState.mk st.base.stepIdx baseE0' true
        (setB32 st.base.baseB0 0 baseB0') st.base.baseBs := by
      rw [hBaseEq]
    have hCh0Eq : getChan fRes.chan.chans 0 = ch0Pre := hFind.2.2.2.1
    refine ⟨hPostWf, by rw [hB1Val, hSi],
      by rw [hB1Val],
      by rw [hB1Val],
      by rw [hB1Val, setB32_get_self _ _ _ hBase0Lt],
      ?_, by rw [hRefr.2.1, ← hFind.2.2.2.2.1, hNChansPre],
      by rw [hRefr.2.2.1, ← hFind.2.2.2.2.1, hNChansPre]; rfl,
      ?_, ?_, ?_, ?_,
      by rw [hRefr.2.2.2.2.1]; exact hChPred.2.2.2.2.2.2.2.2.1,
      by rw [hRefr.2.2.2.2.2.1]; exact hChPred.2.2.2.2.2.2.2.2.2.1,
      ?_, ?_, ?_, ?_,
      by rw [hRefr.2.2.2.2.1]; exact hChPred.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      by rw [hRefr.2.2.2.2.2.1]; exact hChPred.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
      ?_, hPairNoop, trivial, trivial,
      Or.inr (by rw [← hFind.2.2.2.2.1]; exact hNChansPre),
      (fun h0 => by rw [← hFind.2.2.2.2.1, hNChansPre] at h0; cases h0),
      (fun _ => ?_), ?_, ?_⟩
    · rw [hRefr.1, hChPred.2.1, hCh0Eq, hCtxVal]
    · rw [hRefr.2.2.2.1, hChPred.2.2.2.2.1, hCh0Eq]
    · rw [hRefr.2.2.2.2.1, hChPred.2.2.2.2.2.1, hCh0Eq]
    · rw [hRefr.2.2.2.2.2.1, hChPred.2.2.2.2.2.2.1]
    · rw [hRefr.2.2.2.2.2.2.1, hChPred.2.2.2.2.2.2.2.1, hCh0Eq, hCtxVal]
    · rw [hRefr.2.2.2.1, hChPred.2.2.2.2.2.2.2.2.2.2.1, hCh0Eq]
    · rw [hRefr.2.2.2.2.1, hChPred.2.2.2.2.2.2.2.2.2.2.2.1, hCh0Eq]
    · rw [hRefr.2.2.2.2.2.1, hChPred.2.2.2.2.2.2.2.2.2.2.2.2.1]
    · rw [hRefr.2.2.2.2.2.2.1, hChPred.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hCh0Eq, hCtxVal]
    · rw [hRefr.2.2.2.2.2.2.2, hChPred.2.1, hCh0Eq, hCtxVal]
    · exact (hCh0Eq ▸ hCh0PreProps : ch0Pre.valid = true ∧ ch0Pre.chId = 1 ∧ ch0Pre.gen = 1)
    · have hCh0PreGen : ch0Pre.gen = 1 :=
        (hCh0Eq ▸ hCh0PreProps : ch0Pre.valid = true ∧ ch0Pre.chId = 1 ∧ ch0Pre.gen = 1).2.2
      dsimp only [ch0Pre] at hCh0PreGen
      by_cases hA : (pVal == 100) = true
      · simp only [hA, ↓reduceIte, hCh0PreGen]
        by_cases hH : (ws.cellGenA == 1 && ws.cellTagA == 2106061558) = true
        · simp only [hH, ↓reduceIte]; exact hGenADom
        · simp only [hH, Bool.false_eq_true, ↓reduceIte]
          exact Or.inr ⟨trivial, trivial⟩
      · simp only [hA, Bool.false_eq_true, ↓reduceIte]; exact hGenADom
    · have hCh0PreGen : ch0Pre.gen = 1 :=
        (hCh0Eq ▸ hCh0PreProps : ch0Pre.valid = true ∧ ch0Pre.chId = 1 ∧ ch0Pre.gen = 1).2.2
      dsimp only [ch0Pre] at hCh0PreGen
      by_cases hA : (pVal == 100) = true
      · simp only [hA, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; exact hGenBDom
      · simp only [hA, Bool.false_eq_true, Bool.not_false, ↓reduceIte, hCh0PreGen]
        by_cases hH : (ws.cellGenB == 1 && ws.cellTagB == 2315029218) = true
        · simp only [hH, ↓reduceIte]; exact hGenBDom
        · simp only [hH, Bool.false_eq_true, ↓reduceIte]
          exact Or.inr ⟨trivial, trivial⟩

@[expose] def or2WitnessStep (st : Or2State) (curVal : UInt64) (hasPrev : Bool)
    (rewNorm td : Binary32) : Or2State :=
  let cfg := Or2Config.forWire or2WitnessWire
  let pre := (or2PreLearnCosted cfg st (or2WitnessObs curVal)).val
  (or2PostLearnCosted cfg pre.1 pre.2 hasPrev 0 rewNorm td).val

@[expose] def or2WitnessRun : Nat → Or2State
  | 0 => or2Init or2WitnessWire 0
  | n + 1 =>
    let curVal : UInt64 := if n % 2 == 0 then 100 else 200
    let prevRew : Binary32 := if (n - 1) % 2 == 0 then Binary32.one else Binary32.one.negate
    or2WitnessStep (or2WitnessRun n) curVal (decide (0 < n)) prevRew Binary32.zero

private theorem witnessRun_prevVal_dom :
    ∀ n, ∀ v, (witnessRunSnap n).prevVal = some v → v = 100 ∨ v = 200
  | 0, _, h => by cases h
  | n + 1, v, h => by
    unfold witnessRunSnap witnessStepSnap at h
    cases hP : (witnessRunSnap n).prevVal with
    | none =>
      simp only [hP] at h; cases h
      split <;> [exact Or.inl rfl; exact Or.inr rfl]
    | some _ =>
      simp only [hP] at h; cases h
      split <;> [exact Or.inl rfl; exact Or.inr rfl]

private theorem witnessRun_prevIsSome :
    ∀ n, (witnessRunSnap n).prevVal.isSome = decide (0 < n)
  | 0 => rfl
  | n + 1 => by
    unfold witnessRunSnap witnessStepSnap
    cases hP : (witnessRunSnap n).prevVal <;> simp only [hP] <;> rfl

private theorem witnessRun_matches :
    ∀ n ≤ 19,
      MatchesCoreWitness (or2WitnessRun n) (witnessRunSnap n) ∧
      MatchesIdleAlloc (or2WitnessRun n)
  | 0, _ => witnessInit_matches
  | n + 1, hn => by
    have ⟨hCore, hIdleA⟩ := witnessRun_matches n (by omega)
    have hAdmF : (witnessRunSnap n).admitted0 = false := witnessRunSnap_facts.1 n (by omega)
    have hSim := witness_core_step_sim (or2WitnessRun n) (witnessRunSnap n)
      (if n % 2 == 0 then 100 else 200)
      (if (n - 1) % 2 == 0 then Binary32.one else Binary32.one.negate)
      Binary32.zero hCore (witnessRun_prevVal_dom n)
    have hIsSome := witnessRun_prevIsSome n
    have hAllocEq : (or2WitnessRun (n + 1)).alloc = (or2WitnessRun n).alloc := by
      dsimp only [or2WitnessRun, or2WitnessStep]
      rw [← hIsSome]
      exact (hSim.2.2 hIdleA.1).trans (hSim.2.1 hAdmF).2
    have hPrevFEq : (or2WitnessRun (n + 1)).prev.prevFeats = #[] := by
      dsimp only [or2WitnessRun, or2WitnessStep]
      rw [← hIsSome]
      have hPostPrev := (Or2_onceOnlyNoReplay or2WitnessWire).2.2.2.1
      rw [hPostPrev]
      exact (hSim.2.1 hAdmF).1
    refine ⟨?_, hPrevFEq, by rw [hAllocEq]; exact hIdleA.2.1,
      by rw [hAllocEq]; exact hIdleA.2.2.1, by rw [hAllocEq]; exact hIdleA.2.2.2.1,
      by rw [hAllocEq]; exact hIdleA.2.2.2.2⟩
    dsimp only [or2WitnessRun, or2WitnessStep, witnessRunSnap]
    rw [← hIsSome]
    exact hSim.1

private def witnessFeatA : Or2ActiveFeat :=
  { keyHash := key1Hash 1 100, entry := 3508, basis := 0, val := Binary32.one }

private def witnessBetaInit : Binary32 :=
  or2UpdateBeta32 or2BetaMaxLin Binary32.zero

private def witnessDb : Binary32 × Binary32 :=
  or2ComputeDb Binary32.one Binary32.one Binary32.zero Binary32.zero

private def witnessBeta1 : Binary32 :=
  or2UpdateBeta32 witnessBetaInit witnessDb.2

private def witnessEff1 : Binary32 :=
  let term := or2Admit32 (or2Mul32 (or2StepSize32 witnessBeta1)
    (or2Mul32 Binary32.one Binary32.one))
  or2Admit32 (or2Add32 Binary32.zero term)

private def witnessWNew : Binary32 :=
  let ai := or2Admit32 (or2Mul32 (or2StepSize32 witnessBeta1) Binary32.one)
  let stp := or2Mul32 (or2Mul32 ai Binary32.one) Binary32.one
  (or2Add32 Binary32.zero stp).saturate or2WeightBound.negate or2WeightBound

private def witnessQVal21 : Binary32 :=
  or2Admit32 (or2Narrow (or2Add64 PortableTrig.zero64
    (or2Mul64 (or2Widen witnessWNew) (or2Widen Binary32.one))))

private theorem witness_readout_calc :
    or2EtaLin.less witnessEff1 = false ∧
    (witnessWNew == Binary32.zero) = false ∧
    witnessQVal21 ≠ Binary32.zero := by
  decide +kernel

private theorem witness_pre_empty_alloc (st : Or2State) (ws : WitnessSnap)
    (hCore : MatchesCoreWitness st ws) (hIdle : MatchesIdleAlloc st)
    (hAdm : ws.admitted0 = true) (hN1 : ws.nChans = 1)
    (hV1 : ws.ch0.valid = true) (hId1 : ws.ch0.chId = 1) :
    let cfg := Or2Config.forWire or2WitnessWire
    let pre := (or2PreLearnCosted cfg st (or2WitnessObs 100)).val
    pre.2.curFeats = #[witnessFeatA] ∧
    getBool pre.1.alloc.allocOcc 3508 = true ∧
    getU64 pre.1.alloc.allocKey 3508 = key1Hash 1 100 ∧
    getB32 pre.1.alloc.wAlloc 3508 = Binary32.zero ∧
    getB32 pre.1.alloc.betaAlloc 3508 = witnessBetaInit ∧
    getB32 pre.1.alloc.hAlloc 3508 = Binary32.zero ∧
    getB32 pre.1.alloc.vAlloc 3508 = Binary32.zero := by
  have hFind := witness_findOrAllocChan1 st ws hCore
  generalize hFR : (findOrAllocChanCosted st.chan st.pair st.base.stepIdx 1).val = fR at hFind
  dsimp only
  unfold or2PreLearnCosted
  rw [or2CostedBind_val, CostedWith.ite_val]
  have hEn : (!(Or2Config.forWire or2WitnessWire).enableAlloc) = false := rfl
  simp only [hEn, Bool.false_eq_true, ↓reduceIte, or2CostedBind_val, CostedWith.op_val]
  have hScal : (extractScalarsCosted (Or2Config.forWire or2WitnessWire)
      (or2WitnessObs 100)).val = #[] := by
    unfold extractScalarsCosted; exact or2FoldNatCosted_zero _ _
  have hReg : (registerTokensCosted st.chan st.pair st.base.stepIdx
      (or2WitnessObs 100).tokens).val =
      { chan := fR.chan, pair := st.pair,
        curToks := #[{ slot := 0, val := 100 }],
        curPresent := setBool (Array.replicate cMax false) 0 true,
        curSlotVal := setU64 (Array.replicate cMax 0) 0 100 } := by
    unfold registerTokensCosted or2WitnessObs
    simp only [or2CostedBind_val, or2ReplicateArrayCosted_val, CostedWith.foldl_val,
      List.foldl_cons, List.foldl_nil]
    unfold registerOneTokenCosted; rw [or2CostedBind_val, CostedWith.op_val, hFR]
    change RegTokAcc.mk fR.chan fR.pair
      ((#[] : Array Or2PrevTok).push (Or2PrevTok.mk fR.slot 100))
      (setBool (Array.replicate cMax false) fR.slot.toNat true)
      (setU64 (Array.replicate cMax 0) fR.slot.toNat 100) = _
    rw [hFind.1, hFind.2.1]; rfl
  rw [hScal, hReg]
  unfold extractActiveFeatsCosted
  rw [CostedWith.ite_val]
  simp only [hEn, Bool.false_eq_true, ↓reduceIte, or2CostedBind_val]
  have hAdm0 : st.chan.admittedChans = #[0] := by
    rw [hCore.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hAdm]; rfl
  have hFAdm : fR.chan.admittedChans = #[0] := by
    rw [hFind.2.2.2.2.2.2.2.2.2.2.2, hAdm0]
  have hFCh0 : (getChan fR.chan.chans 0).valid = true ∧ (getChan fR.chan.chans 0).chId = 1 := by
    rw [hFind.2.2.2.1, hN1]; exact ⟨hV1, hId1⟩
  have hPair0 : ∀ a f, (extractPairFeatsCosted (Or2Config.forWire or2WitnessWire) fR.chan st.pair
      a f (setBool (Array.replicate cMax false) 0 true) (setU64 (Array.replicate cMax 0) 0 100)
      #[] st.base.stepIdx).val = (a, f) := fun _ _ => by
    unfold extractPairFeatsCosted
    rw [hCore.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    exact or2FoldNatCosted_zero _ _
  rw [hPair0]
  unfold extractSingleFeatsCosted
  rw [hFAdm]
  have hAdmMin : min kSingMax (#[(0 : UInt16)] : Array UInt16).size = 1 := rfl
  rw [hAdmMin, or2FoldNatCosted_one, CostedWith.ite_val]
  have hPres0 : getBool (setBool (Array.replicate cMax false) 0 true) 0 = true :=
    setBool_get_self _ 0 true (by rw [Array.size_replicate]; decide)
  have hVal0 : getU64 (setU64 (Array.replicate cMax 0) 0 100) 0 = 100 :=
    setU64_get_self _ 0 100 (by rw [Array.size_replicate]; decide)
  have hGetAdm0 : (getU16 #[0] 0).toNat = 0 := rfl
  have hActT : (decide (0 < cMax) && getBool (setBool (Array.replicate cMax false) 0 true) 0 &&
      (getChan fR.chan.chans 0).valid) = true := by
    rw [hPres0, hFCh0.1]; decide
  simp only [hGetAdm0, hActT, ↓reduceIte, hFCh0.2, hVal0]
  unfold pushKeyFeatsCosted
  rw [or2CostedBind_val, CostedWith.ite_val]
  have hScT : (Or2Config.forWire or2WitnessWire).allocScalInteraction = true := rfl
  simp only [hScT, ↓reduceIte, or2CostedBind_val, CostedWith.op_val]
  rw [or2FoldNatCosted_of_eq_zero (Or2Config.forWire or2WitnessWire).scalCount rfl]
  unfold allocLookupOrEvictCosted
  dsimp only
  rw [key1_1_100_setIdx]
  have hScanEmpty : scanAllocWays st.alloc 3508 (key1Hash 1 100) =
      { hit := false, hitWay := 0, hasEmpty := true, emptyWay := 0,
        lruWay := 0, bestLru := or2U64Max } := by
    unfold scanAllocWays
    simp only [Nat.add_zero, hIdle.2.1, hIdle.2.2.1, hIdle.2.2.2.1, hIdle.2.2.2.2,
      Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.not_true]
  rw [hScanEmpty, CostedWith.ite_val]
  simp only [Bool.false_eq_true, ↓reduceIte, or2CostedBind_val, CostedWith.op_val, Nat.add_zero]
  unfold resetAllocEntryCosted
  rw [or2FoldNatCosted_of_eq_one
    ((Or2Config.forWire or2WitnessWire).actCount * (Or2Config.forWire or2WitnessWire).basisDim)
    rfl, CostedWith.op_val]
  have hAWf := hCore.1.allocWf
  have hLt3508 : 3508 < allocCapFor or2WitnessWire.iface.maxActions.word.toNat := by decide
  have hLtW3508 : 3508 < allocCapFor or2WitnessWire.iface.maxActions.word.toNat *
      or2WitnessWire.iface.maxActions.word.toNat * basisDimFor or2WitnessWire := by decide
  refine ⟨rfl,
    setBool_get_self _ 3508 true (by rw [hAWf.allocOccSize]; exact hLt3508),
    setU64_get_self _ 3508 _ (by rw [hAWf.allocKeySize]; exact hLt3508),
    setB32_get_self _ 3508 _ (by rw [hAWf.wAllocSize]; exact hLtW3508),
    setB32_get_self _ 3508 _ (by rw [hAWf.betaAllocSize]; exact hLtW3508),
    setB32_get_self _ 3508 _ (by rw [hAWf.hAllocSize]; exact hLtW3508),
    setB32_get_self _ 3508 _ (by rw [hAWf.vAllocSize]; exact hLtW3508)⟩

private theorem witness_pre_hit_alloc (st : Or2State) (ws : WitnessSnap)
    (hMc : MatchesCoreWitness st ws) (hAdmT : ws.admitted0 = true) (hN1 : ws.nChans = 1)
    (hV1 : ws.ch0.valid = true) (hId1 : ws.ch0.chId = 1)
    (hOccT : getBool st.alloc.allocOcc 3508 = true)
    (hKeyT : getU64 st.alloc.allocKey 3508 = key1Hash 1 100) :
    let cfg := Or2Config.forWire or2WitnessWire
    let pre := (or2PreLearnCosted cfg st (or2WitnessObs 100)).val
    pre.2.curFeats = #[witnessFeatA] ∧
    pre.1.alloc.allocOcc = st.alloc.allocOcc ∧
    pre.1.alloc.allocKey = st.alloc.allocKey ∧
    pre.1.alloc.wAlloc = st.alloc.wAlloc ∧
    pre.1.alloc.betaAlloc = st.alloc.betaAlloc ∧
    pre.1.alloc.hAlloc = st.alloc.hAlloc ∧
    pre.1.alloc.vAlloc = st.alloc.vAlloc := by
  have hF := witness_findOrAllocChan1 st ws hMc
  generalize hFR : (findOrAllocChanCosted st.chan st.pair st.base.stepIdx 1).val = fR at hF
  dsimp only
  unfold or2PreLearnCosted
  rw [or2CostedBind_val, CostedWith.ite_val]
  have hEn : (!(Or2Config.forWire or2WitnessWire).enableAlloc) = false := rfl
  simp only [hEn, Bool.false_eq_true, ↓reduceIte, or2CostedBind_val, CostedWith.op_val]
  have hScal : (extractScalarsCosted (Or2Config.forWire or2WitnessWire)
      (or2WitnessObs 100)).val = #[] := by
    unfold extractScalarsCosted; exact or2FoldNatCosted_zero _ _
  have hReg : (registerTokensCosted st.chan st.pair st.base.stepIdx
      (or2WitnessObs 100).tokens).val =
      { chan := fR.chan, pair := st.pair,
        curToks := #[{ slot := 0, val := 100 }],
        curPresent := setBool (Array.replicate cMax false) 0 true,
        curSlotVal := setU64 (Array.replicate cMax 0) 0 100 } := by
    unfold registerTokensCosted or2WitnessObs
    simp only [or2CostedBind_val, or2ReplicateArrayCosted_val, CostedWith.foldl_val,
      List.foldl_cons, List.foldl_nil]
    unfold registerOneTokenCosted; rw [or2CostedBind_val, CostedWith.op_val, hFR]
    change RegTokAcc.mk fR.chan fR.pair
      ((#[] : Array Or2PrevTok).push (Or2PrevTok.mk fR.slot 100))
      (setBool (Array.replicate cMax false) fR.slot.toNat true)
      (setU64 (Array.replicate cMax 0) fR.slot.toNat 100) = _
    rw [hF.1, hF.2.1]; rfl
  rw [hScal, hReg]
  unfold extractActiveFeatsCosted
  rw [CostedWith.ite_val]
  simp only [hEn, Bool.false_eq_true, ↓reduceIte, or2CostedBind_val]
  have hFAdm : fR.chan.admittedChans = #[0] := by
    rw [hF.2.2.2.2.2.2.2.2.2.2.2, hMc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hAdmT]; rfl
  have hFCh0 : (getChan fR.chan.chans 0).valid = true ∧ (getChan fR.chan.chans 0).chId = 1 := by
    rw [hF.2.2.2.1, hN1]; exact ⟨hV1, hId1⟩
  have hPair0 : ∀ a f, (extractPairFeatsCosted (Or2Config.forWire or2WitnessWire) fR.chan st.pair
      a f (setBool (Array.replicate cMax false) 0 true) (setU64 (Array.replicate cMax 0) 0 100)
      #[] st.base.stepIdx).val = (a, f) := fun _ _ => by
    unfold extractPairFeatsCosted
    rw [hMc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    exact or2FoldNatCosted_zero _ _
  rw [hPair0]
  unfold extractSingleFeatsCosted
  rw [hFAdm]
  have hAdmMin : min kSingMax (#[(0 : UInt16)] : Array UInt16).size = 1 := rfl
  rw [hAdmMin, or2FoldNatCosted_one, CostedWith.ite_val]
  have hPres0 : getBool (setBool (Array.replicate cMax false) 0 true) 0 = true :=
    setBool_get_self _ 0 true (by rw [Array.size_replicate]; decide)
  have hVal0 : getU64 (setU64 (Array.replicate cMax 0) 0 100) 0 = 100 :=
    setU64_get_self _ 0 100 (by rw [Array.size_replicate]; decide)
  have hGetAdm0 : (getU16 #[0] 0).toNat = 0 := rfl
  have hActT : (decide (0 < cMax) && getBool (setBool (Array.replicate cMax false) 0 true) 0 &&
      (getChan fR.chan.chans 0).valid) = true := by
    rw [hPres0, hFCh0.1]; decide
  simp only [hGetAdm0, hActT, ↓reduceIte, hFCh0.2, hVal0]
  unfold pushKeyFeatsCosted
  rw [or2CostedBind_val, CostedWith.ite_val]
  have hScT : (Or2Config.forWire or2WitnessWire).allocScalInteraction = true := rfl
  simp only [hScT, ↓reduceIte, or2CostedBind_val, CostedWith.op_val]
  rw [or2FoldNatCosted_of_eq_zero (Or2Config.forWire or2WitnessWire).scalCount rfl]
  unfold allocLookupOrEvictCosted
  dsimp only
  rw [key1_1_100_setIdx]
  have hScanHit : scanAllocWays st.alloc 3508 (key1Hash 1 100) =
      { hit := true, hitWay := 0, hasEmpty := false, emptyWay := 0,
        lruWay := 0, bestLru := or2U64Max } := by
    unfold scanAllocWays
    simp only [Nat.add_zero, hOccT, hKeyT, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
  rw [hScanHit, CostedWith.ite_val]
  simp only [↓reduceIte, CostedWith.op_val, Nat.add_zero]
  exact ⟨rfl, trivial, trivial, trivial, trivial, trivial, trivial⟩

private theorem witness_post_readout_update (st : Or2State) (cur : Or2StepCache)
    (hOcc : getBool st.alloc.allocOcc 3508 = true)
    (hKey : getU64 st.alloc.allocKey 3508 = key1Hash 1 100)
    (hW0 : getB32 st.alloc.wAlloc 3508 = Binary32.zero)
    (hB0 : getB32 st.alloc.betaAlloc 3508 = witnessBetaInit)
    (hH0 : getB32 st.alloc.hAlloc 3508 = Binary32.zero)
    (hV0 : getB32 st.alloc.vAlloc 3508 = Binary32.zero)
    (hWSize : 3508 < st.alloc.wAlloc.size)
    (hPrev : st.prev.prevFeats = #[witnessFeatA]) :
    let cfg := Or2Config.forWire or2WitnessWire
    let out := (or2PostLearnCosted cfg st cur true 0 Binary32.one Binary32.one).val
    getBool out.alloc.allocOcc 3508 = true ∧
    getU64 out.alloc.allocKey 3508 = key1Hash 1 100 ∧
    getB32 out.alloc.wAlloc 3508 = witnessWNew := by
  let cfg := Or2Config.forWire or2WitnessWire
  have hPostAlloc : (or2PostLearnCosted cfg st cur true 0 Binary32.one Binary32.one).val.alloc =
      (updateAllocReadoutCosted cfg st.alloc st.prev.prevFeats 0 Binary32.one).val := by
    unfold or2PostLearnCosted
    rw [CostedWith.ite_val]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, or2CostedBind_val]
    rw [CostedWith.ite_val]
    have hEn : (!cfg.enableAlloc) = false := rfl
    simp only [hEn, Bool.false_eq_true, ↓reduceIte, or2CostedBind_val, CostedWith.op_val]
  dsimp only
  rw [hPostAlloc, hPrev]
  unfold updateAllocReadoutCosted
  rw [CostedWith.ite_val]
  have hNotSkip : (!cfg.enableAlloc || (#[witnessFeatA] : Array Or2ActiveFeat).isEmpty) = false :=
    rfl
  simp only [hNotSkip, Bool.false_eq_true, ↓reduceIte, or2CostedBind_val]
  have hP1 : (allocReadoutPass1Costed cfg st.alloc #[witnessFeatA] 0 Binary32.one).val =
      { vAlloc := setB32 st.alloc.vAlloc 3508 witnessDb.1
        live := #[Or2LiveFeat.mk 0 witnessBeta1]
        eff := witnessEff1 } := by
    unfold allocReadoutPass1Costed
    have hSz1 : (#[witnessFeatA] : Array Or2ActiveFeat).size = 1 := rfl
    rw [hSz1, or2FoldNatCosted_one, CostedWith.op_val]
    have hGet0 : getFeat #[witnessFeatA] 0 = witnessFeatA := rfl
    rw [hGet0]
    have hIdx : (3508 : UInt32).toNat * (cfg.actCount * cfg.basisDim) + 0 * cfg.basisDim +
        (0 : UInt16).toNat = 3508 := by decide
    have hLive : (!(decide (witnessFeatA.entry.toNat < cfg.allocCap) &&
        getBool st.alloc.allocOcc witnessFeatA.entry.toNat &&
        (getU64 st.alloc.allocKey witnessFeatA.entry.toNat == witnessFeatA.keyHash))) = false := by
      have hLt : decide (witnessFeatA.entry.toNat < cfg.allocCap) = true := by decide
      have hOc : getBool st.alloc.allocOcc witnessFeatA.entry.toNat = true := hOcc
      have hKy : getU64 st.alloc.allocKey witnessFeatA.entry.toNat = witnessFeatA.keyHash := hKey
      rw [hLt, hOc, hKy]; simp
    rw [hLive]
    simp only [Bool.false_eq_true, ↓reduceIte]
    change ReadoutPass1Acc.mk _ _ _ = _
    dsimp only [witnessFeatA]
    rw [hIdx, hH0, hV0, hB0]
    rfl
  rw [hP1, CostedWith.ite_val]
  have hLiveNotEmpty :
      (#[Or2LiveFeat.mk 0 witnessBeta1] : Array Or2LiveFeat).isEmpty = false := rfl
  simp only [hLiveNotEmpty, Bool.false_eq_true, ↓reduceIte, or2CostedBind_val, CostedWith.op_val]
  have hP2 : (allocReadoutPass2Costed st.alloc.betaAlloc #[witnessFeatA]
      #[Or2LiveFeat.mk 0 witnessBeta1] (cfg.actCount * cfg.basisDim) (0 * cfg.basisDim)
      witnessEff1).val.2 = Binary32.one := by
    unfold allocReadoutPass2Costed
    rw [CostedWith.ite_val, witness_readout_calc.1]
    simp only [Bool.false_eq_true, ↓reduceIte, or2CostedBind_val, CostedWith.op_val]
  rw [hP2]
  refine ⟨hOcc, hKey, ?_⟩
  unfold allocReadoutPass3Costed
  rw [or2FoldNatCosted_of_eq_one (#[Or2LiveFeat.mk 0 witnessBeta1] : Array Or2LiveFeat).size rfl,
    CostedWith.op_val]
  have hIdx : (3508 : UInt32).toNat * (cfg.actCount * cfg.basisDim) + 0 * cfg.basisDim +
      (0 : UInt16).toNat = 3508 := by decide
  have hGet0 : getFeat #[witnessFeatA] 0 = witnessFeatA := rfl
  have hLf0 : (if h : 0 < (#[Or2LiveFeat.mk 0 witnessBeta1] : Array Or2LiveFeat).size then
      (#[Or2LiveFeat.mk 0 witnessBeta1] : Array Or2LiveFeat)[0]
      else Or2LiveFeat.mk 0 or2BetaMaxLin) = Or2LiveFeat.mk 0 witnessBeta1 := rfl
  rw [hLf0, hGet0]
  dsimp only [witnessFeatA]
  rw [hIdx, hW0, setB32_get_self _ 3508 _ hWSize]
  rfl

private theorem witness_eval_q_single (st : Or2State)
    (hW : getB32 st.alloc.wAlloc 3508 = witnessWNew) :
    (evalAllocQCosted (Or2Config.forWire or2WitnessWire) st #[witnessFeatA]).val =
      #[witnessQVal21] := by
  unfold evalAllocQCosted
  rw [CostedWith.ite_val]
  have hNotEmpty :
      (!(Or2Config.forWire or2WitnessWire).enableAlloc ||
        (#[witnessFeatA] : Array Or2ActiveFeat).isEmpty) = false := rfl
  simp only [hNotEmpty, Bool.false_eq_true, ↓reduceIte]
  rw [or2FoldNatCosted_of_eq_one (Or2Config.forWire or2WitnessWire).actCount rfl,
    or2CostedBind_val, CostedWith.op_val]
  unfold evalAllocQActionCosted
  rw [or2CostedBind_val, CostedWith.op_val]
  rw [or2FoldNatCosted_of_eq_one (#[witnessFeatA] : Array Or2ActiveFeat).size rfl,
    CostedWith.op_val]
  have hGet0 : getFeat #[witnessFeatA] 0 = witnessFeatA := rfl
  have hIdx : witnessFeatA.entry.toNat *
      ((Or2Config.forWire or2WitnessWire).actCount *
        (Or2Config.forWire or2WitnessWire).basisDim) +
      0 * (Or2Config.forWire or2WitnessWire).basisDim + witnessFeatA.basis.toNat = 3508 := by
    decide
  have hPush : ∀ x : Binary32,
      (Array.mkEmpty (Or2Config.forWire or2WitnessWire).actCount).push x = #[x] := fun _ => rfl
  simp only [hGet0, hIdx, hW, witness_readout_calc.2.1, Bool.false_eq_true, ↓reduceIte, hPush]
  rfl

private theorem witness_glue (s19 : Or2State)
    (hCore19 : MatchesCoreWitness s19 (witnessRunSnap 19))
    (hIdle19 : MatchesIdleAlloc s19) :
    let cfg := Or2Config.forWire or2WitnessWire
    let pre19 := (or2PreLearnCosted cfg s19 (or2WitnessObs 100)).val
    let s20 := (or2PostLearnCosted cfg pre19.1 pre19.2 true 0 Binary32.one Binary32.zero).val
    let pre20 := (or2PreLearnCosted cfg s20 (or2WitnessObs 100)).val
    let s21 := (or2PostLearnCosted cfg pre20.1 pre20.2 true 0 Binary32.one Binary32.one).val
    let pre21 := (or2PreLearnCosted cfg s21 (or2WitnessObs 100)).val
    let q21 := (evalAllocQCosted cfg pre21.1 pre21.2.curFeats).val
    Or2WellFormed or2WitnessWire s19 ∧
    minEvalSeen ≤ s19.base.stepIdx.toNat ∧
    s19.chan.admittedChans.size = 1 ∧
    pre19.2.curFeats.size = 1 ∧
    Or2WellFormed or2WitnessWire s21 ∧
    q21.size = 1 ∧
    getB32 q21 0 ≠ Binary32.zero := by
  dsimp only
  have hF19 := witnessRunSnap_facts
  have hStep19 : s19.base.stepIdx = 19 := hCore19.2.1.trans hF19.2.2.2.2.2.1
  have hAdm19 : s19.chan.admittedChans = #[0] := by
    rw [hCore19.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hF19.2.1]; rfl
  have hPre19 := witness_pre_empty_alloc s19 (witnessRunSnap 19) hCore19 hIdle19
    hF19.2.1 hF19.2.2.2.2.1 hF19.2.2.1 hF19.2.2.2.1
  have hPre19Wf := or2PreLearn_preserves_wf or2WitnessWire s19 (or2WitnessObs 100) hCore19.1
  have hSim20 := witness_core_step_sim s19 (witnessRunSnap 19) 100 Binary32.one
    Binary32.zero hCore19 (witnessRun_prevVal_dom 19)
  have hPrevSome19 : (witnessRunSnap 19).prevVal.isSome = true := by
    rw [hF19.2.2.2.2.2.2.2.1]; rfl
  rw [hPrevSome19] at hSim20
  dsimp only at hPre19 hPre19Wf hSim20
  generalize hPre19Eq :
      (or2PreLearnCosted (Or2Config.forWire or2WitnessWire) s19 (or2WitnessObs 100)).val = pre19
      at hPre19 hPre19Wf hSim20 ⊢
  have hPrevF20 := (Or2_onceOnlyNoReplay or2WitnessWire).2.2.2.1 pre19.1 pre19.2 true 0
    Binary32.one Binary32.zero
  generalize hS20Eq :
      (or2PostLearnCosted (Or2Config.forWire or2WitnessWire) pre19.1 pre19.2 true 0
        Binary32.one Binary32.zero).val = s20 at hSim20 hPrevF20 ⊢
  have hCore20 : MatchesCoreWitness s20 witnessSnap20 := hSim20.1
  have hAlloc20 : s20.alloc = pre19.1.alloc := hSim20.2.2 hIdle19.1
  have hPrevF20' : s20.prev.prevFeats = #[witnessFeatA] :=
    (congrArg Or2PrevCache.prevFeats hPrevF20).trans hPre19.1
  have hPre20 := witness_pre_hit_alloc s20 witnessSnap20 hCore20 hF19.2.2.2.2.2.2.2.2.1
    hF19.2.2.2.2.2.2.2.2.2.2.1 hF19.2.2.2.2.2.2.2.2.2.2.2.1 hF19.2.2.2.2.2.2.2.2.2.2.2.2.1
    (by rw [hAlloc20]; exact hPre19.2.1) (by rw [hAlloc20]; exact hPre19.2.2.1)
  have hSim21 := witness_core_step_sim s20 witnessSnap20 100 Binary32.one Binary32.one hCore20
    (fun v hv => by rw [hF19.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hv; cases hv; exact Or.inl rfl)
  have hPrevSome20 : witnessSnap20.prevVal.isSome = true := by
    rw [hF19.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; rfl
  rw [hPrevSome20] at hSim21
  have hPre20Prev0 := (Or2_onceOnlyNoReplay or2WitnessWire).2.2.1 s20 (or2WitnessObs 100)
  dsimp only at hPre20 hSim21
  generalize hPre20Eq :
      (or2PreLearnCosted (Or2Config.forWire or2WitnessWire) s20 (or2WitnessObs 100)).val = pre20
      at hPre20 hSim21 ⊢
  have hPre20Prev : pre20.1.prev.prevFeats = #[witnessFeatA] := by
    rw [← hPre20Eq]
    exact (congrArg Or2PrevCache.prevFeats hPre20Prev0).trans hPrevF20'
  have hSz19 : pre19.1.alloc.wAlloc.size =
      allocCapFor or2WitnessWire.iface.maxActions.word.toNat *
        or2WitnessWire.iface.maxActions.word.toNat * basisDimFor or2WitnessWire := by
    rw [← hPre19Eq]; exact hPre19Wf.1.allocWf.wAllocSize
  have hWSize20 : 3508 < pre20.1.alloc.wAlloc.size := by
    rw [hPre20.2.2.2.1, hAlloc20, hSz19]; decide
  have hS21Alloc := witness_post_readout_update pre20.1 pre20.2
    (by rw [hPre20.2.1, hAlloc20]; exact hPre19.2.1)
    (by rw [hPre20.2.2.1, hAlloc20]; exact hPre19.2.2.1)
    (by rw [hPre20.2.2.2.1, hAlloc20]; exact hPre19.2.2.2.1)
    (by rw [hPre20.2.2.2.2.1, hAlloc20]; exact hPre19.2.2.2.2.1)
    (by rw [hPre20.2.2.2.2.2.1, hAlloc20]; exact hPre19.2.2.2.2.2.1)
    (by rw [hPre20.2.2.2.2.2.2, hAlloc20]; exact hPre19.2.2.2.2.2.2)
    hWSize20 hPre20Prev
  dsimp only at hS21Alloc
  generalize hS21Eq :
      (or2PostLearnCosted (Or2Config.forWire or2WitnessWire) pre20.1 pre20.2 true 0
        Binary32.one Binary32.one).val = s21 at hSim21 hS21Alloc ⊢
  have hCore21 : MatchesCoreWitness s21 witnessSnap21 := hSim21.1
  have hPre21 := witness_pre_hit_alloc s21 witnessSnap21 hCore21 hF19.2.2.2.2.2.2.2.2.2.1
    hF19.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hF19.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hF19.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hS21Alloc.1 hS21Alloc.2.1
  dsimp only at hPre21
  generalize hPre21Eq :
      (or2PreLearnCosted (Or2Config.forWire or2WitnessWire) s21 (or2WitnessObs 100)).val = pre21
      at hPre21 ⊢
  have hQ21 := witness_eval_q_single pre21.1 (by rw [hPre21.2.2.2.1]; exact hS21Alloc.2.2)
  rw [hPre21.1]
  refine ⟨hCore19.1, ?_, by rw [hAdm19]; rfl, by rw [hPre19.1]; rfl, hCore21.1,
    by rw [hQ21]; rfl, ?_⟩
  · rw [hStep19]; decide
  · have hGetSingle : ∀ x : Binary32, getB32 #[x] 0 = x := fun _ => rfl
    rw [hQ21, hGetSingle]
    exact witness_readout_calc.2.2

theorem or2_positive_admission_and_nonzero_q_witness :
    let cfg := Or2Config.forWire or2WitnessWire
    let s19 := or2WitnessRun 19
    let pre19 := (or2PreLearnCosted cfg s19 (or2WitnessObs 100)).val
    let s20 := (or2PostLearnCosted cfg pre19.1 pre19.2 true 0 Binary32.one Binary32.zero).val
    let pre20 := (or2PreLearnCosted cfg s20 (or2WitnessObs 100)).val
    let s21 := (or2PostLearnCosted cfg pre20.1 pre20.2 true 0 Binary32.one Binary32.one).val
    let pre21 := (or2PreLearnCosted cfg s21 (or2WitnessObs 100)).val
    let q21 := (evalAllocQCosted cfg pre21.1 pre21.2.curFeats).val
    Or2WellFormed or2WitnessWire s19 ∧
    minEvalSeen ≤ s19.base.stepIdx.toNat ∧
    s19.chan.admittedChans.size = 1 ∧
    pre19.2.curFeats.size = 1 ∧
    Or2WellFormed or2WitnessWire s21 ∧
    q21.size = 1 ∧
    getB32 q21 0 ≠ Binary32.zero :=
  let h := witnessRun_matches 19 (Nat.le_refl 19)
  witness_glue (or2WitnessRun 19) h.1 h.2

end AcornVerif.Or2Contracts
