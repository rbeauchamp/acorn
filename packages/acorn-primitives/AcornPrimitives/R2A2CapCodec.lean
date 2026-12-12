module

public import AcornContracts.Envelope
public import AcornContracts.Format
public import AcornPrimitives.CompactTrunk
public import AcornPrimitives.DiagonalRtu
public import AcornPrimitives.R2A2Cap

public section

namespace Acorn.R2A2Cap

@[expose] def r2a2CapObsDim : Nat := 64
@[expose] def r2a2CapBankSize : Nat := 64
@[expose] def r2a2CapSparseCount : Nat := 512
@[expose] def r2a2CapMaturityCap : Nat := 401

@[expose] def satMaturity (n : Nat) : Fin r2a2CapMaturityCap :=
  ⟨min 400 n, by unfold r2a2CapMaturityCap; omega⟩

theorem satMaturity_val (n : Nat) : (satMaturity n).val = min 400 n := rfl

theorem satMaturity_self (x : Fin r2a2CapMaturityCap) : satMaturity x.val = x := by
  apply Fin.ext
  have hx : x.val < 401 := x.isLt
  unfold satMaturity
  dsimp only
  omega

theorem min_400_satMaturity (n : Nat) : min 400 (satMaturity n).val = min 400 n := by
  unfold satMaturity
  dsimp only
  omega

set_option maxRecDepth 8192 in
theorem r2a2CapBetaMaxLin_eq :
    (⟨0xbff2d4d4⟩ : Binary32) = Portable.ln defaultEtaLin := by decide

set_option maxRecDepth 8192 in
theorem r2a2CapBetaMaxBias_eq :
    (⟨0xc021a58a⟩ : Binary32) = Portable.ln defaultEtaBias := by decide

@[expose] def r2a2CapBetaLinRange : Interval32 where
  lower := defaultBetaMin
  upper := ⟨0xbff2d4d4⟩
  lowerFinite := by decide
  upperFinite := by decide
  ordered := by decide

abbrev r2a2CapBetaNlRange : Interval32 := r2a2CapBetaLinRange

@[expose] def r2a2CapBetaBiasRange : Interval32 where
  lower := defaultBetaMin
  upper := ⟨0xc021a58a⟩
  lowerFinite := by decide
  upperFinite := by decide
  ordered := by decide

@[expose] def NonnegFinite (x : Binary32) : Prop :=
  x.Finite ∧ ¬ x.Negative

theorem nonnegFinite_iff_bits_lt (x : Binary32) :
    NonnegFinite x ↔ x.bits < (0x7f800000 : UInt32) := by
  have hlt := x.bits.toNat_lt
  have hmag : x.magnitude = x.bits.toNat % 2 ^ 31 := by
    unfold Binary32.magnitude
    rw [UInt32.toNat_and]
    exact Nat.and_two_pow_sub_one_eq_mod x.bits.toNat 31
  unfold NonnegFinite Binary32.Finite Binary32.Negative
  rw [hmag, UInt32.lt_iff_toNat_lt]
  change x.bits.toNat % 2 ^ 31 < 0x7f800000 ∧ ¬ 2 ^ 31 ≤ x.bits.toNat ↔
    x.bits.toNat < 0x7f800000
  omega

structure NonnegFinite32 where
  value : Binary32
  finite : value.Finite
  nonneg : ¬ value.Negative

@[expose] def NonnegFinite32.admit (raw : Binary32) : Option NonnegFinite32 :=
  if h : raw.bits < (0x7f800000 : UInt32) then
    have hNn := (nonnegFinite_iff_bits_lt raw).mpr h
    some ⟨raw, hNn.1, hNn.2⟩
  else none

theorem NonnegFinite32.admit_of_nonnegFinite (raw : Binary32) (h : NonnegFinite raw) :
    NonnegFinite32.admit raw = some ⟨raw, h.1, h.2⟩ := by
  have hLt := (nonnegFinite_iff_bits_lt raw).mp h
  simp only [NonnegFinite32.admit, dite_eq_left hLt]

theorem NonnegFinite32.admit_self (stored : NonnegFinite32) :
    NonnegFinite32.admit stored.value = some stored :=
  NonnegFinite32.admit_of_nonnegFinite stored.value ⟨stored.finite, stored.nonneg⟩

theorem NonnegFinite32.admit_exact (raw : Binary32) (stored : NonnegFinite32)
    (h : NonnegFinite32.admit raw = some stored) :
    stored.value = raw ∧ NonnegFinite raw := by
  unfold NonnegFinite32.admit at h
  split at h
  · rename_i hLt
    cases h
    exact ⟨rfl, (nonnegFinite_iff_bits_lt raw).mpr hLt⟩
  · contradiction

theorem NonnegFinite32.admit_refuses (raw : Binary32) :
    NonnegFinite32.admit raw = none ↔ ¬ NonnegFinite raw := by
  rw [nonnegFinite_iff_bits_lt]
  simp [NonnegFinite32.admit]

theorem NonnegFinite32.admit_zero :
    NonnegFinite32.admit Binary32.zero = some ⟨Binary32.zero, by decide, by decide⟩ :=
  NonnegFinite32.admit_of_nonnegFinite Binary32.zero ⟨by decide, by decide⟩

theorem NonnegFinite32.admit_negZero :
    NonnegFinite32.admit ⟨0x80000000⟩ = none :=
  (NonnegFinite32.admit_refuses ⟨0x80000000⟩).mpr (fun h => h.2 (by decide))

theorem NonnegFinite32.admit_refuses_negative (raw : Binary32) (hNeg : raw.Negative) :
    NonnegFinite32.admit raw = none :=
  (NonnegFinite32.admit_refuses raw).mpr (fun h => h.2 hNeg)

theorem NonnegFinite32.admit_refuses_negKey (raw : Binary32) (hLt : raw.key < 0) :
    NonnegFinite32.admit raw = none := by
  apply NonnegFinite32.admit_refuses_negative
  unfold Binary32.key at hLt
  by_cases hNeg : raw.Negative
  · exact hNeg
  · simp only [hNeg, ↓reduceIte] at hLt
    omega

theorem NonnegFinite32.admit_refuses_nonfinite (raw : Binary32) (hInf : ¬ raw.Finite) :
    NonnegFinite32.admit raw = none :=
  (NonnegFinite32.admit_refuses raw).mpr (fun h => hInf h.1)

theorem NonnegFinite32.key_nonneg (stored : NonnegFinite32) :
    0 ≤ stored.value.key := by
  unfold Binary32.key
  simp only [stored.nonneg, ↓reduceIte]
  exact Int.natCast_nonneg _

structure SparseSnapshot where
  valW : Vector Acorn.DiagonalRtu.Finite32 r2a2CapSparseCount
  valB : Vector Acorn.DiagonalRtu.Finite32 r2a2CapBankSize
  gateW : Vector Acorn.DiagonalRtu.Finite32 r2a2CapSparseCount
  gateB : Vector Acorn.DiagonalRtu.Finite32 r2a2CapBankSize
  vSp : Vector NonnegFinite32 r2a2CapBankSize

structure ReadoutSnapshot (actCount : Nat) where
  wLin : Vector Acorn.DiagonalRtu.Finite32 (actCount * r2a2CapObsDim)
  betaLin : Vector (Bounded32 r2a2CapBetaLinRange) (actCount * r2a2CapObsDim)
  hLin : Vector Acorn.DiagonalRtu.Finite32 (actCount * r2a2CapObsDim)
  vLin : Vector NonnegFinite32 (actCount * r2a2CapObsDim)
  wNl : Vector Acorn.DiagonalRtu.Finite32 (actCount * r2a2CapBankSize)
  betaNl : Vector (Bounded32 r2a2CapBetaNlRange) (actCount * r2a2CapBankSize)
  hNl : Vector Acorn.DiagonalRtu.Finite32 (actCount * r2a2CapBankSize)
  vNl : Vector NonnegFinite32 (actCount * r2a2CapBankSize)
  wBias : Vector Acorn.DiagonalRtu.Finite32 actCount
  betaBias : Vector (Bounded32 r2a2CapBetaBiasRange) actCount
  hBias : Vector Acorn.DiagonalRtu.Finite32 actCount
  vBias : Vector NonnegFinite32 actCount

structure UnitStatsSnapshot where
  fMean : Vector Acorn.DiagonalRtu.Finite32 r2a2CapBankSize
  fVar : Vector Acorn.DiagonalRtu.Finite32 r2a2CapBankSize
  rankUtil : Vector Acorn.DiagonalRtu.Finite32 r2a2CapBankSize
  unitAge : Vector (Fin r2a2CapMaturityCap) r2a2CapBankSize

structure PrevSnapshot (actCount : Nat) where
  obs : Vector Acorn.DiagonalRtu.Finite32 r2a2CapObsDim
  feats : Vector Acorn.DiagonalRtu.Finite32 r2a2CapBankSize
  pPre : Vector Acorn.DiagonalRtu.Finite32 r2a2CapBankSize
  qPre : Vector Acorn.DiagonalRtu.Finite32 r2a2CapBankSize
  action : Fin actCount
  qVal : Acorn.DiagonalRtu.Finite32

structure R2A2CapSnapshot (w : Acorn.Wire.WireInterface) where
  rng : Acorn.CompactTrunk.NonZeroXoshiro
  stepCount : Fin r2a2CapMaturityCap
  gtAccrual : Acorn.DiagonalRtu.Finite32
  sigmaR : NonnegFinite32
  sparse : SparseSnapshot
  head : ReadoutSnapshot w.iface.maxActions.word.toNat
  stats : UnitStatsSnapshot
  prev : Option (PrevSnapshot w.iface.maxActions.word.toNat)

@[expose] def admitArrayRec? {α : Type} (admit : Binary32 → Option α) (arr : Array Binary32) :
    Nat → Nat → Array α → Option (Array α)
  | 0, _, acc => some acc
  | rem + 1, i, acc =>
    if h : i < arr.size then
      match admit (arr[i]'h) with
      | some v => admitArrayRec? admit arr rem (i + 1) (acc.push v)
      | none => none
    else none

@[expose, noinline] def admitArrayToVector? {α : Type} (admit : Binary32 → Option α) (n : Nat)
    (arr : Array Binary32) : Option (Vector α n) :=
  if _ : arr.size = n then
    match admitArrayRec? admit arr n 0 (Array.mkEmpty n) with
    | some out =>
      if hOut : out.size = n then some ⟨out, hOut⟩ else none
    | none => none
  else none

@[expose, noinline] def mapVectorToArray {α β : Type} (f : α → β) {n : Nat}
    (v : Vector α n) : Array β :=
  v.toArray.map f

@[expose, noinline] def agesToVector? (arr : Array Nat) :
    Option (Vector (Fin r2a2CapMaturityCap) r2a2CapBankSize) :=
  if h : arr.size = r2a2CapBankSize then
    some (Vector.ofFn fun i : Fin r2a2CapBankSize => satMaturity (arr[i.val]'(h.symm ▸ i.isLt)))
  else
    none

@[expose, noinline] def sparseOfParams? (sp : SparseParams) : Option SparseSnapshot := do
  let valW ← admitArrayToVector? Acorn.DiagonalRtu.Finite32.admit r2a2CapSparseCount sp.valW
  let valB ← admitArrayToVector? Acorn.DiagonalRtu.Finite32.admit r2a2CapBankSize sp.valB
  let gateW ← admitArrayToVector? Acorn.DiagonalRtu.Finite32.admit r2a2CapSparseCount sp.gateW
  let gateB ← admitArrayToVector? Acorn.DiagonalRtu.Finite32.admit r2a2CapBankSize sp.gateB
  let vSp ← admitArrayToVector? NonnegFinite32.admit r2a2CapBankSize sp.vSp
  some ⟨valW, valB, gateW, gateB, vSp⟩

@[expose, noinline] def sparseToParams (sp : SparseSnapshot) : SparseParams :=
  { valW := mapVectorToArray Acorn.DiagonalRtu.Finite32.value sp.valW
    valB := mapVectorToArray Acorn.DiagonalRtu.Finite32.value sp.valB
    gateW := mapVectorToArray Acorn.DiagonalRtu.Finite32.value sp.gateW
    gateB := mapVectorToArray Acorn.DiagonalRtu.Finite32.value sp.gateB
    vSp := mapVectorToArray NonnegFinite32.value sp.vSp }

@[expose, noinline] def readoutOfParams? (actCount : Nat) (hd : ReadoutParams) :
    Option (ReadoutSnapshot actCount) := do
  let n := actCount * r2a2CapObsDim
  let wLin ← admitArrayToVector? Acorn.DiagonalRtu.Finite32.admit n hd.wLin
  let betaLin ← admitArrayToVector? (Bounded32.admit r2a2CapBetaLinRange) n hd.betaLin
  let hLin ← admitArrayToVector? Acorn.DiagonalRtu.Finite32.admit n hd.hLin
  let vLin ← admitArrayToVector? NonnegFinite32.admit n hd.vLin
  let wNl ← admitArrayToVector? Acorn.DiagonalRtu.Finite32.admit n hd.wNl
  let betaNl ← admitArrayToVector? (Bounded32.admit r2a2CapBetaNlRange) n hd.betaNl
  let hNl ← admitArrayToVector? Acorn.DiagonalRtu.Finite32.admit n hd.hNl
  let vNl ← admitArrayToVector? NonnegFinite32.admit n hd.vNl
  let wBias ← admitArrayToVector? Acorn.DiagonalRtu.Finite32.admit actCount hd.wBias
  let betaBias ← admitArrayToVector? (Bounded32.admit r2a2CapBetaBiasRange) actCount hd.betaBias
  let hBias ← admitArrayToVector? Acorn.DiagonalRtu.Finite32.admit actCount hd.hBias
  let vBias ← admitArrayToVector? NonnegFinite32.admit actCount hd.vBias
  some ⟨wLin, betaLin, hLin, vLin, wNl, betaNl, hNl, vNl, wBias, betaBias, hBias, vBias⟩

@[expose, noinline] def readoutToParams {actCount : Nat} (hd : ReadoutSnapshot actCount) :
    ReadoutParams :=
  { wLin := mapVectorToArray Acorn.DiagonalRtu.Finite32.value hd.wLin
    betaLin := mapVectorToArray Bounded32.value hd.betaLin
    hLin := mapVectorToArray Acorn.DiagonalRtu.Finite32.value hd.hLin
    vLin := mapVectorToArray NonnegFinite32.value hd.vLin
    wNl := mapVectorToArray Acorn.DiagonalRtu.Finite32.value hd.wNl
    betaNl := mapVectorToArray Bounded32.value hd.betaNl
    hNl := mapVectorToArray Acorn.DiagonalRtu.Finite32.value hd.hNl
    vNl := mapVectorToArray NonnegFinite32.value hd.vNl
    wBias := mapVectorToArray Acorn.DiagonalRtu.Finite32.value hd.wBias
    betaBias := mapVectorToArray Bounded32.value hd.betaBias
    hBias := mapVectorToArray Acorn.DiagonalRtu.Finite32.value hd.hBias
    vBias := mapVectorToArray NonnegFinite32.value hd.vBias }

@[expose, noinline] def statsOfUnitStats? (st : UnitStats) : Option UnitStatsSnapshot := do
  let fMean ← admitArrayToVector? Acorn.DiagonalRtu.Finite32.admit r2a2CapBankSize st.fMean
  let fVar ← admitArrayToVector? Acorn.DiagonalRtu.Finite32.admit r2a2CapBankSize st.fVar
  let rankUtil ← admitArrayToVector? Acorn.DiagonalRtu.Finite32.admit r2a2CapBankSize st.rankUtil
  let unitAge ← agesToVector? st.unitAge
  some ⟨fMean, fVar, rankUtil, unitAge⟩

@[expose, noinline] def statsToUnitStats (st : UnitStatsSnapshot) : UnitStats :=
  { fMean := mapVectorToArray Acorn.DiagonalRtu.Finite32.value st.fMean
    fVar := mapVectorToArray Acorn.DiagonalRtu.Finite32.value st.fVar
    rankUtil := mapVectorToArray Acorn.DiagonalRtu.Finite32.value st.rankUtil
    unitAge := mapVectorToArray Fin.val st.unitAge }

@[expose, noinline] def prevOfRecord? {actCount : Nat} (pr : PrevRecord actCount) :
    Option (PrevSnapshot actCount) := do
  let obs ← admitArrayToVector? Acorn.DiagonalRtu.Finite32.admit r2a2CapObsDim pr.obs
  let feats ← admitArrayToVector? Acorn.DiagonalRtu.Finite32.admit r2a2CapBankSize pr.feats
  let pPre ← admitArrayToVector? Acorn.DiagonalRtu.Finite32.admit r2a2CapBankSize pr.pPre
  let qPre ← admitArrayToVector? Acorn.DiagonalRtu.Finite32.admit r2a2CapBankSize pr.qPre
  let qVal ← Acorn.DiagonalRtu.Finite32.admit pr.qVal
  some ⟨obs, feats, pPre, qPre, pr.action, qVal⟩

@[expose, noinline] def prevToRecord {actCount : Nat} (pr : PrevSnapshot actCount) :
    PrevRecord actCount :=
  { obs := mapVectorToArray Acorn.DiagonalRtu.Finite32.value pr.obs
    feats := mapVectorToArray Acorn.DiagonalRtu.Finite32.value pr.feats
    pPre := mapVectorToArray Acorn.DiagonalRtu.Finite32.value pr.pPre
    qPre := mapVectorToArray Acorn.DiagonalRtu.Finite32.value pr.qPre
    action := pr.action
    qVal := pr.qVal.value }

@[expose, noinline] def R2A2CapSnapshot.ofState (w : Acorn.Wire.WireInterface)
    (s : WireState w) : Option (R2A2CapSnapshot w) := do
  let rng ← Acorn.CompactTrunk.admitNonZeroXoshiro s.rng
  let gtAccrual ← Acorn.DiagonalRtu.Finite32.admit s.gtAccrual
  let sigmaR ← NonnegFinite32.admit s.sigmaR
  let sp ← sparseOfParams? s.sparse
  let hd ← readoutOfParams? w.iface.maxActions.word.toNat s.head
  let st ← statsOfUnitStats? s.stats
  let pr ← match s.prev with
    | none => some none
    | some p => (prevOfRecord? p).map some
  some ⟨rng, satMaturity s.stepCount, gtAccrual, sigmaR, sp, hd, st, pr⟩

@[expose, noinline] def R2A2CapSnapshot.toState (w : Acorn.Wire.WireInterface)
    (snap : R2A2CapSnapshot w) : WireState w :=
  { cfg := Config.forWire w
    rng := snap.rng.val
    stepCount := snap.stepCount.val
    gtAccrual := snap.gtAccrual.value
    sigmaR := snap.sigmaR.value
    sparse := sparseToParams snap.sparse
    head := readoutToParams snap.head
    stats := statsToUnitStats snap.stats
    prev := snap.prev.map prevToRecord }


@[expose] def nonnegFinite32Format : Checkpoint.Format NonnegFinite32 :=
  Acorn.DiagonalRtu.binary32Format.filterMap NonnegFinite32.admit NonnegFinite32.value

def nonnegFinite32Format_boundedExact : nonnegFinite32Format.BoundedExact :=
  Checkpoint.Format.filterMap_boundedExact
    (Checkpoint.Format.ofCodecBounded Checkpoint.binary32Codec_boundedCanonical)
    NonnegFinite32.admit_self
    (fun raw value h => (NonnegFinite32.admit_exact raw value h).1)
    0x4e4f4e4e45473332

theorem nonnegFinite32Format_maxBytes : nonnegFinite32Format_boundedExact.bounds.maxBytes = 4 := by
  rfl

theorem nonnegFinite32Format_decode_refuses (raw : Binary32) (suffix : List UInt8)
    (hBad : ¬ NonnegFinite raw) :
    nonnegFinite32Format.decode (Checkpoint.binary32Codec.encode raw ++ suffix) = none := by
  unfold nonnegFinite32Format Acorn.DiagonalRtu.binary32Format Checkpoint.Format.filterMap
    Checkpoint.Codec.format
  dsimp only
  rw [Checkpoint.binary32Codec.roundtrip raw suffix]
  change Option.bind (NonnegFinite32.admit raw) (fun v => some (v, suffix)) = none
  rw [(NonnegFinite32.admit_refuses raw).mpr hBad]
  rfl

theorem nonnegFinite32Format_decode_refuses_negative (raw : Binary32) (suffix : List UInt8)
    (hNeg : raw.Negative) :
    nonnegFinite32Format.decode (Checkpoint.binary32Codec.encode raw ++ suffix) = none :=
  nonnegFinite32Format_decode_refuses raw suffix (fun h => h.2 hNeg)

theorem nonnegFinite32Format_decode_refuses_negZero (suffix : List UInt8) :
    nonnegFinite32Format.decode (Checkpoint.binary32Codec.encode ⟨0x80000000⟩ ++ suffix) = none :=
  nonnegFinite32Format_decode_refuses_negative ⟨0x80000000⟩ suffix (by decide)

@[expose] def maturityFormat : Checkpoint.Format (Fin r2a2CapMaturityCap) :=
  Checkpoint.Format.fin 2 r2a2CapMaturityCap

@[expose, noinline] def r2a2CapMetaFormat :
    Checkpoint.Format
      (Acorn.CompactTrunk.NonZeroXoshiro ×
        (Fin r2a2CapMaturityCap × (Acorn.DiagonalRtu.Finite32 × NonnegFinite32))) :=
  Acorn.CompactTrunk.xoshiroFormat.pair
    (maturityFormat.pair
      (Acorn.DiagonalRtu.finite32Format.pair nonnegFinite32Format))

@[expose, noinline] def sparseSnapshotFormat : Checkpoint.Format SparseSnapshot :=
  let v512 := Acorn.DiagonalRtu.finite32Format.vector r2a2CapSparseCount
  let v64 := Acorn.DiagonalRtu.finite32Format.vector r2a2CapBankSize
  let v64Nn := nonnegFinite32Format.vector r2a2CapBankSize
  (v512.pair (v64.pair (v512.pair (v64.pair v64Nn)))).map
    (fun raw => ⟨raw.1, raw.2.1, raw.2.2.1, raw.2.2.2.1, raw.2.2.2.2⟩)
    (fun sp => (sp.valW, (sp.valB, (sp.gateW, (sp.gateB, sp.vSp)))))

abbrev ReadoutQuad (range : Interval32) (n : Nat) :=
  Vector Acorn.DiagonalRtu.Finite32 n ×
    (Vector (Bounded32 range) n ×
      (Vector Acorn.DiagonalRtu.Finite32 n × Vector NonnegFinite32 n))

@[expose, noinline] def readoutQuadFormat (range : Interval32) (n : Nat) :
    Checkpoint.Format (ReadoutQuad range n) :=
  let vf := Acorn.DiagonalRtu.finite32Format.vector n
  let vb := (Acorn.CompactTrunk.bounded32Format range).vector n
  let vnn := nonnegFinite32Format.vector n
  vf.pair (vb.pair (vf.pair vnn))

@[expose, noinline] def readoutSnapshotFormat (actCount : Nat) :
    Checkpoint.Format (ReadoutSnapshot actCount) :=
  let fBlock := readoutQuadFormat r2a2CapBetaLinRange (actCount * r2a2CapObsDim)
  let fBias := readoutQuadFormat r2a2CapBetaBiasRange actCount
  (fBlock.pair (fBlock.pair fBias)).map
    (fun raw =>
      ⟨raw.1.1, raw.1.2.1, raw.1.2.2.1, raw.1.2.2.2,
       raw.2.1.1, raw.2.1.2.1, raw.2.1.2.2.1, raw.2.1.2.2.2,
       raw.2.2.1, raw.2.2.2.1, raw.2.2.2.2.1, raw.2.2.2.2.2⟩)
    (fun hd =>
      ((hd.wLin, (hd.betaLin, (hd.hLin, hd.vLin))),
       ((hd.wNl, (hd.betaNl, (hd.hNl, hd.vNl))),
        (hd.wBias, (hd.betaBias, (hd.hBias, hd.vBias))))))

@[expose, noinline] def unitStatsSnapshotFormat : Checkpoint.Format UnitStatsSnapshot :=
  let v64 := Acorn.DiagonalRtu.finite32Format.vector r2a2CapBankSize
  let vAge := maturityFormat.vector r2a2CapBankSize
  (v64.pair (v64.pair (v64.pair vAge))).map
    (fun raw => ⟨raw.1, raw.2.1, raw.2.2.1, raw.2.2.2⟩)
    (fun st => (st.fMean, (st.fVar, (st.rankUtil, st.unitAge))))

private theorem wire_actions_lt_pow32 (w : Acorn.Wire.WireInterface) :
    w.iface.maxActions.word.toNat ≤ 256 ^ 4 := by
  have h := w.actionsBounded
  unfold Acorn.Wire.maxWireActions at h
  omega

@[expose, noinline] def prevSnapshotFormat (actCount : Nat) :
    Checkpoint.Format (PrevSnapshot actCount) :=
  let v64 := Acorn.DiagonalRtu.finite32Format.vector r2a2CapBankSize
  let fAct := Checkpoint.Format.fin 4 actCount
  (v64.pair (v64.pair (v64.pair (v64.pair (fAct.pair Acorn.DiagonalRtu.finite32Format))))).map
    (fun raw => ⟨raw.1, raw.2.1, raw.2.2.1, raw.2.2.2.1, raw.2.2.2.2.1, raw.2.2.2.2.2⟩)
    (fun pr => (pr.obs, (pr.feats, (pr.pPre, (pr.qPre, (pr.action, pr.qVal))))))

@[expose, noinline] def r2a2CapStateFormat (w : Acorn.Wire.WireInterface) :
    Checkpoint.Format (R2A2CapSnapshot w) :=
  let actCount := w.iface.maxActions.word.toNat
  (r2a2CapMetaFormat.pair
    ((sparseSnapshotFormat.pair (readoutSnapshotFormat actCount)).pair
      (unitStatsSnapshotFormat.pair (prevSnapshotFormat actCount).option))).map
    (fun raw =>
      ⟨raw.1.1, raw.1.2.1, raw.1.2.2.1, raw.1.2.2.2, raw.2.1.1, raw.2.1.2, raw.2.2.1, raw.2.2.2⟩)
    (fun snap => ((snap.rng, (snap.stepCount, (snap.gtAccrual, snap.sigmaR))),
      ((snap.sparse, snap.head), (snap.stats, snap.prev))))

def r2a2CapStateFormat_boundedExact (w : Acorn.Wire.WireInterface) :
    (r2a2CapStateFormat w).BoundedExact :=
  let matBe : maturityFormat.BoundedExact :=
    Checkpoint.Format.fin_boundedExact 2 r2a2CapMaturityCap (by decide)
  let metaBe : r2a2CapMetaFormat.BoundedExact :=
    Checkpoint.Format.pair_boundedExact (Acorn.CompactTrunk.xoshiroFormat_boundedExact.named 1)
      (Checkpoint.Format.pair_boundedExact (matBe.named 2)
        (Checkpoint.Format.pair_boundedExact
          (Acorn.DiagonalRtu.finite32Format_boundedExact.named 3)
          (nonnegFinite32Format_boundedExact.named 4)))
  let v512 := Checkpoint.Format.vector_boundedExact Acorn.DiagonalRtu.finite32Format_boundedExact
    r2a2CapSparseCount
  let v64 := Checkpoint.Format.vector_boundedExact Acorn.DiagonalRtu.finite32Format_boundedExact
    r2a2CapBankSize
  let v64Nn := Checkpoint.Format.vector_boundedExact nonnegFinite32Format_boundedExact
    r2a2CapBankSize
  let v64_1 := v64.named 1
  let v64_2 := v64.named 2
  let v64_3 := v64.named 3
  let v64_4 := v64.named 4
  let sparseBe : sparseSnapshotFormat.BoundedExact :=
    Checkpoint.Format.map_boundedExact
      (Checkpoint.Format.pair_boundedExact (v512.named 1)
        (Checkpoint.Format.pair_boundedExact v64_2
          (Checkpoint.Format.pair_boundedExact (v512.named 3)
            (Checkpoint.Format.pair_boundedExact v64_4 (v64Nn.named 5)))))
      (fun sp => by cases sp; rfl)
      (fun raw => by rcases raw with ⟨_, _, _, _, _⟩; rfl)
      0x5232535041525345
  let actCount := w.iface.maxActions.word.toNat
  let nBlock := actCount * r2a2CapObsDim
  let vfBlock := Checkpoint.Format.vector_boundedExact Acorn.DiagonalRtu.finite32Format_boundedExact
    nBlock
  let vbBlock := Checkpoint.Format.vector_boundedExact
    (Acorn.CompactTrunk.bounded32Format_boundedExact r2a2CapBetaLinRange) nBlock
  let vnnBlock := Checkpoint.Format.vector_boundedExact nonnegFinite32Format_boundedExact nBlock
  let qBlock : (readoutQuadFormat r2a2CapBetaLinRange nBlock).BoundedExact :=
    Checkpoint.Format.pair_boundedExact (vfBlock.named 1)
      (Checkpoint.Format.pair_boundedExact (vbBlock.named 2)
        (Checkpoint.Format.pair_boundedExact (vfBlock.named 3) (vnnBlock.named 4)))
  let vfBias := Checkpoint.Format.vector_boundedExact Acorn.DiagonalRtu.finite32Format_boundedExact
    actCount
  let vbBias := Checkpoint.Format.vector_boundedExact
    (Acorn.CompactTrunk.bounded32Format_boundedExact r2a2CapBetaBiasRange) actCount
  let vnnBias := Checkpoint.Format.vector_boundedExact nonnegFinite32Format_boundedExact actCount
  let qBias : (readoutQuadFormat r2a2CapBetaBiasRange actCount).BoundedExact :=
    Checkpoint.Format.pair_boundedExact (vfBias.named 1)
      (Checkpoint.Format.pair_boundedExact (vbBias.named 2)
        (Checkpoint.Format.pair_boundedExact (vfBias.named 3) (vnnBias.named 4)))
  let readoutBe : (readoutSnapshotFormat actCount).BoundedExact :=
    Checkpoint.Format.map_boundedExact
      (Checkpoint.Format.pair_boundedExact (qBlock.named 1)
        (Checkpoint.Format.pair_boundedExact (qBlock.named 2) (qBias.named 3)))
      (fun hd => by cases hd; rfl)
      (fun raw => by rcases raw with ⟨⟨_, _, _, _⟩, ⟨_, _, _, _⟩, ⟨_, _, _, _⟩⟩; rfl)
      0x5232524541444f55
  let weightsBe : (sparseSnapshotFormat.pair (readoutSnapshotFormat actCount)).BoundedExact :=
    Checkpoint.Format.pair_boundedExact (sparseBe.named 1) (readoutBe.named 2)
  let vAge := Checkpoint.Format.vector_boundedExact matBe r2a2CapBankSize
  let statsBe : unitStatsSnapshotFormat.BoundedExact :=
    Checkpoint.Format.map_boundedExact
      (Checkpoint.Format.pair_boundedExact v64_1
        (Checkpoint.Format.pair_boundedExact v64_2
          (Checkpoint.Format.pair_boundedExact v64_3 (vAge.named 4))))
      (fun st => by cases st; rfl)
      (fun raw => by rcases raw with ⟨_, _, _, _⟩; rfl)
      0x5232535441545331
  let fAct := Checkpoint.Format.fin_boundedExact 4 actCount (wire_actions_lt_pow32 w)
  let prevBe : (prevSnapshotFormat actCount).BoundedExact :=
    Checkpoint.Format.map_boundedExact
      (Checkpoint.Format.pair_boundedExact v64_1
        (Checkpoint.Format.pair_boundedExact v64_2
          (Checkpoint.Format.pair_boundedExact v64_3
            (Checkpoint.Format.pair_boundedExact v64_4
              (Checkpoint.Format.pair_boundedExact (fAct.named 5)
                (Acorn.DiagonalRtu.finite32Format_boundedExact.named 6))))))
      (fun pr => by cases pr; rfl)
      (fun raw => by rcases raw with ⟨_, _, _, _, _, _⟩; rfl)
      0x5232505245565243
  let tailBe : (unitStatsSnapshotFormat.pair (prevSnapshotFormat actCount).option).BoundedExact :=
    Checkpoint.Format.pair_boundedExact (statsBe.named 1)
      ((Checkpoint.Format.option_boundedExact prevBe).named 2)
  Checkpoint.Format.map_boundedExact
    (Checkpoint.Format.pair_boundedExact (metaBe.named 1)
      (Checkpoint.Format.pair_boundedExact (weightsBe.named 2) (tailBe.named 3)))
    (fun snap => by cases snap; rfl)
    (fun raw => by rcases raw with ⟨⟨_, _, _, _⟩, ⟨_, _⟩, ⟨_, _⟩⟩; rfl)
    0x5232535441544531

@[expose] def r2a2CapMaxPayloadBytes (actCount : Nat) : Nat :=
  6835 + 2064 * actCount

theorem r2a2CapStateFormat_maxBytes_eq (w : Acorn.Wire.WireInterface) :
    (r2a2CapStateFormat_boundedExact w).bounds.maxBytes =
      r2a2CapMaxPayloadBytes w.iface.maxActions.word.toNat := by
  let a := w.iface.maxActions.word.toNat
  let xf := Acorn.CompactTrunk.xoshiroFormat_boundedExact.bounds.maxBytes
  let f32 := Acorn.DiagonalRtu.finite32Format_boundedExact.bounds.maxBytes
  let nn32 := nonnegFinite32Format_boundedExact.bounds.maxBytes
  have hDef :
      (r2a2CapStateFormat_boundedExact w).bounds.maxBytes =
        (xf + (2 + (f32 + nn32))) +
        (((512 * f32 + (64 * f32 + (512 * f32 + (64 * f32 + 64 * nn32)))) +
          ((a * 64 * f32 + (a * 64 * 4 + (a * 64 * f32 + a * 64 * nn32))) +
            ((a * 64 * f32 + (a * 64 * 4 + (a * 64 * f32 + a * 64 * nn32))) +
              (a * f32 + (a * 4 + (a * f32 + a * nn32)))))) +
          ((64 * f32 + (64 * f32 + (64 * f32 + 64 * 2))) +
            (1 + (64 * f32 + (64 * f32 + (64 * f32 + (64 * f32 + (4 + f32)))))))) := rfl
  rw [hDef]
  dsimp only [xf, f32, nn32]
  rw [Acorn.CompactTrunk.xoshiroFormat_maxBytes, Acorn.DiagonalRtu.finite32Format_maxBytes,
    nonnegFinite32Format_maxBytes]
  unfold r2a2CapMaxPayloadBytes
  omega

theorem r2a2CapMaxPayloadBytes_lt_pow32 (w : Acorn.Wire.WireInterface) :
    r2a2CapMaxPayloadBytes w.iface.maxActions.word.toNat < 2 ^ 32 := by
  have h := w.actionsBounded
  unfold Acorn.Wire.maxWireActions at h
  unfold r2a2CapMaxPayloadBytes
  omega

@[expose] def nonnegFinite32Layout : Checkpoint.WireLayout → Prop :=
  Checkpoint.WireLayout.exact (.refine 0x4e4f4e4e45473332 .binary32)

theorem nonnegFinite32Format_layout_eq :
    nonnegFinite32Format_boundedExact.layout = nonnegFinite32Layout := by
  simp only [nonnegFinite32Layout, nonnegFinite32Format_boundedExact,
    Checkpoint.Format.filterMap_boundedExact, Checkpoint.Format.ofCodecBounded,
    Checkpoint.binary32Codec_boundedCanonical, Checkpoint.WireLayout.map1_exact]

theorem nonnegFinite32Layout_specHash :
    Checkpoint.WireLayout.SpecHash nonnegFinite32Layout 0xa5df7d0d02021fd4 := by
  unfold nonnegFinite32Layout
  exact .of_exact (by decide)

@[expose] def r2a2CapMetaLayout : Checkpoint.WireLayout → Prop :=
  Checkpoint.WireLayout.map2 .pair
    (Checkpoint.WireLayout.map1 (.field 1) Acorn.CompactTrunk.xoshiroLayout)
    (Checkpoint.WireLayout.map2 .pair
      (Checkpoint.WireLayout.map1 (.field 2) (Checkpoint.WireLayout.exact (.fin 2)))
      (Checkpoint.WireLayout.map2 .pair
        (Checkpoint.WireLayout.map1 (.field 3) Acorn.DiagonalRtu.finite32Layout)
        (Checkpoint.WireLayout.map1 (.field 4) nonnegFinite32Layout)))

@[expose] def sparseSnapshotLayout : Checkpoint.WireLayout → Prop :=
  let v := Checkpoint.WireLayout.map1 .vector Acorn.DiagonalRtu.finite32Layout
  let vNn := Checkpoint.WireLayout.map1 .vector nonnegFinite32Layout
  Checkpoint.WireLayout.map1 (.iso 0x5232535041525345)
    (Checkpoint.WireLayout.map2 .pair
      (Checkpoint.WireLayout.map1 (.field 1) v)
      (Checkpoint.WireLayout.map2 .pair
        (Checkpoint.WireLayout.map1 (.field 2) v)
        (Checkpoint.WireLayout.map2 .pair
          (Checkpoint.WireLayout.map1 (.field 3) v)
          (Checkpoint.WireLayout.map2 .pair
            (Checkpoint.WireLayout.map1 (.field 4) v)
            (Checkpoint.WireLayout.map1 (.field 5) vNn)))))

@[expose] def readoutQuadLayout (range : Interval32) : Checkpoint.WireLayout → Prop :=
  let vf := Checkpoint.WireLayout.map1 .vector Acorn.DiagonalRtu.finite32Layout
  let vb := Checkpoint.WireLayout.exact
    (.vector (.range32 range.lower.bits range.upper.bits .binary32))
  let vnn := Checkpoint.WireLayout.map1 .vector nonnegFinite32Layout
  Checkpoint.WireLayout.map2 .pair
    (Checkpoint.WireLayout.map1 (.field 1) vf)
    (Checkpoint.WireLayout.map2 .pair
      (Checkpoint.WireLayout.map1 (.field 2) vb)
      (Checkpoint.WireLayout.map2 .pair
        (Checkpoint.WireLayout.map1 (.field 3) vf)
        (Checkpoint.WireLayout.map1 (.field 4) vnn)))

@[expose] def readoutSnapshotLayout : Checkpoint.WireLayout → Prop :=
  Checkpoint.WireLayout.map1 (.iso 0x5232524541444f55)
    (Checkpoint.WireLayout.map2 .pair
      (Checkpoint.WireLayout.map1 (.field 1) (readoutQuadLayout r2a2CapBetaLinRange))
      (Checkpoint.WireLayout.map2 .pair
        (Checkpoint.WireLayout.map1 (.field 2) (readoutQuadLayout r2a2CapBetaNlRange))
        (Checkpoint.WireLayout.map1 (.field 3) (readoutQuadLayout r2a2CapBetaBiasRange))))

@[expose] def unitStatsSnapshotLayout : Checkpoint.WireLayout → Prop :=
  let v := Checkpoint.WireLayout.map1 .vector Acorn.DiagonalRtu.finite32Layout
  let va := Checkpoint.WireLayout.exact (.vector (.fin 2))
  Checkpoint.WireLayout.map1 (.iso 0x5232535441545331)
    (Checkpoint.WireLayout.map2 .pair
      (Checkpoint.WireLayout.map1 (.field 1) v)
      (Checkpoint.WireLayout.map2 .pair
        (Checkpoint.WireLayout.map1 (.field 2) v)
        (Checkpoint.WireLayout.map2 .pair
          (Checkpoint.WireLayout.map1 (.field 3) v)
          (Checkpoint.WireLayout.map1 (.field 4) va))))

@[expose] def prevSnapshotLayout : Checkpoint.WireLayout → Prop :=
  let v := Checkpoint.WireLayout.map1 .vector Acorn.DiagonalRtu.finite32Layout
  Checkpoint.WireLayout.map1 (.iso 0x5232505245565243)
    (Checkpoint.WireLayout.map2 .pair
      (Checkpoint.WireLayout.map1 (.field 1) v)
      (Checkpoint.WireLayout.map2 .pair
        (Checkpoint.WireLayout.map1 (.field 2) v)
        (Checkpoint.WireLayout.map2 .pair
          (Checkpoint.WireLayout.map1 (.field 3) v)
          (Checkpoint.WireLayout.map2 .pair
            (Checkpoint.WireLayout.map1 (.field 4) v)
            (Checkpoint.WireLayout.map2 .pair
              (Checkpoint.WireLayout.map1 (.field 5) (Checkpoint.WireLayout.exact (.fin 4)))
              (Checkpoint.WireLayout.map1 (.field 6) Acorn.DiagonalRtu.finite32Layout))))))

@[expose] def r2a2CapWeightsLayout : Checkpoint.WireLayout → Prop :=
  Checkpoint.WireLayout.map2 .pair
    (Checkpoint.WireLayout.map1 (.field 1) sparseSnapshotLayout)
    (Checkpoint.WireLayout.map1 (.field 2) readoutSnapshotLayout)

@[expose] def r2a2CapTailLayout : Checkpoint.WireLayout → Prop :=
  Checkpoint.WireLayout.map2 .pair
    (Checkpoint.WireLayout.map1 (.field 1) unitStatsSnapshotLayout)
    (Checkpoint.WireLayout.map1 (.field 2) (Checkpoint.WireLayout.map1 .option prevSnapshotLayout))

@[expose] def r2a2CapStateLayout : Checkpoint.WireLayout → Prop :=
  Checkpoint.WireLayout.map1 (.iso 0x5232535441544531)
    (Checkpoint.WireLayout.map2 .pair
      (Checkpoint.WireLayout.map1 (.field 1) r2a2CapMetaLayout)
      (Checkpoint.WireLayout.map2 .pair
        (Checkpoint.WireLayout.map1 (.field 2) r2a2CapWeightsLayout)
        (Checkpoint.WireLayout.map1 (.field 3) r2a2CapTailLayout)))

theorem r2a2CapStateFormat_layout_eq (w : Acorn.Wire.WireInterface) :
    (r2a2CapStateFormat_boundedExact w).layout = r2a2CapStateLayout := by
  simp only [r2a2CapStateLayout, r2a2CapMetaLayout, r2a2CapWeightsLayout, r2a2CapTailLayout,
    sparseSnapshotLayout, readoutSnapshotLayout, readoutQuadLayout,
    unitStatsSnapshotLayout, prevSnapshotLayout,
    r2a2CapStateFormat_boundedExact,
    Acorn.CompactTrunk.bounded32Format_boundedExact,
    Acorn.CompactTrunk.xoshiroFormat_layout_eq, Acorn.DiagonalRtu.finite32Format_layout_eq,
    nonnegFinite32Format_layout_eq,
    Checkpoint.Format.BoundedExact.named, Checkpoint.Format.map_boundedExact,
    Checkpoint.Format.pair_boundedExact, Checkpoint.Format.vector_boundedExact,
    Checkpoint.Format.option_boundedExact, Checkpoint.Format.fin_boundedExact,
    Checkpoint.Format.filterMapRange32_boundedExact, Checkpoint.Format.ofCodecBounded,
    Checkpoint.binary32Codec_boundedCanonical, Checkpoint.WireLayout.map1_exact]

theorem r2a2CapMetaLayout_specHash :
    Checkpoint.WireLayout.SpecHash r2a2CapMetaLayout 0x819b66d71aed1893 := by
  have hFin2 := Checkpoint.WireLayout.SpecHash.of_exact (l := .fin 2) rfl
  unfold r2a2CapMetaLayout
  exact Checkpoint.WireLayout.SpecHash.of_eq
    ((Acorn.CompactTrunk.xoshiroLayout_specHash.map1_field 1).map2_pair
      ((hFin2.map1_field 2).map2_pair
        ((Acorn.DiagonalRtu.finite32Layout_specHash.map1_field 3).map2_pair
          (nonnegFinite32Layout_specHash.map1_field 4))))
    (by decide)

theorem sparseSnapshotLayout_specHash :
    Checkpoint.WireLayout.SpecHash sparseSnapshotLayout 0x0caf9634d1727b59 := by
  have hV : Checkpoint.WireLayout.SpecHash
      (Checkpoint.WireLayout.map1 .vector Acorn.DiagonalRtu.finite32Layout)
      0xb81e442175bf88c0 :=
    Checkpoint.WireLayout.SpecHash.of_eq Acorn.DiagonalRtu.finite32Layout_specHash.map1_vector
      (by decide)
  have hVNn : Checkpoint.WireLayout.SpecHash
      (Checkpoint.WireLayout.map1 .vector nonnegFinite32Layout)
      0x1e3eb6a89cb36a64 :=
    Checkpoint.WireLayout.SpecHash.of_eq nonnegFinite32Layout_specHash.map1_vector
      (by decide)
  unfold sparseSnapshotLayout
  exact Checkpoint.WireLayout.SpecHash.of_eq
    ((((hV.map1_field 1).map2_pair
      ((hV.map1_field 2).map2_pair
        ((hV.map1_field 3).map2_pair
          ((hV.map1_field 4).map2_pair (hVNn.map1_field 5))))).map1_iso 0x5232535041525345))
    (by decide)

theorem readoutQuadLinLayout_specHash :
    Checkpoint.WireLayout.SpecHash (readoutQuadLayout r2a2CapBetaLinRange) 0x84a040c413f4ac3e := by
  have hVf : Checkpoint.WireLayout.SpecHash
      (Checkpoint.WireLayout.map1 .vector Acorn.DiagonalRtu.finite32Layout)
      0xb81e442175bf88c0 :=
    Checkpoint.WireLayout.SpecHash.of_eq Acorn.DiagonalRtu.finite32Layout_specHash.map1_vector
      (by decide)
  have hVNn : Checkpoint.WireLayout.SpecHash
      (Checkpoint.WireLayout.map1 .vector nonnegFinite32Layout)
      0x1e3eb6a89cb36a64 :=
    Checkpoint.WireLayout.SpecHash.of_eq nonnegFinite32Layout_specHash.map1_vector
      (by decide)
  have hVb := Checkpoint.WireLayout.SpecHash.of_exact
    (l := .vector (.range32 r2a2CapBetaLinRange.lower.bits r2a2CapBetaLinRange.upper.bits .binary32)) rfl
  unfold readoutQuadLayout
  exact Checkpoint.WireLayout.SpecHash.of_eq
    ((hVf.map1_field 1).map2_pair
      ((hVb.map1_field 2).map2_pair ((hVf.map1_field 3).map2_pair (hVNn.map1_field 4)))) (by decide)

theorem readoutQuadBiasLayout_specHash :
    Checkpoint.WireLayout.SpecHash (readoutQuadLayout r2a2CapBetaBiasRange) 0x31f89a7e9793a50a := by
  have hVf : Checkpoint.WireLayout.SpecHash
      (Checkpoint.WireLayout.map1 .vector Acorn.DiagonalRtu.finite32Layout)
      0xb81e442175bf88c0 :=
    Checkpoint.WireLayout.SpecHash.of_eq Acorn.DiagonalRtu.finite32Layout_specHash.map1_vector
      (by decide)
  have hVNn : Checkpoint.WireLayout.SpecHash
      (Checkpoint.WireLayout.map1 .vector nonnegFinite32Layout)
      0x1e3eb6a89cb36a64 :=
    Checkpoint.WireLayout.SpecHash.of_eq nonnegFinite32Layout_specHash.map1_vector
      (by decide)
  have hVb := Checkpoint.WireLayout.SpecHash.of_exact
    (l := .vector (.range32 r2a2CapBetaBiasRange.lower.bits r2a2CapBetaBiasRange.upper.bits .binary32)) rfl
  unfold readoutQuadLayout
  exact Checkpoint.WireLayout.SpecHash.of_eq
    ((hVf.map1_field 1).map2_pair
      ((hVb.map1_field 2).map2_pair ((hVf.map1_field 3).map2_pair (hVNn.map1_field 4)))) (by decide)

theorem readoutSnapshotLayout_specHash :
    Checkpoint.WireLayout.SpecHash readoutSnapshotLayout 0x4acf3b7c73c91dd2 := by
  unfold readoutSnapshotLayout
  exact Checkpoint.WireLayout.SpecHash.of_eq
    ((((readoutQuadLinLayout_specHash.map1_field 1).map2_pair
      ((readoutQuadLinLayout_specHash.map1_field 2).map2_pair
        (readoutQuadBiasLayout_specHash.map1_field 3))).map1_iso 0x5232524541444f55)) (by decide)

theorem unitStatsSnapshotLayout_specHash :
    Checkpoint.WireLayout.SpecHash unitStatsSnapshotLayout 0xfee1c7f5bb291106 := by
  have hV : Checkpoint.WireLayout.SpecHash
      (Checkpoint.WireLayout.map1 .vector Acorn.DiagonalRtu.finite32Layout)
      0xb81e442175bf88c0 :=
    Checkpoint.WireLayout.SpecHash.of_eq Acorn.DiagonalRtu.finite32Layout_specHash.map1_vector
      (by decide)
  have hVa : Checkpoint.WireLayout.SpecHash (Checkpoint.WireLayout.exact (.vector (.fin 2)))
      0xc6d08767667f8f6c := .of_exact (by decide)
  unfold unitStatsSnapshotLayout
  exact Checkpoint.WireLayout.SpecHash.of_eq
    ((((hV.map1_field 1).map2_pair
      ((hV.map1_field 2).map2_pair
        ((hV.map1_field 3).map2_pair (hVa.map1_field 4)))).map1_iso 0x5232535441545331))
    (by decide)

theorem prevSnapshotLayout_specHash :
    Checkpoint.WireLayout.SpecHash prevSnapshotLayout 0xf7102c39eeae2893 := by
  have hV : Checkpoint.WireLayout.SpecHash
      (Checkpoint.WireLayout.map1 .vector Acorn.DiagonalRtu.finite32Layout)
      0xb81e442175bf88c0 :=
    Checkpoint.WireLayout.SpecHash.of_eq Acorn.DiagonalRtu.finite32Layout_specHash.map1_vector
      (by decide)
  have hF4 : Checkpoint.WireLayout.SpecHash (Checkpoint.WireLayout.exact (.fin 4))
      0xa15dd1830ee0d40e := .of_exact (by decide)
  unfold prevSnapshotLayout
  exact Checkpoint.WireLayout.SpecHash.of_eq
    ((((hV.map1_field 1).map2_pair
      ((hV.map1_field 2).map2_pair
        ((hV.map1_field 3).map2_pair
          ((hV.map1_field 4).map2_pair
            ((hF4.map1_field 5).map2_pair
              (Acorn.DiagonalRtu.finite32Layout_specHash.map1_field 6)))))).map1_iso
      0x5232505245565243))
    (by decide)

theorem r2a2CapWeightsLayout_specHash :
    Checkpoint.WireLayout.SpecHash r2a2CapWeightsLayout 0x913728ef2a8f6126 := by
  unfold r2a2CapWeightsLayout
  exact Checkpoint.WireLayout.SpecHash.of_eq
    ((sparseSnapshotLayout_specHash.map1_field 1).map2_pair
      (readoutSnapshotLayout_specHash.map1_field 2)) (by decide)

theorem r2a2CapTailLayout_specHash :
    Checkpoint.WireLayout.SpecHash r2a2CapTailLayout 0xce5facf84f4b6433 := by
  unfold r2a2CapTailLayout
  exact Checkpoint.WireLayout.SpecHash.of_eq
    ((unitStatsSnapshotLayout_specHash.map1_field 1).map2_pair
      (prevSnapshotLayout_specHash.map1_option.map1_field 2)) (by decide)

theorem r2a2CapStateLayout_specHash :
    Checkpoint.WireLayout.SpecHash r2a2CapStateLayout 0x2e935af71e47aa9a := by
  unfold r2a2CapStateLayout
  exact Checkpoint.WireLayout.SpecHash.of_eq
    ((((r2a2CapMetaLayout_specHash.map1_field 1).map2_pair
      ((r2a2CapWeightsLayout_specHash.map1_field 2).map2_pair
        (r2a2CapTailLayout_specHash.map1_field 3))).map1_iso 0x5232535441544531)) (by decide)

@[expose] def r2a2CapFamilyId : UInt64 := 0x5232413243415031

@[expose] def r2a2CapEnvelopeVersion : UInt32 := 1

@[expose] def r2a2CapSchemaTag : UInt64 := 0x1b0ae29e650a34d4

@[expose] def r2a2CapEnvelopeSpec (w : Acorn.Wire.WireInterface) : Checkpoint.EnvelopeSpec where
  familyId := r2a2CapFamilyId
  version := r2a2CapEnvelopeVersion
  schemaTag := r2a2CapSchemaTag
  layout := r2a2CapStateLayout
  layoutExact := r2a2CapStateLayout_specHash.toLayoutExact _ _ _ (by decide)
  maxPayloadBytes := r2a2CapMaxPayloadBytes w.iface.maxActions.word.toNat
  maxPayloadFits := r2a2CapMaxPayloadBytes_lt_pow32 w

@[expose] def r2a2CapEnvelopeFormat (w : Acorn.Wire.WireInterface) :
    Checkpoint.Format (R2A2CapSnapshot w) :=
  Checkpoint.taggedFormat (r2a2CapEnvelopeSpec w) (r2a2CapStateFormat w)

def r2a2CapEnvelopeFormat_boundedExact (w : Acorn.Wire.WireInterface) :
    (r2a2CapEnvelopeFormat w).BoundedExact :=
  Checkpoint.taggedFormat_boundedExact (r2a2CapEnvelopeSpec w)
    (r2a2CapStateFormat_boundedExact w)
    (Nat.le_of_eq (r2a2CapStateFormat_maxBytes_eq w))
    (r2a2CapStateFormat_layout_eq w).symm

@[expose] def r2a2CapEncodeSnapshot (w : Acorn.Wire.WireInterface)
    (snap : R2A2CapSnapshot w) : List UInt8 :=
  Checkpoint.encodeEnvelope (r2a2CapEnvelopeSpec w) (r2a2CapStateFormat w) snap

@[expose] def r2a2CapDecodeSnapshot (w : Acorn.Wire.WireInterface)
    (bytes : List UInt8) : Except Checkpoint.EnvelopeError (R2A2CapSnapshot w) :=
  Checkpoint.decodeEnvelopeExact (r2a2CapEnvelopeSpec w) (r2a2CapStateFormat w) bytes

@[expose] def r2a2CapEncodeState (w : Acorn.Wire.WireInterface)
    (s : WireState w) : Option (List UInt8) :=
  (R2A2CapSnapshot.ofState w s).map (r2a2CapEncodeSnapshot w)

@[expose] def r2a2CapDecodeState (w : Acorn.Wire.WireInterface)
    (bytes : List UInt8) : Except Checkpoint.EnvelopeError (WireState w) :=
  (r2a2CapDecodeSnapshot w bytes).map (R2A2CapSnapshot.toState w)

@[expose] def r2a2CapMaxEnvelopeBytes (w : Acorn.Wire.WireInterface) : Nat :=
  Checkpoint.envelopeHeaderBytes + (r2a2CapEnvelopeSpec w).maxPayloadBytes

theorem r2a2CapMaxEnvelopeBytes_eq (w : Acorn.Wire.WireInterface) :
    r2a2CapMaxEnvelopeBytes w = 6859 + 2064 * w.iface.maxActions.word.toNat := by
  unfold r2a2CapMaxEnvelopeBytes Checkpoint.envelopeHeaderBytes r2a2CapEnvelopeSpec
    r2a2CapMaxPayloadBytes
  dsimp only
  omega

theorem r2a2CapMaxEnvelopeBytes_le_wireEnvelope (w : Acorn.Wire.WireInterface) :
    r2a2CapMaxEnvelopeBytes w ≤ (r2a2CapWireFactory.envelope w).maxStateBytes.toNat := by
  rw [r2a2CapMaxEnvelopeBytes_eq, r2a2CapWireFactory_envelope_eq]
  unfold r2a2CapEnvelope Config.forWire r2a2CapMaxStateBytes
  have hAct : w.iface.maxActions.word.toNat ≤ Acorn.Wire.maxWireActions := w.actionsBounded
  unfold Acorn.Wire.maxWireActions at hAct
  have hFits :
      256 + 4 * (64 * (16 + 11) +
        4 * w.iface.maxActions.word.toNat * (64 + 64 + 1) + 64 + 1) < 2 ^ 64 := by
    omega
  change 6859 + 2064 * w.iface.maxActions.word.toNat ≤
    (UInt64.ofNat (256 + 4 * (64 * (16 + 11) +
      4 * w.iface.maxActions.word.toNat * (64 + 64 + 1) + 64 + 1))).toNat
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hFits]
  omega

theorem r2a2CapEncodeSnapshot_length_le_maxEnvelopeBytes (w : Acorn.Wire.WireInterface)
    (snap : R2A2CapSnapshot w) :
    (r2a2CapEncodeSnapshot w snap).length ≤ r2a2CapMaxEnvelopeBytes w := by
  have h := (r2a2CapEnvelopeFormat_boundedExact w).encodedBounded snap
  simpa only [r2a2CapEncodeSnapshot, Checkpoint.encodeEnvelope, r2a2CapEnvelopeFormat,
    r2a2CapEnvelopeFormat_boundedExact, r2a2CapMaxEnvelopeBytes, r2a2CapEnvelopeSpec,
    r2a2CapStateFormat_maxBytes_eq,
    Checkpoint.taggedFormat_boundedExact, Checkpoint.CodecResourceBounds.framed,
    Checkpoint.CodecResourceBounds.pair, Checkpoint.CodecResourceBounds.fixedBytes,
    Checkpoint.CodecResourceBounds.wrap] using h

theorem r2a2CapEncodeSnapshot_length_le_wireEnvelope (w : Acorn.Wire.WireInterface)
    (snap : R2A2CapSnapshot w) :
    (r2a2CapEncodeSnapshot w snap).length ≤ (r2a2CapWireFactory.envelope w).maxStateBytes.toNat :=
  Nat.le_trans (r2a2CapEncodeSnapshot_length_le_maxEnvelopeBytes w snap)
    (r2a2CapMaxEnvelopeBytes_le_wireEnvelope w)

theorem r2a2CapEncodeSnapshot_length_pos (w : Acorn.Wire.WireInterface)
    (snap : R2A2CapSnapshot w) :
    0 < (r2a2CapEncodeSnapshot w snap).length := by
  have hHdr := Checkpoint.envelopeHeaderFormat_encode_length
    ⟨(r2a2CapEnvelopeSpec w).version, (r2a2CapEnvelopeSpec w).schemaTag,
      ((r2a2CapStateFormat w).encode snap).length.toUInt32⟩
  unfold r2a2CapEncodeSnapshot Checkpoint.encodeEnvelope Checkpoint.taggedFormat
  simp only [List.length_append]
  rw [hHdr]
  unfold Checkpoint.envelopeHeaderBytes
  omega

theorem r2a2CapEnvelope_roundtrip (w : Acorn.Wire.WireInterface) (snap : R2A2CapSnapshot w) :
    r2a2CapDecodeSnapshot w (r2a2CapEncodeSnapshot w snap) = .ok snap :=
  Checkpoint.decodeEnvelopeExact_roundtrip (r2a2CapEnvelopeSpec w)
    (r2a2CapStateFormat_boundedExact w)
    (Nat.le_of_eq (r2a2CapStateFormat_maxBytes_eq w)) snap

theorem r2a2CapEnvelope_canonical (w : Acorn.Wire.WireInterface)
    (bytes : List UInt8) (snap : R2A2CapSnapshot w)
    (hDec : r2a2CapDecodeSnapshot w bytes = .ok snap) :
    bytes = r2a2CapEncodeSnapshot w snap :=
  Checkpoint.decodeEnvelopeExact_canonical (r2a2CapEnvelopeSpec w)
    (r2a2CapStateFormat_boundedExact w)
    (Nat.le_of_eq (r2a2CapStateFormat_maxBytes_eq w)) bytes snap hDec

theorem r2a2CapStateLayout_has_prev_ctx :
    ∃ (ctx : Checkpoint.WireLayout.Ctx) (curPrev : Checkpoint.WireLayout),
      prevSnapshotLayout = Checkpoint.WireLayout.exact curPrev ∧
      curPrev.hash = 0xf7102c39eeae2893 ∧
      r2a2CapStateLayout = Checkpoint.WireLayout.exact (ctx.fill curPrev) := by
  rcases r2a2CapMetaLayout_specHash with ⟨lMeta, hMeta, _⟩
  rcases r2a2CapWeightsLayout_specHash with ⟨lW, hW, _⟩
  rcases unitStatsSnapshotLayout_specHash with ⟨lSt, hSt, _⟩
  rcases prevSnapshotLayout_specHash with ⟨lPrev, hPrev, hPrevHash⟩
  let ctx : Checkpoint.WireLayout.Ctx :=
    .iso 0x5232535441544531
      (.pairRight (.field 1 lMeta)
        (.pairRight (.field 2 lW)
          (.field 3 (.pairRight (.field 1 lSt) (.field 2 (.option .hole))))))
  refine ⟨ctx, lPrev, hPrev, hPrevHash, ?_⟩
  unfold r2a2CapStateLayout r2a2CapTailLayout
  rw [hMeta, hW, hSt, hPrev]
  simp only [Checkpoint.WireLayout.map1_exact, Checkpoint.WireLayout.map2_exact, ctx,
    Checkpoint.WireLayout.Ctx.fill]


theorem r2a2CapEnvelopeSpec_bounds (w : Acorn.Wire.WireInterface) :
    (r2a2CapEnvelopeSpec w).maxPayloadBytes =
      r2a2CapMaxPayloadBytes w.iface.maxActions.word.toNat ∧
    (r2a2CapEnvelopeSpec w).schemaTag = r2a2CapSchemaTag ∧
    (r2a2CapEnvelopeSpec w).version = r2a2CapEnvelopeVersion :=
  ⟨rfl, rfl, rfl⟩

end Acorn.R2A2Cap
