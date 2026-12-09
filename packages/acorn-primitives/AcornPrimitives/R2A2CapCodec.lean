module

public import AcornContracts.Envelope
public import AcornContracts.Format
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

structure SparseSnapshot where
  valW : Vector Binary32 r2a2CapSparseCount
  valB : Vector Binary32 r2a2CapBankSize
  gateW : Vector Binary32 r2a2CapSparseCount
  gateB : Vector Binary32 r2a2CapBankSize

structure ReadoutSnapshot (actCount : Nat) where
  wLin : Vector Binary32 (actCount * r2a2CapObsDim)
  betaLin : Vector Binary32 (actCount * r2a2CapObsDim)
  hLin : Vector Binary32 (actCount * r2a2CapObsDim)
  wNl : Vector Binary32 (actCount * r2a2CapBankSize)
  betaNl : Vector Binary32 (actCount * r2a2CapBankSize)
  hNl : Vector Binary32 (actCount * r2a2CapBankSize)
  wBias : Vector Binary32 actCount
  betaBias : Vector Binary32 actCount
  hBias : Vector Binary32 actCount

structure UnitStatsSnapshot where
  fMean : Vector Binary32 r2a2CapBankSize
  fVar : Vector Binary32 r2a2CapBankSize
  rankUtil : Vector Binary32 r2a2CapBankSize
  unitAge : Vector (Fin r2a2CapMaturityCap) r2a2CapBankSize

structure PrevSnapshot (actCount : Nat) where
  obs : Vector Binary32 r2a2CapObsDim
  feats : Vector Binary32 r2a2CapBankSize
  pPre : Vector Binary32 r2a2CapBankSize
  qPre : Vector Binary32 r2a2CapBankSize
  action : Fin actCount
  qVal : Binary32

structure R2A2CapSnapshot (w : Acorn.Wire.WireInterface) where
  rng : Acorn.Rng.Xoshiro256
  stepCount : Fin r2a2CapMaturityCap
  gtAccrual : Binary32
  sparse : SparseSnapshot
  head : ReadoutSnapshot w.iface.maxActions.word.toNat
  stats : UnitStatsSnapshot
  prev : Option (PrevSnapshot w.iface.maxActions.word.toNat)

@[expose] def arrayToVector? (n : Nat) (arr : Array Binary32) : Option (Vector Binary32 n) :=
  if h : arr.size = n then some ⟨arr, h⟩ else none

@[expose, noinline] def agesToVector? (arr : Array Nat) :
    Option (Vector (Fin r2a2CapMaturityCap) r2a2CapBankSize) :=
  if h : arr.size = r2a2CapBankSize then
    some (Vector.ofFn fun i : Fin r2a2CapBankSize => satMaturity (arr[i.val]'(h.symm ▸ i.isLt)))
  else
    none

@[expose, noinline] def agesToArray (v : Vector (Fin r2a2CapMaturityCap) r2a2CapBankSize) :
    Array Nat :=
  v.toArray.map Fin.val

@[expose, noinline] def sparseOfParams? (sp : SparseParams) : Option SparseSnapshot := do
  let valW ← arrayToVector? r2a2CapSparseCount sp.valW
  let valB ← arrayToVector? r2a2CapBankSize sp.valB
  let gateW ← arrayToVector? r2a2CapSparseCount sp.gateW
  let gateB ← arrayToVector? r2a2CapBankSize sp.gateB
  some ⟨valW, valB, gateW, gateB⟩

@[expose, noinline] def sparseToParams (sp : SparseSnapshot) : SparseParams :=
  { valW := sp.valW.toArray
    valB := sp.valB.toArray
    gateW := sp.gateW.toArray
    gateB := sp.gateB.toArray }

@[expose, noinline] def readoutOfParams? (actCount : Nat) (hd : ReadoutParams) :
    Option (ReadoutSnapshot actCount) := do
  let wLin ← arrayToVector? (actCount * r2a2CapObsDim) hd.wLin
  let betaLin ← arrayToVector? (actCount * r2a2CapObsDim) hd.betaLin
  let hLin ← arrayToVector? (actCount * r2a2CapObsDim) hd.hLin
  let wNl ← arrayToVector? (actCount * r2a2CapBankSize) hd.wNl
  let betaNl ← arrayToVector? (actCount * r2a2CapBankSize) hd.betaNl
  let hNl ← arrayToVector? (actCount * r2a2CapBankSize) hd.hNl
  let wBias ← arrayToVector? actCount hd.wBias
  let betaBias ← arrayToVector? actCount hd.betaBias
  let hBias ← arrayToVector? actCount hd.hBias
  some ⟨wLin, betaLin, hLin, wNl, betaNl, hNl, wBias, betaBias, hBias⟩

@[expose, noinline] def readoutToParams {actCount : Nat} (hd : ReadoutSnapshot actCount) :
    ReadoutParams :=
  { wLin := hd.wLin.toArray
    betaLin := hd.betaLin.toArray
    hLin := hd.hLin.toArray
    wNl := hd.wNl.toArray
    betaNl := hd.betaNl.toArray
    hNl := hd.hNl.toArray
    wBias := hd.wBias.toArray
    betaBias := hd.betaBias.toArray
    hBias := hd.hBias.toArray }

@[expose, noinline] def statsOfUnitStats? (st : UnitStats) : Option UnitStatsSnapshot := do
  let fMean ← arrayToVector? r2a2CapBankSize st.fMean
  let fVar ← arrayToVector? r2a2CapBankSize st.fVar
  let rankUtil ← arrayToVector? r2a2CapBankSize st.rankUtil
  let unitAge ← agesToVector? st.unitAge
  some ⟨fMean, fVar, rankUtil, unitAge⟩

@[expose, noinline] def statsToUnitStats (st : UnitStatsSnapshot) : UnitStats :=
  { fMean := st.fMean.toArray
    fVar := st.fVar.toArray
    rankUtil := st.rankUtil.toArray
    unitAge := agesToArray st.unitAge }

@[expose, noinline] def prevOfRecord? {actCount : Nat} (pr : PrevRecord actCount) :
    Option (PrevSnapshot actCount) := do
  let obs ← arrayToVector? r2a2CapObsDim pr.obs
  let feats ← arrayToVector? r2a2CapBankSize pr.feats
  let pPre ← arrayToVector? r2a2CapBankSize pr.pPre
  let qPre ← arrayToVector? r2a2CapBankSize pr.qPre
  some ⟨obs, feats, pPre, qPre, pr.action, pr.qVal⟩

@[expose, noinline] def prevToRecord {actCount : Nat} (pr : PrevSnapshot actCount) :
    PrevRecord actCount :=
  { obs := pr.obs.toArray
    feats := pr.feats.toArray
    pPre := pr.pPre.toArray
    qPre := pr.qPre.toArray
    action := pr.action
    qVal := pr.qVal }

@[expose] def optionPrevOfRecord? {actCount : Nat} (opt : Option (PrevRecord actCount)) :
    Option (Option (PrevSnapshot actCount)) :=
  match opt with
  | none => some none
  | some p => (prevOfRecord? p).map some

@[expose, noinline] def R2A2CapSnapshot.ofState (w : Acorn.Wire.WireInterface)
    (s : WireState w) : Option (R2A2CapSnapshot w) := do
  let sp ← sparseOfParams? s.sparse
  let hd ← readoutOfParams? w.iface.maxActions.word.toNat s.head
  let st ← statsOfUnitStats? s.stats
  let pr ← optionPrevOfRecord? s.prev
  some ⟨s.rng, satMaturity s.stepCount, s.gtAccrual, sp, hd, st, pr⟩

@[expose, noinline] def R2A2CapSnapshot.toState (w : Acorn.Wire.WireInterface)
    (snap : R2A2CapSnapshot w) : WireState w :=
  { cfg := Config.forWire w
    rng := snap.rng
    stepCount := snap.stepCount.val
    gtAccrual := snap.gtAccrual
    sparse := sparseToParams snap.sparse
    head := readoutToParams snap.head
    stats := statsToUnitStats snap.stats
    prev := snap.prev.map prevToRecord }


private theorem arrayToVector?_toArray {n : Nat} (v : Vector Binary32 n) :
    arrayToVector? n v.toArray = some v := by
  unfold arrayToVector?
  simp only [v.size_toArray, ↓reduceDIte]

theorem agesToArray_size (v : Vector (Fin r2a2CapMaturityCap) r2a2CapBankSize) :
    (agesToArray v).size = r2a2CapBankSize := by
  unfold agesToArray
  rw [Array.size_map, v.size_toArray]

private theorem agesToVector?_agesToArray (v : Vector (Fin r2a2CapMaturityCap) r2a2CapBankSize) :
    agesToVector? (agesToArray v) = some v := by
  unfold agesToVector?
  have hSz := agesToArray_size v
  simp only [hSz, ↓reduceDIte, Option.some.injEq]
  apply Vector.ext
  intro i hi
  simp only [Vector.getElem_ofFn, agesToArray, Array.getElem_map]
  exact satMaturity_self v[i]


theorem R2A2CapSnapshot.ofState_toState (w : Acorn.Wire.WireInterface)
    (snap : R2A2CapSnapshot w) :
    R2A2CapSnapshot.ofState w (snap.toState w) = some snap := by
  cases snap with
  | mk rng stepCount gtAccrual sparse head stats prev =>
    unfold R2A2CapSnapshot.ofState R2A2CapSnapshot.toState
    unfold sparseOfParams? sparseToParams readoutOfParams?
      readoutToParams statsOfUnitStats? statsToUnitStats
    dsimp only
    simp only [arrayToVector?_toArray, agesToVector?_agesToArray, satMaturity_self,
      bind, Option.bind]
    cases prev with
    | none => rfl
    | some p =>
      cases p
      unfold optionPrevOfRecord? prevOfRecord? prevToRecord
      simp only [Option.map_some, arrayToVector?_toArray, bind, Option.bind]


@[expose] def b32Format : Checkpoint.Format Binary32 :=
  Checkpoint.binary32Codec.format

def b32Format_boundedExact : b32Format.BoundedExact :=
  Checkpoint.Format.ofCodecBounded Checkpoint.binary32Codec_boundedCanonical

@[expose, noinline] def xoshiroRawFormat : Checkpoint.Format Acorn.Rng.Xoshiro256 :=
  (Checkpoint.u64Codec.format.pair
    (Checkpoint.u64Codec.format.pair
      (Checkpoint.u64Codec.format.pair Checkpoint.u64Codec.format))).map
    (fun raw => ⟨raw.1, raw.2.1, raw.2.2.1, raw.2.2.2⟩)
    (fun rng => (rng.s0, (rng.s1, (rng.s2, rng.s3))))

def xoshiroRawFormat_boundedExact : xoshiroRawFormat.BoundedExact :=
  let u64b := Checkpoint.Format.ofCodecBounded Checkpoint.u64Codec_boundedCanonical
  Checkpoint.Format.map_boundedExact
    (Checkpoint.Format.pair_boundedExact (u64b.named 1)
      (Checkpoint.Format.pair_boundedExact (u64b.named 2)
        (Checkpoint.Format.pair_boundedExact (u64b.named 3) (u64b.named 4))))
    (fun rng => by cases rng; rfl)
    (fun raw => by rcases raw with ⟨_, _, _, _⟩; rfl)
    0x5232584f53483031

@[expose] def maturityFormat : Checkpoint.Format (Fin r2a2CapMaturityCap) :=
  Checkpoint.Format.fin 2 r2a2CapMaturityCap

def maturityFormat_boundedExact : maturityFormat.BoundedExact :=
  Checkpoint.Format.fin_boundedExact 2 r2a2CapMaturityCap (by decide)

@[expose, noinline] def r2a2CapMetaFormat :
    Checkpoint.Format (Acorn.Rng.Xoshiro256 × (Fin r2a2CapMaturityCap × Binary32)) :=
  xoshiroRawFormat.pair (maturityFormat.pair b32Format)

def r2a2CapMetaFormat_boundedExact : r2a2CapMetaFormat.BoundedExact :=
  Checkpoint.Format.pair_boundedExact (xoshiroRawFormat_boundedExact.named 1)
    (Checkpoint.Format.pair_boundedExact (maturityFormat_boundedExact.named 2)
      (b32Format_boundedExact.named 3))

@[expose, noinline] def sparseSnapshotFormat : Checkpoint.Format SparseSnapshot :=
  let v512 := b32Format.vector r2a2CapSparseCount
  let v64 := b32Format.vector r2a2CapBankSize
  (v512.pair (v64.pair (v512.pair v64))).map
    (fun raw => ⟨raw.1, raw.2.1, raw.2.2.1, raw.2.2.2⟩)
    (fun sp => (sp.valW, (sp.valB, (sp.gateW, sp.gateB))))

def sparseSnapshotFormat_boundedExact : sparseSnapshotFormat.BoundedExact :=
  let v512 := Checkpoint.Format.vector_boundedExact b32Format_boundedExact r2a2CapSparseCount
  let v64 := Checkpoint.Format.vector_boundedExact b32Format_boundedExact r2a2CapBankSize
  Checkpoint.Format.map_boundedExact
    (Checkpoint.Format.pair_boundedExact (v512.named 1)
      (Checkpoint.Format.pair_boundedExact (v64.named 2)
        (Checkpoint.Format.pair_boundedExact (v512.named 3) (v64.named 4))))
    (fun sp => by cases sp; rfl)
    (fun raw => by rcases raw with ⟨_, _, _, _⟩; rfl)
    0x5232535041525345

abbrev ReadoutTriple (n : Nat) := Vector Binary32 n × (Vector Binary32 n × Vector Binary32 n)

@[expose, noinline] def readoutTripleFormat (n : Nat) : Checkpoint.Format (ReadoutTriple n) :=
  let vn := b32Format.vector n
  vn.pair (vn.pair vn)

def readoutTripleFormat_boundedExact (n : Nat) : (readoutTripleFormat n).BoundedExact :=
  let vn := Checkpoint.Format.vector_boundedExact b32Format_boundedExact n
  Checkpoint.Format.pair_boundedExact (vn.named 1)
    (Checkpoint.Format.pair_boundedExact (vn.named 2) (vn.named 3))

@[expose, noinline] def readoutSnapshotFormat (actCount : Nat) :
    Checkpoint.Format (ReadoutSnapshot actCount) :=
  let fLin := readoutTripleFormat (actCount * r2a2CapObsDim)
  let fNl := readoutTripleFormat (actCount * r2a2CapBankSize)
  let fBias := readoutTripleFormat actCount
  (fLin.pair (fNl.pair fBias)).map
    (fun raw =>
      ⟨raw.1.1, raw.1.2.1, raw.1.2.2,
       raw.2.1.1, raw.2.1.2.1, raw.2.1.2.2,
       raw.2.2.1, raw.2.2.2.1, raw.2.2.2.2⟩)
    (fun hd =>
      ((hd.wLin, (hd.betaLin, hd.hLin)),
       ((hd.wNl, (hd.betaNl, hd.hNl)),
        (hd.wBias, (hd.betaBias, hd.hBias)))))

def readoutSnapshotFormat_boundedExact (actCount : Nat) :
    (readoutSnapshotFormat actCount).BoundedExact :=
  let fLin := readoutTripleFormat_boundedExact (actCount * r2a2CapObsDim)
  let fNl := readoutTripleFormat_boundedExact (actCount * r2a2CapBankSize)
  let fBias := readoutTripleFormat_boundedExact actCount
  Checkpoint.Format.map_boundedExact
    (Checkpoint.Format.pair_boundedExact (fLin.named 1)
      (Checkpoint.Format.pair_boundedExact (fNl.named 2) (fBias.named 3)))
    (fun hd => by cases hd; rfl)
    (fun raw => by rcases raw with ⟨⟨_, _, _⟩, ⟨_, _, _⟩, ⟨_, _, _⟩⟩; rfl)
    0x5232524541444f55

@[expose, noinline] def unitStatsSnapshotFormat : Checkpoint.Format UnitStatsSnapshot :=
  let v64 := b32Format.vector r2a2CapBankSize
  let vAge := maturityFormat.vector r2a2CapBankSize
  (v64.pair (v64.pair (v64.pair vAge))).map
    (fun raw => ⟨raw.1, raw.2.1, raw.2.2.1, raw.2.2.2⟩)
    (fun st => (st.fMean, (st.fVar, (st.rankUtil, st.unitAge))))

def unitStatsSnapshotFormat_boundedExact : unitStatsSnapshotFormat.BoundedExact :=
  let v64 := Checkpoint.Format.vector_boundedExact b32Format_boundedExact r2a2CapBankSize
  let vAge := Checkpoint.Format.vector_boundedExact maturityFormat_boundedExact r2a2CapBankSize
  Checkpoint.Format.map_boundedExact
    (Checkpoint.Format.pair_boundedExact (v64.named 1)
      (Checkpoint.Format.pair_boundedExact (v64.named 2)
        (Checkpoint.Format.pair_boundedExact (v64.named 3) (vAge.named 4))))
    (fun st => by cases st; rfl)
    (fun raw => by rcases raw with ⟨_, _, _, _⟩; rfl)
    0x5232535441545331

private theorem wire_actions_lt_pow32 (w : Acorn.Wire.WireInterface) :
    w.iface.maxActions.word.toNat ≤ 256 ^ 4 := by
  have h := w.actionsBounded
  unfold Acorn.Wire.maxWireActions at h
  omega

@[expose, noinline] def prevSnapshotFormat (w : Acorn.Wire.WireInterface) :
    Checkpoint.Format (PrevSnapshot w.iface.maxActions.word.toNat) :=
  let v64 := b32Format.vector r2a2CapBankSize
  let fAct := Checkpoint.Format.fin 4 w.iface.maxActions.word.toNat
  (v64.pair (v64.pair (v64.pair (v64.pair (fAct.pair b32Format))))).map
    (fun raw => ⟨raw.1, raw.2.1, raw.2.2.1, raw.2.2.2.1, raw.2.2.2.2.1, raw.2.2.2.2.2⟩)
    (fun pr => (pr.obs, (pr.feats, (pr.pPre, (pr.qPre, (pr.action, pr.qVal))))))

def prevSnapshotFormat_boundedExact (w : Acorn.Wire.WireInterface) :
    (prevSnapshotFormat w).BoundedExact :=
  let v64 := Checkpoint.Format.vector_boundedExact b32Format_boundedExact r2a2CapBankSize
  let fAct := Checkpoint.Format.fin_boundedExact 4 w.iface.maxActions.word.toNat
    (wire_actions_lt_pow32 w)
  Checkpoint.Format.map_boundedExact
    (Checkpoint.Format.pair_boundedExact (v64.named 1)
      (Checkpoint.Format.pair_boundedExact (v64.named 2)
        (Checkpoint.Format.pair_boundedExact (v64.named 3)
          (Checkpoint.Format.pair_boundedExact (v64.named 4)
            (Checkpoint.Format.pair_boundedExact (fAct.named 5)
              (b32Format_boundedExact.named 6))))))
    (fun pr => by cases pr; rfl)
    (fun raw => by rcases raw with ⟨_, _, _, _, _, _⟩; rfl)
    0x5232505245565243

@[expose, noinline] def r2a2CapWeightsFormat (actCount : Nat) :
    Checkpoint.Format (SparseSnapshot × ReadoutSnapshot actCount) :=
  sparseSnapshotFormat.pair (readoutSnapshotFormat actCount)

def r2a2CapWeightsFormat_boundedExact (actCount : Nat) :
    (r2a2CapWeightsFormat actCount).BoundedExact :=
  Checkpoint.Format.pair_boundedExact (sparseSnapshotFormat_boundedExact.named 1)
    ((readoutSnapshotFormat_boundedExact actCount).named 2)

@[expose, noinline] def r2a2CapTailFormat (w : Acorn.Wire.WireInterface) :
    Checkpoint.Format (UnitStatsSnapshot × Option (PrevSnapshot w.iface.maxActions.word.toNat)) :=
  unitStatsSnapshotFormat.pair (prevSnapshotFormat w).option

def r2a2CapTailFormat_boundedExact (w : Acorn.Wire.WireInterface) :
    (r2a2CapTailFormat w).BoundedExact :=
  Checkpoint.Format.pair_boundedExact (unitStatsSnapshotFormat_boundedExact.named 1)
    ((Checkpoint.Format.option_boundedExact (prevSnapshotFormat_boundedExact w)).named 2)

@[expose, noinline] def r2a2CapStateFormat (w : Acorn.Wire.WireInterface) :
    Checkpoint.Format (R2A2CapSnapshot w) :=
  (r2a2CapMetaFormat.pair
    ((r2a2CapWeightsFormat w.iface.maxActions.word.toNat).pair (r2a2CapTailFormat w))).map
    (fun raw => ⟨raw.1.1, raw.1.2.1, raw.1.2.2, raw.2.1.1, raw.2.1.2, raw.2.2.1, raw.2.2.2⟩)
    (fun snap => ((snap.rng, (snap.stepCount, snap.gtAccrual)),
      ((snap.sparse, snap.head), (snap.stats, snap.prev))))

def r2a2CapStateFormat_boundedExact (w : Acorn.Wire.WireInterface) :
    (r2a2CapStateFormat w).BoundedExact :=
  Checkpoint.Format.map_boundedExact
    (Checkpoint.Format.pair_boundedExact (r2a2CapMetaFormat_boundedExact.named 1)
      (Checkpoint.Format.pair_boundedExact
        ((r2a2CapWeightsFormat_boundedExact w.iface.maxActions.word.toNat).named 2)
        ((r2a2CapTailFormat_boundedExact w).named 3)))
    (fun snap => by cases snap; rfl)
    (fun raw => by rcases raw with ⟨⟨_, _, _⟩, ⟨_, _⟩, ⟨_, _⟩⟩; rfl)
    0x5232535441544531

@[expose] def r2a2CapMaxPayloadBytes (actCount : Nat) : Nat :=
  6575 + 1548 * actCount

theorem r2a2CapStateFormat_maxBytes_eq (w : Acorn.Wire.WireInterface) :
    (r2a2CapStateFormat_boundedExact w).bounds.maxBytes =
      r2a2CapMaxPayloadBytes w.iface.maxActions.word.toNat := by
  simp only [r2a2CapStateFormat_boundedExact, r2a2CapMetaFormat_boundedExact,
    r2a2CapWeightsFormat_boundedExact, r2a2CapTailFormat_boundedExact,
    xoshiroRawFormat_boundedExact, maturityFormat_boundedExact, b32Format_boundedExact,
    sparseSnapshotFormat_boundedExact, readoutSnapshotFormat_boundedExact,
    readoutTripleFormat_boundedExact, unitStatsSnapshotFormat_boundedExact,
    prevSnapshotFormat_boundedExact, Checkpoint.Format.BoundedExact.named,
    Checkpoint.Format.map_boundedExact, Checkpoint.Format.pair_boundedExact,
    Checkpoint.Format.vector_boundedExact, Checkpoint.Format.option_boundedExact,
    Checkpoint.Format.fin_boundedExact, Checkpoint.Format.ofCodecBounded,
    Checkpoint.binary32Codec_boundedCanonical, Checkpoint.u64Codec_boundedCanonical,
    Checkpoint.CodecResourceBounds.wrap, Checkpoint.CodecResourceBounds.pair,
    Checkpoint.CodecResourceBounds.repeatCount, Checkpoint.CodecResourceBounds.taggedOption,
    Checkpoint.CodecResourceBounds.fixedBytes,
    r2a2CapObsDim, r2a2CapBankSize, r2a2CapSparseCount, r2a2CapMaxPayloadBytes]
  omega

theorem r2a2CapMaxPayloadBytes_lt_pow32 (w : Acorn.Wire.WireInterface) :
    r2a2CapMaxPayloadBytes w.iface.maxActions.word.toNat < 2 ^ 32 := by
  have h := w.actionsBounded
  unfold Acorn.Wire.maxWireActions at h
  unfold r2a2CapMaxPayloadBytes
  omega

@[expose] def xoshiroRawLayout : Checkpoint.WireLayout → Prop :=
  Checkpoint.WireLayout.exact
    (.iso 0x5232584f53483031
      (.pair (.field 1 .u64)
        (.pair (.field 2 .u64) (.pair (.field 3 .u64) (.field 4 .u64)))))

@[expose] def r2a2CapMetaLayout : Checkpoint.WireLayout → Prop :=
  Checkpoint.WireLayout.map2 .pair
    (Checkpoint.WireLayout.map1 (.field 1) xoshiroRawLayout)
    (Checkpoint.WireLayout.map2 .pair
      (Checkpoint.WireLayout.map1 (.field 2) (Checkpoint.WireLayout.exact (.fin 2)))
      (Checkpoint.WireLayout.map1 (.field 3) (Checkpoint.WireLayout.exact .binary32)))

@[expose] def sparseSnapshotLayout : Checkpoint.WireLayout → Prop :=
  let v := Checkpoint.WireLayout.vector .binary32
  Checkpoint.WireLayout.exact
    (.iso 0x5232535041525345
      (.pair (.field 1 v) (.pair (.field 2 v) (.pair (.field 3 v) (.field 4 v)))))

@[expose] def readoutTripleLayout : Checkpoint.WireLayout → Prop :=
  let v := Checkpoint.WireLayout.vector .binary32
  Checkpoint.WireLayout.exact
    (.pair (.field 1 v) (.pair (.field 2 v) (.field 3 v)))

@[expose] def readoutSnapshotLayout : Checkpoint.WireLayout → Prop :=
  Checkpoint.WireLayout.map1 (.iso 0x5232524541444f55)
    (Checkpoint.WireLayout.map2 .pair
      (Checkpoint.WireLayout.map1 (.field 1) readoutTripleLayout)
      (Checkpoint.WireLayout.map2 .pair
        (Checkpoint.WireLayout.map1 (.field 2) readoutTripleLayout)
        (Checkpoint.WireLayout.map1 (.field 3) readoutTripleLayout)))

@[expose] def unitStatsSnapshotLayout : Checkpoint.WireLayout → Prop :=
  let v := Checkpoint.WireLayout.exact (.vector .binary32)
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
  let v := Checkpoint.WireLayout.exact (.vector .binary32)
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
              (Checkpoint.WireLayout.map1 (.field 6) (Checkpoint.WireLayout.exact .binary32)))))))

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
    xoshiroRawLayout, sparseSnapshotLayout, readoutSnapshotLayout, readoutTripleLayout,
    unitStatsSnapshotLayout, prevSnapshotLayout,
    r2a2CapStateFormat_boundedExact, r2a2CapMetaFormat_boundedExact,
    r2a2CapWeightsFormat_boundedExact, r2a2CapTailFormat_boundedExact,
    xoshiroRawFormat_boundedExact, maturityFormat_boundedExact, b32Format_boundedExact,
    sparseSnapshotFormat_boundedExact, readoutSnapshotFormat_boundedExact,
    readoutTripleFormat_boundedExact, unitStatsSnapshotFormat_boundedExact,
    prevSnapshotFormat_boundedExact,
    Checkpoint.Format.BoundedExact.named, Checkpoint.Format.map_boundedExact,
    Checkpoint.Format.pair_boundedExact, Checkpoint.Format.vector_boundedExact,
    Checkpoint.Format.option_boundedExact, Checkpoint.Format.fin_boundedExact,
    Checkpoint.Format.ofCodecBounded, Checkpoint.binary32Codec_boundedCanonical,
    Checkpoint.u64Codec_boundedCanonical, Checkpoint.WireLayout.map1_exact,
    Checkpoint.WireLayout.map2_exact]

theorem xoshiroRawLayout_specHash :
    Checkpoint.WireLayout.SpecHash xoshiroRawLayout 0xf92c75c40fc70d2b := by
  unfold xoshiroRawLayout
  exact .of_exact (by decide)

theorem r2a2CapMetaLayout_specHash :
    Checkpoint.WireLayout.SpecHash r2a2CapMetaLayout 0x318b28c3460a13a2 := by
  have hFin2 := Checkpoint.WireLayout.SpecHash.of_exact (l := .fin 2) rfl
  have hB32 := Checkpoint.WireLayout.SpecHash.of_exact (l := .binary32) rfl
  unfold r2a2CapMetaLayout
  exact Checkpoint.WireLayout.SpecHash.of_eq
    ((xoshiroRawLayout_specHash.map1_field 1).map2_pair
      ((hFin2.map1_field 2).map2_pair (hB32.map1_field 3))) (by decide)

theorem sparseSnapshotLayout_specHash :
    Checkpoint.WireLayout.SpecHash sparseSnapshotLayout 0x384a5da2452e2d05 := by
  unfold sparseSnapshotLayout
  exact .of_exact (by decide)

theorem readoutTripleLayout_specHash :
    Checkpoint.WireLayout.SpecHash readoutTripleLayout 0x6a4583f742896159 := by
  unfold readoutTripleLayout
  exact .of_exact (by decide)

theorem readoutSnapshotLayout_specHash :
    Checkpoint.WireLayout.SpecHash readoutSnapshotLayout 0x4c1b1fa5c2cacc46 := by
  unfold readoutSnapshotLayout
  exact Checkpoint.WireLayout.SpecHash.of_eq
    ((((readoutTripleLayout_specHash.map1_field 1).map2_pair
      ((readoutTripleLayout_specHash.map1_field 2).map2_pair
        (readoutTripleLayout_specHash.map1_field 3))).map1_iso 0x5232524541444f55)) (by decide)

theorem unitStatsSnapshotLayout_specHash :
    Checkpoint.WireLayout.SpecHash unitStatsSnapshotLayout 0x4852b6e14e1f98ef := by
  have hV : Checkpoint.WireLayout.SpecHash (Checkpoint.WireLayout.exact (.vector .binary32))
      0x43b4ac3a6b33be87 := .of_exact (by decide)
  have hVa : Checkpoint.WireLayout.SpecHash (Checkpoint.WireLayout.exact (.vector (.fin 2)))
      0xc6d08767667f8f6c := .of_exact (by decide)
  unfold unitStatsSnapshotLayout
  exact Checkpoint.WireLayout.SpecHash.of_eq
    ((((hV.map1_field 1).map2_pair
      ((hV.map1_field 2).map2_pair
        ((hV.map1_field 3).map2_pair (hVa.map1_field 4)))).map1_iso 0x5232535441545331))
    (by decide)

theorem prevSnapshotLayout_specHash :
    Checkpoint.WireLayout.SpecHash prevSnapshotLayout 0xd738a8d29e89edfc := by
  have hV : Checkpoint.WireLayout.SpecHash (Checkpoint.WireLayout.exact (.vector .binary32))
      0x43b4ac3a6b33be87 := .of_exact (by decide)
  have hF4 : Checkpoint.WireLayout.SpecHash (Checkpoint.WireLayout.exact (.fin 4))
      0xa15dd1830ee0d40e := .of_exact (by decide)
  have hB32 : Checkpoint.WireLayout.SpecHash (Checkpoint.WireLayout.exact .binary32)
      0x63cbe1e459320dd7 := .of_exact (by decide)
  unfold prevSnapshotLayout
  exact Checkpoint.WireLayout.SpecHash.of_eq
    ((((hV.map1_field 1).map2_pair
      ((hV.map1_field 2).map2_pair
        ((hV.map1_field 3).map2_pair
          ((hV.map1_field 4).map2_pair
            ((hF4.map1_field 5).map2_pair (hB32.map1_field 6)))))).map1_iso 0x5232505245565243))
    (by decide)

theorem r2a2CapWeightsLayout_specHash :
    Checkpoint.WireLayout.SpecHash r2a2CapWeightsLayout 0x3f6a61b2cf590794 := by
  unfold r2a2CapWeightsLayout
  exact Checkpoint.WireLayout.SpecHash.of_eq
    ((sparseSnapshotLayout_specHash.map1_field 1).map2_pair
      (readoutSnapshotLayout_specHash.map1_field 2)) (by decide)

theorem r2a2CapTailLayout_specHash :
    Checkpoint.WireLayout.SpecHash r2a2CapTailLayout 0x73889799bd7631ea := by
  unfold r2a2CapTailLayout
  exact Checkpoint.WireLayout.SpecHash.of_eq
    ((unitStatsSnapshotLayout_specHash.map1_field 1).map2_pair
      (prevSnapshotLayout_specHash.map1_option.map1_field 2)) (by decide)

theorem r2a2CapStateLayout_specHash :
    Checkpoint.WireLayout.SpecHash r2a2CapStateLayout 0xfbef8927028562a3 := by
  unfold r2a2CapStateLayout
  exact Checkpoint.WireLayout.SpecHash.of_eq
    ((((r2a2CapMetaLayout_specHash.map1_field 1).map2_pair
      ((r2a2CapWeightsLayout_specHash.map1_field 2).map2_pair
        (r2a2CapTailLayout_specHash.map1_field 3))).map1_iso 0x5232535441544531)) (by decide)

@[expose] def r2a2CapFamilyId : UInt64 := 0x5232413243415031

@[expose] def r2a2CapEnvelopeVersion : UInt32 := 1

@[expose] def r2a2CapSchemaTag : UInt64 := 0x596cd4734f2a969b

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
    r2a2CapMaxEnvelopeBytes w = 6599 + 1548 * w.iface.maxActions.word.toNat := by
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
      256 + 4 * (64 * 16 + 2 * 64 +
        w.iface.maxActions.word.toNat * (3 * 64 + 3 * 64 + 3) + 64 + 8 * 64) < 2 ^ 64 := by
    omega
  change 6599 + 1548 * w.iface.maxActions.word.toNat ≤
    (UInt64.ofNat (256 + 4 * (64 * 16 + 2 * 64 +
      w.iface.maxActions.word.toNat * (3 * 64 + 3 * 64 + 3) + 64 + 8 * 64))).toNat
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
      curPrev.hash = 0xd738a8d29e89edfc ∧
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
