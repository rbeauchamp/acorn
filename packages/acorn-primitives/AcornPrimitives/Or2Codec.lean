module

public import AcornPrimitives.Or2Alloc
public import AcornPrimitives.R2A2CapCodec

public section

namespace Acorn.Or2

open Acorn.R2A2Cap

structure Finite64 where
  value : Binary64
  finite : value.Finite
  deriving DecidableEq

@[expose] def Finite64.admit (raw : Binary64) : Option Finite64 :=
  if h : raw.Finite then some ⟨raw, h⟩ else none

theorem Finite64.admit_self (stored : Finite64) :
    Finite64.admit stored.value = some stored := by
  simp only [Finite64.admit, dite_eq_left stored.finite]

theorem Finite64.admit_exact (raw : Binary64) (stored : Finite64)
    (h : Finite64.admit raw = some stored) : stored.value = raw ∧ raw.Finite := by
  unfold Finite64.admit at h
  split at h
  · rename_i hFin
    cases h
    exact ⟨rfl, hFin⟩
  · contradiction

@[expose, noinline] def finite64Format : Checkpoint.Format Finite64 :=
  Checkpoint.u64Codec.format.filterMap (fun bits => Finite64.admit ⟨bits⟩) (fun f => f.value.bits)

def finite64Format_boundedExact : finite64Format.BoundedExact :=
  Checkpoint.Format.filterMap_boundedExact
    (Checkpoint.Format.ofCodecBounded Checkpoint.u64Codec_boundedCanonical)
    (fun stored => Finite64.admit_self stored)
    (fun bits stored h => congrArg Binary64.bits (Finite64.admit_exact ⟨bits⟩ stored h).1)
    0x4f523246494e3634

theorem finite64Format_maxBytes : finite64Format_boundedExact.bounds.maxBytes = 8 := by
  rfl

@[expose] def finite64WireLayout : Checkpoint.WireLayout :=
  .refine 0x4f523246494e3634 .u64

@[expose] def finite64Layout : Checkpoint.WireLayout → Prop :=
  Checkpoint.WireLayout.exact finite64WireLayout

theorem finite64Format_layout_eq : finite64Format_boundedExact.layout = finite64Layout := by
  simp only [finite64Layout, finite64WireLayout, finite64Format_boundedExact,
    Checkpoint.Format.filterMap_boundedExact, Checkpoint.Format.ofCodecBounded,
    Checkpoint.u64Codec_boundedCanonical, Checkpoint.WireLayout.map1_exact]

theorem finite64Layout_specHash :
    Checkpoint.WireLayout.SpecHash finite64Layout 0x1ab22658be7e0b8b := by
  unfold finite64Layout finite64WireLayout
  exact .of_exact (by decide)

structure NonnegFinite64 where
  value : Binary64
  nonneg : Nonneg64 value
  deriving DecidableEq

@[expose] def NonnegFinite64.admit (raw : Binary64) : Option NonnegFinite64 :=
  if h : raw.bits < (0x7ff0000000000000 : UInt64) then some ⟨raw, h⟩ else none

theorem NonnegFinite64.admit_self (stored : NonnegFinite64) :
    NonnegFinite64.admit stored.value = some stored := by
  have h : stored.value.bits < (0x7ff0000000000000 : UInt64) := stored.nonneg
  unfold NonnegFinite64.admit
  simp only [h, ↓reduceDIte]

theorem NonnegFinite64.admit_exact (raw : Binary64) (stored : NonnegFinite64)
    (h : NonnegFinite64.admit raw = some stored) : stored.value = raw ∧ Nonneg64 raw := by
  unfold NonnegFinite64.admit at h
  split at h
  · rename_i hNn
    cases h
    exact ⟨rfl, hNn⟩
  · contradiction

@[expose, noinline] def nonnegFinite64Format : Checkpoint.Format NonnegFinite64 :=
  Checkpoint.u64Codec.format.filterMap
    (fun bits => NonnegFinite64.admit ⟨bits⟩) (fun f => f.value.bits)

def nonnegFinite64Format_boundedExact : nonnegFinite64Format.BoundedExact :=
  Checkpoint.Format.filterMap_boundedExact
    (Checkpoint.Format.ofCodecBounded Checkpoint.u64Codec_boundedCanonical)
    (fun stored => NonnegFinite64.admit_self stored)
    (fun bits stored h => congrArg Binary64.bits (NonnegFinite64.admit_exact ⟨bits⟩ stored h).1)
    0x4f52324e4e463634

theorem nonnegFinite64Format_maxBytes : nonnegFinite64Format_boundedExact.bounds.maxBytes = 8 := by
  rfl

@[expose] def nonnegFinite64WireLayout : Checkpoint.WireLayout :=
  .refine 0x4f52324e4e463634 .u64

@[expose] def nonnegFinite64Layout : Checkpoint.WireLayout → Prop :=
  Checkpoint.WireLayout.exact nonnegFinite64WireLayout

theorem nonnegFinite64Format_layout_eq :
    nonnegFinite64Format_boundedExact.layout = nonnegFinite64Layout := by
  simp only [nonnegFinite64Layout, nonnegFinite64WireLayout, nonnegFinite64Format_boundedExact,
    Checkpoint.Format.filterMap_boundedExact, Checkpoint.Format.ofCodecBounded,
    Checkpoint.u64Codec_boundedCanonical, Checkpoint.WireLayout.map1_exact]

theorem nonnegFinite64Layout_specHash :
    Checkpoint.WireLayout.SpecHash nonnegFinite64Layout 0x28873e5cbaddb3e8 := by
  unfold nonnegFinite64Layout nonnegFinite64WireLayout
  exact .of_exact (by decide)

abbrev Or2BaseSnap (actCount scalCount : Nat) :=
  UInt64 × (NonnegFinite64 × (Bool ×
    (Vector Acorn.DiagonalRtu.Finite32 actCount ×
      Vector Acorn.DiagonalRtu.Finite32 (actCount * scalCount))))

abbrev Or2ZStatsSnap :=
  Finite64 × (NonnegFinite64 × (NonnegFinite64 × (NonnegFinite64 × Finite64)))

abbrev Or2ChanInfoSnap :=
  (UInt64 × (UInt32 × (UInt64 × UInt64))) × (Or2ZStatsSnap × (Bool × Bool))

abbrev Or2ChanBankDirSnap :=
  (Vector Or2ChanInfoSnap cMax × Vector UInt16 chMapSize) ×
    (UInt16 × { xs : List UInt16 // xs.length ≤ kSingMax })

abbrev Or2ChanBankCellSnap (scalCount : Nat) :=
  (Vector UInt32 chPredCells × Vector UInt32 chPredCells) ×
    (Vector UInt64 chPredCells ×
      (Vector Acorn.DiagonalRtu.Finite32 chPredCells ×
        Vector Acorn.DiagonalRtu.Finite32 (chPredCells * scalCount)))

abbrev Or2ChanBankSnap (scalCount : Nat) :=
  Or2ChanBankDirSnap × Or2ChanBankCellSnap scalCount

abbrev Or2PairSlotSnap :=
  ((UInt16 × UInt16) × (UInt32 × (UInt32 × UInt64))) × (Or2ZStatsSnap × (Bool × Bool))

abbrev Or2PairBankHdrSnap :=
  (Vector Or2PairSlotSnap pPair × (UInt64 × UInt64)) ×
    { xs : List UInt16 // xs.length ≤ kPairMax }

abbrev Or2PairBankCellSnap :=
  (Vector UInt32 pairPredCells × Vector UInt32 pairPredCells) ×
    (Vector UInt64 pairPredCells × Vector Acorn.DiagonalRtu.Finite32 pairPredCells)

abbrev Or2PairBankSnap :=
  Or2PairBankHdrSnap × Or2PairBankCellSnap

abbrev Or2AllocMetaSnap (allocCap : Nat) :=
  (Vector UInt64 allocCap × Vector Bool allocCap) × (Vector UInt64 allocCap × UInt64)

abbrev Or2AllocWeightSnap (wTotal : Nat) :=
  (Vector Acorn.DiagonalRtu.Finite32 wTotal × Vector (Bounded32 or2BetaLinRange) wTotal) ×
    (Vector Acorn.DiagonalRtu.Finite32 wTotal × Vector NonnegFinite32 wTotal)

abbrev Or2AllocTableSnap (allocCap actCount basisDim : Nat) :=
  Or2AllocMetaSnap allocCap × Or2AllocWeightSnap (allocCap * actCount * basisDim)

abbrev Or2ActiveFeatSnap :=
  UInt64 × (UInt32 × (UInt16 × Acorn.DiagonalRtu.Finite32))

abbrev Or2PrevTokSnap :=
  UInt16 × UInt64

abbrev Or2PrevCacheSnap (maxTokens scalCount : Nat) :=
  { xs : List Or2ActiveFeatSnap // xs.length ≤ maxActiveFeatsFor scalCount } ×
    ({ xs : List Or2PrevTokSnap // xs.length ≤ maxTokens } ×
      Vector Acorn.DiagonalRtu.Finite32 scalCount)

abbrev Or2RawSnap (w : Acorn.Wire.WireInterface) :=
  (Or2BaseSnap w.iface.maxActions.word.toNat (scalCountFor w) ×
      Or2ChanBankSnap (scalCountFor w)) ×
    (Or2PairBankSnap ×
      (Or2AllocTableSnap (allocCapFor w.iface.maxActions.word.toNat)
          w.iface.maxActions.word.toNat (basisDimFor w) ×
        Or2PrevCacheSnap w.iface.maxTokens (scalCountFor w)))

@[expose, noinline] def or2ZStatsFormat : Checkpoint.Format Or2ZStatsSnap :=
  finite64Format.pair
    (nonnegFinite64Format.pair
      (nonnegFinite64Format.pair (nonnegFinite64Format.pair finite64Format)))

@[expose, noinline] def or2BaseSnapFormat (actCount scalCount : Nat) :
    Checkpoint.Format (Or2BaseSnap actCount scalCount) :=
  Checkpoint.u64Codec.format.pair
    (nonnegFinite64Format.pair
      (Checkpoint.Format.bool.pair
        ((Acorn.DiagonalRtu.finite32Format.vector actCount).pair
          (Acorn.DiagonalRtu.finite32Format.vector (actCount * scalCount)))))

@[expose, noinline] def or2ChanInfoSnapFormat : Checkpoint.Format Or2ChanInfoSnap :=
  (Checkpoint.u64Codec.format.pair
    (Checkpoint.u32Codec.format.pair
      (Checkpoint.u64Codec.format.pair Checkpoint.u64Codec.format))).pair
    (or2ZStatsFormat.pair (Checkpoint.Format.bool.pair Checkpoint.Format.bool))

@[expose, noinline] def or2ChanBankDirFormat : Checkpoint.Format Or2ChanBankDirSnap :=
  ((or2ChanInfoSnapFormat.vector cMax).pair (Checkpoint.u16Codec.format.vector chMapSize)).pair
    (Checkpoint.u16Codec.format.pair (Checkpoint.u16Codec.format.boundedList kSingMax))

@[expose, noinline] def or2ChanBankCellFormat (scalCount : Nat) :
    Checkpoint.Format (Or2ChanBankCellSnap scalCount) :=
  ((Checkpoint.u32Codec.format.vector chPredCells).pair
    (Checkpoint.u32Codec.format.vector chPredCells)).pair
    ((Checkpoint.u64Codec.format.vector chPredCells).pair
      ((Acorn.DiagonalRtu.finite32Format.vector chPredCells).pair
        (Acorn.DiagonalRtu.finite32Format.vector (chPredCells * scalCount))))

@[expose, noinline] def or2ChanBankSnapFormat (scalCount : Nat) :
    Checkpoint.Format (Or2ChanBankSnap scalCount) :=
  or2ChanBankDirFormat.pair (or2ChanBankCellFormat scalCount)

@[expose, noinline] def or2PairSlotSnapFormat : Checkpoint.Format Or2PairSlotSnap :=
  ((Checkpoint.u16Codec.format.pair Checkpoint.u16Codec.format).pair
    (Checkpoint.u32Codec.format.pair
      (Checkpoint.u32Codec.format.pair Checkpoint.u64Codec.format))).pair
    (or2ZStatsFormat.pair (Checkpoint.Format.bool.pair Checkpoint.Format.bool))

@[expose, noinline] def or2PairBankHdrFormat : Checkpoint.Format Or2PairBankHdrSnap :=
  ((or2PairSlotSnapFormat.vector pPair).pair
    (Checkpoint.u64Codec.format.pair Checkpoint.u64Codec.format)).pair
    (Checkpoint.u16Codec.format.boundedList kPairMax)

@[expose, noinline] def or2PairBankCellFormat : Checkpoint.Format Or2PairBankCellSnap :=
  ((Checkpoint.u32Codec.format.vector pairPredCells).pair
    (Checkpoint.u32Codec.format.vector pairPredCells)).pair
    ((Checkpoint.u64Codec.format.vector pairPredCells).pair
      (Acorn.DiagonalRtu.finite32Format.vector pairPredCells))

@[expose, noinline] def or2PairBankSnapFormat : Checkpoint.Format Or2PairBankSnap :=
  or2PairBankHdrFormat.pair or2PairBankCellFormat

@[expose, noinline] def or2AllocMetaFormat (allocCap : Nat) :
    Checkpoint.Format (Or2AllocMetaSnap allocCap) :=
  ((Checkpoint.u64Codec.format.vector allocCap).pair (Checkpoint.Format.bool.vector allocCap)).pair
    ((Checkpoint.u64Codec.format.vector allocCap).pair Checkpoint.u64Codec.format)

@[expose, noinline] def or2AllocWeightFormat (wTotal : Nat) :
    Checkpoint.Format (Or2AllocWeightSnap wTotal) :=
  ((Acorn.DiagonalRtu.finite32Format.vector wTotal).pair
    ((Acorn.CompactTrunk.bounded32Format or2BetaLinRange).vector wTotal)).pair
    ((Acorn.DiagonalRtu.finite32Format.vector wTotal).pair
      (nonnegFinite32Format.vector wTotal))

@[expose, noinline] def or2AllocTableSnapFormat (allocCap actCount basisDim : Nat) :
    Checkpoint.Format (Or2AllocTableSnap allocCap actCount basisDim) :=
  (or2AllocMetaFormat allocCap).pair (or2AllocWeightFormat (allocCap * actCount * basisDim))

@[expose, noinline] def or2ActiveFeatSnapFormat : Checkpoint.Format Or2ActiveFeatSnap :=
  Checkpoint.u64Codec.format.pair
    (Checkpoint.u32Codec.format.pair
      (Checkpoint.u16Codec.format.pair Acorn.DiagonalRtu.finite32Format))

@[expose, noinline] def or2PrevTokSnapFormat : Checkpoint.Format Or2PrevTokSnap :=
  Checkpoint.u16Codec.format.pair Checkpoint.u64Codec.format

@[expose, noinline] def or2PrevCacheSnapFormat (maxTokens scalCount : Nat) :
    Checkpoint.Format (Or2PrevCacheSnap maxTokens scalCount) :=
  (or2ActiveFeatSnapFormat.boundedList (maxActiveFeatsFor scalCount)).pair
    ((or2PrevTokSnapFormat.boundedList maxTokens).pair
      (Acorn.DiagonalRtu.finite32Format.vector scalCount))

@[expose, noinline] def or2RawSnapFormat (w : Acorn.Wire.WireInterface) :
    Checkpoint.Format (Or2RawSnap w) :=
  let actCount := w.iface.maxActions.word.toNat
  let scalCount := scalCountFor w
  let allocCap := allocCapFor actCount
  let basisDim := basisDimFor w
  ((or2BaseSnapFormat actCount scalCount).pair (or2ChanBankSnapFormat scalCount)).pair
    (or2PairBankSnapFormat.pair
      ((or2AllocTableSnapFormat allocCap actCount basisDim).pair
        (or2PrevCacheSnapFormat w.iface.maxTokens scalCount)))

@[expose] def checkArrayAllRec {α : Type} (arr : Array α) (p : α → Bool) : Nat → Nat → Bool
  | 0, _ => true
  | rem + 1, i =>
    if h : i < arr.size then
      if p arr[i] then checkArrayAllRec arr p rem (i + 1) else false
    else true

@[expose, noinline] def checkArrayAll {α : Type} (arr : Array α) (p : α → Bool) : Bool :=
  checkArrayAllRec arr p arr.size 0

private theorem checkArrayAllRec_iff {α : Type} (arr : Array α) (p : α → Bool) :
    ∀ (rem i : Nat), i + rem = arr.size →
      (checkArrayAllRec arr p rem i = true ↔
        ∀ j, i ≤ j → (hj : j < arr.size) → p arr[j] = true)
  | 0, i, hEq => by
    unfold checkArrayAllRec
    constructor
    · intro _ j hGe hLt; omega
    · intro _; rfl
  | rem + 1, i, hEq => by
    have hi : i < arr.size := by omega
    unfold checkArrayAllRec
    simp only [hi, ↓reduceDIte]
    cases hpi : p arr[i] with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, false_iff]
      intro hAll
      have := hAll i (Nat.le_refl _) hi
      rw [hpi] at this
      cases this
    | true =>
      simp only [↓reduceIte]
      rw [checkArrayAllRec_iff arr p rem (i + 1) (by omega)]
      constructor
      · intro hRest j hGe hLt
        by_cases hEqJ : j = i
        · subst hEqJ; exact hpi
        · exact hRest j (by omega) hLt
      · intro hAll j hGe hLt
        exact hAll j (by omega) hLt

theorem checkArrayAll_iff {α : Type} (arr : Array α) (p : α → Bool) :
    checkArrayAll arr p = true ↔ Or2ArrayAll (fun x => p x = true) arr := by
  unfold checkArrayAll Or2ArrayAll
  rw [checkArrayAllRec_iff arr p arr.size 0 (Nat.zero_add _)]
  constructor
  · intro h i hi; exact h i (Nat.zero_le _) hi
  · intro h i _ hi; exact h i hi

@[expose, noinline] def vecMapToArray {α β : Type} (f : α → β) {n : Nat} (v : Vector α n) :
    Array β :=
  v.toArray.map f

@[expose, noinline] def zStatsToSnap (m s2 s1 w2 z : Binary64)
    (hm : m.Finite) (hs2 : Nonneg64 s2) (hs1 : Nonneg64 s1) (hw2 : Nonneg64 w2) (hz : z.Finite) :
    Or2ZStatsSnap :=
  (⟨m, hm⟩, (⟨s2, hs2⟩, (⟨s1, hs1⟩, (⟨w2, hw2⟩, ⟨z, hz⟩))))

@[expose, noinline] def chanInfoSnapToState (s : Or2ChanInfoSnap) : Or2ChanInfo :=
  { chId := s.1.1
    gen := s.1.2.1
    lastSeen := s.1.2.2.1
    evalSeen := s.1.2.2.2
    m := s.2.1.1.value
    s2 := s.2.1.2.1.value
    s1 := s.2.1.2.2.1.value
    w2 := s.2.1.2.2.2.1.value
    z := s.2.1.2.2.2.2.value
    valid := s.2.2.1
    admitted := s.2.2.2 }

@[expose, noinline] def chanInfoToSnap (c : Or2ChanInfo) (stepIdx : UInt64)
    (hWf : Or2ChanInfo.WellFormed stepIdx c) : Or2ChanInfoSnap :=
  let zs := zStatsToSnap c.m c.s2 c.s1 c.w2 c.z
    hWf.2.2.1 hWf.2.2.2.1 hWf.2.2.2.2.1 hWf.2.2.2.2.2.1 hWf.2.2.2.2.2.2.1
  ((c.chId, (c.gen, (c.lastSeen, c.evalSeen))), (zs, (c.valid, c.admitted)))

@[expose, noinline] def pairSlotSnapToState (s : Or2PairSlotSnap) : Or2PairSlot :=
  { slotA := s.1.1.1
    slotB := s.1.1.2
    gen := s.1.2.1
    age := s.1.2.2.1
    evalSeen := s.1.2.2.2
    m := s.2.1.1.value
    s2 := s.2.1.2.1.value
    s1 := s.2.1.2.2.1.value
    w2 := s.2.1.2.2.2.1.value
    z := s.2.1.2.2.2.2.value
    active := s.2.2.1
    admitted := s.2.2.2 }

@[expose, noinline] def pairSlotToSnap (p : Or2PairSlot) (stepIdx : UInt64)
    (hWf : Or2PairSlot.WellFormed stepIdx p) : Or2PairSlotSnap :=
  let zs := zStatsToSnap p.m p.s2 p.s1 p.w2 p.z
    hWf.2.2.2.2.1 hWf.2.2.2.2.2.1 hWf.2.2.2.2.2.2.1 hWf.2.2.2.2.2.2.2.1 hWf.2.2.2.2.2.2.2.2.1
  (((p.slotA, p.slotB), (p.gen, (p.age, p.evalSeen))), (zs, (p.active, p.admitted)))

@[expose, noinline] def activeFeatSnapToState (f : Or2ActiveFeatSnap) : Or2ActiveFeat :=
  { keyHash := f.1, entry := f.2.1, basis := f.2.2.1, val := f.2.2.2.value }

@[expose, noinline] def prevTokSnapToState (t : Or2PrevTokSnap) : Or2PrevTok :=
  { slot := t.1, val := t.2 }

@[expose, noinline] def baseSnapToState {a s : Nat} (b : Or2BaseSnap a s) : Or2BaseState :=
  { stepIdx := b.1
    baseE0 := b.2.1.value
    hasBaseE0 := b.2.2.1
    baseB0 := vecMapToArray Acorn.DiagonalRtu.Finite32.value b.2.2.2.1
    baseBs := vecMapToArray Acorn.DiagonalRtu.Finite32.value b.2.2.2.2 }

@[expose, noinline] def chanSnapToState {s : Nat} (c : Or2ChanBankSnap s) : Or2ChanBank :=
  { chans := vecMapToArray chanInfoSnapToState c.1.1.1
    chMap := c.1.1.2.toArray
    nChans := c.1.2.1
    chCellTag := c.2.1.1.toArray
    chCellGen := c.2.1.2.toArray
    chCellLru := c.2.2.1.toArray
    chCellMu0 := vecMapToArray Acorn.DiagonalRtu.Finite32.value c.2.2.2.1
    chCellMus := vecMapToArray Acorn.DiagonalRtu.Finite32.value c.2.2.2.2
    admittedChans := c.1.2.2.val.toArray }

@[expose, noinline] def pairSnapToState (p : Or2PairBankSnap) : Or2PairBank :=
  { pairs := vecMapToArray pairSlotSnapToState p.1.1.1
    prCellTag := p.2.1.1.toArray
    prCellGen := p.2.1.2.toArray
    prCellLru := p.2.2.1.toArray
    prCellMu := vecMapToArray Acorn.DiagonalRtu.Finite32.value p.2.2.2
    pairCursor := p.1.1.2.1
    pairSeed := p.1.1.2.2
    admittedPairs := p.1.2.val.toArray }

@[expose, noinline] def allocSnapToState {cap a b : Nat} (al : Or2AllocTableSnap cap a b) :
    Or2AllocTable :=
  { allocKey := al.1.1.1.toArray
    allocOcc := al.1.1.2.toArray
    allocLru := al.1.2.1.toArray
    wAlloc := vecMapToArray Acorn.DiagonalRtu.Finite32.value al.2.1.1
    betaAlloc := vecMapToArray Bounded32.value al.2.1.2
    hAlloc := vecMapToArray Acorn.DiagonalRtu.Finite32.value al.2.2.1
    vAlloc := vecMapToArray NonnegFinite32.value al.2.2.2
    diagAllocEvictions := al.1.2.2 }

@[expose, noinline] def prevSnapToState {t s : Nat} (pr : Or2PrevCacheSnap t s) : Or2PrevCache :=
  { prevFeats := (pr.1.val.map activeFeatSnapToState).toArray
    prevToks := (pr.2.1.val.map prevTokSnapToState).toArray
    prevScal := vecMapToArray Acorn.DiagonalRtu.Finite32.value pr.2.2 }

@[expose, noinline] def or2RawSnapToState (w : Acorn.Wire.WireInterface) (raw : Or2RawSnap w) :
    Or2State :=
  { base := baseSnapToState raw.1.1
    chan := chanSnapToState raw.1.2
    pair := pairSnapToState raw.2.1
    alloc := allocSnapToState raw.2.2.1
    prev := prevSnapToState raw.2.2.2 }

@[expose, noinline] def baseStateToSnap (w : Acorn.Wire.WireInterface) (b : Or2BaseState)
    (hWf : Or2BaseWellFormed w b) :
    Or2BaseSnap w.iface.maxActions.word.toNat (scalCountFor w) :=
  let vB0 : Vector Acorn.DiagonalRtu.Finite32 w.iface.maxActions.word.toNat :=
    Vector.ofFn fun i => ⟨b.baseB0[i.val]'(hWf.baseB0Size.symm ▸ i.isLt),
      hWf.baseB0Finite i.val (hWf.baseB0Size.symm ▸ i.isLt)⟩
  let vBs : Vector Acorn.DiagonalRtu.Finite32 (w.iface.maxActions.word.toNat * scalCountFor w) :=
    Vector.ofFn fun i => ⟨b.baseBs[i.val]'(hWf.baseBsSize.symm ▸ i.isLt),
      hWf.baseBsFinite i.val (hWf.baseBsSize.symm ▸ i.isLt)⟩
  (b.stepIdx, (⟨b.baseE0, hWf.baseE0Nonneg⟩, (b.hasBaseE0, (vB0, vBs))))

@[expose, noinline] def chanStateToSnap (w : Acorn.Wire.WireInterface) (stepIdx : UInt64)
    (c : Or2ChanBank) (hWf : Or2ChanWellFormed w stepIdx c) :
    Or2ChanBankSnap (scalCountFor w) :=
  let vCh : Vector Or2ChanInfoSnap cMax :=
    Vector.ofFn fun i => chanInfoToSnap (c.chans[i.val]'(hWf.chansSize.symm ▸ i.isLt)) stepIdx
      (hWf.chansWf i.val (hWf.chansSize.symm ▸ i.isLt))
  let vMu0 : Vector Acorn.DiagonalRtu.Finite32 chPredCells :=
    Vector.ofFn fun i => ⟨c.chCellMu0[i.val]'(hWf.chCellMu0Size.symm ▸ i.isLt),
      hWf.chCellMu0Finite i.val (hWf.chCellMu0Size.symm ▸ i.isLt)⟩
  let vMus : Vector Acorn.DiagonalRtu.Finite32 (chPredCells * scalCountFor w) :=
    Vector.ofFn fun i => ⟨c.chCellMus[i.val]'(hWf.chCellMusSize.symm ▸ i.isLt),
      hWf.chCellMusFinite i.val (hWf.chCellMusSize.symm ▸ i.isLt)⟩
  let admL : { xs : List UInt16 // xs.length ≤ kSingMax } :=
    ⟨c.admittedChans.toList, by simpa only [Array.length_toList] using hWf.admittedChansLe⟩
  (((vCh, ⟨c.chMap, hWf.chMapSizeEq⟩), (c.nChans, admL)),
   ((⟨c.chCellTag, hWf.chCellTagSize⟩, ⟨c.chCellGen, hWf.chCellGenSize⟩),
    (⟨c.chCellLru, hWf.chCellLruSize⟩, (vMu0, vMus))))

@[expose, noinline] def pairStateToSnap (stepIdx : UInt64) (p : Or2PairBank)
    (hWf : Or2PairWellFormed stepIdx p) : Or2PairBankSnap :=
  let vPr : Vector Or2PairSlotSnap pPair :=
    Vector.ofFn fun i => pairSlotToSnap (p.pairs[i.val]'(hWf.pairsSize.symm ▸ i.isLt)) stepIdx
      (hWf.pairsWf i.val (hWf.pairsSize.symm ▸ i.isLt))
  let vMu : Vector Acorn.DiagonalRtu.Finite32 pairPredCells :=
    Vector.ofFn fun i => ⟨p.prCellMu[i.val]'(hWf.prCellMuSize.symm ▸ i.isLt),
      hWf.prCellMuFinite i.val (hWf.prCellMuSize.symm ▸ i.isLt)⟩
  let admL : { xs : List UInt16 // xs.length ≤ kPairMax } :=
    ⟨p.admittedPairs.toList, by simpa only [Array.length_toList] using hWf.admittedPairsLe⟩
  (((vPr, (p.pairCursor, p.pairSeed)), admL),
   ((⟨p.prCellTag, hWf.prCellTagSize⟩, ⟨p.prCellGen, hWf.prCellGenSize⟩),
    (⟨p.prCellLru, hWf.prCellLruSize⟩, vMu)))

@[expose, noinline] def allocStateToSnap (w : Acorn.Wire.WireInterface) (a : Or2AllocTable)
    (hWf : Or2AllocWellFormed w a) :
    Or2AllocTableSnap (allocCapFor w.iface.maxActions.word.toNat)
      w.iface.maxActions.word.toNat (basisDimFor w) :=
  let wTotal :=
    allocCapFor w.iface.maxActions.word.toNat * w.iface.maxActions.word.toNat * basisDimFor w
  let vW : Vector Acorn.DiagonalRtu.Finite32 wTotal :=
    Vector.ofFn fun i => ⟨a.wAlloc[i.val]'(hWf.wAllocSize.symm ▸ i.isLt),
      hWf.wAllocFinite i.val (hWf.wAllocSize.symm ▸ i.isLt)⟩
  let vB : Vector (Bounded32 or2BetaLinRange) wTotal :=
    Vector.ofFn fun i => ⟨a.betaAlloc[i.val]'(hWf.betaAllocSize.symm ▸ i.isLt),
      hWf.betaAllocBounded i.val (hWf.betaAllocSize.symm ▸ i.isLt)⟩
  let vH : Vector Acorn.DiagonalRtu.Finite32 wTotal :=
    Vector.ofFn fun i => ⟨a.hAlloc[i.val]'(hWf.hAllocSize.symm ▸ i.isLt),
      hWf.hAllocFinite i.val (hWf.hAllocSize.symm ▸ i.isLt)⟩
  let vV : Vector NonnegFinite32 wTotal :=
    Vector.ofFn fun i =>
      let hNn := hWf.vAllocNonneg i.val (hWf.vAllocSize.symm ▸ i.isLt)
      ⟨a.vAlloc[i.val]'(hWf.vAllocSize.symm ▸ i.isLt), nonneg32_finite hNn,
        nonneg32_not_negative hNn⟩
  (((⟨a.allocKey, hWf.allocKeySize⟩, ⟨a.allocOcc, hWf.allocOccSize⟩),
    (⟨a.allocLru, hWf.allocLruSize⟩, a.diagAllocEvictions)),
   ((vW, vB), (vH, vV)))

@[expose, noinline] def prevStateToSnap (w : Acorn.Wire.WireInterface) (stepIdx : UInt64)
    (pr : Or2PrevCache) (hWf : Or2PrevWellFormed w stepIdx pr) :
    Or2PrevCacheSnap w.iface.maxTokens (scalCountFor w) :=
  let featsVec : Vector Or2ActiveFeatSnap pr.prevFeats.size :=
    Vector.ofFn fun i =>
      let f := pr.prevFeats[i.val]'i.isLt
      let hf := hWf.prevFeatsWf i.val i.isLt
      (f.keyHash, (f.entry, (f.basis, ⟨f.val, hf.2.2⟩)))
  let featsL : { xs : List Or2ActiveFeatSnap // xs.length ≤ maxActiveFeatsFor (scalCountFor w) } :=
    ⟨featsVec.toList, by simpa only [Vector.length_toList] using hWf.prevFeatsLe⟩
  let toksL : { xs : List Or2PrevTokSnap // xs.length ≤ w.iface.maxTokens } :=
    ⟨pr.prevToks.toList.map (fun t => (t.slot, t.val)), by
      simpa only [List.length_map, Array.length_toList] using hWf.prevToksLe⟩
  let vScal : Vector Acorn.DiagonalRtu.Finite32 (scalCountFor w) :=
    Vector.ofFn fun i => ⟨pr.prevScal[i.val]'(hWf.prevScalSize.symm ▸ i.isLt),
      hWf.prevScalFinite i.val (hWf.prevScalSize.symm ▸ i.isLt)⟩
  (featsL, (toksL, vScal))

@[expose, noinline] def or2StateToRawSnap (w : Acorn.Wire.WireInterface)
    (s : { s : Or2State // Or2WellFormed w s }) : Or2RawSnap w :=
  ((baseStateToSnap w s.val.base s.property.baseWf,
    chanStateToSnap w s.val.base.stepIdx s.val.chan s.property.chanWf),
   (pairStateToSnap s.val.base.stepIdx s.val.pair s.property.pairWf,
    (allocStateToSnap w s.val.alloc s.property.allocWf,
     prevStateToSnap w s.val.base.stepIdx s.val.prev s.property.prevWf)))

@[expose] def checkChanExtra (stepIdx : UInt64) (c : Or2ChanInfo) : Bool :=
  (c.gen != 0) && decide (c.evalSeen.toNat ≤ stepIdx.toNat) &&
    (!c.admitted || (c.valid && decide (minEvalSeen ≤ c.evalSeen.toNat)))

@[expose] def checkPairExtra (stepIdx : UInt64) (p : Or2PairSlot) : Bool :=
  decide (p.slotA.toNat < cMax) && decide (p.slotB.toNat < cMax) &&
    (p.gen != 0) && decide (p.evalSeen.toNat ≤ stepIdx.toNat) &&
    (!p.admitted || (p.active && decide (minEvalSeen ≤ p.evalSeen.toNat)))

@[expose, noinline] def checkChanBankExtra (stepIdx : UInt64) (c : Or2ChanBank) : Bool :=
  checkArrayAll c.chans (checkChanExtra stepIdx) &&
    checkArrayAll c.chMap (fun v => v == chMapEmpty || decide (v.toNat < cMax)) &&
    decide (c.nChans.toNat ≤ cMax) &&
    checkArrayAll c.admittedChans (fun sl => decide (sl.toNat < cMax)) &&
    (!decide (stepIdx.toNat < minEvalSeen) || c.admittedChans.isEmpty)

@[expose, noinline] def checkPairBankExtra (stepIdx : UInt64) (p : Or2PairBank) : Bool :=
  checkArrayAll p.pairs (checkPairExtra stepIdx) &&
    checkArrayAll p.admittedPairs (fun pi => decide (pi.toNat < pPair)) &&
    (!decide (stepIdx.toNat < minEvalSeen) || p.admittedPairs.isEmpty)

@[expose, noinline] def checkPrevExtra (stepIdx : UInt64) (allocCap basisDim : Nat)
    (pr : Or2PrevCache) : Bool :=
  checkArrayAll pr.prevFeats
    (fun f => decide (f.entry.toNat < allocCap) && decide (f.basis.toNat < basisDim)) &&
    checkArrayAll pr.prevToks (fun t => decide (t.slot.toNat < cMax)) &&
    (!decide (stepIdx.toNat < minEvalSeen) || pr.prevFeats.isEmpty)

private theorem vecMapToArray_size {α β : Type} (f : α → β) {n : Nat} (v : Vector α n) :
    (vecMapToArray f v).size = n := by
  unfold vecMapToArray
  rw [Array.size_map, v.size_toArray]

private theorem vecMapToArray_all {α β : Type} (f : α → β) (P : β → Prop) {n : Nat}
    (v : Vector α n) (hf : ∀ x, P (f x)) : Or2ArrayAll P (vecMapToArray f v) := by
  intro i hi
  unfold vecMapToArray at hi ⊢
  rw [Array.getElem_map]
  exact hf _

theorem baseSnapToState_wf (w : Acorn.Wire.WireInterface)
    (b : Or2BaseSnap w.iface.maxActions.word.toNat (scalCountFor w)) :
    Or2BaseWellFormed w (baseSnapToState b) where
  baseE0Nonneg := b.2.1.nonneg
  baseB0Size := vecMapToArray_size _ _
  baseB0Finite := vecMapToArray_all _ _ _ Acorn.DiagonalRtu.Finite32.finite
  baseBsSize := vecMapToArray_size _ _
  baseBsFinite := vecMapToArray_all _ _ _ Acorn.DiagonalRtu.Finite32.finite

theorem allocSnapToState_wf (w : Acorn.Wire.WireInterface)
    (al : Or2AllocTableSnap (allocCapFor w.iface.maxActions.word.toNat)
      w.iface.maxActions.word.toNat (basisDimFor w)) :
    Or2AllocWellFormed w (allocSnapToState al) where
  allocKeySize := al.1.1.1.size_toArray
  allocOccSize := al.1.1.2.size_toArray
  allocLruSize := al.1.2.1.size_toArray
  wAllocSize := vecMapToArray_size _ _
  wAllocFinite := vecMapToArray_all _ _ _ Acorn.DiagonalRtu.Finite32.finite
  betaAllocSize := vecMapToArray_size _ _
  betaAllocBounded := vecMapToArray_all _ _ _ Bounded32.legal
  hAllocSize := vecMapToArray_size _ _
  hAllocFinite := vecMapToArray_all _ _ _ Acorn.DiagonalRtu.Finite32.finite
  vAllocSize := vecMapToArray_size _ _
  vAllocNonneg := vecMapToArray_all _ _ _ fun x =>
    (nonnegFinite_iff_bits_lt x.value).mp ⟨x.finite, x.nonneg⟩

theorem chanSnapToState_wf (w : Acorn.Wire.WireInterface) (stepIdx : UInt64)
    (c : Or2ChanBankSnap (scalCountFor w))
    (hExtra : checkChanBankExtra stepIdx (chanSnapToState c) = true) :
    Or2ChanWellFormed w stepIdx (chanSnapToState c) := by
  unfold checkChanBankExtra at hExtra
  simp only [Bool.and_eq_true, checkArrayAll_iff, Bool.or_eq_true, beq_iff_eq,
    decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not,
    Array.isEmpty_iff_size_eq_zero] at hExtra
  obtain ⟨⟨⟨⟨hCh, hMap⟩, hN⟩, hAdmV⟩, hIdle⟩ := hExtra
  refine
    { chansSize := vecMapToArray_size _ _
      chansWf := ?_
      chMapSizeEq := c.1.1.2.size_toArray
      chMapValid := hMap
      nChansLe := hN
      chCellTagSize := c.2.1.1.size_toArray
      chCellGenSize := c.2.1.2.size_toArray
      chCellLruSize := c.2.2.1.size_toArray
      chCellMu0Size := vecMapToArray_size _ _
      chCellMu0Finite := vecMapToArray_all _ _ _ Acorn.DiagonalRtu.Finite32.finite
      chCellMusSize := vecMapToArray_size _ _
      chCellMusFinite := vecMapToArray_all _ _ _ Acorn.DiagonalRtu.Finite32.finite
      admittedChansLe := by simpa only [chanSnapToState, List.size_toArray] using c.1.2.2.property
      admittedChansValid := hAdmV
      admittedChansIdle := fun hLt => match hIdle with
        | Or.inl hNot => absurd hLt hNot
        | Or.inr hEq => hEq }
  intro i hi
  have hCi := hCh i hi
  unfold checkChanExtra at hCi
  simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, Bool.or_eq_true,
    Bool.not_eq_true'] at hCi
  obtain ⟨⟨hGen, hEval⟩, hAdm⟩ := hCi
  have hNum := vecMapToArray_all chanInfoSnapToState
    (fun y => y.m.Finite ∧ Nonneg64 y.s2 ∧ Nonneg64 y.s1 ∧ Nonneg64 y.w2 ∧ y.z.Finite)
    c.1.1.1
    (fun x => ⟨x.2.1.1.finite, x.2.1.2.1.nonneg, x.2.1.2.2.1.nonneg,
      x.2.1.2.2.2.1.nonneg, x.2.1.2.2.2.2.finite⟩) i hi
  refine ⟨hGen, hEval, hNum.1, hNum.2.1, hNum.2.2.1, hNum.2.2.2.1, hNum.2.2.2.2, ?_⟩
  intro hAd
  rcases hAdm with hF | hOk
  · rw [hAd] at hF; cases hF
  · exact hOk

theorem pairSnapToState_wf (stepIdx : UInt64) (p : Or2PairBankSnap)
    (hExtra : checkPairBankExtra stepIdx (pairSnapToState p) = true) :
    Or2PairWellFormed stepIdx (pairSnapToState p) := by
  unfold checkPairBankExtra at hExtra
  simp only [Bool.and_eq_true, checkArrayAll_iff, Bool.or_eq_true, decide_eq_true_eq,
    Bool.not_eq_true', decide_eq_false_iff_not, Array.isEmpty_iff_size_eq_zero] at hExtra
  obtain ⟨⟨hPr, hAdmV⟩, hIdle⟩ := hExtra
  refine
    { pairsSize := vecMapToArray_size _ _
      pairsWf := ?_
      prCellTagSize := p.2.1.1.size_toArray
      prCellGenSize := p.2.1.2.size_toArray
      prCellLruSize := p.2.2.1.size_toArray
      prCellMuSize := vecMapToArray_size _ _
      prCellMuFinite := vecMapToArray_all _ _ _ Acorn.DiagonalRtu.Finite32.finite
      admittedPairsLe := by simpa only [pairSnapToState, List.size_toArray] using p.1.2.property
      admittedPairsValid := hAdmV
      admittedPairsIdle := fun hLt => match hIdle with
        | Or.inl hNot => absurd hLt hNot
        | Or.inr hEq => hEq }
  intro i hi
  have hPi := hPr i hi
  unfold checkPairExtra at hPi
  simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, Bool.or_eq_true,
    Bool.not_eq_true'] at hPi
  obtain ⟨⟨⟨⟨hA, hB⟩, hGen⟩, hEval⟩, hAdm⟩ := hPi
  have hNum := vecMapToArray_all pairSlotSnapToState
    (fun y => y.m.Finite ∧ Nonneg64 y.s2 ∧ Nonneg64 y.s1 ∧ Nonneg64 y.w2 ∧ y.z.Finite)
    p.1.1.1
    (fun x => ⟨x.2.1.1.finite, x.2.1.2.1.nonneg, x.2.1.2.2.1.nonneg,
      x.2.1.2.2.2.1.nonneg, x.2.1.2.2.2.2.finite⟩) i hi
  refine ⟨hA, hB, hGen, hEval, hNum.1, hNum.2.1, hNum.2.2.1, hNum.2.2.2.1, hNum.2.2.2.2, ?_⟩
  intro hAd
  rcases hAdm with hF | hOk
  · rw [hAd] at hF; cases hF
  · exact hOk

theorem prevSnapToState_wf (w : Acorn.Wire.WireInterface) (stepIdx : UInt64)
    (pr : Or2PrevCacheSnap w.iface.maxTokens (scalCountFor w))
    (hExtra : checkPrevExtra stepIdx (allocCapFor w.iface.maxActions.word.toNat) (basisDimFor w)
      (prevSnapToState pr) = true) :
    Or2PrevWellFormed w stepIdx (prevSnapToState pr) := by
  unfold checkPrevExtra at hExtra
  simp only [Bool.and_eq_true, checkArrayAll_iff, Bool.or_eq_true, decide_eq_true_eq,
    Bool.not_eq_true', decide_eq_false_iff_not, Array.isEmpty_iff_size_eq_zero] at hExtra
  obtain ⟨⟨hFeats, hToks⟩, hIdle⟩ := hExtra
  refine
    { prevFeatsLe := by
        simpa only [prevSnapToState, List.size_toArray, List.length_map] using pr.1.property
      prevFeatsWf := ?_
      prevFeatsIdle := fun hLt => match hIdle with
        | Or.inl hNot => absurd hLt hNot
        | Or.inr hEq => hEq
      prevToksLe := by
        simpa only [prevSnapToState, List.size_toArray, List.length_map] using pr.2.1.property
      prevToksValid := hToks
      prevScalSize := vecMapToArray_size _ _
      prevScalFinite := vecMapToArray_all _ _ _ Acorn.DiagonalRtu.Finite32.finite }
  intro i hi
  have hFi := hFeats i hi
  have hValFin : (prevSnapToState pr).prevFeats[i].val.Finite := by
    have hi' : i < pr.1.val.length := by
      simpa only [prevSnapToState, List.size_toArray, List.length_map] using hi
    have hGet : (prevSnapToState pr).prevFeats[i] = activeFeatSnapToState (pr.1.val[i]'hi') := by
      simp only [prevSnapToState, List.getElem_toArray, List.getElem_map]
    rw [hGet]
    exact (pr.1.val[i]'hi').2.2.2.finite
  exact ⟨hFi.1, hFi.2, hValFin⟩

@[expose, noinline] def or2AdmitRawSnap (w : Acorn.Wire.WireInterface) (raw : Or2RawSnap w) :
    Option { s : Or2State // Or2WellFormed w s } :=
  let st := or2RawSnapToState w raw
  let stepIdx := st.base.stepIdx
  let allocCap := allocCapFor w.iface.maxActions.word.toNat
  let basisDim := basisDimFor w
  if hC : checkChanBankExtra stepIdx st.chan = true then
    if hP : checkPairBankExtra stepIdx st.pair = true then
      if hPr : checkPrevExtra stepIdx allocCap basisDim st.prev = true then
        some ⟨st,
          { baseWf := baseSnapToState_wf w raw.1.1
            chanWf := chanSnapToState_wf w stepIdx raw.1.2 hC
            pairWf := pairSnapToState_wf stepIdx raw.2.1 hP
            allocWf := allocSnapToState_wf w raw.2.2.1
            prevWf := prevSnapToState_wf w stepIdx raw.2.2.2 hPr }⟩
      else none
    else none
  else none

private theorem vecMap_ofFn_eq {α β : Type} (f : α → β) (arr : Array β) (n : Nat)
    (hSz : arr.size = n) (g : (i : Fin n) → α)
    (hfg : ∀ (i : Fin n), f (g i) = arr[i.val]'(hSz.symm ▸ i.isLt)) :
    vecMapToArray f (Vector.ofFn g) = arr := by
  apply Array.ext
  · rw [vecMapToArray_size, hSz]
  · intro i hi1 hi2
    have hiN : i < n := by omega
    have hEq1 : (vecMapToArray f (Vector.ofFn g))[i]'hi1 = f (g ⟨i, hiN⟩) := by
      simp only [vecMapToArray, Array.getElem_map, Vector.getElem_toArray, Vector.getElem_ofFn]
    rw [hEq1]
    exact hfg ⟨i, hiN⟩

private theorem or2RawSnapToState_stateToRawSnap (w : Acorn.Wire.WireInterface)
    (s : { s : Or2State // Or2WellFormed w s }) :
    or2RawSnapToState w (or2StateToRawSnap w s) = s.val := by
  rcases s with ⟨⟨b, c, p, al, pr⟩, hWf⟩
  have hBase : baseSnapToState (baseStateToSnap w b hWf.baseWf) = b := by
    cases b with
    | mk stepIdx baseE0 hasBaseE0 baseB0 baseBs =>
      unfold baseSnapToState baseStateToSnap; dsimp only
      congr 1
      · exact vecMap_ofFn_eq Acorn.DiagonalRtu.Finite32.value baseB0 _ hWf.baseWf.baseB0Size _
          (fun _ => rfl)
      · exact vecMap_ofFn_eq Acorn.DiagonalRtu.Finite32.value baseBs _ hWf.baseWf.baseBsSize _
          (fun _ => rfl)
  have hChan : chanSnapToState (chanStateToSnap w b.stepIdx c hWf.chanWf) = c := by
    cases c with
    | mk chans chMap nChans chCellTag chCellGen chCellLru chCellMu0 chCellMus admittedChans =>
      unfold chanSnapToState chanStateToSnap; dsimp only
      congr 1
      · exact vecMap_ofFn_eq chanInfoSnapToState chans _ hWf.chanWf.chansSize _ (fun _ => rfl)
      · exact vecMap_ofFn_eq Acorn.DiagonalRtu.Finite32.value chCellMu0 _
          hWf.chanWf.chCellMu0Size _ (fun _ => rfl)
      · exact vecMap_ofFn_eq Acorn.DiagonalRtu.Finite32.value chCellMus _
          hWf.chanWf.chCellMusSize _ (fun _ => rfl)
  have hPair : pairSnapToState (pairStateToSnap b.stepIdx p hWf.pairWf) = p := by
    cases p with
    | mk pairs prCellTag prCellGen prCellLru prCellMu pairCursor pairSeed admittedPairs =>
      unfold pairSnapToState pairStateToSnap; dsimp only
      congr 1
      · exact vecMap_ofFn_eq pairSlotSnapToState pairs _ hWf.pairWf.pairsSize _ (fun _ => rfl)
      · exact vecMap_ofFn_eq Acorn.DiagonalRtu.Finite32.value prCellMu _
          hWf.pairWf.prCellMuSize _ (fun _ => rfl)
  have hAlloc : allocSnapToState (allocStateToSnap w al hWf.allocWf) = al := by
    cases al with
    | mk allocKey allocOcc allocLru wAlloc betaAlloc hAlloc vAlloc diagAllocEvictions =>
      unfold allocSnapToState allocStateToSnap; dsimp only
      congr 1
      · exact vecMap_ofFn_eq Acorn.DiagonalRtu.Finite32.value wAlloc _ hWf.allocWf.wAllocSize _
          (fun _ => rfl)
      · exact vecMap_ofFn_eq Bounded32.value betaAlloc _ hWf.allocWf.betaAllocSize _
          (fun _ => rfl)
      · exact vecMap_ofFn_eq Acorn.DiagonalRtu.Finite32.value hAlloc _ hWf.allocWf.hAllocSize _
          (fun _ => rfl)
      · exact vecMap_ofFn_eq NonnegFinite32.value vAlloc _ hWf.allocWf.vAllocSize _
          (fun _ => rfl)
  have hPrev : prevSnapToState (prevStateToSnap w b.stepIdx pr hWf.prevWf) = pr := by
    cases pr with
    | mk prevFeats prevToks prevScal =>
      unfold prevSnapToState prevStateToSnap; dsimp only
      congr 1
      · apply Array.ext
        · simp [Vector.length_toList]
        · intro i hi1 hi2
          simp only [List.getElem_toArray, List.getElem_map, Vector.getElem_toList,
            Vector.getElem_ofFn, activeFeatSnapToState]
      · apply Array.ext
        · simp
        · intro i hi1 hi2
          simp [prevTokSnapToState]
      · exact vecMap_ofFn_eq Acorn.DiagonalRtu.Finite32.value prevScal _ hWf.prevWf.prevScalSize _
          (fun _ => rfl)
  unfold or2RawSnapToState or2StateToRawSnap
  dsimp only
  rw [hBase, hChan, hPair, hAlloc, hPrev]

private theorem checkChanBankExtra_of_wf (w : Acorn.Wire.WireInterface) (stepIdx : UInt64)
    (c : Or2ChanBank) (hWf : Or2ChanWellFormed w stepIdx c) :
    checkChanBankExtra stepIdx c = true := by
  unfold checkChanBankExtra
  simp only [Bool.and_eq_true, checkArrayAll_iff, Bool.or_eq_true, beq_iff_eq,
    decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not,
    Array.isEmpty_iff_size_eq_zero]
  refine ⟨⟨⟨⟨?_, hWf.chMapValid⟩, hWf.nChansLe⟩, hWf.admittedChansValid⟩, ?_⟩
  · intro i hi
    have hCi := hWf.chansWf i hi
    unfold checkChanExtra
    simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, Bool.or_eq_true,
      Bool.not_eq_true']
    refine ⟨⟨hCi.1, hCi.2.1⟩, ?_⟩
    cases hAd : c.chans[i].admitted
    · exact Or.inl rfl
    · exact Or.inr (hCi.2.2.2.2.2.2.2 hAd)
  · by_cases hLt : stepIdx.toNat < minEvalSeen
    · exact Or.inr (hWf.admittedChansIdle hLt)
    · exact Or.inl hLt

private theorem checkPairBankExtra_of_wf (stepIdx : UInt64) (p : Or2PairBank)
    (hWf : Or2PairWellFormed stepIdx p) :
    checkPairBankExtra stepIdx p = true := by
  unfold checkPairBankExtra
  simp only [Bool.and_eq_true, checkArrayAll_iff, Bool.or_eq_true, decide_eq_true_eq,
    Bool.not_eq_true', decide_eq_false_iff_not, Array.isEmpty_iff_size_eq_zero]
  refine ⟨⟨?_, hWf.admittedPairsValid⟩, ?_⟩
  · intro i hi
    have hPi := hWf.pairsWf i hi
    unfold checkPairExtra
    simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, Bool.or_eq_true,
      Bool.not_eq_true']
    refine ⟨⟨⟨⟨hPi.1, hPi.2.1⟩, hPi.2.2.1⟩, hPi.2.2.2.1⟩, ?_⟩
    cases hAd : p.pairs[i].admitted
    · exact Or.inl rfl
    · exact Or.inr (hPi.2.2.2.2.2.2.2.2.2 hAd)
  · by_cases hLt : stepIdx.toNat < minEvalSeen
    · exact Or.inr (hWf.admittedPairsIdle hLt)
    · exact Or.inl hLt

private theorem checkPrevExtra_of_wf (w : Acorn.Wire.WireInterface) (stepIdx : UInt64)
    (pr : Or2PrevCache) (hWf : Or2PrevWellFormed w stepIdx pr) :
    checkPrevExtra stepIdx (allocCapFor w.iface.maxActions.word.toNat) (basisDimFor w) pr = true := by
  unfold checkPrevExtra
  simp only [Bool.and_eq_true, checkArrayAll_iff, Bool.or_eq_true, decide_eq_true_eq,
    Bool.not_eq_true', decide_eq_false_iff_not, Array.isEmpty_iff_size_eq_zero]
  refine ⟨⟨fun i hi => ⟨(hWf.prevFeatsWf i hi).1, (hWf.prevFeatsWf i hi).2.1⟩, hWf.prevToksValid⟩, ?_⟩
  by_cases hLt : stepIdx.toNat < minEvalSeen
  · exact Or.inr (hWf.prevFeatsIdle hLt)
  · exact Or.inl hLt

private theorem or2AdmitRawSnap_inverse (w : Acorn.Wire.WireInterface)
    (s : { s : Or2State // Or2WellFormed w s }) :
    or2AdmitRawSnap w (or2StateToRawSnap w s) = some s := by
  unfold or2AdmitRawSnap
  have hEq := or2RawSnapToState_stateToRawSnap w s
  dsimp only
  have hC : checkChanBankExtra (or2RawSnapToState w (or2StateToRawSnap w s)).base.stepIdx
      (or2RawSnapToState w (or2StateToRawSnap w s)).chan = true := by
    rw [hEq]; exact checkChanBankExtra_of_wf w s.val.base.stepIdx s.val.chan s.property.chanWf
  have hP : checkPairBankExtra (or2RawSnapToState w (or2StateToRawSnap w s)).base.stepIdx
      (or2RawSnapToState w (or2StateToRawSnap w s)).pair = true := by
    rw [hEq]; exact checkPairBankExtra_of_wf s.val.base.stepIdx s.val.pair s.property.pairWf
  have hPr : checkPrevExtra (or2RawSnapToState w (or2StateToRawSnap w s)).base.stepIdx
      (allocCapFor w.iface.maxActions.word.toNat) (basisDimFor w)
      (or2RawSnapToState w (or2StateToRawSnap w s)).prev = true := by
    rw [hEq]; exact checkPrevExtra_of_wf w s.val.base.stepIdx s.val.prev s.property.prevWf
  simp only [hC, hP, hPr, ↓reduceDIte]
  exact congrArg some (Subtype.ext hEq)

private theorem or2AdmitRawSnap_packed (w : Acorn.Wire.WireInterface) (raw : Or2RawSnap w)
    (s : { s : Or2State // Or2WellFormed w s })
    (h : or2AdmitRawSnap w raw = some s) :
    or2StateToRawSnap w s = raw := by
  unfold or2AdmitRawSnap at h
  dsimp only at h
  split at h
  · split at h
    · split at h
      · cases h
        rcases raw with ⟨⟨⟨stepIdx, ⟨e0, he0⟩, hasE0, vB0, vBs⟩,
          ⟨⟨⟨vCh, vMap⟩, nCh, ⟨admCh, hAdmCh⟩⟩, ⟨⟨vCT, vCG⟩, vCL, vCM0, vCMs⟩⟩⟩,
          ⟨⟨⟨⟨vPr, pCur, pSeed⟩, ⟨admPr, hAdmPr⟩⟩, ⟨⟨vPT, vPG⟩, vPL, vPM⟩⟩,
           ⟨⟨⟨⟨vAK, vAO⟩, vAL, dEv⟩, ⟨⟨vAW, vAB⟩, vAH, vAV⟩⟩,
            ⟨⟨fL, hfL⟩, ⟨tL, htL⟩, vPS⟩⟩⟩⟩
        unfold or2StateToRawSnap or2RawSnapToState
        unfold baseStateToSnap baseSnapToState chanStateToSnap chanSnapToState
        unfold pairStateToSnap pairSnapToState allocStateToSnap allocSnapToState
        unfold prevStateToSnap prevSnapToState
        dsimp only
        refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ (Prod.ext ?_ ?_))
        · refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ ?_)))
          · apply Vector.ext; intro i hi
            simp only [Vector.getElem_ofFn, vecMapToArray, Array.getElem_map, Vector.getElem_toArray]
          · apply Vector.ext; intro i hi
            simp only [Vector.getElem_ofFn, vecMapToArray, Array.getElem_map, Vector.getElem_toArray]
        · refine Prod.ext (Prod.ext (Prod.ext ?_ (Vector.ext fun _ _ => rfl))
            (Prod.ext rfl (Subtype.ext rfl)))
            (Prod.ext (Prod.ext (Vector.ext fun _ _ => rfl) (Vector.ext fun _ _ => rfl))
              (Prod.ext (Vector.ext fun _ _ => rfl) (Prod.ext ?_ ?_)))
          · apply Vector.ext; intro i hi
            unfold vecMapToArray chanInfoToSnap chanInfoSnapToState zStatsToSnap
            simp only [Vector.getElem_ofFn, Array.getElem_map, Vector.getElem_toArray]
          · apply Vector.ext; intro i hi
            simp only [Vector.getElem_ofFn, vecMapToArray, Array.getElem_map, Vector.getElem_toArray]
          · apply Vector.ext; intro i hi
            simp only [Vector.getElem_ofFn, vecMapToArray, Array.getElem_map, Vector.getElem_toArray]
        · refine Prod.ext (Prod.ext (Prod.ext ?_ rfl) (Subtype.ext rfl))
            (Prod.ext (Prod.ext (Vector.ext fun _ _ => rfl) (Vector.ext fun _ _ => rfl))
              (Prod.ext (Vector.ext fun _ _ => rfl) ?_))
          · apply Vector.ext; intro i hi
            unfold vecMapToArray pairSlotToSnap pairSlotSnapToState zStatsToSnap
            simp only [Vector.getElem_ofFn, Array.getElem_map, Vector.getElem_toArray]
          · apply Vector.ext; intro i hi
            simp only [Vector.getElem_ofFn, vecMapToArray, Array.getElem_map, Vector.getElem_toArray]
        · refine Prod.ext (Prod.ext (Prod.ext (Vector.ext fun _ _ => rfl) (Vector.ext fun _ _ => rfl))
            (Prod.ext (Vector.ext fun _ _ => rfl) rfl))
            (Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_))
          · apply Vector.ext; intro i hi
            simp only [Vector.getElem_ofFn, vecMapToArray, Array.getElem_map, Vector.getElem_toArray]
          · apply Vector.ext; intro i hi
            simp only [Vector.getElem_ofFn, vecMapToArray, Array.getElem_map, Vector.getElem_toArray]
          · apply Vector.ext; intro i hi
            simp only [Vector.getElem_ofFn, vecMapToArray, Array.getElem_map, Vector.getElem_toArray]
          · apply Vector.ext; intro i hi
            simp only [Vector.getElem_ofFn, vecMapToArray, Array.getElem_map, Vector.getElem_toArray]
        · refine Prod.ext (Subtype.ext ?_) (Prod.ext (Subtype.ext ?_) ?_)
          · apply List.ext_getElem
            · simp [Vector.length_toList]
            · intro i h1 h2
              simp only [Vector.getElem_toList, Vector.getElem_ofFn, List.getElem_toArray,
                List.getElem_map, activeFeatSnapToState]
          · apply List.ext_getElem
            · simp
            · intro i h1 h2
              simp [prevTokSnapToState]
          · apply Vector.ext; intro i hi
            simp only [Vector.getElem_ofFn, vecMapToArray, Array.getElem_map, Vector.getElem_toArray]
      · contradiction
    · contradiction
  · contradiction

@[expose, noinline] def or2StateFormat (w : Acorn.Wire.WireInterface) :
    Checkpoint.Format { s : Or2State // Or2WellFormed w s } :=
  (or2RawSnapFormat w).filterMap (or2AdmitRawSnap w) (or2StateToRawSnap w)

private def or2ZStatsFormat_be : or2ZStatsFormat.BoundedExact :=
  Checkpoint.Format.pair_boundedExact (finite64Format_boundedExact.named 1)
    (Checkpoint.Format.pair_boundedExact (nonnegFinite64Format_boundedExact.named 2)
      (Checkpoint.Format.pair_boundedExact (nonnegFinite64Format_boundedExact.named 3)
        (Checkpoint.Format.pair_boundedExact (nonnegFinite64Format_boundedExact.named 4)
          (finite64Format_boundedExact.named 5))))

private def or2BaseSnapFormat_be (actCount scalCount : Nat) :
    (or2BaseSnapFormat actCount scalCount).BoundedExact :=
  let u64 := Checkpoint.Format.ofCodecBounded Checkpoint.u64Codec_boundedCanonical
  let vB0 := Checkpoint.Format.vector_boundedExact Acorn.DiagonalRtu.finite32Format_boundedExact actCount
  let vBs := Checkpoint.Format.vector_boundedExact Acorn.DiagonalRtu.finite32Format_boundedExact
    (actCount * scalCount)
  Checkpoint.Format.pair_boundedExact (u64.named 1)
    (Checkpoint.Format.pair_boundedExact (nonnegFinite64Format_boundedExact.named 2)
      (Checkpoint.Format.pair_boundedExact (Checkpoint.Format.bool_boundedExact.named 3)
        (Checkpoint.Format.pair_boundedExact (vB0.named 4) (vBs.named 5))))

private def or2ChanInfoSnapFormat_be : or2ChanInfoSnapFormat.BoundedExact :=
  let u64 := Checkpoint.Format.ofCodecBounded Checkpoint.u64Codec_boundedCanonical
  let u32 := Checkpoint.Format.ofCodecBounded Checkpoint.u32Codec_boundedCanonical
  let b := Checkpoint.Format.bool_boundedExact
  let hdr := Checkpoint.Format.pair_boundedExact (u64.named 1)
    (Checkpoint.Format.pair_boundedExact (u32.named 2)
      (Checkpoint.Format.pair_boundedExact (u64.named 3) (u64.named 4)))
  let tail := Checkpoint.Format.pair_boundedExact (or2ZStatsFormat_be.named 1)
    (Checkpoint.Format.pair_boundedExact (b.named 2) (b.named 3))
  Checkpoint.Format.pair_boundedExact (hdr.named 1) (tail.named 2)

private def or2ChanBankSnapFormat_be (scalCount : Nat) :
    (or2ChanBankSnapFormat scalCount).BoundedExact :=
  let u16 := Checkpoint.Format.ofCodecBounded Checkpoint.u16Codec_boundedCanonical
  let u32 := Checkpoint.Format.ofCodecBounded Checkpoint.u32Codec_boundedCanonical
  let u64 := Checkpoint.Format.ofCodecBounded Checkpoint.u64Codec_boundedCanonical
  let f32 := Acorn.DiagonalRtu.finite32Format_boundedExact
  let dirBe : or2ChanBankDirFormat.BoundedExact :=
    Checkpoint.Format.pair_boundedExact
      ((Checkpoint.Format.pair_boundedExact
        ((Checkpoint.Format.vector_boundedExact or2ChanInfoSnapFormat_be cMax).named 1)
        ((Checkpoint.Format.vector_boundedExact u16 chMapSize).named 2)).named 1)
      ((Checkpoint.Format.pair_boundedExact (u16.named 1)
        ((Checkpoint.Format.boundedList_boundedExact u16 kSingMax (by decide)).named 2)).named 2)
  let cellBe : (or2ChanBankCellFormat scalCount).BoundedExact :=
    Checkpoint.Format.pair_boundedExact
      ((Checkpoint.Format.pair_boundedExact
        ((Checkpoint.Format.vector_boundedExact u32 chPredCells).named 1)
        ((Checkpoint.Format.vector_boundedExact u32 chPredCells).named 2)).named 1)
      ((Checkpoint.Format.pair_boundedExact
        ((Checkpoint.Format.vector_boundedExact u64 chPredCells).named 1)
        ((Checkpoint.Format.pair_boundedExact
          ((Checkpoint.Format.vector_boundedExact f32 chPredCells).named 1)
          ((Checkpoint.Format.vector_boundedExact f32 (chPredCells * scalCount)).named 2)).named 2)).named 2)
  Checkpoint.Format.pair_boundedExact (dirBe.named 1) (cellBe.named 2)

private def or2PairSlotSnapFormat_be : or2PairSlotSnapFormat.BoundedExact :=
  let u16 := Checkpoint.Format.ofCodecBounded Checkpoint.u16Codec_boundedCanonical
  let u32 := Checkpoint.Format.ofCodecBounded Checkpoint.u32Codec_boundedCanonical
  let u64 := Checkpoint.Format.ofCodecBounded Checkpoint.u64Codec_boundedCanonical
  let b := Checkpoint.Format.bool_boundedExact
  let hdr := Checkpoint.Format.pair_boundedExact
    ((Checkpoint.Format.pair_boundedExact (u16.named 1) (u16.named 2)).named 1)
    ((Checkpoint.Format.pair_boundedExact (u32.named 1)
      (Checkpoint.Format.pair_boundedExact (u32.named 2) (u64.named 3))).named 2)
  let tail := Checkpoint.Format.pair_boundedExact (or2ZStatsFormat_be.named 1)
    (Checkpoint.Format.pair_boundedExact (b.named 2) (b.named 3))
  Checkpoint.Format.pair_boundedExact (hdr.named 1) (tail.named 2)

private def or2PairBankSnapFormat_be : or2PairBankSnapFormat.BoundedExact :=
  let u16 := Checkpoint.Format.ofCodecBounded Checkpoint.u16Codec_boundedCanonical
  let u32 := Checkpoint.Format.ofCodecBounded Checkpoint.u32Codec_boundedCanonical
  let u64 := Checkpoint.Format.ofCodecBounded Checkpoint.u64Codec_boundedCanonical
  let f32 := Acorn.DiagonalRtu.finite32Format_boundedExact
  let hdrBe : or2PairBankHdrFormat.BoundedExact :=
    Checkpoint.Format.pair_boundedExact
      ((Checkpoint.Format.pair_boundedExact
        ((Checkpoint.Format.vector_boundedExact or2PairSlotSnapFormat_be pPair).named 1)
        ((Checkpoint.Format.pair_boundedExact (u64.named 1) (u64.named 2)).named 2)).named 1)
      ((Checkpoint.Format.boundedList_boundedExact u16 kPairMax (by decide)).named 2)
  let cellBe : or2PairBankCellFormat.BoundedExact :=
    Checkpoint.Format.pair_boundedExact
      ((Checkpoint.Format.pair_boundedExact
        ((Checkpoint.Format.vector_boundedExact u32 pairPredCells).named 1)
        ((Checkpoint.Format.vector_boundedExact u32 pairPredCells).named 2)).named 1)
      ((Checkpoint.Format.pair_boundedExact
        ((Checkpoint.Format.vector_boundedExact u64 pairPredCells).named 1)
        ((Checkpoint.Format.vector_boundedExact f32 pairPredCells).named 2)).named 2)
  Checkpoint.Format.pair_boundedExact (hdrBe.named 1) (cellBe.named 2)

private def or2AllocTableSnapFormat_be (allocCap actCount basisDim : Nat) :
    (or2AllocTableSnapFormat allocCap actCount basisDim).BoundedExact :=
  let wTotal := allocCap * actCount * basisDim
  let u64 := Checkpoint.Format.ofCodecBounded Checkpoint.u64Codec_boundedCanonical
  let f32 := Acorn.DiagonalRtu.finite32Format_boundedExact
  let b32 := Acorn.CompactTrunk.bounded32Format_boundedExact or2BetaLinRange
  let nn32 := nonnegFinite32Format_boundedExact
  let metaBe : (or2AllocMetaFormat allocCap).BoundedExact :=
    Checkpoint.Format.pair_boundedExact
      ((Checkpoint.Format.pair_boundedExact
        ((Checkpoint.Format.vector_boundedExact u64 allocCap).named 1)
        ((Checkpoint.Format.vector_boundedExact Checkpoint.Format.bool_boundedExact allocCap).named 2)).named 1)
      ((Checkpoint.Format.pair_boundedExact
        ((Checkpoint.Format.vector_boundedExact u64 allocCap).named 1)
        (u64.named 2)).named 2)
  let weightBe : (or2AllocWeightFormat wTotal).BoundedExact :=
    Checkpoint.Format.pair_boundedExact
      ((Checkpoint.Format.pair_boundedExact
        ((Checkpoint.Format.vector_boundedExact f32 wTotal).named 1)
        ((Checkpoint.Format.vector_boundedExact b32 wTotal).named 2)).named 1)
      ((Checkpoint.Format.pair_boundedExact
        ((Checkpoint.Format.vector_boundedExact f32 wTotal).named 1)
        ((Checkpoint.Format.vector_boundedExact nn32 wTotal).named 2)).named 2)
  Checkpoint.Format.pair_boundedExact (metaBe.named 1) (weightBe.named 2)

private def or2ActiveFeatSnapFormat_be : or2ActiveFeatSnapFormat.BoundedExact :=
  let u64 := Checkpoint.Format.ofCodecBounded Checkpoint.u64Codec_boundedCanonical
  let u32 := Checkpoint.Format.ofCodecBounded Checkpoint.u32Codec_boundedCanonical
  let u16 := Checkpoint.Format.ofCodecBounded Checkpoint.u16Codec_boundedCanonical
  Checkpoint.Format.pair_boundedExact (u64.named 1)
    (Checkpoint.Format.pair_boundedExact (u32.named 2)
      (Checkpoint.Format.pair_boundedExact (u16.named 3)
        (Acorn.DiagonalRtu.finite32Format_boundedExact.named 4)))

private def or2PrevTokSnapFormat_be : or2PrevTokSnapFormat.BoundedExact :=
  let u16 := Checkpoint.Format.ofCodecBounded Checkpoint.u16Codec_boundedCanonical
  let u64 := Checkpoint.Format.ofCodecBounded Checkpoint.u64Codec_boundedCanonical
  Checkpoint.Format.pair_boundedExact (u16.named 1) (u64.named 2)

private theorem wire_maxTokens_lt_pow64 (w : Acorn.Wire.WireInterface) :
    w.iface.maxTokens < 2 ^ 64 := by
  have h := w.tokensBounded
  unfold Acorn.Wire.maxWireTokens at h
  omega

private theorem maxActiveFeatsFor_lt_pow64 (w : Acorn.Wire.WireInterface) :
    maxActiveFeatsFor (scalCountFor w) < 2 ^ 64 := by
  unfold maxActiveFeatsFor scalCountFor sMax kSingMax kPairMax
  omega

private def or2PrevCacheSnapFormat_be (w : Acorn.Wire.WireInterface) :
    (or2PrevCacheSnapFormat w.iface.maxTokens (scalCountFor w)).BoundedExact :=
  let featsBe := Checkpoint.Format.boundedList_boundedExact or2ActiveFeatSnapFormat_be
    (maxActiveFeatsFor (scalCountFor w)) (maxActiveFeatsFor_lt_pow64 w)
  let toksBe := Checkpoint.Format.boundedList_boundedExact or2PrevTokSnapFormat_be
    w.iface.maxTokens (wire_maxTokens_lt_pow64 w)
  let scalBe := Checkpoint.Format.vector_boundedExact
    Acorn.DiagonalRtu.finite32Format_boundedExact (scalCountFor w)
  Checkpoint.Format.pair_boundedExact (featsBe.named 1)
    (Checkpoint.Format.pair_boundedExact (toksBe.named 2) (scalBe.named 3))

def or2StateFormat_boundedExact (w : Acorn.Wire.WireInterface) :
    (or2StateFormat w).BoundedExact :=
  let actCount := w.iface.maxActions.word.toNat
  let scalCount := scalCountFor w
  let allocCap := allocCapFor actCount
  let basisDim := basisDimFor w
  let rawBe : (or2RawSnapFormat w).BoundedExact :=
    Checkpoint.Format.pair_boundedExact
      ((Checkpoint.Format.pair_boundedExact
        ((or2BaseSnapFormat_be actCount scalCount).named 1)
        ((or2ChanBankSnapFormat_be scalCount).named 2)).named 1)
      ((Checkpoint.Format.pair_boundedExact
        (or2PairBankSnapFormat_be.named 1)
        ((Checkpoint.Format.pair_boundedExact
          ((or2AllocTableSnapFormat_be allocCap actCount basisDim).named 1)
          ((or2PrevCacheSnapFormat_be w).named 2)).named 2)).named 2)
  Checkpoint.Format.filterMap_boundedExact rawBe
    (or2AdmitRawSnap_inverse w)
    (or2AdmitRawSnap_packed w)
    0x4f52325354415431

@[expose] def or2MaxPayloadBytes (w : Acorn.Wire.WireInterface) : Nat :=
  let a := w.iface.maxActions.word.toNat
  let s := scalCountFor w
  let b := basisDimFor w
  let cap := allocCapFor a
  let t := w.iface.maxTokens
  6599539 + 1048580 * s + 18 * maxActiveFeatsFor s + 10 * t +
    4 * a * b + 17 * cap + 16 * cap * a * b

theorem or2StateFormat_maxBytes_eq (w : Acorn.Wire.WireInterface) :
    (or2StateFormat_boundedExact w).bounds.maxBytes = or2MaxPayloadBytes w := by
  let a := w.iface.maxActions.word.toNat
  let s := scalCountFor w
  let b := basisDimFor w
  let cap := allocCapFor a
  let t := w.iface.maxTokens
  have hDef :
      (or2StateFormat_boundedExact w).bounds.maxBytes =
        ((8 + (nonnegFinite64Format_boundedExact.bounds.maxBytes + (1 +
          (a * Acorn.DiagonalRtu.finite32Format_boundedExact.bounds.maxBytes +
           a * s * Acorn.DiagonalRtu.finite32Format_boundedExact.bounds.maxBytes)))) +
         (((512 * ((8 + (4 + (8 + 8))) +
            ((finite64Format_boundedExact.bounds.maxBytes +
              (nonnegFinite64Format_boundedExact.bounds.maxBytes +
               (nonnegFinite64Format_boundedExact.bounds.maxBytes +
                (nonnegFinite64Format_boundedExact.bounds.maxBytes +
                 finite64Format_boundedExact.bounds.maxBytes)))) + (1 + 1))) +
           1024 * 2) + (2 + (8 + 16 * 2))) +
          ((262144 * 4 + 262144 * 4) +
           (262144 * 8 +
            (262144 * Acorn.DiagonalRtu.finite32Format_boundedExact.bounds.maxBytes +
             262144 * s * Acorn.DiagonalRtu.finite32Format_boundedExact.bounds.maxBytes))))) +
        ((((128 * (((2 + 2) + (4 + (4 + 8))) +
            ((finite64Format_boundedExact.bounds.maxBytes +
              (nonnegFinite64Format_boundedExact.bounds.maxBytes +
               (nonnegFinite64Format_boundedExact.bounds.maxBytes +
                (nonnegFinite64Format_boundedExact.bounds.maxBytes +
                 finite64Format_boundedExact.bounds.maxBytes)))) + (1 + 1))) +
           (8 + 8)) + (8 + 4 * 2)) +
          ((65536 * 4 + 65536 * 4) +
           (65536 * 8 + 65536 * Acorn.DiagonalRtu.finite32Format_boundedExact.bounds.maxBytes))) +
         ((((cap * 8 + cap * 1) + (cap * 8 + 8)) +
           ((cap * a * b * Acorn.DiagonalRtu.finite32Format_boundedExact.bounds.maxBytes +
             cap * a * b * 4) +
            (cap * a * b * Acorn.DiagonalRtu.finite32Format_boundedExact.bounds.maxBytes +
             cap * a * b * nonnegFinite32Format_boundedExact.bounds.maxBytes))) +
          ((8 + maxActiveFeatsFor s * (8 + (4 + (2 + Acorn.DiagonalRtu.finite32Format_boundedExact.bounds.maxBytes)))) +
           ((8 + t * (2 + 8)) + s * Acorn.DiagonalRtu.finite32Format_boundedExact.bounds.maxBytes)))) := rfl
  rw [hDef]
  dsimp only [a, s, b, cap, t]
  rw [Acorn.DiagonalRtu.finite32Format_maxBytes, nonnegFinite32Format_maxBytes,
    finite64Format_maxBytes, nonnegFinite64Format_maxBytes]
  unfold or2MaxPayloadBytes
  dsimp only
  have h1 : 4 * w.iface.maxActions.word.toNat * basisDimFor w =
      w.iface.maxActions.word.toNat * 4 + w.iface.maxActions.word.toNat * scalCountFor w * 4 := by
    have hb : basisDimFor w = 1 + scalCountFor w := rfl
    rw [hb, Nat.mul_add, Nat.mul_one, Nat.mul_comm 4 w.iface.maxActions.word.toNat,
      Nat.mul_assoc w.iface.maxActions.word.toNat 4 (scalCountFor w),
      Nat.mul_comm 4 (scalCountFor w), ← Nat.mul_assoc w.iface.maxActions.word.toNat (scalCountFor w) 4]
  have h2 : 16 * allocCapFor w.iface.maxActions.word.toNat * w.iface.maxActions.word.toNat * basisDimFor w =
      allocCapFor w.iface.maxActions.word.toNat * w.iface.maxActions.word.toNat * basisDimFor w * 4 +
      allocCapFor w.iface.maxActions.word.toNat * w.iface.maxActions.word.toNat * basisDimFor w * 4 +
      (allocCapFor w.iface.maxActions.word.toNat * w.iface.maxActions.word.toNat * basisDimFor w * 4 +
       allocCapFor w.iface.maxActions.word.toNat * w.iface.maxActions.word.toNat * basisDimFor w * 4) := by
    have hAssoc : 16 * allocCapFor w.iface.maxActions.word.toNat * w.iface.maxActions.word.toNat * basisDimFor w =
        16 * (allocCapFor w.iface.maxActions.word.toNat * w.iface.maxActions.word.toNat * basisDimFor w) := by
      rw [Nat.mul_assoc 16 (allocCapFor _) _, Nat.mul_assoc 16 (_ * _) _]
    rw [hAssoc]
    omega
  have h3 : 262144 * scalCountFor w * 4 = 1048576 * scalCountFor w := by
    rw [Nat.mul_assoc, Nat.mul_comm (scalCountFor w) 4, ← Nat.mul_assoc]
  rw [h1, h2, h3]
  omega

theorem or2MaxPayloadBytes_le_55mb (w : Acorn.Wire.WireInterface) :
    or2MaxPayloadBytes w ≤ 55000000 := by
  have hAct : w.iface.maxActions.word.toNat ≤ 4096 := w.actionsBounded
  have hTok : w.iface.maxTokens ≤ 32768 := by
    have h := w.tokensBounded
    unfold Acorn.Wire.maxWireTokens at h
    exact h
  have hScal : scalCountFor w ≤ 8 := Nat.min_le_left _ _
  have hBasis : basisDimFor w ≤ 9 := by unfold basisDimFor; omega
  have hFeats : maxActiveFeatsFor (scalCountFor w) ≤ 180 := by
    unfold maxActiveFeatsFor kSingMax kPairMax; omega
  have hCapLe : allocCapFor w.iface.maxActions.word.toNat ≤ 4096 := allocCapFor_le_4096 _
  have hCapMul : allocCapFor w.iface.maxActions.word.toNat * w.iface.maxActions.word.toNat ≤ 262144 :=
    allocCapFor_mul_le hAct
  have hAB : w.iface.maxActions.word.toNat * basisDimFor w ≤ 4096 * 9 :=
    Nat.mul_le_mul hAct hBasis
  have hCAB : allocCapFor w.iface.maxActions.word.toNat * w.iface.maxActions.word.toNat *
      basisDimFor w ≤ 262144 * 9 :=
    Nat.mul_le_mul hCapMul hBasis
  unfold or2MaxPayloadBytes
  dsimp only
  have h4ab : 4 * w.iface.maxActions.word.toNat * basisDimFor w =
      4 * (w.iface.maxActions.word.toNat * basisDimFor w) := Nat.mul_assoc _ _ _
  have h16cab : 16 * allocCapFor w.iface.maxActions.word.toNat * w.iface.maxActions.word.toNat *
      basisDimFor w =
      16 * (allocCapFor w.iface.maxActions.word.toNat * w.iface.maxActions.word.toNat *
        basisDimFor w) := by
    rw [Nat.mul_assoc 16 (allocCapFor _) _, Nat.mul_assoc 16 (_ * _) _]
  rw [h4ab, h16cab]
  omega

theorem or2MaxPayloadBytes_lt_pow32 (w : Acorn.Wire.WireInterface) :
    or2MaxPayloadBytes w < 2 ^ 32 :=
  Nat.lt_of_le_of_lt (or2MaxPayloadBytes_le_55mb w) (by decide)

@[expose] def or2ZStatsWireLayout : Checkpoint.WireLayout :=
  .pair (.field 1 finite64WireLayout) (.pair (.field 2 nonnegFinite64WireLayout)
    (.pair (.field 3 nonnegFinite64WireLayout) (.pair (.field 4 nonnegFinite64WireLayout) (.field 5 finite64WireLayout))))

@[expose] def or2ChanInfoSnapWireLayout : Checkpoint.WireLayout :=
  .pair (.field 1 (.pair (.field 1 .u64) (.pair (.field 2 .u32) (.pair (.field 3 .u64) (.field 4 .u64)))))
    (.field 2 (.pair (.field 1 or2ZStatsWireLayout) (.pair (.field 2 .bool) (.field 3 .bool))))

@[expose] def or2PairSlotSnapWireLayout : Checkpoint.WireLayout :=
  .pair (.field 1 (.pair (.field 1 (.pair (.field 1 .u16) (.field 2 .u16)))
                         (.field 2 (.pair (.field 1 .u32) (.pair (.field 2 .u32) (.field 3 .u64))))))
        (.field 2 (.pair (.field 1 or2ZStatsWireLayout) (.pair (.field 2 .bool) (.field 3 .bool))))

@[expose] def or2BaseSnapLayout : Checkpoint.WireLayout → Prop :=
  let vf := Checkpoint.WireLayout.map1 .vector Acorn.DiagonalRtu.finite32Layout
  Checkpoint.WireLayout.map2 .pair (Checkpoint.WireLayout.exact (.field 1 .u64))
    (Checkpoint.WireLayout.map2 .pair (Checkpoint.WireLayout.exact (.field 2 nonnegFinite64WireLayout))
      (Checkpoint.WireLayout.map2 .pair (Checkpoint.WireLayout.exact (.field 3 .bool))
        (Checkpoint.WireLayout.map2 .pair (Checkpoint.WireLayout.map1 (.field 4) vf)
          (Checkpoint.WireLayout.map1 (.field 5) vf))))

@[expose] def or2ChanBankSnapLayout : Checkpoint.WireLayout → Prop :=
  let vf := Checkpoint.WireLayout.map1 .vector Acorn.DiagonalRtu.finite32Layout
  Checkpoint.WireLayout.map2 .pair
    (Checkpoint.WireLayout.exact
      (.field 1 (.pair (.field 1 (.pair (.field 1 (.vector or2ChanInfoSnapWireLayout)) (.field 2 (.vector .u16))))
                       (.field 2 (.pair (.field 1 .u16) (.field 2 (.boundedList .u16)))))))
    (Checkpoint.WireLayout.map1 (.field 2)
      (Checkpoint.WireLayout.map2 .pair
        (Checkpoint.WireLayout.exact (.field 1 (.pair (.field 1 (.vector .u32)) (.field 2 (.vector .u32)))))
        (Checkpoint.WireLayout.map1 (.field 2)
          (Checkpoint.WireLayout.map2 .pair (Checkpoint.WireLayout.exact (.field 1 (.vector .u64)))
            (Checkpoint.WireLayout.map1 (.field 2)
              (Checkpoint.WireLayout.map2 .pair (Checkpoint.WireLayout.map1 (.field 1) vf)
                (Checkpoint.WireLayout.map1 (.field 2) vf)))))))

@[expose] def or2PairBankSnapLayout : Checkpoint.WireLayout → Prop :=
  let vf := Checkpoint.WireLayout.map1 .vector Acorn.DiagonalRtu.finite32Layout
  Checkpoint.WireLayout.map2 .pair
    (Checkpoint.WireLayout.exact
      (.field 1 (.pair (.field 1 (.pair (.field 1 (.vector or2PairSlotSnapWireLayout))
                                        (.field 2 (.pair (.field 1 .u64) (.field 2 .u64)))))
                       (.field 2 (.boundedList .u16)))))
    (Checkpoint.WireLayout.map1 (.field 2)
      (Checkpoint.WireLayout.map2 .pair
        (Checkpoint.WireLayout.exact (.field 1 (.pair (.field 1 (.vector .u32)) (.field 2 (.vector .u32)))))
        (Checkpoint.WireLayout.map1 (.field 2)
          (Checkpoint.WireLayout.map2 .pair (Checkpoint.WireLayout.exact (.field 1 (.vector .u64)))
            (Checkpoint.WireLayout.map1 (.field 2) vf)))))

@[expose] def or2AllocTableSnapLayout : Checkpoint.WireLayout → Prop :=
  let vf := Checkpoint.WireLayout.map1 .vector Acorn.DiagonalRtu.finite32Layout
  let vBeta := Checkpoint.WireLayout.exact
    (.vector (.range32 or2BetaLinRange.lower.bits or2BetaLinRange.upper.bits .binary32))
  let vNn := Checkpoint.WireLayout.exact (.vector (.refine 0x4e4f4e4e45473332 .binary32))
  Checkpoint.WireLayout.map2 .pair
    (Checkpoint.WireLayout.exact
      (.field 1 (.pair (.field 1 (.pair (.field 1 (.vector .u64)) (.field 2 (.vector .bool))))
                       (.field 2 (.pair (.field 1 (.vector .u64)) (.field 2 .u64))))))
    (Checkpoint.WireLayout.map1 (.field 2)
      (Checkpoint.WireLayout.map2 .pair
        (Checkpoint.WireLayout.map1 (.field 1)
          (Checkpoint.WireLayout.map2 .pair (Checkpoint.WireLayout.map1 (.field 1) vf)
            (Checkpoint.WireLayout.map1 (.field 2) vBeta)))
        (Checkpoint.WireLayout.map1 (.field 2)
          (Checkpoint.WireLayout.map2 .pair (Checkpoint.WireLayout.map1 (.field 1) vf)
            (Checkpoint.WireLayout.map1 (.field 2) vNn)))))

@[expose] def or2ActiveFeatSnapLayout : Checkpoint.WireLayout → Prop :=
  Checkpoint.WireLayout.map2 .pair (Checkpoint.WireLayout.exact (.field 1 .u64))
    (Checkpoint.WireLayout.map2 .pair (Checkpoint.WireLayout.exact (.field 2 .u32))
      (Checkpoint.WireLayout.map2 .pair (Checkpoint.WireLayout.exact (.field 3 .u16))
        (Checkpoint.WireLayout.map1 (.field 4) Acorn.DiagonalRtu.finite32Layout)))

@[expose] def or2PrevCacheSnapLayout : Checkpoint.WireLayout → Prop :=
  let vf := Checkpoint.WireLayout.map1 .vector Acorn.DiagonalRtu.finite32Layout
  Checkpoint.WireLayout.map2 .pair
    (Checkpoint.WireLayout.map1 (.field 1) (Checkpoint.WireLayout.map1 .boundedList or2ActiveFeatSnapLayout))
    (Checkpoint.WireLayout.map2 .pair
      (Checkpoint.WireLayout.exact (.field 2 (.boundedList (.pair (.field 1 .u16) (.field 2 .u64)))))
      (Checkpoint.WireLayout.map1 (.field 3) vf))

@[expose] def or2StateLayout : Checkpoint.WireLayout → Prop :=
  Checkpoint.WireLayout.map1 (.refine 0x4f52325354415431)
    (Checkpoint.WireLayout.map2 .pair
      (Checkpoint.WireLayout.map1 (.field 1)
        (Checkpoint.WireLayout.map2 .pair (Checkpoint.WireLayout.map1 (.field 1) or2BaseSnapLayout)
          (Checkpoint.WireLayout.map1 (.field 2) or2ChanBankSnapLayout)))
      (Checkpoint.WireLayout.map1 (.field 2)
        (Checkpoint.WireLayout.map2 .pair (Checkpoint.WireLayout.map1 (.field 1) or2PairBankSnapLayout)
          (Checkpoint.WireLayout.map1 (.field 2)
            (Checkpoint.WireLayout.map2 .pair (Checkpoint.WireLayout.map1 (.field 1) or2AllocTableSnapLayout)
              (Checkpoint.WireLayout.map1 (.field 2) or2PrevCacheSnapLayout))))))

theorem or2StateFormat_layout_eq (w : Acorn.Wire.WireInterface) :
    (or2StateFormat_boundedExact w).layout = or2StateLayout := by
  simp only [or2StateLayout, or2BaseSnapLayout, or2ChanBankSnapLayout, or2ChanInfoSnapWireLayout,
    or2PairBankSnapLayout, or2PairSlotSnapWireLayout, or2AllocTableSnapLayout,
    or2PrevCacheSnapLayout, or2ActiveFeatSnapLayout, or2ZStatsWireLayout,
    finite64WireLayout, nonnegFinite64WireLayout,
    or2StateFormat_boundedExact, or2BaseSnapFormat_be, or2ChanBankSnapFormat_be,
    or2ChanInfoSnapFormat_be, or2PairBankSnapFormat_be, or2PairSlotSnapFormat_be,
    or2AllocTableSnapFormat_be, or2PrevCacheSnapFormat_be, or2ActiveFeatSnapFormat_be,
    or2PrevTokSnapFormat_be, or2ZStatsFormat_be,
    finite64Format_layout_eq, nonnegFinite64Format_layout_eq,
    finite64Layout, nonnegFinite64Layout,
    Acorn.CompactTrunk.bounded32Format_boundedExact,
    Acorn.DiagonalRtu.finite32Format_layout_eq,
    nonnegFinite32Format_layout_eq, nonnegFinite32Layout,
    Checkpoint.Format.BoundedExact.named, Checkpoint.Format.filterMap_boundedExact,
    Checkpoint.Format.pair_boundedExact, Checkpoint.Format.vector_boundedExact,
    Checkpoint.Format.boundedList_boundedExact, Checkpoint.Format.bool_boundedExact,
    Checkpoint.Format.filterMapRange32_boundedExact, Checkpoint.Format.ofCodecBounded,
    Checkpoint.binary32Codec_boundedCanonical, Checkpoint.u16Codec_boundedCanonical,
    Checkpoint.u32Codec_boundedCanonical, Checkpoint.u64Codec_boundedCanonical,
    Checkpoint.WireLayout.map1_exact, Checkpoint.WireLayout.map2_exact]

set_option maxRecDepth 8192 in
theorem or2StateLayout_specHash :
    Checkpoint.WireLayout.SpecHash or2StateLayout 0x500873bc642a7c4f := by
  have hVf : Checkpoint.WireLayout.SpecHash
      (Checkpoint.WireLayout.map1 .vector Acorn.DiagonalRtu.finite32Layout) 0xb81e442175bf88c0 :=
    Checkpoint.WireLayout.SpecHash.of_eq Acorn.DiagonalRtu.finite32Layout_specHash.map1_vector
      (by decide)
  have hBase : Checkpoint.WireLayout.SpecHash or2BaseSnapLayout 0x9cc451c7e5c6605a := by
    unfold or2BaseSnapLayout nonnegFinite64WireLayout
    exact Checkpoint.WireLayout.SpecHash.of_eq
      ((Checkpoint.WireLayout.SpecHash.of_exact rfl).map2_pair
        ((Checkpoint.WireLayout.SpecHash.of_exact rfl).map2_pair
          ((Checkpoint.WireLayout.SpecHash.of_exact rfl).map2_pair
            ((hVf.map1_field 4).map2_pair (hVf.map1_field 5))))) (by decide)
  have hChB : Checkpoint.WireLayout.SpecHash or2ChanBankSnapLayout 0x697fbf8d0e75dd42 := by
    unfold or2ChanBankSnapLayout or2ChanInfoSnapWireLayout or2ZStatsWireLayout
      finite64WireLayout nonnegFinite64WireLayout
    exact Checkpoint.WireLayout.SpecHash.of_eq
      ((Checkpoint.WireLayout.SpecHash.of_exact rfl).map2_pair
        (((Checkpoint.WireLayout.SpecHash.of_exact rfl).map2_pair
          (((Checkpoint.WireLayout.SpecHash.of_exact rfl).map2_pair
            (((hVf.map1_field 1).map2_pair (hVf.map1_field 2)).map1_field 2)).map1_field 2)).map1_field 2))
      (by decide)
  have hPrB : Checkpoint.WireLayout.SpecHash or2PairBankSnapLayout 0x1ac259cae6e27198 := by
    unfold or2PairBankSnapLayout or2PairSlotSnapWireLayout or2ZStatsWireLayout
      finite64WireLayout nonnegFinite64WireLayout
    exact Checkpoint.WireLayout.SpecHash.of_eq
      ((Checkpoint.WireLayout.SpecHash.of_exact rfl).map2_pair
        (((Checkpoint.WireLayout.SpecHash.of_exact rfl).map2_pair
          (((Checkpoint.WireLayout.SpecHash.of_exact rfl).map2_pair
            (hVf.map1_field 2)).map1_field 2)).map1_field 2)) (by decide)
  have hAl : Checkpoint.WireLayout.SpecHash or2AllocTableSnapLayout 0x208e9dd0385e41be := by
    unfold or2AllocTableSnapLayout
    exact Checkpoint.WireLayout.SpecHash.of_eq
      ((Checkpoint.WireLayout.SpecHash.of_exact rfl).map2_pair
        (((((hVf.map1_field 1).map2_pair
            ((Checkpoint.WireLayout.SpecHash.of_exact rfl).map1_field 2)).map1_field 1).map2_pair
          (((hVf.map1_field 1).map2_pair
            ((Checkpoint.WireLayout.SpecHash.of_exact rfl).map1_field 2)).map1_field 2)).map1_field 2))
      (by decide)
  have hAf : Checkpoint.WireLayout.SpecHash or2ActiveFeatSnapLayout 0xf916d026443c39c2 := by
    unfold or2ActiveFeatSnapLayout
    exact Checkpoint.WireLayout.SpecHash.of_eq
      ((Checkpoint.WireLayout.SpecHash.of_exact rfl).map2_pair
        ((Checkpoint.WireLayout.SpecHash.of_exact rfl).map2_pair
          ((Checkpoint.WireLayout.SpecHash.of_exact rfl).map2_pair
            (Acorn.DiagonalRtu.finite32Layout_specHash.map1_field 4)))) (by decide)
  have hBlAf : Checkpoint.WireLayout.SpecHash
      (Checkpoint.WireLayout.map1 .boundedList or2ActiveFeatSnapLayout)
      (Acorn.Rng.hash2 0xf916d026443c39c2 0x10 0x106) := by
    obtain ⟨l, hl, hh⟩ := hAf
    exact ⟨.boundedList l, by rw [hl]; exact Checkpoint.WireLayout.map1_exact .boundedList l,
      by simp only [Checkpoint.WireLayout.hash, hh]⟩
  have hPrev : Checkpoint.WireLayout.SpecHash or2PrevCacheSnapLayout 0xb4342c43611b1243 := by
    unfold or2PrevCacheSnapLayout
    exact Checkpoint.WireLayout.SpecHash.of_eq
      ((hBlAf.map1_field 1).map2_pair
        ((Checkpoint.WireLayout.SpecHash.of_exact rfl).map2_pair (hVf.map1_field 3))) (by decide)
  unfold or2StateLayout
  exact Checkpoint.WireLayout.SpecHash.of_eq
    (((((hBase.map1_field 1).map2_pair (hChB.map1_field 2)).map1_field 1).map2_pair
      (((hPrB.map1_field 1).map2_pair
        (((hAl.map1_field 1).map2_pair (hPrev.map1_field 2)).map1_field 2)).map1_field 2)).map1_refine
      0x4f52325354415431) (by decide)

@[expose] def or2FamilyId : UInt64 := 0x4f5232414c4c4f31

@[expose] def or2EnvelopeVersion : UInt32 := 1

@[expose] def or2SchemaTag : UInt64 := 0xe57796661aabc3c5

@[expose] def or2EnvelopeSpec (w : Acorn.Wire.WireInterface) : Checkpoint.EnvelopeSpec where
  familyId := or2FamilyId
  version := or2EnvelopeVersion
  schemaTag := or2SchemaTag
  layout := or2StateLayout
  layoutExact := or2StateLayout_specHash.toLayoutExact _ _ _ (by decide)
  maxPayloadBytes := or2MaxPayloadBytes w
  maxPayloadFits := or2MaxPayloadBytes_lt_pow32 w

@[expose] def or2EnvelopeFormat (w : Acorn.Wire.WireInterface) :
    Checkpoint.Format { s : Or2State // Or2WellFormed w s } :=
  Checkpoint.taggedFormat (or2EnvelopeSpec w) (or2StateFormat w)

def or2EnvelopeFormat_boundedExact (w : Acorn.Wire.WireInterface) :
    (or2EnvelopeFormat w).BoundedExact :=
  Checkpoint.taggedFormat_boundedExact (or2EnvelopeSpec w)
    (or2StateFormat_boundedExact w)
    (Nat.le_of_eq (or2StateFormat_maxBytes_eq w))
    (or2StateFormat_layout_eq w).symm

@[expose] def or2EncodeState (w : Acorn.Wire.WireInterface)
    (s : { s : Or2State // Or2WellFormed w s }) : List UInt8 :=
  Checkpoint.encodeEnvelope (or2EnvelopeSpec w) (or2StateFormat w) s

@[expose] def or2DecodeState (w : Acorn.Wire.WireInterface)
    (bytes : List UInt8) :
    Except Checkpoint.EnvelopeError { s : Or2State // Or2WellFormed w s } :=
  Checkpoint.decodeEnvelopeExact (or2EnvelopeSpec w) (or2StateFormat w) bytes

@[expose] def or2MaxEnvelopeBytes (w : Acorn.Wire.WireInterface) : Nat :=
  Checkpoint.envelopeHeaderBytes + (or2EnvelopeSpec w).maxPayloadBytes

theorem or2EncodeState_length_le_maxEnvelopeBytes (w : Acorn.Wire.WireInterface)
    (s : { s : Or2State // Or2WellFormed w s }) :
    (or2EncodeState w s).length ≤ or2MaxEnvelopeBytes w := by
  have h := (or2EnvelopeFormat_boundedExact w).encodedBounded s
  simpa only [or2EncodeState, Checkpoint.encodeEnvelope, or2EnvelopeFormat,
    or2EnvelopeFormat_boundedExact, or2MaxEnvelopeBytes, or2EnvelopeSpec,
    or2StateFormat_maxBytes_eq,
    Checkpoint.taggedFormat_boundedExact, Checkpoint.CodecResourceBounds.framed,
    Checkpoint.CodecResourceBounds.pair, Checkpoint.CodecResourceBounds.fixedBytes,
    Checkpoint.CodecResourceBounds.wrap] using h

theorem or2Envelope_roundtrip (w : Acorn.Wire.WireInterface)
    (s : { s : Or2State // Or2WellFormed w s }) :
    or2DecodeState w (or2EncodeState w s) = .ok s :=
  Checkpoint.decodeEnvelopeExact_roundtrip (or2EnvelopeSpec w)
    (or2StateFormat_boundedExact w)
    (Nat.le_of_eq (or2StateFormat_maxBytes_eq w)) s

theorem or2Envelope_canonical (w : Acorn.Wire.WireInterface)
    (bytes : List UInt8) (s : { s : Or2State // Or2WellFormed w s })
    (hDec : or2DecodeState w bytes = .ok s) :
    bytes = or2EncodeState w s :=
  Checkpoint.decodeEnvelopeExact_canonical (or2EnvelopeSpec w)
    (or2StateFormat_boundedExact w)
    (Nat.le_of_eq (or2StateFormat_maxBytes_eq w)) bytes s hDec

theorem or2EnvelopeSpec_bounds (w : Acorn.Wire.WireInterface) :
    (or2EnvelopeSpec w).maxPayloadBytes = or2MaxPayloadBytes w ∧
    (or2EnvelopeSpec w).maxPayloadBytes ≤ 55000000 ∧
    (or2EnvelopeSpec w).schemaTag = or2SchemaTag ∧
    (or2EnvelopeSpec w).version = or2EnvelopeVersion :=
  ⟨rfl, or2MaxPayloadBytes_le_55mb w, rfl, rfl⟩

end Acorn.Or2
