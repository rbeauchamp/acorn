module

public import AcornPrimitives.Or2Core

public section

namespace Acorn.Or2

open Acorn.R2A2Cap

structure ChProbeRes where
  found : Bool
  idx : Nat

structure ChanVictimAcc where
  foundNonAdm : Bool
  bestNonAdmSlot : Nat
  bestNonAdmLru : UInt64
  bestAllSlot : Nat
  bestAllLru : UInt64

structure ChanAllocRes where
  chan : Or2ChanBank
  pair : Or2PairBank
  slot : UInt16

structure PairDecodeRes where
  slotA : UInt16
  slotB : UInt16

structure PairAssignRes where
  pairs : Array Or2PairSlot
  cursor : UInt64

structure Or2UtilCtx where
  y64 : Binary64
  hatY0 : Binary64
  err0 : Binary64
  e0 : Binary64
  sNorm64 : Binary64
  ap64 : Binary64
  lu64 : Binary64
  om64 : Binary64
  e0Scale : Binary64
  oldB0 : Binary32
  oldBs : Array Binary32

structure SNormHatAcc where
  sNorm64 : Binary64
  hatY0 : Binary64
  oldBs : Array Binary32

structure ChanPredScratch where
  prevPresent : Array Bool
  prevSlotVal : Array UInt64
  prevSlotErr : Array Binary64

structure ChanPredLoopAcc where
  chan : Or2ChanBank
  scratch : ChanPredScratch

structure ChanCellHitRes where
  hit : Bool
  way : Nat

structure ChanCellOut where
  tag : Array UInt32
  gen : Array UInt32
  lru : Array UInt64
  mu0 : Array Binary32
  mus : Array Binary32
  g64 : Binary64
  ec : Binary64
  evalSeen : UInt64

structure PairPredOut where
  tag : Array UInt32
  gen : Array UInt32
  lru : Array UInt64
  mu : Array Binary32
  g64 : Binary64
  evalSeen : UInt64

structure PairLoopAcc where
  pair : Or2PairBank
  rawAdm : Array UInt16

structure AllocLookupRes where
  alloc : Or2AllocTable
  entry : UInt32

structure RegTokAcc where
  chan : Or2ChanBank
  pair : Or2PairBank
  curToks : Array Or2PrevTok
  curPresent : Array Bool
  curSlotVal : Array UInt64

structure Or2LiveFeat where
  featIdx : Nat
  beta1 : Binary32

structure ReadoutPass1Acc where
  vAlloc : Array Binary32
  live : Array Or2LiveFeat
  eff : Binary32

structure ReadoutPass3Acc where
  wAlloc : Array Binary32
  hAlloc : Array Binary32

@[expose, noinline] def or2InitBaseCosted (cfg : Or2Config) :
    CostedWith Or2Site Or2BaseState :=
  CostedWith.bind (or2ReplicateArrayCosted cfg.actCount Binary32.zero) fun b0 =>
    CostedWith.bind (or2ReplicateArrayCosted (cfg.actCount * cfg.scalCount) Binary32.zero) fun bs =>
      CostedWith.op .scalarOp
        { stepIdx := 0
          baseE0 := PortableTrig.zero64
          hasBaseE0 := false
          baseB0 := b0
          baseBs := bs }

@[expose, noinline] def or2InitChanBankCosted (cfg : Or2Config) :
    CostedWith Or2Site Or2ChanBank :=
  CostedWith.bind (or2ReplicateArrayCosted cMax Or2ChanInfo.empty) fun chans =>
    CostedWith.bind (or2ReplicateArrayCosted chMapSize chMapEmpty) fun chMap =>
      CostedWith.bind (or2ReplicateArrayCosted chPredCells (0 : UInt32)) fun tag =>
        CostedWith.bind (or2ReplicateArrayCosted chPredCells (0 : UInt32)) fun gen =>
          CostedWith.bind (or2ReplicateArrayCosted chPredCells (0 : UInt64)) fun lru =>
            CostedWith.bind (or2ReplicateArrayCosted chPredCells Binary32.zero) fun mu0 =>
              CostedWith.bind
                (or2ReplicateArrayCosted (chPredCells * cfg.scalCount) Binary32.zero) fun mus =>
                  CostedWith.op .scalarOp
                    { chans := chans
                      chMap := chMap
                      nChans := 0
                      chCellTag := tag
                      chCellGen := gen
                      chCellLru := lru
                      chCellMu0 := mu0
                      chCellMus := mus
                      admittedChans := Array.mkEmpty kSingMax }

@[expose, noinline] def or2InitPairBankCosted (seed : UInt64) :
    CostedWith Or2Site Or2PairBank :=
  let pSeed := Acorn.Rng.mix64 (seed ^^^ 0x6a09e667f3bcc908)
  CostedWith.bind (or2ReplicateArrayCosted pPair Or2PairSlot.empty) fun pairs =>
    CostedWith.bind (or2ReplicateArrayCosted pairPredCells (0 : UInt32)) fun tag =>
      CostedWith.bind (or2ReplicateArrayCosted pairPredCells (0 : UInt32)) fun gen =>
        CostedWith.bind (or2ReplicateArrayCosted pairPredCells (0 : UInt64)) fun lru =>
          CostedWith.bind (or2ReplicateArrayCosted pairPredCells Binary32.zero) fun mu =>
            CostedWith.op .scalarOp
              { pairs := pairs
                prCellTag := tag
                prCellGen := gen
                prCellLru := lru
                prCellMu := mu
                pairCursor := pSeed
                pairSeed := pSeed
                admittedPairs := Array.mkEmpty kPairMax }

@[expose, noinline] def or2InitAllocTableCosted (cfg : Or2Config) :
    CostedWith Or2Site Or2AllocTable :=
  let cap := cfg.allocCap
  let wTotal := cap * cfg.actCount * cfg.basisDim
  let betaInit := or2UpdateBeta32 cfg.allocBetaInit .zero
  CostedWith.bind (or2ReplicateArrayCosted cap (0 : UInt64)) fun keys =>
    CostedWith.bind (or2ReplicateArrayCosted cap false) fun occ =>
      CostedWith.bind (or2ReplicateArrayCosted cap (0 : UInt64)) fun lru =>
        CostedWith.bind (or2ReplicateArrayCosted wTotal Binary32.zero) fun wA =>
          CostedWith.bind (or2ReplicateArrayCosted wTotal betaInit) fun bA =>
            CostedWith.bind (or2ReplicateArrayCosted wTotal Binary32.zero) fun hA =>
              CostedWith.bind (or2ReplicateArrayCosted wTotal Binary32.zero) fun vA =>
                CostedWith.op .scalarOp
                  { allocKey := keys
                    allocOcc := occ
                    allocLru := lru
                    wAlloc := wA
                    betaAlloc := bA
                    hAlloc := hA
                    vAlloc := vA
                    diagAllocEvictions := 0 }

@[expose, noinline] def or2InitPrevCacheCosted (cfg : Or2Config) :
    CostedWith Or2Site Or2PrevCache :=
  CostedWith.bind (or2ReplicateArrayCosted cfg.scalCount Binary32.zero) fun pScal =>
    CostedWith.op .scalarOp
      { prevFeats := #[]
        prevToks := #[]
        prevScal := pScal }

@[expose, noinline] def or2InitCosted (cfg : Or2Config) (seed : UInt64) :
    CostedWith Or2Site Or2State :=
  CostedWith.bind (or2InitBaseCosted cfg) fun base =>
    CostedWith.bind (or2InitChanBankCosted cfg) fun chan =>
      CostedWith.bind (or2InitPairBankCosted seed) fun pair =>
        CostedWith.bind (or2InitAllocTableCosted cfg) fun alloc =>
          CostedWith.bind (or2InitPrevCacheCosted cfg) fun prev =>
            CostedWith.op .scalarOp
              { base := base, chan := chan, pair := pair, alloc := alloc, prev := prev }

@[expose, noinline] def or2Init (w : Acorn.Wire.WireInterface) (seed : UInt64) : Or2State :=
  (or2InitCosted (Or2Config.forWire w) seed).val

@[expose] def probeChMapRecCosted (chans : Array Or2ChanInfo) (chMap : Array UInt16)
    (chId : UInt64) : Nat → Nat → CostedWith Or2Site ChProbeRes
  | 0, idx => CostedWith.op .chanLookup ⟨false, idx⟩
  | fuel + 1, idx =>
    CostedWith.charge .chanLookup <|
      let slotU := getU16 chMap idx
      if slotU == chMapEmpty then
        CostedWith.op .chanLookup ⟨false, idx⟩
      else
        let slot := slotU.toNat
        let c := getChan chans slot
        if slot < cMax && c.valid && c.chId == chId then
          CostedWith.op .chanLookup ⟨true, slot⟩
        else
          probeChMapRecCosted chans chMap chId fuel ((idx + 1) % chMapSize)

@[expose] def insertChMapRecCosted (chMap : Array UInt16) (slot : UInt16) :
    Nat → Nat → CostedWith Or2Site (Array UInt16)
  | 0, idx => CostedWith.op .chanEvict (setU16 chMap idx slot)
  | fuel + 1, idx =>
    CostedWith.charge .chanEvict <|
      if getU16 chMap idx == chMapEmpty then
        CostedWith.op .chanEvict (setU16 chMap idx slot)
      else
        insertChMapRecCosted chMap slot fuel ((idx + 1) % chMapSize)

@[expose, noinline] def rebuildChMapCosted (chans : Array Or2ChanInfo) :
    CostedWith Or2Site (Array UInt16) :=
  CostedWith.bind (or2ReplicateArrayCosted chMapSize chMapEmpty) fun emptyMap =>
    or2FoldNatCosted cMax emptyMap fun curMap s =>
      let c := getChan chans s
      CostedWith.ite c.valid
        (fun _ =>
          let startIdx := ((Acorn.Rng.mix64 c.chId) &&& (chMapSize - 1).toUInt64).toNat
          insertChMapRecCosted curMap s.toUInt16 chMapSize startIdx)
        (fun _ => CostedWith.op .chanEvict curMap)

@[expose, noinline] def findEvictChanVictimStep (chans : Array Or2ChanInfo)
    (acc : ChanVictimAcc) (s : Nat) : ChanVictimAcc :=
  let c := getChan chans s
  let acc1 :=
    if !c.admitted && (!acc.foundNonAdm || c.lastSeen < acc.bestNonAdmLru) then
      { acc with foundNonAdm := true, bestNonAdmSlot := s, bestNonAdmLru := c.lastSeen }
    else acc
  if c.lastSeen < acc1.bestAllLru then
    { acc1 with bestAllSlot := s, bestAllLru := c.lastSeen }
  else acc1

@[expose, noinline] def findEvictChanVictimCosted (chans : Array Or2ChanInfo) :
    CostedWith Or2Site Nat :=
  let init : ChanVictimAcc :=
    { foundNonAdm := false
      bestNonAdmSlot := 0
      bestNonAdmLru := or2U64Max
      bestAllSlot := 0
      bestAllLru := or2U64Max }
  CostedWith.bind
    (or2FoldNatCosted cMax init fun acc s =>
      CostedWith.op .chanEvict (findEvictChanVictimStep chans acc s))
    fun res =>
      CostedWith.op .chanEvict (if res.foundNonAdm then res.bestNonAdmSlot else res.bestAllSlot)

@[expose, noinline] def invalidatePairsForSlotCosted (pairs : Array Or2PairSlot) (slot : UInt16) :
    CostedWith Or2Site (Array Or2PairSlot) :=
  or2FoldNatCosted pPair pairs fun curPairs p =>
    let pr := getPair curPairs p
    let nextPairs :=
      if pr.active && (pr.slotA == slot || pr.slotB == slot) then
        setPair curPairs p { Or2PairSlot.empty with gen := nextGenU32 pr.gen }
      else curPairs
    CostedWith.op .chanEvict nextPairs

@[expose, noinline] def evictAndInsertChanCosted (chan : Or2ChanBank) (pair : Or2PairBank)
    (stepIdx chId : UInt64) : CostedWith Or2Site ChanAllocRes :=
  let { chans, chMap := _, nChans, chCellTag, chCellGen, chCellLru,
        chCellMu0, chCellMus, admittedChans } := chan
  let { pairs, prCellTag, prCellGen, prCellLru, prCellMu,
        pairCursor, pairSeed, admittedPairs } := pair
  CostedWith.bind (findEvictChanVictimCosted chans) fun victim =>
    let slot := if victim < cMax then victim else 0
    let old := getChan chans slot
    let fresh : Or2ChanInfo :=
      { Or2ChanInfo.empty with
        chId := chId
        gen := nextGenU32 old.gen
        lastSeen := stepIdx
        valid := true }
    let chans' := setChan chans slot fresh
    CostedWith.bind (invalidatePairsForSlotCosted pairs slot.toUInt16) fun pairs' =>
      CostedWith.bind (rebuildChMapCosted chans') fun chMap' =>
        CostedWith.op .chanEvict
          { chan :=
              { chans := chans'
                chMap := chMap'
                nChans := nChans
                chCellTag := chCellTag
                chCellGen := chCellGen
                chCellLru := chCellLru
                chCellMu0 := chCellMu0
                chCellMus := chCellMus
                admittedChans := admittedChans }
            pair :=
              { pairs := pairs'
                prCellTag := prCellTag
                prCellGen := prCellGen
                prCellLru := prCellLru
                prCellMu := prCellMu
                pairCursor := pairCursor
                pairSeed := pairSeed
                admittedPairs := admittedPairs }
            slot := slot.toUInt16 }

@[expose, noinline] def findOrAllocChanCosted (chan : Or2ChanBank) (pair : Or2PairBank)
    (stepIdx chId : UInt64) : CostedWith Or2Site ChanAllocRes :=
  let startIdx := ((Acorn.Rng.mix64 chId) &&& (chMapSize - 1).toUInt64).toNat
  CostedWith.bind (probeChMapRecCosted chan.chans chan.chMap chId chMapSize startIdx) fun pr =>
    CostedWith.ite pr.found
      (fun _ =>
        let { chans, chMap, nChans, chCellTag, chCellGen, chCellLru,
              chCellMu0, chCellMus, admittedChans } := chan
        let c := getChan chans pr.idx
        let chans' := setChan chans pr.idx { c with lastSeen := stepIdx }
        CostedWith.op .chanLookup
          { chan :=
              { chans := chans', chMap := chMap, nChans := nChans,
                chCellTag := chCellTag, chCellGen := chCellGen, chCellLru := chCellLru,
                chCellMu0 := chCellMu0, chCellMus := chCellMus,
                admittedChans := admittedChans }
            pair := pair
            slot := pr.idx.toUInt16 })
      (fun _ =>
        CostedWith.ite (decide (chan.nChans.toNat < cMax))
          (fun _ =>
            let { chans, chMap, nChans, chCellTag, chCellGen, chCellLru,
                  chCellMu0, chCellMus, admittedChans } := chan
            let slot := nChans.toNat
            let fresh : Or2ChanInfo :=
              { Or2ChanInfo.empty with
                chId := chId, gen := 1, lastSeen := stepIdx, valid := true }
            let chans' := setChan chans slot fresh
            let chMap' := setU16 chMap pr.idx slot.toUInt16
            CostedWith.op .chanLookup
              { chan :=
                  { chans := chans', chMap := chMap', nChans := nChans + 1,
                    chCellTag := chCellTag, chCellGen := chCellGen, chCellLru := chCellLru,
                    chCellMu0 := chCellMu0, chCellMus := chCellMus,
                    admittedChans := admittedChans }
                pair := pair
                slot := slot.toUInt16 })
          (fun _ => evictAndInsertChanCosted chan pair stepIdx chId))

@[expose] def gcd64RecCosted : Nat → UInt64 → UInt64 → CostedWith Or2Site UInt64
  | 0, a, _ => CostedWith.op .pairAssign a
  | fuel + 1, a, b =>
    CostedWith.charge .pairAssign <|
      if b == 0 then CostedWith.op .pairAssign a
      else gcd64RecCosted fuel b (a % b)

@[expose] def findCoprimeStrideRecCosted (totalPairs : UInt64) :
    Nat → UInt64 → CostedWith Or2Site UInt64
  | 0, _ => CostedWith.op .pairAssign 1
  | fuel + 1, stride =>
    CostedWith.charge .pairAssign <|
      CostedWith.bind (gcd64RecCosted or2GcdFuel stride totalPairs) fun g =>
        CostedWith.ite (g == 1)
          (fun _ => CostedWith.op .pairAssign stride)
          (fun _ =>
            let nextS := stride + 1
            let wrapped := if totalPairs ≤ nextS then 1 else nextS
            findCoprimeStrideRecCosted totalPairs fuel wrapped)

@[expose] def decodePairRecCosted (k : UInt64) :
    Nat → UInt32 → UInt32 → CostedWith Or2Site PairDecodeRes
  | 0, lo, _ =>
    let tri := (lo.toUInt64 * (lo - 1).toUInt64) / 2
    let a := if tri ≤ k then (k - tri).toUInt16 else 0
    let aSafe := if a.toNat < cMax then a else 0
    let bSafe := if lo.toNat < cMax then lo.toUInt16 else 0
    CostedWith.op .pairAssign ⟨aSafe, bSafe⟩
  | fuel + 1, lo, hi =>
    CostedWith.charge .pairAssign <|
      if hi ≤ lo then
        let tri := (lo.toUInt64 * (lo - 1).toUInt64) / 2
        let a := if tri ≤ k then (k - tri).toUInt16 else 0
        let aSafe := if a.toNat < cMax then a else 0
        let bSafe := if lo.toNat < cMax then lo.toUInt16 else 0
        CostedWith.op .pairAssign ⟨aSafe, bSafe⟩
      else
        let mid := (lo + hi + 1) >>> 1
        let tri := (mid.toUInt64 * (mid - 1).toUInt64) / 2
        if tri ≤ k then decodePairRecCosted k fuel mid hi
        else decodePairRecCosted k fuel lo (mid - 1)

@[expose, noinline] def isPairActiveCosted (pairs : Array Or2PairSlot) (a b : UInt16) :
    CostedWith Or2Site Bool :=
  or2FoldNatCosted pPair false fun hit p =>
    let pr := getPair pairs p
    let matched := pr.active && pr.slotA == a && pr.slotB == b
    CostedWith.op .pairAssign (hit || matched)

@[expose] def tryAssignPairRecCosted (pIdx nChans : Nat) (totalPairs stride : UInt64) :
    Nat → Array Or2PairSlot → UInt64 → CostedWith Or2Site PairAssignRes
  | 0, pairs, cursor => CostedWith.op .pairAssign ⟨pairs, cursor⟩
  | fuel + 1, pairs, cursor =>
    CostedWith.charge .pairAssign <|
      let cursor' := if totalPairs == 0 then 0 else (cursor + stride) % totalPairs
      let hi : UInt32 := (nChans - 1).toUInt32
      CostedWith.bind (decodePairRecCosted cursor' or2DecodePairFuel 1 hi) fun ab =>
        CostedWith.bind (isPairActiveCosted pairs ab.slotA ab.slotB) fun active =>
          CostedWith.ite active
            (fun _ => tryAssignPairRecCosted pIdx nChans totalPairs stride fuel pairs cursor')
            (fun _ =>
              let old := getPair pairs pIdx
              let fresh : Or2PairSlot :=
                { Or2PairSlot.empty with
                  slotA := ab.slotA
                  slotB := ab.slotB
                  gen := nextGenU32 old.gen
                  active := true }
              CostedWith.op .pairAssign ⟨setPair pairs pIdx fresh, cursor'⟩)

@[expose, noinline] def assignNextPairCosted (pair : Or2PairBank) (pIdx nChans : Nat) :
    CostedWith Or2Site Or2PairBank :=
  let nBound := min cMax nChans
  CostedWith.ite (decide (nBound < 2 ∨ pPair ≤ pIdx))
    (fun _ => CostedWith.op .pairAssign pair)
    (fun _ =>
      let totalPairs : UInt64 := (nBound.toUInt64 * (nBound - 1).toUInt64) / 2
      CostedWith.ite (totalPairs == 0)
        (fun _ => CostedWith.op .pairAssign pair)
        (fun _ =>
          let s0 : UInt64 :=
            if 2 < totalPairs then ((totalPairs * 618033989) / 1000000000) ||| 1 else 1
          let sInit : UInt64 := if totalPairs ≤ s0 then 1 else s0
          CostedWith.bind (findCoprimeStrideRecCosted totalPairs or2CoprimeFuel sInit) fun stride =>
            let maxTry := min totalPairs.toNat (pPair + 16)
            let { pairs, prCellTag, prCellGen, prCellLru, prCellMu,
                  pairCursor, pairSeed, admittedPairs } := pair
            CostedWith.bind
              (tryAssignPairRecCosted pIdx nBound totalPairs stride maxTry pairs pairCursor)
              fun res =>
                CostedWith.op .pairAssign
                  { pairs := res.pairs
                    prCellTag := prCellTag
                    prCellGen := prCellGen
                    prCellLru := prCellLru
                    prCellMu := prCellMu
                    pairCursor := res.cursor
                    pairSeed := pairSeed
                    admittedPairs := admittedPairs }))

@[expose, noinline] def updateZStats (g64 lu64 om64 : Binary64) (st : ZStats)
    (evalSeen : UInt64) : ZStats :=
  let m' := or2Admit64 (or2Add64 (or2Mul64 om64 st.m) (or2Mul64 lu64 g64))
  let s2' := or2AdmitNonneg64 (or2Add64 (or2Mul64 om64 st.s2) (or2Mul64 lu64 (or2Mul64 g64 g64)))
  let s1' := or2AdmitNonneg64 (or2Add64 (or2Mul64 om64 st.s1) lu64)
  let w2' := or2AdmitNonneg64 (or2Add64 (or2Mul64 (or2Mul64 om64 om64) st.w2) (or2Mul64 lu64 lu64))
  let z' :=
    if minEvalSeen ≤ evalSeen.toNat && or2S1Min64.less s1' && or2W2Min64.less w2' then
      let hatS2 := or2Div64 s2' s1'
      let varTerm := or2Add64 (or2Mul64 w2' hatS2) or2ZVarEps64
      if or2ZVarEps64.less varTerm || varTerm == or2ZVarEps64 then
        let denom := PortableTrig.sqrtWide varTerm
        if PortableTrig.zero64.less denom then or2Admit64 (or2Div64 m' denom)
        else PortableTrig.zero64
      else PortableTrig.zero64
    else PortableTrig.zero64
  { m := m', s2 := s2', s1 := s1', w2 := w2', z := z' }

@[expose, noinline] def computeSNormAndHatY0Costed (scalCount bOff : Nat)
    (baseBs prevScal : Array Binary32) (b0Val : Binary32) :
    CostedWith Or2Site SNormHatAcc :=
  let init : SNormHatAcc :=
    { sNorm64 := PortableTrig.one64
      hatY0 := or2Widen b0Val
      oldBs := Array.mkEmpty scalCount }
  or2FoldNatCosted scalCount init fun acc j =>
    let sj := getB32 prevScal j
    let bsj := getB32 baseBs (bOff + j)
    let { sNorm64, hatY0, oldBs } := acc
    let sNorm' :=
      if sj == .zero then sNorm64
      else
        let sj64 := or2Widen sj
        or2Add64 sNorm64 (or2Mul64 sj64 sj64)
    let hatY0' :=
      if sj != .zero && bsj != .zero then
        or2Add64 hatY0 (or2Mul64 (or2Widen bsj) (or2Widen sj))
      else hatY0
    CostedWith.op .scalarOp
      { sNorm64 := sNorm', hatY0 := hatY0', oldBs := oldBs.push bsj }

@[expose, noinline] def updateBaseBsCosted (scalCount bOff : Nat)
    (baseBs prevScal : Array Binary32) (stepB : Binary64) :
    CostedWith Or2Site (Array Binary32) :=
  or2FoldNatCosted scalCount baseBs fun curBs j =>
    let sj := getB32 prevScal j
    let nextBs :=
      if sj == .zero then curBs
      else
        let idx := bOff + j
        let upd := or2Add64 (or2Widen (getB32 curBs idx)) (or2Mul64 stepB (or2Widen sj))
        setB32 curBs idx ((or2Admit32 (or2Narrow upd)).project or2WeightBound)
    CostedWith.op .scalarOp nextBs

@[expose, noinline] def updateBaselineCosted (cfg : Or2Config) (base : Or2BaseState)
    (prevScal : Array Binary32) (pa : Nat) (rewNorm : Binary32) :
    CostedWith Or2Site (Or2BaseState × Or2UtilCtx) :=
  let y32 := (or2Admit32 rewNorm).project or2TdClip
  let y64 := or2Widen y32
  let bOff := pa * cfg.scalCount
  let oldB0 := getB32 base.baseB0 pa
  CostedWith.bind (computeSNormAndHatY0Costed cfg.scalCount bOff base.baseBs prevScal oldB0)
    fun sh =>
      let sNormSafe :=
        if PortableTrig.one64.less sh.sNorm64 then sh.sNorm64 else PortableTrig.one64
      let err0 := or2Sub64 y64 sh.hatY0
      let e0 := or2Mul64 err0 err0
      let ap64 := or2Widen (or2AdmitNonneg32 cfg.alphaP)
      let lu64 := or2Widen (or2AdmitNonneg32 cfg.lambdaU)
      let om64 := or2Sub64 PortableTrig.one64 lu64
      let baseE0' :=
        if !base.hasBaseE0 then or2AdmitNonneg64 e0
        else or2AdmitNonneg64 (or2Add64 (or2Mul64 om64 base.baseE0) (or2Mul64 lu64 e0))
      let e0Scale := or2Add64 baseE0' or2ZVarEps64
      let stepB := or2Div64 (or2Mul64 (or2Widen or2AlphaInitBias) err0) sNormSafe
      let { stepIdx, baseE0 := _, hasBaseE0 := _, baseB0, baseBs } := base
      let newB0 := (or2Admit32 (or2Narrow (or2Add64 (or2Widen oldB0) stepB))).project or2WeightBound
      let baseB0' := setB32 baseB0 pa newB0
      CostedWith.bind (updateBaseBsCosted cfg.scalCount bOff baseBs prevScal stepB) fun baseBs' =>
        CostedWith.op .scalarOp
          ({ stepIdx := stepIdx
             baseE0 := baseE0'
             hasBaseE0 := true
             baseB0 := baseB0'
             baseBs := baseBs' },
           { y64 := y64
             hatY0 := sh.hatY0
             err0 := err0
             e0 := e0
             sNorm64 := sNormSafe
             ap64 := ap64
             lu64 := lu64
             om64 := om64
             e0Scale := e0Scale
             oldB0 := oldB0
             oldBs := sh.oldBs })

@[expose, noinline] def lookup2WayCell (tagArr genArr : Array UInt32) (lruArr : Array UInt64)
    (baseCell : Nat) (cGen tag : UInt32) : ChanCellHitRes :=
  let c0 := baseCell
  let c1 := baseCell + 1
  if getU32 genArr c0 == cGen && getU32 tagArr c0 == tag then ⟨true, 0⟩
  else if getU32 genArr c1 == cGen && getU32 tagArr c1 == tag then ⟨true, 1⟩
  else
    let lu0 := if getU32 genArr c0 == cGen then getU64 lruArr c0 else 0
    let lu1 := if getU32 genArr c1 == cGen then getU64 lruArr c1 else 0
    if lu1 < lu0 then ⟨false, 1⟩ else ⟨false, 0⟩

@[expose, noinline] def updateChanCellMissCosted (scalCount cell : Nat) (tag cGen : UInt32)
    (stepIdx evalSeen : UInt64) (ctx : Or2UtilCtx) (prevScal : Array Binary32)
    (tagArr genArr : Array UInt32) (lruArr : Array UInt64) (mu0Arr musArr : Array Binary32) :
    CostedWith Or2Site ChanCellOut :=
  let sOff := cell * scalCount
  let stepC := or2Div64 (or2Mul64 ctx.ap64 ctx.err0) ctx.sNorm64
  let mu0New := (or2Admit32 (or2Narrow (or2Add64 (or2Widen ctx.oldB0) stepC))).project or2WeightBound
  let tag' := setU32 tagArr cell tag
  let gen' := setU32 genArr cell cGen
  let lru' := setU64 lruArr cell stepIdx
  let mu0' := setB32 mu0Arr cell mu0New
  CostedWith.bind
    (or2FoldNatCosted scalCount musArr fun curMus j =>
      let sj := getB32 prevScal j
      let oldBsj := getB32 ctx.oldBs j
      let val :=
        if sj == .zero then oldBsj
        else
          let upd := or2Add64 (or2Widen oldBsj) (or2Mul64 stepC (or2Widen sj))
          (or2Admit32 (or2Narrow upd)).project or2WeightBound
      CostedWith.op .chanPredict (setB32 curMus (sOff + j) val))
    fun mus' =>
      CostedWith.op .chanPredict
        { tag := tag', gen := gen', lru := lru', mu0 := mu0', mus := mus',
          g64 := PortableTrig.zero64, ec := ctx.e0, evalSeen := evalSeen }

@[expose, noinline] def evalChanCellHatYCosted (scalCount sOff : Nat)
    (musArr prevScal : Array Binary32) (mu0 : Binary32) : CostedWith Or2Site Binary64 :=
  or2FoldNatCosted scalCount (or2Widen mu0) fun acc j =>
    let sj := getB32 prevScal j
    let mj := getB32 musArr (sOff + j)
    let next :=
      if sj != .zero && mj != .zero then or2Add64 acc (or2Mul64 (or2Widen mj) (or2Widen sj))
      else acc
    CostedWith.op .chanPredict next

@[expose, noinline] def updateChanCellMusHitCosted (scalCount sOff : Nat)
    (musArr prevScal : Array Binary32) (stepC : Binary64) :
    CostedWith Or2Site (Array Binary32) :=
  or2FoldNatCosted scalCount musArr fun curMus j =>
    let sj := getB32 prevScal j
    let nextMus :=
      if sj == .zero then curMus
      else
        let idx := sOff + j
        let upd := or2Add64 (or2Widen (getB32 curMus idx)) (or2Mul64 stepC (or2Widen sj))
        setB32 curMus idx ((or2Admit32 (or2Narrow upd)).project or2WeightBound)
    CostedWith.op .chanPredict nextMus

@[expose, noinline] def updateChanCellHitCosted (scalCount cell : Nat)
    (stepIdx evalSeen : UInt64) (ctx : Or2UtilCtx) (prevScal : Array Binary32)
    (tagArr genArr : Array UInt32) (lruArr : Array UInt64) (mu0Arr musArr : Array Binary32) :
    CostedWith Or2Site ChanCellOut :=
  let sOff := cell * scalCount
  let lru' := setU64 lruArr cell stepIdx
  let mu0Val := getB32 mu0Arr cell
  CostedWith.bind (evalChanCellHatYCosted scalCount sOff musArr prevScal mu0Val) fun hatYc =>
    let errC := or2Sub64 ctx.y64 hatYc
    let ec := or2Mul64 errC errC
    let g64 := clampUnit64 (or2Div64 (or2Sub64 ctx.e0 ec) ctx.e0Scale)
    let evalSeen' := satIncU64 evalSeen
    let stepC := or2Div64 (or2Mul64 ctx.ap64 errC) ctx.sNorm64
    let mu0New := (or2Admit32 (or2Narrow (or2Add64 (or2Widen mu0Val) stepC))).project or2WeightBound
    let mu0' := setB32 mu0Arr cell mu0New
    CostedWith.bind (updateChanCellMusHitCosted scalCount sOff musArr prevScal stepC) fun mus' =>
      CostedWith.op .chanPredict
        { tag := tagArr, gen := genArr, lru := lru', mu0 := mu0', mus := mus',
          g64 := g64, ec := ec, evalSeen := evalSeen' }

@[expose, noinline] def updateOneChanPredCosted (cfg : Or2Config) (acc : ChanPredLoopAcc)
    (pt : Or2PrevTok) (prevScal : Array Binary32) (stepIdx : UInt64) (pa : Nat)
    (ctx : Or2UtilCtx) : CostedWith Or2Site ChanPredLoopAcc :=
  let slot := pt.slot.toNat
  let c := getChan acc.chan.chans slot
  let skip := decide (cMax ≤ slot) || !c.valid || getBool acc.scratch.prevPresent slot
  CostedWith.ite skip
    (fun _ => CostedWith.op .chanPredict acc)
    (fun _ =>
      let { chan, scratch } := acc
      let { prevPresent, prevSlotVal, prevSlotErr } := scratch
      let prevPresent' := setBool prevPresent slot true
      let prevSlotVal' := setU64 prevSlotVal slot pt.val
      let h := chanPredHash pt.val pa
      let predSet := (h &&& (chPredSets - 1).toUInt64).toNat
      let tag := (h >>> 32).toUInt32
      let baseCell := (slot * chPredSets + predSet) * chPredWays
      let lookup := lookup2WayCell chan.chCellTag chan.chCellGen chan.chCellLru baseCell c.gen tag
      let cell := baseCell + lookup.way
      let { chans, chMap, nChans, chCellTag, chCellGen, chCellLru,
            chCellMu0, chCellMus, admittedChans } := chan
      CostedWith.bind
        (CostedWith.ite lookup.hit
          (fun _ =>
            updateChanCellHitCosted cfg.scalCount cell stepIdx c.evalSeen ctx prevScal
              chCellTag chCellGen chCellLru chCellMu0 chCellMus)
          (fun _ =>
            updateChanCellMissCosted cfg.scalCount cell tag c.gen stepIdx c.evalSeen ctx prevScal
              chCellTag chCellGen chCellLru chCellMu0 chCellMus))
        fun cellOut =>
          let zsOld : ZStats := { m := c.m, s2 := c.s2, s1 := c.s1, w2 := c.w2, z := c.z }
          let zs := updateZStats cellOut.g64 ctx.lu64 ctx.om64 zsOld cellOut.evalSeen
          let c' : Or2ChanInfo :=
            { c with
              evalSeen := cellOut.evalSeen
              m := zs.m, s2 := zs.s2, s1 := zs.s1, w2 := zs.w2, z := zs.z }
          let chans' := setChan chans slot c'
          let prevSlotErr' := setB64 prevSlotErr slot cellOut.ec
          CostedWith.op .chanPredict
            { chan :=
                { chans := chans', chMap := chMap, nChans := nChans,
                  chCellTag := cellOut.tag, chCellGen := cellOut.gen, chCellLru := cellOut.lru,
                  chCellMu0 := cellOut.mu0, chCellMus := cellOut.mus,
                  admittedChans := admittedChans }
              scratch :=
                { prevPresent := prevPresent'
                  prevSlotVal := prevSlotVal'
                  prevSlotErr := prevSlotErr' } })

@[expose, noinline] def updateChanPredictorsCosted (cfg : Or2Config) (chan : Or2ChanBank)
    (prevToks : Array Or2PrevTok) (prevScal : Array Binary32) (stepIdx : UInt64) (pa : Nat)
    (ctx : Or2UtilCtx) : CostedWith Or2Site (Or2ChanBank × ChanPredScratch) :=
  CostedWith.bind (or2ReplicateArrayCosted cMax false) fun prevPresent =>
    CostedWith.bind (or2ReplicateArrayCosted cMax (0 : UInt64)) fun prevSlotVal =>
      CostedWith.bind (or2ReplicateArrayCosted cMax PortableTrig.zero64) fun prevSlotErr =>
        let init : ChanPredLoopAcc :=
          { chan := chan
            scratch := ⟨prevPresent, prevSlotVal, prevSlotErr⟩ }
        CostedWith.bind
          (or2FoldNatCosted prevToks.size init fun acc k =>
            updateOneChanPredCosted cfg acc (getTok prevToks k) prevScal stepIdx pa ctx)
          fun res => CostedWith.op .chanPredict (res.chan, res.scratch)

@[expose] def zBeats (zCand zCur : Binary64) (idxCand idxCur : UInt16) : Bool :=
  zCur.less zCand || (!zCand.less zCur && idxCand < idxCur)

@[expose] def insertTopKChanRecCosted (chans : Array Or2ChanInfo) (arr : Array UInt16)
    (cand : UInt16) (zCand : Binary64) :
    Nat → Nat → Array UInt16 → Bool → CostedWith Or2Site (Array UInt16)
  | 0, _, out, _ => CostedWith.op .admitRefresh out
  | rem + 1, i, out, inserted =>
    CostedWith.charge .admitRefresh <|
      if out.size ≥ kSingMax then
        CostedWith.op .admitRefresh out
      else if i < arr.size then
        let cur := getU16 arr i
        let zCur := (getChan chans cur.toNat).z
        if !inserted && zBeats zCand zCur cand cur then
          let out1 := out.push cand
          if out1.size ≥ kSingMax then CostedWith.op .admitRefresh out1
          else insertTopKChanRecCosted chans arr cand zCand rem (i + 1) (out1.push cur) true
        else
          insertTopKChanRecCosted chans arr cand zCand rem (i + 1) (out.push cur) inserted
      else
        let out1 := if !inserted then out.push cand else out
        CostedWith.op .admitRefresh out1

@[expose, noinline] def selectTopKChansCosted (chans : Array Or2ChanInfo) (rawAdm : Array UInt16) :
    CostedWith Or2Site (Array UInt16) :=
  or2FoldNatCosted rawAdm.size (Array.mkEmpty kSingMax) fun top k =>
    let cand := getU16 rawAdm k
    let zCand := (getChan chans cand.toNat).z
    insertTopKChanRecCosted chans top cand zCand (kSingMax + 1) 0 (Array.mkEmpty kSingMax) false

@[expose, noinline] def refreshAdmittedChansCosted (chan : Or2ChanBank) :
    CostedWith Or2Site Or2ChanBank :=
  let nBound := min cMax chan.nChans.toNat
  let tauCh64 := bonferroniThreshold64 (2 * max 2 nBound)
  let { chans, chMap, nChans, chCellTag, chCellGen, chCellLru,
        chCellMu0, chCellMus, admittedChans := _ } := chan
  CostedWith.bind
    (or2FoldNatCosted nBound (chans, Array.mkEmpty nBound) fun (curChans, rawAdm) s =>
      let c := getChan curChans s
      let adm := c.valid && decide (minEvalSeen ≤ c.evalSeen.toNat) && tauCh64.less c.z
      let chans' := setChan curChans s { c with admitted := adm }
      let raw' := if adm then rawAdm.push s.toUInt16 else rawAdm
      CostedWith.op .admitRefresh (chans', raw'))
    fun (chans1, rawAdm) =>
      CostedWith.ite (decide (rawAdm.size ≤ kSingMax))
        (fun _ =>
          CostedWith.op .admitRefresh
            { chans := chans1, chMap := chMap, nChans := nChans,
              chCellTag := chCellTag, chCellGen := chCellGen, chCellLru := chCellLru,
              chCellMu0 := chCellMu0, chCellMus := chCellMus, admittedChans := rawAdm })
        (fun _ =>
          CostedWith.bind (selectTopKChansCosted chans1 rawAdm) fun topK =>
            CostedWith.bind
              (or2FoldNatCosted rawAdm.size chans1 fun curChans k =>
                let sl := (getU16 rawAdm k).toNat
                let c := getChan curChans sl
                CostedWith.op .admitRefresh (setChan curChans sl { c with admitted := false }))
              fun chans2 =>
                CostedWith.bind
                  (or2FoldNatCosted topK.size chans2 fun curChans k =>
                    let sl := (getU16 topK k).toNat
                    let c := getChan curChans sl
                    CostedWith.op .admitRefresh (setChan curChans sl { c with admitted := true }))
                  fun chans3 =>
                    CostedWith.op .admitRefresh
                      { chans := chans3, chMap := chMap, nChans := nChans,
                        chCellTag := chCellTag, chCellGen := chCellGen, chCellLru := chCellLru,
                        chCellMu0 := chCellMu0, chCellMus := chCellMus, admittedChans := topK })

@[expose] def insertTopKPairRecCosted (pairs : Array Or2PairSlot) (arr : Array UInt16)
    (cand : UInt16) (zCand : Binary64) :
    Nat → Nat → Array UInt16 → Bool → CostedWith Or2Site (Array UInt16)
  | 0, _, out, _ => CostedWith.op .admitRefresh out
  | rem + 1, i, out, inserted =>
    CostedWith.charge .admitRefresh <|
      if out.size ≥ kPairMax then
        CostedWith.op .admitRefresh out
      else if i < arr.size then
        let cur := getU16 arr i
        let zCur := (getPair pairs cur.toNat).z
        if !inserted && zBeats zCand zCur cand cur then
          let out1 := out.push cand
          if out1.size ≥ kPairMax then CostedWith.op .admitRefresh out1
          else insertTopKPairRecCosted pairs arr cand zCand rem (i + 1) (out1.push cur) true
        else
          insertTopKPairRecCosted pairs arr cand zCand rem (i + 1) (out.push cur) inserted
      else
        let out1 := if !inserted then out.push cand else out
        CostedWith.op .admitRefresh out1

@[expose, noinline] def selectTopKPairsCosted (pairs : Array Or2PairSlot) (rawAdm : Array UInt16) :
    CostedWith Or2Site (Array UInt16) :=
  or2FoldNatCosted rawAdm.size (Array.mkEmpty kPairMax) fun top k =>
    let cand := getU16 rawAdm k
    let zCand := (getPair pairs cand.toNat).z
    insertTopKPairRecCosted pairs top cand zCand (kPairMax + 1) 0 (Array.mkEmpty kPairMax) false

@[expose, noinline] def parentError64 (chans : Array Or2ChanInfo) (prevSlotErr : Array Binary64)
    (sa sb : Nat) (e0 : Binary64) : Binary64 :=
  let ca := getChan chans sa
  let cb := getChan chans sb
  if ca.admitted && cb.admitted then
    if cb.z.less ca.z then getB64 prevSlotErr sa else getB64 prevSlotErr sb
  else if ca.admitted then getB64 prevSlotErr sa
  else if cb.admitted then getB64 prevSlotErr sb
  else e0

@[expose, noinline] def updatePairCell (p : Nat) (pr : Or2PairSlot)
    (valA valB stepIdx : UInt64) (pa : Nat) (ePar : Binary64) (ctx : Or2UtilCtx)
    (tagArr genArr : Array UInt32) (lruArr : Array UInt64) (muArr : Array Binary32) :
    PairPredOut :=
  let h := pairPredHash valA valB pa
  let predSet := (h &&& (pairPredSets - 1).toUInt64).toNat
  let tag := (h >>> 32).toUInt32
  let baseCell := (p * pairPredSets + predSet) * pairPredWays
  let lookup := lookup2WayCell tagArr genArr lruArr baseCell pr.gen tag
  let cell := baseCell + lookup.way
  if !lookup.hit then
    let upd := or2Add64 ctx.hatY0 (or2Mul64 ctx.ap64 (or2Sub64 ctx.y64 ctx.hatY0))
    let muNew := (or2Admit32 (or2Narrow upd)).project or2WeightBound
    { tag := setU32 tagArr cell tag
      gen := setU32 genArr cell pr.gen
      lru := setU64 lruArr cell stepIdx
      mu := setB32 muArr cell muNew
      g64 := PortableTrig.zero64
      evalSeen := pr.evalSeen }
  else
    let mu64 := or2Widen (getB32 muArr cell)
    let errP := or2Sub64 ctx.y64 mu64
    let ep := or2Mul64 errP errP
    let g64 := clampUnit64 (or2Div64 (or2Sub64 ePar ep) ctx.e0Scale)
    let upd := or2Add64 mu64 (or2Mul64 ctx.ap64 errP)
    let muNew := (or2Admit32 (or2Narrow upd)).project or2WeightBound
    { tag := tagArr
      gen := genArr
      lru := setU64 lruArr cell stepIdx
      mu := setB32 muArr cell muNew
      g64 := g64
      evalSeen := satIncU64 pr.evalSeen }

@[expose, noinline] def updateOnePairStepCosted (chans : Array Or2ChanInfo)
    (scratch : ChanPredScratch) (nBound totalPairs : Nat) (tauPr64 : Binary64)
    (stepIdx : UInt64) (pa : Nat) (ctx : Or2UtilCtx) (acc : PairLoopAcc) (p : Nat) :
    CostedWith Or2Site PairLoopAcc :=
  let { pair, rawAdm } := acc
  let pr0 := getPair pair.pairs p
  CostedWith.bind
    (CostedWith.ite (!pr0.active)
      (fun _ => assignNextPairCosted pair p nBound)
      (fun _ => CostedWith.op .pairPredict pair))
    fun pair1 =>
      let pr1 := getPair pair1.pairs p
      CostedWith.ite (!pr1.active)
        (fun _ => CostedWith.op .pairPredict { pair := pair1, rawAdm := rawAdm })
        (fun _ =>
          let sa := pr1.slotA.toNat
          let sb := pr1.slotB.toNat
          let bothPresent := getBool scratch.prevPresent sa && getBool scratch.prevPresent sb
          let { pairs, prCellTag, prCellGen, prCellLru, prCellMu,
                pairCursor, pairSeed, admittedPairs } := pair1
          let (pairs2, tag2, gen2, lru2, mu2, pr2) :=
            if bothPresent then
              let ePar := parentError64 chans scratch.prevSlotErr sa sb ctx.e0
              let valA := getU64 scratch.prevSlotVal sa
              let valB := getU64 scratch.prevSlotVal sb
              let cellOut := updatePairCell p pr1 valA valB stepIdx pa ePar ctx
                prCellTag prCellGen prCellLru prCellMu
              let zsOld : ZStats := { m := pr1.m, s2 := pr1.s2, s1 := pr1.s1, w2 := pr1.w2, z := pr1.z }
              let zs := updateZStats cellOut.g64 ctx.lu64 ctx.om64 zsOld cellOut.evalSeen
              let prNext : Or2PairSlot :=
                { pr1 with
                  age := satIncU32 pr1.age
                  evalSeen := cellOut.evalSeen
                  m := zs.m, s2 := zs.s2, s1 := zs.s1, w2 := zs.w2, z := zs.z }
              (setPair pairs p prNext, cellOut.tag, cellOut.gen, cellOut.lru, cellOut.mu, prNext)
            else
              (pairs, prCellTag, prCellGen, prCellLru, prCellMu, pr1)
          let adm := pr2.active && decide (minEvalSeen ≤ pr2.evalSeen.toNat) && tauPr64.less pr2.z
          let pairs3 := setPair pairs2 p { pr2 with admitted := adm }
          let pair2 : Or2PairBank :=
            { pairs := pairs3, prCellTag := tag2, prCellGen := gen2, prCellLru := lru2,
              prCellMu := mu2, pairCursor := pairCursor, pairSeed := pairSeed,
              admittedPairs := admittedPairs }
          CostedWith.ite adm
            (fun _ =>
              CostedWith.op .pairPredict { pair := pair2, rawAdm := rawAdm.push p.toUInt16 })
            (fun _ =>
              CostedWith.ite (decide (pPair < totalPairs ∧ or2MinSlotAge ≤ pr2.age.toNat))
                (fun _ =>
                  CostedWith.bind (assignNextPairCosted pair2 p nBound) fun pair3 =>
                    CostedWith.op .pairPredict { pair := pair3, rawAdm := rawAdm })
                (fun _ => CostedWith.op .pairPredict { pair := pair2, rawAdm := rawAdm })))

@[expose, noinline] def capAdmittedPairsCosted (pair : Or2PairBank) (rawAdm : Array UInt16) :
    CostedWith Or2Site Or2PairBank :=
  let { pairs, prCellTag, prCellGen, prCellLru, prCellMu,
        pairCursor, pairSeed, admittedPairs := _ } := pair
  CostedWith.ite (decide (rawAdm.size ≤ kPairMax))
    (fun _ =>
      CostedWith.op .admitRefresh
        { pairs := pairs, prCellTag := prCellTag, prCellGen := prCellGen,
          prCellLru := prCellLru, prCellMu := prCellMu,
          pairCursor := pairCursor, pairSeed := pairSeed, admittedPairs := rawAdm })
    (fun _ =>
      CostedWith.bind (selectTopKPairsCosted pairs rawAdm) fun topK =>
        CostedWith.bind
          (or2FoldNatCosted rawAdm.size pairs fun curPairs k =>
            let pi := (getU16 rawAdm k).toNat
            let pr := getPair curPairs pi
            CostedWith.op .admitRefresh (setPair curPairs pi { pr with admitted := false }))
          fun pairs1 =>
            CostedWith.bind
              (or2FoldNatCosted topK.size pairs1 fun curPairs k =>
                let pi := (getU16 topK k).toNat
                let pr := getPair curPairs pi
                CostedWith.op .admitRefresh (setPair curPairs pi { pr with admitted := true }))
              fun pairs2 =>
                CostedWith.op .admitRefresh
                  { pairs := pairs2, prCellTag := prCellTag, prCellGen := prCellGen,
                    prCellLru := prCellLru, prCellMu := prCellMu,
                    pairCursor := pairCursor, pairSeed := pairSeed, admittedPairs := topK })

@[expose, noinline] def updatePairPredictorsCosted (cfg : Or2Config) (chan : Or2ChanBank)
    (pair : Or2PairBank) (scratch : ChanPredScratch) (stepIdx : UInt64) (pa : Nat)
    (ctx : Or2UtilCtx) : CostedWith Or2Site Or2PairBank :=
  let nBound := min cMax chan.nChans.toNat
  CostedWith.ite (!cfg.enablePairs || decide (nBound < 2))
    (fun _ => CostedWith.op .pairPredict { pair with admittedPairs := #[] })
    (fun _ =>
      let totalPairs := nBound * (nBound - 1) / 2
      let tauPr64 := bonferroniThreshold64 (min or2MaxPairTests (2 * max 2 totalPairs))
      let init : PairLoopAcc := { pair := pair, rawAdm := Array.mkEmpty pPair }
      CostedWith.bind
        (or2FoldNatCosted pPair init fun acc p =>
          updateOnePairStepCosted chan.chans scratch nBound totalPairs tauPr64 stepIdx pa ctx acc p)
        fun res => capAdmittedPairsCosted res.pair res.rawAdm)

@[expose, noinline] def refreshAdmittedPairsCosted (chan : Or2ChanBank) (pair : Or2PairBank)
    (enablePairs : Bool) : CostedWith Or2Site Or2PairBank :=
  let nBound := min cMax chan.nChans.toNat
  CostedWith.ite (!enablePairs || decide (nBound < 2))
    (fun _ => CostedWith.op .admitRefresh { pair with admittedPairs := #[] })
    (fun _ =>
      let totalPairs := nBound * (nBound - 1) / 2
      let tauPr64 := bonferroniThreshold64 (min or2MaxPairTests (2 * max 2 totalPairs))
      let { pairs, prCellTag, prCellGen, prCellLru, prCellMu,
            pairCursor, pairSeed, admittedPairs := _ } := pair
      CostedWith.bind
        (or2FoldNatCosted pPair (pairs, Array.mkEmpty pPair) fun (curPairs, rawAdm) p =>
          let pr := getPair curPairs p
          let adm := pr.active && decide (minEvalSeen ≤ pr.evalSeen.toNat) && tauPr64.less pr.z
          let pairs' := setPair curPairs p { pr with admitted := adm }
          let raw' := if adm then rawAdm.push p.toUInt16 else rawAdm
          CostedWith.op .admitRefresh (pairs', raw'))
        fun (pairs1, rawAdm) =>
          capAdmittedPairsCosted
            { pairs := pairs1, prCellTag := prCellTag, prCellGen := prCellGen,
              prCellLru := prCellLru, prCellMu := prCellMu,
              pairCursor := pairCursor, pairSeed := pairSeed, admittedPairs := #[] }
            rawAdm)

@[expose, noinline] def refreshAdmittedCosted (chan : Or2ChanBank) (pair : Or2PairBank)
    (enablePairs : Bool) : CostedWith Or2Site (Or2ChanBank × Or2PairBank) :=
  CostedWith.bind (refreshAdmittedChansCosted chan) fun chan' =>
    CostedWith.bind (refreshAdmittedPairsCosted chan' pair enablePairs) fun pair' =>
      CostedWith.op .admitRefresh (chan', pair')

structure AllocWayScan where
  hit : Bool
  hitWay : Nat
  hasEmpty : Bool
  emptyWay : Nat
  lruWay : Nat
  bestLru : UInt64

@[expose, noinline] def scanAllocWays (alloc : Or2AllocTable) (baseIdx : Nat)
    (keyHash : UInt64) : AllocWayScan :=
  let step (acc : AllocWayScan) (w : Nat) : AllocWayScan :=
    if acc.hit then acc
    else
      let idx := baseIdx + w
      if getBool alloc.allocOcc idx then
        if getU64 alloc.allocKey idx == keyHash then
          { acc with hit := true, hitWay := w }
        else
          let lu := getU64 alloc.allocLru idx
          if lu < acc.bestLru then { acc with lruWay := w, bestLru := lu } else acc
      else if !acc.hasEmpty then
        { acc with hasEmpty := true, emptyWay := w }
      else acc
  let s0 : AllocWayScan := ⟨false, 0, false, 0, 0, or2U64Max⟩
  step (step (step (step s0 0) 1) 2) 3

structure AllocResetAcc where
  wAlloc : Array Binary32
  betaAlloc : Array Binary32
  hAlloc : Array Binary32
  vAlloc : Array Binary32

@[expose, noinline] def resetAllocEntryCosted (wA bA hA vA : Array Binary32)
    (off stride : Nat) (betaInit : Binary32) : CostedWith Or2Site AllocResetAcc :=
  or2FoldNatCosted stride (AllocResetAcc.mk wA bA hA vA) fun acc k =>
    let { wAlloc, betaAlloc, hAlloc, vAlloc } := acc
    let idx := off + k
    CostedWith.op .allocLookup
      { wAlloc := setB32 wAlloc idx .zero
        betaAlloc := setB32 betaAlloc idx betaInit
        hAlloc := setB32 hAlloc idx .zero
        vAlloc := setB32 vAlloc idx .zero }

@[expose, noinline] def allocLookupOrEvictCosted (cfg : Or2Config) (alloc : Or2AllocTable)
    (stepIdx keyHash : UInt64) : CostedWith Or2Site AllocLookupRes :=
  let sets := max 1 cfg.allocSets
  let setIdx := (keyHash &&& (sets - 1).toUInt64).toNat % sets
  let baseIdx := setIdx * allocWays
  let scan := scanAllocWays alloc baseIdx keyHash
  let { allocKey, allocOcc, allocLru, wAlloc, betaAlloc, hAlloc, vAlloc,
        diagAllocEvictions } := alloc
  CostedWith.ite scan.hit
    (fun _ =>
      let idx := baseIdx + scan.hitWay
      CostedWith.op .allocLookup
        { alloc :=
            { allocKey := allocKey, allocOcc := allocOcc,
              allocLru := setU64 allocLru idx stepIdx,
              wAlloc := wAlloc, betaAlloc := betaAlloc, hAlloc := hAlloc, vAlloc := vAlloc,
              diagAllocEvictions := diagAllocEvictions }
          entry := idx.toUInt32 })
    (fun _ =>
      let chosen := baseIdx + (if scan.hasEmpty then scan.emptyWay else scan.lruWay)
      let evict' := if scan.hasEmpty then diagAllocEvictions else satIncU64 diagAllocEvictions
      let stride := cfg.actCount * cfg.basisDim
      let off := chosen * stride
      let betaInit := or2UpdateBeta32 cfg.allocBetaInit .zero
      CostedWith.bind (resetAllocEntryCosted wAlloc betaAlloc hAlloc vAlloc off stride betaInit)
        fun rAcc =>
          CostedWith.op .allocLookup
            { alloc :=
                { allocKey := setU64 allocKey chosen keyHash
                  allocOcc := setBool allocOcc chosen true
                  allocLru := setU64 allocLru chosen stepIdx
                  wAlloc := rAcc.wAlloc
                  betaAlloc := rAcc.betaAlloc
                  hAlloc := rAcc.hAlloc
                  vAlloc := rAcc.vAlloc
                  diagAllocEvictions := evict' }
              entry := chosen.toUInt32 })

@[expose, noinline] def extractScalarsCosted {maxTokens maxScalars : Nat} (cfg : Or2Config)
    (obs : Acorn.Poly.StructuredObs maxTokens maxScalars) :
    CostedWith Or2Site (Array Binary32) :=
  or2FoldNatCosted cfg.scalCount (Array.mkEmpty cfg.scalCount) fun acc j =>
    let v :=
      if h : j < maxScalars then
        if obs.scalarMask[j]'h then or2Admit32 (obs.scalars[j]'h).value else .zero
      else .zero
    CostedWith.op .featExtract (acc.push v)

@[expose, noinline] def pushKeyFeatsCosted (cfg : Or2Config) (alloc : Or2AllocTable)
    (feats : Array Or2ActiveFeat) (curScal : Array Binary32) (stepIdx keyHash : UInt64) :
    CostedWith Or2Site (Or2AllocTable × Array Or2ActiveFeat) :=
  CostedWith.bind (allocLookupOrEvictCosted cfg alloc stepIdx keyHash) fun res =>
    let f0 : Or2ActiveFeat :=
      { keyHash := keyHash, entry := res.entry, basis := 0, val := Binary32.one }
    let feats1 := feats.push f0
    CostedWith.ite cfg.allocScalInteraction
      (fun _ =>
        CostedWith.bind
          (or2FoldNatCosted cfg.scalCount feats1 fun curF j =>
            let sj := getB32 curScal j
            let nextF :=
              if sj == .zero then curF
              else curF.push
                { keyHash := keyHash, entry := res.entry, basis := (1 + j).toUInt16, val := sj }
            CostedWith.op .featExtract nextF)
          fun feats2 => CostedWith.op .featExtract (res.alloc, feats2))
      (fun _ => CostedWith.op .featExtract (res.alloc, feats1))

@[expose, noinline] def extractSingleFeatsCosted (cfg : Or2Config) (chan : Or2ChanBank)
    (alloc : Or2AllocTable) (curPresent : Array Bool) (curSlotVal : Array UInt64)
    (curScal : Array Binary32) (stepIdx : UInt64) :
    CostedWith Or2Site (Or2AllocTable × Array Or2ActiveFeat) :=
  let nAdm := min kSingMax chan.admittedChans.size
  or2FoldNatCosted nAdm (alloc, Array.mkEmpty (maxActiveFeatsFor cfg.scalCount)) fun (curA, curF) i =>
    let sl := (getU16 chan.admittedChans i).toNat
    let c := getChan chan.chans sl
    let active := decide (sl < cMax) && getBool curPresent sl && c.valid
    CostedWith.ite active
      (fun _ =>
        let kh := key1Hash c.chId (getU64 curSlotVal sl)
        pushKeyFeatsCosted cfg curA curF curScal stepIdx kh)
      (fun _ => CostedWith.op .featExtract (curA, curF))

@[expose, noinline] def extractPairFeatsCosted (cfg : Or2Config) (chan : Or2ChanBank)
    (pair : Or2PairBank) (alloc : Or2AllocTable) (feats : Array Or2ActiveFeat)
    (curPresent : Array Bool) (curSlotVal : Array UInt64)
    (curScal : Array Binary32) (stepIdx : UInt64) :
    CostedWith Or2Site (Or2AllocTable × Array Or2ActiveFeat) :=
  let nAdm := min kPairMax pair.admittedPairs.size
  or2FoldNatCosted nAdm (alloc, feats) fun (curA, curF) i =>
    let pi := (getU16 pair.admittedPairs i).toNat
    let pr := getPair pair.pairs pi
    let sa := pr.slotA.toNat
    let sb := pr.slotB.toNat
    let ca := getChan chan.chans sa
    let cb := getChan chan.chans sb
    let active := decide (pi < pPair ∧ sa < cMax ∧ sb < cMax) &&
      getBool curPresent sa && getBool curPresent sb && ca.valid && cb.valid
    CostedWith.ite active
      (fun _ =>
        let kh := key2Hash ca.chId (getU64 curSlotVal sa) cb.chId (getU64 curSlotVal sb)
        pushKeyFeatsCosted cfg curA curF curScal stepIdx kh)
      (fun _ => CostedWith.op .featExtract (curA, curF))

@[expose, noinline] def extractActiveFeatsCosted (cfg : Or2Config) (st : Or2State)
    (curPresent : Array Bool) (curSlotVal : Array UInt64) (curScal : Array Binary32) :
    CostedWith Or2Site (Or2AllocTable × Array Or2ActiveFeat) :=
  CostedWith.ite (!cfg.enableAlloc)
    (fun _ => CostedWith.op .featExtract (st.alloc, #[]))
    (fun _ =>
      CostedWith.bind
        (extractSingleFeatsCosted cfg st.chan st.alloc curPresent curSlotVal curScal st.base.stepIdx)
        fun (alloc1, feats1) =>
          extractPairFeatsCosted cfg st.chan st.pair alloc1 feats1 curPresent curSlotVal curScal
            st.base.stepIdx)

@[expose, noinline] def registerOneTokenCosted (stepIdx : UInt64) (acc : RegTokAcc)
    (tok : Features.SensorWord) : CostedWith Or2Site RegTokAcc :=
  let { chan, pair, curToks, curPresent, curSlotVal } := acc
  CostedWith.bind (findOrAllocChanCosted chan pair stepIdx tok.channel) fun res =>
    let sl := res.slot.toNat
    CostedWith.op .featExtract
      { chan := res.chan
        pair := res.pair
        curToks := curToks.push { slot := res.slot, val := tok.value }
        curPresent := setBool curPresent sl true
        curSlotVal := setU64 curSlotVal sl tok.value }

@[expose, noinline] def registerTokensCosted (chan : Or2ChanBank) (pair : Or2PairBank)
    (stepIdx : UInt64) (tokens : List Features.SensorWord) :
    CostedWith Or2Site RegTokAcc :=
  CostedWith.bind (or2ReplicateArrayCosted cMax false) fun curPresent =>
    CostedWith.bind (or2ReplicateArrayCosted cMax (0 : UInt64)) fun curSlotVal =>
      let init : RegTokAcc :=
        { chan := chan, pair := pair, curToks := #[],
          curPresent := curPresent, curSlotVal := curSlotVal }
      CostedWith.foldl (registerOneTokenCosted stepIdx) init tokens

@[expose, noinline] def or2PreLearnCosted {maxTokens maxScalars : Nat} (cfg : Or2Config)
    (st : Or2State) (obs : Acorn.Poly.StructuredObs maxTokens maxScalars) :
    CostedWith Or2Site (Or2State × Or2StepCache) :=
  CostedWith.bind (extractScalarsCosted cfg obs) fun curScal =>
    CostedWith.ite (!cfg.enableAlloc)
      (fun _ =>
        CostedWith.bind (or2ReplicateArrayCosted cMax false) fun curP =>
          CostedWith.bind (or2ReplicateArrayCosted cMax (0 : UInt64)) fun curV =>
            CostedWith.op .featExtract
              (st, { curFeats := #[], curToks := #[], curScal := curScal,
                     curPresent := curP, curSlotVal := curV }))
      (fun _ =>
        let { base, chan, pair, alloc, prev } := st
        CostedWith.bind (registerTokensCosted chan pair base.stepIdx obs.tokens) fun reg =>
          let st1 : Or2State :=
            { base := base, chan := reg.chan, pair := reg.pair, alloc := alloc, prev := prev }
          CostedWith.bind
            (extractActiveFeatsCosted cfg st1 reg.curPresent reg.curSlotVal curScal)
            fun (alloc2, curFeats) =>
              CostedWith.op .featExtract
                ({ st1 with alloc := alloc2 },
                 { curFeats := curFeats
                   curToks := reg.curToks
                   curScal := curScal
                   curPresent := reg.curPresent
                   curSlotVal := reg.curSlotVal }))

@[expose, noinline] def evalAllocQActionCosted (wAlloc : Array Binary32)
    (curFeats : Array Or2ActiveFeat) (entryStride basisDim a : Nat) (init64 : Binary64) :
    CostedWith Or2Site Binary32 :=
  let aOff := a * basisDim
  CostedWith.bind
    (or2FoldNatCosted curFeats.size init64 fun q64 k =>
      let f := getFeat curFeats k
      let idx := f.entry.toNat * entryStride + aOff + f.basis.toNat
      let w := getB32 wAlloc idx
      let next :=
        if w == .zero then q64
        else or2Add64 q64 (or2Mul64 (or2Widen w) (or2Widen f.val))
      CostedWith.op .readoutEval next)
    fun qTot => CostedWith.op .readoutEval (or2Admit32 (or2Narrow qTot))

@[expose, noinline] def evalAllocQCosted (cfg : Or2Config) (st : Or2State)
    (curFeats : Array Or2ActiveFeat) : CostedWith Or2Site (Array Binary32) :=
  CostedWith.ite (!cfg.enableAlloc || curFeats.isEmpty)
    (fun _ => or2ReplicateArrayCosted cfg.actCount Binary32.zero)
    (fun _ =>
      let entryStride := cfg.actCount * cfg.basisDim
      or2FoldNatCosted cfg.actCount (Array.mkEmpty cfg.actCount) fun out a =>
        CostedWith.bind
          (evalAllocQActionCosted st.alloc.wAlloc curFeats entryStride cfg.basisDim a
            PortableTrig.zero64)
          fun qa => CostedWith.op .readoutEval (out.push qa))

@[expose, noinline] def addAllocQCosted (cfg : Or2Config) (st : Or2State)
    (curFeats : Array Or2ActiveFeat) (baseQ : Array Binary32) :
    CostedWith Or2Site (Array Binary32) :=
  CostedWith.ite (!cfg.enableAlloc || curFeats.isEmpty)
    (fun _ => CostedWith.op .readoutEval baseQ)
    (fun _ =>
      let entryStride := cfg.actCount * cfg.basisDim
      or2FoldNatCosted cfg.actCount (Array.mkEmpty cfg.actCount) fun out a =>
        let q0 := or2Widen (getB32 baseQ a)
        CostedWith.bind
          (evalAllocQActionCosted st.alloc.wAlloc curFeats entryStride cfg.basisDim a q0)
          fun qa => CostedWith.op .readoutEval (out.push qa))

@[expose, noinline] def allocReadoutPass1Costed (cfg : Or2Config) (alloc : Or2AllocTable)
    (prevFeats : Array Or2ActiveFeat) (pa : Nat) (td : Binary32) :
    CostedWith Or2Site ReadoutPass1Acc :=
  let entryStride := cfg.actCount * cfg.basisDim
  let paOff := pa * cfg.basisDim
  let init : ReadoutPass1Acc :=
    { vAlloc := alloc.vAlloc, live := Array.mkEmpty prevFeats.size, eff := .zero }
  or2FoldNatCosted prevFeats.size init fun acc k =>
    let f := getFeat prevFeats k
    let ent := f.entry.toNat
    let isLive := decide (ent < cfg.allocCap) &&
      getBool alloc.allocOcc ent && getU64 alloc.allocKey ent == f.keyHash
    let nextAcc :=
      if !isLive then acc
      else
        let { vAlloc, live, eff } := acc
        let idx := ent * entryStride + paOff + f.basis.toNat
        let xi := f.val
        let (vNew, dB) := or2ComputeDb td xi (getB32 alloc.hAlloc idx) (getB32 vAlloc idx)
        let bNew := or2UpdateBeta32 (getB32 alloc.betaAlloc idx) dB
        let term := or2Admit32 (or2Mul32 (or2StepSize32 bNew) (or2Mul32 xi xi))
        { vAlloc := setB32 vAlloc idx vNew
          live := live.push ⟨k, bNew⟩
          eff := or2Admit32 (or2Add32 eff term) }
    CostedWith.op .readoutUpdate nextAcc

@[expose, noinline] def allocReadoutPass2Costed (betaAlloc : Array Binary32)
    (prevFeats : Array Or2ActiveFeat) (live : Array Or2LiveFeat)
    (entryStride paOff : Nat) (eff : Binary32) :
    CostedWith Or2Site (Array Binary32 × Binary32) :=
  CostedWith.ite (or2EtaLin.less eff)
    (fun _ =>
      let scale := or2Admit32 (or2Div32 or2EtaLin eff)
      let dDecay :=
        if Binary32.zero.less scale then or2Admit32 (Portable.ln scale) else or2BetaMin
      CostedWith.bind
        (or2FoldNatCosted live.size betaAlloc fun curB m =>
          let lf := if h : m < live.size then live[m] else ⟨0, or2BetaMaxLin⟩
          let f := getFeat prevFeats lf.featIdx
          let idx := f.entry.toNat * entryStride + paOff + f.basis.toNat
          let bFinal :=
            if abs32 f.val != .zero then or2UpdateBeta32 lf.beta1 dDecay else lf.beta1
          CostedWith.op .readoutUpdate (setB32 curB idx bFinal))
        fun beta' => CostedWith.op .readoutUpdate (beta', scale))
    (fun _ =>
      CostedWith.bind
        (or2FoldNatCosted live.size betaAlloc fun curB m =>
          let lf := if h : m < live.size then live[m] else ⟨0, or2BetaMaxLin⟩
          let f := getFeat prevFeats lf.featIdx
          let idx := f.entry.toNat * entryStride + paOff + f.basis.toNat
          CostedWith.op .readoutUpdate (setB32 curB idx lf.beta1))
        fun beta' => CostedWith.op .readoutUpdate (beta', Binary32.one))

@[expose, noinline] def allocReadoutPass3Costed (wAlloc hAlloc : Array Binary32)
    (prevFeats : Array Or2ActiveFeat) (live : Array Or2LiveFeat)
    (entryStride paOff : Nat) (td scale : Binary32) :
    CostedWith Or2Site ReadoutPass3Acc :=
  let wLo := or2WeightBound.negate
  let wHi := or2WeightBound
  or2FoldNatCosted live.size (ReadoutPass3Acc.mk wAlloc hAlloc) fun acc m =>
    let { wAlloc := wA, hAlloc := hA } := acc
    let lf := if h : m < live.size then live[m] else ⟨0, or2BetaMaxLin⟩
    let f := getFeat prevFeats lf.featIdx
    let idx := f.entry.toNat * entryStride + paOff + f.basis.toNat
    let xi := f.val
    let ai := or2Admit32 (or2Mul32 (or2StepSize32 lf.beta1) scale)
    let stp := or2Mul32 (or2Mul32 ai td) xi
    let wNew := (or2Add32 (getB32 wA idx) stp).saturate wLo wHi
    let dec := or2ClampNonneg32 (or2Sub32 Binary32.one (or2Mul32 ai (or2Mul32 xi xi)))
    let hNew := (or2Add32 (or2Mul32 (getB32 hA idx) dec) stp).saturate wLo wHi
    CostedWith.op .readoutUpdate { wAlloc := setB32 wA idx wNew, hAlloc := setB32 hA idx hNew }

@[expose, noinline] def updateAllocReadoutCosted (cfg : Or2Config) (alloc : Or2AllocTable)
    (prevFeats : Array Or2ActiveFeat) (pa : Nat) (td : Binary32) :
    CostedWith Or2Site Or2AllocTable :=
  CostedWith.ite (!cfg.enableAlloc || prevFeats.isEmpty)
    (fun _ => CostedWith.op .readoutUpdate alloc)
    (fun _ =>
      let entryStride := cfg.actCount * cfg.basisDim
      let paOff := pa * cfg.basisDim
      CostedWith.bind (allocReadoutPass1Costed cfg alloc prevFeats pa td) fun p1 =>
        CostedWith.ite p1.live.isEmpty
          (fun _ => CostedWith.op .readoutUpdate { alloc with vAlloc := p1.vAlloc })
          (fun _ =>
            let { allocKey, allocOcc, allocLru, wAlloc, betaAlloc, hAlloc, vAlloc := _,
                  diagAllocEvictions } := alloc
            CostedWith.bind
              (allocReadoutPass2Costed betaAlloc prevFeats p1.live entryStride paOff p1.eff)
              fun (beta', scale) =>
                CostedWith.bind
                  (allocReadoutPass3Costed wAlloc hAlloc prevFeats p1.live entryStride paOff td scale)
                  fun p3 =>
                    CostedWith.op .readoutUpdate
                      { allocKey := allocKey, allocOcc := allocOcc, allocLru := allocLru,
                        wAlloc := p3.wAlloc, betaAlloc := beta', hAlloc := p3.hAlloc,
                        vAlloc := p1.vAlloc, diagAllocEvictions := diagAllocEvictions }))

@[expose, noinline] def or2PostLearnCosted (cfg : Or2Config) (st : Or2State)
    (cur : Or2StepCache) (hasPrev : Bool) (pa : Nat) (rewNorm td : Binary32) :
    CostedWith Or2Site Or2State :=
  let nextPrev : Or2PrevCache :=
    { prevFeats := cur.curFeats, prevToks := cur.curToks, prevScal := cur.curScal }
  CostedWith.ite (!hasPrev)
    (fun _ =>
      let base' := { st.base with stepIdx := satIncU64 st.base.stepIdx }
      CostedWith.op .scalarOp { st with base := base', prev := nextPrev })
    (fun _ =>
      let { base, chan, pair, alloc, prev } := st
      CostedWith.bind (updateAllocReadoutCosted cfg alloc prev.prevFeats pa td) fun alloc1 =>
        CostedWith.ite (!cfg.enableAlloc)
          (fun _ =>
            let base' := { base with stepIdx := satIncU64 base.stepIdx }
            CostedWith.op .scalarOp
              { base := base', chan := chan, pair := pair, alloc := alloc1, prev := nextPrev })
          (fun _ =>
            CostedWith.bind (updateBaselineCosted cfg base prev.prevScal pa rewNorm)
              fun (base1, ctx) =>
                CostedWith.bind
                  (updateChanPredictorsCosted cfg chan prev.prevToks prev.prevScal
                    base.stepIdx pa ctx)
                  fun (chan1, scratch) =>
                    CostedWith.bind (refreshAdmittedChansCosted chan1) fun chan2 =>
                      CostedWith.bind
                        (updatePairPredictorsCosted cfg chan2 pair scratch base.stepIdx pa ctx)
                        fun pair1 =>
                          let base2 := { base1 with stepIdx := satIncU64 base1.stepIdx }
                          CostedWith.op .scalarOp
                            { base := base2, chan := chan2, pair := pair1,
                              alloc := alloc1, prev := nextPrev }))

end Acorn.Or2
