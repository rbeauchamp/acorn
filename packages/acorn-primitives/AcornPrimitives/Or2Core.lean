module

public import AcornPrimitives.R2A2CapCore

public section

namespace Acorn.Or2

open Acorn.R2A2Cap

inductive Or2Site where
  | visit
  | compare
  | read
  | chanLookup
  | chanEvict
  | chanPredict
  | pairAssign
  | pairPredict
  | admitRefresh
  | featExtract
  | allocLookup
  | readoutEval
  | readoutUpdate
  | scalarOp
  deriving DecidableEq

instance : CostSite Or2Site where
  visit := .visit
  compare := .compare
  read := .read

@[expose] def or2AlphaP : Binary32 := ⟨0x3f000000⟩
@[expose] def or2LambdaU : Binary32 := ⟨0x3b03126f⟩
@[expose] def or2EtaLin : Binary32 := Acorn.R2A2Cap.defaultEtaLin
@[expose] def or2AlphaInitBias : Binary32 := Acorn.R2A2Cap.defaultAlphaInitBias
@[expose] def or2WeightBound : Binary32 := Acorn.R2A2Cap.defaultWeightBound
@[expose] def or2BetaMin : Binary32 := Acorn.R2A2Cap.defaultBetaMin
@[expose] def or2BetaMaxLin : Binary32 := ⟨0xbff2d4d4⟩
@[expose] def or2LambdaV : Binary32 := Acorn.R2A2Cap.defaultLambdaV
@[expose] def or2OneMinusLambdaV : Binary32 := Acorn.R2A2Cap.defaultOneMinusLambdaV
@[expose] def or2MetaStep : Binary32 := Acorn.R2A2Cap.defaultMetaStep
@[expose] def or2ItoKappa : Binary32 := Acorn.R2A2Cap.defaultItoKappa
@[expose] def or2NormMin : Binary32 := Acorn.R2A2Cap.defaultNormMin
@[expose] def or2TdClip : Binary32 := ⟨0x43800000⟩
@[expose] def or2S1Min64 : Binary64 := ⟨0x3eb0c6f7a0b5ed8d⟩
@[expose] def or2W2Min64 : Binary64 := ⟨0x3d719799812dea11⟩
@[expose] def or2ZVarEps64 : Binary64 := ⟨0x3ddb7cdfd9d7bdbb⟩
@[expose] def or2NegOne64 : Binary64 := ⟨0xbff0000000000000⟩

@[expose] def or2BetaLinRange : Interval32 where
  lower := or2BetaMin
  upper := or2BetaMaxLin
  lowerFinite := by decide
  upperFinite := by decide
  ordered := by decide

@[expose] def cMax : Nat := 512
@[expose] def chMapSize : Nat := 1024
@[expose] def chMapEmpty : UInt16 := 0xffff
@[expose] def chPredSets : Nat := 256
@[expose] def chPredWays : Nat := 2
@[expose] def chPredCells : Nat := cMax * chPredSets * chPredWays
@[expose] def pPair : Nat := 128
@[expose] def pairPredSets : Nat := 256
@[expose] def pairPredWays : Nat := 2
@[expose] def pairPredCells : Nat := pPair * pairPredSets * pairPredWays
@[expose] def kSingMax : Nat := 16
@[expose] def kPairMax : Nat := 4
@[expose] def allocWays : Nat := 4
@[expose] def sMax : Nat := 8
@[expose] def minEvalSeen : Nat := 16
@[expose] def or2MinSlotAge : Nat := 512
@[expose] def or2MaxPairTests : Nat := 1000000
@[expose] def or2GcdFuel : Nat := 32
@[expose] def or2CoprimeFuel : Nat := 64
@[expose] def or2DecodePairFuel : Nat := 10
@[expose] def or2U64Max : UInt64 := 0xffffffffffffffff
@[expose] def or2U32Max : UInt32 := 0xffffffff

@[expose] def allocSetsFor (actCount : Nat) : Nat :=
  if actCount ≤ 64 then 1024
  else if actCount ≤ 256 then 256
  else if actCount ≤ 1024 then 64
  else 16

@[expose] def allocCapFor (actCount : Nat) : Nat :=
  allocSetsFor actCount * allocWays

@[expose] def scalCountFor (w : Acorn.Wire.WireInterface) : Nat :=
  min sMax w.iface.maxScalars

@[expose] def basisDimFor (w : Acorn.Wire.WireInterface) : Nat :=
  1 + scalCountFor w

@[expose] def maxActiveFeatsFor (scalCount : Nat) : Nat :=
  (kSingMax + kPairMax) * (1 + scalCount)

@[expose] def satIncU64 (x : UInt64) : UInt64 :=
  if x == or2U64Max then x else x + 1

@[expose] def satIncU32 (x : UInt32) : UInt32 :=
  if x == or2U32Max then x else x + 1

@[expose] def nextGenU32 (g : UInt32) : UInt32 :=
  let g1 := g + 1
  if g1 == 0 then 1 else g1

@[expose] def flushSub32 (x : Binary32) : Binary32 :=
  if (x.bits &&& 0x7fffffff) < or2NormMin.bits then .zero else x

@[expose] def or2Admit32 (x : Binary32) : Binary32 :=
  flushSub32 (Acorn.R2A2Cap.admit32 x)

@[expose] def Nonneg32 (x : Binary32) : Prop :=
  x.bits < (0x7f800000 : UInt32)

@[expose] def or2AdmitNonneg32 (x : Binary32) : Binary32 :=
  if x.bits < (0x7f800000 : UInt32) then flushSub32 x else .zero

@[expose] def isFiniteBits64 (bits : UInt64) : Bool :=
  ((bits >>> 52) &&& 0x7ff) != 0x7ff

@[expose] def or2Admit64 (x : Binary64) : Binary64 :=
  if isFiniteBits64 x.bits then x else PortableTrig.zero64

@[expose] def Nonneg64 (x : Binary64) : Prop :=
  x.bits < (0x7ff0000000000000 : UInt64)

@[expose] def or2AdmitNonneg64 (x : Binary64) : Binary64 :=
  if x.bits < (0x7ff0000000000000 : UInt64) then x else PortableTrig.zero64

@[expose] def or2Widen (x : Binary32) : Binary64 :=
  Conversion.widen (flushSub32 x)

@[expose] def or2Narrow (y : Binary64) : Binary32 :=
  let e := (y.bits >>> 52) &&& 0x7ff
  if e < 897 then .zero else Conversion.narrow y

@[expose] def or2Add32 (a b : Binary32) : Binary32 :=
  flushSub32 ((flushSub32 a).add (flushSub32 b))

@[expose] def or2Sub32 (a b : Binary32) : Binary32 :=
  flushSub32 ((flushSub32 a).sub (flushSub32 b))

@[expose, noinline] def or2Mul32 (a b : Binary32) : Binary32 :=
  let af := flushSub32 a
  let bf := flushSub32 b
  let amag := af.bits &&& 0x7fffffff
  let bmag := bf.bits &&& 0x7fffffff
  if (amag == 0 && bmag < 0x7f800000) || (bmag == 0 && amag < 0x7f800000) then .zero
  else or2Narrow ((Conversion.widen af).mul (Conversion.widen bf))

@[expose, noinline] def or2Div32 (a b : Binary32) : Binary32 :=
  let af := flushSub32 a
  let bf := flushSub32 b
  let amag := af.bits &&& 0x7fffffff
  let bmag := bf.bits &&& 0x7fffffff
  if amag == 0 && bmag != 0 && bmag < 0x7f800000 then .zero
  else
    let ea := (af.bits >>> 23) &&& 0xff
    let eb := (bf.bits >>> 23) &&& 0xff
    if 0 < ea && ea < 255 && 0 < eb && eb < 255 && ea + 125 ≤ eb then
      let q64 := (Conversion.widen af).div (Conversion.widen bf)
      if ((q64.bits >>> 52) &&& 0x7ff) < 897 then .zero else af.div bf
    else af.div bf

@[expose] def or2Add64 (a b : Binary64) : Binary64 := a.add b

@[expose] def or2Sub64 (a b : Binary64) : Binary64 := a.sub b

@[expose, noinline] def or2Mul64 (a b : Binary64) : Binary64 :=
  let ea := (a.bits >>> 52) &&& 0x7ff
  let eb := (b.bits >>> 52) &&& 0x7ff
  if (ea == 0 && eb < 0x7ff) || (eb == 0 && ea < 0x7ff) then PortableTrig.zero64
  else if 0 < ea && ea < 0x7ff && 0 < eb && eb < 0x7ff && ea + eb ≤ 1024 then PortableTrig.zero64
  else a.mul b

@[expose, noinline] def or2Div64 (a b : Binary64) : Binary64 :=
  let ea := (a.bits >>> 52) &&& 0x7ff
  let eb := (b.bits >>> 52) &&& 0x7ff
  if ea == 0 && 0 < eb && eb < 0x7ff then PortableTrig.zero64
  else if 0 < ea && ea < 0x7ff && 0 < eb && eb < 0x7ff && ea + 1021 ≤ eb then PortableTrig.zero64
  else a.div b

@[expose, noinline] def clampUnit64 (x : Binary64) : Binary64 :=
  if x.isNaN then PortableTrig.zero64
  else if x.less or2NegOne64 then or2NegOne64
  else if PortableTrig.one64.less x then PortableTrig.one64
  else x

@[expose] def or2ClampNonneg32 (x : Binary32) : Binary32 :=
  let xf := or2Admit32 x
  if xf.less .zero then .zero else xf

@[expose] def or2StepSize32 (beta : Binary32) : Binary32 :=
  or2Admit32 (Portable.exp (or2Admit32 beta))

@[expose] def or2UpdateBeta32 (beta dBeta : Binary32) : Binary32 :=
  (or2Add32 (or2Admit32 beta) (or2Admit32 dBeta)).saturate or2BetaMin or2BetaMaxLin

@[expose, noinline] def or2MaxEmaUpdate (vOld mag : Binary32) : Binary32 :=
  let m := abs32 (or2Admit32 mag)
  let vDec := or2AdmitNonneg32
    (or2Add32 (or2Mul32 or2OneMinusLambdaV (or2AdmitNonneg32 vOld)) (or2Mul32 or2LambdaV m))
  if vDec.less m then m else vDec

@[expose, noinline] def or2MaxEmaNorm (g vNew : Binary32) : Binary32 :=
  if vNew.less or2NormMin then .zero
  else (or2Admit32 (or2Div32 g vNew)).saturate Binary32.one.negate Binary32.one

@[expose, noinline] def or2ComputeDb (td xi hi vOld : Binary32) : Binary32 × Binary32 :=
  if abs32 xi == .zero then (or2AdmitNonneg32 vOld, .zero)
  else
    let g := or2Admit32 (or2Mul32 (or2Mul32 td xi) hi)
    let vNew := or2MaxEmaUpdate vOld (abs32 g)
    let u := or2MaxEmaNorm g vNew
    let lin := or2Admit32 (or2Mul32 or2MetaStep u)
    let dB := or2Admit32 (or2Sub32 lin (or2Admit32 (or2Mul32 or2ItoKappa (or2Mul32 lin lin))))
    (vNew, dB)

@[expose, noinline] def bonferroniThreshold64 (nTests : Nat) : Binary64 :=
  let n64 := Binary64.ofUInt64 (max 2 nTests).toUInt64
  let lnN := PortableTrig.lnWide64 n64
  let twoLn := or2Mul64 PortableTrig.two64 lnN
  if twoLn.isNaN || twoLn.less PortableTrig.zero64 then PortableTrig.zero64
  else PortableTrig.sqrtWide twoLn

@[expose] def key1Hash (chId val : UInt64) : UInt64 :=
  Acorn.Rng.mix64 (0x1111111111111111 ^^^ chId ^^^ Acorn.Rng.mix64 (val + 0x517cc1b727220a95))

@[expose] def key2Hash (chA valA chB valB : UInt64) : UInt64 :=
  let ha := Acorn.Rng.mix64 (chA ^^^ Acorn.Rng.mix64 (valA + 0x9e3779b97f4a7c15))
  let hb := Acorn.Rng.mix64 (chB ^^^ Acorn.Rng.mix64 (valB + 0xbf58476d1ce4e5b9))
  Acorn.Rng.mix64 (0x2222222222222222 ^^^ ha ^^^ Acorn.Rng.mix64 (hb + 0x94d049bb133111eb))

@[expose] def chanPredHash (val : UInt64) (pa : Nat) : UInt64 :=
  Acorn.Rng.mix64 (val ^^^ Acorn.Rng.mix64 (pa.toUInt64 + 0x9e3779b97f4a7c15))

@[expose] def pairPredHash (valA valB : UInt64) (pa : Nat) : UInt64 :=
  Acorn.Rng.mix64
    (valA ^^^ Acorn.Rng.mix64 (valB + 0x517cc1b727220a95) ^^^
      Acorn.Rng.mix64 (pa.toUInt64 + 0x9e3779b97f4a7c15))

@[expose] def or2FoldNatRecCosted {α : Type} :
    Nat → Nat → α → (α → Nat → CostedWith Or2Site α) → CostedWith Or2Site α
  | 0, _, acc, _ => CostedWith.op .visit acc
  | rem + 1, i, acc, f =>
    CostedWith.charge .visit <|
      CostedWith.bind (f acc i) fun next =>
        or2FoldNatRecCosted rem (i + 1) next f

@[expose, noinline] def or2FoldNatCosted {α : Type} (n : Nat) (init : α)
    (f : α → Nat → CostedWith Or2Site α) : CostedWith Or2Site α :=
  or2FoldNatRecCosted n 0 init f

@[expose] def or2ReplicateArrayCosted {α : Type} (n : Nat) (v : α) :
    CostedWith Or2Site (Array α) :=
  CostedWith.bind (CostedWith.replicate n v) fun vec =>
    CostedWith.pure vec.toArray

@[expose] def getU64 (arr : Array UInt64) (idx : Nat) : UInt64 :=
  if h : idx < arr.size then arr[idx] else 0

@[expose] def setU64 (arr : Array UInt64) (idx : Nat) (val : UInt64) : Array UInt64 :=
  if h : idx < arr.size then arr.set idx val h else arr

@[expose] def getU32 (arr : Array UInt32) (idx : Nat) : UInt32 :=
  if h : idx < arr.size then arr[idx] else 0

@[expose] def setU32 (arr : Array UInt32) (idx : Nat) (val : UInt32) : Array UInt32 :=
  if h : idx < arr.size then arr.set idx val h else arr

@[expose] def getU16 (arr : Array UInt16) (idx : Nat) : UInt16 :=
  if h : idx < arr.size then arr[idx] else 0

@[expose] def setU16 (arr : Array UInt16) (idx : Nat) (val : UInt16) : Array UInt16 :=
  if h : idx < arr.size then arr.set idx val h else arr

@[expose] def getBool (arr : Array Bool) (idx : Nat) : Bool :=
  if h : idx < arr.size then arr[idx] else false

@[expose] def setBool (arr : Array Bool) (idx : Nat) (val : Bool) : Array Bool :=
  if h : idx < arr.size then arr.set idx val h else arr

@[expose] def getB64 (arr : Array Binary64) (idx : Nat) : Binary64 :=
  if h : idx < arr.size then arr[idx] else PortableTrig.zero64

@[expose] def setB64 (arr : Array Binary64) (idx : Nat) (val : Binary64) : Array Binary64 :=
  if h : idx < arr.size then arr.set idx val h else arr

structure Or2Config where
  actCount : Nat
  scalCount : Nat
  basisDim : Nat
  allocSets : Nat
  allocCap : Nat
  alphaP : Binary32
  lambdaU : Binary32
  allocBetaInit : Binary32

@[expose] def Or2Config.forWire (w : Acorn.Wire.WireInterface) : Or2Config :=
  let actCount := w.iface.maxActions.word.toNat
  let scalCount := scalCountFor w
  let allocSets := allocSetsFor actCount
  { actCount := actCount
    scalCount := scalCount
    basisDim := 1 + scalCount
    allocSets := allocSets
    allocCap := allocSets * allocWays
    alphaP := or2AlphaP
    lambdaU := or2LambdaU
    allocBetaInit := or2BetaMaxLin }

structure ZStats where
  m : Binary64
  s2 : Binary64
  s1 : Binary64
  w2 : Binary64
  z : Binary64
  deriving DecidableEq

structure Or2ChanInfo where
  chId : UInt64
  gen : UInt32
  lastSeen : UInt64
  evalSeen : UInt64
  m : Binary64
  s2 : Binary64
  s1 : Binary64
  w2 : Binary64
  z : Binary64
  valid : Bool
  admitted : Bool
  deriving DecidableEq

@[expose] def Or2ChanInfo.empty : Or2ChanInfo where
  chId := 0
  gen := 1
  lastSeen := 0
  evalSeen := 0
  m := PortableTrig.zero64
  s2 := PortableTrig.zero64
  s1 := PortableTrig.zero64
  w2 := PortableTrig.zero64
  z := PortableTrig.zero64
  valid := false
  admitted := false

structure Or2PairSlot where
  slotA : UInt16
  slotB : UInt16
  gen : UInt32
  age : UInt32
  evalSeen : UInt64
  m : Binary64
  s2 : Binary64
  s1 : Binary64
  w2 : Binary64
  z : Binary64
  active : Bool
  admitted : Bool
  deriving DecidableEq

@[expose] def Or2PairSlot.empty : Or2PairSlot where
  slotA := 0
  slotB := 0
  gen := 1
  age := 0
  evalSeen := 0
  m := PortableTrig.zero64
  s2 := PortableTrig.zero64
  s1 := PortableTrig.zero64
  w2 := PortableTrig.zero64
  z := PortableTrig.zero64
  active := false
  admitted := false

structure Or2ActiveFeat where
  keyHash : UInt64
  entry : UInt32
  basis : UInt16
  val : Binary32
  deriving DecidableEq

structure Or2PrevTok where
  slot : UInt16
  val : UInt64
  deriving DecidableEq

@[expose] def getChan (arr : Array Or2ChanInfo) (idx : Nat) : Or2ChanInfo :=
  if h : idx < arr.size then arr[idx] else Or2ChanInfo.empty

@[expose] def setChan (arr : Array Or2ChanInfo) (idx : Nat) (val : Or2ChanInfo) :
    Array Or2ChanInfo :=
  if h : idx < arr.size then arr.set idx val h else arr

@[expose] def getPair (arr : Array Or2PairSlot) (idx : Nat) : Or2PairSlot :=
  if h : idx < arr.size then arr[idx] else Or2PairSlot.empty

@[expose] def setPair (arr : Array Or2PairSlot) (idx : Nat) (val : Or2PairSlot) :
    Array Or2PairSlot :=
  if h : idx < arr.size then arr.set idx val h else arr

@[expose] def getFeat (arr : Array Or2ActiveFeat) (idx : Nat) : Or2ActiveFeat :=
  if h : idx < arr.size then arr[idx] else ⟨0, 0, 0, .zero⟩

@[expose] def getTok (arr : Array Or2PrevTok) (idx : Nat) : Or2PrevTok :=
  if h : idx < arr.size then arr[idx] else ⟨0, 0⟩

structure Or2BaseState where
  stepIdx : UInt64
  baseE0 : Binary64
  hasBaseE0 : Bool
  baseB0 : Array Binary32
  baseBs : Array Binary32
  deriving DecidableEq

structure Or2ChanBank where
  chans : Array Or2ChanInfo
  chMap : Array UInt16
  nChans : UInt16
  chCellTag : Array UInt32
  chCellGen : Array UInt32
  chCellLru : Array UInt64
  chCellMu0 : Array Binary32
  chCellMus : Array Binary32
  admittedChans : Array UInt16
  deriving DecidableEq

structure Or2PairBank where
  pairs : Array Or2PairSlot
  prCellTag : Array UInt32
  prCellGen : Array UInt32
  prCellLru : Array UInt64
  prCellMu : Array Binary32
  pairCursor : UInt64
  pairSeed : UInt64
  admittedPairs : Array UInt16
  deriving DecidableEq

structure Or2AllocTable where
  allocKey : Array UInt64
  allocOcc : Array Bool
  allocLru : Array UInt64
  wAlloc : Array Binary32
  betaAlloc : Array Binary32
  hAlloc : Array Binary32
  vAlloc : Array Binary32
  diagAllocEvictions : UInt64
  deriving DecidableEq

structure Or2PrevCache where
  prevFeats : Array Or2ActiveFeat
  prevToks : Array Or2PrevTok
  prevScal : Array Binary32
  deriving DecidableEq

structure Or2State where
  base : Or2BaseState
  chan : Or2ChanBank
  pair : Or2PairBank
  alloc : Or2AllocTable
  prev : Or2PrevCache
  deriving DecidableEq

structure Or2StepCache where
  curFeats : Array Or2ActiveFeat
  curToks : Array Or2PrevTok
  curScal : Array Binary32
  curPresent : Array Bool
  curSlotVal : Array UInt64
  deriving DecidableEq

@[expose] def Or2ArrayAll {α : Type} (P : α → Prop) (arr : Array α) : Prop :=
  ∀ (i : Nat) (h : i < arr.size), P arr[i]

@[expose] def Or2ChanInfo.WellFormed (stepIdx : UInt64) (c : Or2ChanInfo) : Prop :=
  c.gen ≠ 0 ∧
  c.evalSeen.toNat ≤ stepIdx.toNat ∧
  c.m.Finite ∧
  Nonneg64 c.s2 ∧
  Nonneg64 c.s1 ∧
  Nonneg64 c.w2 ∧
  c.z.Finite ∧
  (c.admitted = true → c.valid = true ∧ minEvalSeen ≤ c.evalSeen.toNat)

@[expose] def Or2PairSlot.WellFormed (stepIdx : UInt64) (p : Or2PairSlot) : Prop :=
  p.slotA.toNat < cMax ∧
  p.slotB.toNat < cMax ∧
  p.gen ≠ 0 ∧
  p.evalSeen.toNat ≤ stepIdx.toNat ∧
  p.m.Finite ∧
  Nonneg64 p.s2 ∧
  Nonneg64 p.s1 ∧
  Nonneg64 p.w2 ∧
  p.z.Finite ∧
  (p.admitted = true → p.active = true ∧ minEvalSeen ≤ p.evalSeen.toNat)

@[expose] def Or2ActiveFeat.WellFormed (allocCap basisDim : Nat) (f : Or2ActiveFeat) : Prop :=
  f.entry.toNat < allocCap ∧
  f.basis.toNat < basisDim ∧
  f.val.Finite

structure Or2BaseWellFormed (w : Acorn.Wire.WireInterface) (b : Or2BaseState) : Prop where
  baseE0Nonneg : Nonneg64 b.baseE0
  baseB0Size : b.baseB0.size = w.iface.maxActions.word.toNat
  baseB0Finite : Or2ArrayAll Binary32.Finite b.baseB0
  baseBsSize : b.baseBs.size = w.iface.maxActions.word.toNat * scalCountFor w
  baseBsFinite : Or2ArrayAll Binary32.Finite b.baseBs

structure Or2ChanWellFormed (w : Acorn.Wire.WireInterface) (stepIdx : UInt64)
    (c : Or2ChanBank) : Prop where
  chansSize : c.chans.size = cMax
  chansWf : Or2ArrayAll (Or2ChanInfo.WellFormed stepIdx) c.chans
  chMapSizeEq : c.chMap.size = chMapSize
  chMapValid : Or2ArrayAll (fun v : UInt16 => v = chMapEmpty ∨ v.toNat < cMax) c.chMap
  nChansLe : c.nChans.toNat ≤ cMax
  chCellTagSize : c.chCellTag.size = chPredCells
  chCellGenSize : c.chCellGen.size = chPredCells
  chCellLruSize : c.chCellLru.size = chPredCells
  chCellMu0Size : c.chCellMu0.size = chPredCells
  chCellMu0Finite : Or2ArrayAll Binary32.Finite c.chCellMu0
  chCellMusSize : c.chCellMus.size = chPredCells * scalCountFor w
  chCellMusFinite : Or2ArrayAll Binary32.Finite c.chCellMus
  admittedChansLe : c.admittedChans.size ≤ kSingMax
  admittedChansValid : Or2ArrayAll (fun sl : UInt16 => sl.toNat < cMax) c.admittedChans
  admittedChansIdle : stepIdx.toNat < minEvalSeen → c.admittedChans.size = 0

structure Or2PairWellFormed (stepIdx : UInt64) (p : Or2PairBank) : Prop where
  pairsSize : p.pairs.size = pPair
  pairsWf : Or2ArrayAll (Or2PairSlot.WellFormed stepIdx) p.pairs
  prCellTagSize : p.prCellTag.size = pairPredCells
  prCellGenSize : p.prCellGen.size = pairPredCells
  prCellLruSize : p.prCellLru.size = pairPredCells
  prCellMuSize : p.prCellMu.size = pairPredCells
  prCellMuFinite : Or2ArrayAll Binary32.Finite p.prCellMu
  admittedPairsLe : p.admittedPairs.size ≤ kPairMax
  admittedPairsValid : Or2ArrayAll (fun pi : UInt16 => pi.toNat < pPair) p.admittedPairs
  admittedPairsIdle : stepIdx.toNat < minEvalSeen → p.admittedPairs.size = 0

structure Or2AllocWellFormed (w : Acorn.Wire.WireInterface) (a : Or2AllocTable) : Prop where
  allocKeySize : a.allocKey.size = allocCapFor w.iface.maxActions.word.toNat
  allocOccSize : a.allocOcc.size = allocCapFor w.iface.maxActions.word.toNat
  allocLruSize : a.allocLru.size = allocCapFor w.iface.maxActions.word.toNat
  wAllocSize : a.wAlloc.size =
    allocCapFor w.iface.maxActions.word.toNat * w.iface.maxActions.word.toNat * basisDimFor w
  wAllocFinite : Or2ArrayAll Binary32.Finite a.wAlloc
  betaAllocSize : a.betaAlloc.size =
    allocCapFor w.iface.maxActions.word.toNat * w.iface.maxActions.word.toNat * basisDimFor w
  betaAllocBounded : Or2ArrayAll or2BetaLinRange.Contains a.betaAlloc
  hAllocSize : a.hAlloc.size =
    allocCapFor w.iface.maxActions.word.toNat * w.iface.maxActions.word.toNat * basisDimFor w
  hAllocFinite : Or2ArrayAll Binary32.Finite a.hAlloc
  vAllocSize : a.vAlloc.size =
    allocCapFor w.iface.maxActions.word.toNat * w.iface.maxActions.word.toNat * basisDimFor w
  vAllocNonneg : Or2ArrayAll Nonneg32 a.vAlloc

structure Or2PrevWellFormed (w : Acorn.Wire.WireInterface) (stepIdx : UInt64)
    (p : Or2PrevCache) : Prop where
  prevFeatsLe : p.prevFeats.size ≤ maxActiveFeatsFor (scalCountFor w)
  prevFeatsWf :
    Or2ArrayAll (Or2ActiveFeat.WellFormed (allocCapFor w.iface.maxActions.word.toNat) (basisDimFor w))
      p.prevFeats
  prevFeatsIdle : stepIdx.toNat < minEvalSeen → p.prevFeats.size = 0
  prevToksLe : p.prevToks.size ≤ w.iface.maxTokens
  prevToksValid : Or2ArrayAll (fun t : Or2PrevTok => t.slot.toNat < cMax) p.prevToks
  prevScalSize : p.prevScal.size = scalCountFor w
  prevScalFinite : Or2ArrayAll Binary32.Finite p.prevScal

structure Or2WellFormed (w : Acorn.Wire.WireInterface) (s : Or2State) : Prop where
  baseWf : Or2BaseWellFormed w s.base
  chanWf : Or2ChanWellFormed w s.base.stepIdx s.chan
  pairWf : Or2PairWellFormed s.base.stepIdx s.pair
  allocWf : Or2AllocWellFormed w s.alloc
  prevWf : Or2PrevWellFormed w s.base.stepIdx s.prev

structure Or2StepCacheWellFormed (w : Acorn.Wire.WireInterface) (stepIdx : UInt64)
    (c : Or2StepCache) : Prop where
  curFeatsLe : c.curFeats.size ≤ maxActiveFeatsFor (scalCountFor w)
  curFeatsWf :
    Or2ArrayAll (Or2ActiveFeat.WellFormed (allocCapFor w.iface.maxActions.word.toNat) (basisDimFor w))
      c.curFeats
  curFeatsIdle : stepIdx.toNat < minEvalSeen → c.curFeats.size = 0
  curToksLe : c.curToks.size ≤ w.iface.maxTokens
  curToksValid : Or2ArrayAll (fun t : Or2PrevTok => t.slot.toNat < cMax) c.curToks
  curScalSize : c.curScal.size = scalCountFor w
  curScalFinite : Or2ArrayAll Binary32.Finite c.curScal
  curPresentSize : c.curPresent.size = cMax
  curSlotValSize : c.curSlotVal.size = cMax

theorem allocSetsFor_pos (actCount : Nat) : 0 < allocSetsFor actCount := by
  unfold allocSetsFor
  split
  · decide
  · split
    · decide
    · split <;> decide

theorem allocSetsFor_eq_1024_of_le64 {actCount : Nat} (h : actCount ≤ 64) :
    allocSetsFor actCount = 1024 ∧ allocCapFor actCount = 4096 := by
  unfold allocCapFor allocSetsFor allocWays
  simp only [h, ↓reduceIte]
  exact ⟨trivial, trivial⟩

theorem allocCapFor_pos (actCount : Nat) : 0 < allocCapFor actCount := by
  unfold allocCapFor allocWays
  have h := allocSetsFor_pos actCount
  omega

theorem allocCapFor_le_4096 (actCount : Nat) : allocCapFor actCount ≤ 4096 := by
  unfold allocCapFor allocSetsFor allocWays
  split
  · decide
  · split
    · decide
    · split <;> decide

theorem allocCapFor_mul_le {actCount : Nat} (h : actCount ≤ 4096) :
    allocCapFor actCount * actCount ≤ 262144 := by
  unfold allocCapFor allocSetsFor allocWays
  split
  · omega
  · split
    · omega
    · split <;> omega

theorem or2CostedBind_val {α β : Type} (x : CostedWith Or2Site α)
    (f : α → CostedWith Or2Site β) :
    (CostedWith.bind x f).val = (f x.val).val := by
  rw [← CostedWith.bind_eq, CostedWith.bind_val]

theorem or2FoldNatRecCosted_val {α : Type} (rem i : Nat) (acc : α)
    (f : α → Nat → CostedWith Or2Site α) :
    (or2FoldNatRecCosted rem i acc f).val =
      foldNatRec rem i acc (fun a k => (f a k).val) := by
  induction rem generalizing i acc with
  | zero =>
    unfold or2FoldNatRecCosted foldNatRec
    exact CostedWith.op_val Or2Site.visit acc
  | succ rem ih =>
    unfold or2FoldNatRecCosted foldNatRec
    rw [CostedWith.charge_val, or2CostedBind_val]
    exact ih (i + 1) (f acc i).val

theorem or2FoldNatCosted_val {α : Type} (n : Nat) (init : α)
    (f : α → Nat → CostedWith Or2Site α) :
    (or2FoldNatCosted n init f).val = foldNat n init (fun a k => (f a k).val) :=
  or2FoldNatRecCosted_val n 0 init f

theorem or2ReplicateArrayCosted_val {α : Type} (n : Nat) (v : α) :
    (or2ReplicateArrayCosted n v).val = Array.replicate n v := by
  unfold or2ReplicateArrayCosted
  rw [or2CostedBind_val, CostedWith.pure_val, CostedWith.replicate_val]
  rfl

theorem setU64_size (arr : Array UInt64) (idx : Nat) (val : UInt64) :
    (setU64 arr idx val).size = arr.size := by
  unfold setU64; split; · exact Array.size_set _
  · rfl

theorem setU32_size (arr : Array UInt32) (idx : Nat) (val : UInt32) :
    (setU32 arr idx val).size = arr.size := by
  unfold setU32; split; · exact Array.size_set _
  · rfl

theorem setU16_size (arr : Array UInt16) (idx : Nat) (val : UInt16) :
    (setU16 arr idx val).size = arr.size := by
  unfold setU16; split; · exact Array.size_set _
  · rfl

theorem setBool_size (arr : Array Bool) (idx : Nat) (val : Bool) :
    (setBool arr idx val).size = arr.size := by
  unfold setBool; split; · exact Array.size_set _
  · rfl

theorem setB64_size (arr : Array Binary64) (idx : Nat) (val : Binary64) :
    (setB64 arr idx val).size = arr.size := by
  unfold setB64; split; · exact Array.size_set _
  · rfl

theorem setChan_size (arr : Array Or2ChanInfo) (idx : Nat) (val : Or2ChanInfo) :
    (setChan arr idx val).size = arr.size := by
  unfold setChan; split; · exact Array.size_set _
  · rfl

theorem setPair_size (arr : Array Or2PairSlot) (idx : Nat) (val : Or2PairSlot) :
    (setPair arr idx val).size = arr.size := by
  unfold setPair; split; · exact Array.size_set _
  · rfl

theorem satIncU64_le (x : UInt64) : x.toNat ≤ (satIncU64 x).toNat := by
  unfold satIncU64 or2U64Max
  by_cases h : x == 0xffffffffffffffff
  · simp only [h, ↓reduceIte]; exact Nat.le_refl _
  · simp only [h, Bool.false_eq_true, ↓reduceIte]
    have hNe : x.toNat ≠ 0xffffffffffffffff := by
      intro heq
      apply h
      exact beq_iff_eq.mpr (UInt64.toNat_inj.mp heq)
    have hLt := x.toNat_lt
    rw [UInt64.toNat_add, UInt64.toNat_one]
    omega

theorem satIncU64_mono {a b : UInt64} (h : a.toNat ≤ b.toNat) :
    (satIncU64 a).toNat ≤ (satIncU64 b).toNat := by
  unfold satIncU64 or2U64Max
  have haLt := a.toNat_lt
  have hbLt := b.toNat_lt
  by_cases ha : a == 0xffffffffffffffff <;> by_cases hb : b == 0xffffffffffffffff
  · simp only [ha, hb, ↓reduceIte]; exact h
  · have haEq : a.toNat = 0xffffffffffffffff := congrArg UInt64.toNat (beq_iff_eq.mp ha)
    have hbNe : b.toNat ≠ 0xffffffffffffffff := fun heq => hb (beq_iff_eq.mpr (UInt64.toNat_inj.mp heq))
    omega
  · simp only [ha, hb, Bool.false_eq_true, ↓reduceIte]
    have haNe : a.toNat ≠ 0xffffffffffffffff := fun heq => ha (beq_iff_eq.mpr (UInt64.toNat_inj.mp heq))
    have hbEq : b.toNat = 0xffffffffffffffff := congrArg UInt64.toNat (beq_iff_eq.mp hb)
    rw [UInt64.toNat_add, UInt64.toNat_one]
    omega
  · simp only [ha, hb, Bool.false_eq_true, ↓reduceIte]
    have haNe : a.toNat ≠ 0xffffffffffffffff := fun heq => ha (beq_iff_eq.mpr (UInt64.toNat_inj.mp heq))
    have hbNe : b.toNat ≠ 0xffffffffffffffff := fun heq => hb (beq_iff_eq.mpr (UInt64.toNat_inj.mp heq))
    rw [UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_one]
    omega

theorem nextGenU32_ne_zero (g : UInt32) : nextGenU32 g ≠ 0 := by
  unfold nextGenU32
  dsimp only
  by_cases h : g + 1 == 0
  · simp only [h, ↓reduceIte]; decide
  · simp only [h, Bool.false_eq_true, ↓reduceIte]
    intro heq
    exact h (beq_iff_eq.mpr heq)

theorem nonneg32_finite {x : Binary32} (h : Nonneg32 x) : x.Finite := by
  unfold Nonneg32 at h
  rw [UInt32.lt_iff_toNat_lt] at h
  unfold Binary32.Finite Binary32.magnitude
  rw [UInt32.toNat_and]
  change x.bits.toNat &&& (2 ^ 31 - 1) < 0x7f800000
  rw [Nat.and_two_pow_sub_one_eq_mod x.bits.toNat 31]
  change x.bits.toNat < 0x7f800000 at h
  omega

theorem nonneg32_not_negative {x : Binary32} (h : Nonneg32 x) : ¬ x.Negative := by
  unfold Nonneg32 at h
  rw [UInt32.lt_iff_toNat_lt] at h
  unfold Binary32.Negative
  change x.bits.toNat < 0x7f800000 at h
  omega

theorem nonneg64_finite {x : Binary64} (h : Nonneg64 x) : x.Finite := by
  unfold Nonneg64 at h
  rw [UInt64.lt_iff_toNat_lt] at h
  unfold Binary64.Finite Binary64.magnitude
  rw [UInt64.toNat_and]
  change x.bits.toNat &&& (2 ^ 63 - 1) < 0x7ff0000000000000
  rw [Nat.and_two_pow_sub_one_eq_mod x.bits.toNat 63]
  change x.bits.toNat < 0x7ff0000000000000 at h
  omega

theorem nonneg64_sign_zero {x : Binary64} (h : Nonneg64 x) : x.bits.toNat < 2 ^ 63 := by
  unfold Nonneg64 at h
  rw [UInt64.lt_iff_toNat_lt] at h
  change x.bits.toNat < 0x7ff0000000000000 at h
  omega

theorem isFiniteBits32_iff_or2 (x : Binary32) :
    isFiniteBits32 x.bits = true ↔ x.Finite := by
  have hlt := x.bits.toNat_lt
  have hmag : x.magnitude = x.bits.toNat % 2 ^ 31 := by
    unfold Binary32.magnitude
    rw [UInt32.toNat_and]
    exact Nat.and_two_pow_sub_one_eq_mod x.bits.toNat 31
  have hexp : ((x.bits >>> 23) &&& 0xff).toNat = (x.bits.toNat / 2 ^ 23) % 256 := by
    rw [UInt32.toNat_and]
    change (x.bits.toNat >>> 23) &&& 255 = _
    rw [Nat.shiftRight_eq_div_pow]
    exact Nat.and_two_pow_sub_one_eq_mod _ 8
  unfold isFiniteBits32 Binary32.Finite
  rw [bne_iff_ne, ne_eq, ← UInt32.toNat_inj, hexp, hmag]
  change (x.bits.toNat / 2 ^ 23) % 256 ≠ 255 ↔ x.bits.toNat % 2 ^ 31 < 0x7f800000
  omega

theorem isFiniteBits64_iff (x : Binary64) :
    isFiniteBits64 x.bits = true ↔ x.Finite := by
  have hlt := x.bits.toNat_lt
  have hmag : x.magnitude = x.bits.toNat % 2 ^ 63 := by
    unfold Binary64.magnitude
    rw [UInt64.toNat_and]
    exact Nat.and_two_pow_sub_one_eq_mod x.bits.toNat 63
  have hexp : ((x.bits >>> 52) &&& 0x7ff).toNat = (x.bits.toNat / 2 ^ 52) % 2048 := by
    rw [UInt64.toNat_and]
    change (x.bits.toNat >>> 52) &&& 2047 = _
    rw [Nat.shiftRight_eq_div_pow]
    exact Nat.and_two_pow_sub_one_eq_mod _ 11
  unfold isFiniteBits64 Binary64.Finite
  rw [bne_iff_ne, ne_eq, ← UInt64.toNat_inj, hexp, hmag]
  change (x.bits.toNat / 2 ^ 52) % 2048 ≠ 2047 ↔ x.bits.toNat % 2 ^ 63 < 0x7ff0000000000000
  omega

theorem flushSub32_finite {x : Binary32} (hx : x.Finite) : (flushSub32 x).Finite := by
  unfold flushSub32
  split
  · decide
  · exact hx

theorem or2Admit32_finite (x : Binary32) : (or2Admit32 x).Finite := by
  unfold or2Admit32
  apply flushSub32_finite
  unfold Acorn.R2A2Cap.admit32 Acorn.R2A2Cap.admitWord32
  by_cases h : isFiniteBits32 x.bits = true
  · rw [ite_eq_left h]; exact (isFiniteBits32_iff_or2 x).mp h
  · rw [ite_eq_right h]; decide

theorem or2AdmitNonneg32_nonneg (x : Binary32) : Nonneg32 (or2AdmitNonneg32 x) := by
  unfold or2AdmitNonneg32 Nonneg32
  split
  · rename_i h
    unfold flushSub32
    split
    · decide
    · exact h
  · decide

theorem or2Admit64_finite (x : Binary64) : (or2Admit64 x).Finite := by
  unfold or2Admit64
  by_cases h : isFiniteBits64 x.bits = true
  · rw [ite_eq_left h]; exact (isFiniteBits64_iff x).mp h
  · rw [ite_eq_right h]; decide

theorem or2AdmitNonneg64_nonneg (x : Binary64) : Nonneg64 (or2AdmitNonneg64 x) := by
  unfold or2AdmitNonneg64 Nonneg64
  split
  · assumption
  · decide

theorem or2UpdateBeta32_contains (beta dBeta : Binary32) :
    or2BetaLinRange.Contains (or2UpdateBeta32 beta dBeta) := by
  unfold or2UpdateBeta32
  exact Interval32.saturate_contains or2BetaLinRange _

theorem or2BetaMaxLin_in_range : or2BetaLinRange.Contains or2BetaMaxLin := by decide

theorem or2ProjectWeight_finite (x : Binary32) : (x.project or2WeightBound).Finite := by
  let iv : Interval32 := ⟨or2WeightBound.negate, or2WeightBound, by decide, by decide, by decide⟩
  let sym : Symmetric32 := ⟨iv, rfl, by decide⟩
  exact (sym.symmetric_project_contains x).1

theorem or2SaturateWeight_finite (x : Binary32) :
    (x.saturate or2WeightBound.negate or2WeightBound).Finite := by
  let iv : Interval32 := ⟨or2WeightBound.negate, or2WeightBound, by decide, by decide, by decide⟩
  exact (Interval32.saturate_contains iv x).1

theorem or2MaxEmaUpdate_nonneg (vOld mag : Binary32) :
    Nonneg32 (or2MaxEmaUpdate vOld mag) := by
  unfold or2MaxEmaUpdate
  dsimp only
  split
  · have hFin : (or2Admit32 mag).Finite := or2Admit32_finite mag
    unfold Nonneg32 abs32
    rw [UInt32.lt_iff_toNat_lt]
    have hMag : ((or2Admit32 mag).bits &&& 0x7fffffff).toNat < 0x7f800000 := hFin
    exact hMag
  · exact or2AdmitNonneg32_nonneg _

theorem or2ComputeDb_vNew_nonneg (td xi hi vOld : Binary32) :
    Nonneg32 (or2ComputeDb td xi hi vOld).1 := by
  unfold or2ComputeDb
  split
  · exact or2AdmitNonneg32_nonneg vOld
  · exact or2MaxEmaUpdate_nonneg vOld _

end Acorn.Or2
