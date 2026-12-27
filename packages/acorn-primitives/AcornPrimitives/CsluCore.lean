module

public import AcornPrimitives.R2A2CapCore

public section

namespace Acorn.Cslu

open Acorn.R2A2Cap

abbrev CsluSite := Acorn.R2A2Cap.R2A2CapSite

inductive ActKind where
  | gate
  | value
  deriving DecidableEq

inductive ParamKind where
  | gateBias
  | valBias
  | weight
  deriving DecidableEq

structure ProposerPolicy where
  trDecay : Binary32
  varDecay : Binary32
  tdEmaRate : Binary32
  zFastLam : Binary32
  energyEps : Binary32
  minSlotAge : Nat
  slotUtilCeiling : Binary32
  evictRatio : Binary32
  minProposalScore : Binary32
  resetMinProposalScore : Binary32

structure SlotQuery32 where
  proposalReady : Bool
  slotAge : Nat
  slotUtil : Binary32
  currentChanScore : Binary32
  candChanScore : Binary32

structure Config where
  baseCfg : Acorn.R2A2Cap.Config
  memUnits : Nat
  sparseFanIn : Nat
  adaptSlots : Nat
  slotIndices : List (List Nat)
  bgMin : Binary32
  bgMax : Binary32
  bvBound : Binary32
  gateL2Max : Binary32
  valL2Max : Binary32
  alphaRec : Binary32
  etaRec : Binary32
  lv : Binary32
  epsSlot : Binary32
  alphaInitMem : Binary32
  tauTr : Binary32
  tauV : Binary32
  proposer : ProposerPolicy
  workPerStep : Nat

@[expose] def csluObsDim : Nat := 64
@[expose] def csluBankSize : Nat := 64
@[expose] def csluHalfBank : Nat := 32
@[expose] def csluMemUnits : Nat := 16
@[expose] def csluSparseFanIn : Nat := 16
@[expose] def csluAdaptSlots : Nat := 8
@[expose] def csluTopChansK : Nat := 32
@[expose] def csluTopVarK : Nat := 16

@[expose] def defaultBgMin : Binary32 := ⟨0xc0c00000⟩
@[expose] def defaultBgMax : Binary32 := ⟨0x40800000⟩
@[expose] def defaultBvBound : Binary32 := ⟨0x40800000⟩
@[expose] def defaultGateL2Max : Binary32 := ⟨0x40c00000⟩
@[expose] def defaultValL2Max : Binary32 := ⟨0x40c00000⟩
@[expose] def defaultAlphaRec : Binary32 := ⟨0x3d4ccccd⟩
@[expose] def defaultEtaRec : Binary32 := ⟨0x3dcccccd⟩
@[expose] def defaultEpsSlot : Binary32 := ⟨0x38d1b717⟩
@[expose] def defaultAlphaInitMem : Binary32 := ⟨0x3c000000⟩
@[expose] def defaultTrDecay : Binary32 := ⟨0x3ba3d70a⟩
@[expose] def defaultVarDecay : Binary32 := ⟨0x3c23d70a⟩
@[expose] def defaultTdEmaRate : Binary32 := ⟨0x3ba3d70a⟩
@[expose] def defaultZFastLam : Binary32 := ⟨0x3f666666⟩
@[expose] def defaultEnergyEps : Binary32 := ⟨0x358637bd⟩
@[expose] def defaultSlotUtilCeiling : Binary32 := ⟨0x3d4ccccd⟩
@[expose] def defaultEvictRatio : Binary32 := ⟨0x3f000000⟩
@[expose] def defaultMinProposalScore : Binary32 := ⟨0x3e800000⟩
@[expose] def defaultResetMinProposalScore : Binary32 := ⟨0x3d4ccccd⟩
@[expose] def defaultWnlScale : Binary32 := ⟨0x3d7d6d54⟩
@[expose] def defaultWmScale : Binary32 := ⟨0x3db504f3⟩
@[expose] def defaultGwScale : Binary32 := ⟨0x3eb504f3⟩
@[expose] def defaultTdClip : Binary32 := ⟨0x43800000⟩

@[expose] def defaultProposerPolicy : ProposerPolicy where
  trDecay := defaultTrDecay
  varDecay := defaultVarDecay
  tdEmaRate := defaultTdEmaRate
  zFastLam := defaultZFastLam
  energyEps := defaultEnergyEps
  minSlotAge := 512
  slotUtilCeiling := defaultSlotUtilCeiling
  evictRatio := defaultEvictRatio
  minProposalScore := defaultMinProposalScore
  resetMinProposalScore := defaultResetMinProposalScore

@[expose] def slotChannel (obsDim adaptSlots unitIdx k : Nat) : Nat :=
  let h := unitIdx / 2
  let p := unitIdx % 2
  let m :=
    if k < adaptSlots then
      ((h + 4) % 8) * 8 + k
    else
      h * 8 + (k - adaptSlots)
  (m * 5 + p * 17) % obsDim

@[expose] def slotRow (obsDim sparseFanIn adaptSlots unitIdx : Nat) : List Nat :=
  (List.range sparseFanIn).map (slotChannel obsDim adaptSlots unitIdx)

@[expose] def buildSlotIndices (obsDim memUnits sparseFanIn adaptSlots : Nat) : List (List Nat) :=
  (List.range memUnits).map (slotRow obsDim sparseFanIn adaptSlots)

@[expose] def Config.paramLo32 (cfg : Config) : ParamKind → Binary32
  | .gateBias => cfg.bgMin
  | .valBias => cfg.bvBound.negate
  | .weight => cfg.baseCfg.weightBound.negate

@[expose] def Config.paramHi32 (cfg : Config) : ParamKind → Binary32
  | .gateBias => cfg.bgMax
  | .valBias => cfg.bvBound
  | .weight => cfg.baseCfg.weightBound

@[expose] def defaultUnitWork (maxTokens maxScalars actCount : Nat) : Nat :=
  2 * (maxTokens + maxScalars) + 2000 * actCount + 50000

@[expose] def bonferroniThreshold (nTests : Nat) : Binary32 :=
  let nF := Binary32.ofUInt64 (max 2 nTests).toUInt64
  let lnN := admit32 (Portable.ln nF)
  let twoLn := admit32 ((Binary32.mk 0x40000000).mul lnN)
  if twoLn.less .zero then .zero else admit32 (Portable.sqrt twoLn)

@[expose] def Config.forWire (w : Acorn.Wire.WireInterface) : Config :=
  let actCount := w.iface.maxActions.word.toNat
  let baseCfg := Acorn.R2A2Cap.Config.forWire w
  { baseCfg := baseCfg
    memUnits := csluMemUnits
    sparseFanIn := csluSparseFanIn
    adaptSlots := csluAdaptSlots
    slotIndices := buildSlotIndices csluObsDim csluMemUnits csluSparseFanIn csluAdaptSlots
    bgMin := defaultBgMin
    bgMax := defaultBgMax
    bvBound := defaultBvBound
    gateL2Max := defaultGateL2Max
    valL2Max := defaultValL2Max
    alphaRec := defaultAlphaRec
    etaRec := defaultEtaRec
    lv := defaultLambdaV
    epsSlot := defaultEpsSlot
    alphaInitMem := defaultAlphaInitMem
    tauTr := bonferroniThreshold (2 * csluObsDim * max 1 actCount)
    tauV := bonferroniThreshold (2 * csluObsDim)
    proposer := defaultProposerPolicy
    workPerStep := defaultUnitWork w.iface.maxTokens w.iface.maxScalars actCount }

@[expose] def admitNonneg32 (x : Binary32) : Binary32 :=
  if x.bits < (0x7f800000 : UInt32) then x else .zero

@[expose] def unitAct32 (k : ActKind) (z : Binary32) : Binary32 :=
  let zf := admit32 z
  match k with
  | .gate => admit32 (Portable.sigmoid zf)
  | .value => admit32 (Portable.tanh zf)

@[expose] def csluStep32 (hPrev g v : Binary32) : Binary32 :=
  let h64 := Conversion.widen (admit32 hPrev)
  let g64 := Conversion.widen (admit32 g)
  let v64 := Conversion.widen (admit32 v)
  let om := PortableTrig.one64.sub g64
  admit32 (Conversion.narrow ((om.mul h64).add (g64.mul v64)))

@[expose] def rtrlTrace32 (ePrev g dLoc : Binary32) : Binary32 :=
  let e64 := Conversion.widen (admit32 ePrev)
  let g64 := Conversion.widen (admit32 g)
  let d64 := Conversion.widen (admit32 dLoc)
  let om := PortableTrig.one64.sub g64
  admit32 (Conversion.narrow ((om.mul e64).add d64))

@[expose] def slotScaleUpdate32 (cfg : Config) (vOld ag : Binary32) : Binary32 :=
  let v := admitNonneg32 vOld
  let a := admitNonneg32 ag
  if a == .zero then v
  else
    let v64 := Conversion.widen v
    let a64 := Conversion.widen a
    let lv64 := Conversion.widen (admitNonneg32 cfg.lv)
    let eps64 := Conversion.widen (admitNonneg32 cfg.epsSlot)
    let denom := (a64.add v64).add eps64
    let lvEff := ((PortableTrig.two64.mul lv64).mul a64).div denom
    let om := PortableTrig.one64.sub lvEff
    let vDec := (om.mul v64).add (lvEff.mul a64)
    let vNew := if vDec.less a64 then a64 else vDec
    admitNonneg32 (Conversion.narrow vNew)

@[expose] def slotNormStep32 (cfg : Config) (gp vNew : Binary32) : Binary32 :=
  let gp64 := Conversion.widen (admit32 gp)
  let v64 := Conversion.widen (admitNonneg32 vNew)
  let eps64 := Conversion.widen (admitNonneg32 cfg.epsSlot)
  let ratio := (Conversion.narrow (gp64.div (v64.add eps64))).saturate
    Binary32.one.negate Binary32.one
  admit32 ((admitNonneg32 cfg.alphaRec).mul ratio)

@[expose] def clampParam32 (cfg : Config) (k : ParamKind) (x : Binary32) : Binary32 :=
  (admit32 x).saturate (cfg.paramLo32 k) (cfg.paramHi32 k)

@[expose] def capScale32 (val lim : Binary32) : Binary32 :=
  let vf := admit32 val
  let lf := admit32 lim
  if !lf.less vf then Binary32.one
  else admit32 (Conversion.narrow ((Conversion.widen lf).div (Conversion.widen vf)))

@[expose] def selectTieCslu32 (cfg : Config) (q qMax : Binary32) : Bool :=
  Acorn.R2A2Cap.selectTie32 cfg.baseCfg q qMax

structure CsluOps where
  admitWord : UInt32 → UInt32
  unitAct : ActKind → Binary32 → Binary32
  csluStep : Binary32 → Binary32 → Binary32 → Binary32
  rtrlTrace : Binary32 → Binary32 → Binary32 → Binary32
  slotScaleUpdate : Config → Binary32 → Binary32 → Binary32
  slotNormStep : Config → Binary32 → Binary32 → Binary32
  clampParam : Config → ParamKind → Binary32 → Binary32
  capScale : Binary32 → Binary32 → Binary32
  selectTie : Config → Binary32 → Binary32 → Bool

@[expose, noinline] def defaultCsluOps : CsluOps where
  admitWord := admitWord32
  unitAct := unitAct32
  csluStep := csluStep32
  rtrlTrace := rtrlTrace32
  slotScaleUpdate := slotScaleUpdate32
  slotNormStep := slotNormStep32
  clampParam := clampParam32
  capScale := capScale32
  selectTie := selectTieCslu32

@[expose, noinline] def admitCsluOp (ops : CsluOps) (x : Binary32) : Binary32 :=
  ⟨ops.admitWord x.bits⟩

@[expose, noinline] def r2a2OpsFor (ops : CsluOps) (cfg : Config) : R2A2CapOps :=
  { defaultR2A2CapOps with
    admitWord := ops.admitWord
    selectTie := fun _ q qMax => ops.selectTie cfg q qMax }

@[expose] def getB64 (arr : Array Binary64) (idx : Nat) : Binary64 :=
  if h : idx < arr.size then arr[idx] else PortableTrig.zero64

@[expose] def getU32 (arr : Array UInt32) (idx : Nat) : UInt32 :=
  if h : idx < arr.size then arr[idx] else 0

@[expose] def setU32 (arr : Array UInt32) (idx : Nat) (val : UInt32) : Array UInt32 :=
  if h : idx < arr.size then arr.set idx val h else arr

@[expose] def getBool (arr : Array Bool) (idx : Nat) : Bool :=
  if h : idx < arr.size then arr[idx] else false

@[expose] def setBool (arr : Array Bool) (idx : Nat) (val : Bool) : Array Bool :=
  if h : idx < arr.size then arr.set idx val h else arr

@[expose] def initBgForUnit (u : Nat) : Binary32 :=
  match u / 2 with
  | 0 => .zero
  | 1 => ⟨0xbf76daf5⟩
  | 2 => ⟨0xbfdba887⟩
  | 3 => ⟨0xc018cf60⟩
  | 4 => ⟨0xc0416a1d⟩
  | 5 => ⟨0xc068d1d9⟩
  | 6 => ⟨0xc087cbfd⟩
  | _ => ⟨0xc09b0395⟩

@[expose, noinline] def unifWeight (ops : CsluOps) (scale : Binary32)
    (rng : Acorn.Rng.Xoshiro256) : Binary32 × Acorn.Rng.Xoshiro256 :=
  let (u, nextRng) := rng.nextF64
  let centered := (PortableTrig.two64.mul u).sub PortableTrig.one64
  let scaled := centered.mul (Conversion.widen (admitCsluOp ops scale))
  (admitCsluOp ops (Conversion.narrow scaled), nextRng)

@[expose, noinline] def initBalancedCol (ops : CsluOps) (mat : Array Binary32)
    (stride col actCount : Nat) (scale : Binary32) (rng : Acorn.Rng.Xoshiro256) :
    Array Binary32 × Acorn.Rng.Xoshiro256 :=
  let (m1, sum64, rng1) := foldNat actCount (mat, PortableTrig.zero64, rng) fun (arr, s, r) a =>
    let (v, r1) := unifWeight ops scale r
    (setB32 arr (a * stride + col) v, s.add (Conversion.widen v), r1)
  let mean64 := sum64.div (Binary64.ofUInt64 (max 1 actCount).toUInt64)
  let m2 := foldNat actCount m1 fun arr a =>
    let idx := a * stride + col
    let v := Conversion.narrow ((Conversion.widen (getB32 arr idx)).sub mean64)
    setB32 arr idx (admitCsluOp ops v)
  (m2, rng1)

structure RecParams where
  bg : Array Binary32
  bv : Array Binary32
  wg : Array Binary32
  wv : Array Binary32

structure RecTraces where
  eBg : Array Binary32
  eBv : Array Binary32
  eWg : Array Binary32
  eWv : Array Binary32
  vBg : Array Binary32
  vBv : Array Binary32
  vWg : Array Binary32
  vWv : Array Binary32

structure RecDyn where
  hCur : Array Binary32
  hPrev : Array Binary32
  hMean : Array Binary32
  hVar : Array Binary32
  recUtil : Array Binary32
  recAge : Array Nat

structure RecWiring where
  inIdx : Array Nat
  slotUtil : Array Binary32
  slotAge : Array Nat
  recResetCnt : Array UInt32

structure RecState where
  params : RecParams
  traces : RecTraces
  dyn : RecDyn
  wiring : RecWiring

structure CrossExtra where
  pool1ValIdx : Array Nat
  gateWMem : Array Binary32
  crossBound : Array Bool
  bankResetCnt : Array UInt32

structure MemReadout where
  wMem : Array Binary32
  betaMem : Array Binary32
  hMem : Array Binary32
  vMem : Array Binary32

structure ProposerTraces where
  z0 : Array Binary32
  z1 : Array Binary32
  x2Ema : Array Binary32
  trM0 : Array Binary32
  trV0 : Array Binary32
  trM1 : Array Binary32
  trV1 : Array Binary32

structure ProposerVar where
  varM : Array Binary32
  varS2 : Array Binary32
  varE2 : Array Binary32
  varS1 : Array Binary32
  varW2 : Array Binary32

structure ProposerTd where
  tdEma : Binary32
  tdExcS2 : Binary32
  s1Td : Binary32
  varSeen : Nat
  tdMean : Array Binary32
  actDecay : Array Binary32
  actSeen : Array Nat

structure ProposerScores where
  chanScore : Array Binary32
  chanPeak : Array Binary32
  varScore : Array Binary32
  topChans : Array Nat
  topVarChans : Array Nat
  topVarCount : Nat

structure ProposerState where
  traces : ProposerTraces
  varStats : ProposerVar
  tdStats : ProposerTd
  scores : ProposerScores

structure CsluPrevRecord (actCount : Nat) where
  base : Acorn.R2A2Cap.PrevRecord actCount
  prevH : Array Binary32

structure CsluState (w : Acorn.Wire.WireInterface) where
  cfg : Config
  baseSeed : UInt64
  actRng : Acorn.Rng.Xoshiro256
  stepCount : Nat
  gtAccrualP0 : Binary32
  gtAccrualP1 : Binary32
  sigmaR : Binary32
  sparse : Acorn.R2A2Cap.SparseParams
  cross : CrossExtra
  head : Acorn.R2A2Cap.ReadoutParams
  memHead : MemReadout
  stats : Acorn.R2A2Cap.UnitStats
  mem : RecState
  prop : ProposerState
  prev : Option (CsluPrevRecord w.iface.maxActions.word.toNat)

abbrev WireState (w : Acorn.Wire.WireInterface) := CsluState w

@[expose, noinline] def initProposerState (obsDim actCount : Nat) : ProposerState :=
  let zObs := Array.replicate obsDim Binary32.zero
  let zActObs := Array.replicate (actCount * obsDim) Binary32.zero
  let topC := foldNat (min obsDim csluTopChansK) (Array.mkEmpty (min obsDim csluTopChansK))
    fun acc k => acc.push k
  { traces :=
      { z0 := zObs, z1 := zObs, x2Ema := zObs,
        trM0 := zActObs, trV0 := zActObs, trM1 := zActObs, trV1 := zActObs }
    varStats :=
      { varM := zObs, varS2 := zObs, varE2 := zObs, varS1 := zObs, varW2 := zObs }
    tdStats :=
      { tdEma := .zero, tdExcS2 := .zero, s1Td := .zero, varSeen := 0,
        tdMean := Array.replicate actCount .zero,
        actDecay := Array.replicate actCount Binary32.one,
        actSeen := Array.replicate actCount 0 }
    scores :=
      { chanScore := zObs, chanPeak := zObs, varScore := zObs,
        topChans := topC,
        topVarChans := Array.replicate (min obsDim csluTopVarK) obsDim,
        topVarCount := 0 } }

@[expose] def defaultRecTieScale64 : Binary64 := ⟨0x4059000000000000⟩
@[expose] def defaultBankTieScale64 : Binary64 := ⟨0x4069000000000000⟩

@[expose, noinline] def gtTieBucket (x : Binary32) (scale64 : Binary64) : Int :=
  (Conversion.toI32Word ((Conversion.widen (admitNonneg32 x)).mul scale64)).toInt

@[expose, noinline] def gtTieBucketHalf (x : Binary32) (scale64 : Binary64) : Int :=
  (Conversion.toI32Word
    (((Conversion.widen (admitNonneg32 x)).mul scale64).add PortableTrig.half64)).toInt

@[expose, noinline] def slotIndexAt (cfg : Config) (u k : Nat) : Nat :=
  match cfg.slotIndices[u]? with
  | some row => match row[k]? with
    | some c => c
    | none => slotChannel cfg.baseCfg.obsDim cfg.adaptSlots u k
  | none => slotChannel cfg.baseCfg.obsDim cfg.adaptSlots u k

@[expose, noinline] def initRecState (cfg : Config) : RecState :=
  let h := cfg.memUnits
  let k := cfg.sparseFanIn
  let nW := h * k
  let zH := Array.replicate h Binary32.zero
  let zW := Array.replicate nW Binary32.zero
  let bg := foldNat h (Array.mkEmpty h) fun acc u => acc.push (initBgForUnit u)
  let inIdx := foldNat nW (Array.mkEmpty nW) fun acc idx =>
    acc.push (slotIndexAt cfg (idx / k) (idx % k))
  { params := { bg := bg, bv := zH, wg := zW, wv := zW }
    traces :=
      { eBg := zH, eBv := zH, eWg := zW, eWv := zW,
        vBg := zH, vBv := zH, vWg := zW, vWv := zW }
    dyn :=
      { hCur := zH, hPrev := zH, hMean := zH, hVar := zH, recUtil := zH,
        recAge := Array.replicate h 0 }
    wiring :=
      { inIdx := inIdx, slotUtil := zW, slotAge := Array.replicate nW 0,
        recResetCnt := Array.replicate h 0 } }

@[expose, noinline] def initCrossExtra (ops : CsluOps) (cfg : Config)
    (gtRng : Acorn.Rng.Xoshiro256) : CrossExtra × Acorn.Rng.Xoshiro256 :=
  let halfB := cfg.baseCfg.bankSize / 2
  let h := cfg.memUnits
  let obsDim := max 1 cfg.baseCfg.obsDim
  let pool1Idx := foldNat halfB (Array.mkEmpty halfB) fun acc pu =>
    acc.push ((pu * 5 + 3) % obsDim)
  let (gwMem, rng1) := foldNat (halfB * h) (Array.mkEmpty (halfB * h), gtRng) fun (arr, r) idx =>
    let i := idx % h
    if i % 2 == 1 then
      let (w, r1) := unifWeight ops defaultGwScale r
      (arr.push w, r1)
    else
      (arr.push .zero, r)
  ({ pool1ValIdx := pool1Idx
     gateWMem := gwMem
     crossBound := Array.replicate halfB false
     bankResetCnt := Array.replicate cfg.baseCfg.bankSize 0 }, rng1)

@[expose, noinline] def initMemReadout (ops : CsluOps) (cfg : Config) (actCount : Nat)
    (gtRng : Acorn.Rng.Xoshiro256) : MemReadout × Acorn.Rng.Xoshiro256 :=
  let h := cfg.memUnits
  let n := actCount * h
  let bMem0 := updateBeta32 cfg.baseCfg .linear (Portable.ln cfg.alphaInitMem) .zero
  let (wMem, rng1) := foldNat h (Array.replicate n Binary32.zero, gtRng) fun (arr, r) i =>
    if i % 2 == 0 then initBalancedCol ops arr h i actCount defaultWmScale r
    else (arr, r)
  let z := Array.replicate n Binary32.zero
  ({ wMem := wMem, betaMem := Array.replicate n bMem0, hMem := z, vMem := z }, rng1)

@[expose, noinline] def initPool1ValW (sp : Acorn.R2A2Cap.SparseParams) (cfg : Config) :
    Acorn.R2A2Cap.SparseParams :=
  let halfB := cfg.baseCfg.bankSize / 2
  let halfFan := cfg.baseCfg.fanIn / 2
  let vw := foldNat halfB sp.valW fun arr pu =>
    setB32 arr ((halfB + pu) * halfFan) Binary32.one
  { sp with valW := vw }

@[expose, noinline] def initPool1WNl (ops : CsluOps) (hd : Acorn.R2A2Cap.ReadoutParams)
    (cfg : Config) (actCount : Nat) (gtRng : Acorn.Rng.Xoshiro256) :
    Acorn.R2A2Cap.ReadoutParams × Acorn.Rng.Xoshiro256 :=
  let halfB := cfg.baseCfg.bankSize / 2
  let (wNl', rng1) := foldNat halfB (hd.wNl, gtRng) fun (arr, r) pu =>
    initBalancedCol ops arr cfg.baseCfg.bankSize (halfB + pu) actCount defaultWnlScale r
  ({ hd with wNl := wNl' }, rng1)

@[expose, noinline] def CsluState.initialWith (ops : CsluOps) (w : Acorn.Wire.WireInterface)
    (cfg : Config) (seed : UInt64) : CsluState w :=
  let actCount := w.iface.maxActions.word.toNat
  let actRng := Acorn.Rng.Xoshiro256.seed (seed ^^^ 0x9e3779b97f4a7c15)
  let gtSeed := seed ^^^ 0xbf58476d1ce4e5b9
  let baseSt := Acorn.R2A2Cap.AgentState.initialWith (r2a2OpsFor ops cfg) w cfg.baseCfg gtSeed
  let sp1 := initPool1ValW baseSt.sparse cfg
  let (cross, rng1) := initCrossExtra ops cfg baseSt.rng
  let (hd1, rng2) := initPool1WNl ops baseSt.head cfg actCount rng1
  let (memHd, _) := initMemReadout ops cfg actCount rng2
  { cfg := cfg
    baseSeed := seed
    actRng := actRng
    stepCount := 0
    gtAccrualP0 := .zero
    gtAccrualP1 := .zero
    sigmaR := .zero
    sparse := sp1
    cross := cross
    head := hd1
    memHead := memHd
    stats := baseSt.stats
    mem := initRecState cfg
    prop := initProposerState cfg.baseCfg.obsDim actCount
    prev := none }

@[expose] def CsluState.initial (w : Acorn.Wire.WireInterface) (cfg : Config)
    (seed : UInt64) : CsluState w :=
  CsluState.initialWith defaultCsluOps w cfg seed

theorem admitNonneg32_bits_lt (x : Binary32) :
    (admitNonneg32 x).bits < (0x7f800000 : UInt32) := by
  unfold admitNonneg32
  split
  · assumption
  · decide

theorem defaultCsluOps_fields :
    defaultCsluOps.admitWord = admitWord32 ∧
    defaultCsluOps.unitAct = unitAct32 ∧
    defaultCsluOps.csluStep = csluStep32 ∧
    defaultCsluOps.rtrlTrace = rtrlTrace32 ∧
    defaultCsluOps.slotScaleUpdate = slotScaleUpdate32 ∧
    defaultCsluOps.slotNormStep = slotNormStep32 ∧
    defaultCsluOps.clampParam = clampParam32 ∧
    defaultCsluOps.capScale = capScale32 ∧
    defaultCsluOps.selectTie = selectTieCslu32 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem setU32_size (arr : Array UInt32) (idx : Nat) (val : UInt32) :
    (setU32 arr idx val).size = arr.size := by
  unfold setU32
  split
  · exact Array.size_set _
  · rfl

theorem setBool_size (arr : Array Bool) (idx : Nat) (val : Bool) :
    (setBool arr idx val).size = arr.size := by
  unfold setBool
  split
  · exact Array.size_set _
  · rfl

theorem initBalancedCol_size (ops : CsluOps) (mat : Array Binary32)
    (stride col actCount : Nat) (scale : Binary32) (rng : Acorn.Rng.Xoshiro256) :
    (initBalancedCol ops mat stride col actCount scale rng).1.size = mat.size := by
  unfold initBalancedCol
  dsimp only
  have h1 : (foldNat actCount (mat, PortableTrig.zero64, rng) fun (arr, s, r) a =>
      let (v, r1) := unifWeight ops scale r
      (setB32 arr (a * stride + col) v, s.add (Conversion.widen v), r1)).1.size = mat.size := by
    unfold foldNat
    exact foldNatRec_preserves
      (fun t : Array Binary32 × Binary64 × Acorn.Rng.Xoshiro256 => t.1.size = mat.size)
      actCount 0 (mat, PortableTrig.zero64, rng) _ rfl
      (fun t a h => by dsimp only; exact (setB32_size _ _ _).trans h)
  unfold foldNat
  exact foldNatRec_preserves (fun arr : Array Binary32 => arr.size = mat.size) actCount 0 _ _ h1
    (fun arr a h => (setB32_size _ _ _).trans h)

theorem CsluState.initialWith_cfg (ops : CsluOps) (w : Acorn.Wire.WireInterface)
    (cfg : Config) (seed : UInt64) :
    (CsluState.initialWith ops w cfg seed).cfg = cfg := by rfl

theorem CsluState.initialWith_sizes (ops : CsluOps) (w : Acorn.Wire.WireInterface)
    (cfg : Config) (seed : UInt64) :
    let s0 := CsluState.initialWith ops w cfg seed
    s0.stepCount = 0 ∧
    s0.prev = none ∧
    s0.gtAccrualP0 = .zero ∧
    s0.gtAccrualP1 = .zero ∧
    s0.sigmaR = .zero ∧
    s0.mem.params.bg.size = cfg.memUnits ∧
    s0.mem.params.bv.size = cfg.memUnits ∧
    s0.mem.params.wg.size = cfg.memUnits * cfg.sparseFanIn ∧
    s0.mem.params.wv.size = cfg.memUnits * cfg.sparseFanIn ∧
    s0.mem.wiring.inIdx.size = cfg.memUnits * cfg.sparseFanIn ∧
    s0.head.wBias.size = w.iface.maxActions.word.toNat ∧
    s0.memHead.wMem.size = w.iface.maxActions.word.toNat * cfg.memUnits := by
  have hBg : (initRecState cfg).params.bg.size = cfg.memUnits := by
    unfold initRecState foldNat
    simpa using foldNatRec_size_push cfg.memUnits 0 (Array.mkEmpty cfg.memUnits)
      (fun acc u => acc.push (initBgForUnit u)) (fun _ _ => Array.size_push _)
  have hIdx : (initRecState cfg).wiring.inIdx.size = cfg.memUnits * cfg.sparseFanIn := by
    unfold initRecState foldNat
    simpa using foldNatRec_size_push (cfg.memUnits * cfg.sparseFanIn) 0
      (Array.mkEmpty (cfg.memUnits * cfg.sparseFanIn))
      (fun acc idx => acc.push (slotIndexAt cfg (idx / cfg.sparseFanIn) (idx % cfg.sparseFanIn)))
      (fun _ _ => Array.size_push _)
  have hWMem : (initMemReadout ops cfg w.iface.maxActions.word.toNat
      (initPool1WNl ops (Acorn.R2A2Cap.AgentState.initialWith (r2a2OpsFor ops cfg) w cfg.baseCfg
        (seed ^^^ 0xbf58476d1ce4e5b9)).head cfg w.iface.maxActions.word.toNat
        (initCrossExtra ops cfg (Acorn.R2A2Cap.AgentState.initialWith (r2a2OpsFor ops cfg) w
          cfg.baseCfg (seed ^^^ 0xbf58476d1ce4e5b9)).rng).2).2).1.wMem.size =
      w.iface.maxActions.word.toNat * cfg.memUnits := by
    unfold initMemReadout foldNat
    exact foldNatRec_preserves
      (fun t : Array Binary32 × Acorn.Rng.Xoshiro256 =>
        t.1.size = w.iface.maxActions.word.toNat * cfg.memUnits)
      cfg.memUnits 0 _ _ Array.size_replicate
      (fun t i h => by
        dsimp only
        split
        · exact (initBalancedCol_size ops t.1 cfg.memUnits i w.iface.maxActions.word.toNat
            defaultWmScale t.2).trans h
        · exact h)
  refine ⟨rfl, rfl, rfl, rfl, rfl, hBg, Array.size_replicate, Array.size_replicate,
    Array.size_replicate, hIdx, Array.size_replicate, hWMem⟩

private theorem foldNatRec_push_get? {α : Type} (f : Nat → α) (rem start : Nat) (acc : Array α)
    (hAcc : acc.size = start)
    (hPrev : ∀ j < start, acc[j]? = some (f j)) :
    (foldNatRec rem start acc fun a idx => a.push (f idx)).size = start + rem ∧
    ∀ j < start + rem, (foldNatRec rem start acc fun a idx => a.push (f idx))[j]? = some (f j) := by
  induction rem generalizing start acc with
  | zero => exact ⟨hAcc, hPrev⟩
  | succ rem ih =>
    unfold foldNatRec
    have hNext := ih (start + 1) (acc.push (f start)) (by rw [Array.size_push, hAcc]) fun j hj => by
      by_cases hLt : j < start
      · rw [Array.getElem?_push, ite_eq_right (by omega)]
        exact hPrev j hLt
      · have hEq : j = start := by omega
        subst hEq
        rw [← hAcc, Array.getElem?_push_size]
    have hAdd : start + 1 + rem = start + (rem + 1) := by omega
    rw [hAdd] at hNext
    exact hNext

theorem CsluState.initialWith_inIdx_get? (ops : CsluOps) (w : Acorn.Wire.WireInterface)
    (cfg : Config) (seed : UInt64) (u k : Nat)
    (hu : u < cfg.memUnits) (hk : k < cfg.sparseFanIn) :
    (CsluState.initialWith ops w cfg seed).mem.wiring.inIdx[u * cfg.sparseFanIn + k]? =
      some (slotIndexAt cfg u k) := by
  have hIdxLt : u * cfg.sparseFanIn + k < cfg.memUnits * cfg.sparseFanIn := by
    have hMul : (u + 1) * cfg.sparseFanIn ≤ cfg.memUnits * cfg.sparseFanIn :=
      Nat.mul_le_mul_right cfg.sparseFanIn (by omega)
    rw [Nat.add_mul, Nat.one_mul] at hMul
    omega
  have hPos : 0 < cfg.sparseFanIn := by omega
  have hDiv : (u * cfg.sparseFanIn + k) / cfg.sparseFanIn = u := by
    rw [Nat.mul_comm u cfg.sparseFanIn, Nat.mul_add_div hPos, Nat.div_eq_of_lt hk, Nat.add_zero]
  have hMod : (u * cfg.sparseFanIn + k) % cfg.sparseFanIn = k := by
    rw [Nat.mul_comm u cfg.sparseFanIn, Nat.mul_add_mod, Nat.mod_eq_of_lt hk]
  have hF := (foldNatRec_push_get?
    (fun idx => slotIndexAt cfg (idx / cfg.sparseFanIn) (idx % cfg.sparseFanIn))
    (cfg.memUnits * cfg.sparseFanIn) 0 (Array.mkEmpty (cfg.memUnits * cfg.sparseFanIn))
    rfl (fun _ h => absurd h (Nat.not_lt_zero _))).2 (u * cfg.sparseFanIn + k)
    (by simpa using hIdxLt)
  change (foldNatRec (cfg.memUnits * cfg.sparseFanIn) 0
    (Array.mkEmpty (cfg.memUnits * cfg.sparseFanIn))
    fun acc idx => acc.push (slotIndexAt cfg (idx / cfg.sparseFanIn) (idx % cfg.sparseFanIn)))[
      u * cfg.sparseFanIn + k]? = some (slotIndexAt cfg u k)
  rw [hF, hDiv, hMod]

end Acorn.Cslu
