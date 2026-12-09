module

public import AcornContracts.Admission
public import AcornContracts.Arithmetic
public import AcornContracts.Conversion
public import AcornContracts.Poly
public import AcornContracts.Portable
public import AcornContracts.PortableTrig
public import AcornContracts.Rng
public import AcornContracts.Wire.Session

public section

namespace Acorn.R2A2Cap

inductive Block where
  | linear
  | nonlinear
  | bias

inductive UnitKind where
  | bilinear
  | tanhGlu

structure GtQuery32 where
  age : Nat
  meanAlpha : Binary32
  medAlpha : Binary32
  rankUtil : Binary32
  medUtil : Binary32
  accrualReady : Bool

structure Config where
  tokenBuckets : Nat
  scalarBuckets : Nat
  obsDim : Nat
  bankSize : Nat
  fanIn : Nat
  actCount : Nat
  fanInIndices : List (List Nat)
  etaLin : Binary32
  etaNl : Binary32
  etaBias : Binary32
  etaSparse : Binary32
  betaMin : Binary32
  betaMaxLin : Binary32
  betaMaxNl : Binary32
  betaMaxBias : Binary32
  alphaInitLin : Binary32
  alphaInitNl : Binary32
  alphaInitBias : Binary32
  weightBound : Binary32
  maturity : Nat
  replaceRate : Binary32
  confFactor : Binary32
  tieWindow : Binary32
  utilDecay : Binary32
  oneMinusUtilDecay : Binary32
  metaStep : Binary32
  gamma : Binary32
  epsilon : Binary32
  workPerStep : Nat

@[expose] def Config.etaOf (cfg : Config) : Block → Binary32
  | .linear => cfg.etaLin
  | .nonlinear => cfg.etaNl
  | .bias => cfg.etaBias

@[expose] def Config.betaMaxOf (cfg : Config) : Block → Binary32
  | .linear => cfg.betaMaxLin
  | .nonlinear => cfg.betaMaxNl
  | .bias => cfg.betaMaxBias

@[expose] def Config.alphaInitOf (cfg : Config) : Block → Binary32
  | .linear => cfg.alphaInitLin
  | .nonlinear => cfg.alphaInitNl
  | .bias => cfg.alphaInitBias

@[expose] def fanInRow (obsDim fanIn unitIdx : Nat) : List Nat :=
  (List.range fanIn).map fun k => (unitIdx * 17 + k * 5) % obsDim

@[expose] def buildFanInIndices (obsDim bankSize fanIn : Nat) : List (List Nat) :=
  (List.range bankSize).map fun u => fanInRow obsDim fanIn u

@[expose] def defaultEtaLin : Binary32 := ⟨0x3e19999a⟩
@[expose] def defaultEtaNl : Binary32 := ⟨0x3e19999a⟩
@[expose] def defaultEtaBias : Binary32 := ⟨0x3da3d70a⟩
@[expose] def defaultEtaSparse : Binary32 := ⟨0x3e19999a⟩
@[expose] def defaultBetaMin : Binary32 := ⟨0xc1800000⟩
@[expose] def defaultAlphaInitLin : Binary32 := ⟨0x3b000000⟩
@[expose] def defaultAlphaInitNl : Binary32 := ⟨0x3b000000⟩
@[expose] def defaultAlphaInitBias : Binary32 := ⟨0x3d800000⟩
@[expose] def defaultWeightBound : Binary32 := ⟨0x44000000⟩
@[expose] def defaultReplaceRate : Binary32 := ⟨0x39000000⟩
@[expose] def defaultConfFactor : Binary32 := ⟨0x3f866666⟩
@[expose] def defaultTieWindow : Binary32 := ⟨0x358637bd⟩
@[expose] def defaultUtilDecay : Binary32 := ⟨0x3f7d70a4⟩
@[expose] def defaultOneMinusUtilDecay : Binary32 := ⟨0x3c23d70a⟩
@[expose] def defaultMetaStep : Binary32 := ⟨0x3a83126f⟩
@[expose] def defaultGamma : Binary32 := ⟨0x3f733333⟩
@[expose] def defaultEpsilon : Binary32 := ⟨0x3d4ccccd⟩

@[expose] def defaultUnitWork (maxTokens maxScalars actCount : Nat) : Nat :=
  1 + maxTokens + maxScalars + 64 * 16 + actCount * (64 + 64 + 1) * 4

@[expose] def Config.forWire (w : Acorn.Wire.WireInterface) : Config where
  tokenBuckets := 32
  scalarBuckets := 16
  obsDim := 64
  bankSize := 64
  fanIn := 16
  actCount := w.iface.maxActions.word.toNat
  fanInIndices := buildFanInIndices 64 64 16
  etaLin := defaultEtaLin
  etaNl := defaultEtaNl
  etaBias := defaultEtaBias
  etaSparse := defaultEtaSparse
  betaMin := defaultBetaMin
  betaMaxLin := Portable.ln defaultEtaLin
  betaMaxNl := Portable.ln defaultEtaNl
  betaMaxBias := Portable.ln defaultEtaBias
  alphaInitLin := defaultAlphaInitLin
  alphaInitNl := defaultAlphaInitNl
  alphaInitBias := defaultAlphaInitBias
  weightBound := defaultWeightBound
  maturity := 400
  replaceRate := defaultReplaceRate
  confFactor := defaultConfFactor
  tieWindow := defaultTieWindow
  utilDecay := defaultUtilDecay
  oneMinusUtilDecay := defaultOneMinusUtilDecay
  metaStep := defaultMetaStep
  gamma := defaultGamma
  epsilon := defaultEpsilon
  workPerStep := defaultUnitWork w.iface.maxTokens w.iface.maxScalars w.iface.maxActions.word.toNat

@[expose] def isFiniteBits32 (bits : UInt32) : Bool :=
  ((bits >>> 23) &&& 0xff) != 0xff

@[expose] def admitWord32 (bits : UInt32) : UInt32 :=
  if isFiniteBits32 bits then bits else 0

@[expose] def admit32 (x : Binary32) : Binary32 :=
  ⟨admitWord32 x.bits⟩

@[expose] def abs32 (x : Binary32) : Binary32 :=
  ⟨x.bits &&& 0x7fffffff⟩

@[expose] def clamp32 (lo hi x : Binary32) : Binary32 :=
  if x.isNaN then lo
  else if x.less lo then lo
  else if hi.less x then hi
  else x

@[expose] def clampNonneg32 (x : Binary32) : Binary32 :=
  let xf := admit32 x
  if xf.less .zero then .zero else xf

@[expose] def unitKindOf (u : Nat) : UnitKind :=
  if u % 2 == 0 then .bilinear else .tanhGlu

@[expose] def sparseUnit32 (k : UnitKind) (p q : Binary32) : Binary32 :=
  let pf := admit32 p
  let qf := admit32 q
  match k with
  | .bilinear => admit32 ((Portable.tanh pf).mul (Portable.tanh qf))
  | .tanhGlu => admit32 ((Portable.tanh pf).mul (Portable.sigmoid qf))

@[expose] def stepSize32 (β : Binary32) : Binary32 :=
  admit32 (Portable.exp (admit32 β))

@[expose] def updateBeta32 (cfg : Config) (b : Block) (β dβ : Binary32) : Binary32 :=
  clamp32 cfg.betaMin (cfg.betaMaxOf b) ((admit32 β).add (admit32 dβ))

@[expose] def perturbationUtil32 (σ ws : Binary32) : Binary32 :=
  admit32 ((clampNonneg32 σ).mul (clampNonneg32 ws))

@[expose] def gtEligible32 (cfg : Config) (q : GtQuery32) : Bool :=
  let ma := admit32 q.meanAlpha
  let medA := admit32 q.medAlpha
  let ru := admit32 q.rankUtil
  let medU := admit32 q.medUtil
  let confThresh := admit32 (cfg.confFactor.mul medA)
  q.accrualReady && decide (cfg.maturity ≤ q.age) &&
    !confThresh.less ma && !medU.less ru

@[expose] def biasTransfer32 (cfg : Config) (wb fm wu : Binary32) : Binary32 :=
  let raw := (admit32 wb).add ((admit32 fm).mul (admit32 wu))
  if raw.isNaN then .zero else clamp32 cfg.weightBound.negate cfg.weightBound raw

@[expose] def selectTie32 (cfg : Config) (q qMax : Binary32) : Bool :=
  if !isFiniteBits32 q.bits || !isFiniteBits32 qMax.bits then false
  else
    let rawDiff := qMax.sub q
    if !isFiniteBits32 rawDiff.bits then false
    else
      let lo := cfg.tieWindow.negate
      let hi := cfg.tieWindow
      !rawDiff.less lo && !hi.less rawDiff

structure R2A2CapOps where
  admitWord : UInt32 → UInt32
  sparseUnit : UnitKind → Binary32 → Binary32 → Binary32
  stepSize : Binary32 → Binary32
  updateBeta : Config → Block → Binary32 → Binary32 → Binary32
  perturbationUtil : Binary32 → Binary32 → Binary32
  gtEligible : Config → GtQuery32 → Bool
  biasTransfer : Config → Binary32 → Binary32 → Binary32 → Binary32
  selectTie : Config → Binary32 → Binary32 → Bool

@[noinline] private def admitBy (ops : R2A2CapOps) (x : Binary32) : Binary32 :=
  ⟨ops.admitWord x.bits⟩

@[noinline] private def clampNonnegBy (ops : R2A2CapOps) (x : Binary32) : Binary32 :=
  let xf := admitBy ops x
  if xf.less .zero then .zero else xf

@[noinline] private def sparseUnitBy (ops : R2A2CapOps) (k : UnitKind) (p q : Binary32) :
    Binary32 :=
  ops.sparseUnit k p q

@[noinline] private def stepSizeBy (ops : R2A2CapOps) (β : Binary32) : Binary32 :=
  ops.stepSize β

@[noinline] private def updateBetaBy (ops : R2A2CapOps) (cfg : Config) (b : Block)
    (β dβ : Binary32) : Binary32 :=
  ops.updateBeta cfg b β dβ

@[noinline] private def perturbationUtilBy (ops : R2A2CapOps) (σ ws : Binary32) : Binary32 :=
  ops.perturbationUtil σ ws

@[noinline] private def gtEligibleBy (ops : R2A2CapOps) (cfg : Config) (q : GtQuery32) : Bool :=
  ops.gtEligible cfg q

@[noinline] private def biasTransferBy (ops : R2A2CapOps) (cfg : Config)
    (wb fm wu : Binary32) : Binary32 :=
  ops.biasTransfer cfg wb fm wu

@[noinline] private def selectTieBy (ops : R2A2CapOps) (cfg : Config)
    (q qMax : Binary32) : Bool :=
  ops.selectTie cfg q qMax

private def foldNatRec {α : Type} : Nat → Nat → α → (α → Nat → α) → α
  | 0, _, acc, _ => acc
  | rem + 1, i, acc, f => foldNatRec rem (i + 1) (f acc i) f

@[noinline] private def foldNat {α : Type} (n : Nat) (init : α) (f : α → Nat → α) : α :=
  foldNatRec n 0 init f

private def getB32 (arr : Array Binary32) (idx : Nat) : Binary32 :=
  if h : idx < arr.size then arr[idx] else .zero

private def getNat (arr : Array Nat) (idx : Nat) : Nat :=
  if h : idx < arr.size then arr[idx] else 0

private def setB32 (arr : Array Binary32) (idx : Nat) (val : Binary32) : Array Binary32 :=
  if h : idx < arr.size then arr.set idx val h else arr

private def setNat (arr : Array Nat) (idx : Nat) (val : Nat) : Array Nat :=
  if h : idx < arr.size then arr.set idx val h else arr

private def getFanInIdx (cfg : Config) (u k : Nat) : Nat :=
  match cfg.fanInIndices[u]? with
  | some row =>
    match row[k]? with
    | some idx => idx
    | none => (u * 17 + k * 5) % (max 1 cfg.obsDim)
  | none => (u * 17 + k * 5) % (max 1 cfg.obsDim)

private def splitMix64 (x : UInt64) : UInt64 :=
  let z0 := x + 0x9e3779b97f4a7c15
  let z1 := (z0 ^^^ (z0 >>> 30)) * 0xbf58476d1ce4e5b9
  let z2 := (z1 ^^^ (z1 >>> 27)) * 0x94d049bb133111eb
  z2 ^^^ (z2 >>> 31)

private def tokenHash (word : Features.SensorWord) : UInt64 :=
  splitMix64 (word.channel ^^^ splitMix64 (word.value + 0x517cc1b727220a95))

private def tokenContribution64 (word : Features.SensorWord) : Binary64 :=
  let h := tokenHash word
  let signBit := (h &&& 1) <<< 63
  let levelBits := ((h >>> 1) &&& 0xff) <<< 44
  ⟨signBit ||| 0x3fe0000000000000 ||| levelBits⟩

private def narrowTanh64 (x : Binary64) : Binary32 :=
  (Bounded32.project Acorn.Poly.unitSigned (Conversion.narrow (PortableTrig.tanhWide64 x))).value

@[noinline] private def encodeObs {maxTokens maxScalars : Nat} (ops : R2A2CapOps) (cfg : Config)
    (obs : Acorn.Poly.StructuredObs maxTokens maxScalars) : Array Binary32 :=
  let tokBuckets := max 1 cfg.tokenBuckets
  let scalBuckets := max 1 cfg.scalarBuckets
  let tokAcc := obs.tokens.foldl (fun (acc : Array Binary64) word =>
    let b := (tokenHash word).toNat % tokBuckets
    if h : b < acc.size then
      acc.set b ((acc[b]'h).add (tokenContribution64 word)) h
    else acc) (Array.replicate tokBuckets PortableTrig.zero64)
  let initPair := (Array.replicate scalBuckets PortableTrig.zero64,
    Array.replicate scalBuckets PortableTrig.zero64)
  let scalPair := foldNat maxScalars initPair fun acc i =>
    if hI : i < maxScalars then
      let idx : Fin maxScalars := ⟨i, hI⟩
      if obs.scalarMask.get idx = true then
        let b := i % scalBuckets
        let vArr := if h : b < acc.1.size then
          acc.1.set b ((acc.1[b]'h).add (Conversion.widen (obs.scalars.get idx).value)) h
        else acc.1
        let mArr := if h : b < acc.2.size then
          acc.2.set b ((acc.2[b]'h).add PortableTrig.one64) h
        else acc.2
        (vArr, mArr)
      else acc
    else acc
  foldNat cfg.obsDim (Array.mkEmpty cfg.obsDim) fun out idx =>
    let raw64 :=
      if hTok : idx < tokAcc.size then tokAcc[idx]'hTok
      else if hVal : idx - tokAcc.size < scalPair.1.size then
        scalPair.1[idx - tokAcc.size]'hVal
      else
        let mIdx := idx - (tokAcc.size + scalPair.1.size)
        if hM : mIdx < scalPair.2.size then scalPair.2[mIdx]'hM else PortableTrig.zero64
    out.push (admitBy ops (narrowTanh64 raw64))

private def smallInitWeight (ops : R2A2CapOps) (rng : Acorn.Rng.Xoshiro256) :
    Binary32 × Acorn.Rng.Xoshiro256 :=
  let (u, nextRng) := rng.nextF64
  let centered := u.sub ⟨0x3fe0000000000000⟩
  let scaled := centered.mul ⟨0x3fe0000000000000⟩
  (admitBy ops (Conversion.narrow scaled), nextRng)

private def initRandomWeights (ops : R2A2CapOps) (count : Nat) (rng : Acorn.Rng.Xoshiro256) :
    Array Binary32 × Acorn.Rng.Xoshiro256 :=
  foldNat count (Array.mkEmpty count, rng) fun acc _ =>
    let (w, nextRng) := smallInitWeight ops acc.2
    (acc.1.push w, nextRng)

structure SparseParams where
  valW : Array Binary32
  valB : Array Binary32
  gateW : Array Binary32
  gateB : Array Binary32

structure ReadoutParams where
  wLin : Array Binary32
  betaLin : Array Binary32
  hLin : Array Binary32
  wNl : Array Binary32
  betaNl : Array Binary32
  hNl : Array Binary32
  wBias : Array Binary32
  betaBias : Array Binary32
  hBias : Array Binary32

structure UnitStats where
  fMean : Array Binary32
  fVar : Array Binary32
  rankUtil : Array Binary32
  unitAge : Array Nat

structure PrevRecord (actCount : Nat) where
  obs : Array Binary32
  feats : Array Binary32
  pPre : Array Binary32
  qPre : Array Binary32
  action : Fin actCount
  qVal : Binary32

structure AgentState (w : Acorn.Wire.WireInterface) where
  cfg : Config
  rng : Acorn.Rng.Xoshiro256
  stepCount : Nat
  gtAccrual : Binary32
  sparse : SparseParams
  head : ReadoutParams
  stats : UnitStats
  prev : Option (PrevRecord w.iface.maxActions.word.toNat)

abbrev WireState (w : Acorn.Wire.WireInterface) := AgentState w

structure R2A2CapKernel where
  ops : R2A2CapOps
  factory : Acorn.Wire.PolyWireFactory WireState

@[noinline] def defaultR2A2CapOps : R2A2CapOps where
  admitWord := admitWord32
  sparseUnit := sparseUnit32
  stepSize := stepSize32
  updateBeta := updateBeta32
  perturbationUtil := perturbationUtil32
  gtEligible := gtEligible32
  biasTransfer := biasTransfer32
  selectTie := selectTie32

def AgentState.initialWith (ops : R2A2CapOps) (w : Acorn.Wire.WireInterface) (cfg : Config)
    (seed : UInt64) : AgentState w :=
  let actCount := w.iface.maxActions.word.toNat
  let halfFan := cfg.fanIn / 2
  let sparseCount := cfg.bankSize * halfFan
  let rng0 := Acorn.Rng.Xoshiro256.seed seed
  let (valW, rng1) := initRandomWeights ops sparseCount rng0
  let (gateW, rng2) := initRandomWeights ops sparseCount rng1
  let bLin0 := updateBetaBy ops cfg .linear (Portable.ln cfg.alphaInitLin) .zero
  let bNl0 := updateBetaBy ops cfg .nonlinear (Portable.ln cfg.alphaInitNl) .zero
  let bBias0 := updateBetaBy ops cfg .bias (Portable.ln cfg.alphaInitBias) .zero
  { cfg := cfg
    rng := rng2
    stepCount := 0
    gtAccrual := .zero
    sparse :=
      { valW := valW
        valB := Array.replicate cfg.bankSize .zero
        gateW := gateW
        gateB := Array.replicate cfg.bankSize .zero }
    head :=
      { wLin := Array.replicate (actCount * cfg.obsDim) .zero
        betaLin := Array.replicate (actCount * cfg.obsDim) bLin0
        hLin := Array.replicate (actCount * cfg.obsDim) .zero
        wNl := Array.replicate (actCount * cfg.bankSize) .zero
        betaNl := Array.replicate (actCount * cfg.bankSize) bNl0
        hNl := Array.replicate (actCount * cfg.bankSize) .zero
        wBias := Array.replicate actCount .zero
        betaBias := Array.replicate actCount bBias0
        hBias := Array.replicate actCount .zero }
    stats :=
      { fMean := Array.replicate cfg.bankSize .zero
        fVar := Array.replicate cfg.bankSize .zero
        rankUtil := Array.replicate cfg.bankSize .zero
        unitAge := Array.replicate cfg.bankSize 0 }
    prev := none }

def AgentState.initial (w : Acorn.Wire.WireInterface) (cfg : Config)
    (seed : UInt64) : AgentState w :=
  AgentState.initialWith defaultR2A2CapOps w cfg seed

@[noinline] private def forwardBank {w : Acorn.Wire.WireInterface} (ops : R2A2CapOps)
    (state : AgentState w) (obs : Array Binary32) :
    Array Binary32 × Array Binary32 × Array Binary32 :=
  let cfg := state.cfg
  let sp := state.sparse
  let halfFan := cfg.fanIn / 2
  let init : Array Binary32 × Array Binary32 × Array Binary32 :=
    (Array.mkEmpty cfg.bankSize, Array.mkEmpty cfg.bankSize, Array.mkEmpty cfg.bankSize)
  foldNat cfg.bankSize init fun acc u =>
    let base := u * halfFan
    let pSum := foldNat halfFan (getB32 sp.valB u) fun s k =>
      let idx := getFanInIdx cfg u k
      admitBy ops (s.add ((getB32 sp.valW (base + k)).mul (getB32 obs idx)))
    let qSum := foldNat halfFan (getB32 sp.gateB u) fun s k =>
      let idx := getFanInIdx cfg u (halfFan + k)
      admitBy ops (s.add ((getB32 sp.gateW (base + k)).mul (getB32 obs idx)))
    let act := sparseUnitBy ops (unitKindOf u) pSum qSum
    (acc.1.push act, acc.2.1.push pSum, acc.2.2.push qSum)

@[noinline] private def evalQValues {w : Acorn.Wire.WireInterface} (ops : R2A2CapOps)
    (state : AgentState w) (obs feats : Array Binary32) : Array Binary32 :=
  let cfg := state.cfg
  let hd := state.head
  let actCount := w.iface.maxActions.word.toNat
  foldNat actCount (Array.mkEmpty actCount) fun out a =>
    let linBase := a * cfg.obsDim
    let nlBase := a * cfg.bankSize
    let q0 := getB32 hd.wBias a
    let q1 := foldNat cfg.obsDim q0 fun s i =>
      let wi := getB32 hd.wLin (linBase + i)
      if wi == .zero then s else admitBy ops (s.add (wi.mul (getB32 obs i)))
    let q2 := foldNat cfg.bankSize q1 fun s u =>
      let wu := getB32 hd.wNl (nlBase + u)
      if wu == .zero then s else admitBy ops (s.add (wu.mul (getB32 feats u)))
    out.push q2

private def pickFromArray {n : Nat} (items : Array (Fin n)) (fallback : Fin n)
    (rng : Acorn.Rng.Xoshiro256) : Fin n × Acorn.Rng.Xoshiro256 :=
  let (word, nextRng) := rng.next
  if h : 0 < items.size then
    let idx := word.toNat % items.size
    (items[idx]'(Nat.mod_lt _ h), nextRng)
  else
    (fallback, nextRng)

@[noinline] private def selectActionRaw {w : Acorn.Wire.WireInterface} (ops : R2A2CapOps)
    (cfg : Config) (qVals : Array Binary32) (mask : Acorn.Poly.ActionMask w.iface.maxActions)
    (rng : Acorn.Rng.Xoshiro256) : Fin w.iface.maxActions.word.toNat × Acorn.Rng.Xoshiro256 :=
  let n := w.iface.maxActions.word.toNat
  let firstLegal := mask.firstLegal
  let qMax := foldNat n (getB32 qVals firstLegal.val) fun best i =>
    if h : i < n then
      let a : Fin n := ⟨i, h⟩
      if mask.allowed[a] = true then
        let q := getB32 qVals i
        if best.less q then q else best
      else best
    else best
  let (tied, legals) := foldNat n (#[], #[]) fun (tAcc, lAcc) i =>
    if h : i < n then
      let a : Fin n := ⟨i, h⟩
      if mask.allowed[a] = true then
        let tAcc' := if selectTieBy ops cfg (getB32 qVals i) qMax then tAcc.push a else tAcc
        (tAcc', lAcc.push a)
      else (tAcc, lAcc)
    else (tAcc, lAcc)
  let (u, rng1) := rng.nextF64
  if u.less (Conversion.widen (admitBy ops cfg.epsilon)) then
    pickFromArray legals firstLegal rng1
  else
    pickFromArray tied firstLegal rng1

private def insertSorted32 (x : Binary32) : List Binary32 → List Binary32
  | [] => [x]
  | y :: ys => if x.less y then x :: y :: ys else y :: insertSorted32 x ys

private def sort32 : List Binary32 → List Binary32 → List Binary32
  | acc, [] => acc
  | acc, x :: xs => sort32 (insertSorted32 x acc) xs

private def median32 (ops : R2A2CapOps) (xs : List Binary32) : Binary32 :=
  let sorted := sort32 [] xs
  match sorted[sorted.length / 2]? with
  | some v => admitBy ops v
  | none => .zero

@[noinline] private def findGtVictim {w : Acorn.Wire.WireInterface} (ops : R2A2CapOps)
    (state : AgentState w) (accrualReady : Bool) : Option Nat :=
  let cfg := state.cfg
  let actCount := w.iface.maxActions.word.toNat
  let actCountF := Binary32.ofUInt64 (max 1 actCount).toUInt64
  let meanAlphas : Array Binary32 := foldNat cfg.bankSize (Array.mkEmpty cfg.bankSize) fun acc u =>
    let sumA := foldNat actCount .zero fun s a =>
      admitBy ops (s.add (stepSizeBy ops (getB32 state.head.betaNl (a * cfg.bankSize + u))))
    acc.push (admitBy ops (sumA.div actCountF))
  let medAlpha := median32 ops meanAlphas.toList
  let medUtil := median32 ops state.stats.rankUtil.toList
  let best? := foldNat cfg.bankSize (none : Option (Nat × Binary32)) fun best? u =>
    let ru := getB32 state.stats.rankUtil u
    let q : GtQuery32 :=
      { age := getNat state.stats.unitAge u
        meanAlpha := getB32 meanAlphas u
        medAlpha := medAlpha
        rankUtil := ru
        medUtil := medUtil
        accrualReady := accrualReady }
    if gtEligibleBy ops cfg q then
      match best? with
      | none => some (u, ru)
      | some (_, bestRu) => if ru.less bestRu then some (u, ru) else best?
    else best?
  best?.map Prod.fst

@[noinline] private def replaceGtHead (ops : R2A2CapOps) (cfg : Config) (actCount u : Nat)
    (fm : Binary32) (hd : ReadoutParams) : ReadoutParams :=
  let bNl0 := updateBetaBy ops cfg .nonlinear (Portable.ln cfg.alphaInitNl) .zero
  let (wBias', wNl', betaNl', hNl') := foldNat actCount (hd.wBias, hd.wNl, hd.betaNl, hd.hNl)
    fun (wb, wn, bn, hn) a =>
      let idx := a * cfg.bankSize + u
      let wbNew := biasTransferBy ops cfg (getB32 wb a) fm (getB32 wn idx)
      (setB32 wb a wbNew, setB32 wn idx .zero, setB32 bn idx bNl0, setB32 hn idx .zero)
  { hd with wBias := wBias', wNl := wNl', betaNl := betaNl', hNl := hNl' }

@[noinline] private def replaceGtSparse (ops : R2A2CapOps) (cfg : Config) (u : Nat)
    (sp : SparseParams) (rng : Acorn.Rng.Xoshiro256) : SparseParams × Acorn.Rng.Xoshiro256 :=
  let halfFan := cfg.fanIn / 2
  let base := u * halfFan
  let (valW', gateW', rng') := foldNat halfFan (sp.valW, sp.gateW, rng) fun (vw, gw, r) k =>
    let (wv, r1) := smallInitWeight ops r
    let (wg, r2) := smallInitWeight ops r1
    (setB32 vw (base + k) wv, setB32 gw (base + k) wg, r2)
  ({ valW := valW', valB := setB32 sp.valB u .zero,
     gateW := gateW', gateB := setB32 sp.gateB u .zero }, rng')

@[noinline] private def resetGtStats (u : Nat) (st : UnitStats) : UnitStats :=
  { fMean := setB32 st.fMean u .zero
    fVar := setB32 st.fVar u .zero
    rankUtil := setB32 st.rankUtil u .zero
    unitAge := setNat st.unitAge u 0 }

@[noinline] private def applyGtReplacement {w : Acorn.Wire.WireInterface} (ops : R2A2CapOps)
    (state : AgentState w) : AgentState w × Option Nat :=
  let cfg := state.cfg
  let gtAccrual1 :=
    if cfg.maturity ≤ state.stepCount then
      let stepAccrual := admitBy ops (cfg.replaceRate.mul (Binary32.ofUInt64 cfg.bankSize.toUInt64))
      clamp32 .zero Binary32.one ((admitBy ops state.gtAccrual).add stepAccrual)
    else
      admitBy ops state.gtAccrual
  if gtAccrual1.less Binary32.one then
    ({ state with gtAccrual := gtAccrual1 }, none)
  else
    match findGtVictim ops state true with
    | none => ({ state with gtAccrual := gtAccrual1 }, none)
    | some u =>
      let fm := getB32 state.stats.fMean u
      let hd' := replaceGtHead ops cfg w.iface.maxActions.word.toNat u fm state.head
      let (sp', rng') := replaceGtSparse ops cfg u state.sparse state.rng
      let st' := resetGtStats u state.stats
      let gtAccrual2 := clampNonnegBy ops (gtAccrual1.sub Binary32.one)
      let state' :=
        { state with
          rng := rng'
          gtAccrual := gtAccrual2
          sparse := sp'
          head := hd'
          stats := st' }
      (state', some u)

@[noinline] private def updateUtilities {w : Acorn.Wire.WireInterface} (ops : R2A2CapOps)
    (state : AgentState w) (feats : Array Binary32) : AgentState w :=
  let cfg := state.cfg
  let actCount := w.iface.maxActions.word.toNat
  let st := state.stats
  let (fMean', fVar', rankUtil', unitAge') :=
    foldNat cfg.bankSize (st.fMean, st.fVar, st.rankUtil, st.unitAge)
      fun (fmArr, fvArr, ruArr, ageArr) u =>
        let fu := admitBy ops (getB32 feats u)
        let oldM := getB32 fmArr u
        let diff := admitBy ops (fu.sub oldM)
        let newM := admitBy ops (oldM.add (cfg.oneMinusUtilDecay.mul diff))
        let diff2 := admitBy ops (fu.sub newM)
        let oldV := getB32 fvArr u
        let newV := clampNonnegBy ops
          ((cfg.utilDecay.mul oldV).add (cfg.oneMinusUtilDecay.mul (diff.mul diff2)))
        let sigma := admitBy ops (Portable.sqrt newV)
        let ws := foldNat actCount .zero fun s a =>
          admitBy ops (s.add (abs32 (getB32 state.head.wNl (a * cfg.bankSize + u))))
        let instUtil := perturbationUtilBy ops sigma ws
        let newRu := admitBy ops ((cfg.utilDecay.mul (getB32 ruArr u)).add
          (cfg.oneMinusUtilDecay.mul instUtil))
        (setB32 fmArr u newM, setB32 fvArr u newV, setB32 ruArr u newRu,
          setNat ageArr u (getNat ageArr u + 1))
  { state with
    stats := { fMean := fMean', fVar := fVar', rankUtil := rankUtil', unitAge := unitAge' } }

private structure HeadBetaUpdates where
  bBiasNew : Binary32
  effABias : Binary32
  betaLinPre : Array Binary32
  betaLinPost : Array Binary32
  scaleLin : Binary32
  betaNlPre : Array Binary32
  betaNlPost : Array Binary32
  scaleNl : Binary32

@[noinline] private def updateBlockBetas (ops : R2A2CapOps) (cfg : Config) (block : Block)
    (count base : Nat) (td : Binary32) (xs betas hs : Array Binary32) :
    Array Binary32 × Array Binary32 × Binary32 :=
  let (betas1, eff) := foldNat count (betas, .zero) fun (bArr, acc) i =>
    let idx := base + i
    let xi := getB32 xs i
    let dB := admitBy ops (((cfg.metaStep.mul td).mul xi).mul (getB32 hs idx))
    let bNew := updateBetaBy ops cfg block (getB32 bArr idx) dB
    let term := admitBy ops ((stepSizeBy ops bNew).mul (xi.mul xi))
    (setB32 bArr idx bNew, admitBy ops (acc.add term))
  let eta := cfg.etaOf block
  if eta.less eff then
    let scale := admitBy ops (eta.div eff)
    let dDecay := admitBy ops (Portable.ln scale)
    let betas2 := foldNat count betas1 fun bArr i =>
      let idx := base + i
      setB32 bArr idx (updateBetaBy ops cfg block (getB32 bArr idx) dDecay)
    (betas1, betas2, scale)
  else
    (betas1, betas1, Binary32.one)

@[noinline] private def updateHeadBetas {w : Acorn.Wire.WireInterface} (ops : R2A2CapOps)
    (state : AgentState w) (pr : PrevRecord w.iface.maxActions.word.toNat) (td : Binary32) :
    HeadBetaUpdates :=
  let cfg := state.cfg
  let hd := state.head
  let pa := pr.action.val
  let bBias0 := updateBetaBy ops cfg .bias (getB32 hd.betaBias pa)
    (admitBy ops ((cfg.metaStep.mul td).mul (getB32 hd.hBias pa)))
  let aBias0 := stepSizeBy ops bBias0
  let (bBiasNew, effABias) :=
    if cfg.etaBias.less aBias0 then
      let scaleBias := admitBy ops (cfg.etaBias.div aBias0)
      (updateBetaBy ops cfg .bias bBias0 (admitBy ops (Portable.ln scaleBias)),
        admitBy ops (aBias0.mul scaleBias))
    else
      (bBias0, aBias0)
  let (betaLinPre, betaLinPost, scaleLin) :=
    updateBlockBetas ops cfg .linear cfg.obsDim (pa * cfg.obsDim) td pr.obs hd.betaLin hd.hLin
  let (betaNlPre, betaNlPost, scaleNl) :=
    updateBlockBetas ops cfg .nonlinear cfg.bankSize (pa * cfg.bankSize) td pr.feats hd.betaNl hd.hNl
  { bBiasNew := bBiasNew
    effABias := effABias
    betaLinPre := betaLinPre
    betaLinPost := betaLinPost
    scaleLin := scaleLin
    betaNlPre := betaNlPre
    betaNlPost := betaNlPost
    scaleNl := scaleNl }

@[noinline] private def updateWeightSlice (ops : R2A2CapOps) (wLo wHi td scale : Binary32)
    (count base : Nat) (xs ws betas hs : Array Binary32) : Array Binary32 × Array Binary32 :=
  foldNat count (ws, hs) fun (wArr, hArr) i =>
    let idx := base + i
    let xi := getB32 xs i
    let ai := admitBy ops ((stepSizeBy ops (getB32 betas idx)).mul scale)
    let wNew := clamp32 wLo wHi ((getB32 wArr idx).add ((ai.mul td).mul xi))
    let decay := clampNonnegBy ops (Binary32.one.sub (ai.mul (xi.mul xi)))
    let hNew := clamp32 wLo wHi (((getB32 hArr idx).mul decay).add ((ai.mul td).mul xi))
    (setB32 wArr idx wNew, setB32 hArr idx hNew)

@[noinline] private def updateReadoutWeights {w : Acorn.Wire.WireInterface} (ops : R2A2CapOps)
    (state : AgentState w) (pr : PrevRecord w.iface.maxActions.word.toNat)
    (td : Binary32) (upd : HeadBetaUpdates) : ReadoutParams :=
  let cfg := state.cfg
  let hd := state.head
  let pa := pr.action.val
  let wLo := cfg.weightBound.negate
  let wHi := cfg.weightBound
  let wBiasNew := clamp32 wLo wHi ((getB32 hd.wBias pa).add (upd.effABias.mul td))
  let hBiasNew := clamp32 wLo wHi
    (((getB32 hd.hBias pa).mul (clampNonnegBy ops (Binary32.one.sub upd.effABias))).add
      (upd.effABias.mul td))
  let (wLin', hLin') :=
    updateWeightSlice ops wLo wHi td upd.scaleLin cfg.obsDim (pa * cfg.obsDim)
      pr.obs hd.wLin upd.betaLinPre hd.hLin
  let (wNl', hNl') :=
    updateWeightSlice ops wLo wHi td upd.scaleNl cfg.bankSize (pa * cfg.bankSize)
      pr.feats hd.wNl upd.betaNlPre hd.hNl
  { wLin := wLin'
    betaLin := upd.betaLinPost
    hLin := hLin'
    wNl := wNl'
    betaNl := upd.betaNlPost
    hNl := hNl'
    wBias := setB32 hd.wBias pa wBiasNew
    betaBias := setB32 hd.betaBias pa upd.bBiasNew
    hBias := setB32 hd.hBias pa hBiasNew }

@[noinline] private def sparseUnitSteps (ops : R2A2CapOps) (td wOut pPre qPre spLr : Binary32)
    (u : Nat) : Binary32 × Binary32 :=
  let tp := admitBy ops (Portable.tanh pPre)
  let dTp := admitBy ops (Binary32.one.sub (tp.mul tp))
  let (gP, gQ) := match unitKindOf u with
    | .bilinear =>
      let tq := admitBy ops (Portable.tanh qPre)
      let dTq := admitBy ops (Binary32.one.sub (tq.mul tq))
      (admitBy ops (((td.mul wOut).mul tq).mul dTp),
        admitBy ops (((td.mul wOut).mul tp).mul dTq))
    | .tanhGlu =>
      let sq := admitBy ops (Portable.sigmoid qPre)
      let dSq := admitBy ops (sq.mul (Binary32.one.sub sq))
      (admitBy ops (((td.mul wOut).mul sq).mul dTp),
        admitBy ops (((td.mul wOut).mul tp).mul dSq))
  (admitBy ops (spLr.mul gP), admitBy ops (spLr.mul gQ))

@[noinline] private def updateSparseBankWeights {w : Acorn.Wire.WireInterface} (ops : R2A2CapOps)
    (cfg : Config) (sp : SparseParams) (oldWNl : Array Binary32)
    (pr : PrevRecord w.iface.maxActions.word.toNat) (td : Binary32) : SparseParams :=
  let wLo := cfg.weightBound.negate
  let wHi := cfg.weightBound
  let nlBase := pr.action.val * cfg.bankSize
  let halfFan := cfg.fanIn / 2
  let spDiv := Binary32.ofUInt64 (max 1 cfg.fanIn).toUInt64
  let spLr := admitBy ops (cfg.etaSparse.div spDiv)
  let (valW', valB', gateW', gateB') := foldNat cfg.bankSize (sp.valW, sp.valB, sp.gateW, sp.gateB)
    fun (vw, vb, gw, gb) u =>
      let wOut := getB32 oldWNl (nlBase + u)
      let (stepP, stepQ) := sparseUnitSteps ops td wOut (getB32 pr.pPre u) (getB32 pr.qPre u) spLr u
      let base := u * halfFan
      let (vw1, gw1) := foldNat halfFan (vw, gw) fun (vAcc, gAcc) k =>
        let idxP := getFanInIdx cfg u k
        let idxQ := getFanInIdx cfg u (halfFan + k)
        let vNew := clamp32 wLo wHi
          ((getB32 vAcc (base + k)).add (stepP.mul (getB32 pr.obs idxP)))
        let gNew := clamp32 wLo wHi
          ((getB32 gAcc (base + k)).add (stepQ.mul (getB32 pr.obs idxQ)))
        (setB32 vAcc (base + k) vNew, setB32 gAcc (base + k) gNew)
      let vbNew := clamp32 wLo wHi ((getB32 vb u).add stepP)
      let gbNew := clamp32 wLo wHi ((getB32 gb u).add stepQ)
      (vw1, setB32 vb u vbNew, gw1, setB32 gb u gbNew)
  { valW := valW', valB := valB', gateW := gateW', gateB := gateB' }

@[noinline] private def learnFromPrev {w : Acorn.Wire.WireInterface} (ops : R2A2CapOps)
    (state : AgentState w) (pr : PrevRecord w.iface.maxActions.word.toNat)
    (rewardAdmitted qAction : Binary32) : AgentState w :=
  let cfg := state.cfg
  let tdRaw := rewardAdmitted.add ((cfg.gamma.mul qAction).sub pr.qVal)
  let td := if tdRaw.isNaN then .zero else clamp32 ⟨0xc3800000⟩ ⟨0x43800000⟩ tdRaw
  let oldWNl := state.head.wNl
  let upd := updateHeadBetas ops state pr td
  let hd' := updateReadoutWeights ops state pr td upd
  let sp' := updateSparseBankWeights ops cfg state.sparse oldWNl pr td
  { state with sparse := sp', head := hd' }

@[noinline] private def stepCoreUpdate (ops : R2A2CapOps) (w : Acorn.Wire.WireInterface)
    (state : AgentState w) (obs feats pPre qPre : Array Binary32)
    (action : Fin w.iface.maxActions.word.toNat) (qAct : Binary32)
    (rng1 : Acorn.Rng.Xoshiro256) (admittedReward : Binary32) :
    Fin w.iface.maxActions.word.toNat × AgentState w :=
  let state1 := { state with rng := rng1 }
  let state2 := match state1.prev with
    | none => state1
    | some pr => learnFromPrev ops state1 pr admittedReward qAct
  let state3 := updateUtilities ops state2 feats
  let (state4, replaced?) := applyGtReplacement ops { state3 with stepCount := state3.stepCount + 1 }
  let (featsPrev, pPrev, qPrev) := match replaced? with
    | none => (feats, pPre, qPre)
    | some u => (setB32 feats u .zero, setB32 pPre u .zero, setB32 qPre u .zero)
  let nextPrev : PrevRecord w.iface.maxActions.word.toNat :=
    { obs := obs, feats := featsPrev, pPre := pPrev, qPre := qPrev, action := action, qVal := qAct }
  (action, { state4 with prev := some nextPrev })

@[noinline] private def stepCore (ops : R2A2CapOps) (w : Acorn.Wire.WireInterface)
    (state : AgentState w)
    (rawObs : Acorn.Poly.StructuredObs w.iface.maxTokens w.iface.maxScalars)
    (available : Acorn.Poly.ActionMask w.iface.maxActions) (admittedReward : Binary32) :
    Fin w.iface.maxActions.word.toNat × AgentState w :=
  let obs := encodeObs ops state.cfg rawObs
  let (feats, pPre, qPre) := forwardBank ops state obs
  let qVals := evalQValues ops state obs feats
  let (rawAct, rng1) := selectActionRaw ops state.cfg qVals available state.rng
  let action := if available.allowed[rawAct] = true then rawAct
    else available.firstLegal
  let qAct := getB32 qVals action.val
  stepCoreUpdate ops w state obs feats pPre qPre action qAct rng1 admittedReward

@[expose] def r2a2CapMaxStateBytes (cfg : Config) : Nat :=
  256 + 4 * (cfg.bankSize * cfg.fanIn + 2 * cfg.bankSize +
    cfg.actCount * (3 * cfg.obsDim + 3 * cfg.bankSize + 3) + 5 * cfg.bankSize)

@[expose] def r2a2CapAgentId : Acorn.Wire.BoundedBytes Acorn.Wire.maxAgentIdBytes :=
  ⟨[97, 99, 111, 114, 110, 45, 114, 50, 97, 50, 99, 97, 112], by decide⟩

@[expose] def r2a2CapBuildId : Acorn.Wire.BoundedBytes Acorn.Wire.maxAgentIdBytes :=
  ⟨[114, 50, 97, 50, 99, 97, 112, 45, 118, 49], by decide⟩

@[expose] def r2a2CapEnvelope (w : Acorn.Wire.WireInterface) : Acorn.Wire.ResourceEnvelope :=
  let cfg := Config.forWire w
  ⟨(r2a2CapMaxStateBytes cfg).toUInt64, cfg.workPerStep.toUInt64⟩

@[noinline] def r2a2CapStepWith (ops : R2A2CapOps) (w : Acorn.Wire.WireInterface)
    (state : WireState w) (percept : Acorn.Poly.PolyPercept w.iface) :
    Acorn.Poly.PolyAction w.iface × WireState w :=
  let admittedReward := admitBy ops percept.reward
  let res := stepCore ops w state percept.obs percept.available admittedReward
  let act := if percept.available.allowed[res.1] = true then res.1 else percept.available.firstLegal
  (act, { res.2 with cfg := state.cfg })

@[noinline] def r2a2CapStep (w : Acorn.Wire.WireInterface) (state : WireState w)
    (percept : Acorn.Poly.PolyPercept w.iface) :
    Acorn.Poly.PolyAction w.iface × WireState w :=
  r2a2CapStepWith defaultR2A2CapOps w state percept

@[noinline] def r2a2CapWireInitWith (ops : R2A2CapOps) (w : Acorn.Wire.WireInterface)
    (seed : UInt64) : WireState w :=
  AgentState.initialWith ops w (Config.forWire w) seed

@[noinline] def r2a2CapWireInit (w : Acorn.Wire.WireInterface)
    (seed : UInt64) : WireState w :=
  r2a2CapWireInitWith defaultR2A2CapOps w seed

@[noinline] def r2a2CapWireStep (w : Acorn.Wire.WireInterface) (state : WireState w)
    (percept : Acorn.Poly.PolyPercept w.iface) :
    Acorn.Poly.PolyAction w.iface × WireState w :=
  r2a2CapStep w state percept

@[noinline] def mkR2A2CapFactory (ops : R2A2CapOps) : Acorn.Wire.PolyWireFactory WireState where
  agentId := r2a2CapAgentId
  buildId := r2a2CapBuildId
  envelope := r2a2CapEnvelope
  admitInterface _ := true
  init := r2a2CapWireInitWith ops
  step := r2a2CapStepWith ops

@[noinline] def r2a2CapWireFactory : Acorn.Wire.PolyWireFactory WireState :=
  mkR2A2CapFactory defaultR2A2CapOps

@[noinline] def r2a2CapKernel : R2A2CapKernel where
  ops := defaultR2A2CapOps
  factory := r2a2CapWireFactory

private theorem foldNatRec_const {α : Type} (n i : Nat) (init : α) (f : α → Nat → α)
    (hf : ∀ k, f init k = init) : foldNatRec n i init f = init := by
  induction n generalizing i with
  | zero => rfl
  | succ rem ih =>
    unfold foldNatRec
    rw [hf i]
    exact ih (i + 1)

private theorem foldNatRec_size_push {α : Type} (n i : Nat) (arr : Array α)
    (f : Array α → Nat → Array α) (hf : ∀ a k, (f a k).size = a.size + 1) :
    (foldNatRec n i arr f).size = arr.size + n := by
  induction n generalizing i arr with
  | zero => simp [foldNatRec]
  | succ rem ih =>
    unfold foldNatRec
    rw [ih (i + 1) (f arr i), hf arr i]
    omega

private theorem foldNatRec_push_const {α : Type} (n i : Nat) (arr : Array α) (v : α)
    (f : Array α → Nat → Array α) (hf : ∀ a k, f a k = a.push v) :
    ∀ idx, idx < arr.size + n →
      (∀ j, j < arr.size → arr[j]? = some v) →
      (foldNatRec n i arr f)[idx]? = some v := by
  induction n generalizing i arr with
  | zero =>
    intro idx hIdx hArr
    simpa [foldNatRec] using hArr idx hIdx
  | succ rem ih =>
    intro idx hIdx hArr
    unfold foldNatRec
    rw [hf arr i]
    refine ih (i + 1) (arr.push v) idx (by rw [Array.size_push]; omega) ?_
    intro j hj
    rw [Array.size_push] at hj
    by_cases hlt : j < arr.size
    · rw [Array.getElem?_push_lt hlt, ← Array.getElem?_eq_getElem hlt]
      exact hArr j hlt
    · have hjEq : j = arr.size := by omega
      subst hjEq
      simp

private theorem initRandomWeights_size (ops : R2A2CapOps) (count : Nat)
    (rng : Acorn.Rng.Xoshiro256) :
    (initRandomWeights ops count rng).1.size = count := by
  have hRec : ∀ n i (acc : Array Binary32 × Acorn.Rng.Xoshiro256),
      (foldNatRec n i acc (fun a _ =>
        let (w, nr) := smallInitWeight ops a.2; (a.1.push w, nr))).1.size =
        acc.1.size + n := by
    intro n
    induction n with
    | zero => intro _ _; simp [foldNatRec]
    | succ rem ih =>
      intro i acc
      unfold foldNatRec
      have hStep := ih (i + 1) (let (w, nr) := smallInitWeight ops acc.2; (acc.1.push w, nr))
      rw [hStep]
      simp [Array.size_push]
      omega
  unfold initRandomWeights foldNat
  have h := hRec count 0 (Array.mkEmpty count, rng)
  simpa using h

private theorem admitBy_default (x : Binary32) : admitBy defaultR2A2CapOps x = admit32 x := rfl
private theorem stepSizeBy_default (β : Binary32) : stepSizeBy defaultR2A2CapOps β = stepSize32 β :=
  rfl
private theorem updateBetaBy_default (cfg : Config) (b : Block) (β dβ : Binary32) :
    updateBetaBy defaultR2A2CapOps cfg b β dβ = updateBeta32 cfg b β dβ := rfl

private theorem encodeObs_size {maxTokens maxScalars : Nat} (ops : R2A2CapOps) (cfg : Config)
    (obs : Acorn.Poly.StructuredObs maxTokens maxScalars) :
    (encodeObs ops cfg obs).size = cfg.obsDim := by
  unfold encodeObs foldNat
  dsimp only
  rw [foldNatRec_size_push _ _ _ _ (fun _ _ => Array.size_push _)]
  simp

private theorem getB32_replicate_zero (n idx : Nat) :
    getB32 (Array.replicate n Binary32.zero) idx = .zero := by
  unfold getB32
  split
  · simp
  · rfl

private theorem getB32_replicate_val (n idx : Nat) (v : Binary32) (h : idx < n) :
    getB32 (Array.replicate n v) idx = v := by
  unfold getB32
  simp [h]

private theorem evalQValues_zero_weights {w : Acorn.Wire.WireInterface} (ops : R2A2CapOps)
    (state : AgentState w) (obs feats : Array Binary32)
    (hBias : ∀ a, getB32 state.head.wBias a = .zero)
    (hLin : ∀ i, getB32 state.head.wLin i = .zero)
    (hNl : ∀ i, getB32 state.head.wNl i = .zero) :
    ∀ idx, getB32 (evalQValues ops state obs feats) idx = .zero := by
  have hStep : ∀ a : Nat,
      (let linBase := a * state.cfg.obsDim
       let nlBase := a * state.cfg.bankSize
       let q0 := getB32 state.head.wBias a
       let q1 := foldNat state.cfg.obsDim q0 fun s i =>
         let wi := getB32 state.head.wLin (linBase + i)
         if wi == .zero then s else admitBy ops (s.add (wi.mul (getB32 obs i)))
       foldNat state.cfg.bankSize q1 fun s u =>
         let wu := getB32 state.head.wNl (nlBase + u)
         if wu == .zero then s else admitBy ops (s.add (wu.mul (getB32 feats u)))) = .zero := by
    intro a
    dsimp only
    rw [hBias a]
    have hq1 : foldNat state.cfg.obsDim Binary32.zero (fun s i =>
        let wi := getB32 state.head.wLin (a * state.cfg.obsDim + i)
        if wi == Binary32.zero then s else admitBy ops (s.add (wi.mul (getB32 obs i)))) =
        Binary32.zero := by
      unfold foldNat
      exact foldNatRec_const state.cfg.obsDim 0 Binary32.zero _
        (fun k => by rw [hLin]; simp)
    rw [hq1]
    unfold foldNat
    exact foldNatRec_const state.cfg.bankSize 0 Binary32.zero _
      (fun k => by rw [hNl]; simp)
  intro idx
  unfold evalQValues foldNat
  let actCount := w.iface.maxActions.word.toNat
  let body : Array Binary32 → Nat → Array Binary32 := fun out a =>
    let linBase := a * state.cfg.obsDim
    let nlBase := a * state.cfg.bankSize
    let q0 := getB32 state.head.wBias a
    let q1 := foldNat state.cfg.obsDim q0 fun s i =>
      let wi := getB32 state.head.wLin (linBase + i)
      if wi == .zero then s else admitBy ops (s.add (wi.mul (getB32 obs i)))
    let q2 := foldNat state.cfg.bankSize q1 fun s u =>
      let wu := getB32 state.head.wNl (nlBase + u)
      if wu == .zero then s else admitBy ops (s.add (wu.mul (getB32 feats u)))
    out.push q2
  have hBodyEq : ∀ out a, body out a = out.push .zero := by
    intro out a
    dsimp only [body]
    rw [hStep a]
  have hSz : (foldNatRec actCount 0 (Array.mkEmpty actCount) body).size = actCount := by
    have h := foldNatRec_size_push actCount 0 (Array.mkEmpty actCount) body
      (fun a k => by rw [hBodyEq, Array.size_push])
    simpa using h
  change getB32 (foldNatRec actCount 0 (Array.mkEmpty actCount) body) idx = .zero
  unfold getB32
  split
  · rename_i hlt
    have hEmpty : (@Array.mkEmpty Binary32 actCount).size = 0 := rfl
    have hlt' : idx < (@Array.mkEmpty Binary32 actCount).size + actCount := by
      rw [hEmpty, Nat.zero_add, ← hSz]
      exact hlt
    have hOpt := foldNatRec_push_const actCount 0 (Array.mkEmpty actCount) .zero body hBodyEq idx hlt'
      (fun j hj => by simp at hj)
    have hGet : (foldNatRec actCount 0 (Array.mkEmpty actCount) body)[idx]? =
        some ((foldNatRec actCount 0 (Array.mkEmpty actCount) body)[idx]'hlt) :=
      Array.getElem?_eq_getElem hlt
    rw [hGet] at hOpt
    exact Option.some.inj hOpt
  · rfl

private theorem updateUtilities_head {w : Acorn.Wire.WireInterface} (ops : R2A2CapOps)
    (state : AgentState w) (feats : Array Binary32) :
    (updateUtilities ops state feats).head = state.head := rfl

private theorem updateUtilities_cfg {w : Acorn.Wire.WireInterface} (ops : R2A2CapOps)
    (state : AgentState w) (feats : Array Binary32) :
    (updateUtilities ops state feats).cfg = state.cfg := rfl

private theorem updateUtilities_stepCount {w : Acorn.Wire.WireInterface} (ops : R2A2CapOps)
    (state : AgentState w) (feats : Array Binary32) :
    (updateUtilities ops state feats).stepCount = state.stepCount := rfl

private theorem updateUtilities_gtAccrual {w : Acorn.Wire.WireInterface} (ops : R2A2CapOps)
    (state : AgentState w) (feats : Array Binary32) :
    (updateUtilities ops state feats).gtAccrual = state.gtAccrual := rfl

private theorem learnFromPrev_cfg {w : Acorn.Wire.WireInterface} (ops : R2A2CapOps)
    (state : AgentState w) (pr : PrevRecord w.iface.maxActions.word.toNat) (rew qAct : Binary32) :
    (learnFromPrev ops state pr rew qAct).cfg = state.cfg := rfl

private theorem learnFromPrev_stepCount {w : Acorn.Wire.WireInterface} (ops : R2A2CapOps)
    (state : AgentState w) (pr : PrevRecord w.iface.maxActions.word.toNat) (rew qAct : Binary32) :
    (learnFromPrev ops state pr rew qAct).stepCount = state.stepCount := rfl

private theorem learnFromPrev_gtAccrual {w : Acorn.Wire.WireInterface} (ops : R2A2CapOps)
    (state : AgentState w) (pr : PrevRecord w.iface.maxActions.word.toNat) (rew qAct : Binary32) :
    (learnFromPrev ops state pr rew qAct).gtAccrual = state.gtAccrual := rfl

@[expose] def biasStepFormula (betaMin betaMaxBias etaBias metaStep gamma weightBound
    bInit hInit wInit rew qAct qPrev : Binary32) : Binary32 :=
  let tdRaw := rew.add ((gamma.mul qAct).sub qPrev)
  let td := if tdRaw.isNaN then .zero else clamp32 ⟨0xc3800000⟩ ⟨0x43800000⟩ tdRaw
  let bBias0 := clamp32 betaMin betaMaxBias
    ((admit32 bInit).add (admit32 (admit32 ((metaStep.mul td).mul hInit))))
  let aBias0 := stepSize32 bBias0
  let effABias :=
    if etaBias.less aBias0 then
      admit32 (aBias0.mul (admit32 (etaBias.div aBias0)))
    else aBias0
  clamp32 weightBound.negate weightBound (wInit.add (effABias.mul td))

private theorem learnFromPrev_head_wBias {w : Acorn.Wire.WireInterface} (state : AgentState w)
    (pr : PrevRecord w.iface.maxActions.word.toNat) (rew qAct : Binary32) :
    (learnFromPrev defaultR2A2CapOps state pr rew qAct).head.wBias =
      setB32 state.head.wBias pr.action.val
        (biasStepFormula state.cfg.betaMin (state.cfg.betaMaxOf .bias) state.cfg.etaBias
          state.cfg.metaStep state.cfg.gamma state.cfg.weightBound
          (getB32 state.head.betaBias pr.action.val)
          (getB32 state.head.hBias pr.action.val)
          (getB32 state.head.wBias pr.action.val) rew qAct pr.qVal) := by
  unfold learnFromPrev updateReadoutWeights updateHeadBetas biasStepFormula
  dsimp only
  simp only [admitBy_default, stepSizeBy_default, updateBetaBy_default, updateBeta32]
  split <;> split <;> rfl

private theorem applyGtReplacement_stepCount {w : Acorn.Wire.WireInterface} (ops : R2A2CapOps)
    (state : AgentState w) :
    (applyGtReplacement ops state).1.stepCount = state.stepCount := by
  unfold applyGtReplacement
  dsimp only
  generalize (if state.cfg.maturity ≤ state.stepCount then
      clamp32 .zero Binary32.one ((admitBy ops state.gtAccrual).add
        (admitBy ops (state.cfg.replaceRate.mul (Binary32.ofUInt64 state.cfg.bankSize.toUInt64))))
    else admitBy ops state.gtAccrual) = gtA
  cases h1 : gtA.less Binary32.one with
  | true => simp
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases findGtVictim ops state true with
    | none => rfl
    | some u => rfl

private theorem applyGtReplacement_early {w : Acorn.Wire.WireInterface} (state : AgentState w)
    (hLt : state.stepCount < state.cfg.maturity) (hAcc : state.gtAccrual = .zero) :
    applyGtReplacement defaultR2A2CapOps state = ({ state with gtAccrual := .zero }, none) := by
  unfold applyGtReplacement admitBy defaultR2A2CapOps
  have hNotLe : ¬ state.cfg.maturity ≤ state.stepCount := Nat.not_le_of_lt hLt
  have hAdmitZero : (⟨admitWord32 Binary32.zero.bits⟩ : Binary32) = .zero := by decide
  have hZeroLess : Binary32.zero.less Binary32.one = true := by decide
  simp [hNotLe, hAcc, hAdmitZero, hZeroLess]

@[expose] def twoStepBiasNewConst : Binary32 :=
  biasStepFormula defaultBetaMin (Portable.ln defaultEtaBias) defaultEtaBias defaultMetaStep
    defaultGamma defaultWeightBound
    (clamp32 defaultBetaMin (Portable.ln defaultEtaBias)
      ((admit32 (Portable.ln defaultAlphaInitBias)).add (admit32 .zero)))
    .zero .zero Binary32.one .zero .zero

theorem AgentState.initial_cfg (w : Acorn.Wire.WireInterface) (cfg : Config) (seed : UInt64) :
    (AgentState.initial w cfg seed).cfg = cfg := by rfl

theorem AgentState.initial_sizes (w : Acorn.Wire.WireInterface) (cfg : Config) (seed : UInt64) :
    let s0 := AgentState.initial w cfg seed
    s0.stepCount = 0 ∧
    s0.prev = none ∧
    s0.gtAccrual = .zero ∧
    s0.sparse.valW.size = cfg.bankSize * (cfg.fanIn / 2) ∧
    s0.sparse.gateW.size = cfg.bankSize * (cfg.fanIn / 2) ∧
    s0.head.wLin.size = w.iface.maxActions.word.toNat * cfg.obsDim ∧
    s0.head.wNl.size = w.iface.maxActions.word.toNat * cfg.bankSize ∧
    s0.head.wBias.size = w.iface.maxActions.word.toNat ∧
    s0.stats.rankUtil.size = cfg.bankSize ∧
    s0.stats.unitAge.size = cfg.bankSize := by
  refine ⟨rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact initRandomWeights_size defaultR2A2CapOps _ _
  · exact initRandomWeights_size defaultR2A2CapOps _ _
  · exact Array.size_replicate
  · exact Array.size_replicate
  · exact Array.size_replicate
  · exact Array.size_replicate
  · exact Array.size_replicate

theorem mkR2A2CapFactory_init_cfg (ops : R2A2CapOps) (w : Acorn.Wire.WireInterface)
    (seed : UInt64) :
    ((mkR2A2CapFactory ops).init w seed).cfg = Config.forWire w := by rfl

theorem r2a2CapWireFactory_eq_mk :
    r2a2CapWireFactory = mkR2A2CapFactory defaultR2A2CapOps := by rfl

theorem r2a2CapWireInit_eq (w : Acorn.Wire.WireInterface) (seed : UInt64) :
    r2a2CapWireInit w seed = AgentState.initial w (Config.forWire w) seed := by rfl

theorem r2a2CapKernel_fields :
    r2a2CapKernel.factory = mkR2A2CapFactory r2a2CapKernel.ops ∧
    r2a2CapKernel.factory = r2a2CapWireFactory ∧
    r2a2CapKernel.ops = defaultR2A2CapOps ∧
    r2a2CapKernel.ops.admitWord = admitWord32 ∧
    r2a2CapKernel.ops.sparseUnit = sparseUnit32 ∧
    r2a2CapKernel.ops.stepSize = stepSize32 ∧
    r2a2CapKernel.ops.updateBeta = updateBeta32 ∧
    r2a2CapKernel.ops.perturbationUtil = perturbationUtil32 ∧
    r2a2CapKernel.ops.gtEligible = gtEligible32 ∧
    r2a2CapKernel.ops.biasTransfer = biasTransfer32 ∧
    r2a2CapKernel.ops.selectTie = selectTie32 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem r2a2CapWireFactory_agentId_eq :
    r2a2CapWireFactory.agentId = r2a2CapAgentId := by rfl

theorem r2a2CapWireFactory_buildId_eq :
    r2a2CapWireFactory.buildId = r2a2CapBuildId := by rfl

theorem r2a2CapWireFactory_init_eq (w : Acorn.Wire.WireInterface) (seed : UInt64) :
    r2a2CapWireFactory.init w seed = AgentState.initial w (Config.forWire w) seed := by rfl

theorem r2a2CapWireFactory_init_cfg (w : Acorn.Wire.WireInterface) (seed : UInt64) :
    (r2a2CapWireFactory.init w seed).cfg = Config.forWire w := by rfl

theorem r2a2CapWireFactory_step_eq (w : Acorn.Wire.WireInterface) (state : WireState w)
    (percept : Acorn.Poly.PolyPercept w.iface) :
    r2a2CapWireFactory.step w state percept = r2a2CapStep w state percept := by rfl

theorem r2a2CapWireFactory_envelope_eq (w : Acorn.Wire.WireInterface) :
    r2a2CapWireFactory.envelope w = r2a2CapEnvelope w := by rfl

theorem r2a2CapWireFactory_admitInterface_eq (w : Acorn.Wire.WireInterface) :
    r2a2CapWireFactory.admitInterface w = true := by rfl

theorem r2a2CapStep_cfg_eq (w : Acorn.Wire.WireInterface) (state : WireState w)
    (percept : Acorn.Poly.PolyPercept w.iface) :
    (r2a2CapStep w state percept).2.cfg = state.cfg := by rfl

theorem r2a2CapStep_stepCount (w : Acorn.Wire.WireInterface) (state : WireState w)
    (percept : Acorn.Poly.PolyPercept w.iface) :
    (r2a2CapStep w state percept).2.stepCount = state.stepCount + 1 := by
  have hUpd : ∀ obs feats pPre qPre act qAct rng1 rew,
      (stepCoreUpdate defaultR2A2CapOps w state obs feats pPre qPre act qAct rng1 rew).2.stepCount =
        state.stepCount + 1 := by
    intro obs feats pPre qPre act qAct rng1 rew
    unfold stepCoreUpdate
    dsimp only
    rw [applyGtReplacement_stepCount]
    dsimp only
    rw [updateUtilities_stepCount]
    cases state.prev with
    | none => rfl
    | some pr => exact congrArg (· + 1) (learnFromPrev_stepCount defaultR2A2CapOps _ pr _ _)
  unfold r2a2CapStep r2a2CapStepWith stepCore
  dsimp only
  exact hUpd _ _ _ _ _ _ _ _

theorem r2a2CapStep_prev_isSome (w : Acorn.Wire.WireInterface) (state : WireState w)
    (percept : Acorn.Poly.PolyPercept w.iface) :
    (r2a2CapStep w state percept).2.prev.isSome = true := by rfl

theorem r2a2CapStep_prev_obs_size (w : Acorn.Wire.WireInterface) (state : WireState w)
    (percept : Acorn.Poly.PolyPercept w.iface) :
    (r2a2CapStep w state percept).2.prev.map (·.obs.size) = some state.cfg.obsDim := by
  unfold r2a2CapStep r2a2CapStepWith stepCore stepCoreUpdate
  dsimp only
  exact congrArg some (encodeObs_size defaultR2A2CapOps state.cfg percept.obs)

theorem r2a2CapStep_nonfinite_reward_eq (w : Acorn.Wire.WireInterface) (state : WireState w)
    (percept : Acorn.Poly.PolyPercept w.iface)
    (hNonFin : isFiniteBits32 percept.reward.bits = false) :
    r2a2CapStep w state percept = r2a2CapStep w state { percept with reward := .zero } := by
  unfold r2a2CapStep r2a2CapStepWith admitBy defaultR2A2CapOps
  have hAdmitZero : (⟨admitWord32 Binary32.zero.bits⟩ : Binary32) = .zero := by decide
  have hAdmit : (⟨admitWord32 percept.reward.bits⟩ : Binary32) = .zero := by
    unfold admitWord32
    rw [hNonFin]
    rfl
  dsimp only
  rw [hAdmit, hAdmitZero]
  rfl

theorem r2a2CapStep_legal (w : Acorn.Wire.WireInterface) (state : WireState w)
    (percept : Acorn.Poly.PolyPercept w.iface) :
    Acorn.Poly.PolyAction.Legal percept.available (r2a2CapStep w state percept).1 := by
  unfold Acorn.Poly.PolyAction.Legal r2a2CapStep r2a2CapStepWith
  dsimp only
  split
  · assumption
  · exact percept.available.firstLegal_allowed

theorem r2a2CapWireFactory_legal (w : Acorn.Wire.WireInterface) (state : WireState w)
    (percept : Acorn.Poly.PolyPercept w.iface) :
    Acorn.Poly.PolyAction.Legal percept.available (r2a2CapWireFactory.step w state percept).1 := by
  rw [r2a2CapWireFactory_step_eq]
  exact r2a2CapStep_legal w state percept

private theorem stepCoreUpdate_none_early {w : Acorn.Wire.WireInterface} (state : AgentState w)
    (obs feats pPre qPre : Array Binary32) (act : Fin w.iface.maxActions.word.toNat)
    (qAct : Binary32) (rng1 : Acorn.Rng.Xoshiro256) (rew : Binary32)
    (hPrev : state.prev = none) (hLt : state.stepCount + 1 < state.cfg.maturity)
    (hAcc : state.gtAccrual = .zero) :
    let out := (stepCoreUpdate defaultR2A2CapOps w state obs feats pPre qPre act qAct rng1 rew).2
    out.head = state.head ∧ out.cfg = state.cfg ∧ out.stepCount = state.stepCount + 1 ∧
      out.gtAccrual = .zero ∧ ∃ pr1, out.prev = some pr1 ∧ pr1.qVal = qAct := by
  unfold stepCoreUpdate
  dsimp only
  cases hP : state.prev with
  | some _ => cases hPrev.symm.trans hP
  | none =>
    dsimp only
    let st1 : AgentState w :=
      { cfg := state.cfg, rng := rng1, stepCount := state.stepCount, gtAccrual := state.gtAccrual,
        sparse := state.sparse, head := state.head, stats := state.stats, prev := none }
    have hStepLt : (updateUtilities defaultR2A2CapOps st1 feats).stepCount + 1 <
        (updateUtilities defaultR2A2CapOps st1 feats).cfg.maturity := by
      rw [updateUtilities_stepCount, updateUtilities_cfg]
      exact hLt
    have hAcc0 : (updateUtilities defaultR2A2CapOps st1 feats).gtAccrual = .zero := by
      rw [updateUtilities_gtAccrual]
      exact hAcc
    have hEarly := applyGtReplacement_early
      { cfg := (updateUtilities defaultR2A2CapOps st1 feats).cfg
        rng := (updateUtilities defaultR2A2CapOps st1 feats).rng
        stepCount := (updateUtilities defaultR2A2CapOps st1 feats).stepCount + 1
        gtAccrual := (updateUtilities defaultR2A2CapOps st1 feats).gtAccrual
        sparse := (updateUtilities defaultR2A2CapOps st1 feats).sparse
        head := (updateUtilities defaultR2A2CapOps st1 feats).head
        stats := (updateUtilities defaultR2A2CapOps st1 feats).stats
        prev := (updateUtilities defaultR2A2CapOps st1 feats).prev }
      hStepLt hAcc0
    rw [hEarly]
    dsimp only
    exact ⟨updateUtilities_head defaultR2A2CapOps st1 feats,
      updateUtilities_cfg defaultR2A2CapOps st1 feats,
      congrArg (· + 1) (updateUtilities_stepCount defaultR2A2CapOps st1 feats), rfl, _, rfl, rfl⟩

private theorem stepCoreUpdate_some_early_wBias {w : Acorn.Wire.WireInterface} (state : AgentState w)
    (obs feats pPre qPre : Array Binary32) (act : Fin w.iface.maxActions.word.toNat)
    (qAct : Binary32) (rng1 : Acorn.Rng.Xoshiro256) (rew : Binary32)
    (pr : PrevRecord w.iface.maxActions.word.toNat)
    (hPrev : state.prev = some pr) (hLt : state.stepCount + 1 < state.cfg.maturity)
    (hAcc : state.gtAccrual = .zero) :
    (stepCoreUpdate defaultR2A2CapOps w state obs feats pPre qPre act qAct rng1 rew).2.head.wBias =
      (learnFromPrev defaultR2A2CapOps state pr rew qAct).head.wBias := by
  unfold stepCoreUpdate
  dsimp only
  let st1 : AgentState w := { state with rng := rng1 }
  have h1 : st1.prev = some pr := hPrev
  change (let state2 := match st1.prev with
            | none => st1
            | some pr0 => learnFromPrev defaultR2A2CapOps st1 pr0 rew qAct
          let state3 := updateUtilities defaultR2A2CapOps state2 feats
          let r4 := applyGtReplacement defaultR2A2CapOps
            { state3 with stepCount := state3.stepCount + 1 }
          r4.1.head.wBias) = (learnFromPrev defaultR2A2CapOps state pr rew qAct).head.wBias
  rw [h1]
  dsimp only
  let st2 := learnFromPrev defaultR2A2CapOps st1 pr rew qAct
  let st3 := updateUtilities defaultR2A2CapOps st2 feats
  have hStepLt : st3.stepCount + 1 < st3.cfg.maturity := by
    dsimp only [st3, st2]
    rw [updateUtilities_stepCount, updateUtilities_cfg, learnFromPrev_stepCount, learnFromPrev_cfg]
    exact hLt
  have hAcc0 : st3.gtAccrual = .zero := by
    dsimp only [st3, st2]
    rw [updateUtilities_gtAccrual, learnFromPrev_gtAccrual]
    exact hAcc
  rw [applyGtReplacement_early { st3 with stepCount := st3.stepCount + 1 } hStepLt hAcc0]
  dsimp only [st3, st2]
  rw [updateUtilities_head, learnFromPrev_head_wBias, learnFromPrev_head_wBias]

private theorem r2a2CapStep_none_early {w : Acorn.Wire.WireInterface} (state : AgentState w)
    (percept : Acorn.Poly.PolyPercept w.iface)
    (hPrev : state.prev = none) (hLt : state.stepCount + 1 < state.cfg.maturity)
    (hAcc : state.gtAccrual = .zero)
    (hQ : ∀ obs feats idx, getB32 (evalQValues defaultR2A2CapOps state obs feats) idx = .zero) :
    let out := (r2a2CapStep w state percept).2
    out.head = state.head ∧ out.cfg = state.cfg ∧ out.stepCount = state.stepCount + 1 ∧
      out.gtAccrual = .zero ∧ ∃ pr1, out.prev = some pr1 ∧ pr1.qVal = .zero := by
  have hGen : ∀ obs feats pPre qPre act qAct rng1 rew,
      qAct = .zero →
      let out :=
        { (stepCoreUpdate defaultR2A2CapOps w state obs feats pPre qPre act qAct rng1 rew).2 with
          cfg := state.cfg }
      out.head = state.head ∧ out.cfg = state.cfg ∧ out.stepCount = state.stepCount + 1 ∧
        out.gtAccrual = .zero ∧ ∃ pr1, out.prev = some pr1 ∧ pr1.qVal = .zero := by
    intro obs feats pPre qPre act qAct rng1 rew hq
    rcases stepCoreUpdate_none_early state obs feats pPre qPre act qAct rng1 rew hPrev hLt hAcc with
      ⟨hH, _, hSt, hA, pr1, hPr, hQVal⟩
    exact ⟨hH, rfl, hSt, hA, pr1, hPr, hQVal.trans hq⟩
  unfold r2a2CapStep r2a2CapStepWith stepCore
  dsimp only
  exact hGen _ _ _ _ _ _ _ _ (hQ _ _ _)

private theorem r2a2CapStep_some_early_wBias {w : Acorn.Wire.WireInterface} (state : AgentState w)
    (percept : Acorn.Poly.PolyPercept w.iface)
    (pr : PrevRecord w.iface.maxActions.word.toNat)
    (hPrev : state.prev = some pr) (hLt : state.stepCount + 1 < state.cfg.maturity)
    (hAcc : state.gtAccrual = .zero)
    (hQ : ∀ obs feats idx, getB32 (evalQValues defaultR2A2CapOps state obs feats) idx = .zero) :
    (r2a2CapStep w state percept).2.head.wBias =
      (learnFromPrev defaultR2A2CapOps state pr (admit32 percept.reward) .zero).head.wBias := by
  have hGen : ∀ obs feats pPre qPre act qAct rng1,
      qAct = .zero →
      (stepCoreUpdate defaultR2A2CapOps w state obs feats pPre qPre act qAct rng1
        (admitBy defaultR2A2CapOps percept.reward)).2.head.wBias =
        (learnFromPrev defaultR2A2CapOps state pr (admit32 percept.reward) .zero).head.wBias := by
    intro obs feats pPre qPre act qAct rng1 hq
    rw [hq]
    exact stepCoreUpdate_some_early_wBias state obs feats pPre qPre act .zero rng1
      (admit32 percept.reward) pr hPrev hLt hAcc
  unfold r2a2CapStep r2a2CapStepWith stepCore
  dsimp only
  exact hGen _ _ _ _ _ _ _ (hQ _ _ _)

theorem r2a2CapStep_twoStep_wBias_entry (w : Acorn.Wire.WireInterface) (seed : UInt64)
    (p0 p1 : Acorn.Poly.PolyPercept w.iface) (hRew : p1.reward = Binary32.one) :
    let s0 := r2a2CapWireFactory.init w seed
    let s1 := (r2a2CapWireFactory.step w s0 p0).2
    let s2 := (r2a2CapWireFactory.step w s1 p1).2
    ∃ pa : Fin w.iface.maxActions.word.toNat,
      s1.head.wBias[pa.val]? = some .zero ∧
      s2.head.wBias[pa.val]? = some twoStepBiasNewConst := by
  intro s0 s1 s2
  have hs0Cfg : s0.cfg = Config.forWire w := rfl
  have hs0ZeroBias : ∀ a, getB32 s0.head.wBias a = .zero := fun a => getB32_replicate_zero _ a
  have hs0ZeroLin : ∀ i, getB32 s0.head.wLin i = .zero := fun i => getB32_replicate_zero _ i
  have hs0ZeroNl : ∀ i, getB32 s0.head.wNl i = .zero := fun i => getB32_replicate_zero _ i
  have hQ0 : ∀ obs feats idx, getB32 (evalQValues defaultR2A2CapOps s0 obs feats) idx = .zero :=
    fun obs feats idx =>
      evalQValues_zero_weights defaultR2A2CapOps s0 obs feats hs0ZeroBias hs0ZeroLin hs0ZeroNl idx
  have hs1Eq : s1 = (r2a2CapStep w s0 p0).2 := rfl
  have hs2Eq : s2 = (r2a2CapStep w s1 p1).2 := rfl
  have hs1Info := r2a2CapStep_none_early s0 p0 rfl (by change 1 < 400; decide) rfl hQ0
  rcases hs1Info with ⟨hs1Head0, hs1Cfg0, hs1Step0, hs1Acc0, pr1, hs1Prev0, hpr1Q⟩
  have hs1Head : s1.head = s0.head := by rw [hs1Eq]; exact hs1Head0
  have hs1Cfg : s1.cfg = Config.forWire w := by rw [hs1Eq]; exact hs1Cfg0.trans hs0Cfg
  have hs1Step : s1.stepCount = 1 := by rw [hs1Eq]; exact hs1Step0
  have hs1Acc : s1.gtAccrual = .zero := by rw [hs1Eq]; exact hs1Acc0
  have hs1Prev : s1.prev = some pr1 := by rw [hs1Eq]; exact hs1Prev0
  have hs1ZeroBias : ∀ a, getB32 s1.head.wBias a = .zero := by rw [hs1Head]; exact hs0ZeroBias
  have hs1ZeroLin : ∀ i, getB32 s1.head.wLin i = .zero := by rw [hs1Head]; exact hs0ZeroLin
  have hs1ZeroNl : ∀ i, getB32 s1.head.wNl i = .zero := by rw [hs1Head]; exact hs0ZeroNl
  have hQ1 : ∀ obs feats idx, getB32 (evalQValues defaultR2A2CapOps s1 obs feats) idx = .zero :=
    fun obs feats idx =>
      evalQValues_zero_weights defaultR2A2CapOps s1 obs feats hs1ZeroBias hs1ZeroLin hs1ZeroNl idx
  have hAdmitOne : admit32 p1.reward = Binary32.one := by rw [hRew]; decide
  have hs2Bias : s2.head.wBias = setB32 s1.head.wBias pr1.action.val twoStepBiasNewConst := by
    rw [hs2Eq]
    have hCore := r2a2CapStep_some_early_wBias s1 p1 pr1 hs1Prev
      (by rw [hs1Step, hs1Cfg]; change 2 < 400; decide) hs1Acc hQ1
    rw [hCore, hAdmitOne, learnFromPrev_head_wBias, hpr1Q, hs1Cfg, hs1Head]
    have hBetaEq : s0.head.betaBias = Array.replicate w.iface.maxActions.word.toNat
        (updateBetaBy defaultR2A2CapOps (Config.forWire w) .bias
          (Portable.ln defaultAlphaInitBias) .zero) := rfl
    have hBetaPa : getB32 s0.head.betaBias pr1.action.val =
        updateBeta32 (Config.forWire w) .bias (Portable.ln defaultAlphaInitBias) .zero := by
      rw [hBetaEq, getB32_replicate_val _ _ _ pr1.action.isLt, updateBetaBy_default]
    have hHPa : getB32 s0.head.hBias pr1.action.val = .zero := getB32_replicate_zero _ _
    have hWPa : getB32 s0.head.wBias pr1.action.val = .zero := getB32_replicate_zero _ _
    rw [hBetaPa, hHPa, hWPa, ← hs1Head]
    unfold twoStepBiasNewConst updateBeta32 Config.betaMaxOf Config.forWire
    dsimp only
  have hPaLt : pr1.action.val < s1.head.wBias.size := by
    rw [hs1Head]
    change pr1.action.val < (Array.replicate w.iface.maxActions.word.toNat Binary32.zero).size
    rw [Array.size_replicate]
    exact pr1.action.isLt
  refine ⟨pr1.action, ?_, ?_⟩
  · rw [hs1Head]
    change (Array.replicate w.iface.maxActions.word.toNat Binary32.zero)[pr1.action.val]? = some .zero
    simp [pr1.action.isLt]
  · rw [hs2Bias]
    unfold setB32
    simp [hPaLt]

end Acorn.R2A2Cap
