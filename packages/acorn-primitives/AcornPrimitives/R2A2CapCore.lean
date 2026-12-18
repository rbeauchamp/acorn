module

public import AcornContracts.Admission
public import AcornContracts.Arithmetic
public import AcornContracts.Conversion
public import AcornContracts.Cost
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
  lambdaV : Binary32
  oneMinusLambdaV : Binary32
  itoKappa : Binary32
  normMin : Binary32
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
@[expose] def defaultMetaStep : Binary32 := ⟨0x3da3d70a⟩
@[expose] def defaultLambdaV : Binary32 := ⟨0x3c23d70a⟩
@[expose] def defaultOneMinusLambdaV : Binary32 := ⟨0x3f7d70a4⟩
@[expose] def defaultItoKappa : Binary32 := ⟨0x3f000000⟩
@[expose] def defaultNormMin : Binary32 := ⟨0x00800000⟩
@[expose] def defaultGamma : Binary32 := ⟨0x3f733333⟩
@[expose] def defaultEpsilon : Binary32 := ⟨0x3d4ccccd⟩

@[expose] def defaultUnitWork (maxTokens maxScalars actCount : Nat) : Nat :=
  2 * (maxTokens + maxScalars) + 523 * actCount + 14865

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
  lambdaV := defaultLambdaV
  oneMinusLambdaV := defaultOneMinusLambdaV
  itoKappa := defaultItoKappa
  normMin := defaultNormMin
  gamma := defaultGamma
  epsilon := defaultEpsilon
  workPerStep :=
    defaultUnitWork w.iface.maxTokens w.iface.maxScalars w.iface.maxActions.word.toNat

@[expose] def isFiniteBits32 (bits : UInt32) : Bool :=
  ((bits >>> 23) &&& 0xff) != 0xff

@[expose] def admitWord32 (bits : UInt32) : UInt32 :=
  if isFiniteBits32 bits then bits else 0

@[expose] def admit32 (x : Binary32) : Binary32 :=
  ⟨admitWord32 x.bits⟩

@[expose] def abs32 (x : Binary32) : Binary32 :=
  ⟨x.bits &&& 0x7fffffff⟩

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
  ((admit32 β).add (admit32 dβ)).saturate cfg.betaMin (cfg.betaMaxOf b)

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
  raw.project cfg.weightBound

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


@[expose, noinline] def admitOp (ops : R2A2CapOps) (x : Binary32) : Binary32 :=
  ⟨ops.admitWord x.bits⟩

@[expose, noinline] def clampNonnegOp (ops : R2A2CapOps) (x : Binary32) : Binary32 :=
  let xf := admitOp ops x
  if xf.less .zero then .zero else xf

@[expose, noinline] def sparseUnitOp (ops : R2A2CapOps) (k : UnitKind) (p q : Binary32) :
    Binary32 :=
  ops.sparseUnit k p q

@[expose, noinline] def stepSizeOp (ops : R2A2CapOps) (β : Binary32) : Binary32 :=
  ops.stepSize β

@[expose, noinline] def updateBetaOp (ops : R2A2CapOps) (cfg : Config) (b : Block)
    (β dβ : Binary32) : Binary32 :=
  ops.updateBeta cfg b β dβ

@[expose, noinline] def perturbationUtilOp (ops : R2A2CapOps) (σ ws : Binary32) : Binary32 :=
  ops.perturbationUtil σ ws

@[expose, noinline] def gtEligibleOp (ops : R2A2CapOps) (cfg : Config) (q : GtQuery32) : Bool :=
  ops.gtEligible cfg q

@[expose, noinline] def biasTransferOp (ops : R2A2CapOps) (cfg : Config)
    (wb fm wu : Binary32) : Binary32 :=
  ops.biasTransfer cfg wb fm wu

@[expose, noinline] def selectTieOp (ops : R2A2CapOps) (cfg : Config)
    (q qMax : Binary32) : Bool :=
  ops.selectTie cfg q qMax

@[expose, noinline] def maxEmaUpdate (ops : R2A2CapOps)
    (lv oneMinusLv vOld mag : Binary32) : Binary32 :=
  let m := abs32 (admitOp ops mag)
  let vDec := admitOp ops ((oneMinusLv.mul (admitOp ops vOld)).add (lv.mul m))
  if vDec.less m then m else vDec

@[expose, noinline] def maxEmaNorm (ops : R2A2CapOps) (normMin g vNew : Binary32) : Binary32 :=
  if vNew.less normMin then .zero
  else (admitOp ops (g.div vNew)).saturate Binary32.one.negate Binary32.one

@[expose, noinline] def applyRewNorm (ops : R2A2CapOps)
    (cfg : Config) (sigmaR rewAdmitted : Binary32) : Binary32 × Binary32 :=
  let ar := abs32 rewAdmitted
  if ar == .zero then (sigmaR, .zero)
  else
    let sigmaR' := maxEmaUpdate ops cfg.lambdaV cfg.oneMinusLambdaV sigmaR ar
    (sigmaR', maxEmaNorm ops cfg.normMin rewAdmitted sigmaR')

@[expose, noinline] def computeDb (ops : R2A2CapOps)
    (cfg : Config) (td xi hi vOld : Binary32) : Binary32 × Binary32 :=
  if abs32 xi == .zero then (vOld, .zero)
  else
    let g := admitOp ops ((td.mul xi).mul hi)
    let vNew := maxEmaUpdate ops cfg.lambdaV cfg.oneMinusLambdaV vOld (abs32 g)
    let u := maxEmaNorm ops cfg.normMin g vNew
    let lin := admitOp ops (cfg.metaStep.mul u)
    let dB := admitOp ops (lin.sub (admitOp ops (cfg.itoKappa.mul (lin.mul lin))))
    (vNew, dB)


inductive R2A2CapSite where
  | visit
  | compare
  | read
  | encodeToken
  | encodeScalar
  | encodeOut
  | sparseForward
  | readoutDot
  | actionSelect
  | metaBeta
  | weightUpdate
  | sparseBackprop
  | utilUpdate
  | gtVictim
  | gtReplace
  | scalarOp
  | stepClose
  deriving DecidableEq

instance : CostSite R2A2CapSite where
  visit := .visit
  compare := .compare
  read := .read


@[expose] def foldNatRec {α : Type} : Nat → Nat → α → (α → Nat → α) → α
  | 0, _, acc, _ => acc
  | rem + 1, i, acc, f => foldNatRec rem (i + 1) (f acc i) f

@[expose, noinline] def foldNat {α : Type} (n : Nat) (init : α) (f : α → Nat → α) : α :=
  foldNatRec n 0 init f

@[expose] def foldNatRecCosted {α : Type} :
    Nat → Nat → α → (α → Nat → CostedWith R2A2CapSite α) → CostedWith R2A2CapSite α
  | 0, _, acc, _ => CostedWith.op .visit acc
  | rem + 1, i, acc, f =>
    CostedWith.charge .visit <|
      CostedWith.bind (f acc i) fun next =>
        foldNatRecCosted rem (i + 1) next f

@[expose, noinline] def foldNatCosted {α : Type} (n : Nat) (init : α)
    (f : α → Nat → CostedWith R2A2CapSite α) : CostedWith R2A2CapSite α :=
  foldNatRecCosted n 0 init f

@[expose] def replicateArrayCosted {α : Type} (n : Nat) (v : α) :
    CostedWith R2A2CapSite (Array α) :=
  CostedWith.bind (CostedWith.replicate n v) fun vec =>
    CostedWith.pure vec.toArray

@[expose] def listGetCosted {α : Type} : List α → Nat → CostedWith R2A2CapSite (Option α)
  | [], _ => CostedWith.op .read none
  | x :: _, 0 => CostedWith.op .read (some x)
  | _ :: xs, n + 1 => CostedWith.charge .visit (listGetCosted xs n)

@[expose] def foldRowsRecCosted {α : Type} :
    Nat → Nat → List (List Nat) → α →
    (α → Nat → List Nat → CostedWith R2A2CapSite α) → CostedWith R2A2CapSite α
  | 0, _, _, acc, _ => CostedWith.op .visit acc
  | rem + 1, u, rows, acc, f =>
    let (row, restRows) := match rows with
      | r :: rs => (r, rs)
      | [] => ([], [])
    CostedWith.charge .visit <|
      CostedWith.bind (f acc u row) fun next =>
        foldRowsRecCosted rem (u + 1) restRows next f

@[expose] def foldFanInHalfRecCosted {α : Type} (obsDim u kOff : Nat) :
    Nat → Nat → List Nat → α → (α → Nat → Nat → CostedWith R2A2CapSite α) →
    CostedWith R2A2CapSite (α × List Nat)
  | 0, _, row, acc, _ => CostedWith.op .visit (acc, row)
  | rem + 1, k, row, acc, f =>
    let (idx, rest) := match row with
      | i :: rs => (i, rs)
      | [] => ((u * 17 + (kOff + k) * 5) % (max 1 obsDim), [])
    CostedWith.charge .visit <|
      CostedWith.bind (f acc k idx) fun next =>
        foldFanInHalfRecCosted obsDim u kOff rem (k + 1) rest next f

@[expose] def findLegalRecCosted {n : Nat} (allowed : Vector Bool n) :
    Nat → Nat → CostedWith R2A2CapSite (Option (Fin n))
  | 0, _ => CostedWith.op .read none
  | rem + 1, i =>
    CostedWith.charge .visit <|
      if h : i < n then
        if allowed[i] = true then CostedWith.op .read (some ⟨i, h⟩)
        else findLegalRecCosted allowed rem (i + 1)
      else CostedWith.op .read none

@[expose, noinline] def firstLegalCosted {maxActions : Word.Count}
    (mask : Acorn.Poly.ActionMask maxActions) :
    CostedWith R2A2CapSite (Fin maxActions.word.toNat) :=
  CostedWith.bind (findLegalRecCosted mask.allowed maxActions.word.toNat 0) fun found =>
    match found with
    | some a => CostedWith.op .actionSelect a
    | none => CostedWith.op .actionSelect ⟨0, maxActions.positive⟩

@[expose] def getB32 (arr : Array Binary32) (idx : Nat) : Binary32 :=
  if h : idx < arr.size then arr[idx] else .zero

@[expose] def getNat (arr : Array Nat) (idx : Nat) : Nat :=
  if h : idx < arr.size then arr[idx] else 0

@[expose] def setB32 (arr : Array Binary32) (idx : Nat) (val : Binary32) : Array Binary32 :=
  if h : idx < arr.size then arr.set idx val h else arr

@[expose] def setNat (arr : Array Nat) (idx : Nat) (val : Nat) : Array Nat :=
  if h : idx < arr.size then arr.set idx val h else arr

@[expose] def tokenHash (word : Features.SensorWord) : UInt64 :=
  Acorn.Rng.mix64 (word.channel ^^^ Acorn.Rng.mix64 (word.value + 0x517cc1b727220a95))

@[expose, inline] def tokenContribution64OfHash (h : UInt64) : Binary64 :=
  let signBit := ((h >>> 32) &&& 1) <<< 63
  let levelBits := ((h >>> 33) &&& 0xff) <<< 44
  ⟨signBit ||| 0x3fe0000000000000 ||| levelBits⟩

@[expose] def tokenContribution64 (word : Features.SensorWord) : Binary64 :=
  tokenContribution64OfHash (tokenHash word)

@[expose] def narrowTanh64 (x : Binary64) : Binary32 :=
  (Bounded32.project Acorn.Poly.unitSigned (Conversion.narrow (PortableTrig.tanhWide64 x))).value


@[expose] def smallInitWeight (ops : R2A2CapOps) (rng : Acorn.Rng.Xoshiro256) :
    Binary32 × Acorn.Rng.Xoshiro256 :=
  let (u, nextRng) := rng.nextF64
  let centered := u.sub ⟨0x3fe0000000000000⟩
  let scaled := centered.mul ⟨0x3fe0000000000000⟩
  (admitOp ops (Conversion.narrow scaled), nextRng)

@[expose] def initRandomWeights (ops : R2A2CapOps) (count : Nat) (rng : Acorn.Rng.Xoshiro256) :
    Array Binary32 × Acorn.Rng.Xoshiro256 :=
  foldNat count (Array.mkEmpty count, rng) fun acc _ =>
    let (w, nextRng) := smallInitWeight ops acc.2
    (acc.1.push w, nextRng)

structure SparseParams where
  valW : Array Binary32
  valB : Array Binary32
  gateW : Array Binary32
  gateB : Array Binary32
  vSp : Array Binary32

structure ReadoutParams where
  wLin : Array Binary32
  betaLin : Array Binary32
  hLin : Array Binary32
  vLin : Array Binary32
  wNl : Array Binary32
  betaNl : Array Binary32
  hNl : Array Binary32
  vNl : Array Binary32
  wBias : Array Binary32
  betaBias : Array Binary32
  hBias : Array Binary32
  vBias : Array Binary32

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
  sigmaR : Binary32
  sparse : SparseParams
  head : ReadoutParams
  stats : UnitStats
  prev : Option (PrevRecord w.iface.maxActions.word.toNat)

abbrev WireState (w : Acorn.Wire.WireInterface) := AgentState w

structure R2A2CapKernel where
  ops : R2A2CapOps
  factory : Acorn.Wire.PolyWireFactory WireState

@[expose, noinline] def defaultR2A2CapOps : R2A2CapOps where
  admitWord := admitWord32
  sparseUnit := sparseUnit32
  stepSize := stepSize32
  updateBeta := updateBeta32
  perturbationUtil := perturbationUtil32
  gtEligible := gtEligible32
  biasTransfer := biasTransfer32
  selectTie := selectTie32

@[expose] def AgentState.initialWith (ops : R2A2CapOps) (w : Acorn.Wire.WireInterface) (cfg : Config)
    (seed : UInt64) : AgentState w :=
  let actCount := w.iface.maxActions.word.toNat
  let halfFan := cfg.fanIn / 2
  let sparseCount := cfg.bankSize * halfFan
  let rng0 := Acorn.Rng.Xoshiro256.seed seed
  let (valW, rng1) := initRandomWeights ops sparseCount rng0
  let (gateW, rng2) := initRandomWeights ops sparseCount rng1
  let bLin0 := updateBetaOp ops cfg .linear (Portable.ln cfg.alphaInitLin) .zero
  let bNl0 := updateBetaOp ops cfg .nonlinear (Portable.ln cfg.alphaInitNl) .zero
  let bBias0 := updateBetaOp ops cfg .bias (Portable.ln cfg.alphaInitBias) .zero
  let zBank := Array.replicate cfg.bankSize .zero
  let nLin := actCount * cfg.obsDim
  let zLin := Array.replicate nLin .zero
  let nNl := actCount * cfg.bankSize
  let zNl := Array.replicate nNl .zero
  let zAct := Array.replicate actCount .zero
  { cfg := cfg
    rng := rng2
    stepCount := 0
    gtAccrual := .zero
    sigmaR := .zero
    sparse :=
      { valW := valW
        valB := zBank
        gateW := gateW
        gateB := zBank
        vSp := zBank }
    head :=
      { wLin := zLin
        betaLin := Array.replicate nLin bLin0
        hLin := zLin
        vLin := zLin
        wNl := zNl
        betaNl := Array.replicate nNl bNl0
        hNl := zNl
        vNl := zNl
        wBias := zAct
        betaBias := Array.replicate actCount bBias0
        hBias := zAct
        vBias := zAct }
    stats :=
      { fMean := zBank
        fVar := zBank
        rankUtil := zBank
        unitAge := Array.replicate cfg.bankSize 0 }
    prev := none }

@[expose] def AgentState.initial (w : Acorn.Wire.WireInterface) (cfg : Config)
    (seed : UInt64) : AgentState w :=
  AgentState.initialWith defaultR2A2CapOps w cfg seed


theorem foldNatRec_const {α : Type} (n i : Nat) (init : α) (f : α → Nat → α)
    (hf : ∀ k, f init k = init) : foldNatRec n i init f = init := by
  induction n generalizing i with
  | zero => rfl
  | succ rem ih =>
    unfold foldNatRec
    rw [hf i]
    exact ih (i + 1)

theorem foldNatRec_size_push {α : Type} (n i : Nat) (arr : Array α)
    (f : Array α → Nat → Array α) (hf : ∀ a k, (f a k).size = a.size + 1) :
    (foldNatRec n i arr f).size = arr.size + n := by
  induction n generalizing i arr with
  | zero => simp [foldNatRec]
  | succ rem ih =>
    unfold foldNatRec
    rw [ih (i + 1) (f arr i), hf arr i]
    omega

theorem foldNatRec_push_const {α : Type} (n i : Nat) (arr : Array α) (v : α)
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

theorem initRandomWeights_size (ops : R2A2CapOps) (count : Nat)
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


theorem admitBy_default (x : Binary32) : admitOp defaultR2A2CapOps x = admit32 x := by rfl
theorem stepSizeBy_default (β : Binary32) : stepSizeOp defaultR2A2CapOps β = stepSize32 β := by
  rfl
theorem updateBetaBy_default (cfg : Config) (b : Block) (β dβ : Binary32) :
    updateBetaOp defaultR2A2CapOps cfg b β dβ = updateBeta32 cfg b β dβ := by rfl
theorem gtEligibleOp_default (cfg : Config) (q : GtQuery32) :
    gtEligibleOp defaultR2A2CapOps cfg q = gtEligible32 cfg q := by rfl
theorem defaultR2A2CapOps_admitWord : defaultR2A2CapOps.admitWord = admitWord32 := by rfl
theorem defaultR2A2CapOps_sparseUnit : defaultR2A2CapOps.sparseUnit = sparseUnit32 := by rfl
theorem defaultR2A2CapOps_stepSize : defaultR2A2CapOps.stepSize = stepSize32 := by rfl
theorem defaultR2A2CapOps_updateBeta : defaultR2A2CapOps.updateBeta = updateBeta32 := by rfl
theorem defaultR2A2CapOps_perturbationUtil :
    defaultR2A2CapOps.perturbationUtil = perturbationUtil32 := by rfl
theorem defaultR2A2CapOps_gtEligible : defaultR2A2CapOps.gtEligible = gtEligible32 := by rfl
theorem defaultR2A2CapOps_biasTransfer : defaultR2A2CapOps.biasTransfer = biasTransfer32 := by rfl
theorem defaultR2A2CapOps_selectTie : defaultR2A2CapOps.selectTie = selectTie32 := by rfl

theorem costedBind_val {α β : Type} (x : CostedWith R2A2CapSite α)
    (f : α → CostedWith R2A2CapSite β) :
    (CostedWith.bind x f).val = (f x.val).val := by
  rw [← CostedWith.bind_eq, CostedWith.bind_val]

theorem foldNatRecCosted_val {α : Type} (rem i : Nat) (acc : α)
    (f : α → Nat → CostedWith R2A2CapSite α) :
    (foldNatRecCosted rem i acc f).val = foldNatRec rem i acc (fun a k => (f a k).val) := by
  induction rem generalizing i acc with
  | zero =>
    unfold foldNatRecCosted foldNatRec
    exact CostedWith.op_val R2A2CapSite.visit acc
  | succ rem ih =>
    unfold foldNatRecCosted foldNatRec
    rw [CostedWith.charge_val, costedBind_val]
    exact ih (i + 1) (f acc i).val

theorem foldNatCosted_val {α : Type} (n : Nat) (init : α)
    (f : α → Nat → CostedWith R2A2CapSite α) :
    (foldNatCosted n init f).val = foldNat n init (fun a k => (f a k).val) :=
  foldNatRecCosted_val n 0 init f


theorem getB32_replicate_zero (n idx : Nat) :
    getB32 (Array.replicate n Binary32.zero) idx = .zero := by
  unfold getB32
  split
  · simp
  · rfl

theorem getB32_replicate_val (n idx : Nat) (v : Binary32) (h : idx < n) :
    getB32 (Array.replicate n v) idx = v := by
  unfold getB32
  simp [h]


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

theorem AgentState.initial_selfScale_sizes (w : Acorn.Wire.WireInterface) (cfg : Config)
    (seed : UInt64) :
    let s0 := AgentState.initial w cfg seed
    s0.sigmaR = .zero ∧
    s0.sparse.vSp.size = cfg.bankSize ∧
    s0.head.vLin.size = w.iface.maxActions.word.toNat * cfg.obsDim ∧
    s0.head.vNl.size = w.iface.maxActions.word.toNat * cfg.bankSize ∧
    s0.head.vBias.size = w.iface.maxActions.word.toNat :=
  ⟨rfl, Array.size_replicate, Array.size_replicate, Array.size_replicate, Array.size_replicate⟩


theorem setB32_size (arr : Array Binary32) (idx : Nat) (val : Binary32) :
    (setB32 arr idx val).size = arr.size := by
  unfold setB32
  split
  · exact Array.size_set _
  · rfl

theorem setNat_size (arr : Array Nat) (idx val : Nat) :
    (setNat arr idx val).size = arr.size := by
  unfold setNat
  split
  · exact Array.size_set _
  · rfl

theorem foldNatRec_preserves {α : Type} (P : α → Prop) (n i : Nat) (acc : α)
    (f : α → Nat → α) (hInit : P acc) (hStep : ∀ a k, P a → P (f a k)) :
    P (foldNatRec n i acc f) := by
  induction n generalizing i acc with
  | zero => exact hInit
  | succ rem ih =>
    unfold foldNatRec
    exact ih (i + 1) (f acc i) (hStep acc i hInit)

theorem foldNatCosted_preserves {α : Type} (P : α → Prop) (n : Nat) (init : α)
    (f : α → Nat → CostedWith R2A2CapSite α) (hInit : P init)
    (hStep : ∀ a k, P a → P (f a k).val) :
    P (foldNatCosted n init f).val := by
  rw [foldNatCosted_val]
  unfold foldNat
  exact foldNatRec_preserves P n 0 init (fun a k => (f a k).val) hInit hStep

theorem findLegalRecCosted_val {n : Nat} (allowed : Vector Bool n) :
    ∀ (rem i : Nat), i + rem = n →
      (findLegalRecCosted allowed rem i).val = Acorn.Poly.findLegalFrom allowed i
  | 0, i, h => by
    unfold findLegalRecCosted Acorn.Poly.findLegalFrom
    have hGe : ¬ i < n := by omega
    simp only [CostedWith.op_val, hGe, ↓reduceDIte]
  | rem + 1, i, h => by
    have hi : i < n := by omega
    unfold findLegalRecCosted Acorn.Poly.findLegalFrom
    simp only [CostedWith.charge_val, hi, ↓reduceDIte]
    split
    · exact CostedWith.op_val R2A2CapSite.read _
    · exact findLegalRecCosted_val allowed rem (i + 1) (by omega)

theorem firstLegalCosted_val {maxActions : Word.Count}
    (mask : Acorn.Poly.ActionMask maxActions) :
    (firstLegalCosted mask).val = mask.firstLegal := by
  unfold firstLegalCosted Acorn.Poly.ActionMask.firstLegal Acorn.Poly.findLegal
  rw [costedBind_val, findLegalRecCosted_val mask.allowed maxActions.word.toNat 0 (Nat.zero_add _)]
  cases Acorn.Poly.findLegalFrom mask.allowed 0 <;> exact CostedWith.op_val R2A2CapSite.actionSelect _

end Acorn.R2A2Cap
