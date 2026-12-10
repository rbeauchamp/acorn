module

public import AcornContracts.Admission
public import AcornContracts.Arithmetic
public import AcornContracts.Codec
public import AcornContracts.Constants
public import AcornContracts.Conversion
public import AcornContracts.Cost
public import AcornContracts.Encoding
public import AcornContracts.Envelope
public import AcornContracts.Format
public import AcornContracts.Poly
public import AcornContracts.Portable
public import AcornContracts.Rng
public import AcornContracts.Word

public section

namespace Acorn.RealSwiftTd

@[expose] def b32NumericallyEqual (left right : Binary32) : Bool :=
  let lm := left.bits &&& 0x7fffffff
  let rm := right.bits &&& 0x7fffffff
  !left.isNaN && !right.isNaN &&
    ((lm == rm) && (left.negative == right.negative || lm == 0))

@[expose] def b32LessOrEqual (left right : Binary32) : Bool :=
  !left.isNaN && !right.isNaN && !right.less left

@[expose] def b32IsZero (value : Binary32) : Bool :=
  value.bits &&& 0x7fffffff == 0

@[expose] def tieWindow : Binary32 := ⟨Acorn.Constants.tie1e6Bits⟩

@[expose] def alphaAfter {range : Interval32} (prev : Bounded32 range) (cached : Binary32)
    (next : Bounded32 range) : Binary32 :=
  if next.value = prev.value then cached else Portable.exp next.value

theorem alphaAfter_eq {range : Interval32} (prev : Bounded32 range) (cached : Binary32)
    (next : Bounded32 range) (hcached : cached = Portable.exp prev.value) :
    alphaAfter prev cached next = Portable.exp next.value := by
  subst hcached
  unfold alphaAfter
  split
  · rename_i hEq
    exact congrArg Portable.exp hEq.symm
  · rfl

inductive RealTdSite where
  | visit
  | compare
  | read
  | dotTerm
  | firstElem
  | secondElem
  | traceCoeff
  | scalarOp
  | policyOp
  | rngDraw
  deriving DecidableEq, Repr

instance : CostSite RealTdSite where
  visit := .visit
  compare := .compare
  read := .read

inductive TraceMode where
  | onPolicy
  | treeBackup
  | retrace
  deriving DecidableEq, Repr

@[expose] def retraceRatio (pi mu : Binary32) : Binary32 :=
  if !decide pi.Finite || !decide mu.Finite || pi.less .zero || !Binary32.zero.less mu then
    .zero
  else if !pi.less mu then
    .one
  else
    Acorn.Poly.unitInterval.saturate (pi.div mu)

@[expose] def retraceCoeff (lambda pi mu : Binary32) : Binary32 :=
  let ratio := retraceRatio pi mu
  if ratio.magnitudeEq 0 then
    .zero
  else
    let lam := Acorn.Poly.unitInterval.saturate lambda
    Acorn.Poly.unitInterval.saturate (lam.mul ratio)

@[expose] def treeBackupCoeff (lambda pi : Binary32) : Binary32 :=
  let lam := Acorn.Poly.unitInterval.saturate lambda
  let target := Acorn.Poly.unitInterval.saturate pi
  Acorn.Poly.unitInterval.saturate (lam.mul target)

@[expose] def traceCoeff (mode : TraceMode) (lambda pi mu : Binary32) : Binary32 :=
  match mode with
  | .onPolicy => Acorn.Poly.unitInterval.saturate lambda
  | .treeBackup => treeBackupCoeff lambda pi
  | .retrace => retraceCoeff lambda pi mu

@[expose] def currentStepWeight (mode : TraceMode) (pi mu : Binary32) : Binary32 :=
  match mode with
  | .onPolicy => .one
  | .treeBackup => treeBackupCoeff .one pi
  | .retrace => retraceCoeff .one pi mu

@[expose] def traceStepElement (gamma coeff prevTrace feature : Binary32) : Binary32 :=
  let g := Conversion.widen (Acorn.Poly.unitInterval.saturate gamma)
  let c := Conversion.widen (Acorn.Poly.unitInterval.saturate coeff)
  let decayed := (g.mul c).mul (Conversion.widen prevTrace)
  Conversion.narrow (decayed.add (Conversion.widen feature))

def streamingTraceStepCosted {dim : Nat} (gamma coeff : Binary32)
    (prevTrace features : Vector Binary32 dim) : CostedWith RealTdSite (Vector Binary32 dim) :=
  CostedWith.ofFn fun idx =>
    CostedWith.op .dotTerm (traceStepElement gamma coeff (prevTrace.get idx) (features.get idx))

def streamingTraceStep {dim : Nat} (gamma coeff : Binary32)
    (prevTrace features : Vector Binary32 dim) : Vector Binary32 dim :=
  (streamingTraceStepCosted gamma coeff prevTrace features).val

theorem streamingTraceStep_get {dim : Nat} (gamma coeff : Binary32)
    (prevTrace features : Vector Binary32 dim) (idx : Fin dim) :
    (streamingTraceStep gamma coeff prevTrace features).get idx =
      traceStepElement gamma coeff (prevTrace.get idx) (features.get idx) := by
  simp only [streamingTraceStep, streamingTraceStepCosted, CostedWith.ofFn_val, CostedWith.op_val]
  change (Vector.ofFn fun index =>
    traceStepElement gamma coeff (prevTrace.get index) (features.get index))[idx.val] = _
  rw [Vector.getElem_ofFn]

@[expose] def dotReduce64Costed {dim : Nat} (term : Fin dim → Binary64) :
    CostedWith RealTdSite Binary64 := do
  let indices ← CostedWith.finRange dim
  CostedWith.foldl (fun acc idx => CostedWith.op .dotTerm (acc.add (term idx)))
    (Binary64.ofUInt64 0) indices

@[expose] def dotReduce32Costed {dim : Nat} (term : Fin dim → Binary64) :
    CostedWith RealTdSite Binary32 := do
  let wide ← dotReduce64Costed term
  CostedWith.op .scalarOp (Conversion.narrow wide)

def dotProduct64Costed {dim : Nat} (left right : Vector Binary32 dim) :
    CostedWith RealTdSite Binary64 :=
  dotReduce64Costed fun idx =>
    (Conversion.widen (left.get idx)).mul (Conversion.widen (right.get idx))

def dotProduct64 {dim : Nat} (left right : Vector Binary32 dim) : Binary64 :=
  (dotProduct64Costed left right).val

theorem dotProduct64_def {dim : Nat} (left right : Vector Binary32 dim) :
    dotProduct64 left right =
      (List.finRange dim).foldl
        (fun acc idx =>
          acc.add ((Conversion.widen (left.get idx)).mul (Conversion.widen (right.get idx))))
        (Binary64.ofUInt64 0) := by
  simp [dotProduct64, dotProduct64Costed, dotReduce64Costed, CostedWith.bind_val,
    CostedWith.finRange_val, CostedWith.foldl_val, CostedWith.op_val]

def dotProduct32Costed {dim : Nat} (left right : Vector Binary32 dim) :
    CostedWith RealTdSite Binary32 :=
  dotReduce32Costed fun idx =>
    (Conversion.widen (left.get idx)).mul (Conversion.widen (right.get idx))

def dotProduct32 {dim : Nat} (left right : Vector Binary32 dim) : Binary32 :=
  (dotProduct32Costed left right).val

theorem dotProduct32_def {dim : Nat} (left right : Vector Binary32 dim) :
    dotProduct32 left right = Conversion.narrow (dotProduct64 left right) := by
  simp [dotProduct32, dotProduct32Costed, dotReduce32Costed, dotProduct64, dotProduct64Costed,
    CostedWith.bind_val, CostedWith.op_val]

@[expose] def tdError (reward gamma nextValue prevValue : Binary32) : Binary32 :=
  let r := Conversion.widen reward
  let g := Conversion.widen (Acorn.Poly.unitInterval.saturate gamma)
  let vNext := Conversion.widen nextValue
  let vPrev := Conversion.widen prevValue
  Conversion.narrow ((r.add (g.mul vNext)).sub vPrev)

private theorem b32_negate_mask (bits : UInt32) :
    (bits ^^^ 0x80000000) &&& 0x7fffffff = bits &&& 0x7fffffff := by
  apply UInt32.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [UInt32.toBitVec_and, UInt32.toBitVec_xor, BitVec.getLsbD_and, BitVec.getLsbD_xor]
  by_cases h31 : i = 31
  · subst h31
    have hMask31 : ((0x7fffffff : UInt32).toBitVec.getLsbD 31) = false := by decide
    simp only [hMask31, Bool.and_false]
  · have hBit : ((0x80000000 : UInt32).toBitVec.getLsbD i) = false := by
      change Nat.testBit (2 ^ 31) i = false
      rw [Nat.testBit_two_pow]
      exact decide_eq_false (by omega)
    rw [hBit, Bool.xor_false]

private theorem b32_negate_sign (bits : UInt32) :
    ((bits ^^^ 0x80000000) &&& 0x80000000 != 0) = !(bits &&& 0x80000000 != 0) := by
  have hBit : ∀ w : UInt32, (w &&& 0x80000000 != 0) = w.toBitVec.getLsbD 31 := by
    intro w
    apply Bool.eq_iff_iff.mpr
    constructor
    · intro hNe
      have hNe' : w &&& 0x80000000 ≠ 0 := by simpa using hNe
      cases hG : w.toBitVec.getLsbD 31 with
      | true => rfl
      | false =>
        exfalso
        apply hNe'
        apply UInt32.toBitVec_inj.mp
        apply BitVec.eq_of_getLsbD_eq
        intro i hi
        simp only [UInt32.toBitVec_and, BitVec.getLsbD_and]
        have hZero : (0 : UInt32).toBitVec.getLsbD i = false := by
          change (0#32).getLsbD i = false
          simp
        rw [hZero]
        by_cases h31 : i = 31
        · subst h31
          rw [hG, Bool.false_and]
        · have h0 : ((0x80000000 : UInt32).toBitVec.getLsbD i) = false := by
            change Nat.testBit (2 ^ 31) i = false
            rw [Nat.testBit_two_pow]
            exact decide_eq_false (by omega)
          rw [h0, Bool.and_false]
    · intro hTrue
      have hNe : w &&& 0x80000000 ≠ 0 := by
        intro hEq
        have h31 := congrArg (fun u : UInt32 => u.toBitVec.getLsbD 31) hEq
        simp only [UInt32.toBitVec_and, BitVec.getLsbD_and, hTrue, Bool.true_and] at h31
        exact Bool.noConfusion h31
      simpa using hNe
  rw [hBit, hBit]
  simp only [UInt32.toBitVec_xor, BitVec.getLsbD_xor]
  have hOne : ((0x80000000 : UInt32).toBitVec.getLsbD 31) = true := by decide
  rw [hOne, Bool.xor_true]

@[expose] def symmetricOfBound (bound : Binary32) (hFinite : bound.Finite)
    (hNonneg : 0 ≤ bound.key) : Symmetric32 where
  range :=
    { lower := bound.negate
      upper := bound
      lowerFinite := by
        unfold Binary32.Finite Binary32.magnitude at hFinite ⊢
        change ((bound.bits ^^^ 0x80000000) &&& 0x7fffffff).toNat < 0x7f800000
        rw [b32_negate_mask]
        exact hFinite
      upperFinite := hFinite
      ordered := by
        have hMagEq : bound.negate.magnitude = bound.magnitude := by
          unfold Binary32.magnitude Binary32.negate
          rw [b32_negate_mask]
        rw [Binary32.key_eq_negative] at hNonneg
        rw [Binary32.key_eq_negative bound.negate, Binary32.key_eq_negative bound, hMagEq]
        cases hNeg : bound.negative <;> cases hNegN : bound.negate.negative <;>
          simp only [hNeg, Bool.false_eq_true, ↓reduceIte] at hNonneg ⊢ <;> omega }
  symmetric := rfl
  zeroLegal := by
    refine ⟨by decide, ?_, ?_⟩
    · have hZeroKey : Binary32.zero.key = 0 := by decide
      have hMagEq : bound.negate.magnitude = bound.magnitude := by
        unfold Binary32.magnitude Binary32.negate
        rw [b32_negate_mask]
      have hFlip : bound.negate.negative = !bound.negative := b32_negate_sign bound.bits
      change bound.negate.key ≤ Binary32.zero.key
      rw [hZeroKey, Binary32.key_eq_negative, hMagEq, hFlip]
      rw [Binary32.key_eq_negative] at hNonneg
      cases hN : bound.negative <;> simp only [hN, Bool.not_false, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte] at hNonneg ⊢ <;> omega
    · have hZeroKey : Binary32.zero.key = 0 := by decide
      change Binary32.zero.key ≤ bound.key
      rw [hZeroKey]
      exact hNonneg

structure RealSwiftTdConfig where
  gamma : Bounded32 Acorn.Poly.unitInterval
  lambda : Bounded32 Acorn.Poly.unitInterval
  eta : Binary32
  etaFinite : eta.Finite
  etaPos : 0 < eta.key
  etaLeOne : eta.key ≤ Binary32.one.key
  metaStep : Bounded32 Acorn.Poly.unitInterval
  betaRange : Interval32
  betaUpperNonpos : betaRange.upper.key ≤ 0
  betaInitial : Bounded32 betaRange
  betaInitialAlpha : Binary32
  betaInitialAlpha_eq : betaInitialAlpha = Portable.exp betaInitial.value
  betaDecay : Binary32
  betaDecayFinite : betaDecay.Finite
  weightBound : Symmetric32
  traceBound : Symmetric32
  valueBound : Symmetric32

@[expose] def horizon100Bound : Symmetric32 :=
  symmetricOfBound ⟨0x42c80000⟩ (by decide) (by decide)

@[expose] def trace1024Bound : Symmetric32 :=
  symmetricOfBound ⟨0x44800000⟩ (by decide) (by decide)

@[expose] def value1024Bound : Symmetric32 :=
  symmetricOfBound ⟨0x44800000⟩ (by decide) (by decide)

set_option maxRecDepth 8192 in
private theorem ln_etaMin1e10_eq :
    Portable.ln ⟨Acorn.Constants.etaMin1e10Bits⟩ = ⟨0xc1b834f1⟩ := by decide

set_option maxRecDepth 8192 in
private theorem ln_eta01_eq :
    Portable.ln ⟨Acorn.Constants.eta01Bits⟩ = ⟨0xc0135d8e⟩ := by decide

set_option maxRecDepth 8192 in
private theorem ln_eta025_eq :
    Portable.ln ⟨Acorn.Constants.eta025Bits⟩ = ⟨0xbfb17218⟩ := by decide

set_option maxRecDepth 8192 in
private theorem ln_decay0999_eq :
    Portable.ln ⟨Acorn.Constants.decay0999Bits⟩ = ⟨3129156298⟩ := by decide

@[expose] def defaultControlConfig : RealSwiftTdConfig :=
  let betaRange : Interval32 :=
    { lower := Portable.ln ⟨Acorn.Constants.etaMin1e10Bits⟩
      upper := Portable.ln ⟨Acorn.Constants.eta01Bits⟩
      lowerFinite := by rw [ln_etaMin1e10_eq]; decide
      upperFinite := by rw [ln_eta01_eq]; decide
      ordered := by rw [ln_etaMin1e10_eq, ln_eta01_eq]; decide }
  let betaInit := Bounded32.project betaRange (Portable.ln ⟨Acorn.Constants.alphaInit5e5Bits⟩)
  { gamma := Bounded32.project Acorn.Poly.unitInterval ⟨Acorn.Constants.gamma99Bits⟩
    lambda := Bounded32.project Acorn.Poly.unitInterval ⟨Acorn.Constants.gamma90Bits⟩
    eta := ⟨Acorn.Constants.eta01Bits⟩
    etaFinite := by decide
    etaPos := by decide
    etaLeOne := by decide
    metaStep := Bounded32.project Acorn.Poly.unitInterval ⟨Acorn.Constants.meta1e3Bits⟩
    betaRange := betaRange
    betaUpperNonpos := by dsimp only [betaRange]; rw [ln_eta01_eq]; decide
    betaInitial := betaInit
    betaInitialAlpha := Portable.exp betaInit.value
    betaInitialAlpha_eq := rfl
    betaDecay := Portable.ln ⟨Acorn.Constants.decay0999Bits⟩
    betaDecayFinite := by rw [ln_decay0999_eq]; decide
    weightBound := horizon100Bound
    traceBound := trace1024Bound
    valueBound := value1024Bound }

def defaultDemonConfig : RealSwiftTdConfig :=
  let betaRange : Interval32 :=
    { lower := Portable.ln ⟨Acorn.Constants.etaMin1e10Bits⟩
      upper := Portable.ln ⟨Acorn.Constants.eta01Bits⟩
      lowerFinite := by rw [ln_etaMin1e10_eq]; decide
      upperFinite := by rw [ln_eta01_eq]; decide
      ordered := by rw [ln_etaMin1e10_eq, ln_eta01_eq]; decide }
  let betaInit := Bounded32.project betaRange (Portable.ln ⟨Acorn.Constants.alphaInit5e5Bits⟩)
  { gamma := Bounded32.project Acorn.Poly.unitInterval ⟨Acorn.Constants.gamma95Bits⟩
    lambda := Bounded32.project Acorn.Poly.unitInterval ⟨Acorn.Constants.gamma95Bits⟩
    eta := ⟨Acorn.Constants.eta01Bits⟩
    etaFinite := by decide
    etaPos := by decide
    etaLeOne := by decide
    metaStep := Bounded32.project Acorn.Poly.unitInterval ⟨Acorn.Constants.meta1e3Bits⟩
    betaRange := betaRange
    betaUpperNonpos := by dsimp only [betaRange]; rw [ln_eta01_eq]; decide
    betaInitial := betaInit
    betaInitialAlpha := Portable.exp betaInit.value
    betaInitialAlpha_eq := rfl
    betaDecay := Portable.ln ⟨Acorn.Constants.decay0999Bits⟩
    betaDecayFinite := by rw [ln_decay0999_eq]; decide
    weightBound := horizon100Bound
    traceBound := trace1024Bound
    valueBound := value1024Bound }

def defaultOptionConfig : RealSwiftTdConfig :=
  let betaRange : Interval32 :=
    { lower := Portable.ln ⟨Acorn.Constants.etaMin1e10Bits⟩
      upper := Portable.ln ⟨Acorn.Constants.eta025Bits⟩
      lowerFinite := by rw [ln_etaMin1e10_eq]; decide
      upperFinite := by rw [ln_eta025_eq]; decide
      ordered := by rw [ln_etaMin1e10_eq, ln_eta025_eq]; decide }
  let betaInit := Bounded32.project betaRange (Portable.ln ⟨Acorn.Constants.alphaInit1e4Bits⟩)
  { gamma := Bounded32.project Acorn.Poly.unitInterval ⟨Acorn.Constants.gamma90Bits⟩
    lambda := Bounded32.project Acorn.Poly.unitInterval ⟨Acorn.Constants.gamma90Bits⟩
    eta := ⟨Acorn.Constants.eta025Bits⟩
    etaFinite := by decide
    etaPos := by decide
    etaLeOne := by decide
    metaStep := Bounded32.project Acorn.Poly.unitInterval ⟨Acorn.Constants.meta3e2Bits⟩
    betaRange := betaRange
    betaUpperNonpos := by dsimp only [betaRange]; rw [ln_eta025_eq]; decide
    betaInitial := betaInit
    betaInitialAlpha := Portable.exp betaInit.value
    betaInitialAlpha_eq := rfl
    betaDecay := Portable.ln ⟨Acorn.Constants.decay0999Bits⟩
    betaDecayFinite := by rw [ln_decay0999_eq]; decide
    weightBound := horizon100Bound
    traceBound := trace1024Bound
    valueBound := value1024Bound }

structure Slot (cfg : RealSwiftTdConfig) where
  weight : Bounded32 cfg.weightBound.range
  beta : Bounded32 cfg.betaRange
  alpha : Binary32
  alphaEq : alpha = Portable.exp beta.value
  z : Bounded32 cfg.traceBound.range
  zDelta : Bounded32 cfg.traceBound.range
  zBar : Bounded32 cfg.traceBound.range
  p : Bounded32 cfg.traceBound.range
  h : Bounded32 cfg.traceBound.range
  hOld : Bounded32 cfg.traceBound.range
  hTemp : Bounded32 cfg.traceBound.range
  deltaWeight : Bounded32 cfg.traceBound.range

theorem Slot.ext {cfg : RealSwiftTdConfig} {s1 s2 : Slot cfg}
    (hw : s1.weight = s2.weight) (hb : s1.beta = s2.beta)
    (hz : s1.z = s2.z) (hzd : s1.zDelta = s2.zDelta) (hzb : s1.zBar = s2.zBar)
    (hp : s1.p = s2.p) (hh : s1.h = s2.h) (hho : s1.hOld = s2.hOld)
    (hht : s1.hTemp = s2.hTemp) (hdw : s1.deltaWeight = s2.deltaWeight) : s1 = s2 := by
  rcases s1 with ⟨w1, b1, a1, ha1, z1, zd1, zb1, p1, h1, ho1, ht1, dw1⟩
  rcases s2 with ⟨w2, b2, a2, ha2, z2, zd2, zb2, p2, h2, ho2, ht2, dw2⟩
  simp only at hw hb hz hzd hzb hp hh hho hht hdw
  subst hw hb hz hzd hzb hp hh hho hht hdw
  have ha : a1 = a2 := ha1.trans ha2.symm
  subst ha
  rfl

instance instDecidableEqSlot {cfg : RealSwiftTdConfig} : DecidableEq (Slot cfg) :=
  fun s1 s2 =>
    match decEq s1.weight s2.weight, decEq s1.beta s2.beta, decEq s1.z s2.z,
      decEq s1.zDelta s2.zDelta, decEq s1.zBar s2.zBar, decEq s1.p s2.p,
      decEq s1.h s2.h, decEq s1.hOld s2.hOld, decEq s1.hTemp s2.hTemp,
      decEq s1.deltaWeight s2.deltaWeight with
    | isTrue hw, isTrue hb, isTrue hz, isTrue hzd, isTrue hzb, isTrue hp,
      isTrue hh, isTrue hho, isTrue hht, isTrue hdw =>
      isTrue (Slot.ext hw hb hz hzd hzb hp hh hho hht hdw)
    | isFalse h, _, _, _, _, _, _, _, _, _ => isFalse (fun e => h (congrArg Slot.weight e))
    | _, isFalse h, _, _, _, _, _, _, _, _ => isFalse (fun e => h (congrArg Slot.beta e))
    | _, _, isFalse h, _, _, _, _, _, _, _ => isFalse (fun e => h (congrArg Slot.z e))
    | _, _, _, isFalse h, _, _, _, _, _, _ => isFalse (fun e => h (congrArg Slot.zDelta e))
    | _, _, _, _, isFalse h, _, _, _, _, _ => isFalse (fun e => h (congrArg Slot.zBar e))
    | _, _, _, _, _, isFalse h, _, _, _, _ => isFalse (fun e => h (congrArg Slot.p e))
    | _, _, _, _, _, _, isFalse h, _, _, _ => isFalse (fun e => h (congrArg Slot.h e))
    | _, _, _, _, _, _, _, isFalse h, _, _ => isFalse (fun e => h (congrArg Slot.hOld e))
    | _, _, _, _, _, _, _, _, isFalse h, _ => isFalse (fun e => h (congrArg Slot.hTemp e))
    | _, _, _, _, _, _, _, _, _, isFalse h => isFalse (fun e => h (congrArg Slot.deltaWeight e))

@[expose] def Slot.initial (cfg : RealSwiftTdConfig) : Slot cfg where
  weight := ⟨.zero, cfg.weightBound.zeroLegal⟩
  beta := cfg.betaInitial
  alpha := cfg.betaInitialAlpha
  alphaEq := cfg.betaInitialAlpha_eq
  z := ⟨.zero, cfg.traceBound.zeroLegal⟩
  zDelta := ⟨.zero, cfg.traceBound.zeroLegal⟩
  zBar := ⟨.zero, cfg.traceBound.zeroLegal⟩
  p := ⟨.zero, cfg.traceBound.zeroLegal⟩
  h := ⟨.zero, cfg.traceBound.zeroLegal⟩
  hOld := ⟨.zero, cfg.traceBound.zeroLegal⟩
  hTemp := ⟨.zero, cfg.traceBound.zeroLegal⟩
  deltaWeight := ⟨.zero, cfg.traceBound.zeroLegal⟩

def Slot.clearTransient {cfg : RealSwiftTdConfig} (slot : Slot cfg) : Slot cfg :=
  let z0 : Bounded32 cfg.traceBound.range := ⟨.zero, cfg.traceBound.zeroLegal⟩
  { slot with
    z := z0, zDelta := z0, zBar := z0, p := z0,
    h := z0, hOld := z0, hTemp := z0, deltaWeight := z0 }

structure RealSwiftTdState (cfg : RealSwiftTdConfig) (dim : Nat) where
  slots : Vector (Slot cfg) dim
  vOld : Bounded32 cfg.valueBound.range
  vDelta : Bounded32 cfg.valueBound.range
  deriving DecidableEq

@[expose] def RealSwiftTdState.initial (cfg : RealSwiftTdConfig) (dim : Nat) :
    RealSwiftTdState cfg dim where
  slots := Vector.replicate dim (Slot.initial cfg)
  vOld := ⟨.zero, cfg.valueBound.zeroLegal⟩
  vDelta := ⟨.zero, cfg.valueBound.zeroLegal⟩

structure RealTdStep where
  value : Binary32
  tdError : Binary32
  traceCoeff : Binary32
  deriving DecidableEq, Repr

@[expose] def RealSwiftTdState.predictCosted {cfg : RealSwiftTdConfig} {dim : Nat}
    (state : RealSwiftTdState cfg dim) (features : Vector Binary32 dim) :
    CostedWith RealTdSite Binary32 :=
  dotReduce32Costed fun idx =>
    (Conversion.widen (state.slots.get idx).weight.value).mul (Conversion.widen (features.get idx))

@[expose] def RealSwiftTdState.predict {cfg : RealSwiftTdConfig} {dim : Nat}
    (state : RealSwiftTdState cfg dim) (features : Vector Binary32 dim) : Binary32 :=
  (state.predictCosted features).val

theorem RealSwiftTdState.predict_eq_dotProduct32 {cfg : RealSwiftTdConfig} {dim : Nat}
    (state : RealSwiftTdState cfg dim) (features : Vector Binary32 dim) :
    state.predict features =
      dotProduct32 (state.slots.map fun s => s.weight.value) features := by
  simp only [RealSwiftTdState.predict, RealSwiftTdState.predictCosted, dotReduce32Costed,
    dotReduce64Costed, dotProduct32_def, dotProduct64_def, CostedWith.bind_val,
    CostedWith.finRange_val, CostedWith.foldl_val, CostedWith.op_val]
  congr 1
  have hFun :
      (fun (acc : Binary64) (idx : Fin dim) =>
        acc.add ((Conversion.widen (state.slots.get idx).weight.value).mul
          (Conversion.widen (features.get idx)))) =
      (fun (acc : Binary64) (idx : Fin dim) =>
        acc.add ((Conversion.widen ((state.slots.map fun s => s.weight.value).get idx)).mul
          (Conversion.widen (features.get idx)))) := by
    funext acc idx
    have hGet :
        (state.slots.map fun s => s.weight.value).get idx =
          (state.slots.get idx).weight.value := by
      change (state.slots.map fun s => s.weight.value)[idx.val] = _
      rw [Vector.getElem_map]
      rfl
    rw [hGet]
  rw [hFun]

@[expose] def RealSwiftTdState.rateSumCosted {cfg : RealSwiftTdConfig} {dim : Nat}
    (state : RealSwiftTdState cfg dim) (features : Vector Binary32 dim) :
    CostedWith RealTdSite Binary32 :=
  dotReduce32Costed fun idx =>
    let f := Conversion.widen (features.get idx)
    (Conversion.widen (state.slots.get idx).alpha).mul (f.mul f)

@[expose] def RealSwiftTdState.traceDotCosted {cfg : RealSwiftTdConfig} {dim : Nat}
    (state : RealSwiftTdState cfg dim) (features : Vector Binary32 dim) :
    CostedWith RealTdSite Binary32 :=
  dotReduce32Costed fun idx =>
    (Conversion.widen (state.slots.get idx).z.value).mul (Conversion.widen (features.get idx))

@[expose] def RealSwiftTdState.vDeltaDotCosted {cfg : RealSwiftTdConfig} {dim : Nat}
    (state : RealSwiftTdState cfg dim) (features : Vector Binary32 dim) :
    CostedWith RealTdSite Binary32 :=
  dotReduce32Costed fun idx =>
    (Conversion.widen (state.slots.get idx).deltaWeight.value).mul
      (Conversion.widen (features.get idx))

@[expose] def firstLoopSlot (cfg : RealSwiftTdConfig)
    (delta vDelta traceDecay stepWeight : Binary32) (slot : Slot cfg) : Slot cfg :=
  if stepWeight.magnitudeEq 0 then
    { slot with
      z := Bounded32.projectSymmetric cfg.traceBound (slot.z.value.mul traceDecay)
      zDelta := ⟨.zero, cfg.traceBound.zeroLegal⟩
      zBar := Bounded32.projectSymmetric cfg.traceBound (slot.zBar.value.mul traceDecay)
      p := Bounded32.projectSymmetric cfg.traceBound (slot.p.value.mul traceDecay)
      hOld := slot.h
      h := slot.hTemp
      deltaWeight := ⟨.zero, cfg.traceBound.zeroLegal⟩ }
  else
    let rawDw := (delta.mul slot.z.value).sub (slot.zDelta.value.mul vDelta)
    let isUnit := b32NumericallyEqual stepWeight .one
    let dw := if isUnit then rawDw else stepWeight.mul rawDw
    let rawWeight := slot.weight.value.add dw
    let nextWeight := Bounded32.projectSymmetric cfg.weightBound rawWeight
    let clipped := !(b32NumericallyEqual nextWeight.value rawWeight)
    let baseBeta := if clipped then cfg.betaInitial else slot.beta
    let baseAlpha := if clipped then cfg.betaInitialAlpha else slot.alpha
    let baseP := if clipped then Binary32.zero else slot.p.value
    let baseZBar := if clipped then Binary32.zero else slot.zBar.value
    let baseH := if clipped then Binary32.zero else slot.h.value
    let baseHTemp := if clipped then Binary32.zero else slot.hTemp.value
    let stepRatio := if Binary32.zero.less baseAlpha then cfg.metaStep.value.div baseAlpha else .zero
    let rawMetaErr := delta.sub vDelta
    let metaErr := if isUnit then rawMetaErr else stepWeight.mul rawMetaErr
    let steppedBeta := baseBeta.value.add ((stepRatio.mul metaErr).mul baseP)
    let nextBeta := if clipped then cfg.betaInitial else Bounded32.project cfg.betaRange steppedBeta
    let nextAlpha := alphaAfter baseBeta baseAlpha nextBeta
    let nextH := if clipped then Binary32.zero else
      if isUnit then
        (baseHTemp.add (delta.mul baseZBar)).sub (slot.zDelta.value.mul vDelta)
      else
        baseHTemp.add (stepWeight.mul ((delta.mul baseZBar).sub (slot.zDelta.value.mul vDelta)))
    let nextZ := slot.z.value.mul traceDecay
    { weight := nextWeight
      beta := nextBeta
      alpha := nextAlpha
      alphaEq := alphaAfter_eq baseBeta baseAlpha nextBeta (by
        dsimp only [baseBeta, baseAlpha]
        cases clipped
        · exact slot.alphaEq
        · exact cfg.betaInitialAlpha_eq)
      z := Bounded32.projectSymmetric cfg.traceBound nextZ
      zDelta := ⟨.zero, cfg.traceBound.zeroLegal⟩
      zBar := Bounded32.projectSymmetric cfg.traceBound (baseZBar.mul traceDecay)
      p := Bounded32.projectSymmetric cfg.traceBound (baseP.mul traceDecay)
      hOld := Bounded32.projectSymmetric cfg.traceBound baseH
      h := Bounded32.projectSymmetric cfg.traceBound nextH
      hTemp := Bounded32.projectSymmetric cfg.traceBound nextH
      deltaWeight := Bounded32.projectSymmetric cfg.traceBound (if clipped then .zero else dw) }

@[expose] def RealSwiftTdState.firstLoopCosted {cfg : RealSwiftTdConfig} {dim : Nat}
    (state : RealSwiftTdState cfg dim) (delta vDelta traceDecay stepWeight : Binary32) :
    CostedWith RealTdSite (RealSwiftTdState cfg dim) := do
  let nextSlots ← CostedWith.mapVector
    (fun slot => CostedWith.op .firstElem (firstLoopSlot cfg delta vDelta traceDecay stepWeight slot))
    state.slots
  CostedWith.pure { state with slots := nextSlots }

@[expose] def secondLoopSlot (cfg : RealSwiftTdConfig) (overshoot : Bool)
    (scale oneSubT : Binary32) (slot : Slot cfg) (phi : Binary32) : Slot cfg :=
  if b32IsZero phi || !decide phi.Finite then
    slot
  else
    let alpha := slot.alpha
    let hVal := slot.h.value
    let zd := (scale.mul alpha).mul phi
    let nextZ := slot.z.value.add (zd.mul oneSubT)
    let nextP := if overshoot then slot.p.value else slot.p.value.add (hVal.mul phi)
    let zBarPhi := slot.zBar.value.mul phi
    let nextZBar := slot.zBar.value.add (zd.mul (oneSubT.sub zBarPhi))
    let zdPhi := zd.mul phi
    let zMinusZdPhi := (nextZ.sub zd).mul phi
    let nextHTemp := (hVal.sub (slot.hOld.value.mul zMinusZdPhi)).sub (hVal.mul zdPhi)
    let nextBeta := if overshoot then
      Bounded32.project cfg.betaRange (slot.beta.value.add cfg.betaDecay)
    else slot.beta
    let nextAlpha := alphaAfter slot.beta slot.alpha nextBeta
    { weight := slot.weight
      beta := nextBeta
      alpha := nextAlpha
      alphaEq := alphaAfter_eq slot.beta slot.alpha nextBeta slot.alphaEq
      z := Bounded32.projectSymmetric cfg.traceBound nextZ
      zDelta := Bounded32.projectSymmetric cfg.traceBound zd
      zBar := Bounded32.projectSymmetric cfg.traceBound (if overshoot then .zero else nextZBar)
      p := Bounded32.projectSymmetric cfg.traceBound nextP
      hOld := slot.hOld
      h := Bounded32.projectSymmetric cfg.traceBound (if overshoot then .zero else hVal)
      hTemp := Bounded32.projectSymmetric cfg.traceBound (if overshoot then .zero else nextHTemp)
      deltaWeight := slot.deltaWeight }

@[expose] def RealSwiftTdState.secondLoopCosted {cfg : RealSwiftTdConfig} {dim : Nat}
    (state : RealSwiftTdState cfg dim) (features : Vector Binary32 dim) :
    CostedWith RealTdSite (RealSwiftTdState cfg dim × Binary32) := do
  let tau ← state.rateSumCosted features
  let tDot ← state.traceDotCosted features
  let nextVDelta ← state.vDeltaDotCosted features
  let overshoot := !decide tau.Finite || tau.less .zero || cfg.eta.less tau
  let scale :=
    if !decide tau.Finite || tau.less .zero then .zero
    else
      let denom := if cfg.eta.less tau then tau else cfg.eta
      Acorn.Poly.unitInterval.saturate (cfg.eta.div denom)
  let oneSubT := Binary32.one.sub (cfg.valueBound.range.saturate tDot)
  let nextSlots ← CostedWith.mapFinIdx state.slots fun i slot hi =>
    CostedWith.op .secondElem (secondLoopSlot cfg overshoot scale oneSubT slot features[i])
  CostedWith.op .scalarOp ({ state with slots := nextSlots }, nextVDelta)

def RealSwiftTdState.clearTransientCosted {cfg : RealSwiftTdConfig} {dim : Nat}
    (state : RealSwiftTdState cfg dim) : CostedWith RealTdSite (RealSwiftTdState cfg dim) := do
  let cleared ← CostedWith.mapVector (fun slot => CostedWith.op .firstElem slot.clearTransient)
    state.slots
  CostedWith.op .scalarOp
    { slots := cleared
      vOld := ⟨.zero, cfg.valueBound.zeroLegal⟩
      vDelta := ⟨.zero, cfg.valueBound.zeroLegal⟩ }

def RealSwiftTdState.beginTrajectoryCosted {cfg : RealSwiftTdConfig} {dim : Nat}
    (state : RealSwiftTdState cfg dim) (features : Vector Binary32 dim) :
    CostedWith RealTdSite (RealSwiftTdState cfg dim) := do
  let cleared ← state.clearTransientCosted
  let v ← cleared.predictCosted features
  let (next, vd) ← cleared.secondLoopCosted features
  CostedWith.op .scalarOp
    { next with
      vOld := Bounded32.projectSymmetric cfg.valueBound v
      vDelta := Bounded32.projectSymmetric cfg.valueBound vd }

@[expose] def RealSwiftTdState.stepCosted {cfg : RealSwiftTdConfig} {dim : Nat}
    (state : RealSwiftTdState cfg dim) (features : Vector Binary32 dim)
    (reward gamma targetProb behaviorProb : Binary32) (mode : TraceMode) :
    CostedWith RealTdSite (RealSwiftTdState cfg dim × RealTdStep) := do
  let v ← state.predictCosted features
  let delta ← CostedWith.op .scalarOp (tdError reward gamma v state.vOld.value)
  let stepWeight ← CostedWith.op .traceCoeff (currentStepWeight mode targetProb behaviorProb)
  let coeff ← CostedWith.op .traceCoeff (traceCoeff mode cfg.lambda.value targetProb behaviorProb)
  let decay ← CostedWith.op .scalarOp ((Acorn.Poly.unitInterval.saturate gamma).mul coeff)
  let afterFirst ← state.firstLoopCosted delta state.vDelta.value decay stepWeight
  let afterSecondPair ← afterFirst.secondLoopCosted features
  let nextState : RealSwiftTdState cfg dim :=
    { afterSecondPair.1 with
      vOld := Bounded32.projectSymmetric cfg.valueBound v
      vDelta := Bounded32.projectSymmetric cfg.valueBound afterSecondPair.2 }
  CostedWith.op .scalarOp (nextState, ⟨v, delta, coeff⟩)

@[expose] def RealSwiftTdState.step {cfg : RealSwiftTdConfig} {dim : Nat}
    (state : RealSwiftTdState cfg dim) (features : Vector Binary32 dim)
    (reward gamma targetProb behaviorProb : Binary32) (mode : TraceMode) :
    RealSwiftTdState cfg dim × RealTdStep :=
  (state.stepCosted features reward gamma targetProb behaviorProb mode).val

structure ActionSelection (maxActions : Word.Count) where
  action : Fin maxActions.word.toNat
  explored : Bool
  behaviorProb : Bounded32 Acorn.Poly.unitInterval
  targetProb : Bounded32 Acorn.Poly.unitInterval
  deriving DecidableEq

structure ControlStepInput (dim : Nat) (maxActions : Word.Count) where
  features : Vector Binary32 dim
  mask : Acorn.Poly.ActionMask maxActions
  action : Fin maxActions.word.toNat
  reward : Binary32
  gamma : Binary32
  targetProb : Binary32
  behaviorProb : Binary32
  deriving DecidableEq

structure ControlSeam (State : Type) (dim : Nat) (maxActions : Word.Count) (σ : Type) where
  selectAction : State → Vector Binary32 dim → Acorn.Poly.ActionMask maxActions →
    Rng.Xoshiro256 → CostedWith σ (ActionSelection maxActions × Rng.Xoshiro256)
  update : State → ControlStepInput dim maxActions → CostedWith σ (State × Binary32)

@[expose] def ControlSeam.PreservesLegality {State : Type} {dim : Nat}
    {maxActions : Word.Count} {σ : Type}
    (seam : ControlSeam State dim maxActions σ) : Prop :=
  ∀ (state : State) (features : Vector Binary32 dim)
    (mask : Acorn.Poly.ActionMask maxActions) (rng : Rng.Xoshiro256),
    mask.allowed[(seam.selectAction state features mask rng).val.1.action] = true

@[expose] def legalActionsCosted {maxActions : Word.Count}
    (mask : Acorn.Poly.ActionMask maxActions) :
    CostedWith RealTdSite (List (Fin maxActions.word.toNat)) := do
  let range ← CostedWith.finRange maxActions.word.toNat
  CostedWith.filter (fun a => CostedWith.op .read mask.allowed[a]) range

@[expose] def legalActions {maxActions : Word.Count}
    (mask : Acorn.Poly.ActionMask maxActions) : List (Fin maxActions.word.toNat) :=
  (legalActionsCosted mask).val

theorem legalActions_def {maxActions : Word.Count} (mask : Acorn.Poly.ActionMask maxActions) :
    legalActions mask =
      (List.finRange maxActions.word.toNat).filter (fun a => mask.allowed[a]) := by
  simp [legalActions, legalActionsCosted, CostedWith.bind_val, CostedWith.finRange_val,
    CostedWith.filter_val, CostedWith.op_val]

@[expose] def firstOfLegal {maxActions : Word.Count}
    (legal : List (Fin maxActions.word.toNat)) : Fin maxActions.word.toNat :=
  match legal with
  | a :: _ => a
  | [] => ⟨0, maxActions.positive⟩

@[expose] def maskedBestCosted {maxActions : Word.Count}
    (values : Vector Binary32 maxActions.word.toNat)
    (legal : List (Fin maxActions.word.toNat)) : CostedWith RealTdSite Binary32 := do
  let init ← CostedWith.op .read (values.get (firstOfLegal legal))
  CostedWith.foldl
    (fun best a =>
      let v := values.get a
      CostedWith.op .compare (if best.isNaN || best.less v then v else best))
    init legal

@[expose] def maskedCandidatesCosted {maxActions : Word.Count}
    (values : Vector Binary32 maxActions.word.toNat)
    (legal : List (Fin maxActions.word.toNat)) :
    CostedWith RealTdSite (List (Fin maxActions.word.toNat)) := do
  let top ← maskedBestCosted values legal
  let threshold ← CostedWith.op .policyOp (top.sub tieWindow)
  let cands ← CostedWith.filter
    (fun a => CostedWith.op .compare (b32LessOrEqual threshold (values.get a))) legal
  CostedWith.op .policyOp (if cands.isEmpty then legal else cands)

@[expose] def maskedCandidates {maxActions : Word.Count}
    (values : Vector Binary32 maxActions.word.toNat)
    (mask : Acorn.Poly.ActionMask maxActions) : List (Fin maxActions.word.toNat) :=
  (maskedCandidatesCosted values (legalActions mask)).val

@[expose] def reservoirCosted {actions : Nat} : List (Fin actions) → UInt64 → Fin actions →
    Rng.Xoshiro256 → CostedWith RealTdSite (Fin actions × Rng.Xoshiro256)
  | [], _, pick, rng => CostedWith.op .visit (pick, rng)
  | action :: rest, seen, pick, rng =>
    let seen := seen + 1
    let draw := rng.nextBelow (Word.Count.ofWord seen)
    CostedWith.charge .visit <| CostedWith.charge .rngDraw <|
      reservoirCosted rest seen (if draw.1.val == 0 then action else pick) draw.2

@[expose] def reservoir {actions : Nat} (pending : List (Fin actions)) (seen : UInt64)
    (pick : Fin actions) (rng : Rng.Xoshiro256) : Fin actions × Rng.Xoshiro256 :=
  (reservoirCosted pending seen pick rng).val

theorem reservoir_support {actions : Nat} (pending : List (Fin actions)) (seen : UInt64)
    (pick : Fin actions) (rng : Rng.Xoshiro256) :
    (reservoir pending seen pick rng).1 = pick ∨ (reservoir pending seen pick rng).1 ∈ pending := by
  induction pending generalizing seen pick rng with
  | nil =>
    left
    simp only [reservoir, reservoirCosted, CostedWith.op_val]
  | cons action rest ih =>
    simp only [reservoir, reservoirCosted, CostedWith.charge_val]
    split
    · rcases ih (seen + 1) action (rng.nextBelow (Word.Count.ofWord (seen + 1))).2 with h | h
      · exact Or.inr (List.mem_cons.mpr (Or.inl h))
      · exact Or.inr (List.mem_cons.mpr (Or.inr h))
    · rcases ih (seen + 1) pick (rng.nextBelow (Word.Count.ofWord (seen + 1))).2 with h | h
      · exact Or.inl h
      · exact Or.inr (List.mem_cons.mpr (Or.inr h))

@[expose] def maskedActionProb (epsilon : Bounded32 Acorn.Poly.unitInterval)
    (legalCount greedyCount : Nat) (isLegal isGreedy : Bool) :
    Bounded32 Acorn.Poly.unitInterval :=
  if !isLegal || legalCount == 0 then
    ⟨.zero, by decide⟩
  else
    let eps := Conversion.widen epsilon.value
    let one64 := Binary64.ofUInt64 1
    let exploreTerm := eps.div (Binary64.ofUInt64 legalCount.toUInt64)
    let greedyTerm :=
      if isGreedy && greedyCount != 0 then
        (one64.sub eps).div (Binary64.ofUInt64 greedyCount.toUInt64)
      else Binary64.ofUInt64 0
    Bounded32.project Acorn.Poly.unitInterval (Conversion.narrow (exploreTerm.add greedyTerm))

@[expose] def maskedExpectedValueCosted {maxActions : Word.Count}
    (values : Vector Binary32 maxActions.word.toNat)
    (mask : Acorn.Poly.ActionMask maxActions)
    (targetEpsilon : Bounded32 Acorn.Poly.unitInterval) : CostedWith RealTdSite Binary32 := do
  let legal ← legalActionsCosted mask
  let firstVal ← CostedWith.op .read (values.get (firstOfLegal legal))
  let lower ← CostedWith.foldl
    (fun lo a =>
      let v := values.get a
      CostedWith.op .compare (if lo.isNaN || v.less lo then v else lo))
    firstVal legal
  let upper ← maskedBestCosted values legal
  let cands ← maskedCandidatesCosted values legal
  let legalCount ← CostedWith.length legal
  let greedyCount ← CostedWith.length cands
  let legalSum ← CostedWith.foldl
    (fun acc a => CostedWith.op .dotTerm (acc.add (Conversion.widen (values.get a))))
    (Binary64.ofUInt64 0) legal
  let greedySum ← CostedWith.foldl
    (fun acc a => CostedWith.op .dotTerm (acc.add (Conversion.widen (values.get a))))
    (Binary64.ofUInt64 0) cands
  let eps := Conversion.widen targetEpsilon.value
  let one64 := Binary64.ofUInt64 1
  let greedyMean :=
    if greedyCount == 0 then Conversion.widen upper
    else greedySum.div (Binary64.ofUInt64 greedyCount.toUInt64)
  let legalMean :=
    if legalCount == 0 then Conversion.widen upper
    else legalSum.div (Binary64.ofUInt64 legalCount.toUInt64)
  let combined := ((one64.sub eps).mul greedyMean).add (eps.mul legalMean)
  let narrowed := Conversion.narrow combined
  CostedWith.op .policyOp
    (if lower.isNaN || upper.isNaN then narrowed else narrowed.saturate lower upper)

@[expose] def maskedExpectedValue {maxActions : Word.Count}
    (values : Vector Binary32 maxActions.word.toNat)
    (mask : Acorn.Poly.ActionMask maxActions)
    (targetEpsilon : Bounded32 Acorn.Poly.unitInterval) : Binary32 :=
  (maskedExpectedValueCosted values mask targetEpsilon).val

@[expose] def selectMaskedActionCosted {maxActions : Word.Count}
    (values : Vector Binary32 maxActions.word.toNat)
    (mask : Acorn.Poly.ActionMask maxActions)
    (behaviorEpsilon targetEpsilon : Bounded32 Acorn.Poly.unitInterval)
    (rng : Rng.Xoshiro256) :
    CostedWith RealTdSite (ActionSelection maxActions × Rng.Xoshiro256) := do
  let legal ← legalActionsCosted mask
  let cands ← maskedCandidatesCosted values legal
  let legalCount ← CostedWith.length legal
  let greedyCount ← CostedWith.length cands
  let branch ← CostedWith.op .rngDraw rng.nextF64
  let explored := branch.1.less (Conversion.widen behaviorEpsilon.value)
  let pool := if explored then legal else cands
  let chosen ← reservoirCosted pool 0 (firstOfLegal legal) branch.2
  let poolLen ← CostedWith.length pool
  let spare ← CostedWith.range (maxActions.word.toNat - poolLen)
  let padded ← CostedWith.foldl
    (fun drawn _ => CostedWith.op .rngDraw (drawn.1, (drawn.2.nextBelow maxActions).2))
    chosen spare
  let inCands ← CostedWith.foldl
    (fun found a => CostedWith.op .compare (found || (a == padded.1))) false cands
  let muProb := maskedActionProb behaviorEpsilon legalCount greedyCount true inCands
  let piProb := maskedActionProb targetEpsilon legalCount greedyCount true inCands
  CostedWith.op .policyOp (⟨padded.1, explored, muProb, piProb⟩, padded.2)

@[expose] def selectMaskedAction {maxActions : Word.Count}
    (values : Vector Binary32 maxActions.word.toNat)
    (mask : Acorn.Poly.ActionMask maxActions)
    (behaviorEpsilon targetEpsilon : Bounded32 Acorn.Poly.unitInterval)
    (rng : Rng.Xoshiro256) : ActionSelection maxActions × Rng.Xoshiro256 :=
  (selectMaskedActionCosted values mask behaviorEpsilon targetEpsilon rng).val

structure RealSwiftSarsaConfig where
  td : RealSwiftTdConfig
  traceMode : TraceMode
  initialEpsilon : Bounded32 Acorn.Poly.unitInterval
  targetEpsilon : Bounded32 Acorn.Poly.unitInterval

set_option maxRecDepth 8192 in
@[expose] def defaultSarsaConfig : RealSwiftSarsaConfig where
  td := defaultControlConfig
  traceMode := .retrace
  initialEpsilon := Bounded32.project Acorn.Poly.unitInterval ⟨Acorn.Constants.optionEpsilonBits⟩
  targetEpsilon := Bounded32.project Acorn.Poly.unitInterval ⟨Acorn.Constants.exploreRate1e2Bits⟩

structure RealSwiftSarsaState (cfg : RealSwiftSarsaConfig) (dim : Nat)
    (maxActions : Word.Count) where
  heads : Vector (RealSwiftTdState cfg.td dim) maxActions.word.toNat
  vOld : Bounded32 cfg.td.valueBound.range
  vDelta : Bounded32 cfg.td.valueBound.range
  epsilon : Bounded32 Acorn.Poly.unitInterval
  deriving DecidableEq

structure RealSarsaStep (maxActions : Word.Count) where
  values : Vector Binary32 maxActions.word.toNat
  tdError : Binary32
  traceCoeff : Binary32
  deriving DecidableEq

@[expose] def RealSwiftSarsaState.initial (cfg : RealSwiftSarsaConfig) (dim : Nat)
    (maxActions : Word.Count) : RealSwiftSarsaState cfg dim maxActions where
  heads := Vector.replicate maxActions.word.toNat (RealSwiftTdState.initial cfg.td dim)
  vOld := ⟨.zero, cfg.td.valueBound.zeroLegal⟩
  vDelta := ⟨.zero, cfg.td.valueBound.zeroLegal⟩
  epsilon := cfg.initialEpsilon

def RealSwiftSarsaState.setEpsilon {cfg : RealSwiftSarsaConfig} {dim : Nat}
    {maxActions : Word.Count} (state : RealSwiftSarsaState cfg dim maxActions)
    (nextEpsilon : Bounded32 Acorn.Poly.unitInterval) : RealSwiftSarsaState cfg dim maxActions :=
  { state with epsilon := nextEpsilon }

@[expose] def RealSwiftSarsaState.predictAllCosted {cfg : RealSwiftSarsaConfig} {dim : Nat}
    {maxActions : Word.Count} (state : RealSwiftSarsaState cfg dim maxActions)
    (features : Vector Binary32 dim) :
    CostedWith RealTdSite (Vector Binary32 maxActions.word.toNat) :=
  CostedWith.mapVector (fun head => head.predictCosted features) state.heads

@[expose] def RealSwiftSarsaState.selectActionCosted {cfg : RealSwiftSarsaConfig} {dim : Nat}
    {maxActions : Word.Count} (state : RealSwiftSarsaState cfg dim maxActions)
    (features : Vector Binary32 dim) (mask : Acorn.Poly.ActionMask maxActions)
    (rng : Rng.Xoshiro256) :
    CostedWith RealTdSite (ActionSelection maxActions × Rng.Xoshiro256) := do
  let values ← state.predictAllCosted features
  selectMaskedActionCosted values mask state.epsilon cfg.targetEpsilon rng

@[expose] def RealSwiftSarsaState.selectAction {cfg : RealSwiftSarsaConfig} {dim : Nat}
    {maxActions : Word.Count} (state : RealSwiftSarsaState cfg dim maxActions)
    (features : Vector Binary32 dim) (mask : Acorn.Poly.ActionMask maxActions)
    (rng : Rng.Xoshiro256) : ActionSelection maxActions × Rng.Xoshiro256 :=
  (state.selectActionCosted features mask rng).val

def RealSwiftSarsaState.clearTransientCosted {cfg : RealSwiftSarsaConfig} {dim : Nat}
    {maxActions : Word.Count} (state : RealSwiftSarsaState cfg dim maxActions) :
    CostedWith RealTdSite (RealSwiftSarsaState cfg dim maxActions) := do
  let heads ← CostedWith.mapVector (fun head => head.clearTransientCosted) state.heads
  CostedWith.op .scalarOp
    { state with
      heads := heads
      vOld := ⟨.zero, cfg.td.valueBound.zeroLegal⟩
      vDelta := ⟨.zero, cfg.td.valueBound.zeroLegal⟩ }

@[expose] def sarsaBootstrapCosted {maxActions : Word.Count} (mode : TraceMode)
    (targetEpsilon : Bounded32 Acorn.Poly.unitInterval)
    (values : Vector Binary32 maxActions.word.toNat)
    (mask : Acorn.Poly.ActionMask maxActions) (action : Fin maxActions.word.toNat) :
    CostedWith RealTdSite Binary32 :=
  match mode with
  | .onPolicy => CostedWith.op .read (values.get action)
  | .treeBackup | .retrace => maskedExpectedValueCosted values mask targetEpsilon

@[expose] def RealSwiftSarsaState.stepCosted {cfg : RealSwiftSarsaConfig} {dim : Nat}
    {maxActions : Word.Count} (state : RealSwiftSarsaState cfg dim maxActions)
    (input : ControlStepInput dim maxActions) :
    CostedWith RealTdSite (RealSwiftSarsaState cfg dim maxActions × RealSarsaStep maxActions) := do
  let values ← state.predictAllCosted input.features
  let bootstrap ←
    sarsaBootstrapCosted cfg.traceMode cfg.targetEpsilon values input.mask input.action
  let delta ← CostedWith.op .scalarOp (tdError input.reward input.gamma bootstrap state.vOld.value)
  let coeff ← CostedWith.op .traceCoeff
    (traceCoeff cfg.traceMode cfg.td.lambda.value input.targetProb input.behaviorProb)
  let decay ← CostedWith.op .scalarOp ((Acorn.Poly.unitInterval.saturate input.gamma).mul coeff)
  let credited ← CostedWith.mapVector
    (fun head => head.firstLoopCosted delta state.vDelta.value decay .one) state.heads
  let secondPair ← (credited.get input.action).secondLoopCosted input.features
  let nextHeads := credited.set input.action.val secondPair.1 input.action.isLt
  let nextState : RealSwiftSarsaState cfg dim maxActions :=
    { state with
      heads := nextHeads
      vOld := Bounded32.projectSymmetric cfg.td.valueBound (values.get input.action)
      vDelta := Bounded32.projectSymmetric cfg.td.valueBound secondPair.2 }
  CostedWith.op .scalarOp (nextState, ⟨values, delta, coeff⟩)

@[expose] def RealSwiftSarsaState.step {cfg : RealSwiftSarsaConfig} {dim : Nat}
    {maxActions : Word.Count} (state : RealSwiftSarsaState cfg dim maxActions)
    (input : ControlStepInput dim maxActions) :
    RealSwiftSarsaState cfg dim maxActions × RealSarsaStep maxActions :=
  (state.stepCosted input).val

@[expose] def realSwiftSarsaSeam (cfg : RealSwiftSarsaConfig) (dim : Nat)
    (maxActions : Word.Count) :
    ControlSeam (RealSwiftSarsaState cfg dim maxActions) dim maxActions RealTdSite where
  selectAction state features mask rng := state.selectActionCosted features mask rng
  update state input := do
    let res ← state.stepCosted input
    CostedWith.pure (res.1, res.2.tdError)

@[expose] def bounded32Format (range : Interval32) : Checkpoint.Format (Bounded32 range) :=
  Checkpoint.binary32Codec.format.filterMap (Bounded32.admit range) Bounded32.value

def bounded32Format_boundedExact (range : Interval32)
    (tag : UInt64 := 0x424e443332504152) :
    (bounded32Format range).BoundedExact :=
  Checkpoint.Format.filterMap_boundedExact
    (Checkpoint.Format.ofCodecBounded Checkpoint.binary32Codec_boundedCanonical)
    (fun stored => Bounded32.admit_self stored)
    (fun raw stored admitted => (Bounded32.admit_exact range raw stored admitted).1)
    tag

@[expose] def bounded32FixedFormat_boundedExact (range : Interval32) :
    (bounded32Format range).BoundedExact :=
  Checkpoint.Format.filterMapRange32_boundedExact
    (Checkpoint.Format.ofCodecBounded Checkpoint.binary32Codec_boundedCanonical)
    range.lower.bits range.upper.bits
    (fun stored => Bounded32.admit_self stored)
    (fun raw stored admitted => (Bounded32.admit_exact range raw stored admitted).1)

def slotFormat (cfg : RealSwiftTdConfig) : Checkpoint.Format (Slot cfg) :=
  let wFmt := bounded32Format cfg.weightBound.range
  let bFmt := bounded32Format cfg.betaRange
  let tFmt := bounded32Format cfg.traceBound.range
  let rawFmt :=
    wFmt.pair (bFmt.pair (tFmt.pair (tFmt.pair (tFmt.pair
      (tFmt.pair (tFmt.pair (tFmt.pair (tFmt.pair tFmt))))))))
  rawFmt.map
    (fun r =>
      { weight := r.1, beta := r.2.1, alpha := Portable.exp r.2.1.value, alphaEq := rfl,
        z := r.2.2.1, zDelta := r.2.2.2.1, zBar := r.2.2.2.2.1, p := r.2.2.2.2.2.1,
        h := r.2.2.2.2.2.2.1, hOld := r.2.2.2.2.2.2.2.1,
        hTemp := r.2.2.2.2.2.2.2.2.1, deltaWeight := r.2.2.2.2.2.2.2.2.2 })
    (fun s => (s.weight, (s.beta, (s.z, (s.zDelta, (s.zBar,
      (s.p, (s.h, (s.hOld, (s.hTemp, s.deltaWeight))))))))))

def slotFormat_boundedExact (cfg : RealSwiftTdConfig) : (slotFormat cfg).BoundedExact :=
  let wBe := bounded32Format_boundedExact cfg.weightBound.range 0x5253544457474854
  let bBe := bounded32Format_boundedExact cfg.betaRange 0x5253544442455441
  let tBe := bounded32Format_boundedExact cfg.traceBound.range 0x5253544454524143
  Checkpoint.Format.map_boundedExact
    (Checkpoint.Format.pair_boundedExact (wBe.named 1)
      (Checkpoint.Format.pair_boundedExact (bBe.named 2)
        (Checkpoint.Format.pair_boundedExact (tBe.named 3)
          (Checkpoint.Format.pair_boundedExact (tBe.named 4)
            (Checkpoint.Format.pair_boundedExact (tBe.named 5)
              (Checkpoint.Format.pair_boundedExact (tBe.named 6)
                (Checkpoint.Format.pair_boundedExact (tBe.named 7)
                  (Checkpoint.Format.pair_boundedExact (tBe.named 8)
                    (Checkpoint.Format.pair_boundedExact (tBe.named 9) (tBe.named 10))))))))))
    (fun _ => Slot.ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    (fun raw => by rcases raw with ⟨w, b, z, zd, zb, p, h, ho, ht, dw⟩; rfl)
    0x52535444534c4f54

theorem slotFormat_maxBytes (cfg : RealSwiftTdConfig) :
    (slotFormat_boundedExact cfg).bounds.maxBytes = 40 := by
  rfl

def realSwiftTdFormat (cfg : RealSwiftTdConfig) (dim : Nat) :
    Checkpoint.Format (RealSwiftTdState cfg dim) :=
  let vFmt := bounded32Format cfg.valueBound.range
  (((slotFormat cfg).vector dim).pair (vFmt.pair vFmt)).map
    (fun r => ⟨r.1, r.2.1, r.2.2⟩)
    (fun s => (s.slots, (s.vOld, s.vDelta)))

def realSwiftTdFormat_boundedExact (cfg : RealSwiftTdConfig) (dim : Nat) :
    (realSwiftTdFormat cfg dim).BoundedExact :=
  let vBe := bounded32Format_boundedExact cfg.valueBound.range 0x5253544456414c55
  Checkpoint.Format.map_boundedExact
    (Checkpoint.Format.pair_boundedExact
      ((Checkpoint.Format.vector_boundedExact (slotFormat_boundedExact cfg) dim).named 1)
      (Checkpoint.Format.pair_boundedExact (vBe.named 2) (vBe.named 3)))
    (fun s => by cases s; rfl)
    (fun r => by rcases r with ⟨slots, vOld, vDelta⟩; rfl)
    0x5253544453544154

@[expose] def realSwiftTdMaxBytes (dim : Nat) : Nat := dim * 40 + 8

theorem realSwiftTdFormat_maxBytes (cfg : RealSwiftTdConfig) (dim : Nat) :
    (realSwiftTdFormat_boundedExact cfg dim).bounds.maxBytes = realSwiftTdMaxBytes dim := by
  simp only [realSwiftTdFormat_boundedExact, realSwiftTdMaxBytes,
    Checkpoint.Format.BoundedExact.named, Checkpoint.Format.map_boundedExact,
    Checkpoint.Format.pair_boundedExact, Checkpoint.Format.vector_boundedExact,
    Checkpoint.CodecResourceBounds.wrap, Checkpoint.CodecResourceBounds.pair,
    Checkpoint.CodecResourceBounds.repeatCount, slotFormat_maxBytes,
    bounded32Format_boundedExact, Checkpoint.Format.filterMap_boundedExact,
    Checkpoint.Format.ofCodecBounded, Checkpoint.binary32Codec_boundedCanonical,
    Checkpoint.CodecResourceBounds.fixedBytes]

@[expose] def realSwiftTdFamilyId : UInt64 := 0x5253544456323031

@[expose] def realSwiftTdVersion : UInt32 := 1

def slotTailLayout : Checkpoint.WireLayout → Prop :=
  let t := Checkpoint.WireLayout.refine 0x5253544454524143 .binary32
  Checkpoint.WireLayout.exact (.pair (.field 6 t) (.pair (.field 7 t) (.pair (.field 8 t) (.pair (.field 9 t) (.field 10 t)))))

def slotLayout : Checkpoint.WireLayout → Prop :=
  let w := Checkpoint.WireLayout.exact (.refine 0x5253544457474854 .binary32)
  let b := Checkpoint.WireLayout.exact (.refine 0x5253544442455441 .binary32)
  let t := Checkpoint.WireLayout.exact (.refine 0x5253544454524143 .binary32)
  Checkpoint.WireLayout.map1 (.iso 0x52535444534c4f54)
    (Checkpoint.WireLayout.map2 .pair (Checkpoint.WireLayout.map1 (.field 1) w)
      (Checkpoint.WireLayout.map2 .pair (Checkpoint.WireLayout.map1 (.field 2) b)
        (Checkpoint.WireLayout.map2 .pair (Checkpoint.WireLayout.map1 (.field 3) t)
          (Checkpoint.WireLayout.map2 .pair (Checkpoint.WireLayout.map1 (.field 4) t)
            (Checkpoint.WireLayout.map2 .pair (Checkpoint.WireLayout.map1 (.field 5) t) slotTailLayout)))))

def realSwiftTdLayout : Checkpoint.WireLayout → Prop :=
  let v := Checkpoint.WireLayout.exact (.refine 0x5253544456414c55 .binary32)
  Checkpoint.WireLayout.map1 (.iso 0x5253544453544154)
    (Checkpoint.WireLayout.map2 .pair
      (Checkpoint.WireLayout.map1 (.field 1) (Checkpoint.WireLayout.map1 .vector slotLayout))
      (Checkpoint.WireLayout.map2 .pair
        (Checkpoint.WireLayout.map1 (.field 2) v)
        (Checkpoint.WireLayout.map1 (.field 3) v)))

theorem realSwiftTdFormat_layout_eq (cfg : RealSwiftTdConfig) (dim : Nat) :
    (realSwiftTdFormat_boundedExact cfg dim).layout = realSwiftTdLayout := by
  simp only [realSwiftTdLayout, slotLayout, slotTailLayout, realSwiftTdFormat_boundedExact,
    slotFormat_boundedExact, bounded32Format_boundedExact, Checkpoint.Format.BoundedExact.named,
    Checkpoint.Format.map_boundedExact, Checkpoint.Format.pair_boundedExact,
    Checkpoint.Format.vector_boundedExact, Checkpoint.Format.filterMap_boundedExact,
    Checkpoint.Format.ofCodecBounded, Checkpoint.binary32Codec_boundedCanonical,
    Checkpoint.WireLayout.map1_exact, Checkpoint.WireLayout.map2_exact]

theorem slotTailLayout_specHash : Checkpoint.WireLayout.SpecHash slotTailLayout 0xce2f9b1e7195674d := by
  unfold slotTailLayout
  exact .of_exact (by decide)

theorem slotLayout_specHash : Checkpoint.WireLayout.SpecHash slotLayout 0xc504901fc93bee3f := by
  have hw := Checkpoint.WireLayout.SpecHash.of_exact (l := .refine 0x5253544457474854 .binary32) rfl
  have hb := Checkpoint.WireLayout.SpecHash.of_exact (l := .refine 0x5253544442455441 .binary32) rfl
  have ht := Checkpoint.WireLayout.SpecHash.of_exact (l := .refine 0x5253544454524143 .binary32) rfl
  unfold slotLayout
  exact Checkpoint.WireLayout.SpecHash.of_eq
    (((hw.map1_field 1).map2_pair ((hb.map1_field 2).map2_pair
      ((ht.map1_field 3).map2_pair ((ht.map1_field 4).map2_pair
        ((ht.map1_field 5).map2_pair slotTailLayout_specHash))))).map1_iso 0x52535444534c4f54)
    (by decide)

theorem realSwiftTdLayout_specHash :
    Checkpoint.WireLayout.SpecHash realSwiftTdLayout 0xe31459628403bb05 := by
  have hv := Checkpoint.WireLayout.SpecHash.of_exact (l := .refine 0x5253544456414c55 .binary32) rfl
  unfold realSwiftTdLayout
  exact Checkpoint.WireLayout.SpecHash.of_eq
    (((slotLayout_specHash.map1_vector.map1_field 1).map2_pair
      ((hv.map1_field 2).map2_pair (hv.map1_field 3))).map1_iso 0x5253544453544154)
    (by decide)

@[expose] def realSwiftTdSchemaTag : UInt64 := 0x50bf7fc37ae3361e

@[expose] def realSwiftTdEnvelopeSpec (dim : Nat) (fits : realSwiftTdMaxBytes dim < 2 ^ 32) :
    Checkpoint.EnvelopeSpec where
  familyId := realSwiftTdFamilyId
  version := realSwiftTdVersion
  schemaTag := realSwiftTdSchemaTag
  layout := realSwiftTdLayout
  layoutExact := realSwiftTdLayout_specHash.toLayoutExact _ _ _ (by decide)
  maxPayloadBytes := realSwiftTdMaxBytes dim
  maxPayloadFits := fits

def realSwiftTdEnvelopeFormat (cfg : RealSwiftTdConfig) (dim : Nat)
    (fits : realSwiftTdMaxBytes dim < 2 ^ 32) :
    Checkpoint.Format (RealSwiftTdState cfg dim) :=
  Checkpoint.taggedFormat (realSwiftTdEnvelopeSpec dim fits) (realSwiftTdFormat cfg dim)

def realSwiftTdEnvelopeFormat_boundedExact (cfg : RealSwiftTdConfig) (dim : Nat)
    (fits : realSwiftTdMaxBytes dim < 2 ^ 32) :
    (realSwiftTdEnvelopeFormat cfg dim fits).BoundedExact :=
  Checkpoint.taggedFormat_boundedExact (realSwiftTdEnvelopeSpec dim fits)
    (realSwiftTdFormat_boundedExact cfg dim)
    (by rw [realSwiftTdFormat_maxBytes]; exact Nat.le_refl _)
    (realSwiftTdFormat_layout_eq cfg dim).symm

def realSwiftSarsaFormat (cfg : RealSwiftSarsaConfig) (dim : Nat)
    (maxActions : Word.Count) :
    Checkpoint.Format (RealSwiftSarsaState cfg dim maxActions) :=
  let vFmt := bounded32Format cfg.td.valueBound.range
  let eFmt := bounded32Format Acorn.Poly.unitInterval
  (((realSwiftTdFormat cfg.td dim).vector maxActions.word.toNat).pair
    (vFmt.pair (vFmt.pair eFmt))).map
    (fun r => ⟨r.1, r.2.1, r.2.2.1, r.2.2.2⟩)
    (fun s => (s.heads, (s.vOld, (s.vDelta, s.epsilon))))

def realSwiftSarsaFormat_boundedExact (cfg : RealSwiftSarsaConfig) (dim : Nat)
    (maxActions : Word.Count) :
    (realSwiftSarsaFormat cfg dim maxActions).BoundedExact :=
  let vBe := bounded32Format_boundedExact cfg.td.valueBound.range 0x5253534156414c55
  let eBe := bounded32FixedFormat_boundedExact Acorn.Poly.unitInterval
  Checkpoint.Format.map_boundedExact
    (Checkpoint.Format.pair_boundedExact
      ((Checkpoint.Format.vector_boundedExact (realSwiftTdFormat_boundedExact cfg.td dim)
        maxActions.word.toNat).named 1)
      (Checkpoint.Format.pair_boundedExact (vBe.named 2)
        (Checkpoint.Format.pair_boundedExact (vBe.named 3) (eBe.named 4))))
    (fun s => by cases s; rfl)
    (fun r => by rcases r with ⟨heads, vOld, vDelta, eps⟩; rfl)
    0x5253534153544154

@[expose] def realSwiftSarsaMaxBytes (dim actions : Nat) : Nat :=
  actions * realSwiftTdMaxBytes dim + 12

theorem realSwiftSarsaFormat_maxBytes (cfg : RealSwiftSarsaConfig) (dim : Nat)
    (maxActions : Word.Count) :
    (realSwiftSarsaFormat_boundedExact cfg dim maxActions).bounds.maxBytes =
      realSwiftSarsaMaxBytes dim maxActions.word.toNat := by
  simp only [realSwiftSarsaFormat_boundedExact, realSwiftSarsaMaxBytes,
    Checkpoint.Format.BoundedExact.named, Checkpoint.Format.map_boundedExact,
    Checkpoint.Format.pair_boundedExact, Checkpoint.Format.vector_boundedExact,
    Checkpoint.CodecResourceBounds.wrap, Checkpoint.CodecResourceBounds.pair,
    Checkpoint.CodecResourceBounds.repeatCount, realSwiftTdFormat_maxBytes,
    bounded32Format_boundedExact, bounded32FixedFormat_boundedExact,
    Checkpoint.Format.filterMap_boundedExact, Checkpoint.Format.filterMapRange32_boundedExact,
    Checkpoint.Format.ofCodecBounded, Checkpoint.binary32Codec_boundedCanonical,
    Checkpoint.CodecResourceBounds.fixedBytes]

@[expose] def realSwiftSarsaFamilyId : UInt64 := 0x5253534156323031

@[expose] def realSwiftSarsaVersion : UInt32 := 1

def realSwiftSarsaLayout : Checkpoint.WireLayout → Prop :=
  let v := Checkpoint.WireLayout.exact (.refine 0x5253534156414c55 .binary32)
  let e := Checkpoint.WireLayout.exact (.range32 Acorn.Poly.unitInterval.lower.bits
    Acorn.Poly.unitInterval.upper.bits .binary32)
  Checkpoint.WireLayout.map1 (.iso 0x5253534153544154)
    (Checkpoint.WireLayout.map2 .pair
      (Checkpoint.WireLayout.map1 (.field 1) (Checkpoint.WireLayout.map1 .vector realSwiftTdLayout))
      (Checkpoint.WireLayout.map2 .pair
        (Checkpoint.WireLayout.map1 (.field 2) v)
        (Checkpoint.WireLayout.map2 .pair
          (Checkpoint.WireLayout.map1 (.field 3) v)
          (Checkpoint.WireLayout.map1 (.field 4) e))))

theorem realSwiftSarsaFormat_layout_eq (cfg : RealSwiftSarsaConfig) (dim : Nat)
    (maxActions : Word.Count) :
    (realSwiftSarsaFormat_boundedExact cfg dim maxActions).layout = realSwiftSarsaLayout := by
  simp only [realSwiftSarsaLayout, realSwiftSarsaFormat_boundedExact, realSwiftTdFormat_layout_eq,
    bounded32Format_boundedExact, bounded32FixedFormat_boundedExact,
    Checkpoint.Format.BoundedExact.named, Checkpoint.Format.map_boundedExact,
    Checkpoint.Format.pair_boundedExact, Checkpoint.Format.vector_boundedExact,
    Checkpoint.Format.filterMap_boundedExact, Checkpoint.Format.filterMapRange32_boundedExact,
    Checkpoint.Format.ofCodecBounded, Checkpoint.binary32Codec_boundedCanonical,
    Checkpoint.WireLayout.map1_exact, Checkpoint.WireLayout.map2_exact]

theorem realSwiftSarsaLayout_specHash :
    Checkpoint.WireLayout.SpecHash realSwiftSarsaLayout 0x09089fefc946e10a := by
  have hv := Checkpoint.WireLayout.SpecHash.of_exact (l := .refine 0x5253534156414c55 .binary32) rfl
  have he := Checkpoint.WireLayout.SpecHash.of_exact
    (l := .range32 Acorn.Poly.unitInterval.lower.bits Acorn.Poly.unitInterval.upper.bits .binary32) rfl
  unfold realSwiftSarsaLayout
  exact Checkpoint.WireLayout.SpecHash.of_eq
    (((realSwiftTdLayout_specHash.map1_vector.map1_field 1).map2_pair
      ((hv.map1_field 2).map2_pair ((hv.map1_field 3).map2_pair (he.map1_field 4)))).map1_iso
      0x5253534153544154)
    (by decide)

@[expose] def realSwiftSarsaSchemaTag : UInt64 := 0xfd583d2f7e91e273

@[expose] def realSwiftSarsaEnvelopeSpec (dim : Nat) (maxActions : Word.Count)
    (fits : realSwiftSarsaMaxBytes dim maxActions.word.toNat < 2 ^ 32) :
    Checkpoint.EnvelopeSpec where
  familyId := realSwiftSarsaFamilyId
  version := realSwiftSarsaVersion
  schemaTag := realSwiftSarsaSchemaTag
  layout := realSwiftSarsaLayout
  layoutExact := realSwiftSarsaLayout_specHash.toLayoutExact _ _ _ (by decide)
  maxPayloadBytes := realSwiftSarsaMaxBytes dim maxActions.word.toNat
  maxPayloadFits := fits

def realSwiftSarsaEnvelopeFormat (cfg : RealSwiftSarsaConfig) (dim : Nat)
    (maxActions : Word.Count)
    (fits : realSwiftSarsaMaxBytes dim maxActions.word.toNat < 2 ^ 32) :
    Checkpoint.Format (RealSwiftSarsaState cfg dim maxActions) :=
  Checkpoint.taggedFormat (realSwiftSarsaEnvelopeSpec dim maxActions fits)
    (realSwiftSarsaFormat cfg dim maxActions)

def realSwiftSarsaEnvelopeFormat_boundedExact (cfg : RealSwiftSarsaConfig) (dim : Nat)
    (maxActions : Word.Count)
    (fits : realSwiftSarsaMaxBytes dim maxActions.word.toNat < 2 ^ 32) :
    (realSwiftSarsaEnvelopeFormat cfg dim maxActions fits).BoundedExact :=
  Checkpoint.taggedFormat_boundedExact (realSwiftSarsaEnvelopeSpec dim maxActions fits)
    (realSwiftSarsaFormat_boundedExact cfg dim maxActions)
    (by rw [realSwiftSarsaFormat_maxBytes]; exact Nat.le_refl _)
    (realSwiftSarsaFormat_layout_eq cfg dim maxActions).symm

@[expose] def dotReduceWork (κ : CostsOf RealTdSite) (dim : Nat) : Nat :=
  Library.finRange.control (κ CostSite.visit) dim +
    Library.foldl.work (κ CostSite.visit) dim (κ .dotTerm) + κ .scalarOp

@[expose] def firstLoopWork (κ : CostsOf RealTdSite) (dim : Nat) : Nat :=
  Library.vectorMap.work (κ CostSite.visit) dim (κ .firstElem)

@[expose] def secondLoopWork (κ : CostsOf RealTdSite) (dim : Nat) : Nat :=
  3 * dotReduceWork κ dim +
    Library.mapFinIdx.work (κ CostSite.visit) dim (κ .secondElem) + κ .scalarOp

def realSwiftTdStepWork (κ : CostsOf RealTdSite) (dim : Nat) : Nat :=
  dotReduceWork κ dim + κ .scalarOp + κ .traceCoeff + κ .traceCoeff + κ .scalarOp +
    firstLoopWork κ dim + secondLoopWork κ dim + κ .scalarOp

theorem streamingTraceStepCosted_within {dim : Nat} (κ : CostsOf RealTdSite)
    (gamma coeff : Binary32) (prevTrace features : Vector Binary32 dim) :
    (streamingTraceStepCosted gamma coeff prevTrace features).Within κ
      (Library.ofFn.work (κ CostSite.visit) dim (κ .dotTerm)) :=
  CostedWith.ofFn_within fun _ => CostedWith.op_within .dotTerm _ κ

theorem dotReduce64Costed_within {dim : Nat} (κ : CostsOf RealTdSite) (term : Fin dim → Binary64) :
    (dotReduce64Costed term).Within κ
      (Library.finRange.control (κ CostSite.visit) dim +
        Library.foldl.work (κ CostSite.visit) dim (κ .dotTerm)) := by
  unfold dotReduce64Costed
  apply CostedWith.bind_within (CostedWith.finRange_within dim κ)
  have hFold := CostedWith.foldl_within (κ := κ) (bound := κ .dotTerm)
    (init := Binary64.ofUInt64 0) (items := List.finRange dim)
    (step := fun acc idx => CostedWith.op .dotTerm (acc.add (term idx)))
    (fun _ _ _ => CostedWith.op_within .dotTerm _ κ)
  simpa only [CostedWith.finRange_val, List.length_finRange] using hFold

theorem dotReduce32Costed_within {dim : Nat} (κ : CostsOf RealTdSite) (term : Fin dim → Binary64) :
    (dotReduce32Costed term).Within κ (dotReduceWork κ dim) :=
  CostedWith.bind_within (dotReduce64Costed_within κ term) (CostedWith.op_within .scalarOp _ κ)

theorem RealSwiftTdState.predictCosted_within {cfg : RealSwiftTdConfig} {dim : Nat}
    (κ : CostsOf RealTdSite) (state : RealSwiftTdState cfg dim)
    (features : Vector Binary32 dim) :
    (state.predictCosted features).Within κ (dotReduceWork κ dim) :=
  dotReduce32Costed_within κ _

theorem RealSwiftTdState.firstLoopCosted_within {cfg : RealSwiftTdConfig} {dim : Nat}
    (κ : CostsOf RealTdSite) (state : RealSwiftTdState cfg dim)
    (delta vDelta traceDecay stepWeight : Binary32) :
    (state.firstLoopCosted delta vDelta traceDecay stepWeight).Within κ (firstLoopWork κ dim) := by
  unfold firstLoopCosted firstLoopWork
  have hMap := CostedWith.mapVector_within (κ := κ) (bound := κ .firstElem)
    (items := state.slots)
    (operation := fun slot =>
      CostedWith.op .firstElem (firstLoopSlot cfg delta vDelta traceDecay stepWeight slot))
    (fun _ _ => CostedWith.op_within .firstElem _ κ)
  refine (CostedWith.bind_within_all hMap fun _ => CostedWith.pure_within _ κ).mono
    (Nat.le_of_eq (Nat.add_zero _))

theorem RealSwiftTdState.secondLoopCosted_within {cfg : RealSwiftTdConfig} {dim : Nat}
    (κ : CostsOf RealTdSite) (state : RealSwiftTdState cfg dim)
    (features : Vector Binary32 dim) :
    (state.secondLoopCosted features).Within κ (secondLoopWork κ dim) := by
  unfold secondLoopCosted secondLoopWork rateSumCosted traceDotCosted vDeltaDotCosted
  refine (CostedWith.bind_within_all (dotReduce32Costed_within κ _) fun _ =>
    CostedWith.bind_within_all (dotReduce32Costed_within κ _) fun _ =>
    CostedWith.bind_within_all (dotReduce32Costed_within κ _) fun _ =>
    CostedWith.bind_within_all
      (CostedWith.mapFinIdx_within (κ := κ) (bound := κ .secondElem)
        (fun _ => CostedWith.op_within .secondElem _ κ)) fun _ =>
    CostedWith.op_within .scalarOp _ κ).mono (by omega)

theorem RealSwiftTdState.stepCosted_within {cfg : RealSwiftTdConfig} {dim : Nat}
    (κ : CostsOf RealTdSite) (state : RealSwiftTdState cfg dim)
    (features : Vector Binary32 dim) (reward gamma targetProb behaviorProb : Binary32)
    (mode : TraceMode) :
    (state.stepCosted features reward gamma targetProb behaviorProb mode).Within κ
      (realSwiftTdStepWork κ dim) := by
  unfold stepCosted realSwiftTdStepWork
  refine (CostedWith.bind_within_all (state.predictCosted_within κ features) fun _ =>
    CostedWith.bind_within_all (CostedWith.op_within .scalarOp _ κ) fun _ =>
    CostedWith.bind_within_all (CostedWith.op_within .traceCoeff _ κ) fun _ =>
    CostedWith.bind_within_all (CostedWith.op_within .traceCoeff _ κ) fun _ =>
    CostedWith.bind_within_all (CostedWith.op_within .scalarOp _ κ) fun _ =>
    CostedWith.bind_within_all (state.firstLoopCosted_within κ _ _ _ _) fun afterFirst =>
    CostedWith.bind_within_all (afterFirst.secondLoopCosted_within κ features) fun _ =>
    CostedWith.op_within .scalarOp _ κ).mono (by omega)

theorem RealSwiftTdState.stepCosted_unit_linear {cfg : RealSwiftTdConfig} {dim : Nat}
    (state : RealSwiftTdState cfg dim) (features : Vector Binary32 dim)
    (reward gamma targetProb behaviorProb : Binary32) (mode : TraceMode) :
    (state.stepCosted features reward gamma targetProb behaviorProb mode).Within (fun _ => 1)
      (16 * dim + 20) := by
  refine (state.stepCosted_within (fun _ => 1)
    features reward gamma targetProb behaviorProb mode).mono ?_
  simp only [realSwiftTdStepWork, dotReduceWork, firstLoopWork, secondLoopWork,
    Library.work, Library.control, Library.passes]
  omega

end Acorn.RealSwiftTd

end
