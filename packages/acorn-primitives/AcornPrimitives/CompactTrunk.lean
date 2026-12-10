module

public import AcornContracts.Admission
public import AcornContracts.Arithmetic
public import AcornContracts.Constants
public import AcornContracts.Conversion
public import AcornContracts.Cost
public import AcornContracts.Envelope
public import AcornContracts.Format
public import AcornContracts.Poly
public import AcornContracts.Portable
public import AcornContracts.Rng

public section

namespace Acorn.CompactTrunk

inductive TrunkSite where
  | visit
  | compare
  | read
  | rmsTerm
  | rmsScale
  | dotTerm
  | activation
  | traceTerm
  | obgdScale
  | weightUpdate
  | utilityTerm
  | cbpSelect
  | cbpReplace
  | stepClose
  deriving DecidableEq, Repr

instance : CostSite TrunkSite where
  visit := .visit
  compare := .compare
  read := .read

@[expose] def abs32 (x : Binary32) : Binary32 := ⟨x.bits &&& 0x7fffffff⟩

@[expose] def zero64 : Binary64 := ⟨0⟩

@[expose] def one64 : Binary64 := ⟨0x3ff0000000000000⟩

@[expose] def two64 : Binary64 := ⟨0x4000000000000000⟩

@[expose] def rmsScaleThreshold64 : Binary64 := ⟨0x4770000000000000⟩

@[expose] def rmsDownScale64 : Binary64 := ⟨0x35f0000000000000⟩

@[expose] def rmsUpScale64 : Binary64 := ⟨0x44f0000000000000⟩

@[expose] def maxDim : Nat := 8192

@[expose] def rmsEpsRange : Interval32 where
  lower := ⟨0x2e800000⟩
  upper := .one
  lowerFinite := by decide
  upperFinite := by decide
  ordered := by decide

@[expose] def unitRange : Interval32 where
  lower := .zero
  upper := .one
  lowerFinite := by decide
  upperFinite := by decide
  ordered := by decide

@[expose] def kappaRange : Interval32 where
  lower := .one
  upper := ⟨0x44800000⟩
  lowerFinite := by decide
  upperFinite := by decide
  ordered := by decide

def initScaleRange : Interval32 where
  lower := .zero
  upper := ⟨0x41800000⟩
  lowerFinite := by decide
  upperFinite := by decide
  ordered := by decide

@[expose] def weightDomain : Symmetric32 where
  range :=
    { lower := ⟨0xc7800000⟩
      upper := ⟨0x47800000⟩
      lowerFinite := by decide
      upperFinite := by decide
      ordered := by decide }
  symmetric := by decide
  zeroLegal := by decide

@[expose] def utilityRange : Interval32 where
  lower := .zero
  upper := ⟨0x5f800000⟩
  lowerFinite := by decide
  upperFinite := by decide
  ordered := by decide

abbrev RmsEps32 := Bounded32 rmsEpsRange
abbrev UnitRate32 := Bounded32 unitRange
abbrev ObGDKappa32 := Bounded32 kappaRange
abbrev InitScale32 := Bounded32 initScaleRange
abbrev Weight32 := Bounded32 weightDomain.range
abbrev Utility32 := Bounded32 utilityRange

@[expose] def zeroWeight : Weight32 := ⟨.zero, weightDomain.zeroLegal⟩

@[expose] def zeroUtility : Utility32 := ⟨.zero, by decide⟩

@[expose] def zeroUnitRate : UnitRate32 := ⟨.zero, by decide⟩

@[expose] def defaultRmsEps : RmsEps32 := ⟨⟨Acorn.Constants.epsilon1e5Bits⟩, by decide⟩

@[expose] def defaultKappa : ObGDKappa32 := ⟨⟨0x40000000⟩, by decide⟩

@[expose] def defaultInitScale : InitScale32 := ⟨⟨0x3dcccccd⟩, by decide⟩

@[expose] def defaultStepSize : UnitRate32 := ⟨⟨0x3c23d70a⟩, by decide⟩

@[expose] def defaultTraceDecay : UnitRate32 := ⟨⟨0x3f4ccccd⟩, by decide⟩

@[expose] def defaultUtilityDecay : UnitRate32 := ⟨⟨Acorn.Constants.gamma99Bits⟩, by decide⟩

@[expose] def defaultReplacementRate : UnitRate32 := ⟨⟨Acorn.Constants.alphaInit1e4Bits⟩, by decide⟩

inductive Activation where
  | tanh
  | sigmoid
  deriving DecidableEq, Repr

@[expose] def Activation.apply : Activation → Binary32 → Binary32
  | .tanh, x => Portable.tanh x
  | .sigmoid, x => Portable.sigmoid x

@[expose] def Activation.derivativeOfOutput : Activation → Binary32 → Binary32
  | .tanh, h =>
    let w := Conversion.widen h
    Conversion.narrow (one64.sub (w.mul w))
  | .sigmoid, h =>
    let w := Conversion.widen h
    Conversion.narrow (w.mul (one64.sub w))

structure Shape where
  inputDim : Nat
  hiddenDim : Nat
  outputDim : Nat
  inputPos : 0 < inputDim
  hiddenPos : 0 < hiddenDim
  outputPos : 0 < outputDim
  inputBound : inputDim ≤ maxDim
  hiddenBound : hiddenDim ≤ maxDim
  outputBound : outputDim ≤ maxDim
  deriving DecidableEq

@[expose] def Shape.paramCount (shape : Shape) : Nat :=
  shape.hiddenDim * shape.inputDim + shape.hiddenDim +
    shape.outputDim * shape.hiddenDim + shape.outputDim

theorem Shape.inputDim_le_paramCount (shape : Shape) :
    shape.inputDim ≤ shape.paramCount := by
  have hh := shape.hiddenPos
  have hmul : shape.inputDim ≤ shape.hiddenDim * shape.inputDim :=
    Nat.le_trans (Nat.le_of_eq (Nat.one_mul shape.inputDim).symm)
      (Nat.mul_le_mul_right shape.inputDim hh)
  unfold Shape.paramCount
  omega

theorem Shape.hiddenDim_le_paramCount (shape : Shape) :
    shape.hiddenDim ≤ shape.paramCount := by
  unfold Shape.paramCount
  omega

theorem Shape.outputDim_le_paramCount (shape : Shape) :
    shape.outputDim ≤ shape.paramCount := by
  unfold Shape.paramCount
  omega

structure Config where
  activation : Activation
  rmsEps : RmsEps32
  stepSize : UnitRate32
  traceDecay : UnitRate32
  obgdKappa : ObGDKappa32
  utilityDecay : UnitRate32
  replacementRate : UnitRate32
  maturityThreshold : UInt64
  initScale : InitScale32
  deriving DecidableEq

@[expose] def Config.default : Config where
  activation := .tanh
  rmsEps := defaultRmsEps
  stepSize := defaultStepSize
  traceDecay := defaultTraceDecay
  obgdKappa := defaultKappa
  utilityDecay := defaultUtilityDecay
  replacementRate := defaultReplacementRate
  maturityThreshold := 100
  initScale := defaultInitScale

structure TrunkState (shape : Shape) where
  wIn : Vector (Vector Weight32 shape.inputDim) shape.hiddenDim
  bHidden : Vector Weight32 shape.hiddenDim
  wOut : Vector (Vector Weight32 shape.hiddenDim) shape.outputDim
  bOut : Vector Weight32 shape.outputDim
  eIn : Vector (Vector Weight32 shape.inputDim) shape.hiddenDim
  eBias : Vector Weight32 shape.hiddenDim
  eOut : Vector (Vector Weight32 shape.hiddenDim) shape.outputDim
  eOutBias : Vector Weight32 shape.outputDim
  utility : Vector Utility32 shape.hiddenDim
  age : Vector UInt64 shape.hiddenDim
  replacementAcc : UnitRate32
  rng : Rng.Xoshiro256
  rngNonzero : rng ≠ .zero
  deriving DecidableEq

structure ForwardCache (shape : Shape) where
  xNorm : Vector Binary32 shape.inputDim
  hidden : Vector Binary32 shape.hiddenDim
  output : Vector Binary32 shape.outputDim
  deriving DecidableEq

structure StepOutput (shape : Shape) where
  output : Vector Binary32 shape.outputDim
  hidden : Vector Binary32 shape.hiddenDim
  alphaEff : Binary32
  replacedUnit : Option (Fin shape.hiddenDim)
  deriving DecidableEq

@[expose] def satIncU64 (value : UInt64) : UInt64 :=
  if value == 0xffffffffffffffff then value else value + 1

def sampleWeightOfWord (scale : InitScale32) (word : UInt64) : Weight32 :=
  let frac := (Rng.Fraction53.ofWord word).toBinary64
  let centered := (frac.mul two64).sub one64
  let scaled := centered.mul (Conversion.widen scale.value)
  Bounded32.projectSymmetric weightDomain (Conversion.narrow scaled)

private theorem bind_within' {α β : Type} {first : CostedWith TrunkSite α}
    {next : α → CostedWith TrunkSite β} {κ : CostsOf TrunkSite} {a b : Nat}
    (h1 : first.Within κ a) (h2 : (next first.val).Within κ b) :
    (CostedWith.bind first next).Within κ (a + b) := by
  rw [← CostedWith.bind_eq]
  exact CostedWith.bind_within h1 h2

private theorem foldlFinRange_within {α : Type} {n : Nat}
    (step : α → Fin n → CostedWith TrunkSite α) (init : α)
    (κ : CostsOf TrunkSite) (bound : Nat)
    (each : ∀ acc (i : Fin n), (step acc i).Within κ bound) :
    (CostedWith.bind (CostedWith.finRange n) (CostedWith.foldl step init)).Within κ
      (Library.finRange.control (κ .visit) n + Library.foldl.work (κ .visit) n bound) := by
  refine bind_within' (CostedWith.finRange_within n κ) ?_
  rw [CostedWith.finRange_val]
  have hFold := CostedWith.foldl_within (step := step) (init := init) (items := List.finRange n)
    (κ := κ) (bound := bound) (fun acc i _ => each acc i)
  rw [List.length_finRange] at hFold
  exact hFold

def drawWeightsListCosted (scale : InitScale32) :
    (count : Nat) → Rng.Xoshiro256 → CostedWith TrunkSite (List Weight32 × Rng.Xoshiro256)
  | 0, rng => CostedWith.pure ([], rng)
  | count + 1, rng =>
    CostedWith.bind (CostedWith.op .cbpReplace rng.next) fun pair =>
      CostedWith.bind (drawWeightsListCosted scale count pair.2) fun rest =>
        CostedWith.pure (sampleWeightOfWord scale pair.1 :: rest.1, rest.2)

theorem drawWeightsListCosted_length (scale : InitScale32) (count : Nat) (rng : Rng.Xoshiro256) :
    (drawWeightsListCosted scale count rng).val.1.length = count := by
  induction count generalizing rng with
  | zero =>
    simp only [drawWeightsListCosted, CostedWith.pure_val, List.length_nil]
  | succ count ih =>
    simp only [drawWeightsListCosted, ← CostedWith.bind_eq, CostedWith.bind_val,
      CostedWith.op_val, CostedWith.pure_val, List.length_cons, ih]

theorem drawWeightsListCosted_rng (scale : InitScale32) (count : Nat) (rng : Rng.Xoshiro256) :
    (drawWeightsListCosted scale count rng).val.2 = Rng.advance count rng := by
  induction count generalizing rng with
  | zero =>
    simp only [drawWeightsListCosted, CostedWith.pure_val, Rng.advance]
  | succ count ih =>
    simp only [drawWeightsListCosted, ← CostedWith.bind_eq, CostedWith.bind_val,
      CostedWith.op_val, CostedWith.pure_val, Rng.advance, ih]

theorem drawWeightsListCosted_within (scale : InitScale32) (count : Nat) (rng : Rng.Xoshiro256)
    (κ : CostsOf TrunkSite) :
    (drawWeightsListCosted scale count rng).Within κ (count * κ .cbpReplace) := by
  induction count generalizing rng with
  | zero =>
    unfold drawWeightsListCosted
    simpa only [Nat.zero_mul] using CostedWith.pure_within ([], rng) κ
  | succ count ih =>
    unfold drawWeightsListCosted
    have hAll :
        (CostedWith.bind (CostedWith.op .cbpReplace rng.next) fun pair =>
          CostedWith.bind (drawWeightsListCosted scale count pair.2) fun rest =>
            CostedWith.pure (sampleWeightOfWord scale pair.1 :: rest.1, rest.2)).Within κ
              (κ .cbpReplace + (count * κ .cbpReplace + 0)) := by
      refine bind_within' (CostedWith.op_within .cbpReplace rng.next κ) ?_
      rw [CostedWith.op_val]
      exact bind_within' (ih rng.next.2) (CostedWith.pure_within _ κ)
    refine hAll.mono ?_
    rw [Nat.add_zero, Nat.succ_mul, Nat.add_comm]
    exact Nat.le_refl _

def drawWeightsCosted (scale : InitScale32) (count : Nat) (rng : Rng.Xoshiro256) :
    CostedWith TrunkSite (Vector Weight32 count × Rng.Xoshiro256) :=
  CostedWith.bind (CostedWith.attach (drawWeightsListCosted scale count rng)) fun res =>
    CostedWith.pure
      (⟨res.val.1.toArray, by
          have hLen := drawWeightsListCosted_length scale count rng
          rw [← res.property] at hLen
          simpa using hLen⟩,
        res.val.2)

def drawWeights (scale : InitScale32) (count : Nat) (rng : Rng.Xoshiro256) :
    Vector Weight32 count × Rng.Xoshiro256 :=
  (drawWeightsCosted scale count rng).val

theorem drawWeights_rng (scale : InitScale32) (count : Nat) (rng : Rng.Xoshiro256) :
    (drawWeights scale count rng).2 = Rng.advance count rng := by
  simpa only [drawWeights, drawWeightsCosted, ← CostedWith.bind_eq, CostedWith.bind_val,
    CostedWith.attach_val, CostedWith.pure_val] using drawWeightsListCosted_rng scale count rng

theorem drawWeightsCosted_within (scale : InitScale32) (count : Nat) (rng : Rng.Xoshiro256)
    (κ : CostsOf TrunkSite) :
    (drawWeightsCosted scale count rng).Within κ (count * κ .cbpReplace) := by
  unfold drawWeightsCosted
  refine (bind_within'
    (CostedWith.attach_within (drawWeightsListCosted_within scale count rng κ)) ?_).mono
      (Nat.le_of_eq (Nat.add_zero _))
  exact CostedWith.pure_within _ κ

private def drawMatrixRows (scale : InitScale32) (cols : Nat) :
    (rows : Nat) → Rng.Xoshiro256 → List (Vector Weight32 cols) × Rng.Xoshiro256
  | 0, rng => ([], rng)
  | rows + 1, rng =>
    let (row, rng₁) := drawWeights scale cols rng
    let (tail, rng₂) := drawMatrixRows scale cols rows rng₁
    (row :: tail, rng₂)

private theorem drawMatrixRows_length (scale : InitScale32) (cols rows : Nat) (rng : Rng.Xoshiro256) :
    (drawMatrixRows scale cols rows rng).1.length = rows := by
  induction rows generalizing rng with
  | zero => rfl
  | succ rows ih => simp [drawMatrixRows, ih]

private theorem drawMatrixRows_rng (scale : InitScale32) (cols rows : Nat) (rng : Rng.Xoshiro256) :
    (drawMatrixRows scale cols rows rng).2 = Rng.advance (rows * cols) rng := by
  induction rows generalizing rng with
  | zero => simp [drawMatrixRows, Rng.advance]
  | succ rows ih =>
    simp only [drawMatrixRows, ih, drawWeights_rng, ← Rng.advance_add, Nat.succ_mul, Nat.add_comm]

def TrunkState.initial (shape : Shape) (scale : InitScale32) (seed : UInt64) :
    TrunkState shape :=
  let rng0 := Rng.Xoshiro256.seed seed
  let drawn := drawMatrixRows scale shape.inputDim shape.hiddenDim rng0
  let wIn : Vector (Vector Weight32 shape.inputDim) shape.hiddenDim :=
    ⟨drawn.1.toArray, by simpa using drawMatrixRows_length scale shape.inputDim shape.hiddenDim rng0⟩
  let zeroIn := Vector.replicate shape.hiddenDim (Vector.replicate shape.inputDim zeroWeight)
  let zeroHidden := Vector.replicate shape.hiddenDim zeroWeight
  let zeroOutMat := Vector.replicate shape.outputDim (Vector.replicate shape.hiddenDim zeroWeight)
  let zeroOut := Vector.replicate shape.outputDim zeroWeight
  { wIn := wIn
    bHidden := zeroHidden
    wOut := zeroOutMat
    bOut := zeroOut
    eIn := zeroIn
    eBias := zeroHidden
    eOut := zeroOutMat
    eOutBias := zeroOut
    utility := Vector.replicate shape.hiddenDim zeroUtility
    age := Vector.replicate shape.hiddenDim 0
    replacementAcc := zeroUnitRate
    rng := drawn.2
    rngNonzero := by
      dsimp only [drawn]
      rw [drawMatrixRows_rng]
      exact Rng.advance_nonzero _ _ (Rng.seed_nonzero seed) }

theorem TrunkState.initial_rng_nonzero (shape : Shape) (scale : InitScale32) (seed : UInt64) :
    (TrunkState.initial shape scale seed).rng ≠ .zero :=
  (TrunkState.initial shape scale seed).rngNonzero

@[expose] def rmsSumSq64Step (acc : Binary64) (x : Binary32) : Binary64 :=
  let w := Conversion.widen x
  acc.add (w.mul w)

def rmsSumSq64Costed {d : Nat} (x : Vector Binary32 d) : CostedWith TrunkSite Binary64 :=
  CostedWith.bind (CostedWith.finRange d) fun indices =>
    CostedWith.foldl (fun acc i => CostedWith.op .rmsTerm (rmsSumSq64Step acc x[i])) zero64 indices

@[expose] def rmsSumSq64 {d : Nat} (x : Vector Binary32 d) : Binary64 :=
  (List.finRange d).foldl (fun acc i => rmsSumSq64Step acc x[i]) zero64

theorem rmsSumSq64Costed_val {d : Nat} (x : Vector Binary32 d) :
    (rmsSumSq64Costed x).val = rmsSumSq64 x := by
  simp only [rmsSumSq64Costed, rmsSumSq64, ← CostedWith.bind_eq, CostedWith.bind_val,
    CostedWith.finRange_val, CostedWith.foldl_val, CostedWith.op_val]

@[expose] def rmsMeanSqPlusEps64 {d : Nat} (x : Vector Binary32 d) (_ : 0 < d)
    (eps : RmsEps32) : Binary64 :=
  let sumSq := rmsSumSq64 x
  let meanSq := sumSq.div (Binary64.ofUInt64 d.toUInt64)
  meanSq.add (Conversion.widen eps.value)

@[expose] def rmsDenomOfRad64 (rad64 : Binary64) : Binary64 :=
  if rad64.less rmsScaleThreshold64 then
    Conversion.widen (Portable.sqrt (Conversion.narrow rad64))
  else
    let scaled := rad64.mul rmsDownScale64
    let s32 := Portable.sqrt (Conversion.narrow scaled)
    (Conversion.widen s32).mul rmsUpScale64

@[expose] def rmsDenom64 {d : Nat} (x : Vector Binary32 d) (hd : 0 < d)
    (eps : RmsEps32) : Binary64 :=
  rmsDenomOfRad64 (rmsMeanSqPlusEps64 x hd eps)

def rmsNormCosted {d : Nat} (x : Vector Binary32 d) (_ : 0 < d) (eps : RmsEps32) :
    CostedWith TrunkSite (Vector Binary32 d) :=
  CostedWith.bind (rmsSumSq64Costed x) fun sumSq =>
    let meanSq := sumSq.div (Binary64.ofUInt64 d.toUInt64)
    let rad64 := meanSq.add (Conversion.widen eps.value)
    CostedWith.bind (CostedWith.op .rmsScale (rmsDenomOfRad64 rad64)) fun denom =>
      CostedWith.ofFn fun i =>
        CostedWith.op .rmsTerm (Conversion.narrow ((Conversion.widen x[i]).div denom))

@[expose] def rmsNorm {d : Nat} (x : Vector Binary32 d) (hd : 0 < d) (eps : RmsEps32) :
    Vector Binary32 d :=
  let denom := rmsDenom64 x hd eps
  Vector.ofFn fun i => Conversion.narrow ((Conversion.widen x[i]).div denom)

theorem rmsNormCosted_val {d : Nat} (x : Vector Binary32 d) (hd : 0 < d) (eps : RmsEps32) :
    (rmsNormCosted x hd eps).val = rmsNorm x hd eps := by
  simp only [rmsNormCosted, rmsNorm, rmsDenom64, rmsMeanSqPlusEps64, ← CostedWith.bind_eq,
    CostedWith.bind_val, rmsSumSq64Costed_val, CostedWith.op_val, CostedWith.ofFn_val]

@[expose] def dot64Step (acc : Binary64) (w : Weight32) (x : Binary32) : Binary64 :=
  if w.value.magnitudeEq 0 then acc
  else acc.add ((Conversion.widen w.value).mul (Conversion.widen x))

def dot64Costed {d : Nat} (weights : Vector Weight32 d) (x : Vector Binary32 d) :
    CostedWith TrunkSite Binary64 :=
  CostedWith.bind (CostedWith.finRange d) fun indices =>
    CostedWith.foldl (fun acc i => CostedWith.op .dotTerm (dot64Step acc weights[i] x[i]))
      zero64 indices

@[expose] def dot64 {d : Nat} (weights : Vector Weight32 d) (x : Vector Binary32 d) : Binary64 :=
  (List.finRange d).foldl (fun acc i => dot64Step acc weights[i] x[i]) zero64

theorem dot64Costed_val {d : Nat} (weights : Vector Weight32 d) (x : Vector Binary32 d) :
    (dot64Costed weights x).val = dot64 weights x := by
  simp only [dot64Costed, dot64, ← CostedWith.bind_eq, CostedWith.bind_val,
    CostedWith.finRange_val, CostedWith.foldl_val, CostedWith.op_val]

@[expose] def forwardWithCacheCosted {shape : Shape} (config : Config) (state : TrunkState shape)
    (x : Vector Binary32 shape.inputDim) : CostedWith TrunkSite (ForwardCache shape) :=
  CostedWith.bind (rmsNormCosted x shape.inputPos config.rmsEps) fun xNorm =>
    CostedWith.bind
      (CostedWith.ofFn fun i : Fin shape.hiddenDim =>
        CostedWith.bind (dot64Costed state.wIn[i] xNorm) fun acc =>
          let pre := Conversion.narrow (acc.add (Conversion.widen state.bHidden[i].value))
          CostedWith.op .activation (config.activation.apply pre))
      fun hidden =>
        CostedWith.bind
          (CostedWith.ofFn fun k : Fin shape.outputDim =>
            CostedWith.bind (dot64Costed state.wOut[k] hidden) fun acc =>
              CostedWith.op .dotTerm
                (Conversion.narrow (acc.add (Conversion.widen state.bOut[k].value))))
          fun output =>
            CostedWith.pure ⟨xNorm, hidden, output⟩

@[expose] def forwardWithCache {shape : Shape} (config : Config) (state : TrunkState shape)
    (x : Vector Binary32 shape.inputDim) : ForwardCache shape :=
  let xNorm := rmsNorm x shape.inputPos config.rmsEps
  let hidden := Vector.ofFn fun i : Fin shape.hiddenDim =>
    let acc := dot64 state.wIn[i] xNorm
    let pre := Conversion.narrow (acc.add (Conversion.widen state.bHidden[i].value))
    config.activation.apply pre
  let output := Vector.ofFn fun k : Fin shape.outputDim =>
    let acc := dot64 state.wOut[k] hidden
    Conversion.narrow (acc.add (Conversion.widen state.bOut[k].value))
  ⟨xNorm, hidden, output⟩

theorem forwardWithCacheCosted_val {shape : Shape} (config : Config) (state : TrunkState shape)
    (x : Vector Binary32 shape.inputDim) :
    (forwardWithCacheCosted config state x).val = forwardWithCache config state x := by
  simp only [forwardWithCacheCosted, forwardWithCache, ← CostedWith.bind_eq, CostedWith.bind_val,
    rmsNormCosted_val, CostedWith.ofFn_val, dot64Costed_val, CostedWith.op_val,
    CostedWith.pure_val]

@[expose] def forward {shape : Shape} (config : Config) (state : TrunkState shape)
    (x : Vector Binary32 shape.inputDim) : Vector Binary32 shape.outputDim :=
  (forwardWithCache config state x).output

@[expose] def l1Sum64Step (acc : Binary64) (w : Weight32) : Binary64 :=
  acc.add (Conversion.widen (abs32 w.value))

def vectorL1Costed {n : Nat} (init : Binary64) (values : Vector Weight32 n) :
    CostedWith TrunkSite Binary64 :=
  CostedWith.bind (CostedWith.finRange n) fun indices =>
    CostedWith.foldl (fun acc i => CostedWith.op .traceTerm (l1Sum64Step acc values[i]))
      init indices

@[expose] def vectorL1 {n : Nat} (init : Binary64) (values : Vector Weight32 n) : Binary64 :=
  (List.finRange n).foldl (fun acc i => l1Sum64Step acc values[i]) init

theorem vectorL1Costed_val {n : Nat} (init : Binary64) (values : Vector Weight32 n) :
    (vectorL1Costed init values).val = vectorL1 init values := by
  simp only [vectorL1Costed, vectorL1, ← CostedWith.bind_eq, CostedWith.bind_val,
    CostedWith.finRange_val, CostedWith.foldl_val, CostedWith.op_val]

def matrixL1Costed {rows cols : Nat} (init : Binary64)
    (mat : Vector (Vector Weight32 cols) rows) : CostedWith TrunkSite Binary64 :=
  CostedWith.bind (CostedWith.finRange rows) fun indices =>
    CostedWith.foldl (fun acc r => vectorL1Costed acc mat[r]) init indices

@[expose] def matrixL1 {rows cols : Nat} (init : Binary64)
    (mat : Vector (Vector Weight32 cols) rows) : Binary64 :=
  (List.finRange rows).foldl (fun acc r => vectorL1 acc mat[r]) init

theorem matrixL1Costed_val {rows cols : Nat} (init : Binary64)
    (mat : Vector (Vector Weight32 cols) rows) :
    (matrixL1Costed init mat).val = matrixL1 init mat := by
  simp only [matrixL1Costed, matrixL1, ← CostedWith.bind_eq, CostedWith.bind_val,
    CostedWith.finRange_val, CostedWith.foldl_val, vectorL1Costed_val]

def tracesL1Costed {shape : Shape}
    (eIn : Vector (Vector Weight32 shape.inputDim) shape.hiddenDim)
    (eBias : Vector Weight32 shape.hiddenDim)
    (eOut : Vector (Vector Weight32 shape.hiddenDim) shape.outputDim)
    (eOutBias : Vector Weight32 shape.outputDim) : CostedWith TrunkSite Binary64 :=
  CostedWith.bind (matrixL1Costed zero64 eIn) fun s1 =>
    CostedWith.bind (vectorL1Costed s1 eBias) fun s2 =>
      CostedWith.bind (matrixL1Costed s2 eOut) fun s3 =>
        vectorL1Costed s3 eOutBias

@[expose] def tracesL1 {shape : Shape}
    (eIn : Vector (Vector Weight32 shape.inputDim) shape.hiddenDim)
    (eBias : Vector Weight32 shape.hiddenDim)
    (eOut : Vector (Vector Weight32 shape.hiddenDim) shape.outputDim)
    (eOutBias : Vector Weight32 shape.outputDim) : Binary64 :=
  vectorL1 (matrixL1 (vectorL1 (matrixL1 zero64 eIn) eBias) eOut) eOutBias

theorem tracesL1Costed_val {shape : Shape}
    (eIn : Vector (Vector Weight32 shape.inputDim) shape.hiddenDim)
    (eBias : Vector Weight32 shape.hiddenDim)
    (eOut : Vector (Vector Weight32 shape.hiddenDim) shape.outputDim)
    (eOutBias : Vector Weight32 shape.outputDim) :
    (tracesL1Costed eIn eBias eOut eOutBias).val = tracesL1 eIn eBias eOut eOutBias := by
  simp only [tracesL1Costed, tracesL1, ← CostedWith.bind_eq, CostedWith.bind_val,
    matrixL1Costed_val, vectorL1Costed_val]

@[expose] def stateTraceL1 {shape : Shape} (state : TrunkState shape) : Binary64 :=
  tracesL1 state.eIn state.eBias state.eOut state.eOutBias

@[expose] def obgdEffectiveStep64 (alpha kappa delta : Binary32) (traceL1 : Binary64) : Binary64 :=
  if !alpha.Finite || !kappa.Finite || !delta.Finite || !traceL1.Finite then
    zero64
  else if alpha.less .zero || kappa.less .one || traceL1.less zero64 then
    zero64
  else
    let absDelta := Conversion.widen (abs32 delta)
    let zPlusOne := traceL1.add one64
    let scaled := (Conversion.widen kappa).mul (absDelta.mul zPlusOne)
    let denom := if one64.less scaled then scaled else one64
    (Conversion.widen alpha).div denom

@[expose] def obgdEffectiveStep (alpha : UnitRate32) (kappa : ObGDKappa32) (delta : Binary32)
    (traceL1 : Binary64) : Binary32 :=
  Conversion.narrow (obgdEffectiveStep64 alpha.value kappa.value delta traceL1)

@[expose] def obgdSignedScale64 (alpha : UnitRate32) (kappa : ObGDKappa32) (delta : Binary32)
    (traceL1 : Binary64) : Binary64 :=
  if !delta.Finite then zero64
  else (obgdEffectiveStep64 alpha.value kappa.value delta traceL1).mul (Conversion.widen delta)

@[expose] def updateTraceWord (decay64 : Binary64) (trace : Weight32) (grad64 : Binary64) :
    Weight32 :=
  let next := (decay64.mul (Conversion.widen trace.value)).add grad64
  Bounded32.projectSymmetric weightDomain (Conversion.narrow next)

@[expose] def updateWeightWord (signedScale64 : Binary64) (weight trace : Weight32) : Weight32 :=
  let next := (Conversion.widen weight.value).add (signedScale64.mul (Conversion.widen trace.value))
  Bounded32.projectSymmetric weightDomain (Conversion.narrow next)

@[expose] def zeroOutgoing {shape : Shape} (state : TrunkState shape)
    (unit : Fin shape.hiddenDim) : TrunkState shape :=
  { state with
    wOut := Vector.ofFn fun k => state.wOut[k].set unit.val zeroWeight unit.isLt }

def replaceUnitCosted {shape : Shape} (state : TrunkState shape) (unit : Fin shape.hiddenDim)
    (scale : InitScale32) : CostedWith TrunkSite (TrunkState shape) :=
  CostedWith.bind (CostedWith.attach (drawWeightsCosted scale shape.inputDim state.rng)) fun drawn =>
    CostedWith.bind
      (CostedWith.ofFn fun k : Fin shape.outputDim =>
        CostedWith.op .cbpReplace (state.wOut[k].set unit.val zeroWeight unit.isLt))
      fun newWOut =>
        CostedWith.bind
          (CostedWith.ofFn fun k : Fin shape.outputDim =>
            CostedWith.op .cbpReplace (state.eOut[k].set unit.val zeroWeight unit.isLt))
          fun newEOut =>
            CostedWith.bind (CostedWith.replicate shape.inputDim zeroWeight) fun zeroRow =>
              CostedWith.op .cbpReplace
                { state with
                  wIn := state.wIn.set unit.val drawn.val.1 unit.isLt
                  bHidden := state.bHidden.set unit.val zeroWeight unit.isLt
                  wOut := newWOut
                  eIn := state.eIn.set unit.val zeroRow unit.isLt
                  eBias := state.eBias.set unit.val zeroWeight unit.isLt
                  eOut := newEOut
                  utility := state.utility.set unit.val zeroUtility unit.isLt
                  age := state.age.set unit.val 0 unit.isLt
                  rng := drawn.val.2
                  rngNonzero := by
                    have hEq : drawn.val = drawWeights scale shape.inputDim state.rng :=
                      drawn.property
                    rw [hEq, drawWeights_rng]
                    exact Rng.advance_nonzero shape.inputDim state.rng state.rngNonzero }

@[expose] def replaceUnit {shape : Shape} (state : TrunkState shape) (unit : Fin shape.hiddenDim)
    (scale : InitScale32) : TrunkState shape :=
  let drawn := drawWeights scale shape.inputDim state.rng
  { state with
    wIn := state.wIn.set unit.val drawn.1 unit.isLt
    bHidden := state.bHidden.set unit.val zeroWeight unit.isLt
    wOut := Vector.ofFn fun k => state.wOut[k].set unit.val zeroWeight unit.isLt
    eIn := state.eIn.set unit.val (Vector.replicate shape.inputDim zeroWeight) unit.isLt
    eBias := state.eBias.set unit.val zeroWeight unit.isLt
    eOut := Vector.ofFn fun k => state.eOut[k].set unit.val zeroWeight unit.isLt
    utility := state.utility.set unit.val zeroUtility unit.isLt
    age := state.age.set unit.val 0 unit.isLt
    rng := drawn.2
    rngNonzero := by
      dsimp only [drawn]
      rw [drawWeights_rng]
      exact Rng.advance_nonzero shape.inputDim state.rng state.rngNonzero }

theorem replaceUnitCosted_val {shape : Shape} (state : TrunkState shape)
    (unit : Fin shape.hiddenDim) (scale : InitScale32) :
    (replaceUnitCosted state unit scale).val = replaceUnit state unit scale := by
  simp only [replaceUnitCosted, replaceUnit, drawWeights, ← CostedWith.bind_eq,
    CostedWith.bind_val, CostedWith.attach_val, CostedWith.ofFn_val, CostedWith.op_val,
    CostedWith.replicate_val]

@[expose] def betterMatureCandidate {n : Nat} (threshold : UInt64)
    (utility : Vector Utility32 n) (age : Vector UInt64 n)
    (best : Option (Fin n)) (idx : Fin n) : Option (Fin n) :=
  if threshold ≤ age[idx] then
    match best with
    | none => some idx
    | some prev =>
      if (utility[idx]).value.less (utility[prev]).value then some idx else some prev
  else best

def selectLowestUtilityMatureCosted {n : Nat} (threshold : UInt64)
    (utility : Vector Utility32 n) (age : Vector UInt64 n) :
    CostedWith TrunkSite (Option (Fin n)) :=
  CostedWith.bind (CostedWith.finRange n) fun indices =>
    CostedWith.foldl
      (fun best idx => CostedWith.op .cbpSelect (betterMatureCandidate threshold utility age best idx))
      none indices

@[expose] def selectLowestUtilityMature {n : Nat} (threshold : UInt64)
    (utility : Vector Utility32 n) (age : Vector UInt64 n) : Option (Fin n) :=
  (List.finRange n).foldl (betterMatureCandidate threshold utility age) none

theorem selectLowestUtilityMatureCosted_val {n : Nat} (threshold : UInt64)
    (utility : Vector Utility32 n) (age : Vector UInt64 n) :
    (selectLowestUtilityMatureCosted threshold utility age).val =
      selectLowestUtilityMature threshold utility age := by
  simp only [selectLowestUtilityMatureCosted, selectLowestUtilityMature, ← CostedWith.bind_eq,
    CostedWith.bind_val, CostedWith.finRange_val, CostedWith.foldl_val, CostedWith.op_val]

def cbpStepCosted {shape : Shape} (config : Config) (state : TrunkState shape)
    (hidden : Vector Binary32 shape.hiddenDim) :
    CostedWith TrunkSite (TrunkState shape × Option (Fin shape.hiddenDim)) :=
  let decay64 := Conversion.widen config.utilityDecay.value
  let oneMinusDecay64 := one64.sub decay64
  CostedWith.bind
    (CostedWith.ofFn fun i : Fin shape.hiddenDim =>
      CostedWith.bind (CostedWith.finRange shape.outputDim) fun outIndices =>
        CostedWith.bind
          (CostedWith.foldl
            (fun acc k => CostedWith.op .utilityTerm
              (acc.add (Conversion.widen (abs32 state.wOut[k][i].value))))
            zero64 outIndices)
          fun outMag =>
            let instUtil := (Conversion.widen (abs32 hidden[i])).mul outMag
            let ema := (decay64.mul (Conversion.widen state.utility[i].value)).add
              (oneMinusDecay64.mul instUtil)
            CostedWith.op .utilityTerm (Bounded32.project utilityRange (Conversion.narrow ema)))
    fun newUtility =>
      CostedWith.bind
        (CostedWith.ofFn fun i : Fin shape.hiddenDim =>
          CostedWith.op .utilityTerm (satIncU64 state.age[i]))
        fun newAge =>
          CostedWith.bind (CostedWith.finRange shape.hiddenDim) fun hIndices =>
            CostedWith.bind
              (CostedWith.foldl
                (fun count i =>
                  CostedWith.op .cbpSelect
                    (if config.maturityThreshold ≤ newAge[i] then count + 1 else count))
                0 hIndices)
              fun eligibleCount =>
                let acc64 := (Conversion.widen state.replacementAcc.value).add
                  ((Conversion.widen config.replacementRate.value).mul
                    (Binary64.ofUInt64 eligibleCount.toUInt64))
                let agedState : TrunkState shape :=
                  { state with utility := newUtility, age := newAge }
                CostedWith.ite (!(acc64.less one64))
                  (fun _ =>
                    CostedWith.bind
                      (selectLowestUtilityMatureCosted config.maturityThreshold newUtility newAge)
                      fun selected =>
                        match selected with
                        | none =>
                          CostedWith.pure
                            ({ agedState with
                                replacementAcc := Bounded32.project unitRange
                                  (Conversion.narrow acc64) },
                              none)
                        | some unit =>
                          CostedWith.bind (replaceUnitCosted agedState unit config.initScale)
                            fun replaced =>
                              CostedWith.pure
                                ({ replaced with
                                    replacementAcc := Bounded32.project unitRange
                                      (Conversion.narrow (acc64.sub one64)) },
                                  some unit))
                  (fun _ =>
                    CostedWith.pure
                      ({ agedState with
                          replacementAcc := Bounded32.project unitRange (Conversion.narrow acc64) },
                        none))

def cbpStep {shape : Shape} (config : Config) (state : TrunkState shape)
    (hidden : Vector Binary32 shape.hiddenDim) :
    TrunkState shape × Option (Fin shape.hiddenDim) :=
  (cbpStepCosted config state hidden).val

theorem cbpStep_weights_unchanged_of_none {shape : Shape} (config : Config)
    (state : TrunkState shape) (hidden : Vector Binary32 shape.hiddenDim)
    (hNone : (cbpStep config state hidden).2 = none) :
    (cbpStep config state hidden).1.wIn = state.wIn ∧
      (cbpStep config state hidden).1.bHidden = state.bHidden ∧
      (cbpStep config state hidden).1.wOut = state.wOut ∧
      (cbpStep config state hidden).1.bOut = state.bOut := by
  unfold cbpStep cbpStepCosted at hNone ⊢
  simp only [← CostedWith.bind_eq, CostedWith.bind_val, CostedWith.ofFn_val,
    CostedWith.finRange_val, CostedWith.foldl_val, CostedWith.op_val, CostedWith.ite_val,
    selectLowestUtilityMatureCosted_val] at hNone ⊢
  split
  · rename_i hCond
    simp only [hCond, ↓reduceIte] at hNone
    cases hSel : selectLowestUtilityMature config.maturityThreshold
        (Vector.ofFn fun i : Fin shape.hiddenDim =>
          Bounded32.project utilityRange (Conversion.narrow
            (((Conversion.widen config.utilityDecay.value).mul
                (Conversion.widen state.utility[i].value)).add
              ((one64.sub (Conversion.widen config.utilityDecay.value)).mul
                ((Conversion.widen (abs32 hidden[i])).mul
                  ((List.finRange shape.outputDim).foldl
                    (fun acc k => acc.add (Conversion.widen (abs32 state.wOut[k][i].value)))
                    zero64))))))
        (Vector.ofFn fun i : Fin shape.hiddenDim => satIncU64 state.age[i]) with
    | none =>
      simp only [CostedWith.pure_val, and_self]
    | some chosen =>
      simp only [hSel, CostedWith.bind_val, CostedWith.pure_val] at hNone
      cases hNone
  · simp only [CostedWith.pure_val, and_self]

theorem cbpStep_weights_eq_replaceUnit_of_some {shape : Shape} (config : Config)
    (state : TrunkState shape) (hidden : Vector Binary32 shape.hiddenDim)
    (unit : Fin shape.hiddenDim)
    (hSome : (cbpStep config state hidden).2 = some unit) :
    (cbpStep config state hidden).1.wIn = (replaceUnit state unit config.initScale).wIn ∧
      (cbpStep config state hidden).1.bHidden = (replaceUnit state unit config.initScale).bHidden ∧
      (cbpStep config state hidden).1.wOut = (replaceUnit state unit config.initScale).wOut ∧
      (cbpStep config state hidden).1.bOut = (replaceUnit state unit config.initScale).bOut := by
  unfold cbpStep cbpStepCosted at hSome ⊢
  simp only [← CostedWith.bind_eq, CostedWith.bind_val, CostedWith.ofFn_val,
    CostedWith.finRange_val, CostedWith.foldl_val, CostedWith.op_val, CostedWith.ite_val,
    selectLowestUtilityMatureCosted_val] at hSome ⊢
  split
  · rename_i hCond
    simp only [hCond, ↓reduceIte] at hSome
    cases hSel : selectLowestUtilityMature config.maturityThreshold
        (Vector.ofFn fun i : Fin shape.hiddenDim =>
          Bounded32.project utilityRange (Conversion.narrow
            (((Conversion.widen config.utilityDecay.value).mul
                (Conversion.widen state.utility[i].value)).add
              ((one64.sub (Conversion.widen config.utilityDecay.value)).mul
                ((Conversion.widen (abs32 hidden[i])).mul
                  ((List.finRange shape.outputDim).foldl
                    (fun acc k => acc.add (Conversion.widen (abs32 state.wOut[k][i].value)))
                    zero64))))))
        (Vector.ofFn fun i : Fin shape.hiddenDim => satIncU64 state.age[i]) with
    | none =>
      simp only [hSel, CostedWith.pure_val] at hSome
      cases hSome
    | some chosen =>
      simp only [hSel, CostedWith.bind_val, CostedWith.pure_val, replaceUnitCosted_val] at hSome ⊢
      have hEq : chosen = unit := Option.some.inj hSome
      subst hEq
      exact ⟨rfl, rfl, rfl, rfl⟩
  · rename_i hCond
    simp only [hCond, CostedWith.pure_val] at hSome
    cases hSome

def stepCosted {shape : Shape} (config : Config) (state : TrunkState shape)
    (x : Vector Binary32 shape.inputDim) (outputGrad : Vector Binary32 shape.outputDim)
    (tdError : Binary32) : CostedWith TrunkSite (StepOutput shape × TrunkState shape) :=
  let decay64 := Conversion.widen config.traceDecay.value
  CostedWith.bind (forwardWithCacheCosted config state x) fun cache =>
    CostedWith.bind
      (CostedWith.ofFn fun k : Fin shape.outputDim =>
        CostedWith.op .traceTerm
          (updateTraceWord decay64 state.eOutBias[k] (Conversion.widen outputGrad[k])))
      fun eOutBias1 =>
        CostedWith.bind
          (CostedWith.ofFn fun k : Fin shape.outputDim =>
            CostedWith.ofFn fun i : Fin shape.hiddenDim =>
              let grad64 := (Conversion.widen outputGrad[k]).mul (Conversion.widen cache.hidden[i])
              CostedWith.op .traceTerm (updateTraceWord decay64 state.eOut[k][i] grad64))
          fun eOut1 =>
            CostedWith.bind
              (CostedWith.ofFn fun i : Fin shape.hiddenDim =>
                CostedWith.bind (CostedWith.finRange shape.outputDim) fun outIndices =>
                  CostedWith.bind
                    (CostedWith.foldl
                      (fun acc k => CostedWith.op .traceTerm
                        (acc.add ((Conversion.widen outputGrad[k]).mul
                          (Conversion.widen state.wOut[k][i].value))))
                      zero64 outIndices)
                    fun dh64 =>
                      let actDeriv := config.activation.derivativeOfOutput cache.hidden[i]
                      CostedWith.op .traceTerm (dh64.mul (Conversion.widen actDeriv)))
              fun dPre =>
                CostedWith.bind
                  (CostedWith.ofFn fun i : Fin shape.hiddenDim =>
                    CostedWith.op .traceTerm (updateTraceWord decay64 state.eBias[i] dPre[i]))
                  fun eBias1 =>
                    CostedWith.bind
                      (CostedWith.ofFn fun i : Fin shape.hiddenDim =>
                        CostedWith.ofFn fun j : Fin shape.inputDim =>
                          let grad64 := dPre[i].mul (Conversion.widen cache.xNorm[j])
                          CostedWith.op .traceTerm (updateTraceWord decay64 state.eIn[i][j] grad64))
                      fun eIn1 =>
                        CostedWith.bind (tracesL1Costed eIn1 eBias1 eOut1 eOutBias1) fun traceL1 =>
                          CostedWith.bind
                            (CostedWith.op .obgdScale
                              (obgdEffectiveStep config.stepSize config.obgdKappa tdError traceL1,
                                obgdSignedScale64 config.stepSize config.obgdKappa tdError traceL1))
                            fun obgd =>
                              let alphaEff := obgd.1
                              let signedScale64 := obgd.2
                              CostedWith.bind
                                (CostedWith.ofFn fun i : Fin shape.hiddenDim =>
                                  CostedWith.ofFn fun j : Fin shape.inputDim =>
                                    CostedWith.op .weightUpdate
                                      (updateWeightWord signedScale64 state.wIn[i][j] eIn1[i][j]))
                                fun wIn1 =>
                                  CostedWith.bind
                                    (CostedWith.ofFn fun i : Fin shape.hiddenDim =>
                                      CostedWith.op .weightUpdate
                                        (updateWeightWord signedScale64 state.bHidden[i] eBias1[i]))
                                    fun bHidden1 =>
                                      CostedWith.bind
                                        (CostedWith.ofFn fun k : Fin shape.outputDim =>
                                          CostedWith.ofFn fun i : Fin shape.hiddenDim =>
                                            CostedWith.op .weightUpdate
                                              (updateWeightWord signedScale64 state.wOut[k][i]
                                                eOut1[k][i]))
                                        fun wOut1 =>
                                          CostedWith.bind
                                            (CostedWith.ofFn fun k : Fin shape.outputDim =>
                                              CostedWith.op .weightUpdate
                                                (updateWeightWord signedScale64 state.bOut[k]
                                                  eOutBias1[k]))
                                            fun bOut1 =>
                                              let obgdState : TrunkState shape :=
                                                { state with
                                                  wIn := wIn1
                                                  bHidden := bHidden1
                                                  wOut := wOut1
                                                  bOut := bOut1
                                                  eIn := eIn1
                                                  eBias := eBias1
                                                  eOut := eOut1
                                                  eOutBias := eOutBias1 }
                                              CostedWith.bind
                                                (cbpStepCosted config obgdState cache.hidden)
                                                fun cbpRes =>
                                                  CostedWith.op .stepClose
                                                    (⟨cache.output, cache.hidden, alphaEff,
                                                        cbpRes.2⟩,
                                                      cbpRes.1)

def step {shape : Shape} (config : Config) (state : TrunkState shape)
    (x : Vector Binary32 shape.inputDim) (outputGrad : Vector Binary32 shape.outputDim)
    (tdError : Binary32) : StepOutput shape × TrunkState shape :=
  (stepCosted config state x outputGrad tdError).val

theorem step_eq_stepCosted_val {shape : Shape} (config : Config) (state : TrunkState shape)
    (x : Vector Binary32 shape.inputDim) (outputGrad : Vector Binary32 shape.outputDim)
    (tdError : Binary32) :
    step config state x outputGrad tdError =
      (stepCosted config state x outputGrad tdError).val := by
  rfl

theorem step_output_eq {shape : Shape} (config : Config) (state : TrunkState shape)
    (x : Vector Binary32 shape.inputDim) (outputGrad : Vector Binary32 shape.outputDim)
    (tdError : Binary32) :
    let res := step config state x outputGrad tdError
    let cache := forwardWithCache config state x
    res.1.output = cache.output ∧ res.1.hidden = cache.hidden ∧
      ∃ (eIn1 : Vector (Vector Weight32 shape.inputDim) shape.hiddenDim)
        (eBias1 : Vector Weight32 shape.hiddenDim)
        (eOut1 : Vector (Vector Weight32 shape.hiddenDim) shape.outputDim)
        (eOutBias1 : Vector Weight32 shape.outputDim),
        res.1.alphaEff =
          obgdEffectiveStep config.stepSize config.obgdKappa tdError
            (tracesL1 eIn1 eBias1 eOut1 eOutBias1) := by
  dsimp only
  unfold step stepCosted
  simp only [← CostedWith.bind_eq, CostedWith.bind_val, forwardWithCacheCosted_val,
    CostedWith.ofFn_val, CostedWith.op_val, tracesL1Costed_val]
  exact ⟨trivial, trivial, _, _, _, _, rfl⟩

@[expose] def ZeroBias {shape : Shape} (s : TrunkState shape) : Prop :=
  s.bHidden = Vector.replicate shape.hiddenDim zeroWeight ∧
    s.bOut = Vector.replicate shape.outputDim zeroWeight ∧
    s.eBias = Vector.replicate shape.hiddenDim zeroWeight ∧
    s.eOutBias = Vector.replicate shape.outputDim zeroWeight

private theorem cbpStep_preserves_zeroBias {shape : Shape} (config : Config)
    (state : TrunkState shape) (hidden : Vector Binary32 shape.hiddenDim) (h : ZeroBias state) :
    ZeroBias (cbpStepCosted config state hidden).val.1 := by
  rcases h with ⟨hBH, hBO, hEB, hEOB⟩
  unfold ZeroBias cbpStepCosted
  simp only [← CostedWith.bind_eq, CostedWith.bind_val, CostedWith.ofFn_val,
    CostedWith.finRange_val, CostedWith.foldl_val, CostedWith.op_val, CostedWith.ite_val]
  split
  · split
    · simp only [CostedWith.pure_val]; exact ⟨hBH, hBO, hEB, hEOB⟩
    · simp only [replaceUnitCosted, ← CostedWith.bind_eq, CostedWith.bind_val, CostedWith.attach_val,
        CostedWith.ofFn_val, CostedWith.op_val, CostedWith.replicate_val, CostedWith.pure_val]
      refine ⟨?_, hBO, ?_, hEOB⟩ <;> (ext i hi; simp [hBH, hEB])
  · simp only [CostedWith.pure_val]; exact ⟨hBH, hBO, hEB, hEOB⟩

private theorem step_val_decomp {shape : Shape} (config : Config) (state : TrunkState shape)
    (x : Vector Binary32 shape.inputDim) (outputGrad : Vector Binary32 shape.outputDim) (tdError : Binary32) :
    let cache := forwardWithCache config state x
    let dPre : Vector Binary64 shape.hiddenDim := Vector.ofFn fun i : Fin shape.hiddenDim =>
      ((List.finRange shape.outputDim).foldl (fun acc k => acc.add ((Conversion.widen outputGrad[k]).mul (Conversion.widen state.wOut[k][i].value))) zero64).mul (Conversion.widen (config.activation.derivativeOfOutput cache.hidden[i]))
    ∃ (eOB : Vector Weight32 shape.outputDim) (eOut : Vector (Vector Weight32 shape.hiddenDim) shape.outputDim) (eB : Vector Weight32 shape.hiddenDim) (eIn : Vector (Vector Weight32 shape.inputDim) shape.hiddenDim) (wIn : Vector (Vector Weight32 shape.inputDim) shape.hiddenDim) (bH : Vector Weight32 shape.hiddenDim) (wOut : Vector (Vector Weight32 shape.hiddenDim) shape.outputDim) (bO : Vector Weight32 shape.outputDim),
      (step config state x outputGrad tdError).2 = (cbpStepCosted config { state with wIn := wIn, bHidden := bH, wOut := wOut, bOut := bO, eIn := eIn, eBias := eB, eOut := eOut, eOutBias := eOB } cache.hidden).val.1 ∧
      eOB = Vector.ofFn (fun k : Fin shape.outputDim => updateTraceWord (Conversion.widen config.traceDecay.value) state.eOutBias[k] (Conversion.widen outputGrad[k])) ∧
      eOut = Vector.ofFn (fun k : Fin shape.outputDim => Vector.ofFn fun i : Fin shape.hiddenDim => updateTraceWord (Conversion.widen config.traceDecay.value) state.eOut[k][i] ((Conversion.widen outputGrad[k]).mul (Conversion.widen cache.hidden[i]))) ∧
      eB = Vector.ofFn (fun i : Fin shape.hiddenDim => updateTraceWord (Conversion.widen config.traceDecay.value) state.eBias[i] dPre[i]) ∧
      eIn = Vector.ofFn (fun i : Fin shape.hiddenDim => Vector.ofFn fun j : Fin shape.inputDim => updateTraceWord (Conversion.widen config.traceDecay.value) state.eIn[i][j] (dPre[i].mul (Conversion.widen cache.xNorm[j]))) ∧
      wIn = Vector.ofFn (fun i : Fin shape.hiddenDim => Vector.ofFn fun j : Fin shape.inputDim => updateWeightWord (obgdSignedScale64 config.stepSize config.obgdKappa tdError (tracesL1 eIn eB eOut eOB)) state.wIn[i][j] eIn[i][j]) ∧
      bH = Vector.ofFn (fun i : Fin shape.hiddenDim => updateWeightWord (obgdSignedScale64 config.stepSize config.obgdKappa tdError (tracesL1 eIn eB eOut eOB)) state.bHidden[i] eB[i]) ∧
      wOut = Vector.ofFn (fun k : Fin shape.outputDim => Vector.ofFn fun i : Fin shape.hiddenDim => updateWeightWord (obgdSignedScale64 config.stepSize config.obgdKappa tdError (tracesL1 eIn eB eOut eOB)) state.wOut[k][i] eOut[k][i]) ∧
      bO = Vector.ofFn (fun k : Fin shape.outputDim => updateWeightWord (obgdSignedScale64 config.stepSize config.obgdKappa tdError (tracesL1 eIn eB eOut eOB)) state.bOut[k] eOB[k]) := by
  dsimp only
  let cache := forwardWithCache config state x; let decay64 := Conversion.widen config.traceDecay.value
  let eOB : Vector Weight32 shape.outputDim := Vector.ofFn fun k : Fin shape.outputDim => updateTraceWord decay64 state.eOutBias[k] (Conversion.widen outputGrad[k])
  let eOut : Vector (Vector Weight32 shape.hiddenDim) shape.outputDim := Vector.ofFn fun k : Fin shape.outputDim => Vector.ofFn fun i : Fin shape.hiddenDim => updateTraceWord decay64 state.eOut[k][i] ((Conversion.widen outputGrad[k]).mul (Conversion.widen cache.hidden[i]))
  let dPre : Vector Binary64 shape.hiddenDim := Vector.ofFn fun i : Fin shape.hiddenDim => ((List.finRange shape.outputDim).foldl (fun acc k => acc.add ((Conversion.widen outputGrad[k]).mul (Conversion.widen state.wOut[k][i].value))) zero64).mul (Conversion.widen (config.activation.derivativeOfOutput cache.hidden[i]))
  let eB : Vector Weight32 shape.hiddenDim := Vector.ofFn fun i : Fin shape.hiddenDim => updateTraceWord decay64 state.eBias[i] dPre[i]
  let eIn : Vector (Vector Weight32 shape.inputDim) shape.hiddenDim := Vector.ofFn fun i : Fin shape.hiddenDim => Vector.ofFn fun j : Fin shape.inputDim => updateTraceWord decay64 state.eIn[i][j] (dPre[i].mul (Conversion.widen cache.xNorm[j]))
  let s64 := obgdSignedScale64 config.stepSize config.obgdKappa tdError (tracesL1 eIn eB eOut eOB)
  let wIn : Vector (Vector Weight32 shape.inputDim) shape.hiddenDim := Vector.ofFn fun i : Fin shape.hiddenDim => Vector.ofFn fun j : Fin shape.inputDim => updateWeightWord s64 state.wIn[i][j] eIn[i][j]
  let bH : Vector Weight32 shape.hiddenDim := Vector.ofFn fun i : Fin shape.hiddenDim => updateWeightWord s64 state.bHidden[i] eB[i]
  let wOut : Vector (Vector Weight32 shape.hiddenDim) shape.outputDim := Vector.ofFn fun k : Fin shape.outputDim => Vector.ofFn fun i : Fin shape.hiddenDim => updateWeightWord s64 state.wOut[k][i] eOut[k][i]
  let bO : Vector Weight32 shape.outputDim := Vector.ofFn fun k : Fin shape.outputDim => updateWeightWord s64 state.bOut[k] eOB[k]
  refine ⟨eOB, eOut, eB, eIn, wIn, bH, wOut, bO, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hBind : ∀ {α β : Type} (a : CostedWith TrunkSite α) (f : α → CostedWith TrunkSite β), (CostedWith.bind a f).val = (f a.val).val := fun a f => by rw [← CostedWith.bind_eq, CostedWith.bind_val]
  have hDPre : (CostedWith.ofFn fun i : Fin shape.hiddenDim => CostedWith.bind (CostedWith.finRange shape.outputDim) fun outIndices => CostedWith.bind (CostedWith.foldl (fun acc k => CostedWith.op TrunkSite.traceTerm (acc.add ((Conversion.widen outputGrad[k]).mul (Conversion.widen state.wOut[k][i].value)))) zero64 outIndices) fun dh64 => let actDeriv := config.activation.derivativeOfOutput cache.hidden[i]; CostedWith.op TrunkSite.traceTerm (dh64.mul (Conversion.widen actDeriv))).val = dPre := by simp only [CostedWith.ofFn_val, hBind, CostedWith.finRange_val, CostedWith.foldl_val, CostedWith.op_val]; rfl
  have hOfFn1 : ∀ {n : Nat} {α : Type} (s : TrunkSite) (f : Fin n → α), (CostedWith.ofFn fun i : Fin n => CostedWith.op s (f i)).val = Vector.ofFn f := fun _ _ => by simp only [CostedWith.ofFn_val, CostedWith.op_val]
  have hOfFn2 : ∀ {m n : Nat} {α : Type} (s : TrunkSite) (f : Fin m → Fin n → α), (CostedWith.ofFn fun i : Fin m => CostedWith.ofFn fun j : Fin n => CostedWith.op s (f i j)).val = Vector.ofFn fun i => Vector.ofFn fun j => f i j := fun _ _ => by simp only [CostedWith.ofFn_val, CostedWith.op_val]
  unfold step stepCosted; rw [hBind, forwardWithCacheCosted_val, hBind, hOfFn1, hBind, hOfFn2, hBind, hDPre, hBind, hOfFn1, hBind, hOfFn2, hBind, tracesL1Costed_val, hBind, CostedWith.op_val]; dsimp only; rw [hBind, hOfFn2, hBind, hOfFn1, hBind, hOfFn2, hBind, hOfFn1, hBind, CostedWith.op_val]

theorem step_preserves_zeroBias_of {shape : Shape} (config : Config) (state : TrunkState shape)
    (x : Vector Binary32 shape.inputDim) (outputGrad : Vector Binary32 shape.outputDim)
    (tdError : Binary32) (hZero : ZeroBias state)
    (hTraceOutBias : ∀ k : Fin shape.outputDim, updateTraceWord (Conversion.widen config.traceDecay.value)
      zeroWeight (Conversion.widen outputGrad[k]) = zeroWeight)
    (hTraceBias : ∀ i : Fin shape.hiddenDim,
      updateTraceWord (Conversion.widen config.traceDecay.value) zeroWeight
        (((List.finRange shape.outputDim).foldl
          (fun acc k => acc.add ((Conversion.widen outputGrad[k]).mul (Conversion.widen state.wOut[k][i].value)))
          zero64).mul (Conversion.widen (config.activation.derivativeOfOutput (forwardWithCache config state x).hidden[i]))) =
        zeroWeight)
    (hWeightZero : ∀ (eIn : Vector (Vector Weight32 shape.inputDim) shape.hiddenDim) (eB : Vector Weight32 shape.hiddenDim)
      (eOut : Vector (Vector Weight32 shape.hiddenDim) shape.outputDim) (eOB : Vector Weight32 shape.outputDim),
      updateWeightWord (obgdSignedScale64 config.stepSize config.obgdKappa tdError (tracesL1 eIn eB eOut eOB))
        zeroWeight zeroWeight = zeroWeight) :
    ZeroBias (step config state x outputGrad tdError).2 := by
  rcases hZero with ⟨hBH, hBO, hEB, hEOB⟩
  let zOut := Vector.replicate shape.outputDim zeroWeight; let zHid := Vector.replicate shape.hiddenDim zeroWeight
  rcases step_val_decomp config state x outputGrad tdError with
    ⟨eOB, eOut, eB, eIn, wIn, bH, wOut, bO, hEq, hEOBEq, _, hEBEq, _, _, hBHEq, _, hBOEq⟩
  have hEOB1 : eOB = zOut := by
    rw [hEOBEq]; ext k hk; rw [Vector.getElem_ofFn, Vector.getElem_replicate hk, hEOB]
    change updateTraceWord _ zOut[k] (Conversion.widen outputGrad[k]) = zeroWeight
    rw [Vector.getElem_replicate hk]; exact hTraceOutBias ⟨k, hk⟩
  have hEB1 : eB = zHid := by
    rw [hEBEq]; ext i hi; rw [Vector.getElem_ofFn, Vector.getElem_replicate hi, hEB]
    change updateTraceWord _ zHid[i] _ = zeroWeight
    rw [Vector.getElem_replicate hi, Fin.getElem_fin, Vector.getElem_ofFn]; exact hTraceBias ⟨i, hi⟩
  have hBH1 : bH = zHid := by
    rw [hBHEq, hEB1]; ext i hi; rw [Vector.getElem_ofFn, Vector.getElem_replicate hi, hBH]
    change updateWeightWord _ zHid[i] zHid[i] = zeroWeight
    rw [Vector.getElem_replicate hi]; exact hWeightZero eIn zHid eOut eOB
  have hBO1 : bO = zOut := by
    rw [hBOEq, hEOB1]; ext k hk; rw [Vector.getElem_ofFn, Vector.getElem_replicate hk, hBO]
    change updateWeightWord _ zOut[k] zOut[k] = zeroWeight
    rw [Vector.getElem_replicate hk]; exact hWeightZero eIn eB eOut zOut
  rw [hEq]; exact cbpStep_preserves_zeroBias config _ _ ⟨hBH1, hBO1, hEB1, hEOB1⟩
private theorem cbpStep_noReplace_eq {shape : Shape} (config : Config) (state : TrunkState shape)
    (hidden : Vector Binary32 shape.hiddenDim) (hAcc : state.replacementAcc = zeroUnitRate)
    (hElig : (List.finRange shape.hiddenDim).foldl (fun c i => if config.maturityThreshold ≤ satIncU64 state.age[i] then c + 1 else c) 0 = 0)
    (hAccLt : ((Conversion.widen zeroUnitRate.value).add ((Conversion.widen config.replacementRate.value).mul (Binary64.ofUInt64 (0 : Nat).toUInt64))).less one64 = true) :
    let next := (cbpStepCosted config state hidden).val.1
    next.wIn = state.wIn ∧ next.bHidden = state.bHidden ∧ next.wOut = state.wOut ∧ next.bOut = state.bOut ∧
      next.eIn = state.eIn ∧ next.eBias = state.eBias ∧ next.eOut = state.eOut ∧ next.eOutBias = state.eOutBias ∧
      next.replacementAcc = Bounded32.project unitRange (Conversion.narrow ((Conversion.widen zeroUnitRate.value).add
        ((Conversion.widen config.replacementRate.value).mul (Binary64.ofUInt64 (0 : Nat).toUInt64)))) ∧
      ∀ i : Fin shape.hiddenDim, next.age[i] = satIncU64 state.age[i] := by
  unfold cbpStepCosted
  simp only [← CostedWith.bind_eq, CostedWith.bind_val, CostedWith.ofFn_val, CostedWith.finRange_val, CostedWith.foldl_val, CostedWith.op_val, CostedWith.ite_val]
  have hElig' : (List.finRange shape.hiddenDim).foldl (fun count i => if config.maturityThreshold ≤ (Vector.ofFn fun i : Fin shape.hiddenDim => satIncU64 state.age[i])[i] then count + 1 else count) 0 = 0 := by
    simpa only [Fin.getElem_fin, Vector.getElem_ofFn] using hElig
  simp only [hElig', hAcc, hAccLt, Bool.not_true, Bool.false_eq_true, ↓reduceIte, CostedWith.pure_val]
  exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, fun i => Vector.getElem_ofFn i.isLt⟩
theorem step_preserves_weights_and_traces_of {shape : Shape} (config : Config) (state : TrunkState shape)
    (x : Vector Binary32 shape.inputDim) (outputGrad : Vector Binary32 shape.outputDim) (tdError : Binary32)
    (hBH : state.bHidden = Vector.replicate shape.hiddenDim zeroWeight)
    (hBO : state.bOut = Vector.replicate shape.outputDim zeroWeight)
    (hEIn : state.eIn = Vector.replicate shape.hiddenDim (Vector.replicate shape.inputDim zeroWeight))
    (hEB : state.eBias = Vector.replicate shape.hiddenDim zeroWeight)
    (hEOut : state.eOut = Vector.replicate shape.outputDim (Vector.replicate shape.hiddenDim zeroWeight))
    (hEOB : state.eOutBias = Vector.replicate shape.outputDim zeroWeight)
    (hAcc : state.replacementAcc = zeroUnitRate)
    (hT1 : ∀ k : Fin shape.outputDim, updateTraceWord (Conversion.widen config.traceDecay.value) zeroWeight (Conversion.widen outputGrad[k]) = zeroWeight)
    (hT2 : ∀ (k : Fin shape.outputDim) (i : Fin shape.hiddenDim), updateTraceWord (Conversion.widen config.traceDecay.value) zeroWeight ((Conversion.widen outputGrad[k]).mul (Conversion.widen (forwardWithCache config state x).hidden[i])) = zeroWeight)
    (hT3 : ∀ i : Fin shape.hiddenDim, updateTraceWord (Conversion.widen config.traceDecay.value) zeroWeight (((List.finRange shape.outputDim).foldl (fun acc k => acc.add ((Conversion.widen outputGrad[k]).mul (Conversion.widen state.wOut[k][i].value))) zero64).mul (Conversion.widen (config.activation.derivativeOfOutput (forwardWithCache config state x).hidden[i]))) = zeroWeight)
    (hT4 : ∀ (i : Fin shape.hiddenDim) (j : Fin shape.inputDim), updateTraceWord (Conversion.widen config.traceDecay.value) zeroWeight ((((List.finRange shape.outputDim).foldl (fun acc k => acc.add ((Conversion.widen outputGrad[k]).mul (Conversion.widen state.wOut[k][i].value))) zero64).mul (Conversion.widen (config.activation.derivativeOfOutput (forwardWithCache config state x).hidden[i]))).mul (Conversion.widen (forwardWithCache config state x).xNorm[j])) = zeroWeight)
    (hW : ∀ w : Weight32, (w = zeroWeight ∨ (∃ (i : Fin shape.hiddenDim) (j : Fin shape.inputDim), w = state.wIn[i][j]) ∨ (∃ (k : Fin shape.outputDim) (i : Fin shape.hiddenDim), w = state.wOut[k][i])) → updateWeightWord (obgdSignedScale64 config.stepSize config.obgdKappa tdError (tracesL1 state.eIn state.eBias state.eOut state.eOutBias)) w zeroWeight = w)
    (hElig : (List.finRange shape.hiddenDim).foldl (fun c i => if config.maturityThreshold ≤ satIncU64 state.age[i] then c + 1 else c) 0 = 0)
    (hAccLt : ((Conversion.widen zeroUnitRate.value).add ((Conversion.widen config.replacementRate.value).mul (Binary64.ofUInt64 (0 : Nat).toUInt64))).less one64 = true) :
    let next := (step config state x outputGrad tdError).2
    next.wIn = state.wIn ∧ next.bHidden = state.bHidden ∧ next.wOut = state.wOut ∧ next.bOut = state.bOut ∧ next.eIn = state.eIn ∧ next.eBias = state.eBias ∧ next.eOut = state.eOut ∧ next.eOutBias = state.eOutBias ∧ next.replacementAcc = Bounded32.project unitRange (Conversion.narrow ((Conversion.widen zeroUnitRate.value).add ((Conversion.widen config.replacementRate.value).mul (Binary64.ofUInt64 (0 : Nat).toUInt64)))) ∧ ∀ i : Fin shape.hiddenDim, next.age[i] = satIncU64 state.age[i] := by
  let cache := forwardWithCache config state x
  let dPre : Vector Binary64 shape.hiddenDim := Vector.ofFn fun i : Fin shape.hiddenDim =>
    ((List.finRange shape.outputDim).foldl (fun acc k => acc.add ((Conversion.widen outputGrad[k]).mul (Conversion.widen state.wOut[k][i].value))) zero64).mul (Conversion.widen (config.activation.derivativeOfOutput cache.hidden[i]))
  rcases step_val_decomp config state x outputGrad tdError with
    ⟨eOB, eOut, eB, eIn, wIn, bH, wOut, bO, hStep, heOB, heOut, heB, heIn, hwIn, hbH, hwOut, hbO⟩
  have h1 : eOB = state.eOutBias := by rw [heOB]; ext k hk; rw [Vector.getElem_ofFn, hEOB, Vector.getElem_replicate hk]; change updateTraceWord _ (Vector.replicate shape.outputDim zeroWeight)[k] _ = zeroWeight; rw [Vector.getElem_replicate hk]; exact hT1 ⟨k, hk⟩
  have h2 : eOut = state.eOut := by rw [heOut]; ext k hk i hi; rw [Vector.getElem_ofFn, Vector.getElem_ofFn, hEOut, Vector.getElem_replicate hk, Vector.getElem_replicate hi]; change updateTraceWord _ (Vector.replicate shape.outputDim (Vector.replicate shape.hiddenDim zeroWeight))[k][i] _ = zeroWeight; rw [Vector.getElem_replicate hk, Vector.getElem_replicate hi]; exact hT2 ⟨k, hk⟩ ⟨i, hi⟩
  have h3 : eB = state.eBias := by rw [heB]; ext i hi; rw [Vector.getElem_ofFn, hEB, Vector.getElem_replicate hi]; change updateTraceWord _ (Vector.replicate shape.hiddenDim zeroWeight)[i] dPre[i] = zeroWeight; rw [Vector.getElem_replicate hi]; dsimp only [dPre]; rw [Vector.getElem_ofFn]; exact hT3 ⟨i, hi⟩
  have h4 : eIn = state.eIn := by rw [heIn]; ext i hi j hj; rw [Vector.getElem_ofFn, Vector.getElem_ofFn, hEIn, Vector.getElem_replicate hi, Vector.getElem_replicate hj]; change updateTraceWord _ (Vector.replicate shape.hiddenDim (Vector.replicate shape.inputDim zeroWeight))[i][j] (dPre[i].mul _) = zeroWeight; rw [Vector.getElem_replicate hi, Vector.getElem_replicate hj]; dsimp only [dPre]; rw [Vector.getElem_ofFn]; exact hT4 ⟨i, hi⟩ ⟨j, hj⟩
  have h5 : wIn = state.wIn := by rw [hwIn, h1, h2, h3, h4]; ext i hi j hj; rw [Vector.getElem_ofFn, Vector.getElem_ofFn]; have he : state.eIn[i][j] = zeroWeight := (by rw [hEIn, Vector.getElem_replicate hi, Vector.getElem_replicate hj]); change updateWeightWord _ state.wIn[i][j] state.eIn[i][j] = state.wIn[i][j]; rw [he]; exact hW state.wIn[i][j] (Or.inr (Or.inl ⟨⟨i, hi⟩, ⟨j, hj⟩, rfl⟩))
  have h6 : bH = state.bHidden := by rw [hbH, h1, h2, h3, h4]; ext i hi; rw [Vector.getElem_ofFn]; have hb : state.bHidden[i] = zeroWeight := (by rw [hBH, Vector.getElem_replicate hi]); have he : state.eBias[i] = zeroWeight := (by rw [hEB, Vector.getElem_replicate hi]); change updateWeightWord _ state.bHidden[i] state.eBias[i] = state.bHidden[i]; rw [hb, he]; exact hW zeroWeight (Or.inl rfl)
  have h7 : wOut = state.wOut := by rw [hwOut, h1, h2, h3, h4]; ext k hk i hi; rw [Vector.getElem_ofFn, Vector.getElem_ofFn]; have he : state.eOut[k][i] = zeroWeight := (by rw [hEOut, Vector.getElem_replicate hk, Vector.getElem_replicate hi]); change updateWeightWord _ state.wOut[k][i] state.eOut[k][i] = state.wOut[k][i]; rw [he]; exact hW state.wOut[k][i] (Or.inr (Or.inr ⟨⟨k, hk⟩, ⟨i, hi⟩, rfl⟩))
  have h8 : bO = state.bOut := by rw [hbO, h1, h2, h3, h4]; ext k hk; rw [Vector.getElem_ofFn]; have hb : state.bOut[k] = zeroWeight := (by rw [hBO, Vector.getElem_replicate hk]); have he : state.eOutBias[k] = zeroWeight := (by rw [hEOB, Vector.getElem_replicate hk]); change updateWeightWord _ state.bOut[k] state.eOutBias[k] = state.bOut[k]; rw [hb, he]; exact hW zeroWeight (Or.inl rfl)
  dsimp only; rw [hStep, h1, h2, h3, h4, h5, h6, h7, h8]; exact cbpStep_noReplace_eq config state cache.hidden hAcc hElig hAccLt

@[expose] def rmsSumSqWork (d : Nat) (κ : CostsOf TrunkSite) : Nat :=
  Library.finRange.control (κ .visit) d + Library.foldl.work (κ .visit) d (κ .rmsTerm)

theorem rmsSumSq64Costed_within {d : Nat} (x : Vector Binary32 d) (κ : CostsOf TrunkSite) :
    (rmsSumSq64Costed x).Within κ (rmsSumSqWork d κ) :=
  foldlFinRange_within (fun acc i => CostedWith.op .rmsTerm (rmsSumSq64Step acc x[i])) zero64 κ
    (κ .rmsTerm) (fun _ _ => CostedWith.op_within .rmsTerm _ κ)

@[expose] def rmsNormWork (d : Nat) (κ : CostsOf TrunkSite) : Nat :=
  rmsSumSqWork d κ + (κ .rmsScale + Library.ofFn.work (κ .visit) d (κ .rmsTerm))
theorem rmsNormCosted_within {d : Nat} (x : Vector Binary32 d) (hd : 0 < d) (eps : RmsEps32)
    (κ : CostsOf TrunkSite) :
    (rmsNormCosted x hd eps).Within κ (rmsNormWork d κ) := by
  unfold rmsNormCosted rmsNormWork
  refine bind_within' (rmsSumSq64Costed_within x κ) ?_
  refine bind_within' (CostedWith.op_within .rmsScale _ κ) ?_
  exact CostedWith.ofFn_within (fun _ => CostedWith.op_within .rmsTerm _ κ)
@[expose] def dot64Work (d : Nat) (κ : CostsOf TrunkSite) : Nat :=
  Library.finRange.control (κ .visit) d + Library.foldl.work (κ .visit) d (κ .dotTerm)
theorem dot64Costed_within {d : Nat} (weights : Vector Weight32 d) (x : Vector Binary32 d)
    (κ : CostsOf TrunkSite) :
    (dot64Costed weights x).Within κ (dot64Work d κ) :=
  foldlFinRange_within (fun acc i => CostedWith.op .dotTerm (dot64Step acc weights[i] x[i])) zero64
    κ (κ .dotTerm) (fun _ _ => CostedWith.op_within .dotTerm _ κ)
@[expose] def forwardWork (shape : Shape) (κ : CostsOf TrunkSite) : Nat :=
  rmsNormWork shape.inputDim κ +
    (Library.ofFn.work (κ .visit) shape.hiddenDim (dot64Work shape.inputDim κ + κ .activation) +
      (Library.ofFn.work (κ .visit) shape.outputDim (dot64Work shape.hiddenDim κ + κ .dotTerm) + 0))
theorem forwardWithCacheCosted_within {shape : Shape} (config : Config) (state : TrunkState shape)
    (x : Vector Binary32 shape.inputDim) (κ : CostsOf TrunkSite) :
    (forwardWithCacheCosted config state x).Within κ (forwardWork shape κ) := by
  unfold forwardWithCacheCosted forwardWork
  refine bind_within' (rmsNormCosted_within x shape.inputPos config.rmsEps κ) ?_
  refine bind_within'
    (CostedWith.ofFn_within (fun _ =>
      bind_within' (dot64Costed_within _ _ κ) (CostedWith.op_within .activation _ κ))) ?_
  refine bind_within'
    (CostedWith.ofFn_within (fun _ =>
      bind_within' (dot64Costed_within _ _ κ) (CostedWith.op_within .dotTerm _ κ))) ?_
  exact CostedWith.pure_within _ κ
@[expose] def vectorL1Work (n : Nat) (κ : CostsOf TrunkSite) : Nat :=
  Library.finRange.control (κ .visit) n + Library.foldl.work (κ .visit) n (κ .traceTerm)
theorem vectorL1Costed_within {n : Nat} (init : Binary64) (values : Vector Weight32 n)
    (κ : CostsOf TrunkSite) :
    (vectorL1Costed init values).Within κ (vectorL1Work n κ) :=
  foldlFinRange_within (fun acc i => CostedWith.op .traceTerm (l1Sum64Step acc values[i])) init κ
    (κ .traceTerm) (fun _ _ => CostedWith.op_within .traceTerm _ κ)
@[expose] def matrixL1Work (rows cols : Nat) (κ : CostsOf TrunkSite) : Nat :=
  Library.finRange.control (κ .visit) rows +
    Library.foldl.work (κ .visit) rows (vectorL1Work cols κ)
theorem matrixL1Costed_within {rows cols : Nat} (init : Binary64)
    (mat : Vector (Vector Weight32 cols) rows) (κ : CostsOf TrunkSite) :
    (matrixL1Costed init mat).Within κ (matrixL1Work rows cols κ) :=
  foldlFinRange_within (fun acc r => vectorL1Costed acc mat[r]) init κ
    (vectorL1Work cols κ) (fun acc r => vectorL1Costed_within acc mat[r] κ)
@[expose] def tracesL1Work (shape : Shape) (κ : CostsOf TrunkSite) : Nat :=
  matrixL1Work shape.hiddenDim shape.inputDim κ +
    (vectorL1Work shape.hiddenDim κ +
      (matrixL1Work shape.outputDim shape.hiddenDim κ + vectorL1Work shape.outputDim κ))
theorem tracesL1Costed_within {shape : Shape}
    (eIn : Vector (Vector Weight32 shape.inputDim) shape.hiddenDim)
    (eBias : Vector Weight32 shape.hiddenDim)
    (eOut : Vector (Vector Weight32 shape.hiddenDim) shape.outputDim)
    (eOutBias : Vector Weight32 shape.outputDim) (κ : CostsOf TrunkSite) :
    (tracesL1Costed eIn eBias eOut eOutBias).Within κ (tracesL1Work shape κ) := by
  unfold tracesL1Costed tracesL1Work
  refine bind_within' (matrixL1Costed_within zero64 eIn κ) ?_
  refine bind_within' (vectorL1Costed_within _ eBias κ) ?_
  refine bind_within' (matrixL1Costed_within _ eOut κ) ?_
  exact vectorL1Costed_within _ eOutBias κ
@[expose] def replaceUnitWork (shape : Shape) (κ : CostsOf TrunkSite) : Nat :=
  shape.inputDim * κ .cbpReplace +
    (Library.ofFn.work (κ .visit) shape.outputDim (κ .cbpReplace) +
      (Library.ofFn.work (κ .visit) shape.outputDim (κ .cbpReplace) +
        (Library.replicate.control (κ .visit) shape.inputDim + κ .cbpReplace)))
theorem replaceUnitCosted_within {shape : Shape} (state : TrunkState shape)
    (unit : Fin shape.hiddenDim) (scale : InitScale32) (κ : CostsOf TrunkSite) :
    (replaceUnitCosted state unit scale).Within κ (replaceUnitWork shape κ) := by
  unfold replaceUnitCosted replaceUnitWork
  refine bind_within'
    (CostedWith.attach_within (drawWeightsCosted_within scale shape.inputDim state.rng κ)) ?_
  refine bind_within'
    (CostedWith.ofFn_within (fun _ => CostedWith.op_within .cbpReplace _ κ)) ?_
  refine bind_within'
    (CostedWith.ofFn_within (fun _ => CostedWith.op_within .cbpReplace _ κ)) ?_
  refine bind_within' (CostedWith.replicate_within shape.inputDim zeroWeight κ) ?_
  exact CostedWith.op_within .cbpReplace _ κ
@[expose] def selectMatureWork (n : Nat) (κ : CostsOf TrunkSite) : Nat :=
  Library.finRange.control (κ .visit) n + Library.foldl.work (κ .visit) n (κ .cbpSelect)
theorem selectLowestUtilityMatureCosted_within {n : Nat} (threshold : UInt64)
    (utility : Vector Utility32 n) (age : Vector UInt64 n) (κ : CostsOf TrunkSite) :
    (selectLowestUtilityMatureCosted threshold utility age).Within κ (selectMatureWork n κ) :=
  foldlFinRange_within
    (fun best idx => CostedWith.op .cbpSelect (betterMatureCandidate threshold utility age best idx))
    none κ (κ .cbpSelect) (fun _ _ => CostedWith.op_within .cbpSelect _ κ)
@[expose] def cbpStepWork (shape : Shape) (κ : CostsOf TrunkSite) : Nat :=
  Library.ofFn.work (κ .visit) shape.hiddenDim
    (Library.finRange.control (κ .visit) shape.outputDim +
      (Library.foldl.work (κ .visit) shape.outputDim (κ .utilityTerm) + κ .utilityTerm)) +
    (Library.ofFn.work (κ .visit) shape.hiddenDim (κ .utilityTerm) +
      (Library.finRange.control (κ .visit) shape.hiddenDim +
        (Library.foldl.work (κ .visit) shape.hiddenDim (κ .cbpSelect) +
          (selectMatureWork shape.hiddenDim κ + (replaceUnitWork shape κ + 0)))))
theorem cbpStepCosted_within {shape : Shape} (config : Config) (state : TrunkState shape)
    (hidden : Vector Binary32 shape.hiddenDim) (κ : CostsOf TrunkSite) :
    (cbpStepCosted config state hidden).Within κ (cbpStepWork shape κ) := by
  unfold cbpStepCosted cbpStepWork
  refine bind_within'
    (CostedWith.ofFn_within fun i =>
      bind_within' (CostedWith.finRange_within shape.outputDim κ)
        (bind_within'
          (by
            rw [CostedWith.finRange_val]
            have hFold := CostedWith.foldl_within
              (step := fun acc (k : Fin shape.outputDim) =>
                CostedWith.op .utilityTerm (acc.add (Conversion.widen (abs32 state.wOut[k][i].value))))
              (init := zero64) (items := List.finRange shape.outputDim) (κ := κ)
              (bound := κ .utilityTerm) (fun _ _ _ => CostedWith.op_within .utilityTerm _ κ)
            rw [List.length_finRange] at hFold
            exact hFold)
          (CostedWith.op_within .utilityTerm _ κ))) ?_
  refine bind_within'
    (CostedWith.ofFn_within (fun _ => CostedWith.op_within .utilityTerm _ κ)) ?_
  refine bind_within' (CostedWith.finRange_within shape.hiddenDim κ) ?_
  refine bind_within'
    (by
      rw [CostedWith.finRange_val]
      have hFold := CostedWith.foldl_within
        (step := fun count (i : Fin shape.hiddenDim) =>
          CostedWith.op .cbpSelect
            (if config.maturityThreshold ≤
                  (CostedWith.ofFn fun i : Fin shape.hiddenDim =>
                    CostedWith.op TrunkSite.utilityTerm (satIncU64 state.age[i])).val[i]
              then count + 1 else count))
        (init := 0) (items := List.finRange shape.hiddenDim) (κ := κ)
        (bound := κ .cbpSelect) (fun _ _ _ => CostedWith.op_within .cbpSelect _ κ)
      rw [List.length_finRange] at hFold
      exact hFold) ?_
  refine CostedWith.ite_within (fun _ => ?_) (fun _ => ?_)
  · refine bind_within'
      (selectLowestUtilityMatureCosted_within config.maturityThreshold _ _ κ) ?_
    cases (selectLowestUtilityMatureCosted config.maturityThreshold _ _).val with
    | none =>
      exact (CostedWith.pure_within _ κ).mono (Nat.zero_le _)
    | some unit =>
      exact bind_within' (replaceUnitCosted_within _ unit config.initScale κ)
        (CostedWith.pure_within _ κ)
  · exact (CostedWith.pure_within _ κ).mono (Nat.zero_le _)
@[expose] def stepWorkBound (shape : Shape) (κ : CostsOf TrunkSite) : Nat :=
  forwardWork shape κ +
    (Library.ofFn.work (κ .visit) shape.outputDim (κ .traceTerm) +
      (Library.ofFn.work (κ .visit) shape.outputDim
        (Library.ofFn.work (κ .visit) shape.hiddenDim (κ .traceTerm)) +
        (Library.ofFn.work (κ .visit) shape.hiddenDim
          (Library.finRange.control (κ .visit) shape.outputDim +
            (Library.foldl.work (κ .visit) shape.outputDim (κ .traceTerm) + κ .traceTerm)) +
          (Library.ofFn.work (κ .visit) shape.hiddenDim (κ .traceTerm) +
            (Library.ofFn.work (κ .visit) shape.hiddenDim
              (Library.ofFn.work (κ .visit) shape.inputDim (κ .traceTerm)) +
              (tracesL1Work shape κ +
                (κ .obgdScale +
                  (Library.ofFn.work (κ .visit) shape.hiddenDim
                    (Library.ofFn.work (κ .visit) shape.inputDim (κ .weightUpdate)) +
                    (Library.ofFn.work (κ .visit) shape.hiddenDim (κ .weightUpdate) +
                      (Library.ofFn.work (κ .visit) shape.outputDim
                        (Library.ofFn.work (κ .visit) shape.hiddenDim (κ .weightUpdate)) +
                        (Library.ofFn.work (κ .visit) shape.outputDim (κ .weightUpdate) +
                          (cbpStepWork shape κ + κ .stepClose))))))))))))
theorem stepCosted_within {shape : Shape} (config : Config) (state : TrunkState shape)
    (x : Vector Binary32 shape.inputDim) (outputGrad : Vector Binary32 shape.outputDim)
    (tdError : Binary32) (κ : CostsOf TrunkSite) :
    (stepCosted config state x outputGrad tdError).Within κ (stepWorkBound shape κ) := by
  unfold stepCosted stepWorkBound
  refine bind_within' (forwardWithCacheCosted_within config state x κ) ?_
  refine bind_within'
    (CostedWith.ofFn_within (fun _ => CostedWith.op_within .traceTerm _ κ)) ?_
  refine bind_within'
    (CostedWith.ofFn_within (fun _ =>
      CostedWith.ofFn_within (fun _ => CostedWith.op_within .traceTerm _ κ))) ?_
  refine bind_within'
    (CostedWith.ofFn_within (fun i =>
      bind_within' (CostedWith.finRange_within shape.outputDim κ)
        (bind_within'
          (by
            rw [CostedWith.finRange_val]
            have hFold := CostedWith.foldl_within
              (step := fun acc (k : Fin shape.outputDim) =>
                CostedWith.op .traceTerm
                  (acc.add ((Conversion.widen outputGrad[k]).mul
                    (Conversion.widen state.wOut[k][i].value))))
              (init := zero64) (items := List.finRange shape.outputDim) (κ := κ)
              (bound := κ .traceTerm) (fun _ _ _ => CostedWith.op_within .traceTerm _ κ)
            rw [List.length_finRange] at hFold
            exact hFold)
          (CostedWith.op_within .traceTerm _ κ)))) ?_
  refine bind_within'
    (CostedWith.ofFn_within (fun _ => CostedWith.op_within .traceTerm _ κ)) ?_
  refine bind_within'
    (CostedWith.ofFn_within (fun _ =>
      CostedWith.ofFn_within (fun _ => CostedWith.op_within .traceTerm _ κ))) ?_
  refine bind_within' (tracesL1Costed_within _ _ _ _ κ) ?_
  refine bind_within' (CostedWith.op_within .obgdScale _ κ) ?_
  refine bind_within'
    (CostedWith.ofFn_within (fun _ =>
      CostedWith.ofFn_within (fun _ => CostedWith.op_within .weightUpdate _ κ))) ?_
  refine bind_within'
    (CostedWith.ofFn_within (fun _ => CostedWith.op_within .weightUpdate _ κ)) ?_
  refine bind_within'
    (CostedWith.ofFn_within (fun _ =>
      CostedWith.ofFn_within (fun _ => CostedWith.op_within .weightUpdate _ κ))) ?_
  refine bind_within'
    (CostedWith.ofFn_within (fun _ => CostedWith.op_within .weightUpdate _ κ)) ?_
  refine bind_within' (cbpStepCosted_within config _ _ κ) ?_
  exact CostedWith.op_within .stepClose _ κ
theorem stepWorkBound_linear (shape : Shape) :
    stepWorkBound shape (fun _ => 1) ≤ 42 * shape.paramCount + 36 := by
  have hIn := shape.inputDim_le_paramCount
  have hHid := shape.hiddenDim_le_paramCount
  have hOut := shape.outputDim_le_paramCount
  have hComm : shape.hiddenDim * shape.outputDim = shape.outputDim * shape.hiddenDim :=
    Nat.mul_comm shape.hiddenDim shape.outputDim
  unfold stepWorkBound forwardWork rmsNormWork rmsSumSqWork dot64Work tracesL1Work
    matrixL1Work vectorL1Work cbpStepWork selectMatureWork replaceUnitWork
    Library.work Library.control Library.passes Shape.paramCount at *
  simp only [Nat.mul_add, Nat.one_mul, Nat.mul_one, Nat.add_zero, hComm]
  omega
@[expose] def bounded32Format (range : Interval32) : Checkpoint.Format (Bounded32 range) :=
  Checkpoint.binary32Codec.format.filterMap (Bounded32.admit range) Bounded32.value
@[expose] def bounded32Format_boundedExact (range : Interval32) :
    (bounded32Format range).BoundedExact :=
  Checkpoint.Format.filterMapRange32_boundedExact
    (Checkpoint.Format.ofCodecBounded Checkpoint.binary32Codec_boundedCanonical)
    range.lower.bits range.upper.bits
    (fun value => Bounded32.admit_self value)
    (fun raw value admitted => (Bounded32.admit_exact range raw value admitted).1)
@[expose] def xoshiroNonZero (rng : Rng.Xoshiro256) : Bool :=
  (rng.s0 ||| rng.s1 ||| rng.s2 ||| rng.s3) != 0
private theorem u64_or_eq_zero_iff (a b : UInt64) : a ||| b = 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h
    have hBit : ∀ (i : Nat) (_ : i < 64),
      (a.toBitVec.getLsbD i || b.toBitVec.getLsbD i) = false := by
      intro i _
      have h0 := congrArg (fun u : UInt64 => u.toBitVec.getLsbD i) h
      simpa [UInt64.toBitVec_or, BitVec.getLsbD_or] using h0
    constructor
    · apply UInt64.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
      have hb := Bool.or_eq_false_iff.mp (hBit i hi)
      simpa using hb.1
    · apply UInt64.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi
      have hb := Bool.or_eq_false_iff.mp (hBit i hi)
      simpa using hb.2
  · rintro ⟨rfl, rfl⟩; decide
theorem xoshiroNonZero_iff (rng : Rng.Xoshiro256) : xoshiroNonZero rng = true ↔ rng ≠ .zero := by
  rcases rng with ⟨s0, s1, s2, s3⟩
  simp only [xoshiroNonZero, bne_iff_ne, ne_eq, Rng.Xoshiro256.zero, Rng.Xoshiro256.mk.injEq]
  constructor
  · intro hNe hEq
    exact hNe (by rw [hEq.1, hEq.2.1, hEq.2.2.1, hEq.2.2.2]; decide)
  · intro hNe hOr
    have h0 := (u64_or_eq_zero_iff _ _).mp hOr
    have h1 := (u64_or_eq_zero_iff _ _).mp h0.1
    have h2 := (u64_or_eq_zero_iff _ _).mp h1.1
    exact hNe ⟨h2.1, h2.2, h1.2, h0.2⟩
abbrev NonZeroXoshiro := { rng : Rng.Xoshiro256 // rng ≠ .zero }
@[expose] def admitNonZeroXoshiro (rng : Rng.Xoshiro256) : Option NonZeroXoshiro :=
  if h : xoshiroNonZero rng = true then
    some ⟨rng, (xoshiroNonZero_iff rng).mp h⟩
  else none
@[expose] def xoshiroRawFormat : Checkpoint.Format Rng.Xoshiro256 :=
  (Checkpoint.u64Codec.format.pair (Checkpoint.u64Codec.format.pair (Checkpoint.u64Codec.format.pair Checkpoint.u64Codec.format))).map
    (fun raw => ⟨raw.1, raw.2.1, raw.2.2.1, raw.2.2.2⟩) (fun rng => (rng.s0, (rng.s1, (rng.s2, rng.s3))))
def xoshiroRawFormat_boundedExact : xoshiroRawFormat.BoundedExact :=
  let u64b := Checkpoint.Format.ofCodecBounded Checkpoint.u64Codec_boundedCanonical
  Checkpoint.Format.map_boundedExact (Checkpoint.Format.pair_boundedExact (u64b.named 1) (Checkpoint.Format.pair_boundedExact (u64b.named 2) (Checkpoint.Format.pair_boundedExact (u64b.named 3) (u64b.named 4))))
    (fun rng => by cases rng; rfl) (fun raw => by rcases raw with ⟨s0, s1, s2, s3⟩; rfl) 0x584f534849524f30
@[expose] def xoshiroFormat : Checkpoint.Format NonZeroXoshiro := xoshiroRawFormat.filterMap admitNonZeroXoshiro Subtype.val
def xoshiroFormat_boundedExact : xoshiroFormat.BoundedExact :=
  Checkpoint.Format.filterMap_boundedExact xoshiroRawFormat_boundedExact
    (fun value => by unfold admitNonZeroXoshiro; simp [(xoshiroNonZero_iff value.val).mpr value.property])
    (fun raw value built => by unfold admitNonZeroXoshiro at built; split at built; (· cases built; rfl); (· contradiction))
    0x4e5a584f53484952
theorem xoshiroFormat_maxBytes : xoshiroFormat_boundedExact.bounds.maxBytes = 32 := by
  unfold xoshiroFormat_boundedExact xoshiroRawFormat_boundedExact; rfl
def matrixFormat {α : Type} (elem : Checkpoint.Format α) (rows cols : Nat) :
    Checkpoint.Format (Vector (Vector α cols) rows) :=
  (elem.vector cols).vector rows
def matrixFormat_boundedExact {α : Type} {elem : Checkpoint.Format α}
    (be : elem.BoundedExact) (rows cols : Nat) :
    (matrixFormat elem rows cols).BoundedExact :=
  Checkpoint.Format.vector_boundedExact (Checkpoint.Format.vector_boundedExact be cols) rows
def weightFormat : Checkpoint.Format Weight32 := bounded32Format weightDomain.range
def weightFormat_boundedExact : weightFormat.BoundedExact := bounded32Format_boundedExact weightDomain.range
def utilityFormat : Checkpoint.Format Utility32 := bounded32Format utilityRange
def utilityFormat_boundedExact : utilityFormat.BoundedExact := bounded32Format_boundedExact utilityRange
def unitRateFormat : Checkpoint.Format UnitRate32 := bounded32Format unitRange
def unitRateFormat_boundedExact : unitRateFormat.BoundedExact := bounded32Format_boundedExact unitRange
abbrev TrunkStateBody (shape : Shape) :=
  Vector (Vector Weight32 shape.inputDim) shape.hiddenDim ×
    (Vector Weight32 shape.hiddenDim ×
      (Vector (Vector Weight32 shape.hiddenDim) shape.outputDim ×
        (Vector Weight32 shape.outputDim ×
          (Vector (Vector Weight32 shape.inputDim) shape.hiddenDim ×
            (Vector Weight32 shape.hiddenDim ×
              (Vector (Vector Weight32 shape.hiddenDim) shape.outputDim ×
                (Vector Weight32 shape.outputDim ×
                  (Vector Utility32 shape.hiddenDim ×
                    (Vector UInt64 shape.hiddenDim × UnitRate32)))))))))
def trunkStateBodyFormat (shape : Shape) : Checkpoint.Format (TrunkStateBody shape) :=
  let matIn := matrixFormat weightFormat shape.hiddenDim shape.inputDim
  let vecH := weightFormat.vector shape.hiddenDim
  let matOut := matrixFormat weightFormat shape.outputDim shape.hiddenDim
  let vecO := weightFormat.vector shape.outputDim
  let vecU := utilityFormat.vector shape.hiddenDim
  let vecA := Checkpoint.u64Codec.format.vector shape.hiddenDim
  matIn.pair (vecH.pair (matOut.pair (vecO.pair
    (matIn.pair (vecH.pair (matOut.pair (vecO.pair
      (vecU.pair (vecA.pair unitRateFormat)))))))))
def trunkStateBodyFormat_boundedExact (shape : Shape) :
    (trunkStateBodyFormat shape).BoundedExact :=
  let matIn := matrixFormat_boundedExact weightFormat_boundedExact shape.hiddenDim shape.inputDim
  let vecH := Checkpoint.Format.vector_boundedExact weightFormat_boundedExact shape.hiddenDim
  let matOut := matrixFormat_boundedExact weightFormat_boundedExact shape.outputDim shape.hiddenDim
  let vecO := Checkpoint.Format.vector_boundedExact weightFormat_boundedExact shape.outputDim
  let vecU := Checkpoint.Format.vector_boundedExact utilityFormat_boundedExact shape.hiddenDim
  let vecA := Checkpoint.Format.vector_boundedExact
    (Checkpoint.Format.ofCodecBounded Checkpoint.u64Codec_boundedCanonical) shape.hiddenDim
  Checkpoint.Format.pair_boundedExact (matIn.named 1)
    (Checkpoint.Format.pair_boundedExact (vecH.named 2)
      (Checkpoint.Format.pair_boundedExact (matOut.named 3)
        (Checkpoint.Format.pair_boundedExact (vecO.named 4)
          (Checkpoint.Format.pair_boundedExact (matIn.named 5)
            (Checkpoint.Format.pair_boundedExact (vecH.named 6)
              (Checkpoint.Format.pair_boundedExact (matOut.named 7)
                (Checkpoint.Format.pair_boundedExact (vecO.named 8)
                  (Checkpoint.Format.pair_boundedExact (vecU.named 9)
                    (Checkpoint.Format.pair_boundedExact (vecA.named 10)
                      (unitRateFormat_boundedExact.named 11))))))))))
def trunkStateBody {shape : Shape} (state : TrunkState shape) : TrunkStateBody shape :=
  (state.wIn, (state.bHidden, (state.wOut, (state.bOut,
    (state.eIn, (state.eBias, (state.eOut, (state.eOutBias,
      (state.utility, (state.age, state.replacementAcc))))))))))
@[expose] def trunkStateFormat (shape : Shape) : Checkpoint.Format (TrunkState shape) :=
  ((trunkStateBodyFormat shape).pair xoshiroFormat).map
    (fun r => ⟨r.1.1, r.1.2.1, r.1.2.2.1, r.1.2.2.2.1, r.1.2.2.2.2.1, r.1.2.2.2.2.2.1,
      r.1.2.2.2.2.2.2.1, r.1.2.2.2.2.2.2.2.1, r.1.2.2.2.2.2.2.2.2.1, r.1.2.2.2.2.2.2.2.2.2.1,
      r.1.2.2.2.2.2.2.2.2.2.2, r.2.val, r.2.property⟩)
    (fun state => (trunkStateBody state, ⟨state.rng, state.rngNonzero⟩))
def trunkStateFormat_boundedExact (shape : Shape) : (trunkStateFormat shape).BoundedExact :=
  Checkpoint.Format.map_boundedExact
    (Checkpoint.Format.pair_boundedExact ((trunkStateBodyFormat_boundedExact shape).named 1)
      (xoshiroFormat_boundedExact.named 2))
    (fun state => by cases state; rfl)
    (fun raw => by rcases raw with ⟨⟨_, _, _, _, _, _, _, _, _, _, _⟩, ⟨_, _⟩⟩; rfl)
    0x54524e4b53544154
@[expose] def trunkStateMaxBytes (shape : Shape) : Nat := 8 * shape.paramCount + 12 * shape.hiddenDim + 36
theorem trunkStateFormat_maxBytes_eq (shape : Shape) :
    (trunkStateFormat_boundedExact shape).bounds.maxBytes = trunkStateMaxBytes shape := by
  simp only [trunkStateFormat_boundedExact, trunkStateBodyFormat_boundedExact,
    matrixFormat_boundedExact, weightFormat_boundedExact, utilityFormat_boundedExact,
    unitRateFormat_boundedExact, bounded32Format_boundedExact, xoshiroFormat_boundedExact,
    xoshiroRawFormat_boundedExact, Checkpoint.Format.BoundedExact.named,
    Checkpoint.Format.map_boundedExact, Checkpoint.Format.pair_boundedExact,
    Checkpoint.Format.vector_boundedExact, Checkpoint.Format.filterMap_boundedExact,
    Checkpoint.Format.filterMapRange32_boundedExact, Checkpoint.Format.ofCodecBounded,
    Checkpoint.binary32Codec_boundedCanonical, Checkpoint.u64Codec_boundedCanonical,
    Checkpoint.CodecResourceBounds.wrap, Checkpoint.CodecResourceBounds.pair,
    Checkpoint.CodecResourceBounds.repeatCount, Checkpoint.CodecResourceBounds.fixedBytes,
    trunkStateMaxBytes, Shape.paramCount]
  have h1 : shape.hiddenDim * (shape.inputDim * 4) = 4 * (shape.hiddenDim * shape.inputDim) := by
    rw [← Nat.mul_assoc, Nat.mul_comm (shape.hiddenDim * shape.inputDim) 4]
  have h2 : shape.outputDim * (shape.hiddenDim * 4) = 4 * (shape.outputDim * shape.hiddenDim) := by
    rw [← Nat.mul_assoc, Nat.mul_comm (shape.outputDim * shape.hiddenDim) 4]
  rw [h1, h2]; omega
theorem trunkStateMaxBytes_lt_pow32 (shape : Shape) : trunkStateMaxBytes shape < 2 ^ 32 := by
  have hi := shape.inputBound; have hh := shape.hiddenBound; have ho := shape.outputBound
  unfold maxDim at hi hh ho
  have h1 : shape.hiddenDim * shape.inputDim ≤ 8192 * 8192 := Nat.mul_le_mul hh hi
  have h2 : shape.outputDim * shape.hiddenDim ≤ 8192 * 8192 := Nat.mul_le_mul ho hh
  unfold trunkStateMaxBytes Shape.paramCount; omega
@[expose] def trunkFamilyId : UInt64 := 0x4b4e52544d433256
@[expose] def trunkEnvelopeVersion : UInt32 := 1
def xoshiroLayout : Checkpoint.WireLayout → Prop :=
  Checkpoint.WireLayout.exact (.refine 0x4e5a584f53484952 (.iso 0x584f534849524f30 (.pair (.field 1 .u64) (.pair (.field 2 .u64) (.pair (.field 3 .u64) (.field 4 .u64))))))
theorem xoshiroFormat_layout_eq : xoshiroFormat_boundedExact.layout = xoshiroLayout := by
  simp only [xoshiroLayout, xoshiroFormat_boundedExact, xoshiroRawFormat_boundedExact, Checkpoint.Format.BoundedExact.named, Checkpoint.Format.filterMap_boundedExact, Checkpoint.Format.map_boundedExact, Checkpoint.Format.pair_boundedExact, Checkpoint.Format.ofCodecBounded, Checkpoint.u64Codec_boundedCanonical, Checkpoint.WireLayout.map1_exact, Checkpoint.WireLayout.map2_exact]
def trunkStateBodyTailLayout : Checkpoint.WireLayout → Prop :=
  let w := Checkpoint.WireLayout.range32 weightDomain.range.lower.bits weightDomain.range.upper.bits .binary32
  let u := Checkpoint.WireLayout.range32 utilityRange.lower.bits utilityRange.upper.bits .binary32
  let r := Checkpoint.WireLayout.range32 unitRange.lower.bits unitRange.upper.bits .binary32
  let mat := Checkpoint.WireLayout.vector (.vector w); let vecW := Checkpoint.WireLayout.vector w
  Checkpoint.WireLayout.exact (.pair (.field 6 vecW) (.pair (.field 7 mat) (.pair (.field 8 vecW) (.pair (.field 9 (.vector u)) (.pair (.field 10 (.vector .u64)) (.field 11 r))))))
def trunkStateBodyLayout : Checkpoint.WireLayout → Prop :=
  let w := Checkpoint.WireLayout.range32 weightDomain.range.lower.bits weightDomain.range.upper.bits .binary32
  let mat := Checkpoint.WireLayout.exact (.vector (.vector w)); let vecW := Checkpoint.WireLayout.exact (.vector w)
  Checkpoint.WireLayout.map2 .pair (Checkpoint.WireLayout.map1 (.field 1) mat) (Checkpoint.WireLayout.map2 .pair (Checkpoint.WireLayout.map1 (.field 2) vecW) (Checkpoint.WireLayout.map2 .pair (Checkpoint.WireLayout.map1 (.field 3) mat) (Checkpoint.WireLayout.map2 .pair (Checkpoint.WireLayout.map1 (.field 4) vecW) (Checkpoint.WireLayout.map2 .pair (Checkpoint.WireLayout.map1 (.field 5) mat) trunkStateBodyTailLayout))))
def trunkStateLayout : Checkpoint.WireLayout → Prop :=
  Checkpoint.WireLayout.map1 (.iso 0x54524e4b53544154) (Checkpoint.WireLayout.map2 .pair (Checkpoint.WireLayout.map1 (.field 1) trunkStateBodyLayout) (Checkpoint.WireLayout.map1 (.field 2) xoshiroLayout))
theorem trunkStateFormat_layout_eq (shape : Shape) : (trunkStateFormat_boundedExact shape).layout = trunkStateLayout := by
  simp only [trunkStateLayout, trunkStateBodyLayout, trunkStateBodyTailLayout, xoshiroLayout, trunkStateFormat_boundedExact, trunkStateBodyFormat_boundedExact, matrixFormat_boundedExact, weightFormat_boundedExact, utilityFormat_boundedExact, unitRateFormat_boundedExact, bounded32Format_boundedExact, xoshiroFormat_boundedExact, xoshiroRawFormat_boundedExact, Checkpoint.Format.BoundedExact.named, Checkpoint.Format.map_boundedExact, Checkpoint.Format.pair_boundedExact, Checkpoint.Format.vector_boundedExact, Checkpoint.Format.filterMap_boundedExact, Checkpoint.Format.filterMapRange32_boundedExact, Checkpoint.Format.ofCodecBounded, Checkpoint.binary32Codec_boundedCanonical, Checkpoint.u64Codec_boundedCanonical, Checkpoint.WireLayout.map1_exact, Checkpoint.WireLayout.map2_exact]
theorem xoshiroLayout_specHash : Checkpoint.WireLayout.SpecHash xoshiroLayout 0x3e964925964dd8a9 := by
  unfold xoshiroLayout; exact .of_exact (by decide)
theorem trunkStateBodyTailLayout_specHash : Checkpoint.WireLayout.SpecHash trunkStateBodyTailLayout 0x433f565fadb6b2c3 := by
  unfold trunkStateBodyTailLayout; refine .of_exact ?_
  have hVecW : (Checkpoint.WireLayout.vector (.range32 weightDomain.range.lower.bits weightDomain.range.upper.bits .binary32)).hash = 0x3e7e91a7563ccb9c := by decide
  have hMat : (Checkpoint.WireLayout.vector (.vector (.range32 weightDomain.range.lower.bits weightDomain.range.upper.bits .binary32))).hash = 0xc232b8afa4b66bee := by decide
  have hTail3 : (Checkpoint.WireLayout.pair (.field 9 (.vector (.range32 utilityRange.lower.bits utilityRange.upper.bits .binary32))) (.pair (.field 10 (.vector .u64)) (.field 11 (.range32 unitRange.lower.bits unitRange.upper.bits .binary32)))).hash = 0x11224af89e638b97 := by decide
  simp only [Checkpoint.WireLayout.hash] at hVecW hMat hTail3 ⊢; rw [hMat, hVecW, hTail3]; decide
theorem trunkStateLayout_specHash : Checkpoint.WireLayout.SpecHash trunkStateLayout 0xcfa85c0fccb9ad56 := by
  have hVecW : Checkpoint.WireLayout.SpecHash (Checkpoint.WireLayout.exact (.vector (.range32 weightDomain.range.lower.bits weightDomain.range.upper.bits .binary32))) 0x3e7e91a7563ccb9c := .of_exact (by decide)
  have hMat : Checkpoint.WireLayout.SpecHash (Checkpoint.WireLayout.exact (.vector (.vector (.range32 weightDomain.range.lower.bits weightDomain.range.upper.bits .binary32)))) 0xc232b8afa4b66bee := .of_exact (by decide)
  have hBody : Checkpoint.WireLayout.SpecHash trunkStateBodyLayout 0xccb846e743ea9f4d := by
    unfold trunkStateBodyLayout
    exact Checkpoint.WireLayout.SpecHash.of_eq ((hMat.map1_field 1).map2_pair ((hVecW.map1_field 2).map2_pair ((hMat.map1_field 3).map2_pair ((hVecW.map1_field 4).map2_pair ((hMat.map1_field 5).map2_pair trunkStateBodyTailLayout_specHash))))) (by decide)
  unfold trunkStateLayout
  exact Checkpoint.WireLayout.SpecHash.of_eq (((hBody.map1_field 1).map2_pair (xoshiroLayout_specHash.map1_field 2)).map1_iso 0x54524e4b53544154) (by decide)
@[expose] def trunkSchemaTag : UInt64 := 0xf12316316f3e6577
@[expose] def trunkEnvelopeSpec (shape : Shape) : Checkpoint.EnvelopeSpec :=
  ⟨trunkFamilyId, trunkEnvelopeVersion, trunkSchemaTag, trunkStateLayout, trunkStateLayout_specHash.toLayoutExact _ _ _ (by decide), trunkStateMaxBytes shape, trunkStateMaxBytes_lt_pow32 shape⟩
def trunkEnvelopeFormat (shape : Shape) : Checkpoint.Format (TrunkState shape) := Checkpoint.taggedFormat (trunkEnvelopeSpec shape) (trunkStateFormat shape)
def trunkEnvelopeFormat_boundedExact (shape : Shape) : (trunkEnvelopeFormat shape).BoundedExact :=
  Checkpoint.taggedFormat_boundedExact (trunkEnvelopeSpec shape) (trunkStateFormat_boundedExact shape) (Nat.le_of_eq (trunkStateFormat_maxBytes_eq shape)) (trunkStateFormat_layout_eq shape).symm
end Acorn.CompactTrunk
