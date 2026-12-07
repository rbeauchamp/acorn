module

public import AcornContracts.PortableTrig
public import AcornContracts.Format
public import AcornContracts.Envelope

public section

namespace Acorn.DiagonalRtu

@[expose] def nuLogMinBits : UInt32 := 0xc1100000

@[expose] def nuLogMaxBits : UInt32 := 0x40800000

@[expose] def thetaLogMinBits : UInt32 := 0xc1400000

@[expose] def thetaLogMaxBits : UInt32 := 0x40800000

@[expose] def nuLogDefaultBits : UInt32 := 0xc0400000

@[expose] def thetaLogDefaultBits : UInt32 := 0xc0000000

@[expose] def nuLogRange : Interval32 where
  lower := ⟨nuLogMinBits⟩
  upper := ⟨nuLogMaxBits⟩
  lowerFinite := by decide
  upperFinite := by decide
  ordered := by decide

@[expose] def thetaLogRange : Interval32 where
  lower := ⟨thetaLogMinBits⟩
  upper := ⟨thetaLogMaxBits⟩
  lowerFinite := by decide
  upperFinite := by decide
  ordered := by decide

abbrev NuLogParam := Bounded32 nuLogRange

abbrev ThetaLogParam := Bounded32 thetaLogRange

@[expose] def NuLogParam.project (raw : Binary32) : NuLogParam :=
  Bounded32.project nuLogRange raw

@[expose] def NuLogParam.admit (raw : Binary32) : Option NuLogParam :=
  Bounded32.admit nuLogRange raw

@[expose] def NuLogParam.default : NuLogParam :=
  ⟨⟨nuLogDefaultBits⟩, by decide⟩

@[expose] def ThetaLogParam.project (raw : Binary32) : ThetaLogParam :=
  Bounded32.project thetaLogRange raw

@[expose] def ThetaLogParam.admit (raw : Binary32) : Option ThetaLogParam :=
  Bounded32.admit thetaLogRange raw

@[expose] def ThetaLogParam.default : ThetaLogParam :=
  ⟨⟨thetaLogDefaultBits⟩, by decide⟩

structure Finite32 where
  value : Binary32
  finite : value.Finite
  deriving DecidableEq

@[expose] def Finite32.zero : Finite32 :=
  ⟨Binary32.zero, by decide⟩

@[expose] def Finite32.admit (raw : Binary32) : Option Finite32 :=
  if h : raw.Finite then some ⟨raw, h⟩ else none

@[expose] def Finite32.orFallback (fallback : Finite32) (raw : Binary32) : Finite32 :=
  if h : raw.Finite then ⟨raw, h⟩ else fallback

theorem Finite32.admit_self (stored : Finite32) :
    Finite32.admit stored.value = some stored := by
  simp only [Finite32.admit, dite_eq_left stored.finite]

theorem Finite32.admit_exact (raw : Binary32) (stored : Finite32)
    (h : Finite32.admit raw = some stored) : stored.value = raw ∧ raw.Finite := by
  unfold Finite32.admit at h
  split at h
  · rename_i hFin
    cases h
    exact ⟨rfl, hFin⟩
  · contradiction

theorem Finite32.admit_refuses (raw : Binary32) :
    Finite32.admit raw = none ↔ ¬ raw.Finite := by
  simp [Finite32.admit]

@[expose] def dgammaSmallThreshold : Binary64 := ⟨0x3d70000000000000⟩

@[expose] def dgammaDNuLogWide (nu r gamma : Binary64) : Binary64 :=
  if nu.isNaN || nu.less PortableTrig.zero64 || r.isNaN || gamma.isNaN then
    PortableTrig.qNaN64
  else if PortableTrig.isZero64 nu then
    PortableTrig.zero64
  else if nu.less dgammaSmallThreshold then
    PortableTrig.sqrtWide (nu.mul PortableTrig.half64)
  else if PortableTrig.isZero64 gamma then
    PortableTrig.zero64
  else
    ((r.mul r).mul nu).div gamma

structure UnitDynamics where
  nu : Binary64
  theta : Binary64
  r : Binary64
  cosTheta : Binary64
  sinTheta : Binary64
  g : Binary64
  phi : Binary64
  s : Binary64
  gamma : Binary64
  dgDNuLog : Binary64
  dphiDNuLog : Binary64
  dgDThetaLog : Binary64
  dphiDThetaLog : Binary64
  dgammaDNuLog : Binary64
  deriving DecidableEq

@[expose] def UnitDynamics.compute (nuLog : NuLogParam) (thetaLog : ThetaLogParam) :
    UnitDynamics :=
  let nu := Portable.expWide nuLog.value
  let theta := Portable.expWide thetaLog.value
  let r := PortableTrig.expWide64 nu.negate
  let sc := PortableTrig.sincosWide theta
  let g := r.mul sc.1
  let phi := r.mul sc.2
  let s := PortableTrig.expm1NegWide (PortableTrig.two64.mul nu)
  let gamma := PortableTrig.sqrtWide s
  let dgDNuLog := g.negate.mul nu
  let dphiDNuLog := phi.negate.mul nu
  let dgDThetaLog := phi.negate.mul theta
  let dphiDThetaLog := g.mul theta
  let dgammaDNuLog := dgammaDNuLogWide nu r gamma
  {
    nu := nu
    theta := theta
    r := r
    cosTheta := sc.1
    sinTheta := sc.2
    g := g
    phi := phi
    s := s
    gamma := gamma
    dgDNuLog := dgDNuLog
    dphiDNuLog := dphiDNuLog
    dgDThetaLog := dgDThetaLog
    dphiDThetaLog := dphiDThetaLog
    dgammaDNuLog := dgammaDNuLog
  }

inductive RecurrentActivation where
  | relu
  | tanh
  deriving DecidableEq, Repr

@[expose] def RecurrentActivation.eval64 (act : RecurrentActivation) (z : Binary64) : Binary64 :=
  match act with
  | .relu => if z.less PortableTrig.zero64 then PortableTrig.zero64 else z
  | .tanh => PortableTrig.tanhWide64 z

@[expose] def RecurrentActivation.deriv64 (act : RecurrentActivation) (z : Binary64) : Binary64 :=
  match act with
  | .relu => if PortableTrig.zero64.less z then PortableTrig.one64 else PortableTrig.zero64
  | .tanh =>
    let y := PortableTrig.tanhWide64 z
    PortableTrig.one64.sub (y.mul y)

inductive PostActivation where
  | identity
  | relu
  | tanh
  | silu
  deriving DecidableEq, Repr

@[expose] def PostActivation.eval64 (act : PostActivation) (z : Binary64) : Binary64 :=
  match act with
  | .identity => z
  | .relu => if z.less PortableTrig.zero64 then PortableTrig.zero64 else z
  | .tanh => PortableTrig.tanhWide64 z
  | .silu => z.mul (PortableTrig.sigmoidWide64 z)

@[expose] def PostActivation.deriv64 (act : PostActivation) (z : Binary64) : Binary64 :=
  match act with
  | .identity => PortableTrig.one64
  | .relu => if PortableTrig.zero64.less z then PortableTrig.one64 else PortableTrig.zero64
  | .tanh =>
    let y := PortableTrig.tanhWide64 z
    PortableTrig.one64.sub (y.mul y)
  | .silu =>
    let s := PortableTrig.sigmoidWide64 z
    s.mul (PortableTrig.one64.add (z.mul (PortableTrig.one64.sub s)))

structure Params (units inputDim : Nat) where
  nuLog : Vector NuLogParam units
  thetaLog : Vector ThetaLogParam units
  wx1 : Vector (Vector Finite32 inputDim) units
  wx2 : Vector (Vector Finite32 inputDim) units

@[expose] def Params.zero (units inputDim : Nat) : Params units inputDim where
  nuLog := Vector.replicate units NuLogParam.default
  thetaLog := Vector.replicate units ThetaLogParam.default
  wx1 := Vector.replicate units (Vector.replicate inputDim Finite32.zero)
  wx2 := Vector.replicate units (Vector.replicate inputDim Finite32.zero)

structure LinearState (units inputDim : Nat) where
  h1 : Vector Finite32 units
  h2 : Vector Finite32 units
  dNu1 : Vector Finite32 units
  dNu2 : Vector Finite32 units
  dTheta1 : Vector Finite32 units
  dTheta2 : Vector Finite32 units
  dWxDiag : Vector (Vector Finite32 inputDim) units
  dWxCross : Vector (Vector Finite32 inputDim) units

@[expose] def LinearState.zero (units inputDim : Nat) : LinearState units inputDim where
  h1 := Vector.replicate units Finite32.zero
  h2 := Vector.replicate units Finite32.zero
  dNu1 := Vector.replicate units Finite32.zero
  dNu2 := Vector.replicate units Finite32.zero
  dTheta1 := Vector.replicate units Finite32.zero
  dTheta2 := Vector.replicate units Finite32.zero
  dWxDiag := Vector.replicate units (Vector.replicate inputDim Finite32.zero)
  dWxCross := Vector.replicate units (Vector.replicate inputDim Finite32.zero)

structure NonLinearState (units inputDim : Nat) where
  h1 : Vector Finite32 units
  h2 : Vector Finite32 units
  dNu1 : Vector Finite32 units
  dNu2 : Vector Finite32 units
  dTheta1 : Vector Finite32 units
  dTheta2 : Vector Finite32 units
  dWx11 : Vector (Vector Finite32 inputDim) units
  dWx21 : Vector (Vector Finite32 inputDim) units
  dWx12 : Vector (Vector Finite32 inputDim) units
  dWx22 : Vector (Vector Finite32 inputDim) units

@[expose] def NonLinearState.zero (units inputDim : Nat) : NonLinearState units inputDim where
  h1 := Vector.replicate units Finite32.zero
  h2 := Vector.replicate units Finite32.zero
  dNu1 := Vector.replicate units Finite32.zero
  dNu2 := Vector.replicate units Finite32.zero
  dTheta1 := Vector.replicate units Finite32.zero
  dTheta2 := Vector.replicate units Finite32.zero
  dWx11 := Vector.replicate units (Vector.replicate inputDim Finite32.zero)
  dWx21 := Vector.replicate units (Vector.replicate inputDim Finite32.zero)
  dWx12 := Vector.replicate units (Vector.replicate inputDim Finite32.zero)
  dWx22 := Vector.replicate units (Vector.replicate inputDim Finite32.zero)

structure LinearStepOutput (units : Nat) where
  out1 : Vector Binary32 units
  out2 : Vector Binary32 units
  pre1 : Vector Finite32 units
  pre2 : Vector Finite32 units

structure NonLinearStepOutput (units : Nat) where
  out1 : Vector Finite32 units
  out2 : Vector Finite32 units
  deriv1 : Vector Binary32 units
  deriv2 : Vector Binary32 units

structure ParamGrad (units inputDim : Nat) where
  dNuLog : Vector Binary32 units
  dThetaLog : Vector Binary32 units
  dWx1 : Vector (Vector Binary32 inputDim) units
  dWx2 : Vector (Vector Binary32 inputDim) units

structure SpatialTemporalBoundary (inputDim : Nat) where
  dxInstantaneous : Vector Binary32 inputDim
  stopGradientOnPrevState : Bool
  temporalCreditToInput : Bool
  stopGradientEnforced : stopGradientOnPrevState = true
  instantaneousOnly : temporalCreditToInput = false

@[expose] def SpatialTemporalBoundary.mkInstantaneous {inputDim : Nat}
    (dx : Vector Binary32 inputDim) : SpatialTemporalBoundary inputDim where
  dxInstantaneous := dx
  stopGradientOnPrevState := true
  temporalCreditToInput := false
  stopGradientEnforced := rfl
  instantaneousOnly := rfl

inductive RtuSite where
  | visit
  | compare
  | read
  | dynamics
  | dotTerm
  | stateUpdate
  | traceScalar
  | traceInput
  | gradScalar
  | gradInput
  | spatialInput
  deriving DecidableEq, Repr

instance : CostSite RtuSite where
  visit := .visit
  compare := .compare
  read := .read

@[expose] def dotProduct64Costed {inputDim : Nat} (row : Vector Finite32 inputDim)
    (x : Vector Binary32 inputDim) :
    CostedWith RtuSite Binary64 := do
  let indices ← CostedWith.finRange inputDim
  CostedWith.foldl
    (fun acc j =>
      CostedWith.op .dotTerm
        (acc.add ((Conversion.widen (row.get j).value).mul (Conversion.widen (x.get j)))))
    PortableTrig.zero64 indices

@[expose] def dotProduct64 {inputDim : Nat} (row : Vector Finite32 inputDim)
    (x : Vector Binary32 inputDim) : Binary64 :=
  (dotProduct64Costed row x).val

theorem dotProduct64_def {inputDim : Nat} (row : Vector Finite32 inputDim)
    (x : Vector Binary32 inputDim) :
    dotProduct64 row x =
      (List.finRange inputDim).foldl
        (fun acc j =>
          acc.add ((Conversion.widen (row.get j).value).mul (Conversion.widen (x.get j))))
        PortableTrig.zero64 := by
  simp [dotProduct64, dotProduct64Costed, CostedWith.bind_val,
    CostedWith.finRange_val, CostedWith.foldl_val, CostedWith.op_val]

@[expose] def dotProductWork (κ : CostsOf RtuSite) (inputDim : Nat) : Nat :=
  Library.finRange.control (κ .visit) inputDim +
    Library.foldl.work (κ .visit) inputDim (κ .dotTerm)

theorem dotProduct64Costed_within {inputDim : Nat} (row : Vector Finite32 inputDim)
    (x : Vector Binary32 inputDim) (κ : CostsOf RtuSite) :
    (dotProduct64Costed row x).Within κ (dotProductWork κ inputDim) := by
  unfold dotProduct64Costed dotProductWork
  refine CostedWith.bind_within (CostedWith.finRange_within inputDim κ) ?_
  rw [CostedWith.finRange_val]
  have hFold := CostedWith.foldl_within
    (step := fun acc j =>
      CostedWith.op .dotTerm
        (acc.add ((Conversion.widen (row.get j).value).mul (Conversion.widen (x.get j)))))
    (init := PortableTrig.zero64)
    (items := List.finRange inputDim)
    (κ := κ) (bound := κ .dotTerm)
    (fun _ _ _ => CostedWith.op_within .dotTerm _ κ)
  rw [List.length_finRange] at hFold
  exact hFold

@[expose] def linearPre1 (dyn : UnitDynamics) (h1Prev h2Prev u1 : Binary64) : Binary64 :=
  ((dyn.g.mul h1Prev).sub (dyn.phi.mul h2Prev)).add (dyn.gamma.mul u1)

@[expose] def linearPre2 (dyn : UnitDynamics) (h1Prev h2Prev u2 : Binary64) : Binary64 :=
  ((dyn.g.mul h2Prev).add (dyn.phi.mul h1Prev)).add (dyn.gamma.mul u2)

@[expose] def linearDNu1Next (dyn : UnitDynamics) (h1Prev h2Prev e1Prev e2Prev u1 : Binary64) :
    Binary64 :=
  ((((dyn.dgDNuLog.mul h1Prev).add (dyn.g.mul e1Prev)).sub (dyn.dphiDNuLog.mul h2Prev)).sub
    (dyn.phi.mul e2Prev)).add (dyn.dgammaDNuLog.mul u1)

@[expose] def linearDNu2Next (dyn : UnitDynamics) (h1Prev h2Prev e1Prev e2Prev u2 : Binary64) :
    Binary64 :=
  ((((dyn.dgDNuLog.mul h2Prev).add (dyn.g.mul e2Prev)).add (dyn.dphiDNuLog.mul h1Prev)).add
    (dyn.phi.mul e1Prev)).add (dyn.dgammaDNuLog.mul u2)

@[expose] def linearDTheta1Next (dyn : UnitDynamics) (h1Prev h2Prev e1Prev e2Prev : Binary64) :
    Binary64 :=
  (((dyn.dgDThetaLog.mul h1Prev).add (dyn.g.mul e1Prev)).sub (dyn.dphiDThetaLog.mul h2Prev)).sub
    (dyn.phi.mul e2Prev)

@[expose] def linearDTheta2Next (dyn : UnitDynamics) (h1Prev h2Prev e1Prev e2Prev : Binary64) :
    Binary64 :=
  (((dyn.dgDThetaLog.mul h2Prev).add (dyn.g.mul e2Prev)).add (dyn.dphiDThetaLog.mul h1Prev)).add
    (dyn.phi.mul e1Prev)

@[expose] def linearDWxDiagNext (dyn : UnitDynamics) (diagPrev crossPrev xj : Binary64) :
    Binary64 :=
  ((dyn.g.mul diagPrev).sub (dyn.phi.mul crossPrev)).add (dyn.gamma.mul xj)

@[expose] def linearDWxCrossNext (dyn : UnitDynamics) (diagPrev crossPrev : Binary64) :
    Binary64 :=
  (dyn.g.mul crossPrev).add (dyn.phi.mul diagPrev)

structure LinearUnitResult (inputDim : Nat) where
  h1 : Finite32
  h2 : Finite32
  out1 : Binary32
  out2 : Binary32
  dNu1 : Finite32
  dNu2 : Finite32
  dTheta1 : Finite32
  dTheta2 : Finite32
  dWxDiag : Vector Finite32 inputDim
  dWxCross : Vector Finite32 inputDim

@[expose] def linearUnitStepCosted {units inputDim : Nat} (act : PostActivation)
    (params : Params units inputDim) (state : LinearState units inputDim)
    (x : Vector Binary32 inputDim) (i : Fin units) :
    CostedWith RtuSite (LinearUnitResult inputDim) := do
  let dyn ← CostedWith.op .dynamics
    (UnitDynamics.compute (params.nuLog.get i) (params.thetaLog.get i))
  let u1 ← dotProduct64Costed (params.wx1.get i) x
  let u2 ← dotProduct64Costed (params.wx2.get i) x
  let h1Prev := Conversion.widen (state.h1.get i).value
  let h2Prev := Conversion.widen (state.h2.get i).value
  let stateOut ← CostedWith.op .stateUpdate (
    let h1Next := Finite32.orFallback (state.h1.get i)
      (Conversion.narrow (linearPre1 dyn h1Prev h2Prev u1))
    let h2Next := Finite32.orFallback (state.h2.get i)
      (Conversion.narrow (linearPre2 dyn h1Prev h2Prev u2))
    let out1 := Conversion.narrow (act.eval64 (Conversion.widen h1Next.value))
    let out2 := Conversion.narrow (act.eval64 (Conversion.widen h2Next.value))
    (h1Next, h2Next, out1, out2))
  let scalarTraces ← CostedWith.op .traceScalar (
    let dNu1Next := Finite32.orFallback (state.dNu1.get i) (Conversion.narrow
      (linearDNu1Next dyn h1Prev h2Prev (Conversion.widen (state.dNu1.get i).value)
        (Conversion.widen (state.dNu2.get i).value) u1))
    let dNu2Next := Finite32.orFallback (state.dNu2.get i) (Conversion.narrow
      (linearDNu2Next dyn h1Prev h2Prev (Conversion.widen (state.dNu1.get i).value)
        (Conversion.widen (state.dNu2.get i).value) u2))
    let dTheta1Next := Finite32.orFallback (state.dTheta1.get i) (Conversion.narrow
      (linearDTheta1Next dyn h1Prev h2Prev (Conversion.widen (state.dTheta1.get i).value)
        (Conversion.widen (state.dTheta2.get i).value)))
    let dTheta2Next := Finite32.orFallback (state.dTheta2.get i) (Conversion.narrow
      (linearDTheta2Next dyn h1Prev h2Prev (Conversion.widen (state.dTheta1.get i).value)
        (Conversion.widen (state.dTheta2.get i).value)))
    (dNu1Next, dNu2Next, dTheta1Next, dTheta2Next))
  let diagRowPrev := state.dWxDiag.get i
  let crossRowPrev := state.dWxCross.get i
  let dWxDiagRow ← CostedWith.ofFn fun j : Fin inputDim =>
    CostedWith.op .traceInput
      (Finite32.orFallback (diagRowPrev.get j)
        (Conversion.narrow
          (linearDWxDiagNext dyn (Conversion.widen (diagRowPrev.get j).value)
            (Conversion.widen (crossRowPrev.get j).value) (Conversion.widen (x.get j)))))
  let dWxCrossRow ← CostedWith.ofFn fun j : Fin inputDim =>
    CostedWith.op .traceInput
      (Finite32.orFallback (crossRowPrev.get j)
        (Conversion.narrow
          (linearDWxCrossNext dyn (Conversion.widen (diagRowPrev.get j).value)
            (Conversion.widen (crossRowPrev.get j).value))))
  CostedWith.pure {
    h1 := stateOut.1
    h2 := stateOut.2.1
    out1 := stateOut.2.2.1
    out2 := stateOut.2.2.2
    dNu1 := scalarTraces.1
    dNu2 := scalarTraces.2.1
    dTheta1 := scalarTraces.2.2.1
    dTheta2 := scalarTraces.2.2.2
    dWxDiag := dWxDiagRow
    dWxCross := dWxCrossRow
  }

@[expose] def linearUnitWork (κ : CostsOf RtuSite) (inputDim : Nat) : Nat :=
  κ .dynamics + dotProductWork κ inputDim + dotProductWork κ inputDim +
    κ .stateUpdate + κ .traceScalar +
    Library.ofFn.work (κ .visit) inputDim (κ .traceInput) +
    Library.ofFn.work (κ .visit) inputDim (κ .traceInput)

theorem linearUnitStepCosted_within {units inputDim : Nat} (act : PostActivation)
    (params : Params units inputDim) (state : LinearState units inputDim)
    (x : Vector Binary32 inputDim) (i : Fin units) (κ : CostsOf RtuSite) :
    (linearUnitStepCosted act params state x i).Within κ (linearUnitWork κ inputDim) := by
  unfold linearUnitStepCosted linearUnitWork
  refine CostedWith.Within.mono
    (a := κ .dynamics + (dotProductWork κ inputDim + (dotProductWork κ inputDim +
      (κ .stateUpdate + (κ .traceScalar +
        (Library.ofFn.work (κ .visit) inputDim (κ .traceInput) +
          (Library.ofFn.work (κ .visit) inputDim (κ .traceInput) + 0))))))) ?_ (by omega)
  refine CostedWith.bind_within_all (CostedWith.op_within .dynamics _ κ) fun _ => ?_
  refine CostedWith.bind_within_all (dotProduct64Costed_within (params.wx1.get i) x κ) fun _ => ?_
  refine CostedWith.bind_within_all (dotProduct64Costed_within (params.wx2.get i) x κ) fun _ => ?_
  refine CostedWith.bind_within_all (CostedWith.op_within .stateUpdate _ κ) fun _ => ?_
  refine CostedWith.bind_within_all (CostedWith.op_within .traceScalar _ κ) fun _ => ?_
  refine CostedWith.bind_within_all
    (CostedWith.ofFn_within (fun _ => CostedWith.op_within .traceInput _ κ)) fun _ => ?_
  refine CostedWith.bind_within_all
    (CostedWith.ofFn_within (fun _ => CostedWith.op_within .traceInput _ κ)) fun _ => ?_
  exact CostedWith.pure_within _ κ

@[expose] def linearStepCosted {units inputDim : Nat} (act : PostActivation)
    (params : Params units inputDim) (state : LinearState units inputDim)
    (x : Vector Binary32 inputDim) :
    CostedWith RtuSite (LinearStepOutput units × LinearState units inputDim) := do
  let rows ← CostedWith.ofFn (linearUnitStepCosted act params state x)
  let h1 ← CostedWith.mapVector (fun r => CostedWith.op .read r.h1) rows
  let h2 ← CostedWith.mapVector (fun r => CostedWith.op .read r.h2) rows
  let out1 ← CostedWith.mapVector (fun r => CostedWith.op .read r.out1) rows
  let out2 ← CostedWith.mapVector (fun r => CostedWith.op .read r.out2) rows
  let dNu1 ← CostedWith.mapVector (fun r => CostedWith.op .read r.dNu1) rows
  let dNu2 ← CostedWith.mapVector (fun r => CostedWith.op .read r.dNu2) rows
  let dTheta1 ← CostedWith.mapVector (fun r => CostedWith.op .read r.dTheta1) rows
  let dTheta2 ← CostedWith.mapVector (fun r => CostedWith.op .read r.dTheta2) rows
  let dWxDiag ← CostedWith.mapVector (fun r => CostedWith.op .read r.dWxDiag) rows
  let dWxCross ← CostedWith.mapVector (fun r => CostedWith.op .read r.dWxCross) rows
  CostedWith.pure (
    { out1 := out1, out2 := out2, pre1 := h1, pre2 := h2 },
    {
      h1 := h1
      h2 := h2
      dNu1 := dNu1
      dNu2 := dNu2
      dTheta1 := dTheta1
      dTheta2 := dTheta2
      dWxDiag := dWxDiag
      dWxCross := dWxCross
    })

@[expose] def linearStep {units inputDim : Nat} (act : PostActivation)
    (params : Params units inputDim) (state : LinearState units inputDim)
    (x : Vector Binary32 inputDim) :
    LinearStepOutput units × LinearState units inputDim :=
  (linearStepCosted act params state x).val

@[expose] def linearStepWork (κ : CostsOf RtuSite) (units inputDim : Nat) : Nat :=
  Library.ofFn.work (κ .visit) units (linearUnitWork κ inputDim) +
    10 * Library.vectorMap.work (κ .visit) units (κ .read)

theorem linearStepCosted_within {units inputDim : Nat} (act : PostActivation)
    (params : Params units inputDim) (state : LinearState units inputDim)
    (x : Vector Binary32 inputDim) (κ : CostsOf RtuSite) :
    (linearStepCosted act params state x).Within κ (linearStepWork κ units inputDim) := by
  unfold linearStepCosted linearStepWork
  let r := Library.vectorMap.work (κ .visit) units (κ .read)
  refine CostedWith.Within.mono
    (a := Library.ofFn.work (κ .visit) units (linearUnitWork κ inputDim) +
      (r + (r + (r + (r + (r + (r + (r + (r + (r + (r + 0))))))))))) ?_ (by omega)
  refine CostedWith.bind_within_all
    (CostedWith.ofFn_within (fun i => linearUnitStepCosted_within act params state x i κ)) fun _ => ?_
  refine CostedWith.bind_within_all (CostedWith.mapVector_within (fun _ _ => CostedWith.op_within .read _ κ)) fun _ => ?_
  refine CostedWith.bind_within_all (CostedWith.mapVector_within (fun _ _ => CostedWith.op_within .read _ κ)) fun _ => ?_
  refine CostedWith.bind_within_all (CostedWith.mapVector_within (fun _ _ => CostedWith.op_within .read _ κ)) fun _ => ?_
  refine CostedWith.bind_within_all (CostedWith.mapVector_within (fun _ _ => CostedWith.op_within .read _ κ)) fun _ => ?_
  refine CostedWith.bind_within_all (CostedWith.mapVector_within (fun _ _ => CostedWith.op_within .read _ κ)) fun _ => ?_
  refine CostedWith.bind_within_all (CostedWith.mapVector_within (fun _ _ => CostedWith.op_within .read _ κ)) fun _ => ?_
  refine CostedWith.bind_within_all (CostedWith.mapVector_within (fun _ _ => CostedWith.op_within .read _ κ)) fun _ => ?_
  refine CostedWith.bind_within_all (CostedWith.mapVector_within (fun _ _ => CostedWith.op_within .read _ κ)) fun _ => ?_
  refine CostedWith.bind_within_all (CostedWith.mapVector_within (fun _ _ => CostedWith.op_within .read _ κ)) fun _ => ?_
  refine CostedWith.bind_within_all (CostedWith.mapVector_within (fun _ _ => CostedWith.op_within .read _ κ)) fun _ => ?_
  exact CostedWith.pure_within _ κ

theorem linearStepWork_unit_bound (units inputDim : Nat) :
    linearStepWork (fun _ => 1) units inputDim ≤ 11 + 30 * units + 10 * (units * inputDim) := by
  unfold linearStepWork linearUnitWork dotProductWork Library.work Library.control Library.passes
  have hmul : units * (1 + (inputDim + 1 + (inputDim * 1 + (inputDim + 1))) +
      (inputDim + 1 + (inputDim * 1 + (inputDim + 1))) + 1 + 1 +
      (inputDim * 1 + (inputDim + 1)) + (inputDim * 1 + (inputDim + 1))) =
      9 * units + 10 * (units * inputDim) := by
    have h1 : 1 + (inputDim + 1 + (inputDim * 1 + (inputDim + 1))) +
        (inputDim + 1 + (inputDim * 1 + (inputDim + 1))) + 1 + 1 +
        (inputDim * 1 + (inputDim + 1)) + (inputDim * 1 + (inputDim + 1)) =
        9 + 10 * inputDim := by omega
    rw [h1, Nat.mul_add, Nat.mul_comm units 9, Nat.mul_left_comm]
  simp only [Nat.one_mul, Nat.mul_one] at hmul ⊢
  rw [hmul]
  omega

structure NonLinearUnitResult (inputDim : Nat) where
  h1 : Finite32
  h2 : Finite32
  deriv1 : Binary32
  deriv2 : Binary32
  dNu1 : Finite32
  dNu2 : Finite32
  dTheta1 : Finite32
  dTheta2 : Finite32
  dWx11 : Vector Finite32 inputDim
  dWx21 : Vector Finite32 inputDim
  dWx12 : Vector Finite32 inputDim
  dWx22 : Vector Finite32 inputDim

@[expose] def nonLinearUnitStepCosted {units inputDim : Nat} (act : RecurrentActivation)
    (params : Params units inputDim) (state : NonLinearState units inputDim)
    (x : Vector Binary32 inputDim) (i : Fin units) :
    CostedWith RtuSite (NonLinearUnitResult inputDim) := do
  let dyn ← CostedWith.op .dynamics
    (UnitDynamics.compute (params.nuLog.get i) (params.thetaLog.get i))
  let u1 ← dotProduct64Costed (params.wx1.get i) x
  let u2 ← dotProduct64Costed (params.wx2.get i) x
  let h1Prev := Conversion.widen (state.h1.get i).value
  let h2Prev := Conversion.widen (state.h2.get i).value
  let stateOut ← CostedWith.op .stateUpdate (
    let z1 := linearPre1 dyn h1Prev h2Prev u1
    let z2 := linearPre2 dyn h1Prev h2Prev u2
    let h1Next := Finite32.orFallback (state.h1.get i) (Conversion.narrow (act.eval64 z1))
    let h2Next := Finite32.orFallback (state.h2.get i) (Conversion.narrow (act.eval64 z2))
    let fp1 := act.deriv64 z1
    let fp2 := act.deriv64 z2
    (h1Next, h2Next, fp1, fp2))
  let fp1 := stateOut.2.2.1
  let fp2 := stateOut.2.2.2
  let scalarTraces ← CostedWith.op .traceScalar (
    let dNu1Next := Finite32.orFallback (state.dNu1.get i) (Conversion.narrow
      (fp1.mul (linearDNu1Next dyn h1Prev h2Prev (Conversion.widen (state.dNu1.get i).value)
        (Conversion.widen (state.dNu2.get i).value) u1)))
    let dNu2Next := Finite32.orFallback (state.dNu2.get i) (Conversion.narrow
      (fp2.mul (linearDNu2Next dyn h1Prev h2Prev (Conversion.widen (state.dNu1.get i).value)
        (Conversion.widen (state.dNu2.get i).value) u2)))
    let dTheta1Next := Finite32.orFallback (state.dTheta1.get i) (Conversion.narrow
      (fp1.mul (linearDTheta1Next dyn h1Prev h2Prev (Conversion.widen (state.dTheta1.get i).value)
        (Conversion.widen (state.dTheta2.get i).value))))
    let dTheta2Next := Finite32.orFallback (state.dTheta2.get i) (Conversion.narrow
      (fp2.mul (linearDTheta2Next dyn h1Prev h2Prev (Conversion.widen (state.dTheta1.get i).value)
        (Conversion.widen (state.dTheta2.get i).value))))
    (dNu1Next, dNu2Next, dTheta1Next, dTheta2Next))
  let r11 := state.dWx11.get i
  let r21 := state.dWx21.get i
  let r12 := state.dWx12.get i
  let r22 := state.dWx22.get i
  let dWx11Row ← CostedWith.ofFn fun j : Fin inputDim =>
    CostedWith.op .traceInput
      (Finite32.orFallback (r11.get j)
        (Conversion.narrow
          (fp1.mul (((dyn.g.mul (Conversion.widen (r11.get j).value)).sub
            (dyn.phi.mul (Conversion.widen (r21.get j).value))).add
            (dyn.gamma.mul (Conversion.widen (x.get j)))))))
  let dWx21Row ← CostedWith.ofFn fun j : Fin inputDim =>
    CostedWith.op .traceInput
      (Finite32.orFallback (r21.get j)
        (Conversion.narrow
          (fp2.mul ((dyn.g.mul (Conversion.widen (r21.get j).value)).add
            (dyn.phi.mul (Conversion.widen (r11.get j).value))))))
  let dWx12Row ← CostedWith.ofFn fun j : Fin inputDim =>
    CostedWith.op .traceInput
      (Finite32.orFallback (r12.get j)
        (Conversion.narrow
          (fp1.mul ((dyn.g.mul (Conversion.widen (r12.get j).value)).sub
            (dyn.phi.mul (Conversion.widen (r22.get j).value))))))
  let dWx22Row ← CostedWith.ofFn fun j : Fin inputDim =>
    CostedWith.op .traceInput
      (Finite32.orFallback (r22.get j)
        (Conversion.narrow
          (fp2.mul (((dyn.g.mul (Conversion.widen (r22.get j).value)).add
            (dyn.phi.mul (Conversion.widen (r12.get j).value))).add
            (dyn.gamma.mul (Conversion.widen (x.get j)))))))
  CostedWith.pure {
    h1 := stateOut.1
    h2 := stateOut.2.1
    deriv1 := Conversion.narrow fp1
    deriv2 := Conversion.narrow fp2
    dNu1 := scalarTraces.1
    dNu2 := scalarTraces.2.1
    dTheta1 := scalarTraces.2.2.1
    dTheta2 := scalarTraces.2.2.2
    dWx11 := dWx11Row
    dWx21 := dWx21Row
    dWx12 := dWx12Row
    dWx22 := dWx22Row
  }

@[expose] def nonLinearUnitWork (κ : CostsOf RtuSite) (inputDim : Nat) : Nat :=
  κ .dynamics + dotProductWork κ inputDim + dotProductWork κ inputDim +
    κ .stateUpdate + κ .traceScalar +
    4 * Library.ofFn.work (κ .visit) inputDim (κ .traceInput)

theorem nonLinearUnitStepCosted_within {units inputDim : Nat} (act : RecurrentActivation)
    (params : Params units inputDim) (state : NonLinearState units inputDim)
    (x : Vector Binary32 inputDim) (i : Fin units) (κ : CostsOf RtuSite) :
    (nonLinearUnitStepCosted act params state x i).Within κ (nonLinearUnitWork κ inputDim) := by
  unfold nonLinearUnitStepCosted nonLinearUnitWork
  let t := Library.ofFn.work (κ .visit) inputDim (κ .traceInput)
  refine CostedWith.Within.mono
    (a := κ .dynamics + (dotProductWork κ inputDim + (dotProductWork κ inputDim +
      (κ .stateUpdate + (κ .traceScalar + (t + (t + (t + (t + 0))))))))) ?_ (by omega)
  refine CostedWith.bind_within_all (CostedWith.op_within .dynamics _ κ) fun _ => ?_
  refine CostedWith.bind_within_all (dotProduct64Costed_within (params.wx1.get i) x κ) fun _ => ?_
  refine CostedWith.bind_within_all (dotProduct64Costed_within (params.wx2.get i) x κ) fun _ => ?_
  refine CostedWith.bind_within_all (CostedWith.op_within .stateUpdate _ κ) fun _ => ?_
  refine CostedWith.bind_within_all (CostedWith.op_within .traceScalar _ κ) fun _ => ?_
  refine CostedWith.bind_within_all
    (CostedWith.ofFn_within (fun _ => CostedWith.op_within .traceInput _ κ)) fun _ => ?_
  refine CostedWith.bind_within_all
    (CostedWith.ofFn_within (fun _ => CostedWith.op_within .traceInput _ κ)) fun _ => ?_
  refine CostedWith.bind_within_all
    (CostedWith.ofFn_within (fun _ => CostedWith.op_within .traceInput _ κ)) fun _ => ?_
  refine CostedWith.bind_within_all
    (CostedWith.ofFn_within (fun _ => CostedWith.op_within .traceInput _ κ)) fun _ => ?_
  exact CostedWith.pure_within _ κ

@[expose] def nonLinearStepCosted {units inputDim : Nat} (act : RecurrentActivation)
    (params : Params units inputDim) (state : NonLinearState units inputDim)
    (x : Vector Binary32 inputDim) :
    CostedWith RtuSite (NonLinearStepOutput units × NonLinearState units inputDim) := do
  let rows ← CostedWith.ofFn (nonLinearUnitStepCosted act params state x)
  let h1 ← CostedWith.mapVector (fun r => CostedWith.op .read r.h1) rows
  let h2 ← CostedWith.mapVector (fun r => CostedWith.op .read r.h2) rows
  let deriv1 ← CostedWith.mapVector (fun r => CostedWith.op .read r.deriv1) rows
  let deriv2 ← CostedWith.mapVector (fun r => CostedWith.op .read r.deriv2) rows
  let dNu1 ← CostedWith.mapVector (fun r => CostedWith.op .read r.dNu1) rows
  let dNu2 ← CostedWith.mapVector (fun r => CostedWith.op .read r.dNu2) rows
  let dTheta1 ← CostedWith.mapVector (fun r => CostedWith.op .read r.dTheta1) rows
  let dTheta2 ← CostedWith.mapVector (fun r => CostedWith.op .read r.dTheta2) rows
  let dWx11 ← CostedWith.mapVector (fun r => CostedWith.op .read r.dWx11) rows
  let dWx21 ← CostedWith.mapVector (fun r => CostedWith.op .read r.dWx21) rows
  let dWx12 ← CostedWith.mapVector (fun r => CostedWith.op .read r.dWx12) rows
  let dWx22 ← CostedWith.mapVector (fun r => CostedWith.op .read r.dWx22) rows
  CostedWith.pure (
    { out1 := h1, out2 := h2, deriv1 := deriv1, deriv2 := deriv2 },
    {
      h1 := h1
      h2 := h2
      dNu1 := dNu1
      dNu2 := dNu2
      dTheta1 := dTheta1
      dTheta2 := dTheta2
      dWx11 := dWx11
      dWx21 := dWx21
      dWx12 := dWx12
      dWx22 := dWx22
    })

@[expose] def nonLinearStep {units inputDim : Nat} (act : RecurrentActivation)
    (params : Params units inputDim) (state : NonLinearState units inputDim)
    (x : Vector Binary32 inputDim) :
    NonLinearStepOutput units × NonLinearState units inputDim :=
  (nonLinearStepCosted act params state x).val

@[expose] def nonLinearStepWork (κ : CostsOf RtuSite) (units inputDim : Nat) : Nat :=
  Library.ofFn.work (κ .visit) units (nonLinearUnitWork κ inputDim) +
    12 * Library.vectorMap.work (κ .visit) units (κ .read)

theorem nonLinearStepCosted_within {units inputDim : Nat} (act : RecurrentActivation)
    (params : Params units inputDim) (state : NonLinearState units inputDim)
    (x : Vector Binary32 inputDim) (κ : CostsOf RtuSite) :
    (nonLinearStepCosted act params state x).Within κ (nonLinearStepWork κ units inputDim) := by
  unfold nonLinearStepCosted nonLinearStepWork
  let r := Library.vectorMap.work (κ .visit) units (κ .read)
  refine CostedWith.Within.mono
    (a := Library.ofFn.work (κ .visit) units (nonLinearUnitWork κ inputDim) +
      (r + (r + (r + (r + (r + (r + (r + (r + (r + (r + (r + (r + 0))))))))))))) ?_ (by omega)
  refine CostedWith.bind_within_all
    (CostedWith.ofFn_within (fun i => nonLinearUnitStepCosted_within act params state x i κ)) fun _ => ?_
  refine CostedWith.bind_within_all (CostedWith.mapVector_within (fun _ _ => CostedWith.op_within .read _ κ)) fun _ => ?_
  refine CostedWith.bind_within_all (CostedWith.mapVector_within (fun _ _ => CostedWith.op_within .read _ κ)) fun _ => ?_
  refine CostedWith.bind_within_all (CostedWith.mapVector_within (fun _ _ => CostedWith.op_within .read _ κ)) fun _ => ?_
  refine CostedWith.bind_within_all (CostedWith.mapVector_within (fun _ _ => CostedWith.op_within .read _ κ)) fun _ => ?_
  refine CostedWith.bind_within_all (CostedWith.mapVector_within (fun _ _ => CostedWith.op_within .read _ κ)) fun _ => ?_
  refine CostedWith.bind_within_all (CostedWith.mapVector_within (fun _ _ => CostedWith.op_within .read _ κ)) fun _ => ?_
  refine CostedWith.bind_within_all (CostedWith.mapVector_within (fun _ _ => CostedWith.op_within .read _ κ)) fun _ => ?_
  refine CostedWith.bind_within_all (CostedWith.mapVector_within (fun _ _ => CostedWith.op_within .read _ κ)) fun _ => ?_
  refine CostedWith.bind_within_all (CostedWith.mapVector_within (fun _ _ => CostedWith.op_within .read _ κ)) fun _ => ?_
  refine CostedWith.bind_within_all (CostedWith.mapVector_within (fun _ _ => CostedWith.op_within .read _ κ)) fun _ => ?_
  refine CostedWith.bind_within_all (CostedWith.mapVector_within (fun _ _ => CostedWith.op_within .read _ κ)) fun _ => ?_
  refine CostedWith.bind_within_all (CostedWith.mapVector_within (fun _ _ => CostedWith.op_within .read _ κ)) fun _ => ?_
  exact CostedWith.pure_within _ κ

theorem nonLinearStepWork_unit_bound (units inputDim : Nat) :
    nonLinearStepWork (fun _ => 1) units inputDim ≤ 13 + 36 * units + 14 * (units * inputDim) := by
  unfold nonLinearStepWork nonLinearUnitWork dotProductWork Library.work Library.control Library.passes
  have hmul : units * (1 + (inputDim + 1 + (inputDim * 1 + (inputDim + 1))) +
      (inputDim + 1 + (inputDim * 1 + (inputDim + 1))) + 1 + 1 +
      4 * (inputDim * 1 + (inputDim + 1))) =
      11 * units + 14 * (units * inputDim) := by
    have h1 : 1 + (inputDim + 1 + (inputDim * 1 + (inputDim + 1))) +
        (inputDim + 1 + (inputDim * 1 + (inputDim + 1))) + 1 + 1 +
        4 * (inputDim * 1 + (inputDim + 1)) =
        11 + 14 * inputDim := by omega
    rw [h1, Nat.mul_add, Nat.mul_comm units 11, Nat.mul_left_comm]
  simp only [Nat.one_mul, Nat.mul_one] at hmul ⊢
  rw [hmul]
  omega

@[expose] def spatialInputGradCosted {units inputDim : Nat}
    (params : Params units inputDim) (gammas delta1 delta2 : Vector Binary64 units) :
    CostedWith RtuSite (SpatialTemporalBoundary inputDim) := do
  let unitIdxs ← CostedWith.finRange units
  let dx ← CostedWith.ofFn fun j : Fin inputDim => do
    let total ← CostedWith.foldl
      (fun acc i =>
        CostedWith.op .spatialInput
          (let term1 := (delta1.get i).mul (Conversion.widen ((params.wx1.get i).get j).value)
           let term2 := (delta2.get i).mul (Conversion.widen ((params.wx2.get i).get j).value)
           acc.add ((gammas.get i).mul (term1.add term2))))
      PortableTrig.zero64 unitIdxs
    CostedWith.pure (Conversion.narrow total)
  CostedWith.pure (SpatialTemporalBoundary.mkInstantaneous dx)

@[expose] def linearBackwardCosted {units inputDim : Nat} (act : PostActivation)
    (params : Params units inputDim) (state : LinearState units inputDim)
    (dy1 dy2 : Vector Binary32 units) :
    CostedWith RtuSite (ParamGrad units inputDim × SpatialTemporalBoundary inputDim) := do
  let gammas ← CostedWith.ofFn fun i : Fin units =>
    CostedWith.op .dynamics (UnitDynamics.compute (params.nuLog.get i) (params.thetaLog.get i)).gamma
  let delta1 ← CostedWith.ofFn fun i : Fin units =>
    CostedWith.op .gradScalar
      ((Conversion.widen (dy1.get i)).mul (act.deriv64 (Conversion.widen (state.h1.get i).value)))
  let delta2 ← CostedWith.ofFn fun i : Fin units =>
    CostedWith.op .gradScalar
      ((Conversion.widen (dy2.get i)).mul (act.deriv64 (Conversion.widen (state.h2.get i).value)))
  let dNuLog ← CostedWith.ofFn fun i : Fin units =>
    CostedWith.op .gradScalar
      (Conversion.narrow
        (((delta1.get i).mul (Conversion.widen (state.dNu1.get i).value)).add
          ((delta2.get i).mul (Conversion.widen (state.dNu2.get i).value))))
  let dThetaLog ← CostedWith.ofFn fun i : Fin units =>
    CostedWith.op .gradScalar
      (Conversion.narrow
        (((delta1.get i).mul (Conversion.widen (state.dTheta1.get i).value)).add
          ((delta2.get i).mul (Conversion.widen (state.dTheta2.get i).value))))
  let dWx1 ← CostedWith.ofFn fun i : Fin units =>
    let diagRow := state.dWxDiag.get i
    let crossRow := state.dWxCross.get i
    let d1 := delta1.get i
    let d2 := delta2.get i
    CostedWith.ofFn fun j : Fin inputDim =>
      CostedWith.op .gradInput
        (Conversion.narrow
          ((d1.mul (Conversion.widen (diagRow.get j).value)).add
            (d2.mul (Conversion.widen (crossRow.get j).value))))
  let dWx2 ← CostedWith.ofFn fun i : Fin units =>
    let diagRow := state.dWxDiag.get i
    let crossRow := state.dWxCross.get i
    let d1 := delta1.get i
    let d2 := delta2.get i
    CostedWith.ofFn fun j : Fin inputDim =>
      CostedWith.op .gradInput
        (Conversion.narrow
          ((d2.mul (Conversion.widen (diagRow.get j).value)).sub
            (d1.mul (Conversion.widen (crossRow.get j).value))))
  let boundary ← spatialInputGradCosted params gammas delta1 delta2
  CostedWith.pure ({ dNuLog := dNuLog, dThetaLog := dThetaLog, dWx1 := dWx1, dWx2 := dWx2 }, boundary)

@[expose] def linearBackward {units inputDim : Nat} (act : PostActivation)
    (params : Params units inputDim) (state : LinearState units inputDim)
    (dy1 dy2 : Vector Binary32 units) :
    ParamGrad units inputDim × SpatialTemporalBoundary inputDim :=
  (linearBackwardCosted act params state dy1 dy2).val

@[expose] def nonLinearBackwardCosted {units inputDim : Nat}
    (params : Params units inputDim) (state : NonLinearState units inputDim)
    (stepOut : NonLinearStepOutput units) (dy1 dy2 : Vector Binary32 units) :
    CostedWith RtuSite (ParamGrad units inputDim × SpatialTemporalBoundary inputDim) := do
  let gammas ← CostedWith.ofFn fun i : Fin units =>
    CostedWith.op .dynamics (UnitDynamics.compute (params.nuLog.get i) (params.thetaLog.get i)).gamma
  let spatialDelta1 ← CostedWith.ofFn fun i : Fin units =>
    CostedWith.op .gradScalar
      ((Conversion.widen (dy1.get i)).mul (Conversion.widen (stepOut.deriv1.get i)))
  let spatialDelta2 ← CostedWith.ofFn fun i : Fin units =>
    CostedWith.op .gradScalar
      ((Conversion.widen (dy2.get i)).mul (Conversion.widen (stepOut.deriv2.get i)))
  let dNuLog ← CostedWith.ofFn fun i : Fin units =>
    CostedWith.op .gradScalar
      (Conversion.narrow
        (((Conversion.widen (dy1.get i)).mul (Conversion.widen (state.dNu1.get i).value)).add
          ((Conversion.widen (dy2.get i)).mul (Conversion.widen (state.dNu2.get i).value))))
  let dThetaLog ← CostedWith.ofFn fun i : Fin units =>
    CostedWith.op .gradScalar
      (Conversion.narrow
        (((Conversion.widen (dy1.get i)).mul (Conversion.widen (state.dTheta1.get i).value)).add
          ((Conversion.widen (dy2.get i)).mul (Conversion.widen (state.dTheta2.get i).value))))
  let dWx1 ← CostedWith.ofFn fun i : Fin units =>
    let r11 := state.dWx11.get i
    let r21 := state.dWx21.get i
    let g1 := Conversion.widen (dy1.get i)
    let g2 := Conversion.widen (dy2.get i)
    CostedWith.ofFn fun j : Fin inputDim =>
      CostedWith.op .gradInput
        (Conversion.narrow
          ((g1.mul (Conversion.widen (r11.get j).value)).add
            (g2.mul (Conversion.widen (r21.get j).value))))
  let dWx2 ← CostedWith.ofFn fun i : Fin units =>
    let r12 := state.dWx12.get i
    let r22 := state.dWx22.get i
    let g1 := Conversion.widen (dy1.get i)
    let g2 := Conversion.widen (dy2.get i)
    CostedWith.ofFn fun j : Fin inputDim =>
      CostedWith.op .gradInput
        (Conversion.narrow
          ((g1.mul (Conversion.widen (r12.get j).value)).add
            (g2.mul (Conversion.widen (r22.get j).value))))
  let boundary ← spatialInputGradCosted params gammas spatialDelta1 spatialDelta2
  CostedWith.pure ({ dNuLog := dNuLog, dThetaLog := dThetaLog, dWx1 := dWx1, dWx2 := dWx2 }, boundary)

@[expose] def nonLinearBackward {units inputDim : Nat}
    (params : Params units inputDim) (state : NonLinearState units inputDim)
    (stepOut : NonLinearStepOutput units) (dy1 dy2 : Vector Binary32 units) :
    ParamGrad units inputDim × SpatialTemporalBoundary inputDim :=
  (nonLinearBackwardCosted params state stepOut dy1 dy2).val

@[expose] def backwardWork (κ : CostsOf RtuSite) (units inputDim : Nat) : Nat :=
  Library.ofFn.work (κ .visit) units (κ .dynamics) +
    4 * Library.ofFn.work (κ .visit) units (κ .gradScalar) +
    2 * Library.ofFn.work (κ .visit) units
      (Library.ofFn.work (κ .visit) inputDim (κ .gradInput)) +
    Library.finRange.control (κ .visit) units +
    Library.ofFn.work (κ .visit) inputDim
      (Library.foldl.work (κ .visit) units (κ .spatialInput))

theorem spatialInputGradCosted_within {units inputDim : Nat}
    (params : Params units inputDim) (gammas delta1 delta2 : Vector Binary64 units)
    (κ : CostsOf RtuSite) :
    (spatialInputGradCosted params gammas delta1 delta2).Within κ
      (Library.finRange.control (κ .visit) units +
        Library.ofFn.work (κ .visit) inputDim
          (Library.foldl.work (κ .visit) units (κ .spatialInput))) := by
  unfold spatialInputGradCosted
  refine CostedWith.bind_within (CostedWith.finRange_within (σ := RtuSite) units κ) ?_
  rw [CostedWith.finRange_val]
  refine CostedWith.Within.mono
    (a := Library.ofFn.work (κ .visit) inputDim
      (Library.foldl.work (κ .visit) units (κ .spatialInput)) + 0) ?_ (by omega)
  refine CostedWith.bind_within_all ?_ fun _ => CostedWith.pure_within _ κ
  refine CostedWith.ofFn_within fun j => ?_
  refine CostedWith.Within.mono
    (a := Library.foldl.work (κ .visit) units (κ .spatialInput) + 0) ?_ (by omega)
  refine CostedWith.bind_within_all ?_ fun _ => CostedWith.pure_within _ κ
  have hFold := CostedWith.foldl_within (κ := κ) (bound := κ .spatialInput)
    (step := fun (acc : Binary64) (i : Fin units) =>
      CostedWith.op RtuSite.spatialInput
        (let term1 := (delta1.get i).mul (Conversion.widen ((params.wx1.get i).get j).value)
         let term2 := (delta2.get i).mul (Conversion.widen ((params.wx2.get i).get j).value)
         acc.add ((gammas.get i).mul (term1.add term2))))
    (init := PortableTrig.zero64)
    (items := List.finRange units)
    (fun _ _ _ => CostedWith.op_within .spatialInput _ κ)
  rw [List.length_finRange] at hFold
  exact hFold

theorem linearBackwardCosted_within {units inputDim : Nat} (act : PostActivation)
    (params : Params units inputDim) (state : LinearState units inputDim)
    (dy1 dy2 : Vector Binary32 units) (κ : CostsOf RtuSite) :
    (linearBackwardCosted act params state dy1 dy2).Within κ (backwardWork κ units inputDim) := by
  unfold linearBackwardCosted backwardWork
  let d := Library.ofFn.work (κ .visit) units (κ .dynamics)
  let s := Library.ofFn.work (κ .visit) units (κ .gradScalar)
  let g := Library.ofFn.work (κ .visit) units
    (Library.ofFn.work (κ .visit) inputDim (κ .gradInput))
  let sp := Library.finRange.control (κ .visit) units +
    Library.ofFn.work (κ .visit) inputDim
      (Library.foldl.work (κ .visit) units (κ .spatialInput))
  refine CostedWith.Within.mono
    (a := d + (s + (s + (s + (s + (g + (g + (sp + 0)))))))) ?_ (by omega)
  refine CostedWith.bind_within_all (CostedWith.ofFn_within (fun _ => CostedWith.op_within .dynamics _ κ)) fun _ => ?_
  refine CostedWith.bind_within_all (CostedWith.ofFn_within (fun _ => CostedWith.op_within .gradScalar _ κ)) fun _ => ?_
  refine CostedWith.bind_within_all (CostedWith.ofFn_within (fun _ => CostedWith.op_within .gradScalar _ κ)) fun _ => ?_
  refine CostedWith.bind_within_all (CostedWith.ofFn_within (fun _ => CostedWith.op_within .gradScalar _ κ)) fun _ => ?_
  refine CostedWith.bind_within_all (CostedWith.ofFn_within (fun _ => CostedWith.op_within .gradScalar _ κ)) fun _ => ?_
  refine CostedWith.bind_within_all
    (CostedWith.ofFn_within (fun _ =>
      CostedWith.ofFn_within (fun _ => CostedWith.op_within .gradInput _ κ))) fun _ => ?_
  refine CostedWith.bind_within_all
    (CostedWith.ofFn_within (fun _ =>
      CostedWith.ofFn_within (fun _ => CostedWith.op_within .gradInput _ κ))) fun _ => ?_
  refine CostedWith.bind_within_all (spatialInputGradCosted_within params _ _ _ κ) fun _ => ?_
  exact CostedWith.pure_within _ κ

theorem nonLinearBackwardCosted_within {units inputDim : Nat}
    (params : Params units inputDim) (state : NonLinearState units inputDim)
    (stepOut : NonLinearStepOutput units) (dy1 dy2 : Vector Binary32 units)
    (κ : CostsOf RtuSite) :
    (nonLinearBackwardCosted params state stepOut dy1 dy2).Within κ
      (backwardWork κ units inputDim) := by
  unfold nonLinearBackwardCosted backwardWork
  let d := Library.ofFn.work (κ .visit) units (κ .dynamics)
  let s := Library.ofFn.work (κ .visit) units (κ .gradScalar)
  let g := Library.ofFn.work (κ .visit) units
    (Library.ofFn.work (κ .visit) inputDim (κ .gradInput))
  let sp := Library.finRange.control (κ .visit) units +
    Library.ofFn.work (κ .visit) inputDim
      (Library.foldl.work (κ .visit) units (κ .spatialInput))
  refine CostedWith.Within.mono
    (a := d + (s + (s + (s + (s + (g + (g + (sp + 0)))))))) ?_ (by omega)
  refine CostedWith.bind_within_all (CostedWith.ofFn_within (fun _ => CostedWith.op_within .dynamics _ κ)) fun _ => ?_
  refine CostedWith.bind_within_all (CostedWith.ofFn_within (fun _ => CostedWith.op_within .gradScalar _ κ)) fun _ => ?_
  refine CostedWith.bind_within_all (CostedWith.ofFn_within (fun _ => CostedWith.op_within .gradScalar _ κ)) fun _ => ?_
  refine CostedWith.bind_within_all (CostedWith.ofFn_within (fun _ => CostedWith.op_within .gradScalar _ κ)) fun _ => ?_
  refine CostedWith.bind_within_all (CostedWith.ofFn_within (fun _ => CostedWith.op_within .gradScalar _ κ)) fun _ => ?_
  refine CostedWith.bind_within_all
    (CostedWith.ofFn_within (fun _ =>
      CostedWith.ofFn_within (fun _ => CostedWith.op_within .gradInput _ κ))) fun _ => ?_
  refine CostedWith.bind_within_all
    (CostedWith.ofFn_within (fun _ =>
      CostedWith.ofFn_within (fun _ => CostedWith.op_within .gradInput _ κ))) fun _ => ?_
  refine CostedWith.bind_within_all (spatialInputGradCosted_within params _ _ _ κ) fun _ => ?_
  exact CostedWith.pure_within _ κ

theorem backwardWork_unit_bound (units inputDim : Nat) :
    backwardWork (fun _ => 1) units inputDim ≤
      9 + 15 * units + 2 * inputDim + 6 * (units * inputDim) := by
  unfold backwardWork Library.work Library.control Library.passes
  simp only [Nat.one_mul, Nat.mul_one]
  have h1 : units * (inputDim + (inputDim + 1)) = units + 2 * (units * inputDim) := by
    rw [show inputDim + (inputDim + 1) = 1 + 2 * inputDim by omega,
      Nat.mul_add, Nat.mul_one, Nat.mul_left_comm]
  have h2 : inputDim * (units + (units + 1)) = inputDim + 2 * (units * inputDim) := by
    rw [show units + (units + 1) = 1 + 2 * units by omega,
      Nat.mul_add, Nat.mul_one, Nat.mul_left_comm, Nat.mul_comm inputDim units]
  rw [h1, h2]
  omega

@[expose] def safeSubStep32 (current grad stepSize : Binary32) : Binary32 :=
  if !decide grad.Finite || !decide stepSize.Finite then
    current
  else
    let next := Conversion.narrow
      ((Conversion.widen current).sub
        ((Conversion.widen stepSize).mul (Conversion.widen grad)))
    if decide next.Finite then next else current

theorem safeSubStep32_finite (current grad stepSize : Binary32) (h : current.Finite) :
    (safeSubStep32 current grad stepSize).Finite := by
  unfold safeSubStep32
  split
  · exact h
  · dsimp only
    split
    · rename_i hFin
      exact of_decide_eq_true hFin
    · exact h

@[expose] def safeSubStepFinite32 (current : Finite32) (grad stepSize : Binary32) : Finite32 :=
  ⟨safeSubStep32 current.value grad stepSize,
    safeSubStep32_finite current.value grad stepSize current.finite⟩

@[expose] def safeBoundedSubStep32 {range : Interval32} (current : Bounded32 range)
    (grad stepSize : Binary32) : Bounded32 range :=
  if !decide grad.Finite || !decide stepSize.Finite then
    current
  else
    let next := Conversion.narrow
      ((Conversion.widen current.value).sub
        ((Conversion.widen stepSize).mul (Conversion.widen grad)))
    if decide next.Finite then Bounded32.project range next else current

@[expose] def applyParamUpdate {units inputDim : Nat} (params : Params units inputDim)
    (grad : ParamGrad units inputDim) (stepSize : Binary32) : Params units inputDim where
  nuLog := Vector.ofFn fun i =>
    safeBoundedSubStep32 (params.nuLog.get i) (grad.dNuLog.get i) stepSize
  thetaLog := Vector.ofFn fun i =>
    safeBoundedSubStep32 (params.thetaLog.get i) (grad.dThetaLog.get i) stepSize
  wx1 := Vector.ofFn fun i =>
    Vector.ofFn fun j =>
      safeSubStepFinite32 ((params.wx1.get i).get j) ((grad.dWx1.get i).get j) stepSize
  wx2 := Vector.ofFn fun i =>
    Vector.ofFn fun j =>
      safeSubStepFinite32 ((params.wx2.get i).get j) ((grad.dWx2.get i).get j) stepSize

@[expose] def binary32Format : Checkpoint.Format Binary32 :=
  Checkpoint.binary32Codec.format

@[expose] def binary32Format_boundedExact : binary32Format.BoundedExact :=
  Checkpoint.Format.ofCodecBounded Checkpoint.binary32Codec_boundedCanonical

@[expose] def finite32Format : Checkpoint.Format Finite32 :=
  binary32Format.filterMap Finite32.admit Finite32.value

@[expose] def finite32Format_boundedExact : finite32Format.BoundedExact :=
  Checkpoint.Format.filterMap_boundedExact binary32Format_boundedExact
    Finite32.admit_self
    (fun raw stored h => (Finite32.admit_exact raw stored h).1)
    0x46494e4954453332

theorem finite32Format_maxBytes : finite32Format_boundedExact.bounds.maxBytes = 4 := by
  unfold finite32Format_boundedExact binary32Format_boundedExact; rfl

@[expose] def nuLogParamFormat : Checkpoint.Format NuLogParam :=
  binary32Format.filterMap NuLogParam.admit Bounded32.value

@[expose] def nuLogParamFormat_boundedExact : nuLogParamFormat.BoundedExact :=
  Checkpoint.Format.filterMapRange32_boundedExact binary32Format_boundedExact
    nuLogRange.lower.bits nuLogRange.upper.bits
    Bounded32.admit_self
    (fun raw stored h => (Bounded32.admit_exact nuLogRange raw stored h).1)

@[expose] def thetaLogParamFormat : Checkpoint.Format ThetaLogParam :=
  binary32Format.filterMap ThetaLogParam.admit Bounded32.value

@[expose] def thetaLogParamFormat_boundedExact : thetaLogParamFormat.BoundedExact :=
  Checkpoint.Format.filterMapRange32_boundedExact binary32Format_boundedExact
    thetaLogRange.lower.bits thetaLogRange.upper.bits
    Bounded32.admit_self
    (fun raw stored h => (Bounded32.admit_exact thetaLogRange raw stored h).1)

@[expose] def finiteMatrixFormat (units inputDim : Nat) :
    Checkpoint.Format (Vector (Vector Finite32 inputDim) units) :=
  (finite32Format.vector inputDim).vector units

@[expose] def finiteMatrixFormat_boundedExact (units inputDim : Nat) :
    (finiteMatrixFormat units inputDim).BoundedExact :=
  Checkpoint.Format.vector_boundedExact
    (Checkpoint.Format.vector_boundedExact finite32Format_boundedExact inputDim) units

@[expose] def paramsFormat (units inputDim : Nat) : Checkpoint.Format (Params units inputDim) :=
  (((nuLogParamFormat.vector units).pair (thetaLogParamFormat.vector units)).pair
    ((finiteMatrixFormat units inputDim).pair (finiteMatrixFormat units inputDim))).map
    (fun ((nuLog, thetaLog), (wx1, wx2)) => ⟨nuLog, thetaLog, wx1, wx2⟩)
    (fun p => ((p.nuLog, p.thetaLog), (p.wx1, p.wx2)))

@[expose] def paramsFormat_boundedExact (units inputDim : Nat) :
    (paramsFormat units inputDim).BoundedExact :=
  Checkpoint.Format.map_boundedExact
    (Checkpoint.Format.pair_boundedExact
      (Checkpoint.Format.pair_boundedExact
        ((Checkpoint.Format.vector_boundedExact nuLogParamFormat_boundedExact units).named 1)
        ((Checkpoint.Format.vector_boundedExact thetaLogParamFormat_boundedExact units).named 2))
      (Checkpoint.Format.pair_boundedExact
        ((finiteMatrixFormat_boundedExact units inputDim).named 3)
        ((finiteMatrixFormat_boundedExact units inputDim).named 4)))
    (fun p => by cases p; rfl)
    (fun raw => by rcases raw with ⟨⟨_, _⟩, ⟨_, _⟩⟩; rfl)
    0x445254555041524d

@[expose] def linearStateFormat (units inputDim : Nat) :
    Checkpoint.Format (LinearState units inputDim) :=
  ((((finite32Format.vector units).pair (finite32Format.vector units)).pair
    ((finite32Format.vector units).pair (finite32Format.vector units))).pair
    (((finite32Format.vector units).pair (finite32Format.vector units)).pair
      ((finiteMatrixFormat units inputDim).pair (finiteMatrixFormat units inputDim)))).map
    (fun (((h1, h2), (dNu1, dNu2)), ((dTheta1, dTheta2), (dWxDiag, dWxCross))) =>
      ⟨h1, h2, dNu1, dNu2, dTheta1, dTheta2, dWxDiag, dWxCross⟩)
    (fun s => (((s.h1, s.h2), (s.dNu1, s.dNu2)), ((s.dTheta1, s.dTheta2), (s.dWxDiag, s.dWxCross))))

@[expose] def linearStateFormat_boundedExact (units inputDim : Nat) :
    (linearStateFormat units inputDim).BoundedExact :=
  let vBe := Checkpoint.Format.vector_boundedExact finite32Format_boundedExact units
  let mBe := finiteMatrixFormat_boundedExact units inputDim
  Checkpoint.Format.map_boundedExact
    (Checkpoint.Format.pair_boundedExact
      (Checkpoint.Format.pair_boundedExact
        (Checkpoint.Format.pair_boundedExact (vBe.named 1) (vBe.named 2))
        (Checkpoint.Format.pair_boundedExact (vBe.named 3) (vBe.named 4)))
      (Checkpoint.Format.pair_boundedExact
        (Checkpoint.Format.pair_boundedExact (vBe.named 5) (vBe.named 6))
        (Checkpoint.Format.pair_boundedExact (mBe.named 7) (mBe.named 8))))
    (fun s => by cases s; rfl)
    (fun raw => by rcases raw with ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, ⟨⟨_, _⟩, ⟨_, _⟩⟩⟩; rfl)
    0x445254554c535431

@[expose] def nonLinearStateFormat (units inputDim : Nat) :
    Checkpoint.Format (NonLinearState units inputDim) :=
  (((((finite32Format.vector units).pair (finite32Format.vector units)).pair
    ((finite32Format.vector units).pair (finite32Format.vector units))).pair
    ((finite32Format.vector units).pair (finite32Format.vector units))).pair
    (((finiteMatrixFormat units inputDim).pair (finiteMatrixFormat units inputDim)).pair
      ((finiteMatrixFormat units inputDim).pair (finiteMatrixFormat units inputDim)))).map
    (fun ((((h1, h2), (dNu1, dNu2)), (dTheta1, dTheta2)), ((dWx11, dWx21), (dWx12, dWx22))) =>
      ⟨h1, h2, dNu1, dNu2, dTheta1, dTheta2, dWx11, dWx21, dWx12, dWx22⟩)
    (fun s =>
      ((((s.h1, s.h2), (s.dNu1, s.dNu2)), (s.dTheta1, s.dTheta2)),
        ((s.dWx11, s.dWx21), (s.dWx12, s.dWx22))))

@[expose] def nonLinearStateFormat_boundedExact (units inputDim : Nat) :
    (nonLinearStateFormat units inputDim).BoundedExact :=
  let vBe := Checkpoint.Format.vector_boundedExact finite32Format_boundedExact units
  let mBe := finiteMatrixFormat_boundedExact units inputDim
  Checkpoint.Format.map_boundedExact
    (Checkpoint.Format.pair_boundedExact
      (Checkpoint.Format.pair_boundedExact
        (Checkpoint.Format.pair_boundedExact
          (Checkpoint.Format.pair_boundedExact (vBe.named 1) (vBe.named 2))
          (Checkpoint.Format.pair_boundedExact (vBe.named 3) (vBe.named 4)))
        (Checkpoint.Format.pair_boundedExact (vBe.named 5) (vBe.named 6)))
      (Checkpoint.Format.pair_boundedExact
        (Checkpoint.Format.pair_boundedExact (mBe.named 7) (mBe.named 8))
        (Checkpoint.Format.pair_boundedExact (mBe.named 9) (mBe.named 10))))
    (fun s => by cases s; rfl)
    (fun raw => by rcases raw with ⟨⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, ⟨_, _⟩⟩, ⟨⟨_, _⟩, ⟨_, _⟩⟩⟩; rfl)
    0x445254554e535431

@[expose] def linearCheckpointFormat (units inputDim : Nat) :
    Checkpoint.Format (Params units inputDim × LinearState units inputDim) :=
  (paramsFormat units inputDim).pair (linearStateFormat units inputDim)

@[expose] def linearCheckpointFormat_boundedExact (units inputDim : Nat) :
    (linearCheckpointFormat units inputDim).BoundedExact :=
  Checkpoint.Format.pair_boundedExact
    ((paramsFormat_boundedExact units inputDim).named 1)
    ((linearStateFormat_boundedExact units inputDim).named 2)

@[expose] def nonLinearCheckpointFormat (units inputDim : Nat) :
    Checkpoint.Format (Params units inputDim × NonLinearState units inputDim) :=
  (paramsFormat units inputDim).pair (nonLinearStateFormat units inputDim)

@[expose] def nonLinearCheckpointFormat_boundedExact (units inputDim : Nat) :
    (nonLinearCheckpointFormat units inputDim).BoundedExact :=
  Checkpoint.Format.pair_boundedExact
    ((paramsFormat_boundedExact units inputDim).named 1)
    ((nonLinearStateFormat_boundedExact units inputDim).named 2)

@[expose] def linearCheckpointWords (units inputDim : Nat) : Nat :=
  8 * units + 4 * (units * inputDim)

@[expose] def linearCheckpointMaxBytes (units inputDim : Nat) : Nat :=
  4 * linearCheckpointWords units inputDim

theorem linearCheckpointFormat_maxBytes (units inputDim : Nat) :
    (linearCheckpointFormat_boundedExact units inputDim).bounds.maxBytes =
      linearCheckpointMaxBytes units inputDim := by
  simp only [linearCheckpointFormat_boundedExact, paramsFormat_boundedExact,
    linearStateFormat_boundedExact, finiteMatrixFormat_boundedExact,
    finite32Format_boundedExact, nuLogParamFormat_boundedExact, thetaLogParamFormat_boundedExact,
    binary32Format_boundedExact, Checkpoint.Format.BoundedExact.named,
    Checkpoint.Format.map_boundedExact, Checkpoint.Format.pair_boundedExact,
    Checkpoint.Format.vector_boundedExact, Checkpoint.Format.filterMap_boundedExact,
    Checkpoint.Format.filterMapRange32_boundedExact, Checkpoint.Format.ofCodecBounded,
    Checkpoint.binary32Codec_boundedCanonical, Checkpoint.CodecResourceBounds.wrap,
    Checkpoint.CodecResourceBounds.pair, Checkpoint.CodecResourceBounds.repeatCount,
    Checkpoint.CodecResourceBounds.fixedBytes, linearCheckpointMaxBytes, linearCheckpointWords]
  have h1 : units * (inputDim * 4) = 4 * (units * inputDim) := by
    rw [← Nat.mul_assoc, Nat.mul_comm (units * inputDim) 4]
  rw [h1]
  omega

@[expose] def linearCheckpointFamilyId : UInt64 := 0x4452544c56323031

@[expose] def linearCheckpointVersion : UInt32 := 1

@[expose] def finite32Layout : Checkpoint.WireLayout → Prop :=
  Checkpoint.WireLayout.exact (.refine 0x46494e4954453332 .binary32)

theorem finite32Format_layout_eq : finite32Format_boundedExact.layout = finite32Layout := by
  simp only [finite32Layout, finite32Format_boundedExact, binary32Format_boundedExact,
    Checkpoint.Format.filterMap_boundedExact, Checkpoint.Format.ofCodecBounded,
    Checkpoint.binary32Codec_boundedCanonical, Checkpoint.WireLayout.map1_exact]

@[expose] def paramsLayout : Checkpoint.WireLayout → Prop :=
  let nu := Checkpoint.WireLayout.exact (.range32 nuLogRange.lower.bits nuLogRange.upper.bits .binary32)
  let th := Checkpoint.WireLayout.exact (.range32 thetaLogRange.lower.bits thetaLogRange.upper.bits .binary32)
  let mat := Checkpoint.WireLayout.map1 .vector (Checkpoint.WireLayout.map1 .vector finite32Layout)
  Checkpoint.WireLayout.map1 (.iso 0x445254555041524d)
    (Checkpoint.WireLayout.map2 .pair
      (Checkpoint.WireLayout.map2 .pair
        (Checkpoint.WireLayout.map1 (.field 1) (Checkpoint.WireLayout.map1 .vector nu))
        (Checkpoint.WireLayout.map1 (.field 2) (Checkpoint.WireLayout.map1 .vector th)))
      (Checkpoint.WireLayout.map2 .pair
        (Checkpoint.WireLayout.map1 (.field 3) mat)
        (Checkpoint.WireLayout.map1 (.field 4) mat)))

@[expose] def linearStateLayout : Checkpoint.WireLayout → Prop :=
  let vec := Checkpoint.WireLayout.map1 .vector finite32Layout
  let mat := Checkpoint.WireLayout.map1 .vector vec
  Checkpoint.WireLayout.map1 (.iso 0x445254554c535431)
    (Checkpoint.WireLayout.map2 .pair
      (Checkpoint.WireLayout.map2 .pair
        (Checkpoint.WireLayout.map2 .pair
          (Checkpoint.WireLayout.map1 (.field 1) vec)
          (Checkpoint.WireLayout.map1 (.field 2) vec))
        (Checkpoint.WireLayout.map2 .pair
          (Checkpoint.WireLayout.map1 (.field 3) vec)
          (Checkpoint.WireLayout.map1 (.field 4) vec)))
      (Checkpoint.WireLayout.map2 .pair
        (Checkpoint.WireLayout.map2 .pair
          (Checkpoint.WireLayout.map1 (.field 5) vec)
          (Checkpoint.WireLayout.map1 (.field 6) vec))
        (Checkpoint.WireLayout.map2 .pair
          (Checkpoint.WireLayout.map1 (.field 7) mat)
          (Checkpoint.WireLayout.map1 (.field 8) mat))))

@[expose] def linearCheckpointLayout : Checkpoint.WireLayout → Prop :=
  Checkpoint.WireLayout.map2 .pair
    (Checkpoint.WireLayout.map1 (.field 1) paramsLayout)
    (Checkpoint.WireLayout.map1 (.field 2) linearStateLayout)

theorem linearCheckpointFormat_layout_eq (units inputDim : Nat) :
    (linearCheckpointFormat_boundedExact units inputDim).layout = linearCheckpointLayout := by
  simp only [linearCheckpointLayout, paramsLayout, linearStateLayout, finite32Layout,
    linearCheckpointFormat_boundedExact, paramsFormat_boundedExact,
    linearStateFormat_boundedExact, finiteMatrixFormat_boundedExact, finite32Format_boundedExact,
    nuLogParamFormat_boundedExact, thetaLogParamFormat_boundedExact, binary32Format_boundedExact,
    Checkpoint.Format.BoundedExact.named, Checkpoint.Format.map_boundedExact,
    Checkpoint.Format.pair_boundedExact, Checkpoint.Format.vector_boundedExact,
    Checkpoint.Format.filterMap_boundedExact, Checkpoint.Format.filterMapRange32_boundedExact,
    Checkpoint.Format.ofCodecBounded, Checkpoint.binary32Codec_boundedCanonical,
    Checkpoint.WireLayout.map1_exact, Checkpoint.WireLayout.map2_exact]

theorem finite32Layout_specHash : Checkpoint.WireLayout.SpecHash finite32Layout 0x465f76d1f6cb559a := by
  unfold finite32Layout
  exact .of_exact (by decide)

theorem paramsLayout_specHash : Checkpoint.WireLayout.SpecHash paramsLayout 0x9369cdd096e83577 := by
  have hNu : Checkpoint.WireLayout.SpecHash
      (Checkpoint.WireLayout.map1 .vector
        (Checkpoint.WireLayout.exact (.range32 nuLogRange.lower.bits nuLogRange.upper.bits .binary32)))
      0xa9e721d9969b2fc8 :=
    Checkpoint.WireLayout.SpecHash.of_eq
      ((Checkpoint.WireLayout.SpecHash.of_exact
        (l := .range32 nuLogRange.lower.bits nuLogRange.upper.bits .binary32) rfl).map1_vector)
      (by decide)
  have hTh : Checkpoint.WireLayout.SpecHash
      (Checkpoint.WireLayout.map1 .vector
        (Checkpoint.WireLayout.exact (.range32 thetaLogRange.lower.bits thetaLogRange.upper.bits .binary32)))
      0x52049d65afe9164b :=
    Checkpoint.WireLayout.SpecHash.of_eq
      ((Checkpoint.WireLayout.SpecHash.of_exact
        (l := .range32 thetaLogRange.lower.bits thetaLogRange.upper.bits .binary32) rfl).map1_vector)
      (by decide)
  have hMat : Checkpoint.WireLayout.SpecHash
      (Checkpoint.WireLayout.map1 .vector (Checkpoint.WireLayout.map1 .vector finite32Layout))
      0x81ffc4d8c5353adc :=
    Checkpoint.WireLayout.SpecHash.of_eq (finite32Layout_specHash.map1_vector.map1_vector) (by decide)
  unfold paramsLayout
  exact Checkpoint.WireLayout.SpecHash.of_eq
    ((((hNu.map1_field 1).map2_pair (hTh.map1_field 2)).map2_pair
      ((hMat.map1_field 3).map2_pair (hMat.map1_field 4))).map1_iso 0x445254555041524d)
    (by decide)

theorem linearStateLayout_specHash :
    Checkpoint.WireLayout.SpecHash linearStateLayout 0x91d66f56c65d0def := by
  have hVec : Checkpoint.WireLayout.SpecHash
      (Checkpoint.WireLayout.map1 .vector finite32Layout) 0xb81e442175bf88c0 :=
    Checkpoint.WireLayout.SpecHash.of_eq finite32Layout_specHash.map1_vector (by decide)
  have hMat : Checkpoint.WireLayout.SpecHash
      (Checkpoint.WireLayout.map1 .vector (Checkpoint.WireLayout.map1 .vector finite32Layout))
      0x81ffc4d8c5353adc :=
    Checkpoint.WireLayout.SpecHash.of_eq hVec.map1_vector (by decide)
  have h12 := Checkpoint.WireLayout.SpecHash.of_eq (h₂ := 0x3103f549300708dd)
    ((hVec.map1_field 1).map2_pair (hVec.map1_field 2)) (by decide)
  have h34 := Checkpoint.WireLayout.SpecHash.of_eq (h₂ := 0x73248eebb7f61def)
    ((hVec.map1_field 3).map2_pair (hVec.map1_field 4)) (by decide)
  have h56 := Checkpoint.WireLayout.SpecHash.of_eq (h₂ := 0x55459913145330db)
    ((hVec.map1_field 5).map2_pair (hVec.map1_field 6)) (by decide)
  have h78 := Checkpoint.WireLayout.SpecHash.of_eq (h₂ := 0xd681bd7a8f2535cf)
    ((hMat.map1_field 7).map2_pair (hMat.map1_field 8)) (by decide)
  unfold linearStateLayout
  exact Checkpoint.WireLayout.SpecHash.of_eq
    (((h12.map2_pair h34).map2_pair (h56.map2_pair h78)).map1_iso 0x445254554c535431) (by decide)

theorem linearCheckpointLayout_specHash :
    Checkpoint.WireLayout.SpecHash linearCheckpointLayout 0xd13b407f68981828 := by
  unfold linearCheckpointLayout
  exact Checkpoint.WireLayout.SpecHash.of_eq
    ((paramsLayout_specHash.map1_field 1).map2_pair (linearStateLayout_specHash.map1_field 2))
    (by decide)

@[expose] def linearCheckpointSchemaTag : UInt64 := 0x57730d0b21148a6f

@[expose] def linearEnvelopeSpec (units inputDim : Nat)
    (fits : linearCheckpointMaxBytes units inputDim < 2 ^ 32) : Checkpoint.EnvelopeSpec where
  familyId := linearCheckpointFamilyId
  version := linearCheckpointVersion
  schemaTag := linearCheckpointSchemaTag
  layout := linearCheckpointLayout
  layoutExact := linearCheckpointLayout_specHash.toLayoutExact _ _ _ (by decide)
  maxPayloadBytes := linearCheckpointMaxBytes units inputDim
  maxPayloadFits := fits

@[expose] def linearEnvelopeFormat (units inputDim : Nat)
    (fits : linearCheckpointMaxBytes units inputDim < 2 ^ 32) :
    Checkpoint.Format (Params units inputDim × LinearState units inputDim) :=
  Checkpoint.taggedFormat (linearEnvelopeSpec units inputDim fits)
    (linearCheckpointFormat units inputDim)

def linearEnvelopeFormat_boundedExact (units inputDim : Nat)
    (fits : linearCheckpointMaxBytes units inputDim < 2 ^ 32) :
    (linearEnvelopeFormat units inputDim fits).BoundedExact :=
  Checkpoint.taggedFormat_boundedExact (linearEnvelopeSpec units inputDim fits)
    (linearCheckpointFormat_boundedExact units inputDim)
    (Nat.le_of_eq (linearCheckpointFormat_maxBytes units inputDim))
    (linearCheckpointFormat_layout_eq units inputDim).symm

@[expose] def nonLinearCheckpointWords (units inputDim : Nat) : Nat :=
  8 * units + 6 * (units * inputDim)

@[expose] def nonLinearCheckpointMaxBytes (units inputDim : Nat) : Nat :=
  4 * nonLinearCheckpointWords units inputDim

theorem nonLinearCheckpointFormat_maxBytes (units inputDim : Nat) :
    (nonLinearCheckpointFormat_boundedExact units inputDim).bounds.maxBytes =
      nonLinearCheckpointMaxBytes units inputDim := by
  simp only [nonLinearCheckpointFormat_boundedExact, paramsFormat_boundedExact,
    nonLinearStateFormat_boundedExact, finiteMatrixFormat_boundedExact,
    finite32Format_boundedExact, nuLogParamFormat_boundedExact, thetaLogParamFormat_boundedExact,
    binary32Format_boundedExact, Checkpoint.Format.BoundedExact.named,
    Checkpoint.Format.map_boundedExact, Checkpoint.Format.pair_boundedExact,
    Checkpoint.Format.vector_boundedExact, Checkpoint.Format.filterMap_boundedExact,
    Checkpoint.Format.filterMapRange32_boundedExact, Checkpoint.Format.ofCodecBounded,
    Checkpoint.binary32Codec_boundedCanonical, Checkpoint.CodecResourceBounds.wrap,
    Checkpoint.CodecResourceBounds.pair, Checkpoint.CodecResourceBounds.repeatCount,
    Checkpoint.CodecResourceBounds.fixedBytes, nonLinearCheckpointMaxBytes,
    nonLinearCheckpointWords]
  have h1 : units * (inputDim * 4) = 4 * (units * inputDim) := by
    rw [← Nat.mul_assoc, Nat.mul_comm (units * inputDim) 4]
  rw [h1]
  omega

@[expose] def nonLinearCheckpointFamilyId : UInt64 := 0x4452544e56323031

@[expose] def nonLinearCheckpointVersion : UInt32 := 1

@[expose] def nonLinearStateLayout : Checkpoint.WireLayout → Prop :=
  let vec := Checkpoint.WireLayout.map1 .vector finite32Layout
  let mat := Checkpoint.WireLayout.map1 .vector vec
  Checkpoint.WireLayout.map1 (.iso 0x445254554e535431)
    (Checkpoint.WireLayout.map2 .pair
      (Checkpoint.WireLayout.map2 .pair
        (Checkpoint.WireLayout.map2 .pair
          (Checkpoint.WireLayout.map2 .pair
            (Checkpoint.WireLayout.map1 (.field 1) vec)
            (Checkpoint.WireLayout.map1 (.field 2) vec))
          (Checkpoint.WireLayout.map2 .pair
            (Checkpoint.WireLayout.map1 (.field 3) vec)
            (Checkpoint.WireLayout.map1 (.field 4) vec)))
        (Checkpoint.WireLayout.map2 .pair
          (Checkpoint.WireLayout.map1 (.field 5) vec)
          (Checkpoint.WireLayout.map1 (.field 6) vec)))
      (Checkpoint.WireLayout.map2 .pair
        (Checkpoint.WireLayout.map2 .pair
          (Checkpoint.WireLayout.map1 (.field 7) mat)
          (Checkpoint.WireLayout.map1 (.field 8) mat))
        (Checkpoint.WireLayout.map2 .pair
          (Checkpoint.WireLayout.map1 (.field 9) mat)
          (Checkpoint.WireLayout.map1 (.field 10) mat))))

@[expose] def nonLinearCheckpointLayout : Checkpoint.WireLayout → Prop :=
  Checkpoint.WireLayout.map2 .pair
    (Checkpoint.WireLayout.map1 (.field 1) paramsLayout)
    (Checkpoint.WireLayout.map1 (.field 2) nonLinearStateLayout)

theorem nonLinearCheckpointFormat_layout_eq (units inputDim : Nat) :
    (nonLinearCheckpointFormat_boundedExact units inputDim).layout =
      nonLinearCheckpointLayout := by
  simp only [nonLinearCheckpointLayout, paramsLayout, nonLinearStateLayout, finite32Layout,
    nonLinearCheckpointFormat_boundedExact, paramsFormat_boundedExact,
    nonLinearStateFormat_boundedExact, finiteMatrixFormat_boundedExact,
    finite32Format_boundedExact, nuLogParamFormat_boundedExact, thetaLogParamFormat_boundedExact,
    binary32Format_boundedExact, Checkpoint.Format.BoundedExact.named,
    Checkpoint.Format.map_boundedExact, Checkpoint.Format.pair_boundedExact,
    Checkpoint.Format.vector_boundedExact, Checkpoint.Format.filterMap_boundedExact,
    Checkpoint.Format.filterMapRange32_boundedExact, Checkpoint.Format.ofCodecBounded,
    Checkpoint.binary32Codec_boundedCanonical, Checkpoint.WireLayout.map1_exact,
    Checkpoint.WireLayout.map2_exact]

theorem nonLinearStateLayout_specHash :
    Checkpoint.WireLayout.SpecHash nonLinearStateLayout 0xf61b7daa03ea2180 := by
  have hVec : Checkpoint.WireLayout.SpecHash
      (Checkpoint.WireLayout.map1 .vector finite32Layout) 0xb81e442175bf88c0 :=
    Checkpoint.WireLayout.SpecHash.of_eq finite32Layout_specHash.map1_vector (by decide)
  have hMat : Checkpoint.WireLayout.SpecHash
      (Checkpoint.WireLayout.map1 .vector (Checkpoint.WireLayout.map1 .vector finite32Layout))
      0x81ffc4d8c5353adc :=
    Checkpoint.WireLayout.SpecHash.of_eq hVec.map1_vector (by decide)
  have h12 := Checkpoint.WireLayout.SpecHash.of_eq (h₂ := 0x3103f549300708dd)
    ((hVec.map1_field 1).map2_pair (hVec.map1_field 2)) (by decide)
  have h34 := Checkpoint.WireLayout.SpecHash.of_eq (h₂ := 0x73248eebb7f61def)
    ((hVec.map1_field 3).map2_pair (hVec.map1_field 4)) (by decide)
  have h56 := Checkpoint.WireLayout.SpecHash.of_eq (h₂ := 0x55459913145330db)
    ((hVec.map1_field 5).map2_pair (hVec.map1_field 6)) (by decide)
  have h78 := Checkpoint.WireLayout.SpecHash.of_eq (h₂ := 0xd681bd7a8f2535cf)
    ((hMat.map1_field 7).map2_pair (hMat.map1_field 8)) (by decide)
  have h910 := Checkpoint.WireLayout.SpecHash.of_eq (h₂ := 0x6ae3d23ce98f10b6)
    ((hMat.map1_field 9).map2_pair (hMat.map1_field 10)) (by decide)
  unfold nonLinearStateLayout
  exact Checkpoint.WireLayout.SpecHash.of_eq
    ((((h12.map2_pair h34).map2_pair h56).map2_pair (h78.map2_pair h910)).map1_iso
      0x445254554e535431) (by decide)

theorem nonLinearCheckpointLayout_specHash :
    Checkpoint.WireLayout.SpecHash nonLinearCheckpointLayout 0xd5b2708fe216cc6a := by
  unfold nonLinearCheckpointLayout
  exact Checkpoint.WireLayout.SpecHash.of_eq
    ((paramsLayout_specHash.map1_field 1).map2_pair (nonLinearStateLayout_specHash.map1_field 2))
    (by decide)

@[expose] def nonLinearCheckpointSchemaTag : UInt64 := 0x18a18ab94420fd9b

@[expose] def nonLinearEnvelopeSpec (units inputDim : Nat)
    (fits : nonLinearCheckpointMaxBytes units inputDim < 2 ^ 32) : Checkpoint.EnvelopeSpec where
  familyId := nonLinearCheckpointFamilyId
  version := nonLinearCheckpointVersion
  schemaTag := nonLinearCheckpointSchemaTag
  layout := nonLinearCheckpointLayout
  layoutExact := nonLinearCheckpointLayout_specHash.toLayoutExact _ _ _ (by decide)
  maxPayloadBytes := nonLinearCheckpointMaxBytes units inputDim
  maxPayloadFits := fits

@[expose] def nonLinearEnvelopeFormat (units inputDim : Nat)
    (fits : nonLinearCheckpointMaxBytes units inputDim < 2 ^ 32) :
    Checkpoint.Format (Params units inputDim × NonLinearState units inputDim) :=
  Checkpoint.taggedFormat (nonLinearEnvelopeSpec units inputDim fits)
    (nonLinearCheckpointFormat units inputDim)

def nonLinearEnvelopeFormat_boundedExact (units inputDim : Nat)
    (fits : nonLinearCheckpointMaxBytes units inputDim < 2 ^ 32) :
    (nonLinearEnvelopeFormat units inputDim fits).BoundedExact :=
  Checkpoint.taggedFormat_boundedExact (nonLinearEnvelopeSpec units inputDim fits)
    (nonLinearCheckpointFormat_boundedExact units inputDim)
    (Nat.le_of_eq (nonLinearCheckpointFormat_maxBytes units inputDim))
    (nonLinearCheckpointFormat_layout_eq units inputDim).symm

end Acorn.DiagonalRtu
