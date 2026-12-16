module

public import AcornVerif.V2.CsluRegimeShiftDefs1

@[expose] public section

namespace AcornVerif.V2.CsluRegimeShift

open Acorn Acorn.Poly Acorn.Checkpoint Acorn.Wire
open Acorn.R2A2Cap Acorn.Cslu
open Float.Model (Format)
open AcornVerif.CurrentFloat AcornVerif.CurrentArithmetic AcornVerif.CurrentOrder
open AcornVerif.CurrentOperations AcornVerif.CurrentDivision AcornVerif.CurrentRounding
open AcornVerif.PortableErrorBase AcornVerif.PortableExpError AcornVerif.PortableActivationError
open AcornVerif.Intent.CsluImplementation
open AcornVerif.Intent.CsluImplementation.Internal
open AcornVerif.Intent.R2A2CapImplementation (admit32_of_finite abs32_finite_and_val)
open AcornVerif.PolyKernel AcornVerif.Comparators AcornVerif.Frame2 AcornVerif.NonInterference
open AcornVerif.Targets.TrackBRung
open AcornVerif.V2.AgentV2Frame2 AcornVerif.V2.CsluBridge
open AcornVerif.V2.CsluZeroObs

structure RsCsluState4 (seed : UInt64) (a0 : Fin 2) (hit1 same : Bool)
    (s4 : Acorn.Cslu.CsluState binaryProbeWireInterface)
    (pr4 : Acorn.Cslu.CsluPrevRecord 2) : Prop where
  inv : CsluZeroObsInv binaryProbeWireInterface s4
  stepCnt : s4.stepCount = 4
  rng : s4.actRng = Rng.advance 8 (csluSeedToRng seed)
  sigmaR : s4.sigmaR = Binary32.one
  prev : s4.prev = some pr4
  prAct : pr4.base.action = if hit1 then a0 else otherFin2 a0
  prPrevH : pr4.prevH = s4.mem.dyn.hCur
  wBiasA2F : (getB32 s4.head.wBias (if hit1 then a0 else otherFin2 a0).val).Finite
  wBiasA2B :
    let wA2 := numerical32 (getB32 s4.head.wBias (if hit1 then a0 else otherFin2 a0).val)
    (same = true → hit1 = true → 117 / 1000 ≤ wA2 ∧ wA2 ≤ 134 / 1000) ∧
    (same = true → hit1 = false → 54 / 1000 ≤ wA2 ∧ wA2 ≤ 72 / 1000) ∧
    (same = false → hit1 = true → -(9 / 1000) ≤ wA2 ∧ wA2 ≤ 71 / 10000) ∧
    (same = false → hit1 = false → -(72 / 1000) ≤ wA2 ∧ wA2 ≤ -(550 / 10000))
  wBiasOthF : (getB32 s4.head.wBias (otherFin2 (if hit1 then a0 else otherFin2 a0)).val).Finite
  wBiasOthB :
    let wO := numerical32 (getB32 s4.head.wBias (otherFin2 (if hit1 then a0 else otherFin2 a0)).val)
    (hit1 = true → 33 / 10000 ≤ wO ∧ wO ≤ 45 / 10000) ∧
    (hit1 = false → |wO + 1 / 16| ≤ 2 / 100000)
  bBiasA2F : (getB32 s4.head.betaBias (if hit1 then a0 else otherFin2 a0).val).Finite
  bBiasA2B :
    numerical32 r2a2BetaBiasInitConst - 91 / 1000 ≤
      numerical32 (getB32 s4.head.betaBias (if hit1 then a0 else otherFin2 a0).val) ∧
    numerical32 (getB32 s4.head.betaBias (if hit1 then a0 else otherFin2 a0).val) ≤
      numerical32 r2a2BetaBiasInitConst + 802 / 10000
  bBiasOthF : (getB32 s4.head.betaBias (otherFin2 (if hit1 then a0 else otherFin2 a0)).val).Finite
  bBiasOthV : numerical32 (getB32 s4.head.betaBias
    (otherFin2 (if hit1 then a0 else otherFin2 a0)).val) =
    numerical32 r2a2BetaBiasInitConst
  prQValF : pr4.base.qVal.Finite
  prQValB :
    (hit1 = true → 6248 / 100000 - 9 / 1000 ≤ numerical32 pr4.base.qVal ∧
      numerical32 pr4.base.qVal ≤ 6252 / 100000 + 17 / 1000) ∧
    (hit1 = false → -(4 / 10000) - 9 / 1000 ≤ numerical32 pr4.base.qVal ∧
      numerical32 pr4.base.qVal ≤ 4 / 10000 + 17 / 1000)
  wMemOth : ∀ i, i < 16 →
    let a2 := if hit1 then a0 else otherFin2 a0
    numerical32 (getB32 s4.memHead.wMem ((otherFin2 a2).val * 16 + i)) =
      numerical32 (getB32
        (Acorn.Cslu.csluWireFactory.init binaryProbeWireInterface seed).memHead.wMem
        ((otherFin2 a2).val * 16 + i))
  wMemA2 : ∀ i, i < 16 → i % 2 = 0 →
    let a2 := if hit1 then a0 else otherFin2 a0
    |numerical32 (getB32 s4.memHead.wMem (a2.val * 16 + i)) -
      numerical32 (getB32
        (Acorn.Cslu.csluWireFactory.init binaryProbeWireInterface seed).memHead.wMem
        (a2.val * 16 + i))| ≤ (11 / 10000) * initGateUpper i + 1 / 100000
  betaMem : ∀ a : Fin 2, ∀ i, i < 16 →
    (getB32 s4.memHead.betaMem (a.val * 16 + i)).Finite ∧
    -16 ≤ numerical32 (getB32 s4.memHead.betaMem (a.val * 16 + i)) ∧
    numerical32 (getB32 s4.memHead.betaMem (a.val * 16 + i)) ≤ -447 / 100
  bg : ∀ i, i < 16 → (getB32 s4.mem.params.bg i).Finite ∧
    |numerical32 (getB32 s4.mem.params.bg i) - numerical32 (Acorn.Cslu.initBgForUnit i)| ≤
      1004 / 10000
  bv : ∀ i, i < 16 → (getB32 s4.mem.params.bv i).Finite ∧
    |numerical32 (getB32 s4.mem.params.bv i)| ≤ 1506 / 10000
  hCur : ∀ i, i < 16 → i % 2 = 0 →
    (getB32 s4.mem.dyn.hCur i).Finite ∧
    |numerical32 (getB32 s4.mem.dyn.hCur i)| ≤ (160 / 1000) * initGateUpper i ∧
    |numerical32 (getB32 s4.mem.dyn.hCur i)| ≤ 105 / 1000
  eBg : ∀ i, i < 16 → i % 2 = 0 →
    (getB32 s4.mem.traces.eBg i).Finite ∧ |numerical32 (getB32 s4.mem.traces.eBg i)| ≤ 1
  eBgSz : s4.mem.traces.eBg.size = 16
  eBvSz : s4.mem.traces.eBv.size = 16
  eBv : ∀ i, i < 16 → i % 2 = 0 →
    (getB32 s4.mem.traces.eBv i).Finite ∧
    0 ≤ numerical32 (getB32 s4.mem.traces.eBv i) ∧
    numerical32 (getB32 s4.mem.traces.eBv i) ≤ 3
  vBv : ∀ i, i < 16 → i % 2 = 0 →
    (getB32 s4.mem.traces.vBv i).Finite ∧
    0 ≤ numerical32 (getB32 s4.mem.traces.vBv i) ∧
    numerical32 (getB32 s4.mem.traces.vBv i) ≤ 1024
  bigW0 : ∀ i, i < 16 → i % 2 = 0 →
    let wMem0 := (Acorn.Cslu.csluWireFactory.init binaryProbeWireInterface seed).memHead.wMem
    let w0 := numerical32 (getB32 wMem0 (a0.val * 16 + i))
    let s := s0Sign a0 hit1 wMem0 i
    1 / 100 ≤ |w0| →
    -(82 / 10000) ≤ s * numerical32 (getB32 s4.mem.dyn.hCur i) ∧
    (same = true → -(8 / 1000) ≤ s * numerical32 (getB32 s4.mem.params.bv i)) ∧
    (same = false → s * numerical32 (getB32 s4.mem.params.bv i) ≤ 2 / 1000)


structure RsCsluState5 (seed : UInt64) (a0 : Fin 2) (hit1 same : Bool)
    (s5 : Acorn.Cslu.CsluState binaryProbeWireInterface)
    (pr5 : Acorn.Cslu.CsluPrevRecord 2) : Prop where
  inv : CsluZeroObsInv binaryProbeWireInterface s5
  stepCnt : s5.stepCount = 5
  rng : s5.actRng = Rng.advance 10 (csluSeedToRng seed)
  sigmaR : s5.sigmaR = Binary32.one
  prev : s5.prev = some pr5
  prAct : pr5.base.action = if hit1 then a0 else otherFin2 a0
  prPrevH : pr5.prevH = s5.mem.dyn.hCur
  wBiasA2F : (getB32 s5.head.wBias (if hit1 then a0 else otherFin2 a0).val).Finite
  wBiasA2B :
    let wA2 := numerical32 (getB32 s5.head.wBias (if hit1 then a0 else otherFin2 a0).val)
    (same = true → hit1 = true → 167 / 1000 ≤ wA2 ∧ wA2 ≤ 225 / 1000) ∧
    (same = true → hit1 = false → 104 / 1000 ≤ wA2 ∧ wA2 ≤ 163 / 1000) ∧
    (same = false → hit1 = true → -(96 / 1000) ≤ wA2 ∧ wA2 ≤ -(46 / 1000)) ∧
    (same = false → hit1 = false → -(160 / 1000) ≤ wA2 ∧ wA2 ≤ -(108 / 1000))
  wBiasOthF : (getB32 s5.head.wBias (otherFin2 (if hit1 then a0 else otherFin2 a0)).val).Finite
  wBiasOthB :
    let wO := numerical32 (getB32 s5.head.wBias (otherFin2 (if hit1 then a0 else otherFin2 a0)).val)
    (hit1 = true → 33 / 10000 ≤ wO ∧ wO ≤ 45 / 10000) ∧
    (hit1 = false → |wO + 1 / 16| ≤ 2 / 100000)
  bBiasA2F : (getB32 s5.head.betaBias (if hit1 then a0 else otherFin2 a0).val).Finite
  bBiasA2B :
    numerical32 r2a2BetaBiasInitConst - 182 / 1000 ≤
      numerical32 (getB32 s5.head.betaBias (if hit1 then a0 else otherFin2 a0).val) ∧
    numerical32 (getB32 s5.head.betaBias (if hit1 then a0 else otherFin2 a0).val) ≤
      numerical32 r2a2BetaBiasInitConst + 1604 / 10000
  bBiasOthF : (getB32 s5.head.betaBias (otherFin2 (if hit1 then a0 else otherFin2 a0)).val).Finite
  bBiasOthV : numerical32 (getB32 s5.head.betaBias
    (otherFin2 (if hit1 then a0 else otherFin2 a0)).val) =
    numerical32 r2a2BetaBiasInitConst
  prQValF : pr5.base.qVal.Finite
  prQValAbs : |numerical32 pr5.base.qVal| ≤ 2 / 10
  prQDiff :
    let a2 := if hit1 then a0 else otherFin2 a0
    let wMem0 := (Acorn.Cslu.csluWireFactory.init binaryProbeWireInterface seed).memHead.wMem
    (same = true →
      numerical32 pr5.base.qVal ≤ numerical32 (getB32 s5.head.wBias a2.val) - 16 / 1000) ∧
    (same = false →
      numerical32 (getB32 s5.head.wBias a2.val) + 52 / 1000 +
        ∑ k ∈ Finset.range 8,
          numerical32 (getB32 wMem0 (a2.val * 16 + 2 * k)) *
            numerical32 (getB32 s5.mem.dyn.hCur (2 * k)) - 15 / 10000 ≤
        numerical32 pr5.base.qVal)
  wMemOth : ∀ i, i < 16 →
    let a2 := if hit1 then a0 else otherFin2 a0
    numerical32 (getB32 s5.memHead.wMem ((otherFin2 a2).val * 16 + i)) =
      numerical32 (getB32
        (Acorn.Cslu.csluWireFactory.init binaryProbeWireInterface seed).memHead.wMem
        ((otherFin2 a2).val * 16 + i))
  wMemA2 : ∀ i, i < 16 → i % 2 = 0 →
    let a2 := if hit1 then a0 else otherFin2 a0
    |numerical32 (getB32 s5.memHead.wMem (a2.val * 16 + i)) -
      numerical32 (getB32
        (Acorn.Cslu.csluWireFactory.init binaryProbeWireInterface seed).memHead.wMem
        (a2.val * 16 + i))| ≤ (49 / 10000) * initGateUpper i + 2 / 100000
  betaMem : ∀ a : Fin 2, ∀ i, i < 16 →
    (getB32 s5.memHead.betaMem (a.val * 16 + i)).Finite ∧
    -16 ≤ numerical32 (getB32 s5.memHead.betaMem (a.val * 16 + i)) ∧
    numerical32 (getB32 s5.memHead.betaMem (a.val * 16 + i)) ≤ -436 / 100
  bg : ∀ i, i < 16 → (getB32 s5.mem.params.bg i).Finite ∧
    |numerical32 (getB32 s5.mem.params.bg i) - numerical32 (Acorn.Cslu.initBgForUnit i)| ≤
      1506 / 10000
  bv : ∀ i, i < 16 → (getB32 s5.mem.params.bv i).Finite ∧
    |numerical32 (getB32 s5.mem.params.bv i)| ≤ 2008 / 10000
  hCur : ∀ i, i < 16 → i % 2 = 0 →
    (getB32 s5.mem.dyn.hCur i).Finite ∧
    |numerical32 (getB32 s5.mem.dyn.hCur i)| ≤ (330 / 1000) * initGateUpper i ∧
    |numerical32 (getB32 s5.mem.dyn.hCur i)| ≤ 155 / 1000
  eBg : ∀ i, i < 16 → i % 2 = 0 →
    (getB32 s5.mem.traces.eBg i).Finite ∧ |numerical32 (getB32 s5.mem.traces.eBg i)| ≤ 2
  eBgSz : s5.mem.traces.eBg.size = 16
  eBvSz : s5.mem.traces.eBv.size = 16
  eBv : ∀ i, i < 16 → i % 2 = 0 →
    (getB32 s5.mem.traces.eBv i).Finite ∧
    0 ≤ numerical32 (getB32 s5.mem.traces.eBv i) ∧
    numerical32 (getB32 s5.mem.traces.eBv i) ≤ 3
  vBv : ∀ i, i < 16 → i % 2 = 0 →
    (getB32 s5.mem.traces.vBv i).Finite ∧
    0 ≤ numerical32 (getB32 s5.mem.traces.vBv i) ∧
    numerical32 (getB32 s5.mem.traces.vBv i) ≤ 1024
  bigW0 : ∀ i, i < 16 → i % 2 = 0 →
    let wMem0 := (Acorn.Cslu.csluWireFactory.init binaryProbeWireInterface seed).memHead.wMem
    let w0 := numerical32 (getB32 wMem0 (a0.val * 16 + i))
    let s := s0Sign a0 hit1 wMem0 i
    1 / 100 ≤ |w0| →
    (same = true →
      -(83 / 10000) ≤ s * numerical32 (getB32 s5.mem.dyn.hCur i) ∧
      -(8 / 1000) ≤ s * numerical32 (getB32 s5.mem.params.bv i)) ∧
    (same = false →
      s * numerical32 (getB32 s5.mem.params.bv i) ≤ 2 / 1000 ∧
      min (-(821 / 100000)) (s * numerical32 (Acorn.Cslu.unitAct32 .value
        (admit32 (getB32 s5.mem.params.bv i))) - 2 / 100000) ≤
        s * numerical32 (getB32 s5.mem.dyn.hCur i) ∧
      s * numerical32 (getB32 s5.mem.dyn.hCur i) ≤
        (1 - (g0Val i / (112 / 100) - 1 / 100000)) * ((160 / 1000) * initGateUpper i) +
          22 / 10000)


structure RsCsluState6 (seed : UInt64) (a0 : Fin 2) (hit1 same : Bool)
    (s6 : Acorn.Cslu.CsluState binaryProbeWireInterface)
    (pr6 : Acorn.Cslu.CsluPrevRecord 2) : Prop where
  inv : CsluZeroObsInv binaryProbeWireInterface s6
  stepCnt : s6.stepCount = 6
  rng : s6.actRng = Rng.advance 12 (csluSeedToRng seed)
  sigmaR : s6.sigmaR = Binary32.one
  prev : s6.prev = some pr6
  prAct : pr6.base.action = if hit1 then a0 else otherFin2 a0
  prPrevH : pr6.prevH = s6.mem.dyn.hCur
  wBiasA2F : (getB32 s6.head.wBias (if hit1 then a0 else otherFin2 a0).val).Finite
  wBiasA2B :
    let wA2 := numerical32 (getB32 s6.head.wBias (if hit1 then a0 else otherFin2 a0).val)
    (same = true → hit1 = true → 162 / 1000 ≤ wA2 ∧ wA2 ≤ 266 / 1000) ∧
    (same = true → hit1 = false → 99 / 1000 ≤ wA2 ∧ wA2 ≤ 204 / 1000) ∧
    (same = false → hit1 = true → -(137 / 1000) ≤ wA2 ∧ wA2 ≤ -(47 / 1000)) ∧
    (same = false → hit1 = false → -(201 / 1000) ≤ wA2 ∧ wA2 ≤ -(109 / 1000))
  wBiasOthF : (getB32 s6.head.wBias (otherFin2 (if hit1 then a0 else otherFin2 a0)).val).Finite
  wBiasOthB :
    let wO := numerical32 (getB32 s6.head.wBias (otherFin2 (if hit1 then a0 else otherFin2 a0)).val)
    (hit1 = true → 33 / 10000 ≤ wO ∧ wO ≤ 45 / 10000) ∧
    (hit1 = false → |wO + 1 / 16| ≤ 2 / 100000)
  bBiasA2F : (getB32 s6.head.betaBias (if hit1 then a0 else otherFin2 a0).val).Finite
  bBiasA2B :
    numerical32 r2a2BetaBiasInitConst - 273 / 1000 ≤
      numerical32 (getB32 s6.head.betaBias (if hit1 then a0 else otherFin2 a0).val) ∧
    numerical32 (getB32 s6.head.betaBias (if hit1 then a0 else otherFin2 a0).val) ≤
      numerical32 r2a2BetaBiasMaxConst
  bBiasOthF : (getB32 s6.head.betaBias (otherFin2 (if hit1 then a0 else otherFin2 a0)).val).Finite
  bBiasOthV : numerical32 (getB32 s6.head.betaBias
    (otherFin2 (if hit1 then a0 else otherFin2 a0)).val) =
    numerical32 r2a2BetaBiasInitConst
  prQValF : pr6.base.qVal.Finite
  prQDiff :
    let a2 := if hit1 then a0 else otherFin2 a0
    let wMem0 := (Acorn.Cslu.csluWireFactory.init binaryProbeWireInterface seed).memHead.wMem
    (same = true →
      0 ≤ numerical32 pr6.base.qVal ∧
      numerical32 pr6.base.qVal ≤ numerical32 (getB32 s6.head.wBias a2.val) + 65 / 1000) ∧
    (same = false →
      numerical32 (getB32 s6.head.wBias a2.val) +
        ∑ k ∈ Finset.range 8,
          numerical32 (getB32 wMem0 (a2.val * 16 + 2 * k)) *
            numerical32 (getB32 s6.mem.dyn.hCur (2 * k)) - 15 / 10000 ≤
        numerical32 pr6.base.qVal ∧
      |numerical32 pr6.base.qVal| ≤ 3 / 10)
  wMemOth : ∀ i, i < 16 →
    let a2 := if hit1 then a0 else otherFin2 a0
    numerical32 (getB32 s6.memHead.wMem ((otherFin2 a2).val * 16 + i)) =
      numerical32 (getB32
        (Acorn.Cslu.csluWireFactory.init binaryProbeWireInterface seed).memHead.wMem
        ((otherFin2 a2).val * 16 + i))
  wMemA2 : ∀ i, i < 16 → i % 2 = 0 →
    let a2 := if hit1 then a0 else otherFin2 a0
    |numerical32 (getB32 s6.memHead.wMem (a2.val * 16 + i)) -
      numerical32 (getB32
        (Acorn.Cslu.csluWireFactory.init binaryProbeWireInterface seed).memHead.wMem
        (a2.val * 16 + i))| ≤ (82 / 10000) * initGateUpper i + 3 / 100000
  betaMem : ∀ a : Fin 2, ∀ i, i < 16 →
    (getB32 s6.memHead.betaMem (a.val * 16 + i)).Finite ∧
    -16 ≤ numerical32 (getB32 s6.memHead.betaMem (a.val * 16 + i)) ∧
    numerical32 (getB32 s6.memHead.betaMem (a.val * 16 + i)) ≤ -425 / 100
  bg : ∀ i, i < 16 → (getB32 s6.mem.params.bg i).Finite ∧
    |numerical32 (getB32 s6.mem.params.bg i) - numerical32 (Acorn.Cslu.initBgForUnit i)| ≤
      2008 / 10000
  bv : ∀ i, i < 16 → (getB32 s6.mem.params.bv i).Finite ∧
    |numerical32 (getB32 s6.mem.params.bv i)| ≤ 2510 / 10000
  hCur : ∀ i, i < 16 → i % 2 = 0 →
    (getB32 s6.mem.dyn.hCur i).Finite ∧
    |numerical32 (getB32 s6.mem.dyn.hCur i)| ≤ (570 / 1000) * initGateUpper i ∧
    |numerical32 (getB32 s6.mem.dyn.hCur i)| ≤ 205 / 1000
  eBgSz : s6.mem.traces.eBg.size = 16
  eBvSz : s6.mem.traces.eBv.size = 16
  eBg : ∀ i, i < 16 → i % 2 = 0 →
    (getB32 s6.mem.traces.eBg i).Finite ∧ |numerical32 (getB32 s6.mem.traces.eBg i)| ≤ 2
  eBv : ∀ i, i < 16 → i % 2 = 0 →
    (getB32 s6.mem.traces.eBv i).Finite ∧
    0 ≤ numerical32 (getB32 s6.mem.traces.eBv i) ∧
    numerical32 (getB32 s6.mem.traces.eBv i) ≤ 4
  vBv : ∀ i, i < 16 → i % 2 = 0 →
    (getB32 s6.mem.traces.vBv i).Finite ∧
    0 ≤ numerical32 (getB32 s6.mem.traces.vBv i) ∧
    numerical32 (getB32 s6.mem.traces.vBv i) ≤ 1024
  bigW0 : ∀ i, i < 16 → i % 2 = 0 →
    let wMem0 := (Acorn.Cslu.csluWireFactory.init binaryProbeWireInterface seed).memHead.wMem
    let w0 := numerical32 (getB32 wMem0 (a0.val * 16 + i))
    let s := s0Sign a0 hit1 wMem0 i
    1 / 100 ≤ |w0| →
    (same = true →
      -(84 / 10000) ≤ s * numerical32 (getB32 s6.mem.dyn.hCur i) ∧
      -(59 / 1000) ≤ s * numerical32 (getB32 s6.mem.params.bv i)) ∧
    (same = false →
      s * numerical32 (getB32 s6.mem.params.bv i) ≤ 2 / 1000 ∧
      min (-(822 / 100000)) (s * numerical32 (Acorn.Cslu.unitAct32 .value
        (admit32 (getB32 s6.mem.params.bv i))) - 4 / 100000) ≤
        s * numerical32 (getB32 s6.mem.dyn.hCur i) ∧
      s * numerical32 (getB32 s6.mem.dyn.hCur i) ≤
        (1 - (g0Val i / (118 / 100) - 1 / 100000)) ^ 2 * ((160 / 1000) * initGateUpper i) +
          221 / 100000)


structure RsCsluState7 (seed : UInt64) (a0 : Fin 2) (hit1 same : Bool)
    (s7 : Acorn.Cslu.CsluState binaryProbeWireInterface) : Prop where
  inv : CsluZeroObsInv binaryProbeWireInterface s7
  rng : s7.actRng = Acorn.Rng.advance 14 (csluSeedToRng seed)
  stepCnt : s7.stepCount = 7
  wBiasGap :
    let a2 : Fin 2 := if hit1 then a0 else otherFin2 a0
    (same = true → 143 / 1000 ≤ numerical32 (getB32 s7.head.wBias a2.val) -
      numerical32 (getB32 s7.head.wBias (otherFin2 a2).val)) ∧
    (same = false → 435 / 10000 ≤ numerical32 (getB32 s7.head.wBias (otherFin2 a2).val) -
      numerical32 (getB32 s7.head.wBias a2.val))
  wBiasAll : ∀ a : Fin 2, (getB32 s7.head.wBias a.val).Finite ∧
    |numerical32 (getB32 s7.head.wBias a.val)| ≤ 10
  wMemOth :
    let a2 : Fin 2 := if hit1 then a0 else otherFin2 a0
    ∀ i, i < 16 →
      numerical32 (getB32 s7.memHead.wMem ((otherFin2 a2).val * 16 + i)) =
        numerical32 (getB32
          (Acorn.Cslu.csluWireFactory.init binaryProbeWireInterface seed).memHead.wMem
          ((otherFin2 a2).val * 16 + i))
  wMemA2 :
    let a2 : Fin 2 := if hit1 then a0 else otherFin2 a0
    ∀ i, i < 16 → i % 2 = 0 →
      |numerical32 (getB32 s7.memHead.wMem (a2.val * 16 + i)) -
        numerical32 (getB32
          (Acorn.Cslu.csluWireFactory.init binaryProbeWireInterface seed).memHead.wMem
          (a2.val * 16 + i))| ≤ (162 / 10000) * initGateUpper i + 4 / 100000
  wMemB : ∀ idx, |numerical32 (getB32 s7.memHead.wMem idx)| ≤ 1 / 10
  bg : ∀ i, i < 16 → i % 2 = 0 → (getB32 s7.mem.params.bg i).Finite ∧
    |numerical32 (getB32 s7.mem.params.bg i) - numerical32 (Acorn.Cslu.initBgForUnit i)| ≤
      2510 / 10000
  bv : ∀ i, i < 16 → (getB32 s7.mem.params.bv i).Finite ∧
    |numerical32 (getB32 s7.mem.params.bv i)| ≤ 3012 / 10000
  hCur :
    let wMem0 := (Acorn.Cslu.csluWireFactory.init binaryProbeWireInterface seed).memHead.wMem
    ∀ i, i < 16 → i % 2 = 0 →
      (getB32 s7.mem.dyn.hCur i).Finite ∧
      |numerical32 (getB32 s7.mem.dyn.hCur i)| ≤ (890 / 1000) * initGateUpper i ∧
      |numerical32 (getB32 s7.mem.dyn.hCur i)| ≤ 256 / 1000 ∧
      (1 / 100 ≤ |numerical32 (getB32 wMem0 (a0.val * 16 + i))| →
        (same = true →
          -(84 / 10000) - (60 / 1000) * ((124 / 100) * initGateUpper i + 1 / 100000) ≤
            s0Sign a0 hit1 wMem0 i * numerical32 (getB32 s7.mem.dyn.hCur i)) ∧
        (same = false → s0Sign a0 hit1 wMem0 i * numerical32 (getB32 s7.mem.dyn.hCur i) ≤
          rsH6Upper i))
  bvBig :
    let wMem0 := (Acorn.Cslu.csluWireFactory.init binaryProbeWireInterface seed).memHead.wMem
    ∀ i, i < 16 → i % 2 = 0 →
      1 / 100 ≤ |numerical32 (getB32 wMem0 (a0.val * 16 + i))| →
      (same = true → -(110 / 1000) ≤
        s0Sign a0 hit1 wMem0 i * numerical32 (getB32 s7.mem.params.bv i)) ∧
      (same = false →
        s0Sign a0 hit1 wMem0 i * numerical32 (getB32 s7.mem.params.bv i) ≤ 523 / 10000)

theorem rsH6Upper_from_cube (k : Nat) (hk : k < 8) :
    (1 - (g0Val (2 * k) / (124 / 100) - 1 / 100000)) ^ 3 *
        ((160 / 1000) * initGateUpper (2 * k)) + 23 / 10000 ≤ rsH6Upper (2 * k) := by
  have hG0 := g0Val_bounds (2 * k) (by omega) (by omega)
  have hLo := g0Val_lower_k k hk
  have hC : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  rcases hC with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h1 := hLo.1 rfl
    have hA : 1 - (g0Val 0 / (124 / 100) - 1 / 100000) ≤ 597 / 1000 := by linarith only [h1]
    have h0 : 0 ≤ 1 - (g0Val 0 / (124 / 100) - 1 / 100000) := by linarith only [hG0.2.2]
    have hP := pow_le_pow_left₀ h0 hA 3
    change _ * ((160 / 1000) * (64 / 128)) + 23 / 10000 ≤ 20 / 1000; linarith only [hP]
  · have h1 := hLo.2.1 rfl
    have hA : 1 - (g0Val 2 / (124 / 100) - 1 / 100000) ≤ 791 / 1000 := by linarith only [h1]
    have h0 : 0 ≤ 1 - (g0Val 2 / (124 / 100) - 1 / 100000) := by linarith only [hG0.2.2]
    have hP := pow_le_pow_left₀ h0 hA 3
    change _ * ((160 / 1000) * (36 / 128)) + 23 / 10000 ≤ 25 / 1000; linarith only [hP]
  · have h1 := hLo.2.2.1 rfl
    have hA : 1 - (g0Val 4 / (124 / 100) - 1 / 100000) ≤ 888 / 1000 := by linarith only [h1]
    have h0 : 0 ≤ 1 - (g0Val 4 / (124 / 100) - 1 / 100000) := by linarith only [hG0.2.2]
    have hP := pow_le_pow_left₀ h0 hA 3
    change _ * ((160 / 1000) * (20 / 128)) + 23 / 10000 ≤ 20 / 1000; linarith only [hP]
  · have h1 := hLo.2.2.2 rfl
    have hA : 1 - (g0Val 6 / (124 / 100) - 1 / 100000) ≤ 936 / 1000 := by linarith only [h1]
    have h0 : 0 ≤ 1 - (g0Val 6 / (124 / 100) - 1 / 100000) := by linarith only [hG0.2.2]
    have hP := pow_le_pow_left₀ h0 hA 3
    change _ * ((160 / 1000) * (12 / 128)) + 23 / 10000 ≤ 15 / 1000; linarith only [hP]
  · have hA : 1 - (g0Val 8 / (124 / 100) - 1 / 100000) ≤ 1 := by linarith only [hG0.1]
    have h0 : 0 ≤ 1 - (g0Val 8 / (124 / 100) - 1 / 100000) := by linarith only [hG0.2.2]
    have hP := pow_le_pow_left₀ h0 hA 3
    change _ * ((160 / 1000) * (6 / 128)) + 23 / 10000 ≤ 10 / 1000; linarith only [hP]
  · have hA : 1 - (g0Val 10 / (124 / 100) - 1 / 100000) ≤ 1 := by linarith only [hG0.1]
    have h0 : 0 ≤ 1 - (g0Val 10 / (124 / 100) - 1 / 100000) := by linarith only [hG0.2.2]
    have hP := pow_le_pow_left₀ h0 hA 3
    change _ * ((160 / 1000) * (4 / 128)) + 23 / 10000 ≤ 8 / 1000; linarith only [hP]
  · have hA : 1 - (g0Val 12 / (124 / 100) - 1 / 100000) ≤ 1 := by linarith only [hG0.1]
    have h0 : 0 ≤ 1 - (g0Val 12 / (124 / 100) - 1 / 100000) := by linarith only [hG0.2.2]
    have hP := pow_le_pow_left₀ h0 hA 3
    change _ * ((160 / 1000) * (2 / 128)) + 23 / 10000 ≤ 5 / 1000; linarith only [hP]
  · have hA : 1 - (g0Val 14 / (124 / 100) - 1 / 100000) ≤ 1 := by linarith only [hG0.1]
    have h0 : 0 ≤ 1 - (g0Val 14 / (124 / 100) - 1 / 100000) := by linarith only [hG0.2.2]
    have hP := pow_le_pow_left₀ h0 hA 3
    change _ * ((160 / 1000) * (1 / 128)) + 23 / 10000 ≤ 4 / 1000; linarith only [hP]

theorem rsH7Upper_step (k : Nat) (hk : k < 8) (g7 : ℚ)
    (hGLo : g0Val (2 * k) / (130 / 100) - 1 / 100000 ≤ g7) (_hG0 : 0 ≤ g7)
    (hGHi : g7 ≤ (130 / 100) * initGateUpper (2 * k) + 1 / 100000) :
    (1 - g7) * rsH6Upper (2 * k) + g7 * (525 / 10000) + 1 / 1000000 ≤ rsH7Upper (2 * k) := by
  have hLo := g0Val_lower_k k hk
  have hC : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  rcases hC with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h1 := hLo.1 rfl
    change (1 - g7) * (20 / 1000) + g7 * (525 / 10000) + 1 / 1000000 ≤ 47 / 1000
    change g7 ≤ (130 / 100) * (64 / 128) + 1 / 100000 at hGHi; linarith only [hGHi]
  · have h1 := hLo.2.1 rfl
    change (1 - g7) * (25 / 1000) + g7 * (525 / 10000) + 1 / 1000000 ≤ 40 / 1000
    change g7 ≤ (130 / 100) * (36 / 128) + 1 / 100000 at hGHi; linarith only [hGHi]
  · have h1 := hLo.2.2.1 rfl
    change (1 - g7) * (20 / 1000) + g7 * (525 / 10000) + 1 / 1000000 ≤ 29 / 1000
    change g7 ≤ (130 / 100) * (20 / 128) + 1 / 100000 at hGHi; linarith only [hGHi]
  · have h1 := hLo.2.2.2 rfl
    change (1 - g7) * (15 / 1000) + g7 * (525 / 10000) + 1 / 1000000 ≤ 21 / 1000
    change g7 ≤ (130 / 100) * (12 / 128) + 1 / 100000 at hGHi; linarith only [hGHi]
  · change (1 - g7) * (10 / 1000) + g7 * (525 / 10000) + 1 / 1000000 ≤ 14 / 1000
    change g7 ≤ (130 / 100) * (6 / 128) + 1 / 100000 at hGHi; linarith only [hGHi]
  · change (1 - g7) * (8 / 1000) + g7 * (525 / 10000) + 1 / 1000000 ≤ 11 / 1000
    change g7 ≤ (130 / 100) * (4 / 128) + 1 / 100000 at hGHi; linarith only [hGHi]
  · change (1 - g7) * (5 / 1000) + g7 * (525 / 10000) + 1 / 1000000 ≤ 7 / 1000
    change g7 ≤ (130 / 100) * (2 / 128) + 1 / 100000 at hGHi; linarith only [hGHi]
  · change (1 - g7) * (4 / 1000) + g7 * (525 / 10000) + 1 / 1000000 ≤ 5 / 1000
    change g7 ≤ (130 / 100) * (1 / 128) + 1 / 100000 at hGHi; linarith only [hGHi]

theorem rsSmallH7_le_big (k : Nat) (hk : k < 8) :
    (201 / 10000 : ℚ) * min (306 / 1000) ((1300 / 1000) * initGateUpper (2 * k)) ≤
      (1771 / 10000) * rsH7Upper (2 * k) := by
  have hC : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  rcases hC with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (unfold initGateUpper rsH7Upper; norm_num)

theorem rsSmallH6_le_big (k : Nat) (hk : k < 8) :
    (201 / 10000 : ℚ) * min (256 / 1000) ((890 / 1000) * initGateUpper (2 * k)) ≤
      (1771 / 10000) * rsH6Upper (2 * k) + 2 / 1000 := by
  have hC : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  rcases hC with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (unfold initGateUpper rsH6Upper; norm_num)


theorem cslu_rs_step6_sumDiff {seed : UInt64} {a0 : Fin 2} {hit1 : Bool}
    {s6 : Acorn.Cslu.CsluState binaryProbeWireInterface}
    {pr6 : Acorn.Cslu.CsluPrevRecord 2}
    (hSt6 : RsCsluState6 seed a0 hit1 false s6 pr6)
    (hNext : Array Binary32)
    (hF : ∀ i, i < 16 → i % 2 = 0 →
      |numerical32 (getB32 hNext i)| ≤ 256 / 1000 ∧
      |numerical32 (getB32 hNext i) - numerical32 (getB32 s6.mem.dyn.hCur i)| ≤
        (58 / 100) * initGateUpper i + 1 / 100000 ∧
      (1 / 100 ≤ |numerical32 (getB32 (Acorn.Cslu.csluWireFactory.init binaryProbeWireInterface
          seed).memHead.wMem (a0.val * 16 + i))| →
        s0Sign a0 hit1 (Acorn.Cslu.csluWireFactory.init binaryProbeWireInterface seed).memHead.wMem
          i * (numerical32 (getB32 hNext i) - numerical32 (getB32 s6.mem.dyn.hCur i)) ≤
          (14 / 1000) * initGateUpper i + 1 / 100000)) :
    let wMem0 := (Acorn.Cslu.csluWireFactory.init binaryProbeWireInterface seed).memHead.wMem
    let a2 : Fin 2 := if hit1 then a0 else otherFin2 a0
    (∑ k ∈ Finset.range 8,
      numerical32 (getB32 s6.memHead.wMem (a2.val * 16 + 2 * k)) *
        numerical32 (getB32 hNext (2 * k))) -
    (∑ k ∈ Finset.range 8,
      numerical32 (getB32 wMem0 (a2.val * 16 + 2 * k)) *
        numerical32 (getB32 s6.mem.dyn.hCur (2 * k))) ≤ 13 / 1000 := by
  dsimp only
  let s0 := Acorn.Cslu.csluWireFactory.init binaryProbeWireInterface seed
  let wMem0 := s0.memHead.wMem
  have hInitW := csluInit_wMem_act2 binaryProbeWireInterface rfl seed
  let a2 : Fin 2 := if hit1 then a0 else otherFin2 a0
  rw [← Finset.sum_sub_distrib]
  calc ∑ k ∈ Finset.range 8, _
      ≤ ∑ k ∈ Finset.range 8,
          ((59 / 10000 + (82 / 10000) * (256 / 1000)) * initGateUpper (2 * k) +
           1 / 10000) := Finset.sum_le_sum fun k hk => by
        have hk8 := Finset.mem_range.mp hk
        have hW := s0Sign_wMem0 a0 hit1 wMem0 hInitW (2 * k) (by omega) (by omega)
        have hFk := hF (2 * k) (by omega) (by omega)
        have hDW := hSt6.wMemA2 (2 * k) (by omega) (by omega)
        have hId : numerical32 (getB32 s6.memHead.wMem (a2.val * 16 + 2 * k)) *
            numerical32 (getB32 hNext (2 * k)) -
            numerical32 (getB32 wMem0 (a2.val * 16 + 2 * k)) *
            numerical32 (getB32 s6.mem.dyn.hCur (2 * k)) =
            numerical32 (getB32 wMem0 (a2.val * 16 + 2 * k)) *
              (numerical32 (getB32 hNext (2 * k)) -
               numerical32 (getB32 s6.mem.dyn.hCur (2 * k))) +
            (numerical32 (getB32 s6.memHead.wMem (a2.val * 16 + 2 * k)) -
             numerical32 (getB32 wMem0 (a2.val * 16 + 2 * k))) *
              numerical32 (getB32 hNext (2 * k)) := by ring
        rw [hId]
        have hIU : 0 ≤ initGateUpper (2 * k) := by
          linarith only [(g0Val_bounds (2 * k) (by omega) (by omega)).1,
            (g0Val_bounds (2 * k) (by omega) (by omega)).2.1]
        have hP2 : |(numerical32 (getB32 s6.memHead.wMem (a2.val * 16 + 2 * k)) -
            numerical32 (getB32 wMem0 (a2.val * 16 + 2 * k))) *
            numerical32 (getB32 hNext (2 * k))| ≤
            ((82 / 10000) * initGateUpper (2 * k) + 3 / 100000) * (256 / 1000) := by
          rw [abs_mul]; exact mul_le_mul hDW hFk.1 (abs_nonneg _) (by linarith only [hIU])
        have hP1 : numerical32 (getB32 wMem0 (a2.val * 16 + 2 * k)) *
            (numerical32 (getB32 hNext (2 * k)) -
             numerical32 (getB32 s6.mem.dyn.hCur (2 * k))) ≤
            (59 / 10000) * initGateUpper (2 * k) + 5 / 100000 := by
          by_cases hBig : 1 / 100 ≤ |numerical32 (getB32 wMem0 (a0.val * 16 + 2 * k))|
          · have hDM := hFk.2.2 hBig
            have hS2 : s0Sign a0 hit1 wMem0 (2 * k) * s0Sign a0 hit1 wMem0 (2 * k) = 1 := by
              rcases s0Sign_cases a0 hit1 wMem0 (2 * k) with h | h <;> rw [h] <;> norm_num
            have hProd : numerical32 (getB32 wMem0 (a2.val * 16 + 2 * k)) *
                (numerical32 (getB32 hNext (2 * k)) -
                 numerical32 (getB32 s6.mem.dyn.hCur (2 * k))) =
                (s0Sign a0 hit1 wMem0 (2 * k) * numerical32 (getB32 wMem0 (a2.val * 16 + 2 * k))) *
                (s0Sign a0 hit1 wMem0 (2 * k) * (numerical32 (getB32 hNext (2 * k)) -
                 numerical32 (getB32 s6.mem.dyn.hCur (2 * k)))) := by
              calc _ = (s0Sign a0 hit1 wMem0 (2 * k) * s0Sign a0 hit1 wMem0 (2 * k)) *
                    (numerical32 (getB32 wMem0 (a2.val * 16 + 2 * k)) *
                     (numerical32 (getB32 hNext (2 * k)) -
                      numerical32 (getB32 s6.mem.dyn.hCur (2 * k)))) := by rw [hS2, one_mul]
                _ = _ := by ring
            rw [hProd]
            have hWLo := hW.2.2.2.2.2.2.1
            have hWA2 : s0Sign a0 hit1 wMem0 (2 * k) *
                numerical32 (getB32 wMem0 (a2.val * 16 + 2 * k)) ≤ 885 / 10000 := by
              have hB : |numerical32 (getB32 wMem0 (a2.val * 16 + 2 * k))| ≤ 885 / 10000 := by
                cases hit1 <;> simp only [a2, Bool.false_eq_true, ↓reduceIte]
                · exact hW.2.2.2.1
                · exact hW.2.2.1
              rcases s0Sign_cases a0 hit1 wMem0 (2 * k) with hSC | hSC <;>
                (rw [hSC]; have hB' := abs_le.mp hB; simp only [one_mul, neg_mul]
                 linarith only [hB'.1, hB'.2])
            have hX0 : 0 ≤ s0Sign a0 hit1 wMem0 (2 * k) *
                numerical32 (getB32 wMem0 (a2.val * 16 + 2 * k)) := by
              dsimp only [a2] at hWLo ⊢; linarith only [hWLo, hBig]
            have hR0 : 0 ≤ (14 / 1000 : ℚ) * initGateUpper (2 * k) + 1 / 100000 := by
              linarith only [hIU]
            have hM1 := mul_le_mul_of_nonneg_left hDM hX0
            have hM2 := mul_le_mul_of_nonneg_right hWA2 hR0
            linarith only [hM1, hM2, hIU]
          · have hWLe : |numerical32 (getB32 wMem0 (a2.val * 16 + 2 * k))| ≤
                1 / 100 + 1 / 100000 := by
              have h1 := hW.2.2.2.2.2.2.1; have h2 := hW.2.2.2.2.2.2.2.1
              have hLt : |numerical32 (getB32 wMem0 (a0.val * 16 + 2 * k))| < 1 / 100 :=
                lt_of_not_ge hBig
              have hAbsNn : 0 ≤ |numerical32 (getB32 wMem0 (a0.val * 16 + 2 * k))| :=
                abs_nonneg _
              dsimp only [a2] at h1 h2 ⊢
              rcases s0Sign_cases a0 hit1 wMem0 (2 * k) with hSC | hSC <;>
                (rw [hSC] at h1 h2; simp only [one_mul, neg_mul] at h1 h2
                 rw [abs_le]; constructor <;> linarith only [h1, h2, hLt, hAbsNn])
            have hP := mul_le_mul hWLe hFk.2.1 (abs_nonneg _) (by norm_num)
            rw [← abs_mul] at hP; linarith only [(abs_le.mp hP).2, hIU]
        linarith only [(abs_le.mp hP2).2, hP1]
    _ = (59 / 10000 + (82 / 10000) * (256 / 1000)) * (145 / 128) + 8 * (1 / 10000) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_initGateUpper, Finset.sum_const,
          Finset.card_range, nsmul_eq_mul]; norm_num
    _ ≤ 13 / 1000 := by norm_num

theorem binaryProbePercept_empty_obs (p : PolyPercept binaryProbeInterface) :
    p.obs.tokens = [] ∧
      ∀ i : Fin binaryProbeInterface.maxScalars, p.obs.scalarMask.get i = false := by
  rcases p with ⟨⟨toks, hToks, _, _⟩, _, _, _⟩
  exact ⟨List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hToks),
    fun i => (Nat.not_lt_zero i.val i.isLt).elim⟩

end AcornVerif.V2.CsluRegimeShift
