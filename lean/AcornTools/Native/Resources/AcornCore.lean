module

public import Lean.Data.Name

namespace AcornNativeResourceAudit.AcornCore
open Lean

@[expose] public def roots : Array (Name × Nat) := #[
  (`Acorn.Binary32.add, 9),
  (`Acorn.Binary32.sub, 9),
  (`Acorn.Binary32.mul, 9),
  (`Acorn.Binary32.div, 9),
  (`Acorn.Binary32.ofUInt64, 5),
  (`Acorn.Binary64.add, 9),
  (`Acorn.Binary64.sub, 9),
  (`Acorn.Binary64.mul, 9),
  (`Acorn.Binary64.div, 9),
  (`Acorn.Binary64.ofUInt64, 5),
  (`Acorn.Word.multiplyHigh, 69),
  (`Acorn.Word.below, 71),
  (`Acorn.Binary64.less, 48),
  (`Acorn.Conversion.toI32Word, 59),
  (`Acorn.Portable.powerOfTwoWord, 9),
  (`Acorn.Rounding.nearestEvenWord, 24),
  (`Acorn.Rounding.wordShift64, 35),
  (`Acorn.Conversion.roundedNormal, 46),
  (`Acorn.Conversion.subnormalFractionWord, 70),
  (`Acorn.Conversion.normalMagnitude, 78),
  (`Acorn.Conversion.ofI64Word, 15),
  (`Acorn.Conversion.ofI32Word, 19),
  (`Acorn.Conversion.narrow, 105),
  (`Acorn.Portable.expSeries, 254),
  (`Acorn.Portable.lnSeries, 186),
  (`Acorn.Conversion.widen, 65),
  (`Acorn.Binary32.less, 48),
  (`Acorn.Binary32.numericallyEqual, 54),
  (`Acorn.Binary32.lessOrEqual, 70),
  (`Acorn.Binary32.isZero, 7),
  (`Acorn.Conversion.toI64Word, 60),
  (`Acorn.Portable.exp, 762),
  (`Acorn.Portable.ln, 658),
  (`Acorn.Portable.pow, 1396),
  (`Acorn.Portable.sqrtStep, 32),
  (`Acorn.Portable.sqrt, 456),
  (`Acorn.Portable.expWide, 544),
  (`Acorn.Portable.sigmoid, 840),
  (`Acorn.Portable.expm1Series, 232),
  (`Acorn.Portable.tanhMagnitude, 800),
  (`Acorn.Portable.tanh, 840),
  (`Acorn.PortableTrig.expWide64, 1000),
  (`Acorn.PortableTrig.expm1NegWide, 1200),
  (`Acorn.PortableTrig.sqrtWideNormal, 400),
  (`Acorn.PortableTrig.sqrtWide, 600),
  (`Acorn.PortableTrig.tanhMagnitudeWide64, 1500),
  (`Acorn.PortableTrig.tanhWide64, 1600),
  (`Acorn.PortableTrig.sigmoidWide64, 1500),
  (`Acorn.PortableTrig.trigQuadrant, 200),
  (`Acorn.PortableTrig.trigRemainder, 200),
  (`Acorn.PortableTrig.cosTailSeries, 300),
  (`Acorn.PortableTrig.sinTailSeries, 300),
  (`Acorn.PortableTrig.cosReduced, 400),
  (`Acorn.PortableTrig.sinReduced, 400),
  (`Acorn.Conversion.cappedTrunc128, 45),
  (`Acorn.Features.durationWord, 128),
  (`Acorn.Binary32.positiveDecidable, 22),
  (`Acorn.Binary32.instDecidableFinite, 9),
  (`Acorn.Binary64.instDecidableFinite, 9),
  (`Acorn.Interval32.orderedDecidable, 70),
  (`Acorn.Interval32.instDecidableContains, 113),
  (`Acorn.Interval32.saturate, 114),
  (`Acorn.Conversion.toI64, 64),
  (`Acorn.Features.durationRemaining, 132)
]

@[expose] public def reviewedNonNumericalInitializers : List (Name × Name) := [
  (`AcornPrimitives.SwiftTd, `Acorn.SwiftTd.ExploreRate.never),
  (`AcornPrimitives.SwiftTd, `Acorn.NumericState.firstLoopElement._redArg._boxed_const_1),
  (`AcornPrimitives.SwiftTd, `Acorn.NumericState.checksumMultiplier)
]

end AcornNativeResourceAudit.AcornCore
