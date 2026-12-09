module
public import Init
@[expose] public section
namespace AcornVerif.Intent.R2A2Cap

inductive Block | linear | nonlinear | bias deriving DecidableEq
inductive UnitKind | bilinear | tanhGlu deriving DecidableEq

structure Config where
  (obsDim bankSize fanIn actCount : Nat)
  fanInIndices : List (List Nat)
  (etaLin etaNl etaBias etaSparse : Rat)
  (betaMin betaMaxLin betaMaxNl betaMaxBias : Rat)
  (alphaInitLin alphaInitNl alphaInitBias : Rat)
  weightBound : Rat
  maturity : Nat
  (confFactor tieWindow : Rat)
  workPerStep : Nat
  deriving DecidableEq

def Config.etaOf (c : Config) : Block → Rat
  | .linear => c.etaLin | .nonlinear => c.etaNl | .bias => c.etaBias
def Config.betaMaxOf (c : Config) : Block → Rat
  | .linear => c.betaMaxLin | .nonlinear => c.betaMaxNl | .bias => c.betaMaxBias

structure GtQuery where
  age : Nat
  (meanAlpha medAlpha rankUtil medUtil : Rat)
  accrualReady : Bool
  deriving DecidableEq

def isFiniteBits32 (bits : UInt32) : Bool := ((bits >>> 23) &&& 0xff) != 0xff

structure Model where
  cfg : Config
  stepSize : Rat → Rat
  updateBeta : Block × Rat × Rat → Rat
  sparseUnit : UnitKind × Rat × Rat → Rat
  perturbationUtil : Rat × Rat → Rat
  gtEligible : GtQuery → Bool
  biasTransfer : Rat × Rat × Rat → Rat
  admitWord32 : UInt32 → UInt32
  selectTie : Rat × Rat → Bool

end AcornVerif.Intent.R2A2Cap
