module
public import Init
@[expose] public section
namespace AcornVerif.Intent.Cslu

inductive ActKind | gate | value deriving DecidableEq
inductive ParamKind | gateBias | valBias | weight deriving DecidableEq
inductive AccumPrecision | narrow32 | wide64 deriving DecidableEq
inductive ReplayPolicy | onceOnlyNoReplay | replayBuffer | bpttWindow deriving DecidableEq

structure ProposerPolicy where
  (trDecay varDecay tdEmaRate energyEps : Rat)
  minSlotAge : Nat
  (slotUtilCeiling evictRatio minProposalScore : Rat)
  deriving DecidableEq

structure Config where
  (obsDim memUnits sparseFanIn adaptSlots actCount : Nat)
  slotIndices : List (List Nat)
  (bgMin bgMax bvBound gateL2Max valL2Max weightBound : Rat)
  (alphaRec etaRec lv epsSlot tieWindow : Rat)
  accumPrecision : AccumPrecision
  replayPolicy : ReplayPolicy
  (workCoeffTok workCoeffScal workCoeffAct workCoeffObs workCoeffParam workConst : Nat)
  maxStateBytes : Nat
  schemaTag : UInt64
  proposer : ProposerPolicy
  deriving DecidableEq

def Config.paramCount (c : Config) : Nat :=
  2 * c.memUnits + 2 * c.memUnits * c.sparseFanIn

def Config.paramLo (c : Config) : ParamKind → Rat
  | .gateBias => c.bgMin
  | .valBias => -c.bvBound
  | .weight => -c.weightBound

def Config.paramHi (c : Config) : ParamKind → Rat
  | .gateBias => c.bgMax
  | .valBias => c.bvBound
  | .weight => c.weightBound

structure SlotQuery where
  proposalReady : Bool
  slotAge : Nat
  (slotUtil currentChanScore candChanScore : Rat)
  deriving DecidableEq

structure StreamEvent where
  datumLag : Nat
  isReset : Bool
  deriving DecidableEq

structure WorkQuery where
  (maxTokens maxScalars actCount lifetimeStep : Nat)
  deriving DecidableEq

def isFiniteBits32 (bits : UInt32) : Bool := ((bits >>> 23) &&& 0xff) != 0xff

structure Model where
  cfg : Config
  unitAct : ActKind × Rat → Rat
  csluStep : Rat × Rat × Rat → Rat
  rtrlTrace : Rat × Rat × Rat → Rat
  slotScaleUpdate : Rat × Rat → Rat
  slotNormStep : Rat × Rat → Rat
  clampParam : ParamKind × Rat → Rat
  capScale : Rat × Rat → Rat
  debiasEma : Rat × Rat × Rat → Rat
  nullVarFloor : Rat × Rat → Rat
  eventWeight : Rat × Rat → Rat
  slotRewireEligible : SlotQuery → Bool
  admitWord32 : UInt32 → UInt32
  selectTie : Rat × Rat → Bool
  consumesOnceOnly : List StreamEvent → Bool
  stepWorkBound : WorkQuery → Nat
  encodeState : UInt32 → List UInt8
  decodeState : List UInt8 → Option UInt32

end AcornVerif.Intent.Cslu
