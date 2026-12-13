module

public import AcornContractsVerif.LeanIntentBridge
public import AcornVerif.Intent.CsluTypes

@[expose] public section

namespace AcornVerif.Intent.Cslu.Blind

open LeanIntent AcornVerif.Intent.Cslu

def maxRat (a b : Rat) : Rat :=
  if a ≤ b then b else a

def clampRat (lo hi x : Rat) : Rat :=
  if x ≤ lo then lo else if hi ≤ x then hi else x

def workLowerBound (q : WorkQuery) : Nat :=
  q.maxTokens + q.maxScalars + q.actCount + 1

def workUpperBound (c : Config) (q : WorkQuery) : Nat :=
  c.workCoeffTok * q.maxTokens +
  c.workCoeffScal * q.maxScalars +
  c.workCoeffAct * q.actCount +
  c.workCoeffObs * c.obsDim +
  c.workCoeffParam * c.paramCount +
  c.workConst

def isEven (n : Nat) : Prop :=
  n % 2 = 0

def noDuplicates : List Nat → Prop
  | [] => True
  | x :: xs => x ∉ xs ∧ noDuplicates xs

def inClosedInterval : Rat × Rat × Rat → Prop
  | (lo, hi, x) => lo ≤ x ∧ x ≤ hi

def inOpenInterval : Rat × Rat × Rat → Prop
  | (lo, hi, x) => lo < x ∧ x < hi

def strictlyIncreasingOn : Rat × Rat × (Rat → Rat) → Prop
  | (lo, hi, f) =>
    ∀ x y : Rat,
      inClosedInterval (lo, hi, x) →
      inClosedInterval (lo, hi, y) →
      x < y →
      f x < f y

def strictlyIncreasingNonneg (f : Rat → Rat) : Prop :=
  ∀ x y : Rat, 0 ≤ x → x < y → f x < f y

def slotRewireCondition : ProposerPolicy × SlotQuery → Prop
  | (p, q) =>
    q.proposalReady = true ∧
    p.minSlotAge ≤ q.slotAge ∧
    q.slotUtil < p.slotUtilCeiling ∧
    q.currentChanScore < p.evictRatio * q.candChanScore

def isFiniteWord32 (w : UInt32) : Prop :=
  isFiniteBits32 w = true

def isOnlineEvent (ev : StreamEvent) : Prop :=
  ev.datumLag = 0 ∧ ev.isReset = false

end AcornVerif.Intent.Cslu.Blind

namespace AcornVerif.Intent.Cslu

open LeanIntent Blind

def csluBlind : IntentRecord Model where
  shape :=
    Shape.bundle Model.cfg
      { name := "unitAct", In := ActKind × Rat, Out := Rat, get := Model.unitAct }
      [ { name := "csluStep", In := Rat × Rat × Rat, Out := Rat, get := Model.csluStep }
      , { name := "rtrlTrace", In := Rat × Rat × Rat, Out := Rat, get := Model.rtrlTrace }
      , { name := "slotScaleUpdate", In := Rat × Rat, Out := Rat, get := Model.slotScaleUpdate }
      , { name := "slotNormStep", In := Rat × Rat, Out := Rat, get := Model.slotNormStep }
      , { name := "clampParam", In := ParamKind × Rat, Out := Rat, get := Model.clampParam }
      , { name := "capScale", In := Rat × Rat, Out := Rat, get := Model.capScale }
      , { name := "debiasEma", In := Rat × Rat × Rat, Out := Rat, get := Model.debiasEma }
      , { name := "nullVarFloor", In := Rat × Rat, Out := Rat, get := Model.nullVarFloor }
      , { name := "eventWeight", In := Rat × Rat, Out := Rat, get := Model.eventWeight }
      , { name := "slotRewireEligible", In := SlotQuery, Out := Bool,
          get := Model.slotRewireEligible }
      , { name := "admitWord32", In := UInt32, Out := UInt32, get := Model.admitWord32 }
      , { name := "selectTie", In := Rat × Rat, Out := Bool, get := Model.selectTie }
      , { name := "consumesOnceOnly", In := List StreamEvent, Out := Bool,
          get := Model.consumesOnceOnly }
      , { name := "stepWorkBound", In := WorkQuery, Out := Nat, get := Model.stepWorkBound }
      , { name := "encodeState", In := UInt32, Out := List UInt8, get := Model.encodeState }
      , { name := "decodeState", In := List UInt8, Out := Option UInt32,
          get := Model.decodeState }
      ]
  dom := []
  props :=
    [ { name := "architecture dimensions"
        holds := fun m =>
          0 < m.cfg.obsDim ∧
          isEven m.cfg.memUnits ∧
          2 ≤ m.cfg.memUnits ∧
          0 < m.cfg.sparseFanIn ∧
          m.cfg.sparseFanIn ≤ m.cfg.obsDim ∧
          0 < m.cfg.adaptSlots ∧
          m.cfg.adaptSlots ≤ m.cfg.sparseFanIn ∧
          0 < m.cfg.actCount }
    , { name := "sparse input wiring"
        holds := fun m =>
          m.cfg.slotIndices.length = m.cfg.memUnits ∧
          ∀ row ∈ m.cfg.slotIndices,
            row.length = m.cfg.sparseFanIn ∧
            noDuplicates row ∧
            ∀ idx ∈ row, idx < m.cfg.obsDim }
    , { name := "activation bias bounds"
        holds := fun m =>
          m.cfg.bgMin < 0 ∧
          0 < m.cfg.bgMax ∧
          0 < m.cfg.bvBound }
    , { name := "gate activation bounds and strict monotonicity"
        holds := fun m =>
          (∀ x : Rat, inClosedInterval (0, 1, m.unitAct (.gate, x))) ∧
          (∀ x : Rat,
            inClosedInterval (m.cfg.bgMin, m.cfg.bgMax, x) →
            inOpenInterval (0, 1, m.unitAct (.gate, x))) ∧
          strictlyIncreasingOn (m.cfg.bgMin, m.cfg.bgMax, fun x => m.unitAct (.gate, x)) }
    , { name := "value activation bounds, zero-centering, and strict monotonicity"
        holds := fun m =>
          (∀ x : Rat, inClosedInterval (-1, 1, m.unitAct (.value, x))) ∧
          m.unitAct (.value, 0) = 0 ∧
          strictlyIncreasingOn
            (-m.cfg.bvBound, m.cfg.bvBound, fun x => m.unitAct (.value, x)) }
    , { name := "selective latching convex state update"
        holds := fun m =>
          ∀ hPrev g v : Rat,
            inClosedInterval (-1, 1, hPrev) →
            inClosedInterval (0, 1, g) →
            inClosedInterval (-1, 1, v) →
            m.csluStep (hPrev, g, v) = (1 - g) * hPrev + g * v }
    , { name := "exact online RTRL sensitivity trace update"
        holds := fun m =>
          ∀ ePrev g dLoc : Rat,
            inClosedInterval (0, 1, g) →
            m.rtrlTrace (ePrev, g, dLoc) = (1 - g) * ePrev + dLoc }
    , { name := "scaling, projection, and step-size configuration bounds"
        holds := fun m =>
          0 < m.cfg.alphaRec ∧
          0 < m.cfg.epsSlot ∧
          0 < m.cfg.gateL2Max ∧
          0 < m.cfg.valL2Max ∧
          0 < m.cfg.weightBound ∧
          inOpenInterval (0, 1, m.cfg.etaRec) ∧
          0 < m.cfg.lv ∧
          2 * m.cfg.lv < 1 }
    , { name := "smooth Max-EMA slot scale nonnegativity"
        holds := fun m =>
          ∀ vOld ag : Rat, 0 ≤ m.slotScaleUpdate (vOld, ag) }
    , { name := "zero idle floor freezes inactive slot scale"
        holds := fun m =>
          ∀ vOld : Rat, 0 ≤ vOld → m.slotScaleUpdate (vOld, 0) = vOld }
    , { name := "smooth Max-EMA slot scale peak tracking and strict contraction"
        holds := fun m =>
          (∀ vOld ag : Rat,
            0 ≤ vOld → 0 ≤ ag →
            ag ≤ m.slotScaleUpdate (vOld, ag) ∧
            m.slotScaleUpdate (vOld, ag) ≤ maxRat vOld ag) ∧
          (∀ vOld ag : Rat,
            0 < ag → ag < vOld →
            m.slotScaleUpdate (vOld, ag) < vOld) }
    , { name := "normalized slot step bound and exact clamped update"
        holds := fun m =>
          (∀ gp vNew : Rat,
            inClosedInterval (-m.cfg.alphaRec, m.cfg.alphaRec, m.slotNormStep (gp, vNew))) ∧
          (∀ gp vNew : Rat,
            0 ≤ vNew →
            m.slotNormStep (gp, vNew) =
              m.cfg.alphaRec * clampRat (-1) 1 (gp / (vNew + m.cfg.epsSlot))) }
    , { name := "parameter clamping onto configured bounds"
        holds := fun m =>
          ∀ (k : ParamKind) (x : Rat),
            m.clampParam (k, x) = clampRat (m.cfg.paramLo k) (m.cfg.paramHi k) x }
    , { name := "projection and overshoot cap scaling"
        holds := fun m =>
          ∀ val lim : Rat,
            0 < lim →
            m.capScale (val, lim) = if val ≤ lim then 1 else lim / val }
    , { name := "pluggable proposer policy parameter bounds"
        holds := fun m =>
          inOpenInterval (0, 1, m.cfg.proposer.trDecay) ∧
          inOpenInterval (0, 1, m.cfg.proposer.varDecay) ∧
          inOpenInterval (0, 1, m.cfg.proposer.tdEmaRate) ∧
          0 < m.cfg.proposer.energyEps ∧
          0 < m.cfg.proposer.minSlotAge ∧
          0 < m.cfg.proposer.slotUtilCeiling ∧
          inOpenInterval (0, 1, m.cfg.proposer.evictRatio) ∧
          0 < m.cfg.proposer.minProposalScore }
    , { name := "Class-A EMA initialization debiasing"
        holds := fun m =>
          ∀ ema mass fb : Rat,
            m.debiasEma (ema, mass, fb) = if 0 < mass then ema / mass else fb }
    , { name := "Class-A null-variance floor on nonnegative variances"
        holds := fun m =>
          ∀ s2Emp s2Null : Rat,
            0 ≤ s2Emp → 0 ≤ s2Null →
            m.nullVarFloor (s2Emp, s2Null) = maxRat s2Emp s2Null }
    , { name := "energy-weighted event clock range, zero anchor, and strict monotonicity"
        holds := fun m =>
          (∀ e x2 : Rat, 0 ≤ e → 0 ≤ x2 → inClosedInterval (0, 1, m.eventWeight (e, x2))) ∧
          (∀ x2 : Rat, 0 ≤ x2 → m.eventWeight (0, x2) = 0) ∧
          (∀ x2 : Rat, 0 ≤ x2 → strictlyIncreasingNonneg (fun e => m.eventWeight (e, x2))) }
    , { name := "calm deterministic slot rewiring eligibility"
        holds := fun m =>
          ∀ q : SlotQuery,
            m.slotRewireEligible q = true ↔ slotRewireCondition (m.cfg.proposer, q) }
    , { name := "wide Binary64 reduction accumulation precision"
        holds := fun m => m.cfg.accumPrecision = .wide64 }
    , { name := "finite Binary32 word admission"
        holds := fun m =>
          ∀ w : UInt32,
            (isFiniteWord32 w → m.admitWord32 w = w) ∧
            (¬ isFiniteWord32 w → m.admitWord32 w = 0) }
    , { name := "greedy tie-window readout"
        holds := fun m =>
          0 ≤ m.cfg.tieWindow ∧
          ∀ q qMax : Rat,
            m.selectTie (q, qMax) = true ↔
              inClosedInterval (-m.cfg.tieWindow, m.cfg.tieWindow, qMax - q) }
    , { name := "strict online once-only no-replay policy"
        holds := fun m =>
          m.cfg.replayPolicy = .onceOnlyNoReplay ∧
          ∀ trace : List StreamEvent,
            m.consumesOnceOnly trace = true ↔ ∀ ev ∈ trace, isOnlineEvent ev }
    , { name := "positive per-step work coefficients"
        holds := fun m =>
          0 < m.cfg.workCoeffTok ∧
          0 < m.cfg.workCoeffScal ∧
          0 < m.cfg.workCoeffAct ∧
          0 < m.cfg.workCoeffObs ∧
          0 < m.cfg.workCoeffParam ∧
          0 < m.cfg.workConst }
    , { name := "lifetime-independent linear per-step work bound"
        holds := fun m =>
          (∀ q : WorkQuery, workLowerBound q ≤ m.stepWorkBound q) ∧
          (∀ (q : WorkQuery) (step' : Nat),
            m.stepWorkBound { q with lifetimeStep := step' } = m.stepWorkBound q) ∧
          (∀ q : WorkQuery, m.stepWorkBound q ≤ workUpperBound m.cfg q) }
    , { name := "checkpoint format header and size configuration"
        holds := fun m =>
          4 ≤ m.cfg.maxStateBytes ∧ m.cfg.schemaTag ≠ 0 }
    , { name := "checkpoint bounded exact round-trip for finite Binary32 words"
        holds := fun m =>
          ∀ w : UInt32,
            isFiniteWord32 w →
            (m.encodeState w).length ≤ m.cfg.maxStateBytes ∧
            m.decodeState (m.encodeState w) = some w }
    , { name := "checkpoint rejection of empty, oversized, and trailing-byte payloads"
        holds := fun m =>
          m.decodeState [] = none ∧
          (∀ bs : List UInt8, m.cfg.maxStateBytes < bs.length → m.decodeState bs = none) ∧
          (∀ (bs extra : List UInt8) (w : UInt32),
            m.decodeState bs = some w → extra ≠ [] → m.decodeState (bs ++ extra) = none) }
    , { name := "checkpoint decode soundness"
        holds := fun m =>
          ∀ (bs : List UInt8) (w : UInt32),
            m.decodeState bs = some w →
            isFiniteWord32 w ∧ bs.length ≤ m.cfg.maxStateBytes }
    ]
  vocab :=
    [ { name := "isEven", Arg := Nat, holds := isEven }
    , { name := "noDuplicates", Arg := List Nat, holds := noDuplicates }
    , { name := "inClosedInterval", Arg := Rat × Rat × Rat, holds := inClosedInterval }
    , { name := "inOpenInterval", Arg := Rat × Rat × Rat, holds := inOpenInterval }
    , { name := "strictlyIncreasingOn", Arg := Rat × Rat × (Rat → Rat),
        holds := strictlyIncreasingOn }
    , { name := "strictlyIncreasingNonneg", Arg := Rat → Rat,
        holds := strictlyIncreasingNonneg }
    , { name := "slotRewireCondition", Arg := ProposerPolicy × SlotQuery,
        holds := slotRewireCondition }
    , { name := "isFiniteWord32", Arg := UInt32, holds := isFiniteWord32 }
    , { name := "isOnlineEvent", Arg := StreamEvent, holds := isOnlineEvent }
    ]

end AcornVerif.Intent.Cslu
