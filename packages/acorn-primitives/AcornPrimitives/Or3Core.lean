module

public import AcornPrimitives.Or2Core

public section

namespace Acorn.Or3

open Acorn.R2A2Cap
open Acorn.Or2

inductive Or3Site where
  | visit
  | compare
  | read
  | policyPi
  | discoverUpdate
  | ctrlRebuild
  | stateKey
  | nodeAlloc
  | graphReset
  | edgeUpdate
  | backup
  | overlay
  | scalarOp
  deriving DecidableEq

instance : CostSite Or3Site where
  visit := .visit
  compare := .compare
  read := .read

@[expose] def or3BetaExp : Binary32 := ⟨0x3f800000⟩
@[expose] def or3Gamma : Binary32 := Acorn.R2A2Cap.defaultGamma
@[expose] def or3Epsilon : Binary32 := Acorn.R2A2Cap.defaultEpsilon
@[expose] def or3ItoKappa : Binary32 := Acorn.R2A2Cap.defaultItoKappa
@[expose] def or3DetThresh : Binary32 := Acorn.R2A2Cap.defaultItoKappa
@[expose] def or3EtaLin : Binary32 := Acorn.R2A2Cap.defaultEtaLin
@[expose] def or3EvtEps : Binary32 := Acorn.R2A2Cap.defaultEpsilon
@[expose] def or3AlphaInitBias : Binary32 := Acorn.R2A2Cap.defaultAlphaInitBias
@[expose] def or3TieWindow : Binary32 := Acorn.R2A2Cap.defaultTieWindow
@[expose] def or3TdClip : Binary32 := Acorn.Or2.or2TdClip
@[expose] def or3WeightBound : Binary32 := Acorn.R2A2Cap.defaultWeightBound
@[expose] def or3S1Min64 : Binary64 := Acorn.Or2.or2S1Min64
@[expose] def or3Four64 : Binary64 := ⟨0x4010000000000000⟩
@[expose] def or3TStale64 : Binary64 := ⟨0x4080000000000000⟩

@[expose] def ctrlSets : Nat := 64
@[expose] def ctrlWays : Nat := 2
@[expose] def trCells : Nat := cMax * ctrlSets * ctrlWays
@[expose] def noActSets : Nat := 64
@[expose] def noActWays : Nat := 4
@[expose] def naCells : Nat := cMax * noActSets * noActWays
@[expose] def nWays : Nat := 4
@[expose] def inDeg : Nat := 16
@[expose] def qCap : Nat := 1024
@[expose] def kPlan : Nat := 16
@[expose] def tStale : Nat := 512
@[expose] def or3MinEvalSeen : Nat := Acorn.Or2.minEvalSeen
@[expose] def confirmedCtrlThreshold : Nat := 4
@[expose] def autEmaShift : Nat := 9
@[expose] def autEmaOne : UInt16 := 32768
@[expose] def autEmaHalf : UInt16 := 16384
@[expose] def autNEffMax : Nat := (2 <<< autEmaShift) - 1
@[expose] def autScale30 : Binary64 := ⟨0x41d0000000000000⟩

@[expose] def nSetsFor (actCount : Nat) : Nat :=
  Acorn.Or2.allocSetsFor actCount

@[expose] def nStatesFor (actCount : Nat) : Nat :=
  nSetsFor actCount * nWays

@[expose] def nEdgesFor (actCount : Nat) : Nat :=
  nStatesFor actCount * actCount

@[expose] def satIncVisit (v : UInt8) : UInt8 :=
  if v < 2 then v + 1 else 2

@[expose] def or3SelectTie32 (q qMax : Binary32) : Bool :=
  if !isFiniteBits32 q.bits || !isFiniteBits32 qMax.bits then false
  else
    let rawDiff := qMax.sub q
    if !isFiniteBits32 rawDiff.bits then false
    else
      let lo := or3TieWindow.negate
      let hi := or3TieWindow
      !rawDiff.less lo && !hi.less rawDiff

@[expose] def naCellHash (vPrev : UInt64) : UInt64 :=
  Acorn.Rng.mix64 (vPrev ^^^ 0x243f6a8885a308d3)

@[expose] def trCellHash (vPrev : UInt64) (pa : Nat) : UInt64 :=
  Acorn.Rng.mix64 (vPrev ^^^ Acorn.Rng.mix64 (pa.toUInt64 + 0x9e3779b97f4a7c15))

@[expose] def ctrlChanHashPart (chId : UInt64) : UInt64 :=
  Acorn.Rng.mix64 (chId + 0x9e3779b97f4a7c15)

@[expose] def stateKeyChanPart (chId val : UInt64) : UInt64 :=
  Acorn.Rng.mix64 (chId ^^^ Acorn.Rng.mix64 (val + 0xbf58476d1ce4e5b9))

@[expose] def or3FoldNatRecCosted {α : Type} :
    Nat → Nat → α → (α → Nat → CostedWith Or3Site α) → CostedWith Or3Site α
  | 0, _, acc, _ => CostedWith.op .visit acc
  | rem + 1, i, acc, f =>
    CostedWith.charge .visit <|
      CostedWith.bind (f acc i) fun next =>
        or3FoldNatRecCosted rem (i + 1) next f

@[expose, noinline] def or3FoldNatCosted {α : Type} (n : Nat) (init : α)
    (f : α → Nat → CostedWith Or3Site α) : CostedWith Or3Site α :=
  or3FoldNatRecCosted n 0 init f

@[expose] def or3ReplicateArrayCosted {α : Type} (n : Nat) (v : α) :
    CostedWith Or3Site (Array α) :=
  CostedWith.bind (CostedWith.replicate n v) fun vec =>
    CostedWith.pure vec.toArray

@[expose] def getU8 (arr : Array UInt8) (idx : Nat) : UInt8 :=
  if h : idx < arr.size then arr[idx] else 0

@[expose] def setU8 (arr : Array UInt8) (idx : Nat) (val : UInt8) : Array UInt8 :=
  if h : idx < arr.size then arr.set idx val h else arr

structure Or3Config where
  actCount : Nat
  scalCount : Nat
  nSets : Nat
  nStates : Nat
  alphaP : Binary32
  lambdaU : Binary32
  betaExp : Binary32

@[expose] def Or3Config.forWire (w : Acorn.Wire.WireInterface) : Or3Config :=
  let actCount := w.iface.maxActions.word.toNat
  let scalCount := scalCountFor w
  let nSets := nSetsFor actCount
  { actCount := actCount
    scalCount := scalCount
    nSets := nSets
    nStates := nSets * nWays
    alphaP := or2AlphaP
    lambdaU := or2LambdaU
    betaExp := or3BetaExp }

structure Or3CtrlChan where
  gen : UInt32
  staySeen : UInt64
  stayM : Binary64
  stayS1 : Binary64
  persistent : Bool
  evalEvt : UInt64
  evtL : Binary64
  actEvtCtrl : Bool
  eval1 : UInt64
  m1 : Binary64
  s21 : Binary64
  s11 : Binary64
  w21 : Binary64
  z1 : Binary64
  fastCtrl : Bool
  inState : Bool
  deriving DecidableEq

@[expose] def Or3CtrlChan.empty : Or3CtrlChan where
  gen := 1
  staySeen := 0
  stayM := PortableTrig.zero64
  stayS1 := PortableTrig.zero64
  persistent := false
  evalEvt := 0
  evtL := PortableTrig.zero64
  actEvtCtrl := false
  eval1 := 0
  m1 := PortableTrig.zero64
  s21 := PortableTrig.zero64
  s11 := PortableTrig.zero64
  w21 := PortableTrig.zero64
  z1 := PortableTrig.zero64
  fastCtrl := false
  inState := false

structure Or3InEdge where
  src : UInt16
  act : UInt16
  srcGen : UInt32
  deriving DecidableEq

@[expose] def Or3InEdge.empty : Or3InEdge where
  src := 0
  act := 0
  srcGen := 0

@[expose] def getCtrlChan (arr : Array Or3CtrlChan) (idx : Nat) : Or3CtrlChan :=
  if h : idx < arr.size then arr[idx] else Or3CtrlChan.empty

@[expose] def setCtrlChan (arr : Array Or3CtrlChan) (idx : Nat) (val : Or3CtrlChan) :
    Array Or3CtrlChan :=
  if h : idx < arr.size then arr.set idx val h else arr

@[expose] def getInEdge (arr : Array Or3InEdge) (idx : Nat) : Or3InEdge :=
  if h : idx < arr.size then arr[idx] else Or3InEdge.empty

@[expose] def setInEdge (arr : Array Or3InEdge) (idx : Nat) (val : Or3InEdge) :
    Array Or3InEdge :=
  if h : idx < arr.size then arr.set idx val h else arr

structure Or3DiscoverState where
  ctrl : Array Or3CtrlChan
  evtO : Array Binary64
  evtE : Array Binary64
  evtGen : Array UInt32
  prevPolicyPi : Array Binary64
  trTag : Array UInt32
  trGen : Array UInt32
  trPred : Array UInt64
  trLru : Array UInt64
  naTag : Array UInt32
  naGen : Array UInt32
  naPred : Array UInt64
  naLru : Array UInt64
  ctrlChans : Array UInt16
  activeSetHash : UInt64
  everOverflowed : Bool
  autChg : Array UInt16
  autPTries : Array UInt16
  autQRev : Array UInt16
  autRTries : Array UInt16
  autAdm : Array UInt8
  autGen : Array UInt32
  deriving DecidableEq

structure Or3GraphNodes where
  graphGen : UInt32
  confirmedCtrlEvents : UInt64
  compositeControllable : Bool
  graphDetHit : Binary32
  graphDetSeen : UInt64
  diagNodeEvictions : UInt64
  diagGraphResets : UInt64
  diagPlanBackups : UInt64
  nodeKey : Array UInt64
  nodeGen : Array UInt32
  nodeLru : Array UInt64
  nodeVExp : Array Binary32
  nodeRVar : Array Binary32
  nodeInQ : Array UInt8
  nodeInHead : Array UInt8
  inEdges : Array Or3InEdge
  deriving DecidableEq

structure Or3GraphEdges where
  edgeNext : Array UInt16
  edgeNextGen : Array UInt32
  edgeHasNext : Array UInt8
  edgeDetProb : Array Binary32
  edgeVisits : Array UInt8
  edgeLastStep : Array UInt64
  edgeR0 : Array Binary32
  edgeRVar : Array Binary32
  edgeQ0 : Array Binary32
  edgeRs : Array Binary32
  edgeQs : Array Binary32
  deriving DecidableEq

structure Or3FifoAndPrev where
  stepIdx : UInt64
  fifoQ : Array UInt16
  fifoHead : UInt32
  fifoTail : UInt32
  fifoCount : UInt32
  hasPrevNode : Bool
  prevNode : UInt16
  prevNodeGen : UInt32
  prevActPlan : UInt32
  prevScalBuf : Array Binary32
  deriving DecidableEq

structure Or3State where
  disc : Or3DiscoverState
  nodes : Or3GraphNodes
  edges : Or3GraphEdges
  fifo : Or3FifoAndPrev
  deriving DecidableEq

@[expose] def Or3CtrlChan.WellFormed (stepIdx : UInt64) (c : Or3CtrlChan) : Prop :=
  c.gen ≠ 0 ∧
  (c.staySeen.toNat ≤ stepIdx.toNat - 1 ∨ stepIdx = or2U64Max) ∧
  Nonneg64 c.stayM ∧
  Nonneg64 c.stayS1 ∧
  (c.persistent = true → or3MinEvalSeen ≤ c.staySeen.toNat) ∧
  (c.evalEvt.toNat ≤ stepIdx.toNat - 1 ∨ stepIdx = or2U64Max) ∧
  c.evtL.Finite ∧
  (c.eval1.toNat ≤ stepIdx.toNat - 1 ∨ stepIdx = or2U64Max) ∧
  c.m1.Finite ∧
  Nonneg64 c.s21 ∧
  Nonneg64 c.s11 ∧
  Nonneg64 c.w21 ∧
  c.z1.Finite ∧
  (c.fastCtrl = true → or3MinEvalSeen ≤ c.eval1.toNat) ∧
  (c.inState = true → c.persistent = true ∨ c.fastCtrl = true)

@[expose] def Or3InEdge.WellFormed (nStates actCount : Nat) (ie : Or3InEdge) : Prop :=
  ie.src.toNat < nStates ∧ ie.act.toNat < actCount

structure Or3DiscoverWellFormed (w : Acorn.Wire.WireInterface) (stepIdx : UInt64)
    (d : Or3DiscoverState) : Prop where
  ctrlSize : d.ctrl.size = cMax
  ctrlWf : Or2ArrayAll (Or3CtrlChan.WellFormed stepIdx) d.ctrl
  evtOSize : d.evtO.size = cMax * w.iface.maxActions.word.toNat
  evtONonneg : Or2ArrayAll Nonneg64 d.evtO
  evtESize : d.evtE.size = cMax * w.iface.maxActions.word.toNat
  evtENonneg : Or2ArrayAll Nonneg64 d.evtE
  evtGenSize : d.evtGen.size = cMax * w.iface.maxActions.word.toNat
  prevPolicyPiSize : d.prevPolicyPi.size = w.iface.maxActions.word.toNat
  prevPolicyPiNonneg : Or2ArrayAll Nonneg64 d.prevPolicyPi
  trTagSize : d.trTag.size = trCells
  trGenSize : d.trGen.size = trCells
  trPredSize : d.trPred.size = trCells
  trLruSize : d.trLru.size = trCells
  naTagSize : d.naTag.size = naCells
  naGenSize : d.naGen.size = naCells
  naPredSize : d.naPred.size = naCells
  naLruSize : d.naLru.size = naCells
  ctrlChansLe : d.ctrlChans.size ≤ cMax
  ctrlChansValid : Or2ArrayAll (fun sl : UInt16 => sl.toNat < cMax) d.ctrlChans
  ctrlChansIdle : stepIdx.toNat ≤ or3MinEvalSeen → d.ctrlChans.size = 0
  activeHashIdle : stepIdx.toNat ≤ or3MinEvalSeen → d.activeSetHash = 0
  autChgSize : d.autChg.size = cMax * w.iface.maxActions.word.toNat
  autChgLe : Or2ArrayAll (fun v : UInt16 => v.toNat ≤ autEmaOne.toNat) d.autChg
  autPTriesSize : d.autPTries.size = cMax * w.iface.maxActions.word.toNat
  autQRevSize : d.autQRev.size = cMax * w.iface.maxActions.word.toNat
  autQRevLe : Or2ArrayAll (fun v : UInt16 => v.toNat ≤ autEmaOne.toNat) d.autQRev
  autRTriesSize : d.autRTries.size = cMax * w.iface.maxActions.word.toNat
  autAdmSize : d.autAdm.size = cMax * w.iface.maxActions.word.toNat
  autAdmValid : Or2ArrayAll (fun v : UInt8 => v.toNat ≤ 1) d.autAdm
  autGenSize : d.autGen.size = cMax

structure Or3NodesWellFormed (w : Acorn.Wire.WireInterface) (stepIdx : UInt64)
    (n : Or3GraphNodes) : Prop where
  graphGenNe : n.graphGen ≠ 0
  compositeIdle : stepIdx.toNat ≤ or3MinEvalSeen → n.compositeControllable = false
  graphDetHitNonneg : Nonneg32 n.graphDetHit
  nodeKeySize : n.nodeKey.size = nStatesFor w.iface.maxActions.word.toNat
  nodeGenSize : n.nodeGen.size = nStatesFor w.iface.maxActions.word.toNat
  nodeLruSize : n.nodeLru.size = nStatesFor w.iface.maxActions.word.toNat
  nodeVExpSize : n.nodeVExp.size = nStatesFor w.iface.maxActions.word.toNat
  nodeVExpNonneg : Or2ArrayAll Nonneg32 n.nodeVExp
  nodeRVarSize : n.nodeRVar.size = nStatesFor w.iface.maxActions.word.toNat
  nodeRVarNonneg : Or2ArrayAll Nonneg32 n.nodeRVar
  nodeInQSize : n.nodeInQ.size = nStatesFor w.iface.maxActions.word.toNat
  nodeInQValid : Or2ArrayAll (fun v : UInt8 => v.toNat ≤ 1) n.nodeInQ
  nodeInHeadSize : n.nodeInHead.size = nStatesFor w.iface.maxActions.word.toNat
  nodeInHeadValid : Or2ArrayAll (fun v : UInt8 => v.toNat < inDeg) n.nodeInHead
  inEdgesSize : n.inEdges.size = nStatesFor w.iface.maxActions.word.toNat * inDeg
  inEdgesWf :
    Or2ArrayAll
      (Or3InEdge.WellFormed (nStatesFor w.iface.maxActions.word.toNat)
        w.iface.maxActions.word.toNat)
      n.inEdges

structure Or3EdgesWellFormed (w : Acorn.Wire.WireInterface) (e : Or3GraphEdges) : Prop where
  edgeNextSize : e.edgeNext.size = nEdgesFor w.iface.maxActions.word.toNat
  edgeNextValid :
    Or2ArrayAll (fun u : UInt16 => u.toNat < nStatesFor w.iface.maxActions.word.toNat) e.edgeNext
  edgeNextGenSize : e.edgeNextGen.size = nEdgesFor w.iface.maxActions.word.toNat
  edgeHasNextSize : e.edgeHasNext.size = nEdgesFor w.iface.maxActions.word.toNat
  edgeHasNextValid : Or2ArrayAll (fun v : UInt8 => v.toNat ≤ 2) e.edgeHasNext
  edgeDetProbSize : e.edgeDetProb.size = nEdgesFor w.iface.maxActions.word.toNat
  edgeDetProbNonneg : Or2ArrayAll Nonneg32 e.edgeDetProb
  edgeVisitsSize : e.edgeVisits.size = nEdgesFor w.iface.maxActions.word.toNat
  edgeVisitsValid : Or2ArrayAll (fun v : UInt8 => v.toNat ≤ 2) e.edgeVisits
  edgeLastStepSize : e.edgeLastStep.size = nEdgesFor w.iface.maxActions.word.toNat
  edgeR0Size : e.edgeR0.size = nEdgesFor w.iface.maxActions.word.toNat
  edgeR0Finite : Or2ArrayAll Binary32.Finite e.edgeR0
  edgeRVarSize : e.edgeRVar.size = nEdgesFor w.iface.maxActions.word.toNat
  edgeRVarNonneg : Or2ArrayAll Nonneg32 e.edgeRVar
  edgeQ0Size : e.edgeQ0.size = nEdgesFor w.iface.maxActions.word.toNat
  edgeQ0Finite : Or2ArrayAll Binary32.Finite e.edgeQ0
  edgeRsSize : e.edgeRs.size = nEdgesFor w.iface.maxActions.word.toNat * scalCountFor w
  edgeRsFinite : Or2ArrayAll Binary32.Finite e.edgeRs
  edgeQsSize : e.edgeQs.size = nEdgesFor w.iface.maxActions.word.toNat * scalCountFor w
  edgeQsFinite : Or2ArrayAll Binary32.Finite e.edgeQs

structure Or3FifoWellFormed (w : Acorn.Wire.WireInterface) (f : Or3FifoAndPrev) : Prop where
  fifoQSize : f.fifoQ.size = qCap
  fifoQValid :
    Or2ArrayAll (fun u : UInt16 => u.toNat < nStatesFor w.iface.maxActions.word.toNat) f.fifoQ
  fifoHeadLt : f.fifoHead.toNat < qCap
  fifoTailLt : f.fifoTail.toNat < qCap
  fifoCountLe : f.fifoCount.toNat ≤ qCap
  prevNodeLt : f.prevNode.toNat < nStatesFor w.iface.maxActions.word.toNat
  prevActLt : f.prevActPlan.toNat < w.iface.maxActions.word.toNat
  hasPrevIdle : f.stepIdx.toNat ≤ or3MinEvalSeen → f.hasPrevNode = false
  prevScalSize : f.prevScalBuf.size = scalCountFor w
  prevScalFinite : Or2ArrayAll Binary32.Finite f.prevScalBuf

structure Or3WellFormed (w : Acorn.Wire.WireInterface) (s : Or3State) : Prop where
  discWf : Or3DiscoverWellFormed w s.fifo.stepIdx s.disc
  nodesWf : Or3NodesWellFormed w s.fifo.stepIdx s.nodes
  edgesWf : Or3EdgesWellFormed w s.edges
  fifoWf : Or3FifoWellFormed w s.fifo

theorem nSetsFor_pos (actCount : Nat) : 0 < nSetsFor actCount :=
  allocSetsFor_pos actCount

theorem nSetsFor_eq_1024_of_le64 {actCount : Nat} (h : actCount ≤ 64) :
    nSetsFor actCount = 1024 ∧ nStatesFor actCount = 4096 :=
  allocSetsFor_eq_1024_of_le64 h

theorem nStatesFor_pos (actCount : Nat) : 0 < nStatesFor actCount :=
  allocCapFor_pos actCount

theorem nStatesFor_le_4096 (actCount : Nat) : nStatesFor actCount ≤ 4096 :=
  allocCapFor_le_4096 actCount

theorem nEdgesFor_le {actCount : Nat} (h : actCount ≤ 4096) :
    nEdgesFor actCount ≤ 262144 :=
  allocCapFor_mul_le h

theorem or3CostedBind_val {α β : Type} (x : CostedWith Or3Site α)
    (f : α → CostedWith Or3Site β) :
    (CostedWith.bind x f).val = (f x.val).val := by
  rw [← CostedWith.bind_eq, CostedWith.bind_val]

theorem or3FoldNatRecCosted_val {α : Type} (rem i : Nat) (acc : α)
    (f : α → Nat → CostedWith Or3Site α) :
    (or3FoldNatRecCosted rem i acc f).val =
      foldNatRec rem i acc (fun a k => (f a k).val) := by
  induction rem generalizing i acc with
  | zero =>
    unfold or3FoldNatRecCosted foldNatRec
    exact CostedWith.op_val Or3Site.visit acc
  | succ rem ih =>
    unfold or3FoldNatRecCosted foldNatRec
    rw [CostedWith.charge_val, or3CostedBind_val]
    exact ih (i + 1) (f acc i).val

theorem or3FoldNatCosted_val {α : Type} (n : Nat) (init : α)
    (f : α → Nat → CostedWith Or3Site α) :
    (or3FoldNatCosted n init f).val = foldNat n init (fun a k => (f a k).val) :=
  or3FoldNatRecCosted_val n 0 init f

theorem or3ReplicateArrayCosted_val {α : Type} (n : Nat) (v : α) :
    (or3ReplicateArrayCosted n v).val = Array.replicate n v := by
  unfold or3ReplicateArrayCosted
  rw [or3CostedBind_val, CostedWith.pure_val, CostedWith.replicate_val]
  rfl

theorem setU8_size (arr : Array UInt8) (idx : Nat) (val : UInt8) :
    (setU8 arr idx val).size = arr.size := by
  unfold setU8; split; · exact Array.size_set _
  · rfl

theorem setCtrlChan_size (arr : Array Or3CtrlChan) (idx : Nat) (val : Or3CtrlChan) :
    (setCtrlChan arr idx val).size = arr.size := by
  unfold setCtrlChan; split; · exact Array.size_set _
  · rfl

theorem setInEdge_size (arr : Array Or3InEdge) (idx : Nat) (val : Or3InEdge) :
    (setInEdge arr idx val).size = arr.size := by
  unfold setInEdge; split; · exact Array.size_set _
  · rfl

theorem satIncVisit_le (v : UInt8) : (satIncVisit v).toNat ≤ 2 := by
  unfold satIncVisit
  split
  · rename_i h
    rw [UInt8.lt_iff_toNat_lt] at h
    rw [UInt8.toNat_add, UInt8.toNat_one]
    change v.toNat < 2 at h
    omega
  · decide

theorem satIncU32_le (x : UInt32) : x.toNat ≤ (satIncU32 x).toNat := by
  unfold satIncU32 or2U32Max
  by_cases h : x == 0xffffffff
  · simp only [h, ↓reduceIte]; exact Nat.le_refl _
  · simp only [h, Bool.false_eq_true, ↓reduceIte]
    have hNe : x.toNat ≠ 0xffffffff := fun heq => h (beq_iff_eq.mpr (UInt32.toNat_inj.mp heq))
    have hLt := x.toNat_lt
    rw [UInt32.toNat_add, UInt32.toNat_one]
    omega

theorem satIncU32_ne_zero (x : UInt32) : satIncU32 x ≠ 0 := by
  unfold satIncU32 or2U32Max
  by_cases h : x == 0xffffffff
  · simp only [h, ↓reduceIte]
    have hEq := beq_iff_eq.mp h
    rw [hEq]; decide
  · simp only [h, Bool.false_eq_true, ↓reduceIte]
    intro h0
    have hNe : x.toNat ≠ 0xffffffff := fun heq => h (beq_iff_eq.mpr (UInt32.toNat_inj.mp heq))
    have hLt := x.toNat_lt
    have h0Nat := congrArg UInt32.toNat h0
    rw [UInt32.toNat_add, UInt32.toNat_one] at h0Nat
    change (x.toNat + 1) % 2 ^ 32 = 0 at h0Nat
    omega

theorem or3ProjectTd_finite (x : Binary32) : (x.project or3TdClip).Finite := by
  let iv : Interval32 := ⟨or3TdClip.negate, or3TdClip, by decide, by decide, by decide⟩
  let sym : Symmetric32 := ⟨iv, rfl, by decide⟩
  exact (sym.symmetric_project_contains x).1

theorem or3SelectTie32_eq_selectTie32 (w : Acorn.Wire.WireInterface) (q qMax : Binary32) :
    or3SelectTie32 q qMax = selectTie32 (Acorn.R2A2Cap.Config.forWire w) q qMax := rfl

end Acorn.Or3
