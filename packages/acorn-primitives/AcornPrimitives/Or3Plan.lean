module

public import AcornPrimitives.Or3Discover

public section

namespace Acorn.Or3

open Acorn.R2A2Cap
open Acorn.Or2

structure Or3ResetOut where
  nodes : Or3GraphNodes
  edges : Or3GraphEdges
  fifo : Or3FifoAndPrev

structure Or3NodeAllocOut where
  nodes : Or3GraphNodes
  edges : Or3GraphEdges
  node : UInt16

structure Or3FifoState where
  nodes : Or3GraphNodes
  fifo : Or3FifoAndPrev

structure Or3BackupAcc where
  nodes : Or3GraphNodes
  edges : Or3GraphEdges
  fifo : Or3FifoAndPrev

structure Or3PlannerOut where
  nodes : Or3GraphNodes
  edges : Or3GraphEdges
  fifo : Or3FifoAndPrev
  wasReset : Bool

structure Or3PrePlanOut where
  state : Or3State
  qVals : Array Binary32
  planActive : Bool
  curNode : UInt16

structure NodeWayScan where
  hit : Bool
  hitWay : Nat
  hasEmpty : Bool
  emptyWay : Nat
  lruWay : Nat
  bestLru : UInt64

structure EdgeTransitionOut where
  edgeNext : UInt16
  edgeNextGen : UInt32
  edgeHasNext : UInt8
  edgeDetProb : Binary32
  deriving DecidableEq

structure BackupEdgeOut where
  edges : Or3GraphEdges
  maxDiff : Binary32

structure VBasisAcc where
  bestPos : Binary64
  bestNeg : Binary64

structure QSpanAcc where
  qMin : Binary32
  qMax : Binary32

@[expose, noinline] def or3InitDiscoverCosted (cfg : Or3Config) :
    CostedWith Or3Site Or3DiscoverState :=
  let nEvt := cMax * cfg.actCount
  let actDen := Binary64.ofUInt64 (max 1 cfg.actCount).toUInt64
  let initPi := or2AdmitNonneg64 (or2Div64 PortableTrig.one64 actDen)
  CostedWith.bind (or3ReplicateArrayCosted cMax Or3CtrlChan.empty) fun ctrl =>
    CostedWith.bind (or3ReplicateArrayCosted nEvt PortableTrig.zero64) fun evtO =>
      CostedWith.bind (or3ReplicateArrayCosted nEvt PortableTrig.zero64) fun evtE =>
        CostedWith.bind (or3ReplicateArrayCosted nEvt (0 : UInt32)) fun evtGen =>
          CostedWith.bind (or3ReplicateArrayCosted cfg.actCount initPi) fun pi =>
            CostedWith.bind (or3ReplicateArrayCosted trCells (0 : UInt32)) fun trT =>
              CostedWith.bind (or3ReplicateArrayCosted trCells (0 : UInt32)) fun trG =>
                CostedWith.bind (or3ReplicateArrayCosted trCells (0 : UInt64)) fun trP =>
                  CostedWith.bind (or3ReplicateArrayCosted trCells (0 : UInt64)) fun trL =>
                    CostedWith.bind (or3ReplicateArrayCosted naCells (0 : UInt32)) fun naT =>
                      CostedWith.bind (or3ReplicateArrayCosted naCells (0 : UInt32)) fun naG =>
                        CostedWith.bind (or3ReplicateArrayCosted naCells (0 : UInt64)) fun naP =>
                          CostedWith.bind (or3ReplicateArrayCosted naCells (0 : UInt64)) fun naL =>
                            CostedWith.bind (or3ReplicateArrayCosted nEvt (0 : UInt16)) fun autChg =>
                              CostedWith.bind (or3ReplicateArrayCosted nEvt (0 : UInt16)) fun autPTries =>
                                CostedWith.bind (or3ReplicateArrayCosted nEvt (0 : UInt16)) fun autQRev =>
                                  CostedWith.bind (or3ReplicateArrayCosted nEvt (0 : UInt16)) fun autRTries =>
                                    CostedWith.bind (or3ReplicateArrayCosted nEvt (0 : UInt8)) fun autAdm =>
                                      CostedWith.bind (or3ReplicateArrayCosted cMax (0 : UInt32)) fun autGen =>
                                        CostedWith.op .scalarOp
                                          { ctrl := ctrl
                                            evtO := evtO, evtE := evtE, evtGen := evtGen
                                            prevPolicyPi := pi
                                            trTag := trT, trGen := trG, trPred := trP, trLru := trL
                                            naTag := naT, naGen := naG, naPred := naP, naLru := naL
                                            ctrlChans := #[]
                                            activeSetHash := 0
                                            everOverflowed := false
                                            autChg := autChg
                                            autPTries := autPTries
                                            autQRev := autQRev
                                            autRTries := autRTries
                                            autAdm := autAdm
                                            autGen := autGen }

@[expose, noinline] def or3InitNodesCosted (cfg : Or3Config) :
    CostedWith Or3Site Or3GraphNodes :=
  let ns := cfg.nStates
  CostedWith.bind (or3ReplicateArrayCosted ns (0 : UInt64)) fun nKey =>
    CostedWith.bind (or3ReplicateArrayCosted ns (0 : UInt32)) fun nGen =>
      CostedWith.bind (or3ReplicateArrayCosted ns (0 : UInt64)) fun nLru =>
        CostedWith.bind (or3ReplicateArrayCosted ns Binary32.zero) fun nVExp =>
          CostedWith.bind (or3ReplicateArrayCosted ns Binary32.zero) fun nRVar =>
            CostedWith.bind (or3ReplicateArrayCosted ns (0 : UInt8)) fun nInQ =>
              CostedWith.bind (or3ReplicateArrayCosted ns (0 : UInt8)) fun nInH =>
                CostedWith.bind (or3ReplicateArrayCosted (ns * inDeg) Or3InEdge.empty) fun inE =>
                  CostedWith.op .scalarOp
                    { graphGen := 1
                      confirmedCtrlEvents := 0
                      compositeControllable := false
                      graphDetHit := Binary32.one
                      graphDetSeen := 0
                      diagNodeEvictions := 0
                      diagGraphResets := 0
                      diagPlanBackups := 0
                      nodeKey := nKey, nodeGen := nGen, nodeLru := nLru
                      nodeVExp := nVExp, nodeRVar := nRVar
                      nodeInQ := nInQ, nodeInHead := nInH, inEdges := inE }

@[expose, noinline] def or3InitEdgesCosted (cfg : Or3Config) :
    CostedWith Or3Site Or3GraphEdges :=
  let ne := cfg.nStates * cfg.actCount
  let nes := ne * cfg.scalCount
  CostedWith.bind (or3ReplicateArrayCosted ne (0 : UInt16)) fun eNxt =>
    CostedWith.bind (or3ReplicateArrayCosted ne (0 : UInt32)) fun eNGen =>
      CostedWith.bind (or3ReplicateArrayCosted ne (0 : UInt8)) fun eHas =>
        CostedWith.bind (or3ReplicateArrayCosted ne Binary32.zero) fun eDet =>
          CostedWith.bind (or3ReplicateArrayCosted ne (0 : UInt8)) fun eVis =>
            CostedWith.bind (or3ReplicateArrayCosted ne (0 : UInt64)) fun eLst =>
              CostedWith.bind (or3ReplicateArrayCosted ne Binary32.zero) fun eR0 =>
                CostedWith.bind (or3ReplicateArrayCosted ne Binary32.zero) fun eRV =>
                  CostedWith.bind (or3ReplicateArrayCosted ne Binary32.zero) fun eQ0 =>
                    CostedWith.bind (or3ReplicateArrayCosted nes Binary32.zero) fun eRs =>
                      CostedWith.bind (or3ReplicateArrayCosted nes Binary32.zero) fun eQs =>
                        CostedWith.op .scalarOp
                          { edgeNext := eNxt, edgeNextGen := eNGen, edgeHasNext := eHas
                            edgeDetProb := eDet, edgeVisits := eVis, edgeLastStep := eLst
                            edgeR0 := eR0, edgeRVar := eRV, edgeQ0 := eQ0
                            edgeRs := eRs, edgeQs := eQs }

@[expose, noinline] def or3InitFifoCosted (cfg : Or3Config) :
    CostedWith Or3Site Or3FifoAndPrev :=
  CostedWith.bind (or3ReplicateArrayCosted qCap (0 : UInt16)) fun fq =>
    CostedWith.bind (or3ReplicateArrayCosted cfg.scalCount Binary32.zero) fun pScal =>
      CostedWith.op .scalarOp
        { stepIdx := 0
          fifoQ := fq
          fifoHead := 0
          fifoTail := 0
          fifoCount := 0
          hasPrevNode := false
          prevNode := 0
          prevNodeGen := 0
          prevActPlan := 0
          prevScalBuf := pScal }

@[expose, noinline] def or3InitCosted (cfg : Or3Config) : CostedWith Or3Site Or3State :=
  CostedWith.bind (or3InitDiscoverCosted cfg) fun disc =>
    CostedWith.bind (or3InitNodesCosted cfg) fun nodes =>
      CostedWith.bind (or3InitEdgesCosted cfg) fun edges =>
        CostedWith.bind (or3InitFifoCosted cfg) fun fifo =>
          CostedWith.op .scalarOp
            { disc := disc, nodes := nodes, edges := edges, fifo := fifo }

@[expose, noinline] def or3Init (w : Acorn.Wire.WireInterface) : Or3State :=
  (or3InitCosted (Or3Config.forWire w)).val

structure ResetScanAcc where
  maxG : UInt32
  nodeInQ : Array UInt8

@[expose, noinline] def resetGraphCosted (cfg : Or3Config) (nodes : Or3GraphNodes)
    (edges : Or3GraphEdges) (fifo : Or3FifoAndPrev) : CostedWith Or3Site Or3ResetOut :=
  let ns := cfg.nStates
  let { graphGen, confirmedCtrlEvents := _, compositeControllable := _,
        graphDetHit := _, graphDetSeen := _, diagNodeEvictions := _,
        diagGraphResets, diagPlanBackups,
        nodeKey, nodeGen, nodeLru, nodeVExp, nodeRVar, nodeInQ, nodeInHead, inEdges } := nodes
  let { stepIdx, fifoQ, fifoHead := _, fifoTail := _, fifoCount := _,
        hasPrevNode := _, prevNode, prevNodeGen, prevActPlan, prevScalBuf } := fifo
  CostedWith.bind
    (or3FoldNatCosted ns (ResetScanAcc.mk graphGen nodeInQ) fun acc i =>
      let g := getU32 nodeGen i
      let maxG' := if acc.maxG < g then g else acc.maxG
      CostedWith.op .graphReset { maxG := maxG', nodeInQ := setU8 acc.nodeInQ i 0 })
    fun scan =>
      let fifo' : Or3FifoAndPrev :=
        { stepIdx := stepIdx, fifoQ := fifoQ
          fifoHead := 0, fifoTail := 0, fifoCount := 0
          hasPrevNode := false, prevNode := prevNode, prevNodeGen := prevNodeGen
          prevActPlan := prevActPlan, prevScalBuf := prevScalBuf }
      CostedWith.ite (scan.maxG == or2U32Max)
        (fun _ =>
          let ne := ns * cfg.actCount
          CostedWith.bind (or3ReplicateArrayCosted ns (0 : UInt32)) fun nGen0 =>
            CostedWith.bind (or3ReplicateArrayCosted (ns * inDeg) Or3InEdge.empty) fun inE0 =>
              CostedWith.bind (or3ReplicateArrayCosted ne (0 : UInt32)) fun eNGen0 =>
                CostedWith.bind (or3ReplicateArrayCosted ne (0 : UInt8)) fun eHas0 =>
                  CostedWith.op .graphReset
                    { nodes :=
                        { graphGen := 1
                          confirmedCtrlEvents := 0
                          compositeControllable := false
                          graphDetHit := Binary32.one
                          graphDetSeen := 0
                          diagNodeEvictions := 0
                          diagGraphResets := satIncU64 diagGraphResets
                          diagPlanBackups := diagPlanBackups
                          nodeKey := nodeKey, nodeGen := nGen0, nodeLru := nodeLru
                          nodeVExp := nodeVExp, nodeRVar := nodeRVar
                          nodeInQ := scan.nodeInQ, nodeInHead := nodeInHead, inEdges := inE0 }
                      edges := { edges with edgeNextGen := eNGen0, edgeHasNext := eHas0 }
                      fifo := fifo' })
        (fun _ =>
          CostedWith.op .graphReset
            { nodes :=
                { graphGen := scan.maxG + 1
                  confirmedCtrlEvents := 0
                  compositeControllable := false
                  graphDetHit := Binary32.one
                  graphDetSeen := 0
                  diagNodeEvictions := 0
                  diagGraphResets := satIncU64 diagGraphResets
                  diagPlanBackups := diagPlanBackups
                  nodeKey := nodeKey, nodeGen := nodeGen, nodeLru := nodeLru
                  nodeVExp := nodeVExp, nodeRVar := nodeRVar
                  nodeInQ := scan.nodeInQ, nodeInHead := nodeInHead, inEdges := inEdges }
              edges := edges
              fifo := fifo' })

@[expose, noinline] def scanNodeWays (nodes : Or3GraphNodes) (baseIdx : Nat)
    (keyHash : UInt64) : NodeWayScan :=
  let step (acc : NodeWayScan) (w : Nat) : NodeWayScan :=
    if acc.hit then acc
    else
      let idx := baseIdx + w
      if nodes.graphGen ≤ getU32 nodes.nodeGen idx then
        if getU64 nodes.nodeKey idx == keyHash then
          { acc with hit := true, hitWay := w }
        else
          let lu := getU64 nodes.nodeLru idx
          if lu < acc.bestLru then { acc with lruWay := w, bestLru := lu } else acc
      else if !acc.hasEmpty then
        { acc with hasEmpty := true, emptyWay := w }
      else acc
  let s0 : NodeWayScan := ⟨false, 0, false, 0, 0, or2U64Max⟩
  step (step (step (step s0 0) 1) 2) 3

@[expose, noinline] def clearNodeInEdgesCosted (inEdges : Array Or3InEdge) (chosen : Nat) :
    CostedWith Or3Site (Array Or3InEdge) :=
  let inBase := chosen * inDeg
  or3FoldNatCosted inDeg inEdges fun cur k =>
    CostedWith.op .nodeAlloc (setInEdge cur (inBase + k) Or3InEdge.empty)

@[expose, noinline] def clearEdgeScalarsCosted (edgeRs edgeQs : Array Binary32)
    (sOff scalCount : Nat) : CostedWith Or3Site (Array Binary32 × Array Binary32) :=
  or3FoldNatCosted scalCount (edgeRs, edgeQs) fun (rs, qs) j =>
    CostedWith.op .nodeAlloc (setB32 rs (sOff + j) .zero, setB32 qs (sOff + j) .zero)

@[expose, noinline] def clearNodeOutEdgesCosted (cfg : Or3Config) (edges : Or3GraphEdges)
    (chosen : Nat) : CostedWith Or3Site Or3GraphEdges :=
  let eBase := chosen * cfg.actCount
  or3FoldNatCosted cfg.actCount edges fun cur a =>
    let { edgeNext, edgeNextGen, edgeHasNext, edgeDetProb, edgeVisits, edgeLastStep,
          edgeR0, edgeRVar, edgeQ0, edgeRs, edgeQs } := cur
    let ei := eBase + a
    CostedWith.bind (clearEdgeScalarsCosted edgeRs edgeQs (ei * cfg.scalCount) cfg.scalCount)
      fun (rs', qs') =>
        CostedWith.op .nodeAlloc
          { edgeNext := setU16 edgeNext ei 0
            edgeNextGen := setU32 edgeNextGen ei 0
            edgeHasNext := setU8 edgeHasNext ei 0
            edgeDetProb := setB32 edgeDetProb ei .zero
            edgeVisits := setU8 edgeVisits ei 0
            edgeLastStep := setU64 edgeLastStep ei 0
            edgeR0 := setB32 edgeR0 ei .zero
            edgeRVar := setB32 edgeRVar ei .zero
            edgeQ0 := setB32 edgeQ0 ei .zero
            edgeRs := rs', edgeQs := qs' }

@[expose, noinline] def findOrAllocNodeCosted (cfg : Or3Config) (nodes : Or3GraphNodes)
    (edges : Or3GraphEdges) (stepIdx keyHash : UInt64) : CostedWith Or3Site Or3NodeAllocOut :=
  let sets := max 1 cfg.nSets
  let setIdx := (keyHash &&& (sets - 1).toUInt64).toNat % sets
  let baseIdx := setIdx * nWays
  let scan := scanNodeWays nodes baseIdx keyHash
  let { graphGen, confirmedCtrlEvents, compositeControllable, graphDetHit, graphDetSeen,
        diagNodeEvictions, diagGraphResets, diagPlanBackups,
        nodeKey, nodeGen, nodeLru, nodeVExp, nodeRVar, nodeInQ, nodeInHead, inEdges } := nodes
  CostedWith.ite scan.hit
    (fun _ =>
      let idx := baseIdx + scan.hitWay
      CostedWith.op .nodeAlloc
        { nodes :=
            { graphGen := graphGen, confirmedCtrlEvents := confirmedCtrlEvents,
              compositeControllable := compositeControllable, graphDetHit := graphDetHit,
              graphDetSeen := graphDetSeen, diagNodeEvictions := diagNodeEvictions,
              diagGraphResets := diagGraphResets, diagPlanBackups := diagPlanBackups,
              nodeKey := nodeKey, nodeGen := nodeGen, nodeLru := setU64 nodeLru idx stepIdx,
              nodeVExp := nodeVExp, nodeRVar := nodeRVar, nodeInQ := nodeInQ,
              nodeInHead := nodeInHead, inEdges := inEdges }
          edges := edges
          node := idx.toUInt16 })
    (fun _ =>
      let chosen := baseIdx + (if scan.hasEmpty then scan.emptyWay else scan.lruWay)
      let evict' := if scan.hasEmpty then diagNodeEvictions else satIncU64 diagNodeEvictions
      let bumped := satIncU32 (getU32 nodeGen chosen)
      let nextG := if graphGen ≤ bumped then bumped else graphGen
      CostedWith.bind (clearNodeInEdgesCosted inEdges chosen) fun inE' =>
        CostedWith.bind (clearNodeOutEdgesCosted cfg edges chosen) fun edges' =>
          CostedWith.op .nodeAlloc
            { nodes :=
                { graphGen := graphGen, confirmedCtrlEvents := confirmedCtrlEvents,
                  compositeControllable := compositeControllable, graphDetHit := graphDetHit,
                  graphDetSeen := graphDetSeen, diagNodeEvictions := evict',
                  diagGraphResets := diagGraphResets, diagPlanBackups := diagPlanBackups,
                  nodeKey := setU64 nodeKey chosen keyHash
                  nodeGen := setU32 nodeGen chosen nextG
                  nodeLru := setU64 nodeLru chosen stepIdx
                  nodeVExp := setB32 nodeVExp chosen Binary32.one
                  nodeRVar := setB32 nodeRVar chosen .zero
                  nodeInQ := setU8 nodeInQ chosen 0
                  nodeInHead := setU8 nodeInHead chosen 0
                  inEdges := inE' }
              edges := edges'
              node := chosen.toUInt16 })

@[expose, noinline] def recordInEdgeCosted (cfg : Or3Config) (nodes : Or3GraphNodes)
    (dst src : UInt16) (srcGen : UInt32) (act : UInt16) : CostedWith Or3Site Or3GraphNodes :=
  let invalid := dst == src || decide (cfg.nStates ≤ dst.toNat) ||
    decide (cfg.nStates ≤ src.toNat) || decide (cfg.actCount ≤ act.toNat)
  CostedWith.ite invalid
    (fun _ => CostedWith.op .edgeUpdate nodes)
    (fun _ =>
      let base := dst.toNat * inDeg
      CostedWith.bind
        (or3FoldNatCosted inDeg false fun found k =>
          let ie := getInEdge nodes.inEdges (base + k)
          let hit := ie.src == src && ie.srcGen == srcGen && ie.act == act
          CostedWith.op .edgeUpdate (found || hit))
        fun existsAlready =>
          CostedWith.ite existsAlready
            (fun _ => CostedWith.op .edgeUpdate nodes)
            (fun _ =>
              let { graphGen, confirmedCtrlEvents, compositeControllable, graphDetHit,
                    graphDetSeen, diagNodeEvictions, diagGraphResets, diagPlanBackups,
                    nodeKey, nodeGen, nodeLru, nodeVExp, nodeRVar,
                    nodeInQ, nodeInHead, inEdges } := nodes
              let pos := (getU8 nodeInHead dst.toNat).toNat % inDeg
              let nextPos := ((pos + 1) % inDeg).toUInt8
              CostedWith.op .edgeUpdate
                { graphGen := graphGen, confirmedCtrlEvents := confirmedCtrlEvents,
                  compositeControllable := compositeControllable, graphDetHit := graphDetHit,
                  graphDetSeen := graphDetSeen, diagNodeEvictions := diagNodeEvictions,
                  diagGraphResets := diagGraphResets, diagPlanBackups := diagPlanBackups,
                  nodeKey := nodeKey, nodeGen := nodeGen, nodeLru := nodeLru,
                  nodeVExp := nodeVExp, nodeRVar := nodeRVar, nodeInQ := nodeInQ,
                  nodeInHead := setU8 nodeInHead dst.toNat nextPos
                  inEdges := setInEdge inEdges (base + pos) ⟨src, act, srcGen⟩ }))

@[expose, noinline] def pushFifoCosted (cfg : Or3Config) (nodes : Or3GraphNodes)
    (fifo : Or3FifoAndPrev) (u : UInt16) : CostedWith Or3Site Or3FifoState :=
  let skip := decide (cfg.nStates ≤ u.toNat) || getU8 nodes.nodeInQ u.toNat != 0 ||
    decide (qCap ≤ fifo.fifoCount.toNat)
  if skip then
    CostedWith.op .backup ⟨nodes, fifo⟩
  else
    let { stepIdx, fifoQ, fifoHead, fifoTail, fifoCount,
          hasPrevNode, prevNode, prevNodeGen, prevActPlan, prevScalBuf } := fifo
    let tailIdx := fifoTail.toNat % qCap
    let nextTail := ((tailIdx + 1) % qCap).toUInt32
    CostedWith.op .backup
      { nodes := { nodes with nodeInQ := setU8 nodes.nodeInQ u.toNat 1 }
        fifo :=
          { stepIdx := stepIdx
            fifoQ := setU16 fifoQ tailIdx u
            fifoHead := fifoHead
            fifoTail := nextTail
            fifoCount := fifoCount + 1
            hasPrevNode := hasPrevNode, prevNode := prevNode, prevNodeGen := prevNodeGen,
            prevActPlan := prevActPlan, prevScalBuf := prevScalBuf } }

@[expose, noinline] def rewardReliability (rVar : Binary32) : Binary64 :=
  let denom := or2Add64 PortableTrig.one64 (or2Mul64 or3Four64 (or2Widen (or2AdmitNonneg32 rVar)))
  or2Div64 PortableTrig.one64 denom

@[expose, noinline] def evalEdgeQCosted (scalCount : Nat) (edges : Or3GraphEdges)
    (ei : Nat) (sc : Array Binary32) : CostedWith Or3Site Binary32 :=
  let q0 := or2Widen (getB32 edges.edgeQ0 ei)
  let sOff := ei * scalCount
  CostedWith.bind
    (or3FoldNatCosted scalCount q0 fun q64 j =>
      let sj := getB32 sc j
      let qsj := getB32 edges.edgeQs (sOff + j)
      let next :=
        if sj != .zero && qsj != .zero then
          or2Add64 q64 (or2Mul64 (or2Widen qsj) (or2Widen sj))
        else q64
      CostedWith.op .backup next)
    fun qTot =>
      CostedWith.op .backup ((or2Admit32 (or2Narrow qTot)).project or3WeightBound)

@[expose, noinline] def evalNodeV0Costed (actCount : Nat) (edges : Or3GraphEdges)
    (u : UInt16) : CostedWith Or3Site Binary32 :=
  let eBase := u.toNat * actCount
  let first := getB32 edges.edgeQ0 eBase
  or3FoldNatCosted (actCount - 1) first fun best k =>
    let q := getB32 edges.edgeQ0 (eBase + 1 + k)
    CostedWith.op .backup (if best.less q then q else best)

@[expose, noinline] def evalNodeVBasisFieldsCosted (actCount scalCount : Nat)
    (edgeQ0 edgeQs : Array Binary32) (u : UInt16) (j : Nat) : CostedWith Or3Site VBasisAcc :=
  let eBase := u.toNat * actCount
  let q00 := or2Widen (getB32 edgeQ0 eBase)
  let qs0 := or2Widen (getB32 edgeQs (eBase * scalCount + j))
  let init : VBasisAcc := ⟨or2Add64 q00 qs0, or2Sub64 q00 qs0⟩
  or3FoldNatCosted (actCount - 1) init fun acc k =>
    let ei := eBase + 1 + k
    let q0 := or2Widen (getB32 edgeQ0 ei)
    let qsj := or2Widen (getB32 edgeQs (ei * scalCount + j))
    let qp := or2Add64 q0 qsj
    let qn := or2Sub64 q0 qsj
    CostedWith.op .backup
      { bestPos := if acc.bestPos.less qp then qp else acc.bestPos
        bestNeg := if acc.bestNeg.less qn then qn else acc.bestNeg }

@[expose, noinline] def evalNodeVBasisCosted (actCount scalCount : Nat) (edges : Or3GraphEdges)
    (u : UInt16) (j : Nat) : CostedWith Or3Site VBasisAcc :=
  evalNodeVBasisFieldsCosted actCount scalCount edges.edgeQ0 edges.edgeQs u j

@[expose, noinline] def evalEdgeNov (visits : UInt8) (stepIdx lastStep : UInt64) : Binary32 :=
  if visits == 0 then Binary32.one
  else
    let age := if lastStep ≤ stepIdx then stepIdx - lastStep else 0
    if age == 0 then Binary32.zero
    else
      let a64 := Binary64.ofUInt64 age
      let d64 := or2Add64 a64 or3TStale64
      or2AdmitNonneg32 (or2Narrow (or2Div64 a64 d64))

@[expose, noinline] def evalEdgeExp (cfg : Or3Config) (nodes : Or3GraphNodes)
    (edges : Or3GraphEdges) (stepIdx : UInt64) (u : UInt16) (a : Nat) : Binary32 :=
  if decide (cfg.nStates ≤ u.toNat) || decide (cfg.actCount ≤ a) then Binary32.zero
  else
    let ei := u.toNat * cfg.actCount + a
    let nov := evalEdgeNov (getU8 edges.edgeVisits ei) stepIdx (getU64 edges.edgeLastStep ei)
    let cont :=
      if getU8 edges.edgeHasNext ei != 0 && !(getB32 edges.edgeDetProb ei).less or3DetThresh then
        let nxt := getU16 edges.edgeNext ei
        let nxtG := getU32 nodes.nodeGen nxt.toNat
        if nxt != u && nxtG == getU32 edges.edgeNextGen ei && nodes.graphGen ≤ nxtG then
          or2AdmitNonneg32 (or2Mul32 or3Gamma (getB32 nodes.nodeVExp nxt.toNat))
        else Binary32.zero
      else Binary32.zero
    if nov.less cont then cont else nov

@[expose, noinline] def recomputeNodeVExpCosted (cfg : Or3Config) (nodes : Or3GraphNodes)
    (edges : Or3GraphEdges) (stepIdx : UInt64) (u : UInt16) : CostedWith Or3Site Binary32 :=
  or3FoldNatCosted cfg.actCount Binary32.zero fun best a =>
    let e := evalEdgeExp cfg nodes edges stepIdx u a
    CostedWith.op .backup (if best.less e then e else best)

structure BackupScalAcc where
  edgeQs : Array Binary32
  maxDiff : Binary32

@[expose, noinline] def backupEdgeScalarsCosted (cfg : Or3Config) (edges : Or3GraphEdges)
    (ei : Nat) (rel gam64 : Binary64) (hasValidNext : Bool) (nxt : UInt16)
    (edgeQs : Array Binary32) (initDiff : Binary32) : CostedWith Or3Site BackupScalAcc :=
  let sOff := ei * cfg.scalCount
  or3FoldNatCosted cfg.scalCount (BackupScalAcc.mk edgeQs initDiff) fun acc j =>
    let { edgeQs := qs, maxDiff := md } := acc
    let rsEff := or2Mul64 (or2Widen (getB32 edges.edgeRs (sOff + j))) rel
    CostedWith.bind
      (CostedWith.ite hasValidNext
        (fun _ =>
          CostedWith.bind (evalNodeVBasisCosted cfg.actCount cfg.scalCount edges nxt j) fun vb =>
            CostedWith.op .backup (or2Mul64 PortableTrig.half64 (or2Sub64 vb.bestPos vb.bestNeg)))
        (fun _ => CostedWith.op .backup PortableTrig.zero64))
      fun slopeNext =>
        let newQs :=
          (or2Admit32 (or2Narrow (or2Add64 rsEff (or2Mul64 gam64 slopeNext)))).project or3WeightBound
        let dj := abs32 (or2Admit32 (or2Sub32 newQs (getB32 qs (sOff + j))))
        let md' := if md.less dj then dj else md
        CostedWith.op .backup { edgeQs := setB32 qs (sOff + j) newQs, maxDiff := md' }

@[expose, noinline] def backupEdgeScalarsFieldsCosted (cfg : Or3Config)
    (edgeQ0 edgeRs : Array Binary32)
    (ei : Nat) (rel gam64 : Binary64) (hasValidNext : Bool) (nxt : UInt16)
    (edgeQs : Array Binary32) (initDiff : Binary32) : CostedWith Or3Site BackupScalAcc :=
  let sOff := ei * cfg.scalCount
  or3FoldNatCosted cfg.scalCount (BackupScalAcc.mk edgeQs initDiff) fun acc j =>
    let { edgeQs := qs, maxDiff := md } := acc
    let rsEff := or2Mul64 (or2Widen (getB32 edgeRs (sOff + j))) rel
    CostedWith.bind
      (CostedWith.ite hasValidNext
        (fun _ =>
          CostedWith.bind (evalNodeVBasisFieldsCosted cfg.actCount cfg.scalCount edgeQ0 qs nxt j) fun vb =>
            CostedWith.op .backup (or2Mul64 PortableTrig.half64 (or2Sub64 vb.bestPos vb.bestNeg)))
        (fun _ => CostedWith.op .backup PortableTrig.zero64))
      fun slopeNext =>
        let newQs :=
          (or2Admit32 (or2Narrow (or2Add64 rsEff (or2Mul64 gam64 slopeNext)))).project or3WeightBound
        let dj := abs32 (or2Admit32 (or2Sub32 newQs (getB32 qs (sOff + j))))
        let md' := if md.less dj then dj else md
        CostedWith.op .backup { edgeQs := setB32 qs (sOff + j) newQs, maxDiff := md' }

@[expose, noinline] def backupEdgeCosted (cfg : Or3Config) (nodes : Or3GraphNodes)
    (edges : Or3GraphEdges) (u : UInt16) (a : Nat) : CostedWith Or3Site BackupEdgeOut :=
  CostedWith.ite (decide (cfg.nStates ≤ u.toNat) || decide (cfg.actCount ≤ a))
    (fun _ => CostedWith.op .backup ⟨edges, Binary32.zero⟩)
    (fun _ =>
      let ei := u.toNat * cfg.actCount + a
      let rel := rewardReliability (getB32 edges.edgeRVar ei)
      let r0Eff := or2Mul64 (or2Widen (getB32 edges.edgeR0 ei)) rel
      let gam64 := or2Widen or3Gamma
      let cand := getU16 edges.edgeNext ei
      let candG := getU32 nodes.nodeGen cand.toNat
      let hasValidNext :=
        getU8 edges.edgeHasNext ei != 0 &&
        !(getB32 edges.edgeDetProb ei).less or3DetThresh &&
        cand != u && candG == getU32 edges.edgeNextGen ei &&
        decide (nodes.graphGen ≤ candG)
      CostedWith.bind
        (CostedWith.ite hasValidNext
          (fun _ =>
            CostedWith.bind (evalNodeV0Costed cfg.actCount edges cand) fun v0 =>
              CostedWith.op .backup (or2Widen v0))
          (fun _ => CostedWith.op .backup PortableTrig.zero64))
        fun v0Next =>
          let newQ0 :=
            (or2Admit32 (or2Narrow (or2Add64 r0Eff (or2Mul64 gam64 v0Next)))).project or3WeightBound
          let dQ0 := abs32 (or2Admit32 (or2Sub32 newQ0 (getB32 edges.edgeQ0 ei)))
          let edgeNext := edges.edgeNext
          let edgeNextGen := edges.edgeNextGen
          let edgeHasNext := edges.edgeHasNext
          let edgeDetProb := edges.edgeDetProb
          let edgeVisits := edges.edgeVisits
          let edgeLastStep := edges.edgeLastStep
          let edgeR0 := edges.edgeR0
          let edgeRVar := edges.edgeRVar
          let edgeQ0 := edges.edgeQ0
          let edgeRs := edges.edgeRs
          let edgeQs := edges.edgeQs
          CostedWith.bind
            (backupEdgeScalarsFieldsCosted cfg edgeQ0 edgeRs ei rel gam64 hasValidNext cand edgeQs dQ0)
            fun scOut =>
              CostedWith.op .backup
                { edges :=
                    { edgeNext := edgeNext, edgeNextGen := edgeNextGen, edgeHasNext := edgeHasNext,
                      edgeDetProb := edgeDetProb, edgeVisits := edgeVisits, edgeLastStep := edgeLastStep,
                      edgeR0 := edgeR0, edgeRVar := edgeRVar, edgeQ0 := setB32 edgeQ0 ei newQ0,
                      edgeRs := edgeRs, edgeQs := scOut.edgeQs }
                  maxDiff := scOut.maxDiff })

@[expose, noinline] def backupOneInEdgeCosted (cfg : Or3Config) (v : UInt16)
    (vGen : UInt32) (acc : Or3BackupAcc) (i : Nat) : CostedWith Or3Site Or3BackupAcc :=
  let ie := getInEdge acc.nodes.inEdges (v.toNat * inDeg + i)
  let u := ie.src
  let uei := u.toNat * cfg.actCount + ie.act.toNat
  let valid :=
    ie.srcGen != 0 && decide (acc.nodes.graphGen ≤ ie.srcGen) &&
    u != v && decide (u.toNat < cfg.nStates) &&
    getU32 acc.nodes.nodeGen u.toNat == ie.srcGen &&
    decide (ie.act.toNat < cfg.actCount) &&
    getU8 acc.edges.edgeHasNext uei != 0 &&
    getU16 acc.edges.edgeNext uei == v &&
    getU32 acc.edges.edgeNextGen uei == vGen
  CostedWith.ite (!valid)
    (fun _ => CostedWith.op .backup acc)
    (fun _ =>
      let { nodes, edges, fifo } := acc
      CostedWith.bind (backupEdgeCosted cfg nodes edges u ie.act.toNat) fun bOut =>
        CostedWith.bind (recomputeNodeVExpCosted cfg nodes bOut.edges fifo.stepIdx u) fun uNewE =>
          let uOldE := getB32 nodes.nodeVExp u.toNat
          let nodes1 := { nodes with nodeVExp := setB32 nodes.nodeVExp u.toNat uNewE }
          let duE := abs32 (or2Admit32 (or2Sub32 uNewE uOldE))
          CostedWith.ite (or3TieWindow.less bOut.maxDiff || or3TieWindow.less duE)
            (fun _ =>
              CostedWith.bind (pushFifoCosted cfg nodes1 fifo u) fun pushed =>
                CostedWith.op .backup ⟨pushed.nodes, bOut.edges, pushed.fifo⟩)
            (fun _ => CostedWith.op .backup ⟨nodes1, bOut.edges, fifo⟩))

@[expose, noinline] def runFifoBackupsCosted (cfg : Or3Config) (nodes : Or3GraphNodes)
    (edges : Or3GraphEdges) (fifo : Or3FifoAndPrev) : CostedWith Or3Site Or3BackupAcc :=
  or3FoldNatCosted kPlan (Or3BackupAcc.mk nodes edges fifo) fun acc _ =>
    CostedWith.ite (acc.fifo.fifoCount == 0)
      (fun _ => CostedWith.op .backup acc)
      (fun _ =>
        let { nodes := nd, edges := ed, fifo := ff } := acc
        let headIdx := ff.fifoHead.toNat % qCap
        let v := getU16 ff.fifoQ headIdx
        let nextHead := ((headIdx + 1) % qCap).toUInt32
        let ff1 : Or3FifoAndPrev :=
          { ff with fifoHead := nextHead, fifoCount := ff.fifoCount - 1 }
        let nd1 : Or3GraphNodes := { nd with nodeInQ := setU8 nd.nodeInQ v.toNat 0 }
        let vGen := getU32 nd1.nodeGen v.toNat
        CostedWith.ite (decide (cfg.nStates ≤ v.toNat) || decide (vGen < nd1.graphGen))
          (fun _ => CostedWith.op .backup ⟨nd1, ed, ff1⟩)
          (fun _ =>
            let nd2 := { nd1 with diagPlanBackups := satIncU64 nd1.diagPlanBackups }
            or3FoldNatCosted inDeg (Or3BackupAcc.mk nd2 ed ff1) fun innerAcc i =>
              backupOneInEdgeCosted cfg v vGen innerAcc i))

@[expose, noinline] def stepEdgeTransition (curNode : UInt16) (curNodeGen : UInt32)
    (oldNext : UInt16) (oldNextGen : UInt32) (oldHasNext : UInt8) (oldDetProb : Binary32) :
    EdgeTransitionOut :=
  let detRate64 := or2Widen or3EtaLin
  let omDet64 := or2Sub64 PortableTrig.one64 detRate64
  if oldHasNext == 0 then
    { edgeNext := curNode, edgeNextGen := curNodeGen, edgeHasNext := 1, edgeDetProb := Binary32.one }
  else if oldNext == curNode && oldNextGen == curNodeGen then
    let upd := or2Add64 (or2Mul64 omDet64 (or2Widen oldDetProb)) detRate64
    { edgeNext := oldNext, edgeNextGen := oldNextGen, edgeHasNext := 2,
      edgeDetProb := or2AdmitNonneg32 (or2Narrow upd) }
  else
    let decayed := or2AdmitNonneg32 (or2Narrow (or2Mul64 omDet64 (or2Widen oldDetProb)))
    if decayed.less or3DetThresh then
      { edgeNext := curNode, edgeNextGen := curNodeGen, edgeHasNext := 1, edgeDetProb := or3EtaLin }
    else
      { edgeNext := oldNext, edgeNextGen := oldNextGen, edgeHasNext := oldHasNext,
        edgeDetProb := decayed }

@[expose, noinline] def checkCompositeCtrlCosted (cfg : Or3Config) (nodes : Or3GraphNodes)
    (edges : Or3GraphEdges) (prevNode curNode : UInt16) (pa : Nat) :
    CostedWith Or3Site Or3GraphNodes :=
  let ei := prevNode.toNat * cfg.actCount + pa
  let curG := getU32 nodes.nodeGen curNode.toNat
  let matchedNonSelf :=
    decide (prevNode.toNat < cfg.nStates) && decide (curNode.toNat < cfg.nStates) &&
    decide (pa < cfg.actCount) &&
    curNode != prevNode && getU8 edges.edgeHasNext ei != 0 &&
    getU16 edges.edgeNext ei == curNode && getU32 edges.edgeNextGen ei == curG
  CostedWith.ite (!matchedNonSelf)
    (fun _ => CostedWith.op .edgeUpdate nodes)
    (fun _ =>
      let pBase := prevNode.toNat * cfg.actCount
      CostedWith.bind
        (or3FoldNatCosted cfg.actCount false fun found oa =>
          let oei := pBase + oa
          let diff :=
            oa != pa && getU8 edges.edgeHasNext oei != 0 &&
            (getU16 edges.edgeNext oei != curNode || getU32 edges.edgeNextGen oei != curG)
          CostedWith.op .edgeUpdate (found || diff))
        fun hasDistinct =>
          if hasDistinct then
            let cnt' := satIncU64 nodes.confirmedCtrlEvents
            let comp' := nodes.compositeControllable || decide (confirmedCtrlThreshold ≤ cnt'.toNat)
            CostedWith.op .edgeUpdate
              { nodes with confirmedCtrlEvents := cnt', compositeControllable := comp' }
          else CostedWith.op .edgeUpdate nodes)

structure PlannerRewAcc where
  sNorm64 : Binary64
  rsDot : Binary64

@[expose, noinline] def computePlannerRewStatsCosted (scalCount sOff : Nat)
    (edgeRs prevScal : Array Binary32) : CostedWith Or3Site PlannerRewAcc :=
  or3FoldNatCosted scalCount (PlannerRewAcc.mk PortableTrig.one64 PortableTrig.zero64) fun acc j =>
    let sj := getB32 prevScal j
    let rsj := getB32 edgeRs (sOff + j)
    let sNorm' :=
      if sj == .zero then acc.sNorm64
      else
        let sj64 := or2Widen sj
        or2Add64 acc.sNorm64 (or2Mul64 sj64 sj64)
    let rsDot' :=
      if sj != .zero && rsj != .zero then
        or2Add64 acc.rsDot (or2Mul64 (or2Widen rsj) (or2Widen sj))
      else acc.rsDot
    CostedWith.op .edgeUpdate ⟨sNorm', rsDot'⟩

@[expose, noinline] def updateEdgeRsCosted (scalCount sOff : Nat)
    (edgeRs prevScal : Array Binary32) (stepRs : Binary64) :
    CostedWith Or3Site (Array Binary32) :=
  or3FoldNatCosted scalCount edgeRs fun cur j =>
    let sj := getB32 prevScal j
    let next :=
      if sj == .zero then cur
      else
        let upd := or2Add64 (or2Widen (getB32 cur (sOff + j))) (or2Mul64 stepRs (or2Widen sj))
        setB32 cur (sOff + j) ((or2Admit32 (or2Narrow upd)).project or3TdClip)
    CostedWith.op .edgeUpdate next

@[expose, noinline] def updatePlannerRewardCosted (cfg : Or3Config) (nodes : Or3GraphNodes)
    (edges : Or3GraphEdges) (prevScal : Array Binary32) (prevNode : UInt16) (ei : Nat)
    (stepIdx : UInt64) (rewNorm : Binary32) :
    CostedWith Or3Site (Or3GraphNodes × Or3GraphEdges) :=
  CostedWith.ite (decide (cfg.nStates ≤ prevNode.toNat) || decide (cfg.nStates * cfg.actCount ≤ ei))
    (fun _ => CostedWith.op .edgeUpdate (nodes, edges))
    (fun _ =>
      let visits' := satIncVisit (getU8 edges.edgeVisits ei)
      let sOff := ei * cfg.scalCount
      CostedWith.bind (computePlannerRewStatsCosted cfg.scalCount sOff edges.edgeRs prevScal) fun st =>
        let sNormSafe :=
          if PortableTrig.one64.less st.sNorm64 then st.sNorm64 else PortableTrig.one64
        let r0Old64 := or2Widen (getB32 edges.edgeR0 ei)
        let rew64 := or2Widen (or2Admit32 rewNorm)
        let ap64 := or2Widen (or2AdmitNonneg32 cfg.alphaP)
        let ab64 := or2Widen or3AlphaInitBias
        let omAb64 := or2Sub64 PortableTrig.one64 ab64
        let fullErr := or2Sub64 rew64 (or2Add64 r0Old64 st.rsDot)
        let sqErr := or2Mul64 fullErr fullErr
        let oldERV := or2Widen (or2AdmitNonneg32 (getB32 edges.edgeRVar ei))
        let newERV := or2AdmitNonneg32 (or2Narrow (or2Add64 (or2Mul64 omAb64 oldERV) (or2Mul64 ab64 sqErr)))
        let nodes1 :=
          if 2 ≤ visits'.toNat then
            let oldNRV := or2Widen (or2AdmitNonneg32 (getB32 nodes.nodeRVar prevNode.toNat))
            let newNRV := or2AdmitNonneg32 (or2Narrow (or2Add64 (or2Mul64 omAb64 oldNRV) (or2Mul64 ab64 sqErr)))
            { nodes with nodeRVar := setB32 nodes.nodeRVar prevNode.toNat newNRV }
          else nodes
        let newR0 :=
          (or2Admit32 (or2Narrow (or2Add64 r0Old64 (or2Mul64 ap64 (or2Sub64 rew64 r0Old64))))).project or3TdClip
        let { edgeNext, edgeNextGen, edgeHasNext, edgeDetProb, edgeVisits, edgeLastStep,
              edgeR0, edgeRVar, edgeQ0, edgeRs, edgeQs } := edges
        CostedWith.bind
          (CostedWith.ite (decide (0 < cfg.scalCount))
            (fun _ =>
              let rsRate64 := or2Mul64 (or2Widen or3ItoKappa) ap64
              let resErr := or2Sub64 (or2Sub64 rew64 (or2Widen newR0)) st.rsDot
              let stepRs := or2Div64 (or2Mul64 rsRate64 resErr) sNormSafe
              updateEdgeRsCosted cfg.scalCount sOff edgeRs prevScal stepRs)
            (fun _ => CostedWith.op .edgeUpdate edgeRs))
          fun edgeRs' =>
            CostedWith.op .edgeUpdate
              (nodes1,
               { edgeNext := edgeNext, edgeNextGen := edgeNextGen, edgeHasNext := edgeHasNext,
                 edgeDetProb := edgeDetProb,
                 edgeVisits := setU8 edgeVisits ei visits',
                 edgeLastStep := setU64 edgeLastStep ei stepIdx,
                 edgeR0 := setB32 edgeR0 ei newR0,
                 edgeRVar := setB32 edgeRVar ei newERV,
                 edgeQ0 := edgeQ0, edgeRs := edgeRs', edgeQs := edgeQs }))

@[expose, noinline] def finishPlannerBackupsCosted (cfg : Or3Config) (nodes : Or3GraphNodes)
    (edges : Or3GraphEdges) (fifo : Or3FifoAndPrev) (prevNode : UInt16) (pa : Nat) :
    CostedWith Or3Site Or3PlannerOut :=
  CostedWith.ite (decide (cfg.nStates ≤ prevNode.toNat) || decide (cfg.actCount ≤ pa))
    (fun _ => CostedWith.op .backup ⟨nodes, edges, fifo, false⟩)
    (fun _ =>
      CostedWith.bind (backupEdgeCosted cfg nodes edges prevNode pa) fun bOut =>
        CostedWith.bind (recomputeNodeVExpCosted cfg nodes bOut.edges fifo.stepIdx prevNode) fun newExp =>
          let oldExp := getB32 nodes.nodeVExp prevNode.toNat
          let nodes1 := { nodes with nodeVExp := setB32 nodes.nodeVExp prevNode.toNat newExp }
          let dExp := abs32 (or2Admit32 (or2Sub32 newExp oldExp))
          CostedWith.bind
            (CostedWith.ite (or3TieWindow.less bOut.maxDiff || or3TieWindow.less dExp)
              (fun _ => pushFifoCosted cfg nodes1 fifo prevNode)
              (fun _ => CostedWith.op .backup ⟨nodes1, fifo⟩))
            fun pushed =>
              CostedWith.bind (runFifoBackupsCosted cfg pushed.nodes bOut.edges pushed.fifo) fun final =>
                CostedWith.op .backup ⟨final.nodes, final.edges, final.fifo, false⟩)

@[expose, noinline] def updatePlannerCosted (cfg : Or3Config) (nodes : Or3GraphNodes)
    (edges : Or3GraphEdges) (fifo : Or3FifoAndPrev) (curNode : UInt16) (rewNorm : Binary32) :
    CostedWith Or3Site Or3PlannerOut :=
  let prevNode := fifo.prevNode
  let pa := fifo.prevActPlan.toNat
  let prevG := getU32 nodes.nodeGen prevNode.toNat
  let invalid :=
    !fifo.hasPrevNode || decide (cfg.nStates ≤ prevNode.toNat) ||
    decide (cfg.actCount ≤ pa) || decide (cfg.nStates ≤ curNode.toNat) ||
    prevG != fifo.prevNodeGen || decide (prevG < nodes.graphGen)
  CostedWith.ite invalid
    (fun _ => CostedWith.op .edgeUpdate ⟨nodes, edges, fifo, false⟩)
    (fun _ =>
      let ei := prevNode.toNat * cfg.actCount + pa
      CostedWith.bind (checkCompositeCtrlCosted cfg nodes edges prevNode curNode pa) fun nodes1 =>
        CostedWith.bind
          (updatePlannerRewardCosted cfg nodes1 edges fifo.prevScalBuf prevNode ei fifo.stepIdx rewNorm)
          fun (nodes2, edges2) =>
            let curG := getU32 nodes2.nodeGen curNode.toNat
            let oldHas := getU8 edges2.edgeHasNext ei
            let oldDet := getB32 edges2.edgeDetProb ei
            let oldNxt := getU16 edges2.edgeNext ei
            let oldNGen := getU32 edges2.edgeNextGen ei
            let wasDetEdge := oldHas == 2 && !oldDet.less or3DetThresh
            let edgeMatched := oldHas != 0 && oldNxt == curNode && oldNGen == curG
            let detRate64 := or2Widen or3EtaLin
            let omDet64 := or2Sub64 PortableTrig.one64 detRate64
            let (nodes3, triggerReset) :=
              if wasDetEdge then
                let gUpd :=
                  if edgeMatched then or2Add64 (or2Mul64 omDet64 (or2Widen nodes2.graphDetHit)) detRate64
                  else or2Mul64 omDet64 (or2Widen nodes2.graphDetHit)
                let gHit' := or2AdmitNonneg32 (or2Narrow gUpd)
                let gSeen' := satIncU64 nodes2.graphDetSeen
                let trig := nodes2.diagNodeEvictions == 0 &&
                  decide (tStale ≤ gSeen'.toNat) && gHit'.less or3DetThresh
                ({ nodes2 with graphDetHit := gHit', graphDetSeen := gSeen' }, trig)
              else (nodes2, false)
            CostedWith.ite triggerReset
              (fun _ =>
                CostedWith.bind (resetGraphCosted cfg nodes3 edges2 fifo) fun rst =>
                  CostedWith.op .graphReset ⟨rst.nodes, rst.edges, rst.fifo, true⟩)
              (fun _ =>
                let trOut := stepEdgeTransition curNode curG oldNxt oldNGen oldHas oldDet
                let { edgeNext, edgeNextGen, edgeHasNext, edgeDetProb, edgeVisits, edgeLastStep,
                      edgeR0, edgeRVar, edgeQ0, edgeRs, edgeQs } := edges2
                let edges3 : Or3GraphEdges :=
                  { edgeNext := setU16 edgeNext ei trOut.edgeNext
                    edgeNextGen := setU32 edgeNextGen ei trOut.edgeNextGen
                    edgeHasNext := setU8 edgeHasNext ei trOut.edgeHasNext
                    edgeDetProb := setB32 edgeDetProb ei trOut.edgeDetProb
                    edgeVisits := edgeVisits, edgeLastStep := edgeLastStep,
                    edgeR0 := edgeR0, edgeRVar := edgeRVar, edgeQ0 := edgeQ0,
                    edgeRs := edgeRs, edgeQs := edgeQs }
                CostedWith.bind
                  (CostedWith.ite (!trOut.edgeDetProb.less or3DetThresh && curNode != prevNode)
                    (fun _ => recordInEdgeCosted cfg nodes3 curNode prevNode fifo.prevNodeGen pa.toUInt16)
                    (fun _ => CostedWith.op .edgeUpdate nodes3))
                  fun nodes4 => finishPlannerBackupsCosted cfg nodes4 edges3 fifo prevNode pa))

@[expose, noinline] def computeVPlanMaxCosted (cfg : Or3Config) (edges : Or3GraphEdges)
    (eBase : Nat) (curScal : Array Binary32) : CostedWith Or3Site Binary32 :=
  CostedWith.bind (evalEdgeQCosted cfg.scalCount edges eBase curScal) fun first =>
    or3FoldNatCosted (cfg.actCount - 1) first fun best k =>
      CostedWith.bind (evalEdgeQCosted cfg.scalCount edges (eBase + 1 + k) curScal) fun q =>
        CostedWith.op .overlay (if best.less q then q else best)

@[expose, noinline] def computeQSpanCosted (actCount : Nat) (qMf : Array Binary32) :
    CostedWith Or3Site Binary32 :=
  let q0 := getB32 qMf 0
  CostedWith.bind
    (or3FoldNatCosted (actCount - 1) (QSpanAcc.mk q0 q0) fun acc k =>
      let qa := getB32 qMf (1 + k)
      CostedWith.op .overlay
        { qMin := if qa.less acc.qMin then qa else acc.qMin
          qMax := if acc.qMax.less qa then qa else acc.qMax })
    fun span => CostedWith.op .overlay (or2AdmitNonneg32 (or2Sub32 span.qMax span.qMin))

@[expose, noinline] def overlayPlanAndExpCosted (cfg : Or3Config) (nodes : Or3GraphNodes)
    (edges : Or3GraphEdges) (stepIdx : UInt64) (curNode : UInt16)
    (curScal qMf : Array Binary32) : CostedWith Or3Site (Array Binary32) :=
  CostedWith.ite (!nodes.compositeControllable || decide (cfg.nStates ≤ curNode.toNat))
    (fun _ => CostedWith.op .overlay qMf)
    (fun _ =>
      let eBase := curNode.toNat * cfg.actCount
      CostedWith.bind (computeVPlanMaxCosted cfg edges eBase curScal) fun vPlanMax =>
        let needExp := !or3EvtEps.less vPlanMax
        let markovReliable :=
          !or3EvtEps.less (or2AdmitNonneg32 (getB32 nodes.nodeRVar curNode.toNat))
        CostedWith.bind
          (CostedWith.ite needExp
            (fun _ =>
              CostedWith.bind (computeQSpanCosted cfg.actCount qMf) fun qSpan =>
                let sc := or2AdmitNonneg32
                  (or2Mul32 (or2AdmitNonneg32 cfg.betaExp) (or2Add32 Binary32.one qSpan))
                CostedWith.op .overlay sc)
            (fun _ => CostedWith.op .overlay Binary32.zero))
          fun expScale =>
            or3FoldNatCosted cfg.actCount (Array.mkEmpty cfg.actCount) fun out a =>
              CostedWith.bind
                (CostedWith.ite markovReliable
                  (fun _ => evalEdgeQCosted cfg.scalCount edges (eBase + a) curScal)
                  (fun _ => CostedWith.op .overlay Binary32.zero))
                fun qp =>
                  let qe :=
                    if needExp then
                      or2AdmitNonneg32
                        (or2Mul32 expScale (evalEdgeExp cfg nodes edges stepIdx curNode a))
                    else Binary32.zero
                  let tot := or2Add64 (or2Widen (getB32 qMf a)) (or2Add64 (or2Widen qp) (or2Widen qe))
                  CostedWith.op .overlay (out.push (or2Admit32 (or2Narrow tot))))

@[expose, noinline] def latchOverflowDisc (d : Or3DiscoverState) (evictions : UInt64) :
    Or3DiscoverState :=
  if !d.everOverflowed && evictions != 0 then { d with everOverflowed := true } else d

@[expose, noinline] def or3PrePlanCosted (cfg : Or3Config) (st : Or3State)
    (chan : Or2ChanBank) (prevToks : Array Or2PrevTok) (cur : Or2StepCache)
    (hasPrev : Bool) (pa : Nat) (rewNorm : Binary32)
    (qMf : Array Binary32) : CostedWith Or3Site Or3PrePlanOut :=
  let { disc, nodes, edges, fifo } := st
  let doPrev := hasPrev && fifo.stepIdx != 0
  CostedWith.bind
    (CostedWith.ite doPrev
      (fun _ =>
        CostedWith.bind
          (updateStateChannelsCosted cfg chan.chans chan.nChans prevToks cur.curToks
            fifo.stepIdx pa disc)
          fun (disc1, hashChanged) =>
            CostedWith.ite hashChanged
              (fun _ =>
                CostedWith.bind (resetGraphCosted cfg nodes edges fifo) fun rst =>
                  CostedWith.op .scalarOp (Or3State.mk disc1 rst.nodes rst.edges rst.fifo))
              (fun _ => CostedWith.op .scalarOp (Or3State.mk disc1 nodes edges fifo)))
      (fun _ => CostedWith.op .scalarOp (Or3State.mk disc nodes edges fifo)))
    fun st1 =>
      CostedWith.ite st1.disc.ctrlChans.isEmpty
        (fun _ => CostedWith.op .scalarOp ⟨st1, qMf, false, 0⟩)
        (fun _ =>
          let { disc := d1, nodes := n1, edges := e1, fifo := f1 } := st1
          CostedWith.bind
            (computeStateKeyCosted chan.chans d1.ctrl cur.curPresent cur.curSlotVal d1.ctrlChans
              d1.activeSetHash)
            fun zKey =>
              CostedWith.bind (findOrAllocNodeCosted cfg n1 e1 f1.stepIdx zKey) fun na =>
                let d1' := latchOverflowDisc d1 na.nodes.diagNodeEvictions
                CostedWith.bind
                  (CostedWith.ite doPrev
                    (fun _ =>
                      CostedWith.bind (updatePlannerCosted cfg na.nodes na.edges f1 na.node rewNorm)
                        fun pl =>
                          CostedWith.ite pl.wasReset
                            (fun _ =>
                              CostedWith.bind
                                (findOrAllocNodeCosted cfg pl.nodes pl.edges pl.fifo.stepIdx zKey)
                                fun na2 =>
                                  let d2 := latchOverflowDisc d1' na2.nodes.diagNodeEvictions
                                  CostedWith.op .scalarOp
                                    (Or3State.mk d2 na2.nodes na2.edges pl.fifo, na2.node))
                            (fun _ =>
                              CostedWith.op .scalarOp
                                (Or3State.mk d1' pl.nodes pl.edges pl.fifo, na.node)))
                    (fun _ =>
                      CostedWith.op .scalarOp (Or3State.mk d1' na.nodes na.edges f1, na.node)))
                  fun (st2, curNode) =>
                    CostedWith.bind
                      (overlayPlanAndExpCosted cfg st2.nodes st2.edges st2.fifo.stepIdx curNode
                        cur.curScal qMf)
                      fun qOut => CostedWith.op .overlay ⟨st2, qOut, true, curNode⟩)

@[expose, noinline] def or3PostStepCosted {maxActions : Word.Count} (cfg : Or3Config)
    (st : Or3State) (qVals : Array Binary32) (mask : Acorn.Poly.ActionMask maxActions)
    (curScal : Array Binary32) (planActive : Bool) (curNode : UInt16) (action : Nat) :
    CostedWith Or3Site Or3State :=
  let { disc, nodes, edges, fifo } := st
  CostedWith.bind (recordPolicyPiCosted qVals mask) fun pi' =>
    let { stepIdx, fifoQ, fifoHead, fifoTail, fifoCount,
          hasPrevNode := _, prevNode := _, prevNodeGen := _, prevActPlan := _,
          prevScalBuf := _ } := fifo
    let stepIdx' := satIncU64 stepIdx
    let canPrev := planActive && decide (curNode.toNat < cfg.nStates) && decide (action < cfg.actCount)
    let fifo' : Or3FifoAndPrev :=
      if canPrev then
        { stepIdx := stepIdx', fifoQ := fifoQ, fifoHead := fifoHead, fifoTail := fifoTail,
          fifoCount := fifoCount, hasPrevNode := true, prevNode := curNode,
          prevNodeGen := getU32 nodes.nodeGen curNode.toNat, prevActPlan := action.toUInt32,
          prevScalBuf := curScal }
      else
        { stepIdx := stepIdx', fifoQ := fifoQ, fifoHead := fifoHead, fifoTail := fifoTail,
          fifoCount := fifoCount, hasPrevNode := false, prevNode := 0,
          prevNodeGen := 0, prevActPlan := 0, prevScalBuf := curScal }
    CostedWith.op .scalarOp
      { disc := { disc with prevPolicyPi := pi' }, nodes := nodes, edges := edges, fifo := fifo' }

end Acorn.Or3
