module

public import AcornPrimitives.Or3Plan
public import AcornPrimitives.Or2Codec

public section

namespace Acorn.Or3

open Acorn.R2A2Cap
open Acorn.Or2

abbrev Or3CtrlChanSnap :=
  (UInt32 × (UInt64 × (NonnegFinite64 × (NonnegFinite64 × Bool)))) ×
    ((UInt64 × (Finite64 × (Bool × UInt64))) × (Or2ZStatsSnap × (Bool × Bool)))

abbrev Or3DiscPart1Snap (actCount : Nat) :=
  Vector Or3CtrlChanSnap cMax ×
    ((Vector NonnegFinite64 (cMax * actCount) × Vector NonnegFinite64 (cMax * actCount)) ×
      (Vector UInt32 (cMax * actCount) × Vector NonnegFinite64 actCount))

abbrev Or3DiscPart2Snap :=
  ((Vector UInt32 trCells × Vector UInt32 trCells) ×
      (Vector UInt64 trCells × Vector UInt64 trCells)) ×
    (((Vector UInt32 naCells × Vector UInt32 naCells) ×
        (Vector UInt64 naCells × Vector UInt64 naCells)) ×
      ({ xs : List UInt16 // xs.length ≤ cMax } × UInt64))

abbrev Or3DiscAutSnap (actCount : Nat) :=
  (Bool × Vector UInt32 cMax) ×
    (((Vector UInt16 (cMax * actCount) × Vector UInt16 (cMax * actCount)) ×
      (Vector UInt16 (cMax * actCount) × Vector UInt16 (cMax * actCount))) ×
     Vector UInt8 (cMax * actCount))

abbrev Or3DiscoverSnap (actCount : Nat) :=
  Or3DiscPart1Snap actCount × (Or3DiscPart2Snap × Or3DiscAutSnap actCount)

abbrev Or3InEdgeSnap :=
  UInt16 × (UInt16 × UInt32)

abbrev Or3NodesHdrSnap :=
  (UInt32 × (UInt64 × (Bool × (NonnegFinite32 × UInt64)))) ×
    (UInt64 × (UInt64 × UInt64))

abbrev Or3NodesVec1Snap (ns : Nat) :=
  (Vector UInt64 ns × Vector UInt32 ns) ×
    (Vector UInt64 ns × (Vector NonnegFinite32 ns × Vector NonnegFinite32 ns))

abbrev Or3NodesVec2Snap (ns : Nat) :=
  (Vector UInt8 ns × Vector UInt8 ns) × Vector Or3InEdgeSnap (ns * inDeg)

abbrev Or3NodesSnap (ns : Nat) :=
  Or3NodesHdrSnap × (Or3NodesVec1Snap ns × Or3NodesVec2Snap ns)

abbrev Or3EdgesMetaSnap (ne : Nat) :=
  (Vector UInt16 ne × Vector UInt32 ne) ×
    (Vector UInt8 ne × (Vector NonnegFinite32 ne × (Vector UInt8 ne × Vector UInt64 ne)))

abbrev Or3EdgesValSnap (ne scalCount : Nat) :=
  (Vector Acorn.DiagonalRtu.Finite32 ne ×
      (Vector NonnegFinite32 ne × Vector Acorn.DiagonalRtu.Finite32 ne)) ×
    (Vector Acorn.DiagonalRtu.Finite32 (ne * scalCount) ×
      Vector Acorn.DiagonalRtu.Finite32 (ne * scalCount))

abbrev Or3EdgesSnap (ne scalCount : Nat) :=
  Or3EdgesMetaSnap ne × Or3EdgesValSnap ne scalCount

abbrev Or3FifoSnap (scalCount : Nat) :=
  ((UInt64 × Vector UInt16 qCap) × (UInt32 × (UInt32 × UInt32))) ×
    ((Bool × (UInt16 × (UInt32 × UInt32))) × Vector Acorn.DiagonalRtu.Finite32 scalCount)

abbrev Or3RawSnap (w : Acorn.Wire.WireInterface) :=
  (Or3DiscoverSnap w.iface.maxActions.word.toNat ×
      Or3NodesSnap (nStatesFor w.iface.maxActions.word.toNat)) ×
    (Or3EdgesSnap (nEdgesFor w.iface.maxActions.word.toNat) (scalCountFor w) ×
      Or3FifoSnap (scalCountFor w))

@[expose, noinline] def or3CtrlChanSnapFormat : Checkpoint.Format Or3CtrlChanSnap :=
  let u32 := Checkpoint.u32Codec.format
  let u64 := Checkpoint.u64Codec.format
  let b := Checkpoint.Format.bool
  (u32.pair (u64.pair (nonnegFinite64Format.pair (nonnegFinite64Format.pair b)))).pair
    ((u64.pair (finite64Format.pair (b.pair u64))).pair (or2ZStatsFormat.pair (b.pair b)))

@[expose, noinline] def or3DiscPart1Format (actCount : Nat) :
    Checkpoint.Format (Or3DiscPart1Snap actCount) :=
  let nEvt := cMax * actCount
  (or3CtrlChanSnapFormat.vector cMax).pair
    (((nonnegFinite64Format.vector nEvt).pair (nonnegFinite64Format.vector nEvt)).pair
      ((Checkpoint.u32Codec.format.vector nEvt).pair (nonnegFinite64Format.vector actCount)))

@[expose, noinline] def or3DiscPart2Format : Checkpoint.Format Or3DiscPart2Snap :=
  let u16 := Checkpoint.u16Codec.format
  let u32 := Checkpoint.u32Codec.format
  let u64 := Checkpoint.u64Codec.format
  let trF := ((u32.vector trCells).pair (u32.vector trCells)).pair
    ((u64.vector trCells).pair (u64.vector trCells))
  let naF := ((u32.vector naCells).pair (u32.vector naCells)).pair
    ((u64.vector naCells).pair (u64.vector naCells))
  trF.pair (naF.pair ((u16.boundedList cMax).pair u64))

@[expose, noinline] def or3DiscAutFormat (actCount : Nat) :
    Checkpoint.Format (Or3DiscAutSnap actCount) :=
  let nEvt := cMax * actCount
  let u16 := Checkpoint.u16Codec.format
  let u32 := Checkpoint.u32Codec.format
  let u8 := Checkpoint.Format.byte
  (Checkpoint.Format.bool.pair (u32.vector cMax)).pair
    ((((u16.vector nEvt).pair (u16.vector nEvt)).pair
      ((u16.vector nEvt).pair (u16.vector nEvt))).pair
     (u8.vector nEvt))

@[expose, noinline] def or3DiscoverSnapFormat (actCount : Nat) :
    Checkpoint.Format (Or3DiscoverSnap actCount) :=
  (or3DiscPart1Format actCount).pair (or3DiscPart2Format.pair (or3DiscAutFormat actCount))

@[expose, noinline] def or3InEdgeSnapFormat : Checkpoint.Format Or3InEdgeSnap :=
  Checkpoint.u16Codec.format.pair (Checkpoint.u16Codec.format.pair Checkpoint.u32Codec.format)

@[expose, noinline] def or3NodesHdrFormat : Checkpoint.Format Or3NodesHdrSnap :=
  let u32 := Checkpoint.u32Codec.format
  let u64 := Checkpoint.u64Codec.format
  (u32.pair (u64.pair (Checkpoint.Format.bool.pair (nonnegFinite32Format.pair u64)))).pair
    (u64.pair (u64.pair u64))

@[expose, noinline] def or3NodesSnapFormat (ns : Nat) : Checkpoint.Format (Or3NodesSnap ns) :=
  let u64 := Checkpoint.u64Codec.format
  let u32 := Checkpoint.u32Codec.format
  let u8 := Checkpoint.Format.byte
  let nn32 := nonnegFinite32Format
  let v1 := ((u64.vector ns).pair (u32.vector ns)).pair
    ((u64.vector ns).pair ((nn32.vector ns).pair (nn32.vector ns)))
  let v2 := ((u8.vector ns).pair (u8.vector ns)).pair (or3InEdgeSnapFormat.vector (ns * inDeg))
  or3NodesHdrFormat.pair (v1.pair v2)

@[expose, noinline] def or3EdgesMetaFormat (ne : Nat) : Checkpoint.Format (Or3EdgesMetaSnap ne) :=
  ((Checkpoint.u16Codec.format.vector ne).pair (Checkpoint.u32Codec.format.vector ne)).pair
    ((Checkpoint.Format.byte.vector ne).pair
      ((nonnegFinite32Format.vector ne).pair
        ((Checkpoint.Format.byte.vector ne).pair (Checkpoint.u64Codec.format.vector ne))))

@[expose, noinline] def or3EdgesValFormat (ne scalCount : Nat) :
    Checkpoint.Format (Or3EdgesValSnap ne scalCount) :=
  let f32 := Acorn.DiagonalRtu.finite32Format
  ((f32.vector ne).pair ((nonnegFinite32Format.vector ne).pair (f32.vector ne))).pair
    ((f32.vector (ne * scalCount)).pair (f32.vector (ne * scalCount)))

@[expose, noinline] def or3EdgesSnapFormat (ne scalCount : Nat) :
    Checkpoint.Format (Or3EdgesSnap ne scalCount) :=
  (or3EdgesMetaFormat ne).pair (or3EdgesValFormat ne scalCount)

@[expose, noinline] def or3FifoSnapFormat (scalCount : Nat) :
    Checkpoint.Format (Or3FifoSnap scalCount) :=
  let u32 := Checkpoint.u32Codec.format
  let hdr := (Checkpoint.u64Codec.format.pair (Checkpoint.u16Codec.format.vector qCap)).pair
    (u32.pair (u32.pair u32))
  let prev := (Checkpoint.Format.bool.pair (Checkpoint.u16Codec.format.pair (u32.pair u32))).pair
    (Acorn.DiagonalRtu.finite32Format.vector scalCount)
  hdr.pair prev

@[expose, noinline] def or3RawSnapFormat (w : Acorn.Wire.WireInterface) :
    Checkpoint.Format (Or3RawSnap w) :=
  let a := w.iface.maxActions.word.toNat
  let s := scalCountFor w
  let ns := nStatesFor a
  let ne := nEdgesFor a
  ((or3DiscoverSnapFormat a).pair (or3NodesSnapFormat ns)).pair
    ((or3EdgesSnapFormat ne s).pair (or3FifoSnapFormat s))

@[expose, noinline] def ctrlChanSnapToState (s : Or3CtrlChanSnap) : Or3CtrlChan :=
  { gen := s.1.1
    staySeen := s.1.2.1
    stayM := s.1.2.2.1.value
    stayS1 := s.1.2.2.2.1.value
    persistent := s.1.2.2.2.2
    evalEvt := s.2.1.1
    evtL := s.2.1.2.1.value
    actEvtCtrl := s.2.1.2.2.1
    eval1 := s.2.1.2.2.2
    m1 := s.2.2.1.1.value
    s21 := s.2.2.1.2.1.value
    s11 := s.2.2.1.2.2.1.value
    w21 := s.2.2.1.2.2.2.1.value
    z1 := s.2.2.1.2.2.2.2.value
    fastCtrl := s.2.2.2.1
    inState := s.2.2.2.2 }

@[expose, noinline] def ctrlChanToSnap (c : Or3CtrlChan) (stepIdx : UInt64)
    (hWf : Or3CtrlChan.WellFormed stepIdx c) : Or3CtrlChanSnap :=
  let hStayM := hWf.2.2.1
  let hStayS1 := hWf.2.2.2.1
  let hEvtL := hWf.2.2.2.2.2.2.1
  let hM1 := hWf.2.2.2.2.2.2.2.2.1
  let hS21 := hWf.2.2.2.2.2.2.2.2.2.1
  let hS11 := hWf.2.2.2.2.2.2.2.2.2.2.1
  let hW21 := hWf.2.2.2.2.2.2.2.2.2.2.2.1
  let hZ1 := hWf.2.2.2.2.2.2.2.2.2.2.2.2.1
  let zs := zStatsToSnap c.m1 c.s21 c.s11 c.w21 c.z1 hM1 hS21 hS11 hW21 hZ1
  ((c.gen, (c.staySeen, (⟨c.stayM, hStayM⟩, (⟨c.stayS1, hStayS1⟩, c.persistent)))),
   ((c.evalEvt, (⟨c.evtL, hEvtL⟩, (c.actEvtCtrl, c.eval1))), (zs, (c.fastCtrl, c.inState))))

@[expose, noinline] def inEdgeSnapToState (s : Or3InEdgeSnap) : Or3InEdge :=
  { src := s.1, act := s.2.1, srcGen := s.2.2 }

@[expose, noinline] def discoverSnapToState {a : Nat} (d : Or3DiscoverSnap a) :
    Or3DiscoverState :=
  { ctrl := vecMapToArray ctrlChanSnapToState d.1.1
    evtO := vecMapToArray NonnegFinite64.value d.1.2.1.1
    evtE := vecMapToArray NonnegFinite64.value d.1.2.1.2
    evtGen := d.1.2.2.1.toArray
    prevPolicyPi := vecMapToArray NonnegFinite64.value d.1.2.2.2
    trTag := d.2.1.1.1.1.toArray
    trGen := d.2.1.1.1.2.toArray
    trPred := d.2.1.1.2.1.toArray
    trLru := d.2.1.1.2.2.toArray
    naTag := d.2.1.2.1.1.1.toArray
    naGen := d.2.1.2.1.1.2.toArray
    naPred := d.2.1.2.1.2.1.toArray
    naLru := d.2.1.2.1.2.2.toArray
    ctrlChans := d.2.1.2.2.1.val.toArray
    activeSetHash := d.2.1.2.2.2
    everOverflowed := d.2.2.1.1
    autChg := d.2.2.2.1.1.1.toArray
    autPTries := d.2.2.2.1.1.2.toArray
    autQRev := d.2.2.2.1.2.1.toArray
    autRTries := d.2.2.2.1.2.2.toArray
    autAdm := d.2.2.2.2.toArray
    autGen := d.2.2.1.2.toArray }

@[expose, noinline] def nodesSnapToState {ns : Nat} (n : Or3NodesSnap ns) : Or3GraphNodes :=
  { graphGen := n.1.1.1
    confirmedCtrlEvents := n.1.1.2.1
    compositeControllable := n.1.1.2.2.1
    graphDetHit := n.1.1.2.2.2.1.value
    graphDetSeen := n.1.1.2.2.2.2
    diagNodeEvictions := n.1.2.1
    diagGraphResets := n.1.2.2.1
    diagPlanBackups := n.1.2.2.2
    nodeKey := n.2.1.1.1.toArray
    nodeGen := n.2.1.1.2.toArray
    nodeLru := n.2.1.2.1.toArray
    nodeVExp := vecMapToArray NonnegFinite32.value n.2.1.2.2.1
    nodeRVar := vecMapToArray NonnegFinite32.value n.2.1.2.2.2
    nodeInQ := n.2.2.1.1.toArray
    nodeInHead := n.2.2.1.2.toArray
    inEdges := vecMapToArray inEdgeSnapToState n.2.2.2 }

@[expose, noinline] def edgesSnapToState {ne s : Nat} (e : Or3EdgesSnap ne s) : Or3GraphEdges :=
  { edgeNext := e.1.1.1.toArray
    edgeNextGen := e.1.1.2.toArray
    edgeHasNext := e.1.2.1.toArray
    edgeDetProb := vecMapToArray NonnegFinite32.value e.1.2.2.1
    edgeVisits := e.1.2.2.2.1.toArray
    edgeLastStep := e.1.2.2.2.2.toArray
    edgeR0 := vecMapToArray Acorn.DiagonalRtu.Finite32.value e.2.1.1
    edgeRVar := vecMapToArray NonnegFinite32.value e.2.1.2.1
    edgeQ0 := vecMapToArray Acorn.DiagonalRtu.Finite32.value e.2.1.2.2
    edgeRs := vecMapToArray Acorn.DiagonalRtu.Finite32.value e.2.2.1
    edgeQs := vecMapToArray Acorn.DiagonalRtu.Finite32.value e.2.2.2 }

@[expose, noinline] def fifoSnapToState {s : Nat} (f : Or3FifoSnap s) : Or3FifoAndPrev :=
  { stepIdx := f.1.1.1
    fifoQ := f.1.1.2.toArray
    fifoHead := f.1.2.1
    fifoTail := f.1.2.2.1
    fifoCount := f.1.2.2.2
    hasPrevNode := f.2.1.1
    prevNode := f.2.1.2.1
    prevNodeGen := f.2.1.2.2.1
    prevActPlan := f.2.1.2.2.2
    prevScalBuf := vecMapToArray Acorn.DiagonalRtu.Finite32.value f.2.2 }

@[expose, noinline] def or3RawSnapToState (w : Acorn.Wire.WireInterface) (raw : Or3RawSnap w) :
    Or3State :=
  { disc := discoverSnapToState raw.1.1
    nodes := nodesSnapToState raw.1.2
    edges := edgesSnapToState raw.2.1
    fifo := fifoSnapToState raw.2.2 }

@[expose, noinline] def discoverAutStateToSnap (w : Acorn.Wire.WireInterface) (stepIdx : UInt64)
    (d : Or3DiscoverState) (hWf : Or3DiscoverWellFormed w stepIdx d) :
    Or3DiscAutSnap w.iface.maxActions.word.toNat :=
  ((d.everOverflowed, ⟨d.autGen, hWf.autGenSize⟩),
   (((⟨d.autChg, hWf.autChgSize⟩, ⟨d.autPTries, hWf.autPTriesSize⟩),
     (⟨d.autQRev, hWf.autQRevSize⟩, ⟨d.autRTries, hWf.autRTriesSize⟩)),
    ⟨d.autAdm, hWf.autAdmSize⟩))

@[expose, noinline] def discoverStateToSnap (w : Acorn.Wire.WireInterface) (stepIdx : UInt64)
    (d : Or3DiscoverState) (hWf : Or3DiscoverWellFormed w stepIdx d) :
    Or3DiscoverSnap w.iface.maxActions.word.toNat :=
  let a := w.iface.maxActions.word.toNat
  let vCtrl : Vector Or3CtrlChanSnap cMax :=
    Vector.ofFn fun i => ctrlChanToSnap (d.ctrl[i.val]'(hWf.ctrlSize.symm ▸ i.isLt)) stepIdx
      (hWf.ctrlWf i.val (hWf.ctrlSize.symm ▸ i.isLt))
  let vEvtO : Vector NonnegFinite64 (cMax * a) :=
    Vector.ofFn fun i => ⟨d.evtO[i.val]'(hWf.evtOSize.symm ▸ i.isLt),
      hWf.evtONonneg i.val (hWf.evtOSize.symm ▸ i.isLt)⟩
  let vEvtE : Vector NonnegFinite64 (cMax * a) :=
    Vector.ofFn fun i => ⟨d.evtE[i.val]'(hWf.evtESize.symm ▸ i.isLt),
      hWf.evtENonneg i.val (hWf.evtESize.symm ▸ i.isLt)⟩
  let vPi : Vector NonnegFinite64 a :=
    Vector.ofFn fun i => ⟨d.prevPolicyPi[i.val]'(hWf.prevPolicyPiSize.symm ▸ i.isLt),
      hWf.prevPolicyPiNonneg i.val (hWf.prevPolicyPiSize.symm ▸ i.isLt)⟩
  let ccL : { xs : List UInt16 // xs.length ≤ cMax } :=
    ⟨d.ctrlChans.toList, by simpa only [Array.length_toList] using hWf.ctrlChansLe⟩
  let p2 : Or3DiscPart2Snap :=
    (((⟨d.trTag, hWf.trTagSize⟩, ⟨d.trGen, hWf.trGenSize⟩),
      (⟨d.trPred, hWf.trPredSize⟩, ⟨d.trLru, hWf.trLruSize⟩)),
     (((⟨d.naTag, hWf.naTagSize⟩, ⟨d.naGen, hWf.naGenSize⟩),
       (⟨d.naPred, hWf.naPredSize⟩, ⟨d.naLru, hWf.naLruSize⟩)),
      (ccL, d.activeSetHash)))
  let autS : Or3DiscAutSnap a := discoverAutStateToSnap w stepIdx d hWf
  ((vCtrl, ((vEvtO, vEvtE), (⟨d.evtGen, hWf.evtGenSize⟩, vPi))), (p2, autS))

@[expose, noinline] def nodesStateToSnap (w : Acorn.Wire.WireInterface) (stepIdx : UInt64)
    (n : Or3GraphNodes) (hWf : Or3NodesWellFormed w stepIdx n) :
    Or3NodesSnap (nStatesFor w.iface.maxActions.word.toNat) :=
  let ns := nStatesFor w.iface.maxActions.word.toNat
  let gHit : NonnegFinite32 :=
    ⟨n.graphDetHit, nonneg32_finite hWf.graphDetHitNonneg,
      nonneg32_not_negative hWf.graphDetHitNonneg⟩
  let vVExp : Vector NonnegFinite32 ns :=
    Vector.ofFn fun i =>
      let hNn := hWf.nodeVExpNonneg i.val (hWf.nodeVExpSize.symm ▸ i.isLt)
      ⟨n.nodeVExp[i.val]'(hWf.nodeVExpSize.symm ▸ i.isLt),
        nonneg32_finite hNn, nonneg32_not_negative hNn⟩
  let vRVar : Vector NonnegFinite32 ns :=
    Vector.ofFn fun i =>
      let hNn := hWf.nodeRVarNonneg i.val (hWf.nodeRVarSize.symm ▸ i.isLt)
      ⟨n.nodeRVar[i.val]'(hWf.nodeRVarSize.symm ▸ i.isLt),
        nonneg32_finite hNn, nonneg32_not_negative hNn⟩
  let vInE : Vector Or3InEdgeSnap (ns * inDeg) :=
    Vector.ofFn fun i =>
      let ie := n.inEdges[i.val]'(hWf.inEdgesSize.symm ▸ i.isLt)
      (ie.src, (ie.act, ie.srcGen))
  (((n.graphGen, (n.confirmedCtrlEvents, (n.compositeControllable, (gHit, n.graphDetSeen)))),
    (n.diagNodeEvictions, (n.diagGraphResets, n.diagPlanBackups))),
   (((⟨n.nodeKey, hWf.nodeKeySize⟩, ⟨n.nodeGen, hWf.nodeGenSize⟩),
     (⟨n.nodeLru, hWf.nodeLruSize⟩, (vVExp, vRVar))),
    ((⟨n.nodeInQ, hWf.nodeInQSize⟩, ⟨n.nodeInHead, hWf.nodeInHeadSize⟩), vInE)))

@[expose, noinline] def edgesStateToSnap (w : Acorn.Wire.WireInterface)
    (e : Or3GraphEdges) (hWf : Or3EdgesWellFormed w e) :
    Or3EdgesSnap (nEdgesFor w.iface.maxActions.word.toNat) (scalCountFor w) :=
  let ne := nEdgesFor w.iface.maxActions.word.toNat
  let s := scalCountFor w
  let vDet : Vector NonnegFinite32 ne :=
    Vector.ofFn fun i =>
      let hNn := hWf.edgeDetProbNonneg i.val (hWf.edgeDetProbSize.symm ▸ i.isLt)
      ⟨e.edgeDetProb[i.val]'(hWf.edgeDetProbSize.symm ▸ i.isLt),
        nonneg32_finite hNn, nonneg32_not_negative hNn⟩
  let vR0 : Vector Acorn.DiagonalRtu.Finite32 ne :=
    Vector.ofFn fun i => ⟨e.edgeR0[i.val]'(hWf.edgeR0Size.symm ▸ i.isLt),
      hWf.edgeR0Finite i.val (hWf.edgeR0Size.symm ▸ i.isLt)⟩
  let vRV : Vector NonnegFinite32 ne :=
    Vector.ofFn fun i =>
      let hNn := hWf.edgeRVarNonneg i.val (hWf.edgeRVarSize.symm ▸ i.isLt)
      ⟨e.edgeRVar[i.val]'(hWf.edgeRVarSize.symm ▸ i.isLt),
        nonneg32_finite hNn, nonneg32_not_negative hNn⟩
  let vQ0 : Vector Acorn.DiagonalRtu.Finite32 ne :=
    Vector.ofFn fun i => ⟨e.edgeQ0[i.val]'(hWf.edgeQ0Size.symm ▸ i.isLt),
      hWf.edgeQ0Finite i.val (hWf.edgeQ0Size.symm ▸ i.isLt)⟩
  let vRs : Vector Acorn.DiagonalRtu.Finite32 (ne * s) :=
    Vector.ofFn fun i => ⟨e.edgeRs[i.val]'(hWf.edgeRsSize.symm ▸ i.isLt),
      hWf.edgeRsFinite i.val (hWf.edgeRsSize.symm ▸ i.isLt)⟩
  let vQs : Vector Acorn.DiagonalRtu.Finite32 (ne * s) :=
    Vector.ofFn fun i => ⟨e.edgeQs[i.val]'(hWf.edgeQsSize.symm ▸ i.isLt),
      hWf.edgeQsFinite i.val (hWf.edgeQsSize.symm ▸ i.isLt)⟩
  (((⟨e.edgeNext, hWf.edgeNextSize⟩, ⟨e.edgeNextGen, hWf.edgeNextGenSize⟩),
    (⟨e.edgeHasNext, hWf.edgeHasNextSize⟩,
     (vDet, (⟨e.edgeVisits, hWf.edgeVisitsSize⟩, ⟨e.edgeLastStep, hWf.edgeLastStepSize⟩)))),
   ((vR0, (vRV, vQ0)), (vRs, vQs)))

@[expose, noinline] def fifoStateToSnap (w : Acorn.Wire.WireInterface)
    (f : Or3FifoAndPrev) (hWf : Or3FifoWellFormed w f) :
    Or3FifoSnap (scalCountFor w) :=
  let vSc : Vector Acorn.DiagonalRtu.Finite32 (scalCountFor w) :=
    Vector.ofFn fun i => ⟨f.prevScalBuf[i.val]'(hWf.prevScalSize.symm ▸ i.isLt),
      hWf.prevScalFinite i.val (hWf.prevScalSize.symm ▸ i.isLt)⟩
  (((f.stepIdx, ⟨f.fifoQ, hWf.fifoQSize⟩), (f.fifoHead, (f.fifoTail, f.fifoCount))),
   ((f.hasPrevNode, (f.prevNode, (f.prevNodeGen, f.prevActPlan))), vSc))

@[expose, noinline] def or3StateToRawSnap (w : Acorn.Wire.WireInterface)
    (s : { s : Or3State // Or3WellFormed w s }) : Or3RawSnap w :=
  ((discoverStateToSnap w s.val.fifo.stepIdx s.val.disc s.property.discWf,
    nodesStateToSnap w s.val.fifo.stepIdx s.val.nodes s.property.nodesWf),
   (edgesStateToSnap w s.val.edges s.property.edgesWf,
    fifoStateToSnap w s.val.fifo s.property.fifoWf))

@[expose] def checkCtrlChanExtra (stepIdx : UInt64) (c : Or3CtrlChan) : Bool :=
  (c.gen != 0) &&
    (decide (c.staySeen.toNat ≤ stepIdx.toNat - 1) || stepIdx == or2U64Max) &&
    (!c.persistent || decide (or3MinEvalSeen ≤ c.staySeen.toNat)) &&
    (decide (c.evalEvt.toNat ≤ stepIdx.toNat - 1) || stepIdx == or2U64Max) &&
    (decide (c.eval1.toNat ≤ stepIdx.toNat - 1) || stepIdx == or2U64Max) &&
    (!c.fastCtrl || decide (or3MinEvalSeen ≤ c.eval1.toNat)) &&
    (!c.inState || c.persistent || c.fastCtrl)

@[expose, noinline] def checkDiscoverExtra (stepIdx : UInt64) (d : Or3DiscoverState) : Bool :=
  checkArrayAll d.ctrl (checkCtrlChanExtra stepIdx) &&
    checkArrayAll d.ctrlChans (fun sl => decide (sl.toNat < cMax)) &&
    (!decide (stepIdx.toNat ≤ or3MinEvalSeen) || d.ctrlChans.isEmpty) &&
    (!decide (stepIdx.toNat ≤ or3MinEvalSeen) || d.activeSetHash == 0) &&
    checkArrayAll d.autChg (fun v => decide (v.toNat ≤ autEmaOne.toNat)) &&
    checkArrayAll d.autQRev (fun v => decide (v.toNat ≤ autEmaOne.toNat)) &&
    checkArrayAll d.autAdm (fun v => decide (v.toNat ≤ 1))

@[expose, noinline] def checkNodesExtra (ns actCount : Nat) (stepIdx : UInt64)
    (n : Or3GraphNodes) : Bool :=
  (n.graphGen != 0) &&
    (!decide (stepIdx.toNat ≤ or3MinEvalSeen) || !n.compositeControllable) &&
    checkArrayAll n.nodeInQ (fun v => decide (v.toNat ≤ 1)) &&
    checkArrayAll n.nodeInHead (fun v => decide (v.toNat < inDeg)) &&
    checkArrayAll n.inEdges (fun ie => decide (ie.src.toNat < ns) && decide (ie.act.toNat < actCount))

@[expose, noinline] def checkEdgesExtra (ns : Nat) (e : Or3GraphEdges) : Bool :=
  checkArrayAll e.edgeNext (fun u => decide (u.toNat < ns)) &&
    checkArrayAll e.edgeHasNext (fun v => decide (v.toNat ≤ 2)) &&
    checkArrayAll e.edgeVisits (fun v => decide (v.toNat ≤ 2))

@[expose, noinline] def checkFifoExtra (ns actCount : Nat) (f : Or3FifoAndPrev) : Bool :=
  checkArrayAll f.fifoQ (fun u => decide (u.toNat < ns)) &&
    decide (f.fifoHead.toNat < qCap) &&
    decide (f.fifoTail.toNat < qCap) &&
    decide (f.fifoCount.toNat ≤ qCap) &&
    decide (f.prevNode.toNat < ns) &&
    decide (f.prevActPlan.toNat < actCount) &&
    (!decide (f.stepIdx.toNat ≤ or3MinEvalSeen) || !f.hasPrevNode)

private theorem vecMapToArray_size' {α β : Type} (f : α → β) {n : Nat} (v : Vector α n) :
    (vecMapToArray f v).size = n := by
  unfold vecMapToArray; rw [Array.size_map, v.size_toArray]

private theorem vecMapToArray_all' {α β : Type} (f : α → β) (P : β → Prop) {n : Nat}
    (v : Vector α n) (hf : ∀ x, P (f x)) : Or2ArrayAll P (vecMapToArray f v) := by
  intro i hi; unfold vecMapToArray at hi ⊢; rw [Array.getElem_map]; exact hf _

theorem discoverSnapToState_wf (w : Acorn.Wire.WireInterface) (stepIdx : UInt64)
    (d : Or3DiscoverSnap w.iface.maxActions.word.toNat)
    (hEx : checkDiscoverExtra stepIdx (discoverSnapToState d) = true) :
    Or3DiscoverWellFormed w stepIdx (discoverSnapToState d) := by
  unfold checkDiscoverExtra at hEx
  simp only [Bool.and_eq_true, checkArrayAll_iff, Bool.or_eq_true, decide_eq_true_eq,
    Bool.not_eq_true', decide_eq_false_iff_not, Array.isEmpty_iff_size_eq_zero,
    beq_iff_eq] at hEx
  obtain ⟨⟨⟨⟨⟨⟨hCtrl, hCCV⟩, hIdle⟩, hHashIdle⟩, hAutChgLe⟩, hAutQRevLe⟩, hAutAdmVal⟩ := hEx
  refine
    { ctrlSize := vecMapToArray_size' _ _
      ctrlWf := ?_
      evtOSize := vecMapToArray_size' _ _
      evtONonneg := vecMapToArray_all' _ _ _ NonnegFinite64.nonneg
      evtESize := vecMapToArray_size' _ _
      evtENonneg := vecMapToArray_all' _ _ _ NonnegFinite64.nonneg
      evtGenSize := d.1.2.2.1.size_toArray
      prevPolicyPiSize := vecMapToArray_size' _ _
      prevPolicyPiNonneg := vecMapToArray_all' _ _ _ NonnegFinite64.nonneg
      trTagSize := d.2.1.1.1.1.size_toArray
      trGenSize := d.2.1.1.1.2.size_toArray
      trPredSize := d.2.1.1.2.1.size_toArray
      trLruSize := d.2.1.1.2.2.size_toArray
      naTagSize := d.2.1.2.1.1.1.size_toArray
      naGenSize := d.2.1.2.1.1.2.size_toArray
      naPredSize := d.2.1.2.1.2.1.size_toArray
      naLruSize := d.2.1.2.1.2.2.size_toArray
      ctrlChansLe := by simpa only [discoverSnapToState, List.size_toArray] using d.2.1.2.2.1.property
      ctrlChansValid := hCCV
      ctrlChansIdle := fun hLe => match hIdle with | Or.inl hN => absurd hLe hN | Or.inr h0 => h0
      activeHashIdle := fun hLe =>
        match hHashIdle with | Or.inl hN => absurd hLe hN | Or.inr h0 => h0
      autChgSize := d.2.2.2.1.1.1.size_toArray
      autChgLe := hAutChgLe
      autPTriesSize := d.2.2.2.1.1.2.size_toArray
      autQRevSize := d.2.2.2.1.2.1.size_toArray
      autQRevLe := hAutQRevLe
      autRTriesSize := d.2.2.2.1.2.2.size_toArray
      autAdmSize := d.2.2.2.2.size_toArray
      autAdmValid := hAutAdmVal
      autGenSize := d.2.2.1.2.size_toArray }
  intro i hi
  have hCi := hCtrl i hi
  unfold checkCtrlChanExtra at hCi
  simp only [Bool.and_eq_true, bne_iff_ne, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq,
    Bool.not_eq_true'] at hCi
  obtain ⟨⟨⟨⟨⟨⟨hGen, hStay⟩, hPer⟩, hEvt⟩, hE1⟩, hFast⟩, hIn⟩ := hCi
  have hNum := vecMapToArray_all' ctrlChanSnapToState
    (fun y => Nonneg64 y.stayM ∧ Nonneg64 y.stayS1 ∧ y.evtL.Finite ∧
      y.m1.Finite ∧ Nonneg64 y.s21 ∧ Nonneg64 y.s11 ∧ Nonneg64 y.w21 ∧ y.z1.Finite)
    d.1.1
    (fun x => ⟨x.1.2.2.1.nonneg, x.1.2.2.2.1.nonneg, x.2.1.2.1.finite,
      x.2.2.1.1.finite, x.2.2.1.2.1.nonneg, x.2.2.1.2.2.1.nonneg,
      x.2.2.1.2.2.2.1.nonneg, x.2.2.1.2.2.2.2.finite⟩) i hi
  refine ⟨hGen, hStay, hNum.1, hNum.2.1,
    fun hp => match hPer with | Or.inl hF => by simp [hp] at hF | Or.inr hOk => hOk,
    hEvt, hNum.2.2.1, hE1, hNum.2.2.2.1, hNum.2.2.2.2.1, hNum.2.2.2.2.2.1,
    hNum.2.2.2.2.2.2.1, hNum.2.2.2.2.2.2.2,
    fun hf => match hFast with | Or.inl hF => by simp [hf] at hF | Or.inr hOk => hOk,
    fun hiS => by
      rcases hIn with (hF | hp) | hf
      · rw [hiS] at hF; cases hF
      · exact Or.inl hp
      · exact Or.inr hf⟩

theorem nodesSnapToState_wf (w : Acorn.Wire.WireInterface) (stepIdx : UInt64)
    (n : Or3NodesSnap (nStatesFor w.iface.maxActions.word.toNat))
    (hEx : checkNodesExtra (nStatesFor w.iface.maxActions.word.toNat)
      w.iface.maxActions.word.toNat stepIdx (nodesSnapToState n) = true) :
    Or3NodesWellFormed w stepIdx (nodesSnapToState n) := by
  unfold checkNodesExtra at hEx
  simp only [Bool.and_eq_true, bne_iff_ne, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not, checkArrayAll_iff] at hEx
  obtain ⟨⟨⟨⟨hGen, hComp⟩, hInQ⟩, hInH⟩, hInE⟩ := hEx
  exact
    { graphGenNe := hGen
      compositeIdle := fun hLe => match hComp with | Or.inl hN => absurd hLe hN | Or.inr hF => hF
      graphDetHitNonneg := (nonnegFinite_iff_bits_lt _).mp ⟨n.1.1.2.2.2.1.finite, n.1.1.2.2.2.1.nonneg⟩
      nodeKeySize := n.2.1.1.1.size_toArray
      nodeGenSize := n.2.1.1.2.size_toArray
      nodeLruSize := n.2.1.2.1.size_toArray
      nodeVExpSize := vecMapToArray_size' _ _
      nodeVExpNonneg := vecMapToArray_all' _ _ _ fun x =>
        (nonnegFinite_iff_bits_lt x.value).mp ⟨x.finite, x.nonneg⟩
      nodeRVarSize := vecMapToArray_size' _ _
      nodeRVarNonneg := vecMapToArray_all' _ _ _ fun x =>
        (nonnegFinite_iff_bits_lt x.value).mp ⟨x.finite, x.nonneg⟩
      nodeInQSize := n.2.2.1.1.size_toArray
      nodeInQValid := hInQ
      nodeInHeadSize := n.2.2.1.2.size_toArray
      nodeInHeadValid := hInH
      inEdgesSize := vecMapToArray_size' _ _
      inEdgesWf := hInE }

theorem edgesSnapToState_wf (w : Acorn.Wire.WireInterface)
    (e : Or3EdgesSnap (nEdgesFor w.iface.maxActions.word.toNat) (scalCountFor w))
    (hEx : checkEdgesExtra (nStatesFor w.iface.maxActions.word.toNat) (edgesSnapToState e) = true) :
    Or3EdgesWellFormed w (edgesSnapToState e) := by
  unfold checkEdgesExtra at hEx
  simp only [Bool.and_eq_true, checkArrayAll_iff, decide_eq_true_eq] at hEx
  obtain ⟨⟨hNxt, hHas⟩, hVis⟩ := hEx
  exact
    { edgeNextSize := e.1.1.1.size_toArray
      edgeNextValid := hNxt
      edgeNextGenSize := e.1.1.2.size_toArray
      edgeHasNextSize := e.1.2.1.size_toArray
      edgeHasNextValid := hHas
      edgeDetProbSize := vecMapToArray_size' _ _
      edgeDetProbNonneg := vecMapToArray_all' _ _ _ fun x =>
        (nonnegFinite_iff_bits_lt x.value).mp ⟨x.finite, x.nonneg⟩
      edgeVisitsSize := e.1.2.2.2.1.size_toArray
      edgeVisitsValid := hVis
      edgeLastStepSize := e.1.2.2.2.2.size_toArray
      edgeR0Size := vecMapToArray_size' _ _
      edgeR0Finite := vecMapToArray_all' _ _ _ Acorn.DiagonalRtu.Finite32.finite
      edgeRVarSize := vecMapToArray_size' _ _
      edgeRVarNonneg := vecMapToArray_all' _ _ _ fun x =>
        (nonnegFinite_iff_bits_lt x.value).mp ⟨x.finite, x.nonneg⟩
      edgeQ0Size := vecMapToArray_size' _ _
      edgeQ0Finite := vecMapToArray_all' _ _ _ Acorn.DiagonalRtu.Finite32.finite
      edgeRsSize := vecMapToArray_size' _ _
      edgeRsFinite := vecMapToArray_all' _ _ _ Acorn.DiagonalRtu.Finite32.finite
      edgeQsSize := vecMapToArray_size' _ _
      edgeQsFinite := vecMapToArray_all' _ _ _ Acorn.DiagonalRtu.Finite32.finite }

theorem fifoSnapToState_wf (w : Acorn.Wire.WireInterface)
    (f : Or3FifoSnap (scalCountFor w))
    (hEx : checkFifoExtra (nStatesFor w.iface.maxActions.word.toNat)
      w.iface.maxActions.word.toNat (fifoSnapToState f) = true) :
    Or3FifoWellFormed w (fifoSnapToState f) := by
  unfold checkFifoExtra at hEx
  simp only [Bool.and_eq_true, checkArrayAll_iff, decide_eq_true_eq, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not] at hEx
  obtain ⟨⟨⟨⟨⟨⟨hQ, hH⟩, hT⟩, hC⟩, hPN⟩, hPA⟩, hIdle⟩ := hEx
  exact
    { fifoQSize := f.1.1.2.size_toArray
      fifoQValid := hQ
      fifoHeadLt := hH
      fifoTailLt := hT
      fifoCountLe := hC
      prevNodeLt := hPN
      prevActLt := hPA
      hasPrevIdle := fun hLe => match hIdle with | Or.inl hN => absurd hLe hN | Or.inr hF => hF
      prevScalSize := vecMapToArray_size' _ _
      prevScalFinite := vecMapToArray_all' _ _ _ Acorn.DiagonalRtu.Finite32.finite }

@[expose, noinline] def or3AdmitRawSnap (w : Acorn.Wire.WireInterface) (raw : Or3RawSnap w) :
    Option { s : Or3State // Or3WellFormed w s } :=
  let st := or3RawSnapToState w raw
  let a := w.iface.maxActions.word.toNat
  let ns := nStatesFor a
  let stepIdx := st.fifo.stepIdx
  if hD : checkDiscoverExtra stepIdx st.disc = true then
    if hN : checkNodesExtra ns a stepIdx st.nodes = true then
      if hE : checkEdgesExtra ns st.edges = true then
        if hF : checkFifoExtra ns a st.fifo = true then
          some ⟨st,
            { discWf := discoverSnapToState_wf w stepIdx raw.1.1 hD
              nodesWf := nodesSnapToState_wf w stepIdx raw.1.2 hN
              edgesWf := edgesSnapToState_wf w raw.2.1 hE
              fifoWf := fifoSnapToState_wf w raw.2.2 hF }⟩
        else none
      else none
    else none
  else none

private theorem vecMap_ofFn_eq' {α β : Type} (f : α → β) (arr : Array β) (n : Nat)
    (hSz : arr.size = n) (g : (i : Fin n) → α)
    (hfg : ∀ (i : Fin n), f (g i) = arr[i.val]'(hSz.symm ▸ i.isLt)) :
    vecMapToArray f (Vector.ofFn g) = arr := by
  apply Array.ext
  · rw [vecMapToArray_size', hSz]
  · intro i hi1 hi2
    have hiN : i < n := by omega
    have hEq1 : (vecMapToArray f (Vector.ofFn g))[i]'hi1 = f (g ⟨i, hiN⟩) := by
      simp only [vecMapToArray, Array.getElem_map, Vector.getElem_toArray, Vector.getElem_ofFn]
    rw [hEq1]; exact hfg ⟨i, hiN⟩

private theorem or3RawSnapToState_stateToRawSnap (w : Acorn.Wire.WireInterface)
    (s : { s : Or3State // Or3WellFormed w s }) :
    or3RawSnapToState w (or3StateToRawSnap w s) = s.val := by
  rcases s with ⟨⟨d, n, e, f⟩, hWf⟩
  have hDisc : discoverSnapToState (discoverStateToSnap w f.stepIdx d hWf.discWf) = d := by
    cases d
    unfold discoverSnapToState discoverStateToSnap; dsimp only; congr 1
    · exact vecMap_ofFn_eq' ctrlChanSnapToState _ _ hWf.discWf.ctrlSize _ (fun _ => rfl)
    · exact vecMap_ofFn_eq' NonnegFinite64.value _ _ hWf.discWf.evtOSize _ (fun _ => rfl)
    · exact vecMap_ofFn_eq' NonnegFinite64.value _ _ hWf.discWf.evtESize _ (fun _ => rfl)
    · exact vecMap_ofFn_eq' NonnegFinite64.value _ _ hWf.discWf.prevPolicyPiSize _ (fun _ => rfl)
  have hNodes : nodesSnapToState (nodesStateToSnap w f.stepIdx n hWf.nodesWf) = n := by
    cases n
    unfold nodesSnapToState nodesStateToSnap; dsimp only; congr 1
    · exact vecMap_ofFn_eq' NonnegFinite32.value _ _ hWf.nodesWf.nodeVExpSize _ (fun _ => rfl)
    · exact vecMap_ofFn_eq' NonnegFinite32.value _ _ hWf.nodesWf.nodeRVarSize _ (fun _ => rfl)
    · exact vecMap_ofFn_eq' inEdgeSnapToState _ _ hWf.nodesWf.inEdgesSize _ (fun _ => rfl)
  have hEdges : edgesSnapToState (edgesStateToSnap w e hWf.edgesWf) = e := by
    cases e
    unfold edgesSnapToState edgesStateToSnap; dsimp only; congr 1
    · exact vecMap_ofFn_eq' NonnegFinite32.value _ _ hWf.edgesWf.edgeDetProbSize _ (fun _ => rfl)
    · exact vecMap_ofFn_eq' Acorn.DiagonalRtu.Finite32.value _ _ hWf.edgesWf.edgeR0Size _ (fun _ => rfl)
    · exact vecMap_ofFn_eq' NonnegFinite32.value _ _ hWf.edgesWf.edgeRVarSize _ (fun _ => rfl)
    · exact vecMap_ofFn_eq' Acorn.DiagonalRtu.Finite32.value _ _ hWf.edgesWf.edgeQ0Size _ (fun _ => rfl)
    · exact vecMap_ofFn_eq' Acorn.DiagonalRtu.Finite32.value _ _ hWf.edgesWf.edgeRsSize _ (fun _ => rfl)
    · exact vecMap_ofFn_eq' Acorn.DiagonalRtu.Finite32.value _ _ hWf.edgesWf.edgeQsSize _ (fun _ => rfl)
  have hFifo : fifoSnapToState (fifoStateToSnap w f hWf.fifoWf) = f := by
    cases f
    unfold fifoSnapToState fifoStateToSnap; dsimp only; congr 1
    exact vecMap_ofFn_eq' Acorn.DiagonalRtu.Finite32.value _ _ hWf.fifoWf.prevScalSize _ (fun _ => rfl)
  unfold or3RawSnapToState or3StateToRawSnap; dsimp only
  rw [hDisc, hNodes, hEdges, hFifo]

private theorem checkDiscoverExtra_of_wf (w : Acorn.Wire.WireInterface) (stepIdx : UInt64)
    (d : Or3DiscoverState) (hWf : Or3DiscoverWellFormed w stepIdx d) :
    checkDiscoverExtra stepIdx d = true := by
  unfold checkDiscoverExtra
  simp only [Bool.and_eq_true, checkArrayAll_iff, Bool.or_eq_true, decide_eq_true_eq,
    Bool.not_eq_true', decide_eq_false_iff_not, Array.isEmpty_iff_size_eq_zero, beq_iff_eq]
  refine ⟨⟨⟨⟨⟨⟨?_, hWf.ctrlChansValid⟩, ?_⟩, ?_⟩, hWf.autChgLe⟩, hWf.autQRevLe⟩, hWf.autAdmValid⟩
  · intro i hi
    have hCi := hWf.ctrlWf i hi
    unfold checkCtrlChanExtra
    simp only [Bool.and_eq_true, bne_iff_ne, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq,
      Bool.not_eq_true']
    refine ⟨⟨⟨⟨⟨⟨hCi.1, hCi.2.1⟩, ?_⟩, hCi.2.2.2.2.2.1⟩, hCi.2.2.2.2.2.2.2.1⟩, ?_⟩, ?_⟩
    · cases hp : d.ctrl[i].persistent
      · exact Or.inl rfl
      · exact Or.inr (hCi.2.2.2.2.1 hp)
    · cases hf : d.ctrl[i].fastCtrl
      · exact Or.inl rfl
      · exact Or.inr (hCi.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hf)
    · cases hiS : d.ctrl[i].inState
      · exact Or.inl (Or.inl rfl)
      · rcases hCi.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hiS with hp | hf
        · exact Or.inl (Or.inr hp)
        · exact Or.inr hf
  · by_cases hLe : stepIdx.toNat ≤ or3MinEvalSeen
    · exact Or.inr (hWf.ctrlChansIdle hLe)
    · exact Or.inl hLe
  · by_cases hLe : stepIdx.toNat ≤ or3MinEvalSeen
    · exact Or.inr (hWf.activeHashIdle hLe)
    · exact Or.inl hLe

private theorem checkNodesExtra_of_wf (w : Acorn.Wire.WireInterface) (stepIdx : UInt64)
    (n : Or3GraphNodes) (hWf : Or3NodesWellFormed w stepIdx n) :
    checkNodesExtra (nStatesFor w.iface.maxActions.word.toNat)
      w.iface.maxActions.word.toNat stepIdx n = true := by
  unfold checkNodesExtra
  simp only [Bool.and_eq_true, bne_iff_ne, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not, checkArrayAll_iff]
  refine ⟨⟨⟨⟨hWf.graphGenNe, ?_⟩, hWf.nodeInQValid⟩, hWf.nodeInHeadValid⟩, hWf.inEdgesWf⟩
  by_cases hLe : stepIdx.toNat ≤ or3MinEvalSeen
  · exact Or.inr (hWf.compositeIdle hLe)
  · exact Or.inl hLe

private theorem checkEdgesExtra_of_wf (w : Acorn.Wire.WireInterface)
    (e : Or3GraphEdges) (hWf : Or3EdgesWellFormed w e) :
    checkEdgesExtra (nStatesFor w.iface.maxActions.word.toNat) e = true := by
  unfold checkEdgesExtra
  simp only [Bool.and_eq_true, checkArrayAll_iff, decide_eq_true_eq]
  exact ⟨⟨hWf.edgeNextValid, hWf.edgeHasNextValid⟩, hWf.edgeVisitsValid⟩

private theorem checkFifoExtra_of_wf (w : Acorn.Wire.WireInterface)
    (f : Or3FifoAndPrev) (hWf : Or3FifoWellFormed w f) :
    checkFifoExtra (nStatesFor w.iface.maxActions.word.toNat)
      w.iface.maxActions.word.toNat f = true := by
  unfold checkFifoExtra
  simp only [Bool.and_eq_true, checkArrayAll_iff, decide_eq_true_eq, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not]
  refine ⟨⟨⟨⟨⟨⟨hWf.fifoQValid, hWf.fifoHeadLt⟩, hWf.fifoTailLt⟩, hWf.fifoCountLe⟩,
    hWf.prevNodeLt⟩, hWf.prevActLt⟩, ?_⟩
  by_cases hLe : f.stepIdx.toNat ≤ or3MinEvalSeen
  · exact Or.inr (hWf.hasPrevIdle hLe)
  · exact Or.inl hLe

private theorem or3AdmitRawSnap_inverse (w : Acorn.Wire.WireInterface)
    (s : { s : Or3State // Or3WellFormed w s }) :
    or3AdmitRawSnap w (or3StateToRawSnap w s) = some s := by
  unfold or3AdmitRawSnap
  have hEq := or3RawSnapToState_stateToRawSnap w s
  dsimp only
  have hD : checkDiscoverExtra (or3RawSnapToState w (or3StateToRawSnap w s)).fifo.stepIdx
      (or3RawSnapToState w (or3StateToRawSnap w s)).disc = true := by
    rw [hEq]; exact checkDiscoverExtra_of_wf w s.val.fifo.stepIdx s.val.disc s.property.discWf
  have hN : checkNodesExtra (nStatesFor w.iface.maxActions.word.toNat)
      w.iface.maxActions.word.toNat
      (or3RawSnapToState w (or3StateToRawSnap w s)).fifo.stepIdx
      (or3RawSnapToState w (or3StateToRawSnap w s)).nodes = true := by
    rw [hEq]; exact checkNodesExtra_of_wf w s.val.fifo.stepIdx s.val.nodes s.property.nodesWf
  have hE : checkEdgesExtra (nStatesFor w.iface.maxActions.word.toNat)
      (or3RawSnapToState w (or3StateToRawSnap w s)).edges = true := by
    rw [hEq]; exact checkEdgesExtra_of_wf w s.val.edges s.property.edgesWf
  have hF : checkFifoExtra (nStatesFor w.iface.maxActions.word.toNat)
      w.iface.maxActions.word.toNat
      (or3RawSnapToState w (or3StateToRawSnap w s)).fifo = true := by
    rw [hEq]; exact checkFifoExtra_of_wf w s.val.fifo s.property.fifoWf
  simp only [hD, hN, hE, hF, ↓reduceDIte]
  exact congrArg some (Subtype.ext hEq)

private theorem or3AdmitRawSnap_packed (w : Acorn.Wire.WireInterface) (raw : Or3RawSnap w)
    (s : { s : Or3State // Or3WellFormed w s })
    (h : or3AdmitRawSnap w raw = some s) :
    or3StateToRawSnap w s = raw := by
  unfold or3AdmitRawSnap at h
  dsimp only at h
  split at h
  · split at h
    · split at h
      · split at h
        · cases h
          rcases raw with ⟨⟨⟨⟨vCtrl, ⟨⟨vEO, vEE⟩, vEG, vPi⟩⟩,
            ⟨⟨⟨⟨vTT, vTG⟩, vTP, vTL⟩, ⟨⟨⟨vNT, vNG⟩, vNP, vNL⟩, ⟨ccL, hccL⟩, aHash⟩⟩,
             ⟨⟨evOvf, vAGen⟩, ⟨⟨⟨vAChg, vAPT⟩, vAQR, vART⟩, vAAdm⟩⟩⟩⟩,
            ⟨⟨⟨gG, cCE, cC, ⟨gH, hgHF, hgHN⟩, gS⟩, dNE, dGR, dPB⟩,
             ⟨⟨⟨vNK, vNGen⟩, vNLru, vNV, vNR⟩, ⟨⟨vNQ, vNH⟩, vIE⟩⟩⟩⟩,
            ⟨⟨⟨⟨vEN, vENG⟩, vEH, vED, vEV, vEL⟩, ⟨⟨vER0, vERV, vEQ0⟩, vERs, vEQs⟩⟩,
             ⟨⟨⟨sIdx, vFQ⟩, fH, fT, fC⟩, ⟨hPN, pN, pNG, pA⟩, vPS⟩⟩⟩
          unfold or3StateToRawSnap or3RawSnapToState
          unfold discoverStateToSnap discoverSnapToState nodesStateToSnap nodesSnapToState
          unfold edgesStateToSnap edgesSnapToState fifoStateToSnap fifoSnapToState
          dsimp only
          refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
          · refine Prod.ext (Prod.ext ?_ (Prod.ext (Prod.ext ?_ ?_) (Prod.ext (Vector.ext fun _ _ => rfl) ?_)))
              (Prod.ext
                (Prod.ext (Prod.ext (Prod.ext (Vector.ext fun _ _ => rfl) (Vector.ext fun _ _ => rfl))
                    (Prod.ext (Vector.ext fun _ _ => rfl) (Vector.ext fun _ _ => rfl)))
                  (Prod.ext (Prod.ext (Prod.ext (Vector.ext fun _ _ => rfl) (Vector.ext fun _ _ => rfl))
                      (Prod.ext (Vector.ext fun _ _ => rfl) (Vector.ext fun _ _ => rfl)))
                    (Prod.ext (Subtype.ext rfl) rfl)))
                (Prod.ext (Prod.ext rfl (Vector.ext fun _ _ => rfl))
                  (Prod.ext
                    (Prod.ext (Prod.ext (Vector.ext fun _ _ => rfl) (Vector.ext fun _ _ => rfl))
                      (Prod.ext (Vector.ext fun _ _ => rfl) (Vector.ext fun _ _ => rfl)))
                    (Vector.ext fun _ _ => rfl))))
            · apply Vector.ext; intro i hi
              unfold vecMapToArray ctrlChanToSnap ctrlChanSnapToState zStatsToSnap
              simp only [Vector.getElem_ofFn, Array.getElem_map, Vector.getElem_toArray]
            · apply Vector.ext; intro i hi
              simp only [Vector.getElem_ofFn, vecMapToArray, Array.getElem_map, Vector.getElem_toArray]
            · apply Vector.ext; intro i hi
              simp only [Vector.getElem_ofFn, vecMapToArray, Array.getElem_map, Vector.getElem_toArray]
            · apply Vector.ext; intro i hi
              simp only [Vector.getElem_ofFn, vecMapToArray, Array.getElem_map, Vector.getElem_toArray]
          · refine Prod.ext rfl
              (Prod.ext
                (Prod.ext (Prod.ext (Vector.ext fun _ _ => rfl) (Vector.ext fun _ _ => rfl))
                  (Prod.ext (Vector.ext fun _ _ => rfl) (Prod.ext ?_ ?_)))
                (Prod.ext (Prod.ext (Vector.ext fun _ _ => rfl) (Vector.ext fun _ _ => rfl)) ?_))
            · apply Vector.ext; intro i hi
              simp only [Vector.getElem_ofFn, vecMapToArray, Array.getElem_map, Vector.getElem_toArray]
            · apply Vector.ext; intro i hi
              simp only [Vector.getElem_ofFn, vecMapToArray, Array.getElem_map, Vector.getElem_toArray]
            · apply Vector.ext; intro i hi
              unfold vecMapToArray inEdgeSnapToState
              simp only [Vector.getElem_ofFn, Array.getElem_map, Vector.getElem_toArray]
          · refine Prod.ext
              (Prod.ext (Prod.ext (Vector.ext fun _ _ => rfl) (Vector.ext fun _ _ => rfl))
                (Prod.ext (Vector.ext fun _ _ => rfl)
                  (Prod.ext ?_ (Prod.ext (Vector.ext fun _ _ => rfl) (Vector.ext fun _ _ => rfl)))))
              (Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) (Prod.ext ?_ ?_))
            · apply Vector.ext; intro i hi
              simp only [Vector.getElem_ofFn, vecMapToArray, Array.getElem_map, Vector.getElem_toArray]
            · apply Vector.ext; intro i hi
              simp only [Vector.getElem_ofFn, vecMapToArray, Array.getElem_map, Vector.getElem_toArray]
            · apply Vector.ext; intro i hi
              simp only [Vector.getElem_ofFn, vecMapToArray, Array.getElem_map, Vector.getElem_toArray]
            · apply Vector.ext; intro i hi
              simp only [Vector.getElem_ofFn, vecMapToArray, Array.getElem_map, Vector.getElem_toArray]
            · apply Vector.ext; intro i hi
              simp only [Vector.getElem_ofFn, vecMapToArray, Array.getElem_map, Vector.getElem_toArray]
            · apply Vector.ext; intro i hi
              simp only [Vector.getElem_ofFn, vecMapToArray, Array.getElem_map, Vector.getElem_toArray]
          · refine Prod.ext (Prod.ext (Prod.ext rfl (Vector.ext fun _ _ => rfl)) rfl)
              (Prod.ext rfl ?_)
            apply Vector.ext; intro i hi
            simp only [Vector.getElem_ofFn, vecMapToArray, Array.getElem_map, Vector.getElem_toArray]
        · contradiction
      · contradiction
    · contradiction
  · contradiction

@[expose, noinline] def or3StateFormat (w : Acorn.Wire.WireInterface) :
    Checkpoint.Format { s : Or3State // Or3WellFormed w s } :=
  (or3RawSnapFormat w).filterMap (or3AdmitRawSnap w) (or3StateToRawSnap w)

private def or3ZStatsFormat_be : or2ZStatsFormat.BoundedExact :=
  Checkpoint.Format.pair_boundedExact (finite64Format_boundedExact.named 1)
    (Checkpoint.Format.pair_boundedExact (nonnegFinite64Format_boundedExact.named 2)
      (Checkpoint.Format.pair_boundedExact (nonnegFinite64Format_boundedExact.named 3)
        (Checkpoint.Format.pair_boundedExact (nonnegFinite64Format_boundedExact.named 4)
          (finite64Format_boundedExact.named 5))))

private def or3CtrlChanSnapFormat_be : or3CtrlChanSnapFormat.BoundedExact :=
  let u32 := Checkpoint.Format.ofCodecBounded Checkpoint.u32Codec_boundedCanonical
  let u64 := Checkpoint.Format.ofCodecBounded Checkpoint.u64Codec_boundedCanonical
  let b := Checkpoint.Format.bool_boundedExact
  let nn64 := nonnegFinite64Format_boundedExact
  let f64 := finite64Format_boundedExact
  let p1 := Checkpoint.Format.pair_boundedExact (u32.named 1)
    (Checkpoint.Format.pair_boundedExact (u64.named 2)
      (Checkpoint.Format.pair_boundedExact (nn64.named 3)
        (Checkpoint.Format.pair_boundedExact (nn64.named 4) (b.named 5))))
  let p2 := Checkpoint.Format.pair_boundedExact
    ((Checkpoint.Format.pair_boundedExact (u64.named 1)
      (Checkpoint.Format.pair_boundedExact (f64.named 2)
        (Checkpoint.Format.pair_boundedExact (b.named 3) (u64.named 4)))).named 1)
    ((Checkpoint.Format.pair_boundedExact (or3ZStatsFormat_be.named 1)
      ((Checkpoint.Format.pair_boundedExact (b.named 1) (b.named 2)).named 2)).named 2)
  Checkpoint.Format.pair_boundedExact (p1.named 1) (p2.named 2)

private def or3DiscoverSnapFormat_be (actCount : Nat) :
    (or3DiscoverSnapFormat actCount).BoundedExact :=
  let nEvt := cMax * actCount
  let u16 := Checkpoint.Format.ofCodecBounded Checkpoint.u16Codec_boundedCanonical
  let u32 := Checkpoint.Format.ofCodecBounded Checkpoint.u32Codec_boundedCanonical
  let u64 := Checkpoint.Format.ofCodecBounded Checkpoint.u64Codec_boundedCanonical
  let nn64 := nonnegFinite64Format_boundedExact
  let p1 : (or3DiscPart1Format actCount).BoundedExact :=
    Checkpoint.Format.pair_boundedExact
      ((Checkpoint.Format.vector_boundedExact or3CtrlChanSnapFormat_be cMax).named 1)
      ((Checkpoint.Format.pair_boundedExact
        ((Checkpoint.Format.pair_boundedExact
          ((Checkpoint.Format.vector_boundedExact nn64 nEvt).named 1)
          ((Checkpoint.Format.vector_boundedExact nn64 nEvt).named 2)).named 1)
        ((Checkpoint.Format.pair_boundedExact
          ((Checkpoint.Format.vector_boundedExact u32 nEvt).named 1)
          ((Checkpoint.Format.vector_boundedExact nn64 actCount).named 2)).named 2)).named 2)
  let trBe := Checkpoint.Format.pair_boundedExact
    ((Checkpoint.Format.pair_boundedExact
      ((Checkpoint.Format.vector_boundedExact u32 trCells).named 1)
      ((Checkpoint.Format.vector_boundedExact u32 trCells).named 2)).named 1)
    ((Checkpoint.Format.pair_boundedExact
      ((Checkpoint.Format.vector_boundedExact u64 trCells).named 1)
      ((Checkpoint.Format.vector_boundedExact u64 trCells).named 2)).named 2)
  let naBe := Checkpoint.Format.pair_boundedExact
    ((Checkpoint.Format.pair_boundedExact
      ((Checkpoint.Format.vector_boundedExact u32 naCells).named 1)
      ((Checkpoint.Format.vector_boundedExact u32 naCells).named 2)).named 1)
    ((Checkpoint.Format.pair_boundedExact
      ((Checkpoint.Format.vector_boundedExact u64 naCells).named 1)
      ((Checkpoint.Format.vector_boundedExact u64 naCells).named 2)).named 2)
  let u8 := Checkpoint.Format.byte_boundedExact
  let p2 : or3DiscPart2Format.BoundedExact :=
    Checkpoint.Format.pair_boundedExact (trBe.named 1)
      ((Checkpoint.Format.pair_boundedExact (naBe.named 1)
        ((Checkpoint.Format.pair_boundedExact
          ((Checkpoint.Format.boundedList_boundedExact u16 cMax (by decide)).named 1)
          (u64.named 2)).named 2)).named 2)
  let autBe : (or3DiscAutFormat actCount).BoundedExact :=
    Checkpoint.Format.pair_boundedExact
      ((Checkpoint.Format.pair_boundedExact
        (Checkpoint.Format.bool_boundedExact.named 1)
        ((Checkpoint.Format.vector_boundedExact u32 cMax).named 2)).named 1)
      ((Checkpoint.Format.pair_boundedExact
        ((Checkpoint.Format.pair_boundedExact
          ((Checkpoint.Format.pair_boundedExact
            ((Checkpoint.Format.vector_boundedExact u16 nEvt).named 1)
            ((Checkpoint.Format.vector_boundedExact u16 nEvt).named 2)).named 1)
          ((Checkpoint.Format.pair_boundedExact
            ((Checkpoint.Format.vector_boundedExact u16 nEvt).named 1)
            ((Checkpoint.Format.vector_boundedExact u16 nEvt).named 2)).named 2)).named 1)
        ((Checkpoint.Format.vector_boundedExact u8 nEvt).named 2)).named 2)
  Checkpoint.Format.pair_boundedExact (p1.named 1)
    ((Checkpoint.Format.pair_boundedExact (p2.named 1) (autBe.named 2)).named 2)

private def or3InEdgeSnapFormat_be : or3InEdgeSnapFormat.BoundedExact :=
  let u16 := Checkpoint.Format.ofCodecBounded Checkpoint.u16Codec_boundedCanonical
  let u32 := Checkpoint.Format.ofCodecBounded Checkpoint.u32Codec_boundedCanonical
  Checkpoint.Format.pair_boundedExact (u16.named 1)
    (Checkpoint.Format.pair_boundedExact (u16.named 2) (u32.named 3))

private def or3NodesSnapFormat_be (ns : Nat) : (or3NodesSnapFormat ns).BoundedExact :=
  let u32 := Checkpoint.Format.ofCodecBounded Checkpoint.u32Codec_boundedCanonical
  let u64 := Checkpoint.Format.ofCodecBounded Checkpoint.u64Codec_boundedCanonical
  let u8 := Checkpoint.Format.byte_boundedExact
  let nn32 := nonnegFinite32Format_boundedExact
  let hdrBe : or3NodesHdrFormat.BoundedExact :=
    Checkpoint.Format.pair_boundedExact
      ((Checkpoint.Format.pair_boundedExact (u32.named 1)
        (Checkpoint.Format.pair_boundedExact (u64.named 2)
          (Checkpoint.Format.pair_boundedExact (Checkpoint.Format.bool_boundedExact.named 3)
            (Checkpoint.Format.pair_boundedExact (nn32.named 4) (u64.named 5))))).named 1)
      ((Checkpoint.Format.pair_boundedExact (u64.named 1)
        (Checkpoint.Format.pair_boundedExact (u64.named 2) (u64.named 3))).named 2)
  let v1Be := Checkpoint.Format.pair_boundedExact
    ((Checkpoint.Format.pair_boundedExact
      ((Checkpoint.Format.vector_boundedExact u64 ns).named 1)
      ((Checkpoint.Format.vector_boundedExact u32 ns).named 2)).named 1)
    ((Checkpoint.Format.pair_boundedExact
      ((Checkpoint.Format.vector_boundedExact u64 ns).named 1)
      ((Checkpoint.Format.pair_boundedExact
        ((Checkpoint.Format.vector_boundedExact nn32 ns).named 1)
        ((Checkpoint.Format.vector_boundedExact nn32 ns).named 2)).named 2)).named 2)
  let v2Be := Checkpoint.Format.pair_boundedExact
    ((Checkpoint.Format.pair_boundedExact
      ((Checkpoint.Format.vector_boundedExact u8 ns).named 1)
      ((Checkpoint.Format.vector_boundedExact u8 ns).named 2)).named 1)
    ((Checkpoint.Format.vector_boundedExact or3InEdgeSnapFormat_be (ns * inDeg)).named 2)
  Checkpoint.Format.pair_boundedExact (hdrBe.named 1)
    ((Checkpoint.Format.pair_boundedExact (v1Be.named 1) (v2Be.named 2)).named 2)

private def or3EdgesSnapFormat_be (ne scalCount : Nat) :
    (or3EdgesSnapFormat ne scalCount).BoundedExact :=
  let u16 := Checkpoint.Format.ofCodecBounded Checkpoint.u16Codec_boundedCanonical
  let u32 := Checkpoint.Format.ofCodecBounded Checkpoint.u32Codec_boundedCanonical
  let u64 := Checkpoint.Format.ofCodecBounded Checkpoint.u64Codec_boundedCanonical
  let u8 := Checkpoint.Format.byte_boundedExact
  let f32 := Acorn.DiagonalRtu.finite32Format_boundedExact
  let nn32 := nonnegFinite32Format_boundedExact
  let mBe : (or3EdgesMetaFormat ne).BoundedExact :=
    Checkpoint.Format.pair_boundedExact
      ((Checkpoint.Format.pair_boundedExact
        ((Checkpoint.Format.vector_boundedExact u16 ne).named 1)
        ((Checkpoint.Format.vector_boundedExact u32 ne).named 2)).named 1)
      ((Checkpoint.Format.pair_boundedExact
        ((Checkpoint.Format.vector_boundedExact u8 ne).named 1)
        ((Checkpoint.Format.pair_boundedExact
          ((Checkpoint.Format.vector_boundedExact nn32 ne).named 1)
          ((Checkpoint.Format.pair_boundedExact
            ((Checkpoint.Format.vector_boundedExact u8 ne).named 1)
            ((Checkpoint.Format.vector_boundedExact u64 ne).named 2)).named 2)).named 2)).named 2)
  let vBe : (or3EdgesValFormat ne scalCount).BoundedExact :=
    Checkpoint.Format.pair_boundedExact
      ((Checkpoint.Format.pair_boundedExact
        ((Checkpoint.Format.vector_boundedExact f32 ne).named 1)
        ((Checkpoint.Format.pair_boundedExact
          ((Checkpoint.Format.vector_boundedExact nn32 ne).named 1)
          ((Checkpoint.Format.vector_boundedExact f32 ne).named 2)).named 2)).named 1)
      ((Checkpoint.Format.pair_boundedExact
        ((Checkpoint.Format.vector_boundedExact f32 (ne * scalCount)).named 1)
        ((Checkpoint.Format.vector_boundedExact f32 (ne * scalCount)).named 2)).named 2)
  Checkpoint.Format.pair_boundedExact (mBe.named 1) (vBe.named 2)

private def or3FifoSnapFormat_be (scalCount : Nat) :
    (or3FifoSnapFormat scalCount).BoundedExact :=
  let u16 := Checkpoint.Format.ofCodecBounded Checkpoint.u16Codec_boundedCanonical
  let u32 := Checkpoint.Format.ofCodecBounded Checkpoint.u32Codec_boundedCanonical
  let u64 := Checkpoint.Format.ofCodecBounded Checkpoint.u64Codec_boundedCanonical
  let hdrBe := Checkpoint.Format.pair_boundedExact
    ((Checkpoint.Format.pair_boundedExact (u64.named 1)
      ((Checkpoint.Format.vector_boundedExact u16 qCap).named 2)).named 1)
    ((Checkpoint.Format.pair_boundedExact (u32.named 1)
      (Checkpoint.Format.pair_boundedExact (u32.named 2) (u32.named 3))).named 2)
  let prevBe := Checkpoint.Format.pair_boundedExact
    ((Checkpoint.Format.pair_boundedExact (Checkpoint.Format.bool_boundedExact.named 1)
      (Checkpoint.Format.pair_boundedExact (u16.named 2)
        (Checkpoint.Format.pair_boundedExact (u32.named 3) (u32.named 4)))).named 1)
    ((Checkpoint.Format.vector_boundedExact
      Acorn.DiagonalRtu.finite32Format_boundedExact scalCount).named 2)
  Checkpoint.Format.pair_boundedExact (hdrBe.named 1) (prevBe.named 2)

def or3StateFormat_boundedExact (w : Acorn.Wire.WireInterface) :
    (or3StateFormat w).BoundedExact :=
  let a := w.iface.maxActions.word.toNat
  let s := scalCountFor w
  let ns := nStatesFor a
  let ne := nEdgesFor a
  let rawBe : (or3RawSnapFormat w).BoundedExact :=
    Checkpoint.Format.pair_boundedExact
      ((Checkpoint.Format.pair_boundedExact
        ((or3DiscoverSnapFormat_be a).named 1)
        ((or3NodesSnapFormat_be ns).named 2)).named 1)
      ((Checkpoint.Format.pair_boundedExact
        ((or3EdgesSnapFormat_be ne s).named 1)
        ((or3FifoSnapFormat_be s).named 2)).named 2)
  Checkpoint.Format.filterMap_boundedExact rawBe
    (or3AdmitRawSnap_inverse w)
    (or3AdmitRawSnap_packed w)
    0x4f52335354415431

@[expose] def or3MaxPayloadBytes (w : Acorn.Wire.WireInterface) : Nat :=
  let a := w.iface.maxActions.word.toNat
  let s := scalCountFor w
  let ns := nStatesFor a
  let ne := nEdgesFor a
  4772961 + 14856 * a + 158 * ns + 32 * ne + 8 * ne * s + 4 * s

private theorem or3DiscoverSnapFormat_maxBytes (a : Nat) :
    (or3DiscoverSnapFormat_be a).bounds.maxBytes = 4770833 + 14856 * a := by
  have hCtrl : or3CtrlChanSnapFormat_be.bounds.maxBytes = 96 := by
    change (4 + (8 + (nonnegFinite64Format_boundedExact.bounds.maxBytes +
        (nonnegFinite64Format_boundedExact.bounds.maxBytes + 1)))) +
      ((8 + (finite64Format_boundedExact.bounds.maxBytes + (1 + 8))) +
       ((finite64Format_boundedExact.bounds.maxBytes +
         (nonnegFinite64Format_boundedExact.bounds.maxBytes +
          (nonnegFinite64Format_boundedExact.bounds.maxBytes +
           (nonnegFinite64Format_boundedExact.bounds.maxBytes +
            finite64Format_boundedExact.bounds.maxBytes)))) + (1 + 1))) = 96
    rw [finite64Format_maxBytes, nonnegFinite64Format_maxBytes]
  have hDef :
      (or3DiscoverSnapFormat_be a).bounds.maxBytes =
        (512 * or3CtrlChanSnapFormat_be.bounds.maxBytes +
          ((512 * a * nonnegFinite64Format_boundedExact.bounds.maxBytes +
            512 * a * nonnegFinite64Format_boundedExact.bounds.maxBytes) +
           (512 * a * 4 + a * nonnegFinite64Format_boundedExact.bounds.maxBytes))) +
        ((((65536 * 4 + 65536 * 4) + (65536 * 8 + 65536 * 8)) +
          (((131072 * 4 + 131072 * 4) + (131072 * 8 + 131072 * 8)) +
           ((8 + 512 * 2) + 8))) +
         ((1 + 512 * 4) +
          (((512 * a * 2 + 512 * a * 2) + (512 * a * 2 + 512 * a * 2)) + 512 * a * 1))) := rfl
  rw [hDef, hCtrl, nonnegFinite64Format_maxBytes]
  omega

private theorem or3NodesSnapFormat_maxBytes (ns : Nat) :
    (or3NodesSnapFormat_be ns).bounds.maxBytes = 49 + 158 * ns := by
  have hDef :
      (or3NodesSnapFormat_be ns).bounds.maxBytes =
        ((4 + (8 + (1 + (nonnegFinite32Format_boundedExact.bounds.maxBytes + 8)))) +
         (8 + (8 + 8))) +
        (((ns * 8 + ns * 4) +
          (ns * 8 + (ns * nonnegFinite32Format_boundedExact.bounds.maxBytes +
            ns * nonnegFinite32Format_boundedExact.bounds.maxBytes))) +
         ((ns * 1 + ns * 1) + ns * 16 * (2 + (2 + 4)))) := rfl
  rw [hDef, nonnegFinite32Format_maxBytes]
  omega

private theorem or3EdgesSnapFormat_maxBytes (ne s : Nat) :
    (or3EdgesSnapFormat_be ne s).bounds.maxBytes = 32 * ne + 8 * ne * s := by
  have hDef :
      (or3EdgesSnapFormat_be ne s).bounds.maxBytes =
        ((ne * 2 + ne * 4) +
          (ne * 1 + (ne * nonnegFinite32Format_boundedExact.bounds.maxBytes +
            (ne * 1 + ne * 8)))) +
        ((ne * Acorn.DiagonalRtu.finite32Format_boundedExact.bounds.maxBytes +
          (ne * nonnegFinite32Format_boundedExact.bounds.maxBytes +
           ne * Acorn.DiagonalRtu.finite32Format_boundedExact.bounds.maxBytes)) +
         (ne * s * Acorn.DiagonalRtu.finite32Format_boundedExact.bounds.maxBytes +
          ne * s * Acorn.DiagonalRtu.finite32Format_boundedExact.bounds.maxBytes)) := rfl
  rw [hDef, Acorn.DiagonalRtu.finite32Format_maxBytes, nonnegFinite32Format_maxBytes]
  have h8 : 8 * ne * s = 8 * (ne * s) := Nat.mul_assoc 8 ne s
  rw [h8]; omega

private theorem or3FifoSnapFormat_maxBytes (s : Nat) :
    (or3FifoSnapFormat_be s).bounds.maxBytes = 2079 + 4 * s := by
  have hDef :
      (or3FifoSnapFormat_be s).bounds.maxBytes =
        ((8 + 1024 * 2) + (4 + (4 + 4))) +
        ((1 + (2 + (4 + 4))) + s * Acorn.DiagonalRtu.finite32Format_boundedExact.bounds.maxBytes) := rfl
  rw [hDef, Acorn.DiagonalRtu.finite32Format_maxBytes]
  omega

theorem or3StateFormat_maxBytes_eq (w : Acorn.Wire.WireInterface) :
    (or3StateFormat_boundedExact w).bounds.maxBytes = or3MaxPayloadBytes w := by
  let a := w.iface.maxActions.word.toNat
  let s := scalCountFor w
  let ns := nStatesFor a
  let ne := nEdgesFor a
  have hDef :
      (or3StateFormat_boundedExact w).bounds.maxBytes =
        ((or3DiscoverSnapFormat_be a).bounds.maxBytes +
         (or3NodesSnapFormat_be ns).bounds.maxBytes) +
        ((or3EdgesSnapFormat_be ne s).bounds.maxBytes +
         (or3FifoSnapFormat_be s).bounds.maxBytes) := rfl
  rw [hDef, or3DiscoverSnapFormat_maxBytes, or3NodesSnapFormat_maxBytes,
    or3EdgesSnapFormat_maxBytes, or3FifoSnapFormat_maxBytes]
  unfold or3MaxPayloadBytes
  dsimp only [a, s, ns, ne]
  omega

theorem or3MaxPayloadBytes_le_95mb (w : Acorn.Wire.WireInterface) :
    or3MaxPayloadBytes w ≤ 95000000 := by
  have hAct : w.iface.maxActions.word.toNat ≤ 4096 := w.actionsBounded
  have hScal : scalCountFor w ≤ 8 := Nat.min_le_left _ _
  have hNs : nStatesFor w.iface.maxActions.word.toNat ≤ 4096 := nStatesFor_le_4096 _
  have hNe : nEdgesFor w.iface.maxActions.word.toNat ≤ 262144 := nEdgesFor_le hAct
  have hNeS : nEdgesFor w.iface.maxActions.word.toNat * scalCountFor w ≤ 262144 * 8 :=
    Nat.mul_le_mul hNe hScal
  unfold or3MaxPayloadBytes
  dsimp only
  have h8 : 8 * nEdgesFor w.iface.maxActions.word.toNat * scalCountFor w =
      8 * (nEdgesFor w.iface.maxActions.word.toNat * scalCountFor w) := Nat.mul_assoc _ _ _
  rw [h8]
  omega

theorem or3MaxPayloadBytes_lt_pow32 (w : Acorn.Wire.WireInterface) :
    or3MaxPayloadBytes w < 2 ^ 32 :=
  Nat.lt_of_le_of_lt (or3MaxPayloadBytes_le_95mb w) (by decide)

@[expose] def or3CtrlChanWireLayout : Checkpoint.WireLayout :=
  .pair (.field 1 (.pair (.field 1 .u32) (.pair (.field 2 .u64)
          (.pair (.field 3 nonnegFinite64WireLayout) (.pair (.field 4 nonnegFinite64WireLayout) (.field 5 .bool))))))
        (.field 2 (.pair (.field 1 (.pair (.field 1 .u64) (.pair (.field 2 finite64WireLayout)
                                     (.pair (.field 3 .bool) (.field 4 .u64)))))
                         (.field 2 (.pair (.field 1 or2ZStatsWireLayout)
                                     (.field 2 (.pair (.field 1 .bool) (.field 2 .bool)))))))

@[expose] def or3DiscAutWireLayout : Checkpoint.WireLayout :=
  .pair
    (.field 1 (.pair (.field 1 .bool) (.field 2 (.vector .u32))))
    (.field 2 (.pair
      (.field 1 (.pair
        (.field 1 (.pair (.field 1 (.vector .u16)) (.field 2 (.vector .u16))))
        (.field 2 (.pair (.field 1 (.vector .u16)) (.field 2 (.vector .u16))))))
      (.field 2 (.vector .byte))))

@[expose] def or3DiscoverSnapWireLayout : Checkpoint.WireLayout :=
  .pair
    (.field 1 (.pair (.field 1 (.vector or3CtrlChanWireLayout))
      (.field 2 (.pair (.field 1 (.pair (.field 1 (.vector nonnegFinite64WireLayout))
                                        (.field 2 (.vector nonnegFinite64WireLayout))))
                       (.field 2 (.pair (.field 1 (.vector .u32))
                                        (.field 2 (.vector nonnegFinite64WireLayout))))))))
    (.field 2 (.pair
      (.field 1 (.pair
        (.field 1 (.pair (.field 1 (.pair (.field 1 (.vector .u32)) (.field 2 (.vector .u32))))
                         (.field 2 (.pair (.field 1 (.vector .u64)) (.field 2 (.vector .u64))))))
        (.field 2 (.pair
          (.field 1 (.pair (.field 1 (.pair (.field 1 (.vector .u32)) (.field 2 (.vector .u32))))
                           (.field 2 (.pair (.field 1 (.vector .u64)) (.field 2 (.vector .u64))))))
          (.field 2 (.pair (.field 1 (.boundedList .u16)) (.field 2 .u64)))))))
      (.field 2 or3DiscAutWireLayout)))

@[expose] def or3InEdgeWireLayout : Checkpoint.WireLayout :=
  .pair (.field 1 .u16) (.pair (.field 2 .u16) (.field 3 .u32))

@[expose] def or3NodesSnapWireLayout : Checkpoint.WireLayout :=
  let nn := Checkpoint.WireLayout.refine 0x4e4f4e4e45473332 .binary32
  .pair
    (.field 1 (.pair
      (.field 1 (.pair (.field 1 .u32) (.pair (.field 2 .u64)
        (.pair (.field 3 .bool) (.pair (.field 4 nn) (.field 5 .u64))))))
      (.field 2 (.pair (.field 1 .u64) (.pair (.field 2 .u64) (.field 3 .u64))))))
    (.field 2 (.pair
      (.field 1 (.pair (.field 1 (.pair (.field 1 (.vector .u64)) (.field 2 (.vector .u32))))
                       (.field 2 (.pair (.field 1 (.vector .u64))
                         (.field 2 (.pair (.field 1 (.vector nn)) (.field 2 (.vector nn))))))))
      (.field 2 (.pair (.field 1 (.pair (.field 1 (.vector .byte)) (.field 2 (.vector .byte))))
                       (.field 2 (.vector or3InEdgeWireLayout))))))

@[expose] def or3EdgesSnapLayout : Checkpoint.WireLayout → Prop :=
  let nn := Checkpoint.WireLayout.refine 0x4e4f4e4e45473332 .binary32
  let vf := Checkpoint.WireLayout.map1 .vector Acorn.DiagonalRtu.finite32Layout
  Checkpoint.WireLayout.map2 .pair
    (Checkpoint.WireLayout.exact
      (.field 1 (.pair (.field 1 (.pair (.field 1 (.vector .u16)) (.field 2 (.vector .u32))))
                       (.field 2 (.pair (.field 1 (.vector .byte))
                         (.field 2 (.pair (.field 1 (.vector nn))
                           (.field 2 (.pair (.field 1 (.vector .byte)) (.field 2 (.vector .u64)))))))))))
    (Checkpoint.WireLayout.map1 (.field 2)
      (Checkpoint.WireLayout.map2 .pair
        (Checkpoint.WireLayout.map1 (.field 1)
          (Checkpoint.WireLayout.map2 .pair (Checkpoint.WireLayout.map1 (.field 1) vf)
            (Checkpoint.WireLayout.map1 (.field 2)
              (Checkpoint.WireLayout.map2 .pair
                (Checkpoint.WireLayout.exact (.field 1 (.vector nn)))
                (Checkpoint.WireLayout.map1 (.field 2) vf)))))
        (Checkpoint.WireLayout.map1 (.field 2)
          (Checkpoint.WireLayout.map2 .pair (Checkpoint.WireLayout.map1 (.field 1) vf)
            (Checkpoint.WireLayout.map1 (.field 2) vf)))))

@[expose] def or3FifoSnapLayout : Checkpoint.WireLayout → Prop :=
  let vf := Checkpoint.WireLayout.map1 .vector Acorn.DiagonalRtu.finite32Layout
  Checkpoint.WireLayout.map2 .pair
    (Checkpoint.WireLayout.exact
      (.field 1 (.pair (.field 1 (.pair (.field 1 .u64) (.field 2 (.vector .u16))))
                       (.field 2 (.pair (.field 1 .u32) (.pair (.field 2 .u32) (.field 3 .u32)))))))
    (Checkpoint.WireLayout.map1 (.field 2)
      (Checkpoint.WireLayout.map2 .pair
        (Checkpoint.WireLayout.exact
          (.field 1 (.pair (.field 1 .bool) (.pair (.field 2 .u16)
            (.pair (.field 3 .u32) (.field 4 .u32))))))
        (Checkpoint.WireLayout.map1 (.field 2) vf)))

@[expose] def or3StateLayout : Checkpoint.WireLayout → Prop :=
  Checkpoint.WireLayout.map1 (.refine 0x4f52335354415431)
    (Checkpoint.WireLayout.map2 .pair
      (Checkpoint.WireLayout.exact
        (.field 1 (.pair (.field 1 or3DiscoverSnapWireLayout) (.field 2 or3NodesSnapWireLayout))))
      (Checkpoint.WireLayout.map1 (.field 2)
        (Checkpoint.WireLayout.map2 .pair (Checkpoint.WireLayout.map1 (.field 1) or3EdgesSnapLayout)
          (Checkpoint.WireLayout.map1 (.field 2) or3FifoSnapLayout))))

theorem or3StateFormat_layout_eq (w : Acorn.Wire.WireInterface) :
    (or3StateFormat_boundedExact w).layout = or3StateLayout := by
  simp only [or3StateLayout, or3DiscoverSnapWireLayout, or3DiscAutWireLayout, or3CtrlChanWireLayout,
    or3NodesSnapWireLayout, or3InEdgeWireLayout, or3EdgesSnapLayout, or3FifoSnapLayout,
    or2ZStatsWireLayout, finite64WireLayout, nonnegFinite64WireLayout,
    or3StateFormat_boundedExact, or3DiscoverSnapFormat_be, or3CtrlChanSnapFormat_be,
    or3NodesSnapFormat_be, or3InEdgeSnapFormat_be, or3EdgesSnapFormat_be, or3FifoSnapFormat_be,
    or3ZStatsFormat_be,
    finite64Format_layout_eq, nonnegFinite64Format_layout_eq,
    finite64Layout, nonnegFinite64Layout,
    Acorn.DiagonalRtu.finite32Format_layout_eq,
    nonnegFinite32Format_layout_eq, nonnegFinite32Layout,
    Checkpoint.Format.BoundedExact.named, Checkpoint.Format.filterMap_boundedExact,
    Checkpoint.Format.pair_boundedExact, Checkpoint.Format.vector_boundedExact,
    Checkpoint.Format.boundedList_boundedExact, Checkpoint.Format.bool_boundedExact,
    Checkpoint.Format.byte_boundedExact, Checkpoint.Format.ofCodecBounded,
    Checkpoint.byteCodec_boundedCanonical, Checkpoint.u16Codec_boundedCanonical,
    Checkpoint.u32Codec_boundedCanonical, Checkpoint.u64Codec_boundedCanonical,
    Checkpoint.WireLayout.map1_exact, Checkpoint.WireLayout.map2_exact]

@[expose] def or3FamilyId : UInt64 := 0x4f5233504c414e31

@[expose] def or3PreStage1BEnvelopeVersion : UInt32 := 1

@[expose] def or3PreStage1BSchemaTag : UInt64 := 0x3e066f456d60d8cb

@[expose] def or3EnvelopeVersion : UInt32 := 2

set_option maxRecDepth 8192 in
theorem or3StateLayout_specHash :
    Checkpoint.WireLayout.SpecHash or3StateLayout 0xf72d27b9027f46b7 := by
  have hVf : Checkpoint.WireLayout.SpecHash
      (Checkpoint.WireLayout.map1 .vector Acorn.DiagonalRtu.finite32Layout) 0xb81e442175bf88c0 :=
    Checkpoint.WireLayout.SpecHash.of_eq Acorn.DiagonalRtu.finite32Layout_specHash.map1_vector
      (by decide)
  have hEdges : Checkpoint.WireLayout.SpecHash or3EdgesSnapLayout 0xf6194e37efa548f1 := by
    unfold or3EdgesSnapLayout
    exact Checkpoint.WireLayout.SpecHash.of_eq
      ((Checkpoint.WireLayout.SpecHash.of_exact rfl).map2_pair
        ((((hVf.map1_field 1).map2_pair
            (((Checkpoint.WireLayout.SpecHash.of_exact rfl).map2_pair
              (hVf.map1_field 2)).map1_field 2)).map1_field 1).map2_pair
          (((hVf.map1_field 1).map2_pair (hVf.map1_field 2)).map1_field 2) |>.map1_field 2))
      (by decide)
  have hFifo : Checkpoint.WireLayout.SpecHash or3FifoSnapLayout 0x9544bc7aafbe9946 := by
    unfold or3FifoSnapLayout
    exact Checkpoint.WireLayout.SpecHash.of_eq
      ((Checkpoint.WireLayout.SpecHash.of_exact rfl).map2_pair
        (((Checkpoint.WireLayout.SpecHash.of_exact rfl).map2_pair
          (hVf.map1_field 2)).map1_field 2))
      (by decide)
  unfold or3StateLayout
  exact Checkpoint.WireLayout.SpecHash.of_eq
    (((Checkpoint.WireLayout.SpecHash.of_exact rfl).map2_pair
      (((hEdges.map1_field 1).map2_pair (hFifo.map1_field 2)).map1_field 2)).map1_refine
      0x4f52335354415431) (by decide)

@[expose] def or3SchemaTag : UInt64 := 0xedd81a0281f60f98

@[expose] def or3EnvelopeSpec (w : Acorn.Wire.WireInterface) : Checkpoint.EnvelopeSpec where
  familyId := or3FamilyId
  version := or3EnvelopeVersion
  schemaTag := or3SchemaTag
  layout := or3StateLayout
  layoutExact := or3StateLayout_specHash.toLayoutExact _ _ _ (by decide)
  maxPayloadBytes := or3MaxPayloadBytes w
  maxPayloadFits := or3MaxPayloadBytes_lt_pow32 w

@[expose] def or3EnvelopeFormat (w : Acorn.Wire.WireInterface) :
    Checkpoint.Format { s : Or3State // Or3WellFormed w s } :=
  Checkpoint.taggedFormat (or3EnvelopeSpec w) (or3StateFormat w)

def or3EnvelopeFormat_boundedExact (w : Acorn.Wire.WireInterface) :
    (or3EnvelopeFormat w).BoundedExact :=
  Checkpoint.taggedFormat_boundedExact (or3EnvelopeSpec w)
    (or3StateFormat_boundedExact w)
    (Nat.le_of_eq (or3StateFormat_maxBytes_eq w))
    (or3StateFormat_layout_eq w).symm

@[expose] def or3EncodeState (w : Acorn.Wire.WireInterface)
    (s : { s : Or3State // Or3WellFormed w s }) : List UInt8 :=
  Checkpoint.encodeEnvelope (or3EnvelopeSpec w) (or3StateFormat w) s

@[expose] def or3DecodeState (w : Acorn.Wire.WireInterface)
    (bytes : List UInt8) :
    Except Checkpoint.EnvelopeError { s : Or3State // Or3WellFormed w s } :=
  Checkpoint.decodeEnvelopeExact (or3EnvelopeSpec w) (or3StateFormat w) bytes

@[expose] def or3MaxEnvelopeBytes (w : Acorn.Wire.WireInterface) : Nat :=
  Checkpoint.envelopeHeaderBytes + (or3EnvelopeSpec w).maxPayloadBytes

theorem or3EncodeState_length_le_maxEnvelopeBytes (w : Acorn.Wire.WireInterface)
    (s : { s : Or3State // Or3WellFormed w s }) :
    (or3EncodeState w s).length ≤ or3MaxEnvelopeBytes w := by
  have h := (or3EnvelopeFormat_boundedExact w).encodedBounded s
  simpa only [or3EncodeState, Checkpoint.encodeEnvelope, or3EnvelopeFormat,
    or3EnvelopeFormat_boundedExact, or3MaxEnvelopeBytes, or3EnvelopeSpec,
    or3StateFormat_maxBytes_eq,
    Checkpoint.taggedFormat_boundedExact, Checkpoint.CodecResourceBounds.framed,
    Checkpoint.CodecResourceBounds.pair, Checkpoint.CodecResourceBounds.fixedBytes,
    Checkpoint.CodecResourceBounds.wrap] using h

theorem or3Envelope_roundtrip (w : Acorn.Wire.WireInterface)
    (s : { s : Or3State // Or3WellFormed w s }) :
    or3DecodeState w (or3EncodeState w s) = .ok s :=
  Checkpoint.decodeEnvelopeExact_roundtrip (or3EnvelopeSpec w)
    (or3StateFormat_boundedExact w)
    (Nat.le_of_eq (or3StateFormat_maxBytes_eq w)) s

theorem or3Envelope_canonical (w : Acorn.Wire.WireInterface)
    (bytes : List UInt8) (s : { s : Or3State // Or3WellFormed w s })
    (hDec : or3DecodeState w bytes = .ok s) :
    bytes = or3EncodeState w s :=
  Checkpoint.decodeEnvelopeExact_canonical (or3EnvelopeSpec w)
    (or3StateFormat_boundedExact w)
    (Nat.le_of_eq (or3StateFormat_maxBytes_eq w)) bytes s hDec

theorem or3EnvelopeSpec_bounds (w : Acorn.Wire.WireInterface) :
    (or3EnvelopeSpec w).maxPayloadBytes = or3MaxPayloadBytes w ∧
    (or3EnvelopeSpec w).maxPayloadBytes ≤ 95000000 ∧
    (or3EnvelopeSpec w).schemaTag = or3SchemaTag ∧
    (or3EnvelopeSpec w).version = or3EnvelopeVersion :=
  ⟨rfl, or3MaxPayloadBytes_le_95mb w, rfl, rfl⟩

end Acorn.Or3
