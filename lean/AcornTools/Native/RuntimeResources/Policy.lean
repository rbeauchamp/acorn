module

public import Lean.Environment
public import Lean.Data.NameMap.Basic
public import AcornTools.Native.IRCheck
public import AcornTools.Native.RuntimeResources.Metrics
import Lean.Compiler.IR.CompilerM
import AcornTools.Artifacts

namespace AcornNativeRuntimeResources
open Lean Lean.IR AcornNativeIRCheck

private def countIdxEdges (adj : Array (List Nat)) : Nat :=
  adj.foldl (fun acc nbrs => acc + nbrs.length) 0

private def addReverseEdges (n u : Nat) (nbrs : List Nat) (rev : Array (List Nat)) :
    Array (List Nat) :=
  nbrs.foldl (fun acc v => if v < n then acc.setIfInBounds v (u :: acc.getD v []) else acc) rev

private def reverseIdxGraphAux (n : Nat) (adj : Array (List Nat)) :
    Nat → Array (List Nat) → Array (List Nat)
  | 0, rev => rev
  | rem + 1, rev =>
    let u := n - (rem + 1)
    reverseIdxGraphAux n adj rem (addReverseEdges n u (adj.getD u []) rev)

private def reverseIdxGraph (n : Nat) (adj : Array (List Nat)) : Array (List Nat) :=
  reverseIdxGraphAux n adj n (Array.replicate n [])

private def pushUnvisitedFrames (n : Nat) (visited : Array Bool) (nbrs : List Nat)
    (stack : List (Nat × Bool)) : List (Nat × Bool) :=
  nbrs.foldl (fun st v => if v < n && !visited.getD v true then (v, false) :: st else st) stack

private def kosarajuDfs1 (n : Nat) (adj : Array (List Nat)) :
    Nat → List (Nat × Bool) → Array Bool → List Nat → Array Bool × List Nat
  | 0, _, visited, order => (visited, order)
  | _, [], visited, order => (visited, order)
  | fuel + 1, (u, true) :: rest, visited, order =>
    kosarajuDfs1 n adj fuel rest visited (u :: order)
  | fuel + 1, (u, false) :: rest, visited, order =>
    if visited.getD u true then
      kosarajuDfs1 n adj fuel rest visited order
    else
      let visited' := visited.setIfInBounds u true
      let stack' := pushUnvisitedFrames n visited' (adj.getD u []) ((u, true) :: rest)
      kosarajuDfs1 n adj fuel stack' visited' order

private def kosarajuOrderAux (n fuel : Nat) (adj : Array (List Nat)) :
    Nat → Array Bool → List Nat → List Nat
  | 0, _, order => order
  | rem + 1, visited, order =>
    let start := n - (rem + 1)
    if visited.getD start true then
      kosarajuOrderAux n fuel adj rem visited order
    else
      let (visited', order') := kosarajuDfs1 n adj fuel [(start, false)] visited order
      kosarajuOrderAux n fuel adj rem visited' order'

private def pushUnvisitedNodes (n : Nat) (nbrs : List Nat)
    (visited : Array Bool) (stack : List Nat) : Array Bool × List Nat :=
  nbrs.foldl (fun (vis, st) v =>
    if v < n && !vis.getD v true then
      (vis.setIfInBounds v true, v :: st)
    else (vis, st)) (visited, stack)

private def kosarajuDfs2 (n : Nat) (rev : Array (List Nat)) :
    Nat → List Nat → Array Bool → List Nat → Array Bool × List Nat
  | 0, _, visited, comp => (visited, comp)
  | _, [], visited, comp => (visited, comp)
  | fuel + 1, u :: rest, visited, comp =>
    let (visited', stack') := pushUnvisitedNodes n (rev.getD u []) visited rest
    kosarajuDfs2 n rev fuel stack' visited' (u :: comp)

private def kosarajuCollect (n fuel : Nat) (rev : Array (List Nat)) :
    List Nat → Array Bool → List (Array Nat) → List (Array Nat)
  | [], _, acc => acc.reverse
  | root :: rest, visited, acc =>
    if visited.getD root true then
      kosarajuCollect n fuel rev rest visited acc
    else
      let visited0 := visited.setIfInBounds root true
      let (visited', comp) := kosarajuDfs2 n rev fuel [root] visited0 []
      let acc' := if comp.length ≥ 2 then comp.reverse.toArray :: acc else acc
      kosarajuCollect n fuel rev rest visited' acc'

public def findMutualRecursionSCCsIdx (n : Nat) (adj : Array (List Nat)) :
    Array (Array Nat) :=
  let fuel := 2 * n + countIdxEdges adj + 2
  let revFinishOrder := kosarajuOrderAux n fuel adj n (Array.replicate n false) []
  let rev := reverseIdxGraph n adj
  (kosarajuCollect n fuel rev revFinishOrder (Array.replicate n false) []).toArray

public def findMutualRecursionSCCs (nodes : Array Name) (adj : NameMap (List Name)) :
    Array (Array Name) := Id.run do
  let mut indexOf : NameMap Nat := {}
  for i in [:nodes.size] do
    if let some u := nodes[i]? then
      indexOf := indexOf.insert u i
  let mut idxAdj : Array (List Nat) := Array.replicate nodes.size []
  for i in [:nodes.size] do
    if let some u := nodes[i]? then
      let nbrs := ((adj.find? u).getD []).filterMap indexOf.find?
      idxAdj := idxAdj.setIfInBounds i nbrs
  let sccs := findMutualRecursionSCCsIdx nodes.size idxAdj
  return sccs.map fun comp => comp.filterMap fun i => nodes[i]?

public def reviewedMutualRecursionSCCs : ExecPackageBucket → List (List Name)
  | .contractsExec => [
      [
        mkPrivName `AcornContracts.Json `Acorn.Json.value,
        mkPrivName `AcornContracts.Json `Acorn.Json.fields,
        mkPrivName `AcornContracts.Json `Acorn.Json.elements
      ]
    ]
  | .baselineExec => [
      [
        `Acorn.Host.Viewer.TelemetryShape.emit,
        `List.mapTR.loop._at_.Acorn.Host.Viewer.TelemetryShape.emit.spec_0
      ],
      [
        `Acorn.Host.Viewer.Html.Node.renderChars,
        `Acorn.Host.Viewer.Html.renderNodesChars
      ]
    ]
  | _ => []

public def sameNameSet (a b : List Name) : Bool :=
  a.length == b.length &&
    a.all (fun x => b.any (AcornArtifacts.nameEq x ·)) &&
    b.all (fun y => a.any (AcornArtifacts.nameEq y ·))

public def isReviewedMutualSCC (bucket : ExecPackageBucket) (scc : Array Name) : Bool :=
  let members := scc.toList
  (reviewedMutualRecursionSCCs bucket).any (sameNameSet members ·)

public structure PackageBudget where
  maxFnIrOps : Nat
  maxFnHeapObjects : Nat
  maxFnHeapBytes : Nat
  maxFnClosureAllocs : Nat
  maxFnIndirectCalls : Nat
  maxFnBoxAllocs : Nat
  maxTotalIrOps : Nat
  maxTotalHeapObjects : Nat
  maxTotalHeapBytes : Nat
  deriving BEq, Repr

public def packageBudgetFor (bucket : ExecPackageBucket) (hostApps : Bool) : PackageBudget :=
  match bucket with
  | .contractsExec =>
    { maxFnIrOps := 256
      maxFnHeapObjects := 32
      maxFnHeapBytes := 1024
      maxFnClosureAllocs := 8
      maxFnIndirectCalls := 8
      maxFnBoxAllocs := 8
      maxTotalIrOps := 24000
      maxTotalHeapObjects := 1400
      maxTotalHeapBytes := 32768 }
  | .worldsExec =>
    { maxFnIrOps := 400
      maxFnHeapObjects := 24
      maxFnHeapBytes := 1024
      maxFnClosureAllocs := 8
      maxFnIndirectCalls := 8
      maxFnBoxAllocs := 8
      maxTotalIrOps := 24000
      maxTotalHeapObjects := 1200
      maxTotalHeapBytes := 28672 }
  | .primitivesExec =>
    { maxFnIrOps := 288
      maxFnHeapObjects := 24
      maxFnHeapBytes := 1024
      maxFnClosureAllocs := 12
      maxFnIndirectCalls := 8
      maxFnBoxAllocs := 8
      maxTotalIrOps := 98000
      maxTotalHeapObjects := 3800
      maxTotalHeapBytes := 114688 }
  | .candidateExec =>
    { maxFnIrOps := 1024
      maxFnHeapObjects := 64
      maxFnHeapBytes := 2048
      maxFnClosureAllocs := 8
      maxFnIndirectCalls := 12
      maxFnBoxAllocs := 16
      maxTotalIrOps := 48000
      maxTotalHeapObjects := 2400
      maxTotalHeapBytes := 65536 }
  | .baselineExec =>
    if hostApps then
      { maxFnIrOps := 8192
        maxFnHeapObjects := 2048
        maxFnHeapBytes := 65536
        maxFnClosureAllocs := 64
        maxFnIndirectCalls := 64
        maxFnBoxAllocs := 64
        maxTotalIrOps := 250000
        maxTotalHeapObjects := 16000
        maxTotalHeapBytes := 524288 }
    else
      { maxFnIrOps := 600
        maxFnHeapObjects := 128
        maxFnHeapBytes := 4096
        maxFnClosureAllocs := 16
        maxFnIndirectCalls := 12
        maxFnBoxAllocs := 16
        maxTotalIrOps := 72000
        maxTotalHeapObjects := 4096
        maxTotalHeapBytes := 114688 }

public inductive CodecRootKind where
  | transitive
  | boundedLoop (requireTailCall : Bool)
  | boundaryEntry
  deriving BEq, Repr

public structure CodecBudgetSpec where
  maxIrOps : Nat
  maxHeapObjects : Nat
  maxHeapBytes : Nat
  maxClosureAllocs : Nat
  maxIndirectCalls : Nat
  maxBoxAllocs : Nat
  deriving BEq, Repr

public structure CodecRootSpec where
  owner : Name
  subject : SubjectRef
  kind : CodecRootKind
  budget : CodecBudgetSpec
  deriving BEq, Repr

public def codecRoots : Array CodecRootSpec := #[
  ⟨`AcornContracts.Codec, .logical `Acorn.Checkpoint.encodeNat, .boundedLoop false,
    ⟨32, 2, 64, 0, 0, 0⟩⟩,
  ⟨`AcornContracts.Codec, .logical `Acorn.Checkpoint.decodeNat, .boundedLoop false,
    ⟨64, 4, 96, 0, 1, 0⟩⟩,
  ⟨`AcornContracts.Codec, .logical `Acorn.Checkpoint.decodeListInto, .boundedLoop true,
    ⟨64, 5, 160, 0, 1, 0⟩⟩,
  ⟨`AcornContracts.Codec, .logical `Acorn.Checkpoint.decodeList, .transitive,
    ⟨16, 1, 32, 0, 0, 0⟩⟩,
  ⟨`AcornContracts.Codec, .logical `Acorn.Checkpoint.Codec.pair, .transitive,
    ⟨24, 4, 144, 2, 0, 0⟩⟩,
  ⟨`AcornContracts.Codec, .logical `Acorn.Checkpoint.Codec.iso, .transitive,
    ⟨24, 4, 144, 2, 0, 0⟩⟩,
  ⟨`AcornContracts.Codec, .logical `Acorn.Checkpoint.Codec.refine, .transitive,
    ⟨24, 4, 144, 2, 0, 0⟩⟩,
  ⟨`AcornContracts.Codec, .logical `Acorn.Checkpoint.wordCodec, .transitive,
    ⟨24, 4, 144, 2, 0, 0⟩⟩,
  ⟨`AcornContracts.Codec, .logical `Acorn.Checkpoint.vectorCodec, .transitive,
    ⟨24, 4, 144, 2, 0, 0⟩⟩,
  ⟨`AcornContracts.Format, .logical `Acorn.Checkpoint.Format.decodeInto, .boundedLoop true,
    ⟨64, 5, 160, 0, 1, 0⟩⟩,
  ⟨`AcornContracts.Format, .logical `Acorn.Checkpoint.Format.encodeNaturalInto, .boundedLoop true,
    ⟨48, 3, 96, 0, 0, 0⟩⟩,
  ⟨`AcornContracts.Format, .logical `Acorn.Checkpoint.Format.encodeNatural, .transitive,
    ⟨16, 1, 32, 0, 0, 0⟩⟩,
  ⟨`AcornContracts.Format, .logical `Acorn.Checkpoint.Format.decodeNaturalInto, .boundedLoop true,
    ⟨64, 4, 128, 0, 0, 0⟩⟩,
  ⟨`AcornContracts.Format, .logical `Acorn.Checkpoint.Format.decodeNatural, .transitive,
    ⟨16, 1, 32, 0, 0, 0⟩⟩,
  ⟨`AcornContracts.Format, .logical `Acorn.Checkpoint.Format.decodeNaturalBoundedInto,
    .boundedLoop true, ⟨80, 4, 128, 0, 0, 0⟩⟩,
  ⟨`AcornContracts.Format, .logical `Acorn.Checkpoint.Format.decodeNaturalBounded, .transitive,
    ⟨16, 1, 32, 0, 0, 0⟩⟩,
  ⟨`AcornContracts.Format, .logical `Acorn.Checkpoint.Format.naturalBounded, .transitive,
    ⟨32, 4, 144, 2, 0, 0⟩⟩,
  ⟨`AcornContracts.Format, .logical `Acorn.Checkpoint.Format.pair, .transitive,
    ⟨24, 4, 144, 2, 0, 0⟩⟩,
  ⟨`AcornContracts.Format, .logical `Acorn.Checkpoint.Format.filterMap, .transitive,
    ⟨24, 4, 144, 2, 0, 0⟩⟩,
  ⟨`AcornContracts.Format, .logical `Acorn.Checkpoint.Format.option, .transitive,
    ⟨24, 4, 144, 2, 0, 0⟩⟩,
  ⟨`AcornContracts.Format, .logical `Acorn.Checkpoint.Format.sum, .transitive,
    ⟨24, 4, 144, 2, 0, 0⟩⟩,
  ⟨`AcornContracts.Format, .logical `Acorn.Checkpoint.Format.vector, .transitive,
    ⟨24, 4, 144, 2, 0, 0⟩⟩,
  ⟨`AcornContracts.Format, .logical `Acorn.Checkpoint.Format.list, .transitive,
    ⟨24, 4, 144, 2, 0, 0⟩⟩,
  ⟨`AcornContracts.Format, .logical `Acorn.Checkpoint.Format.boundedList, .transitive,
    ⟨32, 10, 320, 6, 0, 0⟩⟩,
  ⟨`AcornContracts.Envelope, .logical `Acorn.Checkpoint.decodeEnvelopeHeader, .transitive,
    ⟨192, 28, 768, 12, 4, 0⟩⟩,
  ⟨`AcornContracts.Envelope, .logical `Acorn.Checkpoint.decodeEnvelopeBytes, .transitive,
    ⟨256, 36, 896, 16, 5, 0⟩⟩,
  ⟨`AcornContracts.Envelope, .logical `Acorn.Checkpoint.decodeEnvelopePayloadExact, .transitive,
    ⟨64, 4, 128, 0, 1, 0⟩⟩,
  ⟨`AcornContracts.Envelope, .logical `Acorn.Checkpoint.encodeEnvelope, .transitive,
    ⟨192, 24, 768, 8, 2, 0⟩⟩,
  ⟨`AcornContracts.Envelope, .logical `Acorn.Checkpoint.decodeEnvelopeExact, .transitive,
    ⟨400, 48, 1536, 16, 6, 0⟩⟩,
  ⟨`AcornContracts.Poly, .logical `Acorn.Poly.findLegalFrom, .boundedLoop true,
    ⟨48, 2, 64, 0, 0, 0⟩⟩,
  ⟨`AcornContracts.Poly, .logical `Acorn.Poly.ActionMask.admit, .transitive,
    ⟨40, 3, 96, 0, 0, 0⟩⟩,
  ⟨`AcornContracts.Poly, .logical `Acorn.Poly.ActionMask.firstLegal, .transitive,
    ⟨40, 2, 64, 0, 0, 0⟩⟩,
  ⟨`AcornContracts.Wire.Codec, .exact `List.beq._at_.Acorn.Wire.decodeFrameHeader.spec_0,
    .boundedLoop true, ⟨32, 0, 0, 0, 0, 0⟩⟩,
  ⟨`AcornContracts.Wire.Codec, .logical `Acorn.Wire.encodeFrameBytes, .transitive,
    ⟨80, 14, 384, 6, 2, 0⟩⟩,
  ⟨`AcornContracts.Wire.Codec, .logical `Acorn.Wire.decodeFrameHeader, .transitive,
    ⟨160, 16, 512, 8, 2, 0⟩⟩,
  ⟨`AcornContracts.Wire.Codec, .logical `Acorn.Wire.decodeFrameBytes, .transitive,
    ⟨240, 24, 768, 12, 3, 0⟩⟩,
  ⟨`AcornContracts.Wire.Codec, .logical `Acorn.Wire.decodePayloadExact, .transitive,
    ⟨64, 4, 128, 0, 1, 0⟩⟩,
  ⟨`AcornContracts.Wire.Codec, .logical `Acorn.Wire.decodeFramedExact, .transitive,
    ⟨320, 32, 1024, 16, 4, 0⟩⟩,
  ⟨`AcornContracts.Wire.Codec, .logical `Acorn.Wire.encodeFramedHostMessage, .transitive,
    ⟨240, 32, 1024, 24, 4, 0⟩⟩,
  ⟨`AcornContracts.Wire.Codec, .logical `Acorn.Wire.decodeFramedHostMessage, .transitive,
    ⟨400, 48, 1536, 24, 6, 0⟩⟩,
  ⟨`AcornContracts.Wire.Codec, .logical `Acorn.Wire.encodeFramedAgentMessage, .transitive,
    ⟨240, 32, 1024, 24, 4, 0⟩⟩,
  ⟨`AcornContracts.Wire.Codec, .logical `Acorn.Wire.decodeFramedAgentMessage, .transitive,
    ⟨400, 48, 1536, 24, 6, 0⟩⟩,
  ⟨`AcornContracts.Wire.Codec, .logical `Acorn.Wire.sessionClosePayload, .transitive,
    ⟨200, 40, 1152, 24, 2, 1⟩⟩,
  ⟨`AcornContracts.Wire.Session, .logical `Acorn.Wire.Session.step, .boundaryEntry,
    ⟨200, 16, 512, 0, 3, 2⟩⟩,
  ⟨`AcornContracts.Wire.Session, .logical `Acorn.Wire.Session.handlePayload, .boundaryEntry,
    ⟨160, 12, 384, 4, 4, 0⟩⟩,
  ⟨`AcornContracts.Wire.Session, .logical `Acorn.Wire.Session.openPayload, .boundaryEntry,
    ⟨240, 16, 512, 4, 4, 0⟩⟩,
  ⟨`Acorn.Host.Checkpoint.Frame, .logical `Acorn.Checkpoint.encode, .boundaryEntry,
    ⟨80, 6, 192, 0, 2, 1⟩⟩,
  ⟨`Acorn.Host.Checkpoint.Frame, .logical `Acorn.Checkpoint.decode, .boundaryEntry,
    ⟨160, 10, 320, 0, 3, 1⟩⟩,
  ⟨`Acorn.Host.Wire.Transport, .logical `Acorn.Host.Wire.Transport.baselineInit, .boundaryEntry,
    ⟨80, 6, 192, 0, 0, 1⟩⟩,
  ⟨`Acorn.Host.Wire.Transport, .logical `Acorn.Host.Wire.Transport.baselineStep, .boundaryEntry,
    ⟨120, 8, 256, 0, 0, 1⟩⟩,
  ⟨`Acorn.Host.Wire.Transport, .logical `Acorn.Host.Wire.Transport.runWithStreams, .boundaryEntry,
    ⟨320, 24, 768, 4, 6, 2⟩⟩
]

private def isTrackedLoopDecl (fn : Name) : Bool :=
  let base := stripTrailingStr "_redArg" fn
  [
    `Acorn.Checkpoint.encodeNat,
    `Acorn.Checkpoint.decodeNat,
    `Acorn.Checkpoint.decodeListInto,
    `Acorn.Checkpoint.Format.decodeInto,
    `Acorn.Checkpoint.Format.encodeNaturalInto,
    `Acorn.Checkpoint.Format.decodeNaturalInto,
    `Acorn.Checkpoint.Format.decodeNaturalBoundedInto,
    `Acorn.Poly.findLegalFrom,
    `List.beq._at_.Acorn.Wire.decodeFrameHeader.spec_0
  ].any (AcornArtifacts.nameEq · base)

private def isIntraCodecExpandable (env : Environment) (admittedSet : NameSet) (fn : Name) : Bool :=
  if isTrackedLoopDecl fn then false
  else
    match env.constants.map₁.findConstModIdxCached? fn <|>
        env.toKernelEnv.importedExtraConsts.findExtraModIdxCached? fn with
    | none => false
    | some idx =>
      match env.header.moduleNames[idx]? with
      | none => false
      | some mod =>
        admittedSet.contains mod &&
          (AcornArtifacts.nameIsPrefixOf `AcornContracts mod)

public def extractTransitiveCodecAux (env : Environment) (admittedSet : NameSet) :
    Nat → List Name → Name → Except String IRMetrics
  | 0, _, fn => .error (formatName fn ++ ": transitive codec IR extraction depth exceeded")
  | fuel + 1, stack, fn => do
    if stack.any (AcornArtifacts.nameEq · fn) then
      throw (formatName fn ++ ": unexpected recursion cycle inside transitive codec root")
    let some decl := Lean.IR.findEnvDecl env fn
      | throw (formatName fn ++ ": missing compiler IR declaration")
    let .fdecl name _ _ body _ := decl
      | throw (formatName fn ++ ": extern declaration inside transitive codec root")
    let localM ← extractFnMetrics name body
    if localM.selfTailCalls > 0 || localM.selfNonTailCalls > 0 then
      throw (formatName name ++ ": unreviewed self-recursion inside acyclic codec root")
    let callees := collectDirectCalls body
    let mut total := localM
    for callee in callees do
      if isIntraCodecExpandable env admittedSet callee then
        if (Lean.IR.findEnvDecl env callee).isSome then
          let sub ← extractTransitiveCodecAux env admittedSet fuel (name :: stack) callee
          total := IRMetrics.seq total sub
    return total

@[expose] public def checkBudget (label : String) (m : IRMetrics) (b : CodecBudgetSpec) :
    Except String Unit := do
  let actual := "(ops=" ++ formatNat m.irOps ++ ", objs=" ++ formatNat m.heapObjects ++
    ", bytes=" ++ formatNat m.heapBytes ++ ", closures=" ++ formatNat m.closureAllocs ++
    ", apply=" ++ formatNat m.indirectCalls ++ ", box=" ++ formatNat m.boxAllocs ++ ")"
  unless m.irOps ≤ b.maxIrOps do
    throw (label ++ ": IR ops " ++ formatNat m.irOps ++ " exceeds budget " ++
      formatNat b.maxIrOps ++ " " ++ actual)
  unless m.heapObjects ≤ b.maxHeapObjects do
    throw (label ++ ": IR heap objects " ++ formatNat m.heapObjects ++
      " exceeds budget " ++ formatNat b.maxHeapObjects ++ " " ++ actual)
  unless m.heapBytes ≤ b.maxHeapBytes do
    throw (label ++ ": IR heap bytes " ++ formatNat m.heapBytes ++
      " exceeds budget " ++ formatNat b.maxHeapBytes ++ " " ++ actual)
  unless m.closureAllocs ≤ b.maxClosureAllocs do
    throw (label ++ ": IR closure allocations " ++ formatNat m.closureAllocs ++
      " exceeds budget " ++ formatNat b.maxClosureAllocs ++ " " ++ actual)
  unless m.indirectCalls ≤ b.maxIndirectCalls do
    throw (label ++ ": IR indirect calls " ++ formatNat m.indirectCalls ++
      " exceeds budget " ++ formatNat b.maxIndirectCalls ++ " " ++ actual)
  unless m.boxAllocs ≤ b.maxBoxAllocs do
    throw (label ++ ": IR heap box allocations " ++ formatNat m.boxAllocs ++
      " exceeds budget " ++ formatNat b.maxBoxAllocs ++ " " ++ actual)

public structure BucketStats where
  modules : Nat := 0
  decls : Nat := 0
  maxFnIrOps : Nat := 0
  maxFnHeapObjects : Nat := 0
  maxFnHeapBytes : Nat := 0
  maxFnClosureAllocs : Nat := 0
  maxFnIndirectCalls : Nat := 0
  maxFnBoxAllocs : Nat := 0
  totalIrOps : Nat := 0
  totalHeapObjects : Nat := 0
  totalHeapBytes : Nat := 0
  selfLoops : Nat := 0
  nodes : Array Name := #[]
  adj : NameMap (List Name) := {}

public def updateBucketStats (st : BucketStats) (name : Name) (m : IRMetrics)
    (callees : List Name) (trackGraph : Bool := true) : BucketStats where
  modules := st.modules
  decls := st.decls + 1
  maxFnIrOps := max st.maxFnIrOps m.irOps
  maxFnHeapObjects := max st.maxFnHeapObjects m.heapObjects
  maxFnHeapBytes := max st.maxFnHeapBytes m.heapBytes
  maxFnClosureAllocs := max st.maxFnClosureAllocs m.closureAllocs
  maxFnIndirectCalls := max st.maxFnIndirectCalls m.indirectCalls
  maxFnBoxAllocs := max st.maxFnBoxAllocs m.boxAllocs
  totalIrOps := st.totalIrOps + m.irOps
  totalHeapObjects := st.totalHeapObjects + m.heapObjects
  totalHeapBytes := st.totalHeapBytes + m.heapBytes
  selfLoops := st.selfLoops + (if m.selfTailCalls + m.selfNonTailCalls > 0 then 1 else 0)
  nodes := if trackGraph then st.nodes.push name else st.nodes
  adj := if trackGraph then st.adj.insert name callees else st.adj

public def mergeBucketStats (dst src : BucketStats) : BucketStats where
  modules := dst.modules + src.modules
  decls := dst.decls + src.decls
  maxFnIrOps := max dst.maxFnIrOps src.maxFnIrOps
  maxFnHeapObjects := max dst.maxFnHeapObjects src.maxFnHeapObjects
  maxFnHeapBytes := max dst.maxFnHeapBytes src.maxFnHeapBytes
  maxFnClosureAllocs := max dst.maxFnClosureAllocs src.maxFnClosureAllocs
  maxFnIndirectCalls := max dst.maxFnIndirectCalls src.maxFnIndirectCalls
  maxFnBoxAllocs := max dst.maxFnBoxAllocs src.maxFnBoxAllocs
  totalIrOps := dst.totalIrOps + src.totalIrOps
  totalHeapObjects := dst.totalHeapObjects + src.totalHeapObjects
  totalHeapBytes := dst.totalHeapBytes + src.totalHeapBytes
  selfLoops := dst.selfLoops + src.selfLoops
  nodes := dst.nodes ++ src.nodes
  adj := src.adj.foldl (fun acc k v => acc.insert k v) dst.adj

public def checkBucketBudget (bucket : ExecPackageBucket) (st : BucketStats)
    (b : PackageBudget) : Except String Unit := do
  let lbl := bucket.label
  unless st.maxFnIrOps ≤ b.maxFnIrOps do
    throw (lbl ++ ": max function IR ops " ++ formatNat st.maxFnIrOps ++
      " exceeds budget " ++ formatNat b.maxFnIrOps)
  unless st.maxFnHeapObjects ≤ b.maxFnHeapObjects do
    throw (lbl ++ ": max function heap objects " ++ formatNat st.maxFnHeapObjects ++
      " exceeds budget " ++ formatNat b.maxFnHeapObjects)
  unless st.maxFnHeapBytes ≤ b.maxFnHeapBytes do
    throw (lbl ++ ": max function heap bytes " ++ formatNat st.maxFnHeapBytes ++
      " exceeds budget " ++ formatNat b.maxFnHeapBytes)
  unless st.maxFnClosureAllocs ≤ b.maxFnClosureAllocs do
    throw (lbl ++ ": max function closure allocations " ++ formatNat st.maxFnClosureAllocs ++
      " exceeds budget " ++ formatNat b.maxFnClosureAllocs)
  unless st.maxFnIndirectCalls ≤ b.maxFnIndirectCalls do
    throw (lbl ++ ": max function indirect calls " ++ formatNat st.maxFnIndirectCalls ++
      " exceeds budget " ++ formatNat b.maxFnIndirectCalls)
  unless st.maxFnBoxAllocs ≤ b.maxFnBoxAllocs do
    throw (lbl ++ ": max function heap-box allocations " ++ formatNat st.maxFnBoxAllocs ++
      " exceeds budget " ++ formatNat b.maxFnBoxAllocs)
  unless st.totalIrOps ≤ b.maxTotalIrOps do
    throw (lbl ++ ": total package IR ops " ++ formatNat st.totalIrOps ++
      " exceeds budget " ++ formatNat b.maxTotalIrOps)
  unless st.totalHeapObjects ≤ b.maxTotalHeapObjects do
    throw (lbl ++ ": total package heap objects " ++ formatNat st.totalHeapObjects ++
      " exceeds budget " ++ formatNat b.maxTotalHeapObjects)
  unless st.totalHeapBytes ≤ b.maxTotalHeapBytes do
    throw (lbl ++ ": total package heap bytes " ++ formatNat st.totalHeapBytes ++
      " exceeds budget " ++ formatNat b.maxTotalHeapBytes)

public def checkMutualSCCs (bucket : ExecPackageBucket) (nodes : Array Name)
    (adj : NameMap (List Name)) : IO Nat := do
  let nodeSet : NameSet := nodes.foldl (fun s n => s.insert n) {}
  let mut filteredAdj : NameMap (List Name) := {}
  for u in nodes do
    let inPkg := ((adj.find? u).getD []).filter nodeSet.contains
    filteredAdj := filteredAdj.insert u inPkg
  let mutualSCCs := findMutualRecursionSCCs nodes filteredAdj
  let unreviewedSCCs := mutualSCCs.filter fun scc => !isReviewedMutualSCC bucket scc
  unless unreviewedSCCs.isEmpty do
    let rendered := unreviewedSCCs.toList.map fun scc =>
      "[" ++ String.intercalate ", " (scc.toList.map formatName) ++ "]"
    let msg := s!"runtime resource: unreviewed mutual recursion cycle(s) in {bucket.label}: " ++
      String.intercalate "; " rendered
    throw (IO.userError msg)
  return mutualSCCs.size

public theorem selfCheck_scc_refusal :
    (findMutualRecursionSCCsIdx 2 #[[1], [0]]).size = 1 ∧
    (findMutualRecursionSCCsIdx 2 #[[1], []]).size = 0 ∧
    isReviewedMutualSCC .contractsExec #[
      mkPrivName `AcornContracts.Json `Acorn.Json.fields,
      mkPrivName `AcornContracts.Json `Acorn.Json.value,
      mkPrivName `AcornContracts.Json `Acorn.Json.elements] = true ∧
    isReviewedMutualSCC .contractsExec #[
      mkPrivName `AcornContracts.Json `Acorn.Json.fields,
      mkPrivName `AcornContracts.Json `Acorn.Json.value] = false ∧
    isReviewedMutualSCC .candidateExec #[
      mkPrivName `AcornContracts.Json `Acorn.Json.fields,
      mkPrivName `AcornContracts.Json `Acorn.Json.value,
      mkPrivName `AcornContracts.Json `Acorn.Json.elements] = false := by
  decide

end AcornNativeRuntimeResources
