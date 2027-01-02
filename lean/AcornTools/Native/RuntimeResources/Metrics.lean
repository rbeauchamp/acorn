module

public import Lean.Compiler.IR.Basic
import AcornTools.Artifacts
import AcornTools.ModuleInventory

namespace AcornNativeRuntimeResources
open Lean Lean.IR

public structure IRMetrics where
  irOps : Nat := 0
  directCalls : Nat := 0
  indirectCalls : Nat := 0
  closureAllocs : Nat := 0
  ctorAllocs : Nat := 0
  reuseAllocs : Nat := 0
  boxAllocs : Nat := 0
  taggedBoxes : Nat := 0
  heapObjects : Nat := 0
  heapBytes : Nat := 0
  rcOps : Nat := 0
  branches : Nat := 0
  selfTailCalls : Nat := 0
  selfNonTailCalls : Nat := 0
  deriving BEq, DecidableEq, Repr

@[expose] public def IRMetrics.zero : IRMetrics := {}

@[expose] public def IRMetrics.seq (a b : IRMetrics) : IRMetrics where
  irOps := a.irOps + b.irOps
  directCalls := a.directCalls + b.directCalls
  indirectCalls := a.indirectCalls + b.indirectCalls
  closureAllocs := a.closureAllocs + b.closureAllocs
  ctorAllocs := a.ctorAllocs + b.ctorAllocs
  reuseAllocs := a.reuseAllocs + b.reuseAllocs
  boxAllocs := a.boxAllocs + b.boxAllocs
  taggedBoxes := a.taggedBoxes + b.taggedBoxes
  heapObjects := a.heapObjects + b.heapObjects
  heapBytes := a.heapBytes + b.heapBytes
  rcOps := a.rcOps + b.rcOps
  branches := a.branches + b.branches
  selfTailCalls := a.selfTailCalls + b.selfTailCalls
  selfNonTailCalls := a.selfNonTailCalls + b.selfNonTailCalls

@[expose] public def IRMetrics.altMax (a b : IRMetrics) : IRMetrics where
  irOps := max a.irOps b.irOps
  directCalls := max a.directCalls b.directCalls
  indirectCalls := max a.indirectCalls b.indirectCalls
  closureAllocs := max a.closureAllocs b.closureAllocs
  ctorAllocs := max a.ctorAllocs b.ctorAllocs
  reuseAllocs := max a.reuseAllocs b.reuseAllocs
  boxAllocs := max a.boxAllocs b.boxAllocs
  taggedBoxes := max a.taggedBoxes b.taggedBoxes
  heapObjects := max a.heapObjects b.heapObjects
  heapBytes := max a.heapBytes b.heapBytes
  rcOps := max a.rcOps b.rcOps
  branches := max a.branches b.branches
  selfTailCalls := max a.selfTailCalls b.selfTailCalls
  selfNonTailCalls := max a.selfNonTailCalls b.selfNonTailCalls

@[expose] public def isScalarCtor (info : CtorInfo) : Bool :=
  info.size == 0 && info.usize == 0 && info.ssize == 0

@[expose] public def ctorHeapBytes (info : CtorInfo) : Nat :=
  if isScalarCtor info then 0
  else 8 + 8 * info.size + 8 * info.usize + info.ssize

@[expose] public def closureHeapBytes (numFixed : Nat) : Nat :=
  24 + 8 * numFixed

@[expose] public def boxHeapBytes : IRType → Nat
  | .uint8 | .uint16 | .uint32 => 0
  | .float32 => 12
  | .uint64 | .usize | .float => 16
  | _ => 16

@[expose] public def boxAllocatesHeap : IRType → Bool
  | .uint8 | .uint16 | .uint32 => false
  | _ => true

@[expose] public def exprMetrics (e : IR.Expr) : IRMetrics :=
  match e with
  | .ctor info _ =>
    if isScalarCtor info then { irOps := 1 }
    else { irOps := 1, ctorAllocs := 1, heapObjects := 1, heapBytes := ctorHeapBytes info }
  | .reset _ _ => { irOps := 1 }
  | .reuse _ info _ _ =>
    if isScalarCtor info then { irOps := 1 }
    else { irOps := 1, reuseAllocs := 1, heapObjects := 1, heapBytes := ctorHeapBytes info }
  | .proj _ _ => { irOps := 1 }
  | .uproj _ _ => { irOps := 1 }
  | .sproj _ _ _ => { irOps := 1 }
  | .fap _ _ => { irOps := 1, directCalls := 1 }
  | .pap _ ys =>
    { irOps := 1, closureAllocs := 1, heapObjects := 1, heapBytes := closureHeapBytes ys.size }
  | .ap _ _ => { irOps := 1, indirectCalls := 1 }
  | .box ty _ =>
    if boxAllocatesHeap ty then
      { irOps := 1, boxAllocs := 1, heapObjects := 1, heapBytes := boxHeapBytes ty }
    else
      { irOps := 1, taggedBoxes := 1 }
  | .unbox _ => { irOps := 1 }
  | .lit _ => { irOps := 1 }
  | .isShared _ => { irOps := 1 }

private abbrev JoinMetrics := List (JoinPointId × Nat × IRMetrics)

private def lookupJoin (joins : JoinMetrics) (j : JoinPointId) : Option (Nat × IRMetrics) :=
  (joins.find? fun entry => entry.1 == j).map fun entry => (entry.2.1, entry.2.2)

private def formatNatDigits : Nat → Nat → List Char
  | 0, _ => []
  | fuel + 1, n =>
    let d := Char.ofNat ('0'.toNat + n % 10)
    if n < 10 then [d] else formatNatDigits fuel (n / 10) ++ [d]

public def formatNat (n : Nat) : String :=
  String.ofList (formatNatDigits (n + 1) n)

@[expose] public def formatName : Name → String
  | .anonymous => ""
  | .str .anonymous seg => seg
  | .str parent seg => formatName parent ++ "." ++ seg
  | .num .anonymous n => formatNat n
  | .num parent n => formatName parent ++ "." ++ formatNat n

@[expose] public def appendNameLocal (base : Name) : Name → Name
  | .anonymous => base
  | .str parent seg => .str (appendNameLocal base parent) seg
  | .num parent n => .num (appendNameLocal base parent) n

@[expose] public def mkPrivName (owner logical : Name) : Name :=
  appendNameLocal (.num (appendNameLocal `_private owner) 0) logical

private def extractFnMetricsAux (owner : Name) (joins : JoinMetrics) :
    Nat → FnBody → Except String IRMetrics
  | 0, _ => .error (formatName owner ++ ": IR resource extraction depth exceeded")
  | fuel + 1, body =>
    match body with
    | .vdecl x _ e rest => do
      let selfStep : Option IRMetrics := match e with
        | .fap fn _ =>
          if AcornArtifacts.nameEq fn owner then
            match rest with
            | .ret (.var y) =>
              if x.idx == y.idx then some { irOps := 2, directCalls := 1, selfTailCalls := 1 }
              else some { irOps := 1, directCalls := 1, selfNonTailCalls := 1 }
            | _ => some { irOps := 1, directCalls := 1, selfNonTailCalls := 1 }
          else none
        | _ => none
      match selfStep with
      | some m =>
        if m.selfTailCalls > 0 then
          return m
        else
          let tail ← extractFnMetricsAux owner joins fuel rest
          return IRMetrics.seq m tail
      | none =>
        let here := exprMetrics e
        let tail ← extractFnMetricsAux owner joins fuel rest
        return IRMetrics.seq here tail
    | .jdecl j params val rest => do
      if joins.any (fun entry => entry.1 == j) then
        throw (formatName owner ++ ": duplicate join point id")
      let valMetrics ← extractFnMetricsAux owner joins fuel val
      extractFnMetricsAux owner ((j, params.size, valMetrics) :: joins) fuel rest
    | .jmp j args => do
      let some (arity, targetMetrics) := lookupJoin joins j
        | throw (formatName owner ++ ": jump to undeclared or cyclic join point")
      unless args.size == arity do
        throw (formatName owner ++ ": join point arity mismatch")
      return IRMetrics.seq { irOps := 1 } targetMetrics
    | .set _ _ _ rest => do
      return IRMetrics.seq { irOps := 1 } (← extractFnMetricsAux owner joins fuel rest)
    | .setTag _ _ rest => do
      return IRMetrics.seq { irOps := 1 } (← extractFnMetricsAux owner joins fuel rest)
    | .uset _ _ _ rest => do
      return IRMetrics.seq { irOps := 1 } (← extractFnMetricsAux owner joins fuel rest)
    | .sset _ _ _ _ _ rest => do
      return IRMetrics.seq { irOps := 1 } (← extractFnMetricsAux owner joins fuel rest)
    | .inc _ _ _ _ rest => do
      return IRMetrics.seq { irOps := 1, rcOps := 1 } (← extractFnMetricsAux owner joins fuel rest)
    | .dec _ _ _ _ rest => do
      return IRMetrics.seq { irOps := 1, rcOps := 1 } (← extractFnMetricsAux owner joins fuel rest)
    | .del _ rest => do
      return IRMetrics.seq { irOps := 1, rcOps := 1 } (← extractFnMetricsAux owner joins fuel rest)
    | .case _ _ _ alts => do
      let mut best : IRMetrics := IRMetrics.zero
      let mut first := true
      for alt in alts do
        let branchBody := match alt with
          | .ctor _ b => b
          | .default b => b
        let m ← extractFnMetricsAux owner joins fuel branchBody
        if first then
          best := m
          first := false
        else
          best := IRMetrics.altMax best m
      return IRMetrics.seq { irOps := 1, branches := 1 } best
    | .ret _ => return { irOps := 1 }
    | .unreachable => return { irOps := 1 }

public def extractFnMetrics (owner : Name) (body : FnBody) : Except String IRMetrics :=
  extractFnMetricsAux owner [] 8192 body

public structure StaticEmitCounts where
  ctorAllocs : Nat := 0
  reuseAllocs : Nat := 0
  closureAllocs : Nat := 0
  indirectCalls : Nat := 0
  heapBoxAllocs : Nat := 0
  deriving BEq, DecidableEq, Repr

@[expose] public def StaticEmitCounts.add (a b : StaticEmitCounts) : StaticEmitCounts where
  ctorAllocs := a.ctorAllocs + b.ctorAllocs
  reuseAllocs := a.reuseAllocs + b.reuseAllocs
  closureAllocs := a.closureAllocs + b.closureAllocs
  indirectCalls := a.indirectCalls + b.indirectCalls
  heapBoxAllocs := a.heapBoxAllocs + b.heapBoxAllocs

@[expose] public def exprStaticCounts : IR.Expr → StaticEmitCounts
  | .ctor info _ => if isScalarCtor info then {} else { ctorAllocs := 1 }
  | .reuse _ info _ _ => if isScalarCtor info then {} else { reuseAllocs := 1 }
  | .pap _ _ => { closureAllocs := 1 }
  | .ap _ _ => { indirectCalls := 1 }
  | .box ty _ => if boxAllocatesHeap ty then { heapBoxAllocs := 1 } else {}
  | .reset _ _ | .proj _ _ | .uproj _ _ | .sproj _ _ _ | .fap _ _ | .unbox _ | .lit _
  | .isShared _ => {}

mutual
@[expose] public def bodyStaticCounts : FnBody → StaticEmitCounts
  | .vdecl _ _ e rest => StaticEmitCounts.add (exprStaticCounts e) (bodyStaticCounts rest)
  | .jdecl _ _ val rest => StaticEmitCounts.add (bodyStaticCounts val) (bodyStaticCounts rest)
  | .set _ _ _ rest | .setTag _ _ rest | .uset _ _ _ rest | .sset _ _ _ _ _ rest
  | .inc _ _ _ _ rest | .dec _ _ _ _ rest | .del _ rest => bodyStaticCounts rest
  | .case _ _ _ alts => altsStaticCounts alts.toList
  | .ret _ | .jmp _ _ | .unreachable => {}

@[expose] public def altsStaticCounts : List Alt → StaticEmitCounts
  | [] => {}
  | .ctor _ b :: rest => StaticEmitCounts.add (bodyStaticCounts b) (altsStaticCounts rest)
  | .default b :: rest => StaticEmitCounts.add (bodyStaticCounts b) (altsStaticCounts rest)
end

@[expose] public def extractStaticCounts (body : FnBody) : StaticEmitCounts :=
  bodyStaticCounts body

mutual
private def collectDirectCallsBody : FnBody → List Name → List Name
  | .vdecl _ _ (.fap fn _) rest, acc => collectDirectCallsBody rest (fn :: acc)
  | .vdecl _ _ _ rest, acc => collectDirectCallsBody rest acc
  | .jdecl _ _ val rest, acc => collectDirectCallsBody rest (collectDirectCallsBody val acc)
  | .set _ _ _ rest, acc | .setTag _ _ rest, acc | .uset _ _ _ rest, acc
  | .sset _ _ _ _ _ rest, acc | .inc _ _ _ _ rest, acc | .dec _ _ _ _ rest, acc
  | .del _ rest, acc => collectDirectCallsBody rest acc
  | .case _ _ _ alts, acc => collectDirectCallsAlts alts.toList acc
  | .ret _, acc | .jmp _ _, acc | .unreachable, acc => acc

private def collectDirectCallsAlts : List Alt → List Name → List Name
  | [], acc => acc
  | .ctor _ b :: rest, acc => collectDirectCallsAlts rest (collectDirectCallsBody b acc)
  | .default b :: rest, acc => collectDirectCallsAlts rest (collectDirectCallsBody b acc)
end

public def collectDirectCalls (body : FnBody) : List Name :=
  (collectDirectCallsBody body []).eraseDups

public inductive ExecPackageBucket where
  | contractsExec
  | worldsExec
  | primitivesExec
  | candidateExec
  | baselineExec
  deriving DecidableEq, Repr

@[expose] public def ExecPackageBucket.beq : ExecPackageBucket → ExecPackageBucket → Bool
  | .contractsExec, .contractsExec => true
  | .worldsExec, .worldsExec => true
  | .primitivesExec, .primitivesExec => true
  | .candidateExec, .candidateExec => true
  | .baselineExec, .baselineExec => true
  | _, _ => false

public instance : BEq ExecPackageBucket where
  beq := ExecPackageBucket.beq

public def ExecPackageBucket.label : ExecPackageBucket → String
  | .contractsExec => "acorn-contracts-exec"
  | .worldsExec => "acorn-worlds"
  | .primitivesExec => "acorn-primitives"
  | .candidateExec => "acorn-candidate"
  | .baselineExec => "acorn"

public def classifyBucket (isRoot : Bool) (pkgOwner? : Option Name) (mod : Name) :
    Except String ExecPackageBucket := do
  let tier? ←
    if isRoot then
      if let some pkg := pkgOwner? then
        throw ("root executing module " ++ formatName mod ++
          " has unexpected external package owner: " ++ formatName pkg)
      pure (AcornModuleInventory.moduleTier? (some `acorn) mod)
    else
      match pkgOwner? with
      | some pkg =>
        if AcornArtifacts.nameEq pkg `acorn then
          throw ("external executing module " ++ formatName mod ++
            " cannot claim root package owner acorn")
        pure (AcornModuleInventory.moduleTier? (some pkg) mod)
      | none =>
        throw ("external executing module " ++ formatName mod ++ " lacks manifest package owner")
  match tier? with
  | some .contractsExec => .ok .contractsExec
  | some .worldsExec => .ok .worldsExec
  | some .primitivesExec => .ok .primitivesExec
  | some .candidateExec => .ok .candidateExec
  | some .baselineExec => .ok .baselineExec
  | some _ =>
    throw ("non-executing module tier for " ++ formatName mod)
  | none =>
    throw ("unrecognized executing package or module tier for " ++ formatName mod)

public def syntheticBranchHeapBody : FnBody :=
  .case `Bool ⟨0⟩ .uint8 #[
    .ctor ⟨`Bool.false, 0, 0, 0, 0⟩
      (.vdecl ⟨1⟩ .object (.ctor ⟨`List.cons, 1, 2, 0, 0⟩ #[.var ⟨0⟩, .var ⟨0⟩]) (.ret (.var ⟨1⟩))),
    .ctor ⟨`Bool.true, 1, 0, 0, 0⟩
      (.vdecl ⟨2⟩ .object (.pap `Acorn.cb #[.var ⟨0⟩, .var ⟨0⟩])
        (.vdecl ⟨3⟩ .object (.ap ⟨2⟩ #[.var ⟨0⟩]) (.ret (.var ⟨3⟩))))
  ]

private def syntheticCyclicJoinBody : FnBody :=
  .jmp ⟨0⟩ #[]

public theorem extractStaticCounts_syntheticBranchHeapBody :
    extractStaticCounts syntheticBranchHeapBody =
      { ctorAllocs := 1, reuseAllocs := 0, closureAllocs := 1, indirectCalls := 1,
        heapBoxAllocs := 0 } := by
  decide

private theorem selfCheck_heap_sizing_and_metrics :
    ctorHeapBytes ⟨`Bool.true, 1, 0, 0, 0⟩ = 0 ∧
    ctorHeapBytes ⟨`List.cons, 1, 2, 0, 0⟩ = 24 ∧
    closureHeapBytes 2 = 40 ∧
    boxHeapBytes .uint8 = 0 ∧
    boxHeapBytes .uint32 = 0 ∧
    boxHeapBytes .float32 = 12 ∧
    boxHeapBytes .uint64 = 16 ∧
    boxHeapBytes .float = 16 ∧
    (extractFnMetrics `Test.branch syntheticBranchHeapBody).toOption =
      some ⟨4, 0, 1, 1, 1, 0, 0, 0, 1, 40, 0, 1, 0, 0⟩ ∧
    (extractFnMetrics `Test.badJoin syntheticCyclicJoinBody).isOk = false := by
  decide

public theorem selfCheck_classifyBucket :
    (classifyBucket true none `AcornCandidate.V2).toOption = some .candidateExec ∧
    (classifyBucket true none `Acorn.Candidate.V2).toOption = some .candidateExec ∧
    (classifyBucket true none `Entry.Candidate.V2).toOption = some .candidateExec ∧
    (classifyBucket true none `Entry.WireAgent).toOption = some .baselineExec ∧
    (classifyBucket true none `AcornContracts.Codec).toOption = some .contractsExec ∧
    (classifyBucket true none `Acorn.SwiftTd).toOption = some .baselineExec ∧
    (classifyBucket true none `AcornVerif.Kernel).isOk = false ∧
    (classifyBucket true (some `«acorn-worlds») `AcornWorlds.Action).isOk = false ∧
    (classifyBucket false (some `«acorn-contracts-exec») `AcornContracts.Codec).toOption =
      some .contractsExec ∧
    (classifyBucket false (some `acorn) `Acorn.SwiftTd).isOk = false ∧
    (classifyBucket false (some `«unknown-pkg») `Foo).isOk = false ∧
    (classifyBucket false none `Acorn.State).isOk = false := by
  decide

private theorem moduleTier?_primitives_pkg (mod : Name)
    (hNotTooling : AcornModuleInventory.isToolingModule mod = false) :
    AcornModuleInventory.moduleTier? (some `«acorn-primitives») mod = some .primitivesExec := by
  simp [AcornModuleInventory.moduleTier?, hNotTooling,
    AcornModuleInventory.workspacePackageTier?, AcornModuleInventory.nameEq]

private theorem classifyBucket_external_primitives_tier (pkg mod : Name)
    (hNotRoot : AcornArtifacts.nameEq pkg `acorn = false)
    (hTier : AcornModuleInventory.moduleTier? (some pkg) mod = some .primitivesExec) :
    classifyBucket false (some pkg) mod = .ok .primitivesExec := by
  simp [classifyBucket, hNotRoot, hTier, pure, Except.pure, bind, Except.bind]

private theorem classifyBucket_primitives_external (mod : Name)
    (hTier : AcornModuleInventory.moduleTier? (some `«acorn-primitives») mod =
      some .primitivesExec) :
    classifyBucket false (some `«acorn-primitives») mod = .ok .primitivesExec :=
  classifyBucket_external_primitives_tier `«acorn-primitives» mod (by decide) hTier

private theorem classifyBucket_root_rejects_pkg (pkg mod : Name) :
    (classifyBucket true (some pkg) mod).isOk = false := by
  simp [classifyBucket, throw, throwThe, MonadExceptOf.throw, bind, Except.bind,
    Except.isOk, Except.toBool]

end AcornNativeRuntimeResources
