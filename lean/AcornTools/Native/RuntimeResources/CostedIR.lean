module

public import Lean.Environment
public import Lean.Compiler.IR.Basic
public import Lean.Data.NameMap.Basic
public import Lean.Meta.Match.MatcherInfo
public import Lean.Meta.Constructions.SparseCasesOn
public import Std.Data.TreeMap.Basic
public import AcornTools.Native.IRCheck
public import AcornTools.Native.RuntimeResources.Metrics
public import AcornTools.Native.RuntimeResources.CEmit
public import AcornTools.Native.RuntimeResources.StaticConsts
public import AcornTools.Native.RuntimeResources.Policy
public import AcornTools.Native.RuntimeResources.CostedAllowlist
public import AcornTools.Native.RuntimeResources.Costed
public import AcornTools.Artifacts
import Lean.Compiler.IR.CompilerM
import Std.Data.TreeMap.Lemmas

namespace AcornNativeRuntimeResources
open Lean Lean.IR AcornNativeIRCheck

@[expose] public def IRMetrics.le (a b : IRMetrics) : Prop :=
  a.irOps ≤ b.irOps ∧
  a.directCalls ≤ b.directCalls ∧
  a.indirectCalls ≤ b.indirectCalls ∧
  a.closureAllocs ≤ b.closureAllocs ∧
  a.ctorAllocs ≤ b.ctorAllocs ∧
  a.reuseAllocs ≤ b.reuseAllocs ∧
  a.boxAllocs ≤ b.boxAllocs ∧
  a.taggedBoxes ≤ b.taggedBoxes ∧
  a.heapObjects ≤ b.heapObjects ∧
  a.heapBytes ≤ b.heapBytes ∧
  a.rcOps ≤ b.rcOps ∧
  a.branches ≤ b.branches ∧
  a.selfTailCalls ≤ b.selfTailCalls ∧
  a.selfNonTailCalls ≤ b.selfNonTailCalls

public theorem IRMetrics.le_refl (a : IRMetrics) : IRMetrics.le a a := by
  exact ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _,
    Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _,
    Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩

public theorem IRMetrics.le_trans {a b c : IRMetrics}
    (h1 : IRMetrics.le a b) (h2 : IRMetrics.le b c) : IRMetrics.le a c := by
  rcases h1 with ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩
  rcases h2 with ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14⟩
  exact ⟨Nat.le_trans a1 b1, Nat.le_trans a2 b2, Nat.le_trans a3 b3, Nat.le_trans a4 b4,
    Nat.le_trans a5 b5, Nat.le_trans a6 b6, Nat.le_trans a7 b7, Nat.le_trans a8 b8,
    Nat.le_trans a9 b9, Nat.le_trans a10 b10, Nat.le_trans a11 b11, Nat.le_trans a12 b12,
    Nat.le_trans a13 b13, Nat.le_trans a14 b14⟩

public theorem IRMetrics.zero_le (a : IRMetrics) : IRMetrics.le IRMetrics.zero a := by
  exact ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _,
    Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _,
    Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩

public theorem IRMetrics.le_seq_left (a b : IRMetrics) : IRMetrics.le a (IRMetrics.seq a b) := by
  exact ⟨Nat.le_add_right _ _, Nat.le_add_right _ _, Nat.le_add_right _ _, Nat.le_add_right _ _,
    Nat.le_add_right _ _, Nat.le_add_right _ _, Nat.le_add_right _ _, Nat.le_add_right _ _,
    Nat.le_add_right _ _, Nat.le_add_right _ _, Nat.le_add_right _ _, Nat.le_add_right _ _,
    Nat.le_add_right _ _, Nat.le_add_right _ _⟩

public theorem IRMetrics.le_seq_right (a b : IRMetrics) : IRMetrics.le b (IRMetrics.seq a b) := by
  exact ⟨Nat.le_add_left _ _, Nat.le_add_left _ _, Nat.le_add_left _ _, Nat.le_add_left _ _,
    Nat.le_add_left _ _, Nat.le_add_left _ _, Nat.le_add_left _ _, Nat.le_add_left _ _,
    Nat.le_add_left _ _, Nat.le_add_left _ _, Nat.le_add_left _ _, Nat.le_add_left _ _,
    Nat.le_add_left _ _, Nat.le_add_left _ _⟩

public theorem IRMetrics.seq_mono {a₁ a₂ b₁ b₂ : IRMetrics}
    (ha : IRMetrics.le a₁ a₂) (hb : IRMetrics.le b₁ b₂) :
    IRMetrics.le (IRMetrics.seq a₁ b₁) (IRMetrics.seq a₂ b₂) := by
  rcases ha with ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩
  rcases hb with ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14⟩
  exact ⟨Nat.add_le_add a1 b1, Nat.add_le_add a2 b2, Nat.add_le_add a3 b3, Nat.add_le_add a4 b4,
    Nat.add_le_add a5 b5, Nat.add_le_add a6 b6, Nat.add_le_add a7 b7, Nat.add_le_add a8 b8,
    Nat.add_le_add a9 b9, Nat.add_le_add a10 b10, Nat.add_le_add a11 b11, Nat.add_le_add a12 b12,
    Nat.add_le_add a13 b13, Nat.add_le_add a14 b14⟩

public theorem IRMetrics.le_altMax_left (a b : IRMetrics) :
    IRMetrics.le a (IRMetrics.altMax a b) := by
  exact ⟨Nat.le_max_left _ _, Nat.le_max_left _ _, Nat.le_max_left _ _, Nat.le_max_left _ _,
    Nat.le_max_left _ _, Nat.le_max_left _ _, Nat.le_max_left _ _, Nat.le_max_left _ _,
    Nat.le_max_left _ _, Nat.le_max_left _ _, Nat.le_max_left _ _, Nat.le_max_left _ _,
    Nat.le_max_left _ _, Nat.le_max_left _ _⟩

public theorem IRMetrics.le_altMax_right (a b : IRMetrics) :
    IRMetrics.le b (IRMetrics.altMax a b) := by
  exact ⟨Nat.le_max_right _ _, Nat.le_max_right _ _, Nat.le_max_right _ _, Nat.le_max_right _ _,
    Nat.le_max_right _ _, Nat.le_max_right _ _, Nat.le_max_right _ _, Nat.le_max_right _ _,
    Nat.le_max_right _ _, Nat.le_max_right _ _, Nat.le_max_right _ _, Nat.le_max_right _ _,
    Nat.le_max_right _ _, Nat.le_max_right _ _⟩

public theorem IRMetrics.altMax_le {a b c : IRMetrics}
    (ha : IRMetrics.le a c) (hb : IRMetrics.le b c) :
    IRMetrics.le (IRMetrics.altMax a b) c := by
  rcases ha with ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩
  rcases hb with ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14⟩
  exact ⟨Nat.max_le.mpr ⟨a1, b1⟩, Nat.max_le.mpr ⟨a2, b2⟩, Nat.max_le.mpr ⟨a3, b3⟩,
    Nat.max_le.mpr ⟨a4, b4⟩, Nat.max_le.mpr ⟨a5, b5⟩, Nat.max_le.mpr ⟨a6, b6⟩,
    Nat.max_le.mpr ⟨a7, b7⟩, Nat.max_le.mpr ⟨a8, b8⟩, Nat.max_le.mpr ⟨a9, b9⟩,
    Nat.max_le.mpr ⟨a10, b10⟩, Nat.max_le.mpr ⟨a11, b11⟩, Nat.max_le.mpr ⟨a12, b12⟩,
    Nat.max_le.mpr ⟨a13, b13⟩, Nat.max_le.mpr ⟨a14, b14⟩⟩

public theorem IRMetrics.altMax_mono {a₁ a₂ b₁ b₂ : IRMetrics}
    (ha : IRMetrics.le a₁ a₂) (hb : IRMetrics.le b₁ b₂) :
    IRMetrics.le (IRMetrics.altMax a₁ b₁) (IRMetrics.altMax a₂ b₂) :=
  IRMetrics.altMax_le
    (IRMetrics.le_trans ha (IRMetrics.le_altMax_left a₂ b₂))
    (IRMetrics.le_trans hb (IRMetrics.le_altMax_right a₂ b₂))

@[expose] public def IRMetrics.scale (k : Nat) (m : IRMetrics) : IRMetrics where
  irOps := k * m.irOps
  directCalls := k * m.directCalls
  indirectCalls := k * m.indirectCalls
  closureAllocs := k * m.closureAllocs
  ctorAllocs := k * m.ctorAllocs
  reuseAllocs := k * m.reuseAllocs
  boxAllocs := k * m.boxAllocs
  taggedBoxes := k * m.taggedBoxes
  heapObjects := k * m.heapObjects
  heapBytes := k * m.heapBytes
  rcOps := k * m.rcOps
  branches := k * m.branches
  selfTailCalls := k * m.selfTailCalls
  selfNonTailCalls := k * m.selfNonTailCalls

public theorem IRMetrics.scale_mono {a b : IRMetrics} (k : Nat)
    (h : IRMetrics.le a b) : IRMetrics.le (IRMetrics.scale k a) (IRMetrics.scale k b) := by
  rcases h with ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩
  exact ⟨Nat.mul_le_mul_left k a1, Nat.mul_le_mul_left k a2, Nat.mul_le_mul_left k a3,
    Nat.mul_le_mul_left k a4, Nat.mul_le_mul_left k a5, Nat.mul_le_mul_left k a6,
    Nat.mul_le_mul_left k a7, Nat.mul_le_mul_left k a8, Nat.mul_le_mul_left k a9,
    Nat.mul_le_mul_left k a10, Nat.mul_le_mul_left k a11, Nat.mul_le_mul_left k a12,
    Nat.mul_le_mul_left k a13, Nat.mul_le_mul_left k a14⟩

public theorem IRMetrics.le_scale {k : Nat} (hk : 1 ≤ k) (m : IRMetrics) :
    IRMetrics.le m (IRMetrics.scale k m) := by
  have aux : ∀ n : Nat, n ≤ k * n := fun n => by
    simpa [Nat.one_mul] using Nat.mul_le_mul_right n hk
  exact ⟨aux _, aux _, aux _, aux _, aux _, aux _, aux _, aux _, aux _, aux _,
    aux _, aux _, aux _, aux _⟩

public theorem checkBudget_ok_iff (label : String) (m : IRMetrics) (b : CodecBudgetSpec) :
    checkBudget label m b = .ok () ↔
      m.irOps ≤ b.maxIrOps ∧
      m.heapObjects ≤ b.maxHeapObjects ∧
      m.heapBytes ≤ b.maxHeapBytes ∧
      m.closureAllocs ≤ b.maxClosureAllocs ∧
      m.indirectCalls ≤ b.maxIndirectCalls ∧
      m.boxAllocs ≤ b.maxBoxAllocs := by
  unfold checkBudget
  by_cases h1 : m.irOps ≤ b.maxIrOps <;>
  by_cases h2 : m.heapObjects ≤ b.maxHeapObjects <;>
  by_cases h3 : m.heapBytes ≤ b.maxHeapBytes <;>
  by_cases h4 : m.closureAllocs ≤ b.maxClosureAllocs <;>
  by_cases h5 : m.indirectCalls ≤ b.maxIndirectCalls <;>
  by_cases h6 : m.boxAllocs ≤ b.maxBoxAllocs <;>
  simp [h1, h2, h3, h4, h5, h6, bind, Except.bind, pure, Except.pure, throw, throwThe,
    MonadExceptOf.throw]

public theorem checkBudget_mono {label : String} {a b : IRMetrics} {spec : CodecBudgetSpec}
    (hle : IRMetrics.le a b) (hok : checkBudget label b spec = .ok ()) :
    checkBudget label a spec = .ok () := by
  rw [checkBudget_ok_iff] at hok ⊢
  rcases hle with ⟨hOps, _, hInd, hClos, _, _, hBox, _, hObj, hBytes, _, _, _, _⟩
  rcases hok with ⟨b1, b2, b3, b4, b5, b6⟩
  exact ⟨Nat.le_trans hOps b1, Nat.le_trans hObj b2, Nat.le_trans hBytes b3,
    Nat.le_trans hClos b4, Nat.le_trans hInd b5, Nat.le_trans hBox b6⟩

public inductive CVerifyStatus where
  | fnVerified (cSym : String)
  | staticConstVerified (cSym : String)
  | zeroAllocScalarConst (cSym : String)
  deriving BEq, DecidableEq, Repr

@[expose] public def verifyIRDeclAgainstCEmit (cSym stem : String) (decl : Decl)
    (cEmit? : Option CEmitCounts) (dupFn : Bool)
    (staticConsts : Std.TreeMap String StaticConstCounts compare) :
    Except String CVerifyStatus := do
  match decl with
  | .extern name .. =>
    throw (formatName name ++ ": unreviewed extern declaration in CostedWith IR/C correspondence")
  | .fdecl name params _ body _ =>
    let irStatic := extractStaticCounts body
    match cEmit? with
    | some cCounts =>
      checkCEmitCorrespondence cSym irStatic cCounts
      return .fnVerified cSym
    | none =>
      match checkMissingCFunctionEmit cSym stem params.isEmpty irStatic dupFn staticConsts with
      | .ok true => return .staticConstVerified cSym
      | .ok false => return .zeroAllocScalarConst cSym
      | .error msg => throw (formatName name ++ ": " ++ msg)

@[expose] public def verifyIRDeclAgainstC (cSym stem : String) (decl : Decl)
    (cIndex : CFunctionIndex)
    (staticConsts : Std.TreeMap String StaticConstCounts compare) :
    Except String CVerifyStatus :=
  verifyIRDeclAgainstCEmit cSym stem decl
    ((lookupCFunctionBody cIndex cSym).map countCEmit)
    (hasDuplicateCFn cIndex cSym)
    staticConsts

@[expose] public def hasStrPrefix (s pfx : String) : Bool :=
  pfx.toList.isPrefixOf s.toList

@[expose] public def isCompilerSuffixSeg (s : String) : Bool :=
  s == "_redArg" || s == "_boxed" || hasStrPrefix s "_boxed_const_" ||
  s == "_lam" || hasStrPrefix s "_lam_" ||
  s == "_elam" || hasStrPrefix s "_elam_" || hasStrPrefix s "_elambda" ||
  s == "_closed" || hasStrPrefix s "_closed_" ||
  s == "_jp" || hasStrPrefix s "_jp_" ||
  hasStrPrefix s "_cstage"

@[expose] public def stripCompilerSuffixesAux : Nat → Name → Name
  | 0, n => n
  | fuel + 1, .str parent seg =>
    if isCompilerSuffixSeg seg then stripCompilerSuffixesAux fuel parent
    else .str parent seg
  | _, n => n

@[expose] public def stripNonKernelCompilerSuffixes (isKernelConst : Name → Bool) :
    Name → Name
  | .str parent seg =>
    if !isKernelConst (.str parent seg) && isCompilerSuffixSeg seg then
      stripNonKernelCompilerSuffixes isKernelConst parent
    else
      .str parent seg
  | n => n

@[expose] public def appendStrSegs : Name → List String → Name
  | base, [] => base
  | base, seg :: rest => appendStrSegs (.str base seg) rest

@[expose] public def nameOfSegsAux (acc : Name) : List NameSeg → Name
  | [] => acc
  | .str s :: rest => nameOfSegsAux (.str acc s) rest
  | .num n :: rest => nameOfSegsAux (.num acc n) rest

@[expose] public def nameOfSegs (segs : List NameSeg) : Name :=
  nameOfSegsAux .anonymous segs

@[expose] public def isAllAsciiDigits : List Char → Bool
  | [] => false
  | [c] => c.isDigit
  | c :: rest => c.isDigit && isAllAsciiDigits rest

@[expose] public def isSpecSeg (s : String) : Bool :=
  match s.toList with
  | 's' :: 'p' :: 'e' :: 'c' :: '_' :: rest => isAllAsciiDigits rest
  | _ => false

@[expose] public def hasSpecSeg : List NameSeg → Bool
  | [] => false
  | .str seg :: rest => isSpecSeg seg || hasSpecSeg rest
  | _ :: rest => hasSpecSeg rest

@[expose] public def hasSpecGrammarMarkerSeg : List NameSeg → Bool
  | [] => false
  | .str seg :: rest => seg == "_at_" || isSpecSeg seg || hasSpecGrammarMarkerSeg rest
  | _ :: rest => hasSpecGrammarMarkerSeg rest

@[expose] public def splitRightmostBalancedAtAux (depth : Nat)
    (callerAcc : List NameSeg) : List NameSeg → Option (List NameSeg × List NameSeg)
  | [] => none
  | .str seg :: revRest =>
    if seg == "_at_" then
      if depth == 0 then
        let calleeSegs := revRest.reverse
        if calleeSegs.isEmpty || callerAcc.isEmpty then none
        else some (calleeSegs, callerAcc)
      else
        splitRightmostBalancedAtAux (depth - 1) (.str "_at_" :: callerAcc) revRest
    else
      let nextDepth := if isSpecSeg seg then depth + 1 else depth
      splitRightmostBalancedAtAux nextDepth (.str seg :: callerAcc) revRest
  | .num n :: revRest =>
    splitRightmostBalancedAtAux depth (.num n :: callerAcc) revRest

@[expose] public def splitOuterSpec? (n : Name) : Option (Name × Name × String) :=
  match n with
  | .str inner specSeg =>
    if isSpecSeg specSeg then
      match splitRightmostBalancedAtAux 0 [] (nameSegs inner).reverse with
      | some (calleeSegs, callerSegs) =>
        some (nameOfSegs calleeSegs, nameOfSegs callerSegs, specSeg)
      | none => none
    else
      none
  | _ => none

@[expose] public def takeBeforeAtSegs : List NameSeg → Option (List NameSeg)
  | [] => none
  | .str "_at_" :: _ => some []
  | s :: rest => (takeBeforeAtSegs rest).map (s :: ·)

@[expose] public def specLhsRaw? (fn : Name) : Option Name :=
  match takeBeforeAtSegs (nameSegs fn) with
  | some lhsSegs => if lhsSegs.isEmpty then none else some (nameOfSegs lhsSegs)
  | none => none

@[expose] public def compilerSuffixChainAux : Nat → Name → List Name
  | 0, n => [n]
  | fuel + 1, .str parent seg =>
    if isCompilerSuffixSeg seg then
      .str parent seg :: compilerSuffixChainAux fuel parent
    else
      [.str parent seg]
  | _, n => [n]

@[expose] public def specAllCalleeBasesAux : Nat → Name → List Name
  | 0, _ => []
  | fuel + 1, fn =>
    let stripped := stripCompilerSuffixesAux 8 fn
    match splitOuterSpec? stripped with
    | some (callee, _, _) =>
      compilerSuffixChainAux 8 callee ++ specAllCalleeBasesAux fuel callee
    | none => []

@[expose] public def irNameAttrCandidates (fn : Name) : List Name :=
  let direct := compilerSuffixChainAux 8 fn
  let specCands := specAllCalleeBasesAux 8 fn ++
    match specLhsRaw? fn with
    | some lhs => compilerSuffixChainAux 8 lhs
    | none => []
  direct ++ specCands

@[expose] public def hasCustomCompilerLoweringNormalized (hasCSimp : Name → Bool)
    (env : Environment) (fn : Name) : Bool :=
  (irNameAttrCandidates fn).any (hasCustomCompilerLoweringWith hasCSimp env)

@[expose] public def hasForbiddenCustomLoweringNormalized (hasCSimp : Name → Bool)
    (env : Environment) (fn : Name) : Bool :=
  (irNameAttrCandidates fn).any (hasForbiddenIntraClosureLoweringWith hasCSimp env)

@[expose] public def verifiedCtorIdxImplNormalized? (hasCSimp : Name → Bool)
    (env : Environment) (fn : Name) : Option Name :=
  (irNameAttrCandidates fn).findSome? (verifiedCompilerCtorIdxImpl? hasCSimp env)

@[expose] public def isDirectVariantOfWith (isKernelConst : Name → Bool)
    (declName cand : Name) : Bool :=
  AcornArtifacts.nameEq cand declName ||
    AcornArtifacts.nameEq (stripNonKernelCompilerSuffixes isKernelConst cand) declName

@[expose] public def isDirectVariantOf (declName cand : Name) : Bool :=
  isDirectVariantOfWith (fun _ => false) declName cand

@[expose] public def isValidSpecTreeAux (isKernelConst : Name → Bool) : Nat → Name → Bool
  | 0, _ => false
  | fuel + 1, n =>
    let core := stripNonKernelCompilerSuffixes isKernelConst n
    if isKernelConst core then
      !hasSpecGrammarMarkerSeg (nameSegs core)
    else
      match splitOuterSpec? core with
      | some (callee, caller, _) =>
        isValidSpecTreeAux isKernelConst fuel callee &&
          isValidSpecTreeAux isKernelConst fuel caller
      | none =>
        !hasSpecGrammarMarkerSeg (nameSegs core)

@[expose] public def isSpecVariantOfWithAux (isKernelConst : Name → Bool)
    (declName : Name) : Nat → Name → Bool
  | 0, _ => false
  | fuel + 1, cand =>
    let core := stripNonKernelCompilerSuffixes isKernelConst cand
    if isKernelConst core then
      false
    else
      match splitOuterSpec? core with
      | some (callee, caller, _) =>
        isValidSpecTreeAux isKernelConst fuel callee &&
        isValidSpecTreeAux isKernelConst fuel caller &&
        (isDirectVariantOfWith isKernelConst declName callee ||
          isDirectVariantOfWith isKernelConst declName caller ||
          isSpecVariantOfWithAux isKernelConst declName fuel callee ||
          isSpecVariantOfWithAux isKernelConst declName fuel caller)
      | none => false

@[expose] public def isSpecVariantOfWith (isKernelConst : Name → Bool)
    (declName cand : Name) : Bool :=
  if (nameSegs declName).isEmpty then false
  else isSpecVariantOfWithAux isKernelConst declName 8 cand

@[expose] public def isSpecVariantOf (declName cand : Name) : Bool :=
  isSpecVariantOfWith (fun _ => false) declName cand

@[expose] public def isCompiledVariantOfWith (isKernelConst : Name → Bool)
    (declName cand : Name) : Bool :=
  isDirectVariantOfWith isKernelConst declName cand ||
    isSpecVariantOfWith isKernelConst declName cand

@[expose] public def isCompiledVariantOf (declName cand : Name) : Bool :=
  isCompiledVariantOfWith (fun _ => false) declName cand

@[expose] public def isKernelAuxSuffix (s : String) : Bool :=
  s == "_sunfold" || s == "_unsafe_rec" || s == "_f" || s == "_unary"

@[expose] public def isLegacyCostedDeclPrefix (declName : Name) : Bool :=
  match declName with
  | .str (.str (.str .anonymous "Acorn") pkg) _
  | .str (.str (.str (.str .anonymous "Acorn") pkg) _) _
  | .str (.str (.str (.str (.str .anonymous "Acorn") pkg) _) _) _ =>
    pkg == "V2" || pkg == "CompactTrunk" || pkg == "Features"
  | _ => false

@[expose] public def allowedCompilerEmittedO1IRNames : List Name := [
  `Array.getInternalBorrowed,
  `Array.ugetBorrowed,
  `getObjTagNat
]

@[expose] public def isAllowedO1ExternalIRCore (c : Name) : Bool :=
  let base := stripCompilerSuffixesAux 8 c
  !isForbiddenCostedOpLinearName c && !isForbiddenCostedOpLinearName base &&
    (isAllowedO1ExternalOp c || isAllowedO1ExternalOp base ||
      allowedCompilerEmittedO1IRNames.any (AcornArtifacts.nameEq c ·) ||
      allowedCompilerEmittedO1IRNames.any (AcornArtifacts.nameEq base ·))

@[expose] public def allowedCostedCombinatorInlinedIRNames : List Name := [
  `List.foldl, `List.map, `List.mapTR, `List.filter, `List.filterTR,
  `List.filterMap, `List.filterMapTR, `List.flatMap, `List.flatMapTR,
  `List.drop, `List.finRange, `List.length, `List.lengthTR, `List.lengthAux,
  `List.elem, `List.contains, `List.range, `List.range', `List.rangeTR,
  `List.zipIdx, `List.zipIdxTR, `List.append, `List.appendTR, `List.reverse, `List.reverseAux,
  `List.sum, `List.foldr, `List.foldl._at_.Array.appendList.spec_0,
  `Array.foldl, `Array.foldlM, `Array.usize, `Array.map, `Array.mapM,
  `Array.mapFinIdx, `Array.mapFinIdxM, `Array.ofFn, `Array.replicate,
  `Array.findIdx?, `Array.toList, `Array.toListImpl, `Array.isEqv,
  `Array.isEqvAux, `Array.instDecidableEqImpl, `Array.append,
  `Vector.replicate, `Vector.map, `Vector.mapFinIdx, `Vector.ofFn, `Vector.toList
]

@[expose] public def isAllowedCostedCombinatorInlinedIR (c : Name) : Bool :=
  let base := stripCompilerSuffixesAux 8 c
  allowedCostedCombinatorInlinedIRNames.any (AcornArtifacts.nameEq c ·) ||
    allowedCostedCombinatorInlinedIRNames.any (AcornArtifacts.nameEq base ·)

@[expose] public def mkPrivateNameOf (modSegs declSegs : List String) : Name :=
  nameOfSegs ((.str "_private" :: modSegs.map .str) ++ (.num 0 :: declSegs.map .str))

@[expose] public def allowedCostedCombinatorSpecLhsIRNames : List Name := [
  mkPrivateNameOf ["Init", "Data", "Array", "Basic"] ["Array", "mapMUnsafe", "map"],
  mkPrivateNameOf ["Init", "Data", "Array", "Basic"] ["Array", "mapFinIdxMUnsafe", "map"],
  mkPrivateNameOf ["Init", "Data", "Array", "Basic"] ["Array", "foldlMUnsafe", "fold"],
  mkPrivateNameOf ["Init", "Data", "Array", "Basic"] ["Array", "foldrMUnsafe", "fold"],
  `Array.findIdx?.loop,
  `List.mapTR.loop,
  `List.filterTR.loop,
  `List.filterMapTR.go,
  `List.foldrTR,
  `List.sumTR,
  mkPrivateNameOf ["Init", "Data", "List", "Impl"] ["List", "flatMapTR", "go"]
]

@[expose] public def legacyCostedDeclExternalIRRatchet : List (Name × Name) := [
  (`Acorn.CompactTrunk.drawWeightsCosted, `Array.mk),
  (`Acorn.Features.projectionValueCosted, `Array.mk),
  (`Acorn.V2.AmortizedPlanner.learnAndPlanCosted, `List.replicateTR),
  (`Acorn.V2.SmdpOptionPlanner.smdpLearnAndPlanCosted, `List.replicateTR),
  (`Acorn.V2.Agent.stepPlannerNoPrevCosted, `List.replicateTR),
  (`Acorn.V2.Agent.stepPlannerWithPrevCosted, `List.replicateTR)
]

@[expose] public def isLegacyCostedDeclExternalIRRatcheted (costedDecl callee : Name) : Bool :=
  let base := stripCompilerSuffixesAux 8 callee
  isLegacyCostedDeclPrefix costedDecl &&
    legacyCostedDeclExternalIRRatchet.any fun (d, c) =>
      AcornArtifacts.nameEq costedDecl d &&
        (AcornArtifacts.nameEq callee c || AcornArtifacts.nameEq base c)

@[expose] public def legacyCostedIRLinearRatchet : List (Name × Name × Name) := [
  (`Acorn.V2.Agent.stepPlannerWithPrevCosted,
    `Acorn.V2.Agent.mkSmdpTransitionInput._redArg,
    `Array.replicate),
  (`Acorn.V2.Agent.stepPlannerNoPrevCosted,
    `Acorn.V2.Agent.v2OptionPolicyWithFallback._redArg,
    `Array.ofFn._redArg),
  (`Acorn.V2.Agent.stepPlannerWithPrevCosted,
    `Acorn.V2.Agent.v2OptionPolicyWithFallback._redArg,
    `Array.ofFn._redArg)
]

@[expose] public def isLegacyCostedIRLinearRatcheted (costedDecl irFn callee : Name) : Bool :=
  isLegacyCostedDeclPrefix costedDecl &&
    legacyCostedIRLinearRatchet.any fun (d, f, c) =>
      AcornArtifacts.nameEq costedDecl d &&
      AcornArtifacts.nameEq irFn f &&
      AcornArtifacts.nameEq callee c

@[expose] public def legacyCostedIRSelfTailRatchet : List (Name × Name × Nat) := [
  (`Acorn.Features.Controller.persistentStepCosted, `Acorn.Portable.powLoopWord, 33),
  (`Acorn.Features.Controller.policyStepCosted, `Acorn.Portable.powLoopWord, 33),
  (`Acorn.Features.Controller.smdpStepCosted, `Acorn.Portable.powLoopWord, 33),
  (`Acorn.Features.Controller.closeStepCosted, `Acorn.Portable.powLoopWord, 33),
  (`Acorn.V2.LatentActionModel.stepCosted, `Acorn.V2.LatentActionModel.GvfDag.get, 257),
  (`Acorn.V2.SmdpOptionPlanner.smdpModelLearnCosted, `Acorn.V2.LatentActionModel.GvfDag.get, 257),
  (`Acorn.Features.ValueFunction.rankedValuesCosted, `Acorn.Features.rankExponentFrom, 16),
  (`Acorn.Features.Transition.beginCosted, `Acorn.Features.rankExponentFrom, 16),
  (`Acorn.Features.Transition.outcomeValuesCosted, `Acorn.Features.rankExponentFrom, 16),
  (`Acorn.Features.Transition.terminalCosted, `Acorn.Features.rankExponentFrom, 16),
  (`Acorn.Features.Transition.updateRowsCosted, `Acorn.Features.rankExponentFrom, 16),
  (`Acorn.Features.Transition.stopCosted, `Acorn.Features.rankExponentFrom, 16),
  (`Acorn.Features.Transition.stepCosted, `Acorn.Features.rankExponentFrom, 16),
  (`Acorn.Features.Transition.restartCosted, `Acorn.Features.rankExponentFrom, 16),
  (`Acorn.Features.Transition.expectedAtCosted, `Acorn.Features.rankExponentFrom, 16),
  (`Acorn.Features.RankedFeatures.activeCosted, `Acorn.Features.rankExponentFrom, 16),
  (`Acorn.Features.RankedFeatures.indicatorCosted, `Acorn.Features.rankExponentFrom, 16),
  (`Acorn.Features.RankedFeatures.occupiedCosted, `Acorn.Features.rankExponentFrom, 16),
  (`Acorn.Features.RankedFeatures.inputCosted, `Acorn.Features.rankExponentFrom, 16)
]

@[expose] public def legacyCostedIRSelfTailBound? (costedDecl irFn : Name) : Option Nat :=
  if !isLegacyCostedDeclPrefix costedDecl then none
  else
    (legacyCostedIRSelfTailRatchet.find? fun (d, f, _) =>
      AcornArtifacts.nameEq costedDecl d && AcornArtifacts.nameEq irFn f).map fun (_, _, k) => k

@[expose] public def opHelperBudgetFor (bucket : ExecPackageBucket) : CodecBudgetSpec :=
  match bucket with
  | .contractsExec => ⟨1024, 32, 1024, 8, 8, 8⟩
  | .worldsExec => ⟨2048, 32, 1024, 8, 8, 8⟩
  | .primitivesExec => ⟨8192, 48, 2048, 24, 24, 16⟩
  | .candidateExec => ⟨2048, 32, 1024, 8, 8, 8⟩
  | .baselineExec => ⟨2048, 32, 1024, 8, 8, 8⟩

public structure CostedIRLookup where
  findIRDecl : Name → Option Decl
  isIntraClosure : Name → Bool
  isAllowedExternalIR : Name → Bool := isAllowedO1ExternalIRCore
  isInlineCompiledPrimitive : Name → Bool := fun _ => false
  isErasedTheoremAux : Name → Bool := fun _ => false
  isParentKernelAux : Name → Bool := fun _ => false
  hasForbiddenCustomLowering : Name → Bool := fun _ => false
  verifiedCtorIdxImpl? : Name → Option Name := fun _ => none
  verifiedCtorIdxImplExact? : Name → Option Name := fun _ => none
  isCostedCombinator : Name → Bool := fun _ => false
  declOwnerMod? : Name → Option Name := fun _ => none
  isKernelConst : Name → Bool := fun _ => false
  moduleDecls : Name → Option (Array Decl)
  verifyDeclC : Name → Decl → Except String CVerifyStatus

public abbrev OpJoinMetrics := List (JoinPointId × Nat × IRMetrics)

@[expose] public def irDeclName : Decl → Name
  | .fdecl n _ _ _ _ => n
  | .extern n _ _ _ => n

@[expose] public def lookupOpJoin (joins : OpJoinMetrics) (j : JoinPointId) :
    Option (Nat × IRMetrics) :=
  (joins.find? fun entry => entry.1.idx == j.idx).map fun entry => (entry.2.1, entry.2.2)

public abbrev OpMemo := List (Name × IRMetrics)

@[expose] public def lookupOpMemo (memo : OpMemo) (fn : Name) : Option IRMetrics :=
  (memo.find? fun entry => AcornArtifacts.nameEq entry.1 fn).map Prod.snd

@[expose] public def extractOpAltsWith
    (evalBody : OpMemo → FnBody → Except String (IRMetrics × OpMemo)) :
    OpMemo → Bool → IRMetrics → List Alt → Except String (IRMetrics × OpMemo)
  | memo, _, best, [] => return (best, memo)
  | memo, first, best, alt :: rest => do
    let branchBody := match alt with
      | .ctor _ b => b
      | .default b => b
    let (m, memo1) ← evalBody memo branchBody
    let nextBest := if first then m else IRMetrics.altMax best m
    extractOpAltsWith evalBody memo1 false nextBest rest

@[expose] public def extractOpBodyWith (lu : CostedIRLookup)
    (callFn : OpMemo → Name → Except String (IRMetrics × OpMemo))
    (allowSelfTail : Bool) (allowLinearCall : Name → Bool)
    (owner : Name) (joins : OpJoinMetrics) :
    Nat → OpMemo → FnBody → Except String (IRMetrics × OpMemo)
  | 0, _, _ =>
    throw (formatName owner ++ ": CostedWith op-helper IR body inspection depth exceeded")
  | bodyFuel + 1, memo, body =>
    match body with
    | .vdecl x _ e rest => do
      match e with
      | .fap callee _ =>
        if AcornArtifacts.nameEq callee owner then
          if allowSelfTail then
            match rest with
            | .ret (.var y) =>
              if x.idx == y.idx then
                return ({ irOps := 2, directCalls := 1, selfTailCalls := 1 }, memo)
              else
                throw (formatName owner ++
                  ": forbidden non-tail self-recursion in CostedWith op-helper IR")
            | _ =>
              throw (formatName owner ++
                ": forbidden non-tail self-recursion in CostedWith op-helper IR")
          else
            throw (formatName owner ++ ": forbidden self-recursion in CostedWith op-helper IR")
        else
          let (stepM, memo1) ←
            if lu.isIntraClosure callee then
              let (subM, memoSub) ← callFn memo callee
              pure (IRMetrics.seq (exprMetrics e) subM, memoSub)
            else if lu.isAllowedExternalIR callee || allowLinearCall callee then
              pure (exprMetrics e, memo)
            else
              throw (formatName owner ++ ": forbidden non-allowlisted external IR call " ++
                formatName callee ++ " in CostedWith op-helper")
          let (tailM, memo2) ← extractOpBodyWith lu callFn allowSelfTail allowLinearCall
            owner joins bodyFuel memo1 rest
          return (IRMetrics.seq stepM tailM, memo2)
      | .pap callee _ =>
        let target := if (lu.findIRDecl callee).isSome then callee
          else stripTrailingStr "_boxed" callee
        let (stepM, memo1) ←
          if AcornArtifacts.nameEq target owner then
            throw (formatName owner ++
              ": forbidden closure-mediated self-recursion in CostedWith op-helper IR")
          else if lu.isIntraClosure target then
            let (subM, memoSub) ← callFn memo target
            pure (IRMetrics.seq (exprMetrics e) subM, memoSub)
          else if lu.isAllowedExternalIR target || allowLinearCall target then
            pure (exprMetrics e, memo)
          else
            throw (formatName owner ++ ": forbidden non-allowlisted external IR closure " ++
              formatName target ++ " in CostedWith op-helper")
        let (tailM, memo2) ← extractOpBodyWith lu callFn allowSelfTail allowLinearCall
          owner joins bodyFuel memo1 rest
        return (IRMetrics.seq stepM tailM, memo2)
      | _ =>
        let (tailM, memo1) ← extractOpBodyWith lu callFn allowSelfTail allowLinearCall
          owner joins bodyFuel memo rest
        return (IRMetrics.seq (exprMetrics e) tailM, memo1)
    | .jdecl j params val rest => do
      if joins.any (fun entry => entry.1.idx == j.idx) then
        throw (formatName owner ++ ": duplicate join point id in CostedWith op-helper IR")
      let (valM, memo1) ← extractOpBodyWith lu callFn allowSelfTail allowLinearCall
        owner joins bodyFuel memo val
      extractOpBodyWith lu callFn allowSelfTail allowLinearCall
        owner ((j, params.size, valM) :: joins) bodyFuel memo1 rest
    | .jmp j args => do
      let some (arity, targetM) := lookupOpJoin joins j
        | throw (formatName owner ++ ": jump to undeclared or cyclic join point in op-helper IR")
      unless args.size == arity do
        throw (formatName owner ++ ": join point arity mismatch in op-helper IR")
      return (IRMetrics.seq { irOps := 1 } targetM, memo)
    | .set _ _ _ rest | .setTag _ _ rest | .uset _ _ _ rest | .sset _ _ _ _ _ rest => do
      let (tailM, memo1) ← extractOpBodyWith lu callFn allowSelfTail allowLinearCall
        owner joins bodyFuel memo rest
      return (IRMetrics.seq { irOps := 1 } tailM, memo1)
    | .inc _ _ _ _ rest | .dec _ _ _ _ rest | .del _ rest => do
      let (tailM, memo1) ← extractOpBodyWith lu callFn allowSelfTail allowLinearCall
        owner joins bodyFuel memo rest
      return (IRMetrics.seq { irOps := 1, rcOps := 1 } tailM, memo1)
    | .case _ _ _ alts => do
      let (best, memo1) ← extractOpAltsWith
        (extractOpBodyWith lu callFn allowSelfTail allowLinearCall owner joins bodyFuel)
        memo true IRMetrics.zero alts.toList
      return (IRMetrics.seq { irOps := 1, branches := 1 } best, memo1)
    | .ret _ | .unreachable => return ({ irOps := 1 }, memo)

@[expose] public def extractOpFnAux (lu : CostedIRLookup)
    (allowSelfTail : Name → Option Nat := fun _ => none)
    (allowLinearCall : Name → Name → Bool := fun _ _ => false) :
    Nat → List Name → OpMemo → Name → Except String (IRMetrics × OpMemo)
  | 0, _, _, fn =>
    throw (formatName fn ++ ": transitive CostedWith op-helper IR call depth exceeded")
  | fnFuel + 1, stack, memo, fn => do
    if lu.hasForbiddenCustomLowering fn || (lu.verifiedCtorIdxImpl? fn).isSome then
      throw (formatName fn ++ ": forbidden custom compiler lowering on CostedWith op-helper IR")
    if stack.any (AcornArtifacts.nameEq · fn) then
      throw (formatName fn ++ ": forbidden mutual recursion cycle in CostedWith op-helper IR")
    if let some cached := lookupOpMemo memo fn then
      return (cached, memo)
    let some decl := lu.findIRDecl fn
      | throw (formatName fn ++ ": missing compiler IR declaration for CostedWith op-helper")
    match decl with
    | .extern name .. =>
      throw (formatName name ++ ": unreviewed extern declaration inside CostedWith op-helper IR")
    | .fdecl name _ _ body _ =>
      unless AcornArtifacts.nameEq name fn do
        throw (formatName fn ++ ": IR declaration name mismatch " ++ formatName name)
      let _ ← lu.verifyDeclC name decl
      let selfBound? := allowSelfTail name
      let (m, memo1) ← extractOpBodyWith lu
        (extractOpFnAux lu allowSelfTail allowLinearCall fnFuel (name :: stack))
        selfBound?.isSome (allowLinearCall name) name [] 8192 memo body
      let effectiveM := match selfBound? with
        | some k => if m.selfTailCalls > 0 then IRMetrics.scale k m else m
        | none => m
      return (effectiveM, (fn, effectiveM) :: memo1)

@[expose] public def extractTransitiveOpMetrics (lu : CostedIRLookup)
    (fnFuel : Nat := 64) (fn : Name) : Except String IRMetrics := do
  let (m, _) ← extractOpFnAux lu (fun _ => none) (fun _ _ => false) fnFuel [] [] fn
  return m

public structure CostedIRSummary where
  costedDeclsVerified : Nat := 0
  costedVariantsVerified : Nat := 0
  opHelpersVerified : Nat := 0
  ratchetedSelfTailEdges : Nat := 0
  ratchetedLinearEdges : Nat := 0
  maxOpIrOps : Nat := 0
  maxOpHeapObjects : Nat := 0
  maxOpHeapBytes : Nat := 0
  maxOpClosureAllocs : Nat := 0
  maxOpIndirectCalls : Nat := 0
  maxOpBoxAllocs : Nat := 0
  deriving BEq, Repr

@[expose] public def CostedIRSummary.merge (a b : CostedIRSummary) : CostedIRSummary where
  costedDeclsVerified := a.costedDeclsVerified + b.costedDeclsVerified
  costedVariantsVerified := a.costedVariantsVerified + b.costedVariantsVerified
  opHelpersVerified := a.opHelpersVerified + b.opHelpersVerified
  ratchetedSelfTailEdges := a.ratchetedSelfTailEdges + b.ratchetedSelfTailEdges
  ratchetedLinearEdges := a.ratchetedLinearEdges + b.ratchetedLinearEdges
  maxOpIrOps := max a.maxOpIrOps b.maxOpIrOps
  maxOpHeapObjects := max a.maxOpHeapObjects b.maxOpHeapObjects
  maxOpHeapBytes := max a.maxOpHeapBytes b.maxOpHeapBytes
  maxOpClosureAllocs := max a.maxOpClosureAllocs b.maxOpClosureAllocs
  maxOpIndirectCalls := max a.maxOpIndirectCalls b.maxOpIndirectCalls
  maxOpBoxAllocs := max a.maxOpBoxAllocs b.maxOpBoxAllocs

@[expose] public def resolvePrimaryIRNames (lu : CostedIRLookup) (declName : Name) : List Name :=
  let red := Name.str declName "_redArg"
  let hasRed := (lu.findIRDecl red).isSome
  let hasBase := (lu.findIRDecl declName).isSome
  if hasRed && hasBase then [red, declName]
  else if hasRed then [red]
  else if hasBase then [declName]
  else []

@[expose] public def checkDeclExternalIRAlts {σ : Type}
    (checkBody : σ → FnBody → Except String σ) : σ → List Alt → Except String σ
  | st, [] => .ok st
  | st, alt :: rest => do
    let b := match alt with
      | .ctor _ body => body
      | .default body => body
    let st1 ← checkBody st b
    checkDeclExternalIRAlts checkBody st1 rest

@[expose] public def checkDeclExternalIRBody {σ : Type} (lu : CostedIRLookup)
    (allowLinearCall : Name → Bool)
    (isAuditedCostedTarget : Name → Bool)
    (verifyIntraCallee : σ → Name → Except String σ)
    (owner : Name) :
    Nat → σ → FnBody → Except String σ
  | 0, _, _ =>
    throw (formatName owner ++ ": CostedWith decl IR external-call inspection depth exceeded")
  | fuel + 1, st, body =>
    match body with
    | .vdecl _ _ e rest => do
      let st1 ← match e with
        | .fap callee _ =>
          if lu.isIntraClosure callee then
            if lu.hasForbiddenCustomLowering callee || (lu.verifiedCtorIdxImpl? callee).isSome then
              throw (formatName owner ++ ": forbidden custom-lowered intra-closure IR call " ++
                formatName callee ++ " in CostedWith decl IR")
            else if isAuditedCostedTarget callee then
              pure st
            else
              verifyIntraCallee st callee
          else if !lu.isAllowedExternalIR callee && !allowLinearCall callee then
            throw (formatName owner ++ ": forbidden non-allowlisted external IR call " ++
              formatName callee ++ " in CostedWith decl IR")
          else
            pure st
        | .pap callee _ =>
          let target := if (lu.findIRDecl callee).isSome then callee
            else stripTrailingStr "_boxed" callee
          if lu.isIntraClosure target then
            if lu.hasForbiddenCustomLowering target || (lu.verifiedCtorIdxImpl? target).isSome then
              throw (formatName owner ++ ": forbidden custom-lowered intra-closure IR closure " ++
                formatName target ++ " in CostedWith decl IR")
            else if isAuditedCostedTarget target then
              pure st
            else
              verifyIntraCallee st target
          else if !lu.isAllowedExternalIR target && !allowLinearCall target then
            throw (formatName owner ++ ": forbidden non-allowlisted external IR closure " ++
              formatName target ++ " in CostedWith decl IR")
          else
            pure st
        | _ => pure st
      checkDeclExternalIRBody lu allowLinearCall isAuditedCostedTarget verifyIntraCallee
        owner fuel st1 rest
    | .set _ _ _ rest | .setTag _ _ rest | .uset _ _ _ rest | .sset _ _ _ _ _ rest
    | .inc _ _ _ _ rest | .dec _ _ _ _ rest | .del _ rest =>
      checkDeclExternalIRBody lu allowLinearCall isAuditedCostedTarget verifyIntraCallee
        owner fuel st rest
    | .jdecl _ _ val rest => do
      let st1 ← checkDeclExternalIRBody lu allowLinearCall isAuditedCostedTarget verifyIntraCallee
        owner fuel st val
      checkDeclExternalIRBody lu allowLinearCall isAuditedCostedTarget verifyIntraCallee
        owner fuel st1 rest
    | .case _ _ _ alts =>
      checkDeclExternalIRAlts
        (checkDeclExternalIRBody lu allowLinearCall isAuditedCostedTarget verifyIntraCallee
          owner fuel)
        st alts.toList
    | .ret _ | .jmp _ _ | .unreachable => .ok st

@[expose] public def checkDeclExternalIR {σ : Type} (lu : CostedIRLookup)
    (allowLinearCall : Name → Bool)
    (isAuditedCostedTarget : Name → Bool)
    (verifyIntraCallee : σ → Name → Except String σ)
    (st : σ) (decl : Decl) (fuel : Nat := 16384) :
    Except String σ :=
  match decl with
  | .extern name .. =>
    throw (formatName name ++ ": unreviewed extern declaration in CostedWith IR/C correspondence")
  | .fdecl name _ _ body _ =>
    checkDeclExternalIRBody lu allowLinearCall isAuditedCostedTarget verifyIntraCallee
      name fuel st body

@[expose] public def checkNoForbiddenCustomLowering (lu : CostedIRLookup) (owner : Name) :
    List Name → Except String Unit
  | [] => .ok ()
  | h :: rest =>
    if lu.hasForbiddenCustomLowering h then
      throw (formatName owner ++ ": forbidden custom compiler lowering on op-helper " ++
        formatName h)
    else
      checkNoForbiddenCustomLowering lu owner rest

@[expose] public def collectAuditedCostedDecls (report : CostedAuditReport)
    (extra : Std.TreeMap Name Name nameCmp := {}) : Std.TreeMap Name Name nameCmp :=
  report.costedDecls.foldl (init := extra) fun acc entry =>
    if entry.returnsCosted then acc.insert entry.declName entry.mod
    else acc

@[expose] public def isAuditedCostedDeclInMod (auditedCosted : Std.TreeMap Name Name nameCmp)
    (targetMod? : Option Name) (decl : Name) : Bool :=
  match auditedCosted.get? decl, targetMod? with
  | some dMod, some tMod => AcornArtifacts.nameEq dMod tMod
  | _, _ => false

@[expose] public def isExactAllowedCostedCombinatorInlinedIR (c : Name) : Bool :=
  allowedCostedCombinatorInlinedIRNames.any (AcornArtifacts.nameEq c ·)

@[expose] public def isExactAllowedCostedCombinatorSpecLhsIR (c : Name) : Bool :=
  isExactAllowedCostedCombinatorInlinedIR c ||
    allowedCostedCombinatorSpecLhsIRNames.any (AcornArtifacts.nameEq c ·)

@[expose] public def isExactLegacyCostedDeclExternalIRRatcheted (costedDecl callee : Name) : Bool :=
  isLegacyCostedDeclPrefix costedDecl &&
    legacyCostedDeclExternalIRRatchet.any fun (d, c) =>
      AcornArtifacts.nameEq costedDecl d && AcornArtifacts.nameEq callee c

@[expose] public def isAuditedCostedLhs (lu : CostedIRLookup)
    (auditedCosted : Std.TreeMap Name Name nameCmp)
    (entry : CostedDeclAudit) (ratchetOwner : Name)
    (allowCombinatorInline : Bool) (lhsBase : Name) : Bool :=
  AcornArtifacts.nameEq lhsBase entry.declName ||
  auditedCosted.contains lhsBase ||
  lu.isCostedCombinator lhsBase ||
  isCostedLibraryHead lhsBase ||
  (allowCombinatorInline && isExactAllowedCostedCombinatorSpecLhsIR lhsBase) ||
  isExactLegacyCostedDeclExternalIRRatcheted entry.declName lhsBase ||
  isExactLegacyCostedDeclExternalIRRatcheted ratchetOwner lhsBase

mutual

@[expose] public def isAuditedSpecCalleeAux (lu : CostedIRLookup)
    (auditedCosted : Std.TreeMap Name Name nameCmp)
    (entry : CostedDeclAudit) (ratchetOwner : Name)
    (allowCombinatorInline : Bool) : Nat → Name → Bool
  | 0, _ => false
  | fuel + 1, callee =>
    let base := stripNonKernelCompilerSuffixes lu.isKernelConst callee
    if isAuditedCostedLhs lu auditedCosted entry ratchetOwner allowCombinatorInline base then
      true
    else if lu.isKernelConst base then
      false
    else
      match splitOuterSpec? base with
      | some (innerCallee, innerCaller, _) =>
        isAuditedSpecCalleeAux lu auditedCosted entry ratchetOwner allowCombinatorInline
          fuel innerCallee &&
        isAuditedSpecContextAux lu auditedCosted entry ratchetOwner allowCombinatorInline
          fuel innerCaller
      | none => false

@[expose] public def isAuditedSpecContextAux (lu : CostedIRLookup)
    (auditedCosted : Std.TreeMap Name Name nameCmp)
    (entry : CostedDeclAudit) (ratchetOwner : Name)
    (allowCombinatorInline : Bool) : Nat → Name → Bool
  | 0, _ => false
  | fuel + 1, ctx =>
    let base := stripNonKernelCompilerSuffixes lu.isKernelConst ctx
    if AcornArtifacts.nameEq base entry.declName ||
        auditedCosted.contains base ||
        lu.isCostedCombinator base then
      true
    else if lu.isKernelConst base then
      false
    else
      match splitOuterSpec? base with
      | some (cCallee, cCaller, _) =>
        isAuditedSpecCalleeAux lu auditedCosted entry ratchetOwner allowCombinatorInline
          fuel cCallee &&
        isAuditedSpecContextAux lu auditedCosted entry ratchetOwner allowCombinatorInline
          fuel cCaller
      | none => false

end

@[expose] public def isAuditedSpecCallerInModAux (lu : CostedIRLookup)
    (auditedCosted : Std.TreeMap Name Name nameCmp)
    (entry : CostedDeclAudit) (ratchetOwner : Name)
    (allowCombinatorInline : Bool)
    (targetMod? : Option Name) (sameModWithEntry : Bool) : Nat → Name → Bool
  | 0, _ => false
  | fuel + 1, caller =>
    let base := stripNonKernelCompilerSuffixes lu.isKernelConst caller
    if (sameModWithEntry &&
          (AcornArtifacts.nameEq caller entry.declName ||
            AcornArtifacts.nameEq base entry.declName)) ||
        isAuditedCostedDeclInMod auditedCosted targetMod? caller ||
        isAuditedCostedDeclInMod auditedCosted targetMod? base then
      true
    else if lu.isKernelConst base then
      false
    else
      match splitOuterSpec? base with
      | some (cCallee, cCaller, _) =>
        isAuditedSpecCalleeAux lu auditedCosted entry ratchetOwner allowCombinatorInline
          fuel cCallee &&
        isAuditedSpecCallerInModAux lu auditedCosted entry ratchetOwner allowCombinatorInline
          targetMod? sameModWithEntry fuel cCaller
      | none => false

@[expose] public def isAuditedCostedTarget (lu : CostedIRLookup)
    (auditedCosted : Std.TreeMap Name Name nameCmp)
    (entry : CostedDeclAudit) (ratchetOwner : Name)
    (allowCombinatorInline : Bool) (target : Name) : Bool :=
  let base := stripNonKernelCompilerSuffixes lu.isKernelConst target
  let targetMod? := lu.declOwnerMod? target
  let sameModWithEntry := match targetMod? with
    | some tMod => AcornArtifacts.nameEq tMod entry.mod
    | none => false
  if lu.isCostedCombinator target then
    true
  else if sameModWithEntry &&
      (AcornArtifacts.nameEq target entry.declName ||
        AcornArtifacts.nameEq base entry.declName) then
    true
  else if isAuditedCostedDeclInMod auditedCosted targetMod? target ||
      isAuditedCostedDeclInMod auditedCosted targetMod? base then
    true
  else if (isLegacyCostedDeclPrefix entry.declName || isLegacyCostedDeclPrefix ratchetOwner) &&
      entry.ratchetedOps.any (fun r =>
        AcornArtifacts.nameEq r target || AcornArtifacts.nameEq r base ||
          match splitOuterSpec? base with
          | some (lhs, _, _) =>
            AcornArtifacts.nameEq r lhs ||
            AcornArtifacts.nameEq r (stripNonKernelCompilerSuffixes lu.isKernelConst lhs)
          | none => false) then
    true
  else if lu.isKernelConst base then
    false
  else
    match splitOuterSpec? base with
    | some (callee, caller, _) =>
      isValidSpecTreeAux lu.isKernelConst 7 callee &&
      isValidSpecTreeAux lu.isKernelConst 7 caller &&
      isAuditedSpecCalleeAux lu auditedCosted entry ratchetOwner allowCombinatorInline 7 callee &&
      isAuditedSpecCallerInModAux lu auditedCosted entry ratchetOwner allowCombinatorInline
        targetMod? sameModWithEntry 7 caller
    | none => false

@[expose] public def verifyCostedPrimaries (lu : CostedIRLookup) (mod : Name)
    (allowDeclLin : Name → Name → Bool)
    (isAudited : Name → Bool)
    (verifyIntra : OpMemo × IRMetrics → Name → Except String (OpMemo × IRMetrics)) :
    List Name → List Name → Nat → OpMemo × IRMetrics →
    Except String (List Name × Nat × OpMemo × IRMetrics)
  | [], verified, count, st => .ok (verified, count, st)
  | pName :: rest, verified, count, st => do
    if lu.hasForbiddenCustomLowering pName || (lu.verifiedCtorIdxImpl? pName).isSome then
      throw (formatName mod ++
        ": forbidden custom compiler lowering on CostedWith IR decl " ++ formatName pName)
    let some decl := lu.findIRDecl pName
      | throw (formatName pName ++ ": resolved CostedWith IR decl vanished")
    let _ ← lu.verifyDeclC pName decl
    let st' ← checkDeclExternalIR lu (allowDeclLin pName) isAudited verifyIntra st decl
    verifyCostedPrimaries lu mod allowDeclLin isAudited verifyIntra rest
      (pName :: verified) (count + 1) st'

@[expose] public def verifyCostedModVariants (lu : CostedIRLookup) (mod declName : Name)
    (allowDeclLin : Name → Name → Bool)
    (isAudited : Name → Bool)
    (verifyIntra : OpMemo × IRMetrics → Name → Except String (OpMemo × IRMetrics)) :
    List Decl → List Name → Nat → OpMemo × IRMetrics →
    Except String (List Name × Nat × OpMemo × IRMetrics)
  | [], verified, count, st => .ok (verified, count, st)
  | decl :: rest, verified, count, st => do
    let dName := irDeclName decl
    if isCompiledVariantOfWith lu.isKernelConst declName dName &&
        !verified.any (AcornArtifacts.nameEq · dName) then
      if lu.hasForbiddenCustomLowering dName || (lu.verifiedCtorIdxImpl? dName).isSome then
        throw (formatName mod ++
          ": forbidden custom compiler lowering on CostedWith IR variant " ++ formatName dName)
      let _ ← lu.verifyDeclC dName decl
      let st' ← checkDeclExternalIR lu (allowDeclLin dName) isAudited verifyIntra st decl
      verifyCostedModVariants lu mod declName allowDeclLin isAudited verifyIntra rest
        (dName :: verified) (count + 1) st'
    else
      verifyCostedModVariants lu mod declName allowDeclLin isAudited verifyIntra rest
        verified count st

@[expose] public def resolveExactCtorIdxRedirect? (lu : CostedIRLookup) (helper : Name) :
    Option Name :=
  match helper with
  | .str _ "ctorIdx" =>
    match lu.verifiedCtorIdxImplExact? helper with
    | some implName =>
      if AcornArtifacts.nameEq implName (.str helper "_impl") then some implName
      else none
    | none => none
  | _ => none

@[expose] public def verifyCostedImplTargets (lu : CostedIRLookup) (declName : Name)
    (budget : CodecBudgetSpec) (fnFuel : Nat) :
    List Name → OpMemo → IRMetrics → Except String (OpMemo × IRMetrics)
  | [], memo, maxM => .ok (memo, maxM)
  | target :: rest, memo, maxM => do
    match extractOpFnAux lu (fun _ => none) (fun _ _ => false) fnFuel [] memo target with
    | .error msg => throw (formatName declName ++ " -> " ++ msg)
    | .ok (m, memo') =>
      checkBudget (formatName declName ++ " -> " ++ formatName target) m budget
      verifyCostedImplTargets lu declName budget fnFuel rest memo' (IRMetrics.altMax maxM m)

@[expose] public def verifyCostedHelperTargets (lu : CostedIRLookup) (declName ratchetOwner : Name)
    (allowSelf : Name → Option Nat) (allowLin : Name → Name → Bool)
    (budget : CodecBudgetSpec) (fnFuel : Nat) :
    List Name → OpMemo → IRMetrics → Bool → Bool →
    Except String (OpMemo × IRMetrics × Bool × Bool)
  | [], memo, maxM, usedSelf, usedLin => .ok (memo, maxM, usedSelf, usedLin)
  | target :: rest, memo, maxM, usedSelf, usedLin => do
    match extractOpFnAux lu allowSelf allowLin fnFuel [] memo target with
    | .error msg => throw (formatName declName ++ " -> " ++ msg)
    | .ok (m, memo') =>
      checkBudget (formatName declName ++ " -> " ++ formatName target) m budget
      let nextSelf := usedSelf || m.selfTailCalls > 0
      let nextLin := usedLin ||
        ((isLegacyCostedDeclPrefix declName || isLegacyCostedDeclPrefix ratchetOwner) &&
          legacyCostedIRLinearRatchet.any fun (d, f, _) =>
            (AcornArtifacts.nameEq declName d || AcornArtifacts.nameEq ratchetOwner d) &&
              AcornArtifacts.nameEq target f)
      verifyCostedHelperTargets lu declName ratchetOwner allowSelf allowLin budget fnFuel
        rest memo' (IRMetrics.altMax maxM m) nextSelf nextLin

@[expose] public def verifyCostedOpHelpers (lu : CostedIRLookup) (declName ratchetOwner : Name)
    (allowSelf : Name → Option Nat) (allowLin : Name → Name → Bool)
    (budget : CodecBudgetSpec) (fnFuel : Nat) :
    List Name → OpMemo → IRMetrics → Nat → Nat → Nat →
    Except String (OpMemo × IRMetrics × Nat × Nat × Nat)
  | [], memo, maxM, opCount, selfEdges, linEdges =>
    .ok (memo, maxM, opCount, selfEdges, linEdges)
  | helper :: rest, memo, maxM, opCount, selfEdges, linEdges => do
    match resolveExactCtorIdxRedirect? lu helper with
    | some implName =>
      let implTargets := resolvePrimaryIRNames lu implName
      if implTargets.isEmpty then
        verifyCostedOpHelpers lu declName ratchetOwner allowSelf allowLin budget fnFuel rest
          memo (IRMetrics.altMax maxM { irOps := 1 }) (opCount + 1) selfEdges linEdges
      else
        let (memo', maxM') ← verifyCostedImplTargets lu declName budget fnFuel implTargets
          memo maxM
        verifyCostedOpHelpers lu declName ratchetOwner allowSelf allowLin budget fnFuel rest
          memo' maxM' (opCount + 1) selfEdges linEdges
    | none =>
      let helperTargets := resolvePrimaryIRNames lu helper
      if helperTargets.isEmpty then
        if lu.isInlineCompiledPrimitive helper then
          verifyCostedOpHelpers lu declName ratchetOwner allowSelf allowLin budget fnFuel rest
            memo (IRMetrics.altMax maxM { irOps := 1 }) (opCount + 1) selfEdges linEdges
        else if lu.isErasedTheoremAux helper || lu.isParentKernelAux helper then
          verifyCostedOpHelpers lu declName ratchetOwner allowSelf allowLin budget fnFuel rest
            memo maxM opCount selfEdges linEdges
        else
          throw (formatName declName ++ ": missing compiled IR declaration for op-helper " ++
            formatName helper)
      else
        let (memo', maxM', usedSelf, usedLin) ←
          verifyCostedHelperTargets lu declName ratchetOwner allowSelf allowLin budget fnFuel
            helperTargets memo maxM false false
        verifyCostedOpHelpers lu declName ratchetOwner allowSelf allowLin budget fnFuel rest
          memo' maxM' (opCount + 1)
          (if usedSelf then selfEdges + 1 else selfEdges)
          (if usedLin then linEdges + 1 else linEdges)

@[expose] public def verifyCostedDeclIR (lu : CostedIRLookup) (entry : CostedDeclAudit)
    (budgetOf : ExecPackageBucket → CodecBudgetSpec := opHelperBudgetFor)
    (fnFuel : Nat := 64)
    (auditedCosted : Std.TreeMap Name Name nameCmp := {}) : Except String CostedIRSummary := do
  if lu.hasForbiddenCustomLowering entry.declName then
    throw (formatName entry.mod ++ ": forbidden custom compiler lowering on CostedWith decl " ++
      formatName entry.declName)
  let primaries := resolvePrimaryIRNames lu entry.declName
  if !entry.returnsCosted && primaries.isEmpty && lu.isErasedTheoremAux entry.declName then
    return {}
  checkNoForbiddenCustomLowering lu entry.declName entry.opHelpers.toList
  let isExecParentAux := primaries.isEmpty && lu.isParentKernelAux entry.declName
  let ratchetOwner := if isExecParentAux then nameParent entry.declName else entry.declName
  let allowCombinatorInline : Bool :=
    entry.counts.combinatorCalls > 0 || entry.counts.costedHelperCalls > 0
  let allowDeclLin (irFn callee : Name) : Bool :=
    (allowCombinatorInline && isAllowedCostedCombinatorInlinedIR callee) ||
      isLegacyCostedDeclExternalIRRatcheted entry.declName callee ||
      isLegacyCostedDeclExternalIRRatcheted ratchetOwner callee ||
      isLegacyCostedIRLinearRatcheted entry.declName irFn callee ||
      isLegacyCostedIRLinearRatcheted ratchetOwner irFn callee
  let allowSelf (irFn : Name) : Option Nat :=
    legacyCostedIRSelfTailBound? entry.declName irFn <|>
      legacyCostedIRSelfTailBound? ratchetOwner irFn
  let allowLin (irFn callee : Name) : Bool :=
    isLegacyCostedIRLinearRatcheted entry.declName irFn callee ||
      isLegacyCostedIRLinearRatcheted ratchetOwner irFn callee
  let budget := budgetOf entry.bucket
  let (memo0, maxM0, variantsChecked, declChecked) ←
    if entry.returnsCosted then
      if primaries.isEmpty && !isExecParentAux && !lu.isInlineCompiledPrimitive entry.declName then
        throw (formatName entry.mod ++ ": missing compiled IR declaration for CostedWith decl " ++
          formatName entry.declName)
      let some modDecls := lu.moduleDecls entry.mod
        | throw (formatName entry.mod ++
            ": missing module IR declaration inventory for CostedWith decl " ++
            formatName entry.declName)
      let isAudited :=
        isAuditedCostedTarget lu auditedCosted entry ratchetOwner allowCombinatorInline
      let verifyIntra (st : OpMemo × IRMetrics) (callee : Name) :
          Except String (OpMemo × IRMetrics) := do
        let (curMemo, curMax) := st
        match extractOpFnAux lu allowSelf allowLin fnFuel [] curMemo callee with
        | .error msg =>
          throw (formatName entry.declName ++ " -> " ++ msg)
        | .ok (m, memo') =>
          checkBudget (formatName entry.declName ++ " -> " ++ formatName callee) m budget
          return (memo', IRMetrics.altMax curMax m)
      let (verifiedNames, count1, st1) ← verifyCostedPrimaries lu entry.mod allowDeclLin
        isAudited verifyIntra primaries [] 0 ([], IRMetrics.zero)
      let (_, count2, (memo', declMax')) ← verifyCostedModVariants lu entry.mod entry.declName
        allowDeclLin isAudited verifyIntra modDecls.toList verifiedNames count1 st1
      pure (memo', declMax', count2, if isExecParentAux then 0 else 1)
    else
      pure ([], IRMetrics.zero, 0, 0)
  let (_, maxM, opHelpersVerified, ratchetedSelfTailEdges, ratchetedLinearEdges) ←
    verifyCostedOpHelpers lu entry.declName ratchetOwner allowSelf allowLin budget fnFuel
      entry.opHelpers.toList memo0 maxM0 0 0 0
  return {
    costedDeclsVerified := declChecked
    costedVariantsVerified := variantsChecked
    opHelpersVerified := opHelpersVerified
    ratchetedSelfTailEdges := ratchetedSelfTailEdges
    ratchetedLinearEdges := ratchetedLinearEdges
    maxOpIrOps := maxM.irOps
    maxOpHeapObjects := maxM.heapObjects
    maxOpHeapBytes := maxM.heapBytes
    maxOpClosureAllocs := maxM.closureAllocs
    maxOpIndirectCalls := maxM.indirectCalls
    maxOpBoxAllocs := maxM.boxAllocs
  }

@[expose] public def verifyCostedReportIR (lu : CostedIRLookup) (report : CostedAuditReport)
    (budgetOf : ExecPackageBucket → CodecBudgetSpec := opHelperBudgetFor)
    (fnFuel : Nat := 64)
    (extraAuditedCosted : Std.TreeMap Name Name nameCmp := {}) :
    Except String CostedIRSummary := do
  let auditedCosted := collectAuditedCostedDecls report extraAuditedCosted
  let mut total : CostedIRSummary := {}
  let mut errs : Array String := #[]
  for entry in report.costedDecls do
    match verifyCostedDeclIR lu entry budgetOf fnFuel auditedCosted with
    | .ok sub => total := CostedIRSummary.merge total sub
    | .error msg =>
      if errs.size < 40 then errs := errs.push msg
  unless errs.isEmpty do
    throw (String.intercalate "\n  " errs.toList)
  return total

private theorem nameEq_iff : ∀ a b : Name, AcornArtifacts.nameEq a b = true ↔ a = b
  | .anonymous, .anonymous => by simp [AcornArtifacts.nameEq, AcornModuleInventory.nameEq]
  | .str p1 s1, .str p2 s2 => by
    simp [AcornArtifacts.nameEq, AcornModuleInventory.nameEq, nameEq_iff p1 p2, and_comm]
  | .num p1 n1, .num p2 n2 => by
    simp [AcornArtifacts.nameEq, AcornModuleInventory.nameEq, nameEq_iff p1 p2, and_comm]
  | .anonymous, .str _ _ | .anonymous, .num _ _ | .str _ _, .anonymous | .str _ _, .num _ _
  | .num _ _, .anonymous | .num _ _, .str _ _ => by
    simp [AcornArtifacts.nameEq, AcornModuleInventory.nameEq]

public theorem verifyIRDeclAgainstC_rejects_extern
    (cSym stem : String) (name : Name) (params : Array Param) (ty : IRType) (ext : ExternAttrData)
    (cIndex : CFunctionIndex) (staticConsts : Std.TreeMap String StaticConstCounts compare) :
    (verifyIRDeclAgainstC cSym stem (.extern name params ty ext) cIndex staticConsts).isOk = false := by
  rfl

public theorem verifyIRDeclAgainstC_fnVerified_corresponds
    (cSym stem : String) (name : Name) (params : Array Param) (ty : IRType) (body : FnBody)
    (info : DeclInfo) (cIndex : CFunctionIndex)
    (staticConsts : Std.TreeMap String StaticConstCounts compare)
    (cBody : String) (sym : String)
    (hLookup : lookupCFunctionBody cIndex cSym = some cBody)
    (hOk : verifyIRDeclAgainstC cSym stem (.fdecl name params ty body info) cIndex staticConsts =
      .ok (.fnVerified sym)) :
    sym = cSym ∧
      checkCEmitCorrespondence cSym (extractStaticCounts body) (countCEmit cBody) = .ok () := by
  unfold verifyIRDeclAgainstC verifyIRDeclAgainstCEmit at hOk
  simp only [hLookup, Option.map_some, bind, Except.bind, pure, Except.pure] at hOk
  cases hCheck : checkCEmitCorrespondence cSym (extractStaticCounts body) (countCEmit cBody) with
  | error e => rw [hCheck] at hOk; cases hOk
  | ok u =>
    cases u
    rw [hCheck] at hOk
    cases hOk
    exact ⟨rfl, rfl⟩

public theorem extractOpFnAux_rejects_forbidden_custom_lowering (lu : CostedIRLookup)
    (allowSelfTail : Name → Option Nat) (allowLinearCall : Name → Name → Bool)
    (fnFuel : Nat) (stack : List Name) (memo : OpMemo) (fn : Name)
    (hCust : lu.hasForbiddenCustomLowering fn = true) :
    (extractOpFnAux lu allowSelfTail allowLinearCall fnFuel stack memo fn).isOk = false := by
  cases fnFuel with
  | zero => rfl
  | succ k =>
    unfold extractOpFnAux
    simp [hCust, bind, Except.bind, throw, throwThe, MonadExceptOf.throw, Except.isOk, Except.toBool]

public theorem extractOpFnAux_rejects_cycle (lu : CostedIRLookup)
    (allowSelfTail : Name → Option Nat) (allowLinearCall : Name → Name → Bool)
    (fnFuel : Nat) (stack : List Name) (memo : OpMemo) (fn : Name)
    (hMem : stack.any (AcornArtifacts.nameEq · fn) = true) :
    (extractOpFnAux lu allowSelfTail allowLinearCall fnFuel stack memo fn).isOk = false := by
  cases fnFuel with
  | zero => rfl
  | succ k =>
    unfold extractOpFnAux
    by_cases hCust : (lu.hasForbiddenCustomLowering fn ||
        (lu.verifiedCtorIdxImpl? fn).isSome) = true
    · simp [hCust, bind, Except.bind, throw, throwThe, MonadExceptOf.throw,
        Except.isOk, Except.toBool]
    · simp [hCust, hMem, bind, Except.bind, throw, throwThe, MonadExceptOf.throw,
        Except.isOk, Except.toBool]

public theorem extractOpFnAux_rejects_missing (lu : CostedIRLookup)
    (allowSelfTail : Name → Option Nat) (allowLinearCall : Name → Name → Bool)
    (fnFuel : Nat) (stack : List Name) (memo : OpMemo) (fn : Name)
    (hNotCycle : stack.any (AcornArtifacts.nameEq · fn) = false)
    (hNotMemo : lookupOpMemo memo fn = none)
    (hMissing : lu.findIRDecl fn = none) :
    (extractOpFnAux lu allowSelfTail allowLinearCall fnFuel stack memo fn).isOk = false := by
  cases fnFuel with
  | zero => rfl
  | succ k =>
    unfold extractOpFnAux
    by_cases hCust : (lu.hasForbiddenCustomLowering fn ||
        (lu.verifiedCtorIdxImpl? fn).isSome) = true
    · simp [hCust, bind, Except.bind, throw, throwThe, MonadExceptOf.throw,
        Except.isOk, Except.toBool]
    · simp [hCust, hNotCycle, hNotMemo, hMissing, throw, throwThe,
        MonadExceptOf.throw, Except.isOk, Except.toBool]

public theorem extractOpFnAux_rejects_extern (lu : CostedIRLookup)
    (allowSelfTail : Name → Option Nat) (allowLinearCall : Name → Name → Bool)
    (fnFuel : Nat) (stack : List Name) (memo : OpMemo) (fn : Name)
    (name : Name) (params : Array Param) (ty : IRType) (ext : ExternAttrData)
    (hNotCycle : stack.any (AcornArtifacts.nameEq · fn) = false)
    (hNotMemo : lookupOpMemo memo fn = none)
    (hExtern : lu.findIRDecl fn = some (.extern name params ty ext)) :
    (extractOpFnAux lu allowSelfTail allowLinearCall fnFuel stack memo fn).isOk = false := by
  cases fnFuel with
  | zero => rfl
  | succ k =>
    unfold extractOpFnAux
    by_cases hCust : (lu.hasForbiddenCustomLowering fn ||
        (lu.verifiedCtorIdxImpl? fn).isSome) = true
    · simp [hCust, bind, Except.bind, throw, throwThe, MonadExceptOf.throw,
        Except.isOk, Except.toBool]
    · simp [hCust, hNotCycle, hNotMemo, hExtern, throw, throwThe,
        MonadExceptOf.throw, Except.isOk, Except.toBool]

public theorem extractOpBodyWith_rejects_self_recursion (lu : CostedIRLookup)
    (callFn : OpMemo → Name → Except String (IRMetrics × OpMemo))
    (allowLin : Name → Bool) (owner : Name) (joins : OpJoinMetrics)
    (bodyFuel : Nat) (memo : OpMemo) (x : VarId) (ty : IRType) (callee : Name)
    (args : Array Arg) (rest : FnBody)
    (hSelf : AcornArtifacts.nameEq callee owner = true) :
    (extractOpBodyWith lu callFn false allowLin owner joins (bodyFuel + 1) memo
      (.vdecl x ty (.fap callee args) rest)).isOk = false := by
  unfold extractOpBodyWith
  simp [hSelf, throw, throwThe, MonadExceptOf.throw, Except.isOk, Except.toBool]

public theorem extractOpBodyWith_rejects_pap_self_recursion (lu : CostedIRLookup)
    (callFn : OpMemo → Name → Except String (IRMetrics × OpMemo))
    (allowSelfTail : Bool) (allowLin : Name → Bool) (owner : Name) (joins : OpJoinMetrics)
    (bodyFuel : Nat) (memo : OpMemo) (x : VarId) (ty : IRType) (callee : Name)
    (args : Array Arg) (rest : FnBody)
    (hSelf : AcornArtifacts.nameEq
      (if (lu.findIRDecl callee).isSome then callee else stripTrailingStr "_boxed" callee)
      owner = true) :
    (extractOpBodyWith lu callFn allowSelfTail allowLin owner joins (bodyFuel + 1) memo
      (.vdecl x ty (.pap callee args) rest)).isOk = false := by
  unfold extractOpBodyWith
  simp [hSelf, bind, Except.bind, throw, throwThe, MonadExceptOf.throw, Except.isOk, Except.toBool]

public theorem extractOpBodyWith_rejects_unallowed_external_fap (lu : CostedIRLookup)
    (callFn : OpMemo → Name → Except String (IRMetrics × OpMemo))
    (allowSelfTail : Bool) (allowLin : Name → Bool) (owner : Name) (joins : OpJoinMetrics)
    (bodyFuel : Nat) (memo : OpMemo) (x : VarId) (ty : IRType) (callee : Name)
    (args : Array Arg) (rest : FnBody)
    (hNotSelf : AcornArtifacts.nameEq callee owner = false)
    (hExt : lu.isIntraClosure callee = false)
    (hDisallowed : lu.isAllowedExternalIR callee = false)
    (hNotRatchet : allowLin callee = false) :
    (extractOpBodyWith lu callFn allowSelfTail allowLin owner joins (bodyFuel + 1) memo
      (.vdecl x ty (.fap callee args) rest)).isOk = false := by
  unfold extractOpBodyWith
  simp [hNotSelf, hExt, hDisallowed, hNotRatchet, bind, Except.bind, throw, throwThe,
    MonadExceptOf.throw, Except.isOk, Except.toBool]

public theorem extractOpBodyWith_rejects_unallowed_external_pap (lu : CostedIRLookup)
    (callFn : OpMemo → Name → Except String (IRMetrics × OpMemo))
    (allowSelfTail : Bool) (allowLin : Name → Bool) (owner : Name) (joins : OpJoinMetrics)
    (bodyFuel : Nat) (memo : OpMemo) (x : VarId) (ty : IRType) (callee : Name)
    (args : Array Arg) (rest : FnBody)
    (hNotSelf : AcornArtifacts.nameEq
      (if (lu.findIRDecl callee).isSome then callee else stripTrailingStr "_boxed" callee)
      owner = false)
    (hExt : lu.isIntraClosure
      (if (lu.findIRDecl callee).isSome then callee else stripTrailingStr "_boxed" callee) = false)
    (hDisallowed : lu.isAllowedExternalIR
      (if (lu.findIRDecl callee).isSome then callee else stripTrailingStr "_boxed" callee) = false)
    (hNotRatchet : allowLin
      (if (lu.findIRDecl callee).isSome then callee else stripTrailingStr "_boxed" callee) = false) :
    (extractOpBodyWith lu callFn allowSelfTail allowLin owner joins (bodyFuel + 1) memo
      (.vdecl x ty (.pap callee args) rest)).isOk = false := by
  unfold extractOpBodyWith
  simp [hNotSelf, hExt, hDisallowed, hNotRatchet, bind, Except.bind, throw, throwThe,
    MonadExceptOf.throw, Except.isOk, Except.toBool]

public theorem isAllowedO1ExternalIRCore_rejects_forbidden_linear (c : Name)
    (hForb : isForbiddenCostedOpLinearName c = true ∨
      isForbiddenCostedOpLinearName (stripCompilerSuffixesAux 8 c) = true) :
    isAllowedO1ExternalIRCore c = false := by
  unfold isAllowedO1ExternalIRCore
  rcases hForb with h | h <;> simp [h]

public theorem legacyCostedIR_zero_clean_ratchets (declName irFn callee : Name)
    (hClean : isLegacyCostedDeclPrefix declName = false) :
    legacyCostedIRSelfTailBound? declName irFn = none ∧
      isLegacyCostedIRLinearRatcheted declName irFn callee = false ∧
      isLegacyCostedDeclExternalIRRatcheted declName callee = false := by
  simp [legacyCostedIRSelfTailBound?, isLegacyCostedIRLinearRatcheted,
    isLegacyCostedDeclExternalIRRatcheted, hClean]

private theorem checkNoForbiddenCustomLowering_rejects_mem (lu : CostedIRLookup) (owner : Name) :
    ∀ (hs : List Name) (h : Name), h ∈ hs → lu.hasForbiddenCustomLowering h = true →
      (checkNoForbiddenCustomLowering lu owner hs).isOk = false
  | [], _, hMem, _ => by cases hMem
  | x :: rest, h, hMem, hCust => by
    unfold checkNoForbiddenCustomLowering
    cases hMem with
    | head => simp [hCust, throw, throwThe, MonadExceptOf.throw, Except.isOk, Except.toBool]
    | tail _ hTail =>
      split
      · rfl
      · exact checkNoForbiddenCustomLowering_rejects_mem lu owner rest h hTail hCust

public theorem verifyCostedDeclIR_rejects_decl_custom_lowering
    (lu : CostedIRLookup) (entry : CostedDeclAudit)
    (budgetOf : ExecPackageBucket → CodecBudgetSpec) (fnFuel : Nat)
    (auditedCosted : Std.TreeMap Name Name nameCmp)
    (hCust : lu.hasForbiddenCustomLowering entry.declName = true) :
    (verifyCostedDeclIR lu entry budgetOf fnFuel auditedCosted).isOk = false := by
  unfold verifyCostedDeclIR
  simp [hCust, bind, Except.bind, throw, throwThe, MonadExceptOf.throw, Except.isOk, Except.toBool]

public theorem verifyCostedDeclIR_rejects_opHelper_custom_lowering
    (lu : CostedIRLookup) (entry : CostedDeclAudit)
    (budgetOf : ExecPackageBucket → CodecBudgetSpec) (fnFuel : Nat)
    (auditedCosted : Std.TreeMap Name Name nameCmp) (helper : Name)
    (hNotErasedThm : ((!entry.returnsCosted && (resolvePrimaryIRNames lu entry.declName).isEmpty &&
      lu.isErasedTheoremAux entry.declName)) = false)
    (hMem : helper ∈ entry.opHelpers.toList)
    (hCust : lu.hasForbiddenCustomLowering helper = true) :
    (verifyCostedDeclIR lu entry budgetOf fnFuel auditedCosted).isOk = false := by
  unfold verifyCostedDeclIR
  by_cases hDecl : lu.hasForbiddenCustomLowering entry.declName = true
  · simp [hDecl, bind, Except.bind, throw, throwThe, MonadExceptOf.throw, Except.isOk, Except.toBool]
  · simp only [hDecl, ↓reduceIte, hNotErasedThm, Bool.false_eq_true, bind, Except.bind]
    have hFail := checkNoForbiddenCustomLowering_rejects_mem lu entry.declName
      entry.opHelpers.toList helper hMem hCust
    cases hChk : checkNoForbiddenCustomLowering lu entry.declName entry.opHelpers.toList with
    | error _ => rfl
    | ok _ => rw [hChk] at hFail; cases hFail

public theorem verifyCostedDeclIR_rejects_missing_moduleDecls
    (lu : CostedIRLookup) (entry : CostedDeclAudit)
    (budgetOf : ExecPackageBucket → CodecBudgetSpec) (fnFuel : Nat)
    (auditedCosted : Std.TreeMap Name Name nameCmp)
    (hRet : entry.returnsCosted = true)
    (hMissingMod : lu.moduleDecls entry.mod = none) :
    (verifyCostedDeclIR lu entry budgetOf fnFuel auditedCosted).isOk = false := by
  unfold verifyCostedDeclIR
  by_cases hDecl : lu.hasForbiddenCustomLowering entry.declName = true
  · simp [hDecl, bind, Except.bind, throw, throwThe, MonadExceptOf.throw, Except.isOk, Except.toBool]
  · simp only [hDecl, ↓reduceIte, hRet, Bool.not_true, Bool.false_and, Bool.false_eq_true,
      bind, Except.bind]
    cases checkNoForbiddenCustomLowering lu entry.declName entry.opHelpers.toList with
    | error _ => rfl
    | ok _ =>
      simp only [hMissingMod, throw, throwThe, MonadExceptOf.throw]
      split <;> rfl

public theorem checkDeclExternalIRBody_rejects_intra_custom_lowering_fap {σ : Type}
    (lu : CostedIRLookup) (allowLin : Name → Bool)
    (isAudited : Name → Bool) (verifyIntra : σ → Name → Except String σ)
    (owner : Name) (fuel : Nat) (st : σ)
    (x : VarId) (ty : IRType) (callee : Name) (args : Array Arg) (rest : FnBody)
    (hIntra : lu.isIntraClosure callee = true)
    (hCust : lu.hasForbiddenCustomLowering callee = true) :
    (checkDeclExternalIRBody lu allowLin isAudited verifyIntra owner (fuel + 1) st
      (.vdecl x ty (.fap callee args) rest)).isOk = false := by
  unfold checkDeclExternalIRBody
  simp [hIntra, hCust, bind, Except.bind, throw, throwThe, MonadExceptOf.throw,
    Except.isOk, Except.toBool]

public theorem checkDeclExternalIRBody_rejects_intra_custom_lowering_pap {σ : Type}
    (lu : CostedIRLookup) (allowLin : Name → Bool)
    (isAudited : Name → Bool) (verifyIntra : σ → Name → Except String σ)
    (owner : Name) (fuel : Nat) (st : σ)
    (x : VarId) (ty : IRType) (callee : Name) (args : Array Arg) (rest : FnBody)
    (hIntra : lu.isIntraClosure
      (if (lu.findIRDecl callee).isSome then callee else stripTrailingStr "_boxed" callee) = true)
    (hCust : lu.hasForbiddenCustomLowering
      (if (lu.findIRDecl callee).isSome then callee else stripTrailingStr "_boxed" callee) = true) :
    (checkDeclExternalIRBody lu allowLin isAudited verifyIntra owner (fuel + 1) st
      (.vdecl x ty (.pap callee args) rest)).isOk = false := by
  unfold checkDeclExternalIRBody
  simp [hIntra, hCust, bind, Except.bind, throw, throwThe, MonadExceptOf.throw,
    Except.isOk, Except.toBool]

public theorem checkDeclExternalIRBody_rejects_unaudited_intra_fap {σ : Type}
    (lu : CostedIRLookup) (allowLin : Name → Bool)
    (isAudited : Name → Bool) (verifyIntra : σ → Name → Except String σ)
    (owner : Name) (fuel : Nat) (st : σ)
    (x : VarId) (ty : IRType) (callee : Name) (args : Array Arg) (rest : FnBody)
    (hIntra : lu.isIntraClosure callee = true)
    (hNotAudited : isAudited callee = false)
    (hVerifyFail : (verifyIntra st callee).isOk = false) :
    (checkDeclExternalIRBody lu allowLin isAudited verifyIntra owner (fuel + 1) st
      (.vdecl x ty (.fap callee args) rest)).isOk = false := by
  unfold checkDeclExternalIRBody
  by_cases hCust : (lu.hasForbiddenCustomLowering callee ||
      (lu.verifiedCtorIdxImpl? callee).isSome) = true
  · simp [hIntra, hCust, bind, Except.bind, throw, throwThe, MonadExceptOf.throw,
      Except.isOk, Except.toBool]
  · simp only [hIntra, hCust, hNotAudited, ↓reduceIte, Bool.false_eq_true, bind, Except.bind]
    cases hRes : verifyIntra st callee with
    | error _ => rfl
    | ok _ => rw [hRes] at hVerifyFail; cases hVerifyFail

public theorem checkDeclExternalIRBody_rejects_unaudited_intra_pap {σ : Type}
    (lu : CostedIRLookup) (allowLin : Name → Bool)
    (isAudited : Name → Bool) (verifyIntra : σ → Name → Except String σ)
    (owner : Name) (fuel : Nat) (st : σ)
    (x : VarId) (ty : IRType) (callee : Name) (args : Array Arg) (rest : FnBody)
    (hIntra : lu.isIntraClosure
      (if (lu.findIRDecl callee).isSome then callee else stripTrailingStr "_boxed" callee) = true)
    (hNotAudited : isAudited
      (if (lu.findIRDecl callee).isSome then callee else stripTrailingStr "_boxed" callee) = false)
    (hVerifyFail : (verifyIntra st
      (if (lu.findIRDecl callee).isSome then callee else stripTrailingStr "_boxed" callee)).isOk = false) :
    (checkDeclExternalIRBody lu allowLin isAudited verifyIntra owner (fuel + 1) st
      (.vdecl x ty (.pap callee args) rest)).isOk = false := by
  unfold checkDeclExternalIRBody
  let target := if (lu.findIRDecl callee).isSome then callee else stripTrailingStr "_boxed" callee
  by_cases hCust : (lu.hasForbiddenCustomLowering target ||
      (lu.verifiedCtorIdxImpl? target).isSome) = true
  · simp [target] at hCust
    simp [hIntra, hCust, bind, Except.bind, throw, throwThe, MonadExceptOf.throw,
      Except.isOk, Except.toBool]
  · simp only [target] at hCust
    simp only [hIntra, hCust, hNotAudited, ↓reduceIte, Bool.false_eq_true, bind, Except.bind]
    cases hRes : verifyIntra st
        (if (lu.findIRDecl callee).isSome then callee else stripTrailingStr "_boxed" callee) with
    | error _ => rfl
    | ok _ => rw [hRes] at hVerifyFail; cases hVerifyFail

public theorem checkDeclExternalIRBody_rejects_unallowed_external_fap {σ : Type}
    (lu : CostedIRLookup) (allowLin : Name → Bool)
    (isAudited : Name → Bool) (verifyIntra : σ → Name → Except String σ)
    (owner : Name) (fuel : Nat) (st : σ)
    (x : VarId) (ty : IRType) (callee : Name) (args : Array Arg) (rest : FnBody)
    (hExt : lu.isIntraClosure callee = false)
    (hDisallowed : lu.isAllowedExternalIR callee = false)
    (hNotRatchet : allowLin callee = false) :
    (checkDeclExternalIRBody lu allowLin isAudited verifyIntra owner (fuel + 1) st
      (.vdecl x ty (.fap callee args) rest)).isOk = false := by
  unfold checkDeclExternalIRBody
  simp [hExt, hDisallowed, hNotRatchet, bind, Except.bind,
    throw, throwThe, MonadExceptOf.throw, Except.isOk, Except.toBool]

public theorem checkDeclExternalIRBody_rejects_unallowed_external_pap {σ : Type}
    (lu : CostedIRLookup) (allowLin : Name → Bool)
    (isAudited : Name → Bool) (verifyIntra : σ → Name → Except String σ)
    (owner : Name) (fuel : Nat) (st : σ)
    (x : VarId) (ty : IRType) (callee : Name) (args : Array Arg) (rest : FnBody)
    (hExt : lu.isIntraClosure
      (if (lu.findIRDecl callee).isSome then callee else stripTrailingStr "_boxed" callee) = false)
    (hDisallowed : lu.isAllowedExternalIR
      (if (lu.findIRDecl callee).isSome then callee else stripTrailingStr "_boxed" callee) = false)
    (hNotRatchet : allowLin
      (if (lu.findIRDecl callee).isSome then callee else stripTrailingStr "_boxed" callee) = false) :
    (checkDeclExternalIRBody lu allowLin isAudited verifyIntra owner (fuel + 1) st
      (.vdecl x ty (.pap callee args) rest)).isOk = false := by
  unfold checkDeclExternalIRBody
  simp [hExt, hDisallowed, hNotRatchet, bind, Except.bind,
    throw, throwThe, MonadExceptOf.throw, Except.isOk, Except.toBool]

public inductive JoinEnv where
  | nil
  | cons (j : JoinPointId) (arity : Nat) (val : FnBody) (parent : JoinEnv) (tail : JoinEnv)

@[expose] public def lookupJoinEnv : JoinEnv → JoinPointId → Option (Nat × FnBody × JoinEnv)
  | .nil, _ => none
  | .cons j arity val parent tail, target =>
    if j.idx == target.idx then some (arity, val, parent) else lookupJoinEnv tail target

public inductive ExecPathCost (lu : CostedIRLookup) :
    Name → JoinEnv → FnBody → IRMetrics → Prop where
  | ret (owner : Name) (jEnv : JoinEnv) (v : Arg) :
      ExecPathCost lu owner jEnv (.ret v) { irOps := 1 }
  | unreachable (owner : Name) (jEnv : JoinEnv) :
      ExecPathCost lu owner jEnv .unreachable { irOps := 1 }
  | set (owner : Name) (jEnv : JoinEnv) (x : VarId) (i : Nat) (y : Arg)
      (rest : FnBody) (mRest : IRMetrics) :
      ExecPathCost lu owner jEnv rest mRest →
      ExecPathCost lu owner jEnv (.set x i y rest) (IRMetrics.seq { irOps := 1 } mRest)
  | setTag (owner : Name) (jEnv : JoinEnv) (x : VarId) (cidx : Nat)
      (rest : FnBody) (mRest : IRMetrics) :
      ExecPathCost lu owner jEnv rest mRest →
      ExecPathCost lu owner jEnv (.setTag x cidx rest) (IRMetrics.seq { irOps := 1 } mRest)
  | uset (owner : Name) (jEnv : JoinEnv) (x : VarId) (i : Nat) (y : VarId)
      (rest : FnBody) (mRest : IRMetrics) :
      ExecPathCost lu owner jEnv rest mRest →
      ExecPathCost lu owner jEnv (.uset x i y rest) (IRMetrics.seq { irOps := 1 } mRest)
  | sset (owner : Name) (jEnv : JoinEnv) (x : VarId) (i o : Nat) (y : VarId) (t : IRType)
      (rest : FnBody) (mRest : IRMetrics) :
      ExecPathCost lu owner jEnv rest mRest →
      ExecPathCost lu owner jEnv (.sset x i o y t rest) (IRMetrics.seq { irOps := 1 } mRest)
  | inc (owner : Name) (jEnv : JoinEnv) (x : VarId) (n : Nat) (c p : Bool)
      (rest : FnBody) (mRest : IRMetrics) :
      ExecPathCost lu owner jEnv rest mRest →
      ExecPathCost lu owner jEnv (.inc x n c p rest)
        (IRMetrics.seq { irOps := 1, rcOps := 1 } mRest)
  | dec (owner : Name) (jEnv : JoinEnv) (x : VarId) (n : Nat) (c p : Bool)
      (rest : FnBody) (mRest : IRMetrics) :
      ExecPathCost lu owner jEnv rest mRest →
      ExecPathCost lu owner jEnv (.dec x n c p rest)
        (IRMetrics.seq { irOps := 1, rcOps := 1 } mRest)
  | del (owner : Name) (jEnv : JoinEnv) (x : VarId)
      (rest : FnBody) (mRest : IRMetrics) :
      ExecPathCost lu owner jEnv rest mRest →
      ExecPathCost lu owner jEnv (.del x rest)
        (IRMetrics.seq { irOps := 1, rcOps := 1 } mRest)
  | jdecl (owner : Name) (jEnv : JoinEnv) (j : JoinPointId) (params : Array Param)
      (val rest : FnBody) (mRest : IRMetrics) :
      ExecPathCost lu owner (.cons j params.size val jEnv jEnv) rest mRest →
      ExecPathCost lu owner jEnv (.jdecl j params val rest) mRest
  | jmp (owner : Name) (jEnv : JoinEnv) (j : JoinPointId) (args : Array Arg)
      (arity : Nat) (valBody : FnBody) (valEnv : JoinEnv) (mTarget : IRMetrics) :
      lookupJoinEnv jEnv j = some (arity, valBody, valEnv) →
      args.size = arity →
      ExecPathCost lu owner valEnv valBody mTarget →
      ExecPathCost lu owner jEnv (.jmp j args) (IRMetrics.seq { irOps := 1 } mTarget)
  | caseAlt (owner : Name) (jEnv : JoinEnv) (tid : Name) (x : VarId) (xType : IRType)
      (alts : Array Alt) (alt : Alt) (branchBody : FnBody) (mBranch : IRMetrics) :
      alt ∈ alts.toList →
      branchBody = (match alt with | .ctor _ b => b | .default b => b) →
      ExecPathCost lu owner jEnv branchBody mBranch →
      ExecPathCost lu owner jEnv (.case tid x xType alts)
        (IRMetrics.seq { irOps := 1, branches := 1 } mBranch)
  | vdeclLocal (owner : Name) (jEnv : JoinEnv) (x : VarId) (t : IRType)
      (e : IR.Expr) (rest : FnBody) (mRest : IRMetrics) :
      (match e with
       | .fap callee _ => lu.isIntraClosure callee = false
       | .pap callee _ =>
         lu.isIntraClosure
           (if (lu.findIRDecl callee).isSome then callee else stripTrailingStr "_boxed" callee) =
           false
       | _ => True) →
      ExecPathCost lu owner jEnv rest mRest →
      ExecPathCost lu owner jEnv (.vdecl x t e rest) (IRMetrics.seq (exprMetrics e) mRest)
  | vdeclFapIntra (owner : Name) (jEnv : JoinEnv) (x : VarId) (t : IRType)
      (callee : Name) (args : Array Arg) (rest : FnBody)
      (cName : Name) (cParams : Array Param) (cTy : IRType) (cBody : FnBody) (cInfo : DeclInfo)
      (mSub mRest : IRMetrics) :
      lu.isIntraClosure callee = true →
      lu.findIRDecl callee = some (.fdecl cName cParams cTy cBody cInfo) →
      ExecPathCost lu cName .nil cBody mSub →
      ExecPathCost lu owner jEnv rest mRest →
      ExecPathCost lu owner jEnv (.vdecl x t (.fap callee args) rest)
        (IRMetrics.seq (IRMetrics.seq (exprMetrics (.fap callee args)) mSub) mRest)
  | vdeclPapAllocOnly (owner : Name) (jEnv : JoinEnv) (x : VarId) (t : IRType)
      (callee : Name) (args : Array Arg) (rest : FnBody) (mRest : IRMetrics) :
      lu.isIntraClosure
        (if (lu.findIRDecl callee).isSome then callee else stripTrailingStr "_boxed" callee) =
        true →
      ExecPathCost lu owner jEnv rest mRest →
      ExecPathCost lu owner jEnv (.vdecl x t (.pap callee args) rest)
        (IRMetrics.seq (exprMetrics (.pap callee args)) mRest)
  | vdeclPapIntra (owner : Name) (jEnv : JoinEnv) (x : VarId) (t : IRType)
      (callee : Name) (args : Array Arg) (rest : FnBody)
      (cName : Name) (cParams : Array Param) (cTy : IRType) (cBody : FnBody) (cInfo : DeclInfo)
      (mSub mRest : IRMetrics) :
      lu.isIntraClosure
        (if (lu.findIRDecl callee).isSome then callee else stripTrailingStr "_boxed" callee) =
        true →
      lu.findIRDecl
        (if (lu.findIRDecl callee).isSome then callee else stripTrailingStr "_boxed" callee) =
        some (.fdecl cName cParams cTy cBody cInfo) →
      ExecPathCost lu cName .nil cBody mSub →
      ExecPathCost lu owner jEnv rest mRest →
      ExecPathCost lu owner jEnv (.vdecl x t (.pap callee args) rest)
        (IRMetrics.seq (IRMetrics.seq (exprMetrics (.pap callee args)) mSub) mRest)

public def JoinsSound (lu : CostedIRLookup) (owner : Name)
    (jEnv : JoinEnv) (joins : OpJoinMetrics) : Prop :=
  ∀ j arity valBody valEnv,
    lookupJoinEnv jEnv j = some (arity, valBody, valEnv) →
    ∃ bound, lookupOpJoin joins j = some (arity, bound) ∧
      ∀ m, ExecPathCost lu owner valEnv valBody m → IRMetrics.le m bound

public def OpMemoSound (lu : CostedIRLookup) (memo : OpMemo) : Prop :=
  ∀ fn bound, lookupOpMemo memo fn = some bound →
    ∀ name params ty body info,
      lu.findIRDecl fn = some (.fdecl name params ty body info) →
      ∀ mPath, ExecPathCost lu name .nil body mPath → IRMetrics.le mPath bound

private theorem extractOpAltsWith_sound (lu : CostedIRLookup) (owner : Name) (jEnv : JoinEnv)
    (evalBody : OpMemo → FnBody → Except String (IRMetrics × OpMemo))
    (hEval : ∀ memo body bound memo',
      OpMemoSound lu memo →
      evalBody memo body = .ok (bound, memo') →
      OpMemoSound lu memo' ∧
        ∀ m, ExecPathCost lu owner jEnv body m → IRMetrics.le m bound) :
    ∀ alts memo first best res memo',
      OpMemoSound lu memo →
      extractOpAltsWith evalBody memo first best alts = .ok (res, memo') →
      OpMemoSound lu memo' ∧
        (first = false → IRMetrics.le best res) ∧
        (∀ alt ∈ alts, ∀ m,
          ExecPathCost lu owner jEnv (match alt with | .ctor _ b => b | .default b => b) m →
          IRMetrics.le m res)
  | [], memo, first, best, res, memo', hMemo, hOk => by
    unfold extractOpAltsWith at hOk
    simp only [pure, Except.pure] at hOk
    cases hOk
    exact ⟨hMemo, fun _ => IRMetrics.le_refl _, fun _ hMem => by cases hMem⟩
  | alt :: rest, memo, first, best, res, memo', hMemo, hOk => by
    unfold extractOpAltsWith at hOk
    simp only [bind, Except.bind] at hOk
    cases alt with
    | ctor info b =>
      dsimp only at hOk
      cases hStep : evalBody memo b with
      | error e => rw [hStep] at hOk; cases hOk
      | ok pair =>
        rcases pair with ⟨mAlt, memo1⟩
        rw [hStep] at hOk
        dsimp only at hOk
        have ⟨hMemo1, hAlt⟩ := hEval memo b mAlt memo1 hMemo hStep
        let nextBest := if first then mAlt else IRMetrics.altMax best mAlt
        have ⟨hMemo', hNextLe, hRest⟩ :=
          extractOpAltsWith_sound lu owner jEnv evalBody hEval rest memo1 false nextBest res memo'
            hMemo1 hOk
        have hBestRes : first = false → IRMetrics.le best res := by
          intro hFalse
          have h1 : IRMetrics.le best nextBest := by
            dsimp only [nextBest]; rw [hFalse]; exact IRMetrics.le_altMax_left best mAlt
          exact IRMetrics.le_trans h1 (hNextLe rfl)
        have hMAltNext : IRMetrics.le mAlt nextBest := by
          dsimp only [nextBest]
          cases first
          · exact IRMetrics.le_altMax_right best mAlt
          · exact IRMetrics.le_refl mAlt
        refine ⟨hMemo', hBestRes, ?_⟩
        intro alt' hMem m hPath
        cases hMem with
        | head =>
          exact IRMetrics.le_trans (hAlt m hPath) (IRMetrics.le_trans hMAltNext (hNextLe rfl))
        | tail _ hTail =>
          exact hRest alt' hTail m hPath
    | default b =>
      dsimp only at hOk
      cases hStep : evalBody memo b with
      | error e => rw [hStep] at hOk; cases hOk
      | ok pair =>
        rcases pair with ⟨mAlt, memo1⟩
        rw [hStep] at hOk
        dsimp only at hOk
        have ⟨hMemo1, hAlt⟩ := hEval memo b mAlt memo1 hMemo hStep
        let nextBest := if first then mAlt else IRMetrics.altMax best mAlt
        have ⟨hMemo', hNextLe, hRest⟩ :=
          extractOpAltsWith_sound lu owner jEnv evalBody hEval rest memo1 false nextBest res memo'
            hMemo1 hOk
        have hBestRes : first = false → IRMetrics.le best res := by
          intro hFalse
          have h1 : IRMetrics.le best nextBest := by
            dsimp only [nextBest]; rw [hFalse]; exact IRMetrics.le_altMax_left best mAlt
          exact IRMetrics.le_trans h1 (hNextLe rfl)
        have hMAltNext : IRMetrics.le mAlt nextBest := by
          dsimp only [nextBest]
          cases first
          · exact IRMetrics.le_altMax_right best mAlt
          · exact IRMetrics.le_refl mAlt
        refine ⟨hMemo', hBestRes, ?_⟩
        intro alt' hMem m hPath
        cases hMem with
        | head =>
          exact IRMetrics.le_trans (hAlt m hPath) (IRMetrics.le_trans hMAltNext (hNextLe rfl))
        | tail _ hTail =>
          exact hRest alt' hTail m hPath

private theorem extractOpBodyWith_sound (lu : CostedIRLookup)
    (callFn : OpMemo → Name → Except String (IRMetrics × OpMemo))
    (allowLin : Name → Bool) (owner : Name)
    (hCall : ∀ memo callee bound memo',
      OpMemoSound lu memo →
      callFn memo callee = .ok (bound, memo') →
      OpMemoSound lu memo' ∧
        ∀ cName cParams cTy cBody cInfo mSub,
          lu.findIRDecl callee = some (.fdecl cName cParams cTy cBody cInfo) →
          ExecPathCost lu cName .nil cBody mSub → IRMetrics.le mSub bound) :
    ∀ bodyFuel joins jEnv memo body bound memo',
      JoinsSound lu owner jEnv joins →
      OpMemoSound lu memo →
      extractOpBodyWith lu callFn false allowLin owner joins bodyFuel memo body =
        .ok (bound, memo') →
      OpMemoSound lu memo' ∧
        ∀ mPath, ExecPathCost lu owner jEnv body mPath → IRMetrics.le mPath bound
  | 0, _, _, _, _, _, _, _, _, hOk => by
    unfold extractOpBodyWith at hOk
    simp [throw, throwThe, MonadExceptOf.throw] at hOk
  | bodyFuel + 1, joins, jEnv, memo, body, bound, memo', hJoins, hMemo, hOk => by
    have ih := extractOpBodyWith_sound lu callFn allowLin owner hCall bodyFuel
    cases body with
    | ret v =>
      unfold extractOpBodyWith at hOk
      simp only [pure, Except.pure] at hOk
      cases hOk
      refine ⟨hMemo, fun mPath hPath => ?_⟩
      cases hPath
      exact IRMetrics.le_refl _
    | unreachable =>
      unfold extractOpBodyWith at hOk
      simp only [pure, Except.pure] at hOk
      cases hOk
      refine ⟨hMemo, fun mPath hPath => ?_⟩
      cases hPath
      exact IRMetrics.le_refl _
    | set x i y rest =>
      unfold extractOpBodyWith at hOk
      simp only [bind, Except.bind, pure, Except.pure] at hOk
      cases hRest : extractOpBodyWith lu callFn false allowLin owner joins bodyFuel memo rest with
      | error e => rw [hRest] at hOk; cases hOk
      | ok p =>
        rcases p with ⟨tailM, memo1⟩; rw [hRest] at hOk; cases hOk
        have ⟨hMemo1, hTail⟩ := ih joins jEnv memo rest tailM memo1 hJoins hMemo hRest
        refine ⟨hMemo1, fun mPath hPath => ?_⟩
        cases hPath with
        | set _ _ _ _ _ _ mR hR => exact IRMetrics.seq_mono (IRMetrics.le_refl _) (hTail mR hR)
    | setTag x cidx rest =>
      unfold extractOpBodyWith at hOk
      simp only [bind, Except.bind, pure, Except.pure] at hOk
      cases hRest : extractOpBodyWith lu callFn false allowLin owner joins bodyFuel memo rest with
      | error e => rw [hRest] at hOk; cases hOk
      | ok p =>
        rcases p with ⟨tailM, memo1⟩; rw [hRest] at hOk; cases hOk
        have ⟨hMemo1, hTail⟩ := ih joins jEnv memo rest tailM memo1 hJoins hMemo hRest
        refine ⟨hMemo1, fun mPath hPath => ?_⟩
        cases hPath with
        | setTag _ _ _ _ _ mR hR => exact IRMetrics.seq_mono (IRMetrics.le_refl _) (hTail mR hR)
    | uset x i y rest =>
      unfold extractOpBodyWith at hOk
      simp only [bind, Except.bind, pure, Except.pure] at hOk
      cases hRest : extractOpBodyWith lu callFn false allowLin owner joins bodyFuel memo rest with
      | error e => rw [hRest] at hOk; cases hOk
      | ok p =>
        rcases p with ⟨tailM, memo1⟩; rw [hRest] at hOk; cases hOk
        have ⟨hMemo1, hTail⟩ := ih joins jEnv memo rest tailM memo1 hJoins hMemo hRest
        refine ⟨hMemo1, fun mPath hPath => ?_⟩
        cases hPath with
        | uset _ _ _ _ _ _ mR hR => exact IRMetrics.seq_mono (IRMetrics.le_refl _) (hTail mR hR)
    | sset x i o y t rest =>
      unfold extractOpBodyWith at hOk
      simp only [bind, Except.bind, pure, Except.pure] at hOk
      cases hRest : extractOpBodyWith lu callFn false allowLin owner joins bodyFuel memo rest with
      | error e => rw [hRest] at hOk; cases hOk
      | ok p =>
        rcases p with ⟨tailM, memo1⟩; rw [hRest] at hOk; cases hOk
        have ⟨hMemo1, hTail⟩ := ih joins jEnv memo rest tailM memo1 hJoins hMemo hRest
        refine ⟨hMemo1, fun mPath hPath => ?_⟩
        cases hPath with
        | sset _ _ _ _ _ _ _ _ mR hR =>
          exact IRMetrics.seq_mono (IRMetrics.le_refl _) (hTail mR hR)
    | inc x n c p rest =>
      unfold extractOpBodyWith at hOk
      simp only [bind, Except.bind, pure, Except.pure] at hOk
      cases hRest : extractOpBodyWith lu callFn false allowLin owner joins bodyFuel memo rest with
      | error e => rw [hRest] at hOk; cases hOk
      | ok pr =>
        rcases pr with ⟨tailM, memo1⟩; rw [hRest] at hOk; cases hOk
        have ⟨hMemo1, hTail⟩ := ih joins jEnv memo rest tailM memo1 hJoins hMemo hRest
        refine ⟨hMemo1, fun mPath hPath => ?_⟩
        cases hPath with
        | inc _ _ _ _ _ _ _ mR hR => exact IRMetrics.seq_mono (IRMetrics.le_refl _) (hTail mR hR)
    | dec x n c p rest =>
      unfold extractOpBodyWith at hOk
      simp only [bind, Except.bind, pure, Except.pure] at hOk
      cases hRest : extractOpBodyWith lu callFn false allowLin owner joins bodyFuel memo rest with
      | error e => rw [hRest] at hOk; cases hOk
      | ok pr =>
        rcases pr with ⟨tailM, memo1⟩; rw [hRest] at hOk; cases hOk
        have ⟨hMemo1, hTail⟩ := ih joins jEnv memo rest tailM memo1 hJoins hMemo hRest
        refine ⟨hMemo1, fun mPath hPath => ?_⟩
        cases hPath with
        | dec _ _ _ _ _ _ _ mR hR => exact IRMetrics.seq_mono (IRMetrics.le_refl _) (hTail mR hR)
    | del x rest =>
      unfold extractOpBodyWith at hOk
      simp only [bind, Except.bind, pure, Except.pure] at hOk
      cases hRest : extractOpBodyWith lu callFn false allowLin owner joins bodyFuel memo rest with
      | error e => rw [hRest] at hOk; cases hOk
      | ok pr =>
        rcases pr with ⟨tailM, memo1⟩; rw [hRest] at hOk; cases hOk
        have ⟨hMemo1, hTail⟩ := ih joins jEnv memo rest tailM memo1 hJoins hMemo hRest
        refine ⟨hMemo1, fun mPath hPath => ?_⟩
        cases hPath with
        | del _ _ _ _ mR hR => exact IRMetrics.seq_mono (IRMetrics.le_refl _) (hTail mR hR)
    | jmp j args =>
      unfold extractOpBodyWith at hOk
      simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hOk
      cases hLook : lookupOpJoin joins j with
      | none => rw [hLook] at hOk; cases hOk
      | some entry =>
        rcases entry with ⟨arity, targetM⟩
        rw [hLook] at hOk
        by_cases hAr : args.size == arity
        · simp only [hAr, ↓reduceIte] at hOk
          cases hOk
          refine ⟨hMemo, fun mPath hPath => ?_⟩
          cases hPath with
          | jmp _ _ _ _ arity' valBody valEnv mTarget hEnv _ hTarget =>
            have ⟨b, hLook', hBound⟩ := hJoins j arity' valBody valEnv hEnv
            rw [hLook] at hLook'
            cases hLook'
            exact IRMetrics.seq_mono (IRMetrics.le_refl _) (hBound mTarget hTarget)
        · simp only [hAr] at hOk
          cases hOk
    | jdecl j params val rest =>
      unfold extractOpBodyWith at hOk
      simp only [bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hOk
      by_cases hDup : joins.any (fun entry => entry.1.idx == j.idx)
      · simp only [hDup, ↓reduceIte] at hOk; cases hOk
      · simp only [hDup] at hOk
        cases hVal : extractOpBodyWith lu callFn false allowLin owner joins bodyFuel memo val with
        | error e => rw [hVal] at hOk; cases hOk
        | ok pv =>
          rcases pv with ⟨valM, memo1⟩
          rw [hVal] at hOk
          dsimp only at hOk
          have ⟨hMemo1, hValBound⟩ := ih joins jEnv memo val valM memo1 hJoins hMemo hVal
          have hJoins' : JoinsSound lu owner (.cons j params.size val jEnv jEnv)
              ((j, params.size, valM) :: joins) := by
            intro j' arity' valBody' valEnv' hEnv'
            unfold lookupJoinEnv at hEnv'
            by_cases hEq : j.idx == j'.idx
            · simp only [hEq, ↓reduceIte] at hEnv'
              cases hEnv'
              refine ⟨valM, ?_, hValBound⟩
              unfold lookupOpJoin
              simp only [List.find?, hEq, Option.map_some]
            · simp only [hEq] at hEnv'
              have ⟨b, hLook, hB⟩ := hJoins j' arity' valBody' valEnv' hEnv'
              refine ⟨b, ?_, hB⟩
              unfold lookupOpJoin
              simp only [List.find?, hEq]
              exact hLook
          have ⟨hMemo', hRestBound⟩ := ih ((j, params.size, valM) :: joins)
            (.cons j params.size val jEnv jEnv) memo1 rest bound memo' hJoins' hMemo1 hOk
          refine ⟨hMemo', fun mPath hPath => ?_⟩
          cases hPath with
          | jdecl _ _ _ _ _ _ _ hR => exact hRestBound mPath hR
    | case tid x xType alts =>
      unfold extractOpBodyWith at hOk
      simp only [bind, Except.bind, pure, Except.pure] at hOk
      cases hAlts : extractOpAltsWith
          (extractOpBodyWith lu callFn false allowLin owner joins bodyFuel)
          memo true IRMetrics.zero alts.toList with
      | error e => rw [hAlts] at hOk; cases hOk
      | ok pa =>
        rcases pa with ⟨best, memo1⟩
        rw [hAlts] at hOk
        cases hOk
        have ⟨hMemo1, _, hAltBound⟩ :=
          extractOpAltsWith_sound lu owner jEnv
            (extractOpBodyWith lu callFn false allowLin owner joins bodyFuel)
            (fun m b bd m' hM hE => ih joins jEnv m b bd m' hJoins hM hE)
            alts.toList memo true IRMetrics.zero best memo1 hMemo hAlts
        refine ⟨hMemo1, fun mPath hPath => ?_⟩
        cases hPath with
        | caseAlt _ _ _ _ _ _ alt branchBody mBranch hMem hEq hBranch =>
          subst hEq
          exact IRMetrics.seq_mono (IRMetrics.le_refl _) (hAltBound alt hMem mBranch hBranch)
    | vdecl x t e rest =>
      cases e with
      | fap callee args =>
        unfold extractOpBodyWith at hOk
        simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hOk
        by_cases hSelf : AcornArtifacts.nameEq callee owner
        · simp only [hSelf, ↓reduceIte] at hOk; cases hOk
        · simp only [hSelf] at hOk
          cases hIntra : lu.isIntraClosure callee with
          | true =>
            simp only [hIntra, ↓reduceIte] at hOk
            cases hSub : callFn memo callee with
            | error err => rw [hSub] at hOk; cases hOk
            | ok ps =>
              rcases ps with ⟨subM, memo1⟩
              rw [hSub] at hOk
              dsimp only at hOk
              cases hRest : extractOpBodyWith lu callFn false allowLin owner joins bodyFuel
                  memo1 rest with
              | error err => rw [hRest] at hOk; cases hOk
              | ok pr =>
                rcases pr with ⟨tailM, memo2⟩
                rw [hRest] at hOk; cases hOk
                have ⟨hMemo1, hSubBound⟩ := hCall memo callee subM memo1 hMemo hSub
                have ⟨hMemo2, hTailBound⟩ := ih joins jEnv memo1 rest tailM memo2 hJoins hMemo1 hRest
                refine ⟨hMemo2, fun mPath hPath => ?_⟩
                cases hPath with
                | vdeclLocal _ _ _ _ _ _ _ hLoc _ =>
                  simp [hIntra] at hLoc
                | vdeclFapIntra _ _ _ _ _ _ _ cName cParams cTy cBody cInfo mSub mRest
                    _ hFind hSubP hRestP =>
                  exact IRMetrics.seq_mono
                    (IRMetrics.seq_mono (IRMetrics.le_refl _)
                      (hSubBound cName cParams cTy cBody cInfo mSub hFind hSubP))
                    (hTailBound mRest hRestP)
          | false =>
            simp only [hIntra] at hOk
            by_cases hAllow : lu.isAllowedExternalIR callee || allowLin callee
            · simp only [hAllow, ↓reduceIte] at hOk
              cases hRest : extractOpBodyWith lu callFn false allowLin owner joins bodyFuel
                  memo rest with
              | error err => rw [hRest] at hOk; cases hOk
              | ok pr =>
                rcases pr with ⟨tailM, memo2⟩
                rw [hRest] at hOk; cases hOk
                have ⟨hMemo2, hTailBound⟩ := ih joins jEnv memo rest tailM memo2 hJoins hMemo hRest
                refine ⟨hMemo2, fun mPath hPath => ?_⟩
                cases hPath with
                | vdeclLocal _ _ _ _ _ _ mRest _ hRestP =>
                  exact IRMetrics.seq_mono (IRMetrics.le_refl _) (hTailBound mRest hRestP)
                | vdeclFapIntra _ _ _ _ _ _ _ _ _ _ _ _ _ _ hIn _ _ _ =>
                  rw [hIntra] at hIn; cases hIn
            · simp only [hAllow] at hOk; cases hOk
      | pap callee args =>
        unfold extractOpBodyWith at hOk
        simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hOk
        let target := if (lu.findIRDecl callee).isSome then callee
          else stripTrailingStr "_boxed" callee
        by_cases hSelf : AcornArtifacts.nameEq target owner
        · simp only [target] at hSelf
          simp only [hSelf, ↓reduceIte] at hOk; cases hOk
        · simp only [target] at hSelf
          simp only [hSelf] at hOk
          cases hIntra : lu.isIntraClosure target with
          | true =>
            simp only [target] at hIntra
            simp only [hIntra, ↓reduceIte] at hOk
            cases hSub : callFn memo target with
            | error err =>
              simp only [target] at hSub
              rw [hSub] at hOk; cases hOk
            | ok ps =>
              rcases ps with ⟨subM, memo1⟩
              simp only [target] at hSub
              rw [hSub] at hOk
              dsimp only at hOk
              cases hRest : extractOpBodyWith lu callFn false allowLin owner joins bodyFuel
                  memo1 rest with
              | error err => rw [hRest] at hOk; cases hOk
              | ok pr =>
                rcases pr with ⟨tailM, memo2⟩
                rw [hRest] at hOk; cases hOk
                have ⟨hMemo1, hSubBound⟩ := hCall memo target subM memo1 hMemo hSub
                have ⟨hMemo2, hTailBound⟩ := ih joins jEnv memo1 rest tailM memo2 hJoins hMemo1 hRest
                refine ⟨hMemo2, fun mPath hPath => ?_⟩
                cases hPath with
                | vdeclLocal _ _ _ _ _ _ _ hLoc _ =>
                  simp only [hIntra] at hLoc; cases hLoc
                | vdeclPapAllocOnly _ _ _ _ _ _ _ mRest _ hRestP =>
                  exact IRMetrics.seq_mono (IRMetrics.le_seq_left _ _) (hTailBound mRest hRestP)
                | vdeclPapIntra _ _ _ _ _ _ _ cName cParams cTy cBody cInfo mSub mRest
                    _ hFind hSubP hRestP =>
                  exact IRMetrics.seq_mono
                    (IRMetrics.seq_mono (IRMetrics.le_refl _)
                      (hSubBound cName cParams cTy cBody cInfo mSub hFind hSubP))
                    (hTailBound mRest hRestP)
          | false =>
            simp only [target] at hIntra
            simp only [hIntra] at hOk
            by_cases hAllow : lu.isAllowedExternalIR target || allowLin target
            · simp only [target] at hAllow
              simp only [hAllow, ↓reduceIte] at hOk
              cases hRest : extractOpBodyWith lu callFn false allowLin owner joins bodyFuel
                  memo rest with
              | error err => rw [hRest] at hOk; cases hOk
              | ok pr =>
                rcases pr with ⟨tailM, memo2⟩
                rw [hRest] at hOk; cases hOk
                have ⟨hMemo2, hTailBound⟩ := ih joins jEnv memo rest tailM memo2 hJoins hMemo hRest
                refine ⟨hMemo2, fun mPath hPath => ?_⟩
                cases hPath with
                | vdeclLocal _ _ _ _ _ _ mRest _ hRestP =>
                  exact IRMetrics.seq_mono (IRMetrics.le_refl _) (hTailBound mRest hRestP)
                | vdeclPapAllocOnly _ _ _ _ _ _ _ _ hIn _ =>
                  rw [hIntra] at hIn; cases hIn
                | vdeclPapIntra _ _ _ _ _ _ _ _ _ _ _ _ _ _ hIn _ _ _ =>
                  rw [hIntra] at hIn; cases hIn
            · simp only [target] at hAllow
              simp only [hAllow] at hOk; cases hOk
      | ctor _ _ | reset _ _ | reuse _ _ _ _ | proj _ _ | uproj _ _ | sproj _ _ _
      | ap _ _ | box _ _ | unbox _ | lit _ | isShared _ =>
        unfold extractOpBodyWith at hOk
        simp only [bind, Except.bind, pure, Except.pure] at hOk
        cases hRest : extractOpBodyWith lu callFn false allowLin owner joins bodyFuel
            memo rest with
        | error err => rw [hRest] at hOk; cases hOk
        | ok pr =>
          rcases pr with ⟨tailM, memo1⟩
          rw [hRest] at hOk; cases hOk
          have ⟨hMemo1, hTailBound⟩ := ih joins jEnv memo rest tailM memo1 hJoins hMemo hRest
          refine ⟨hMemo1, fun mPath hPath => ?_⟩
          cases hPath with
          | vdeclLocal _ _ _ _ _ _ mRest _ hRestP =>
            exact IRMetrics.seq_mono (IRMetrics.le_refl _) (hTailBound mRest hRestP)

public theorem extractOpFnAux_sound (lu : CostedIRLookup)
    (allowLin : Name → Name → Bool) :
    ∀ fnFuel stack memo fn bound memo',
      OpMemoSound lu memo →
      extractOpFnAux lu (fun _ => none) allowLin fnFuel stack memo fn = .ok (bound, memo') →
      OpMemoSound lu memo' ∧
        ∀ name params ty body info mPath,
          lu.findIRDecl fn = some (.fdecl name params ty body info) →
          ExecPathCost lu name .nil body mPath →
          IRMetrics.le mPath bound
  | 0, _, _, _, _, _, _, hOk => by
    unfold extractOpFnAux at hOk
    simp [throw, throwThe, MonadExceptOf.throw] at hOk
  | fnFuel + 1, stack, memo, fn, bound, memo', hMemo, hOk => by
    unfold extractOpFnAux at hOk
    simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hOk
    by_cases hCust : (lu.hasForbiddenCustomLowering fn ||
        (lu.verifiedCtorIdxImpl? fn).isSome) = true
    · simp only [hCust, ↓reduceIte] at hOk; cases hOk
    · simp only [hCust] at hOk
      by_cases hCyc : stack.any (AcornArtifacts.nameEq · fn)
      · simp only [hCyc, ↓reduceIte] at hOk; cases hOk
      · simp only [hCyc] at hOk
        cases hCached : lookupOpMemo memo fn with
        | some cached =>
          rw [hCached] at hOk
          cases hOk
          exact ⟨hMemo, fun name params ty body info mPath hFind hPath =>
            hMemo fn bound hCached name params ty body info hFind mPath hPath⟩
        | none =>
          rw [hCached] at hOk
          cases hFind : lu.findIRDecl fn with
          | none => rw [hFind] at hOk; cases hOk
          | some decl =>
            rw [hFind] at hOk
            cases decl with
            | extern _ _ _ _ => cases hOk
            | fdecl name params ty body info =>
              by_cases hNameEq : AcornArtifacts.nameEq name fn
              · simp only [hNameEq, ↓reduceIte, Option.isSome_none] at hOk
                cases hVerC : lu.verifyDeclC name (.fdecl name params ty body info) with
                | error err => rw [hVerC] at hOk; cases hOk
                | ok status =>
                  rw [hVerC] at hOk
                  dsimp only at hOk
                  cases hBody : extractOpBodyWith lu
                      (extractOpFnAux lu (fun _ => none) allowLin fnFuel (name :: stack))
                      false (allowLin name) name [] 8192 memo body with
                  | error err => rw [hBody] at hOk; cases hOk
                  | ok pb =>
                    rcases pb with ⟨m, memo1⟩
                    rw [hBody] at hOk
                    cases hOk
                    have hJoinsNil : JoinsSound lu name .nil [] := by
                      intro j ar vb ve hLook; cases hLook
                    have ⟨hMemo1, hBodyBound⟩ :=
                      extractOpBodyWith_sound lu
                        (extractOpFnAux lu (fun _ => none) allowLin fnFuel (name :: stack))
                        (allowLin name) name
                        (fun m0 c b0 m1 hM hC =>
                          extractOpFnAux_sound lu allowLin fnFuel (name :: stack) m0 c b0 m1 hM hC)
                        8192 [] .nil memo body m memo1 hJoinsNil hMemo hBody
                    have hMemo' : OpMemoSound lu ((fn, m) :: memo1) := by
                      intro fn' b' hLook' name' params' ty' body' info' hFind' mPath' hPath'
                      unfold lookupOpMemo at hLook'
                      simp only [List.find?] at hLook'
                      cases hEq : AcornArtifacts.nameEq fn fn' with
                      | true =>
                        simp only [hEq, Option.map_some] at hLook'
                        cases hLook'
                        have hFnEq : fn = fn' := (nameEq_iff fn fn').mp hEq
                        subst hFnEq
                        rw [hFind] at hFind'
                        cases hFind'
                        exact hBodyBound mPath' hPath'
                      | false =>
                        simp only [hEq] at hLook'
                        exact hMemo1 fn' b' hLook' name' params' ty' body' info' hFind' mPath' hPath'
                    refine ⟨hMemo', ?_⟩
                    intro name' params' ty' body' info' mPath hFind' hPath
                    cases hFind'
                    exact hBodyBound mPath hPath
              · simp only [hNameEq] at hOk; cases hOk

public theorem extractTransitiveOpMetrics_sound
    (lu : CostedIRLookup) (fnFuel : Nat) (fn : Name) (bound : IRMetrics)
    (name : Name) (params : Array Param) (ty : IRType) (body : FnBody) (info : DeclInfo)
    (mPath : IRMetrics)
    (hOk : extractTransitiveOpMetrics lu fnFuel fn = .ok bound)
    (hDecl : lu.findIRDecl fn = some (.fdecl name params ty body info))
    (hPath : ExecPathCost lu name .nil body mPath) :
    IRMetrics.le mPath bound := by
  unfold extractTransitiveOpMetrics at hOk
  simp only [bind, Except.bind, pure, Except.pure] at hOk
  cases hAux : extractOpFnAux lu (fun _ => none) (fun _ _ => false) fnFuel [] [] fn with
  | error e => rw [hAux] at hOk; cases hOk
  | ok p =>
    rcases p with ⟨m, memo'⟩
    rw [hAux] at hOk
    cases hOk
    have hMemoNil : OpMemoSound lu [] := by
      intro f b hL; simp [lookupOpMemo] at hL
    have ⟨_, hBound⟩ := extractOpFnAux_sound lu (fun _ _ => false) fnFuel [] [] fn m memo'
      hMemoNil hAux
    exact hBound name params ty body info mPath hDecl hPath

public theorem extractTransitiveOpMetrics_budget_sound
    (lu : CostedIRLookup) (fnFuel : Nat) (fn : Name) (bound : IRMetrics)
    (label : String) (spec : CodecBudgetSpec)
    (name : Name) (params : Array Param) (ty : IRType) (body : FnBody) (info : DeclInfo)
    (mPath : IRMetrics)
    (hOk : extractTransitiveOpMetrics lu fnFuel fn = .ok bound)
    (hBudget : checkBudget label bound spec = .ok ())
    (hDecl : lu.findIRDecl fn = some (.fdecl name params ty body info))
    (hPath : ExecPathCost lu name .nil body mPath) :
    checkBudget label mPath spec = .ok () :=
  checkBudget_mono
    (extractTransitiveOpMetrics_sound lu fnFuel fn bound name params ty body info mPath
      hOk hDecl hPath)
    hBudget

private def irDeclOwnerModule? (env : Environment) (fn : Name) : Option Name :=
  match env.constants.map₁.findConstModIdxCached? fn <|>
      env.toKernelEnv.importedExtraConsts.findExtraModIdxCached? fn with
  | none => none
  | some idx => env.header.moduleNames[idx]?

private def isKernelFlatCtor (hasCSimp : Name → Bool) (env : Environment) (n : Name) : Bool :=
  match n with
  | .str parent "_flat_ctor" =>
    !isForbiddenEliminatorOwnerWith hasCSimp env (nameParent parent) &&
    match env.find? parent with
    | some (.ctorInfo _) => true
    | _ => false
  | _ => false

@[expose] public def isEnvRegisteredMatcher (env : Environment) (n : Name) : Bool :=
  (match env.getModuleIdxFor? n with
   | some modIdx =>
     (Lean.Meta.Match.Extension.extension.getModuleEntries env modIdx).any
       (fun e => AcornArtifacts.nameEq e.name n)
   | none => false) ||
  ((Lean.Meta.Match.Extension.extension.getState env).map.find? n).isSome

@[expose] public def isKernelMatchSplitter (hasCSimp : Name → Bool) (env : Environment)
    (n : Name) : Bool :=
  !isForbiddenCostedOpLinearName n &&
  (isEnvRegisteredMatcher env n ||
    (Lean.isSparseCasesOn env n &&
      match Lean.Meta.getSparseCasesOnInfoCore env n with
      | some info => !isForbiddenEliminatorOwnerWith hasCSimp env info.indName
      | none =>
        !isForbiddenEliminatorOwnerWith hasCSimp env (nameParent n) &&
        !isForbiddenEliminatorOwnerWith hasCSimp env (nameParent (nameParent n))) ||
    (Lean.Meta.isMatcherLikeCore env n &&
      !isForbiddenEliminatorOwnerWith hasCSimp env (nameParent n)))

@[expose] public def isEnvPropOrSortTypeAux (env : Environment) : Nat → Lean.Expr → Bool
  | 0, _ => false
  | fuel + 1, e =>
    match stripMData e with
    | .sort _ => true
    | .forallE _ _ body _ => isEnvPropOrSortTypeAux env fuel body
    | .letE _ _ _ body _ => isEnvPropOrSortTypeAux env fuel body
    | core =>
      let (head, _) := appHeadAndArgs core
      match stripMData head with
      | .const c _ =>
        if AcornArtifacts.nameEq c `Eq || AcornArtifacts.nameEq c `HEq ||
            AcornArtifacts.nameEq c `And || AcornArtifacts.nameEq c `Or ||
            AcornArtifacts.nameEq c `Not || AcornArtifacts.nameEq c `Ne ||
            AcornArtifacts.nameEq c `True || AcornArtifacts.nameEq c `False ||
            AcornArtifacts.nameEq c `Exists || AcornArtifacts.nameEq c `Iff then
          true
        else
          match env.find? c with
          | some info =>
            match stripMData (forallReturnType info.type) with
            | .sort l => levelIsZero l
            | _ => false
          | none => false
      | _ => false

@[expose] public def isErasedTypeOrPropDef (env : Environment) (n : Name) : Bool :=
  match env.find? n with
  | some (.defnInfo di) =>
    match stripMData (forallReturnType di.type) with
    | .sort _ => true
    | _ => false
  | some (.opaqueInfo oi) =>
    match stripMData (forallReturnType oi.type) with
    | .sort _ => true
    | _ => false
  | _ => false

@[expose] public def isEnvErasedTypeOrPropDecl (env : Environment) (n : Name) : Bool :=
  match env.find? n with
  | some (.defnInfo di) => isEnvPropOrSortTypeAux env 16 di.type
  | some (.opaqueInfo oi) => isEnvPropOrSortTypeAux env 16 oi.type
  | _ => false

@[expose] public def isEnvErasedTheoremAux (hasCSimp : Name → Bool) (env : Environment)
    (n : Name) : Bool :=
  !hasCustomCompilerLoweringNormalized hasCSimp env n &&
  isEnvErasedTypeOrPropDecl env n &&
  match n with
  | .str parent seg =>
    isKernelAuxSuffix seg &&
      (match env.find? parent with
       | some (.thmInfo _) => true
       | _ => false)
  | _ => false

@[expose] public def isEnvParentKernelAux (hasCSimp : Name → Bool) (env : Environment)
    (n : Name) : Bool :=
  !hasCustomCompilerLoweringNormalized hasCSimp env n &&
  match n with
  | .str parent seg =>
    isKernelAuxSuffix seg &&
    !hasCustomCompilerLoweringNormalized hasCSimp env parent &&
      ((match Lean.IR.findEnvDecl env parent with
        | some (.fdecl ..) => true
        | _ => false) ||
       (match Lean.IR.findEnvDecl env (.str parent "_redArg") with
        | some (.fdecl ..) => true
        | _ => false))
  | _ => false

@[expose] public def buildModDeclOwnerMapList (modLoaded : Name → Bool)
    (entries : List (Name × Array Decl)) : Std.TreeMap Name Name nameCmp :=
  entries.foldl (init := {}) fun acc (mod, decls) =>
    if modLoaded mod then
      decls.foldl (init := acc) fun acc' decl =>
        acc'.insert (irDeclName decl) mod
    else
      acc

@[expose] public def buildModDeclOwnerMap (modLoaded : Name → Bool)
    (modDeclsMap : NameMap (Array Decl)) : Std.TreeMap Name Name nameCmp :=
  modDeclsMap.foldl (init := {}) fun acc mod decls =>
    if modLoaded mod then
      decls.foldl (init := acc) fun acc' decl =>
        acc'.insert (irDeclName decl) mod
    else
      acc

private def isSafeEnvTagOp (hasCSimp : Name → Bool) (env : Environment) (fn : Name) : Bool :=
  isEnvTagOp env fn &&
  !isForbiddenEliminatorOwnerWith hasCSimp env (nameParent fn) &&
  !hasCustomCompilerLoweringWith hasCSimp env fn

public def buildEnvCostedIRLookup (env : Environment) (admittedSet : NameSet)
    (cIndexes : NameMap CFunctionIndex)
    (staticConstsMap : NameMap (Std.TreeMap String StaticConstCounts compare))
    (modDeclsMap : NameMap (Array Decl)) : CostedIRLookup :=
  let modLoaded (mod : Name) : Bool := (env.getModuleIdx? mod).isSome
  let declOwnerMap := buildModDeclOwnerMap modLoaded modDeclsMap
  let ownerOf (fn : Name) : Option Name :=
    declOwnerMap.get? fn <|> irDeclOwnerModule? env fn
  let importedCSimp := collectImportedCSimpTargets env
  let hasCSimp := hasCSimpReplacementWith importedCSimp env
  {
    findIRDecl := fun fn => Lean.IR.findEnvDecl env fn
    isIntraClosure := fun fn =>
      match ownerOf fn with
      | some mod => admittedSet.contains mod
      | none => false
    isAllowedExternalIR := isAllowedO1ExternalIRCore
    isInlineCompiledPrimitive := fun fn =>
      !hasCustomCompilerLoweringNormalized hasCSimp env fn &&
      ((!isForbiddenEliminatorOwnerWith hasCSimp env (nameParent fn) &&
          env.isProjectionFn fn) ||
        isKernelFlatCtor hasCSimp env fn ||
        isKernelMatchSplitter hasCSimp env fn ||
        isErasedTypeOrPropDef env fn ||
        isSafeEnvTagOp hasCSimp env fn)
    isErasedTheoremAux := fun fn => isEnvErasedTheoremAux hasCSimp env fn
    isParentKernelAux := fun fn => isEnvParentKernelAux hasCSimp env fn
    hasForbiddenCustomLowering := fun fn => hasForbiddenCustomLoweringNormalized hasCSimp env fn
    verifiedCtorIdxImpl? := fun fn => verifiedCtorIdxImplNormalized? hasCSimp env fn
    verifiedCtorIdxImplExact? := fun fn => verifiedCompilerCtorIdxImpl? hasCSimp env fn
    isCostedCombinator := fun fn =>
      let base := stripNonKernelCompilerSuffixes (fun n => (env.find? n).isSome) fn
      !isCostedValName base && !isCostedMkName base &&
      !isCostedInstPureName base && !isCostedElimName base &&
      match ownerOf fn with
      | some mod => AcornArtifacts.nameEq mod `AcornContracts.Cost
      | none => false
    declOwnerMod? := ownerOf
    isKernelConst := fun fn => (env.find? fn).isSome
    moduleDecls := fun mod => if modLoaded mod then modDeclsMap.find? mod else none
    verifyDeclC := fun name decl => do
      let some mod := ownerOf name
        | throw (formatName name ++ ": missing IR owner module in CostedWith correspondence")
      let some modIdx := env.getModuleIdx? mod
        | throw (formatName mod ++ ": missing module index for " ++ formatName name)
      let some cIndex := cIndexes.find? mod
        | throw (formatName mod ++ ": missing C function index for " ++ formatName name)
      let some staticConsts := staticConstsMap.find? mod
        | throw (formatName mod ++ ": missing C static-constant index for " ++ formatName name)
      let cSym ← cDefinitionSymbol env modIdx decl
      let cSym := if AcornArtifacts.nameEq decl.name `main && !decl.params.isEmpty then "_lean_main"
        else cSym
      let stem := Lean.getSymbolStem env name
      verifyIRDeclAgainstC cSym stem decl cIndex staticConsts
  }

public theorem buildEnvCostedIRLookup_isAllowedExternalIR_eq
    (env : Environment) (admittedSet : NameSet)
    (cIndexes : NameMap CFunctionIndex)
    (staticConstsMap : NameMap (Std.TreeMap String StaticConstCounts compare))
    (modDeclsMap : NameMap (Array Decl)) :
    (buildEnvCostedIRLookup env admittedSet cIndexes staticConstsMap modDeclsMap).isAllowedExternalIR =
      isAllowedO1ExternalIRCore := by
  unfold buildEnvCostedIRLookup
  rfl

private theorem insertDecls_owner_sound (modLoaded : Name → Bool)
    (allEntries : List (Name × Array Decl)) (mod : Name) (decls : Array Decl)
    (hMod : modLoaded mod = true) (hModMem : (mod, decls) ∈ allEntries) :
    ∀ (ds : List Decl) (acc : Std.TreeMap Name Name nameCmp),
    (∀ d ∈ ds, d ∈ decls.toList) →
    (∀ fn m, acc.get? fn = some m →
      modLoaded m = true ∧
        ∃ ds', (m, ds') ∈ allEntries ∧ ∃ d ∈ ds'.toList, irDeclName d = fn) →
    ∀ fn m, (ds.foldl (fun acc' decl => acc'.insert (irDeclName decl) mod) acc).get? fn = some m →
      modLoaded m = true ∧
        ∃ ds', (m, ds') ∈ allEntries ∧ ∃ d ∈ ds'.toList, irDeclName d = fn
  | [], acc, _, hAcc, fn, m, hGet => hAcc fn m hGet
  | d :: ds, acc, hSub, hAcc, fn, m, hGet => by
    simp only [List.foldl_cons] at hGet
    apply insertDecls_owner_sound modLoaded allEntries mod decls hMod hModMem ds
      (acc.insert (irDeclName d) mod) (fun x hx => hSub x (List.mem_cons_of_mem d hx)) _ fn m hGet
    intro fn' m' hIns
    change (acc.insert (irDeclName d) mod)[fn']? = some m' at hIns
    rw [Std.TreeMap.getElem?_insert] at hIns
    split at hIns
    · next hCmp =>
      cases hIns
      have hFnEq : irDeclName d = fn' := Std.LawfulEqCmp.eq_of_compare hCmp
      exact ⟨hMod, decls, hModMem, d, hSub d (List.mem_cons_self), hFnEq⟩
    · exact hAcc fn' m' hIns

private theorem buildModDeclOwnerMapList_foldl_owner_sound (modLoaded : Name → Bool)
    (allEntries : List (Name × Array Decl)) :
    ∀ (entries : List (Name × Array Decl)) (acc : Std.TreeMap Name Name nameCmp),
    (∀ p ∈ entries, p ∈ allEntries) →
    (∀ fn m, acc.get? fn = some m →
      modLoaded m = true ∧
        ∃ ds', (m, ds') ∈ allEntries ∧ ∃ d ∈ ds'.toList, irDeclName d = fn) →
    ∀ fn m,
      (entries.foldl (fun acc (mod, decls) =>
        if modLoaded mod then
          decls.foldl (init := acc) fun acc' decl => acc'.insert (irDeclName decl) mod
        else acc) acc).get? fn = some m →
      modLoaded m = true ∧
        ∃ ds', (m, ds') ∈ allEntries ∧ ∃ d ∈ ds'.toList, irDeclName d = fn
  | [], acc, _, hAcc, fn, m, hGet => hAcc fn m hGet
  | (mod, decls) :: rest, acc, hSub, hAcc, fn, m, hGet => by
    simp only [List.foldl_cons] at hGet
    have hRestSub : ∀ p ∈ rest, p ∈ allEntries := fun p hp =>
      hSub p (List.mem_cons_of_mem (mod, decls) hp)
    cases hLoaded : modLoaded mod with
    | false =>
      simp only [hLoaded, Bool.false_eq_true, ↓reduceIte] at hGet
      exact buildModDeclOwnerMapList_foldl_owner_sound modLoaded allEntries rest acc
        hRestSub hAcc fn m hGet
    | true =>
      simp only [hLoaded, ↓reduceIte] at hGet
      apply buildModDeclOwnerMapList_foldl_owner_sound modLoaded allEntries rest _
        hRestSub _ fn m hGet
      intro fn' m' hIns
      rw [← Array.foldl_toList] at hIns
      exact insertDecls_owner_sound modLoaded allEntries mod decls hLoaded
        (hSub (mod, decls) (List.mem_cons_self)) decls.toList acc (fun _ hx => hx) hAcc fn' m' hIns

public theorem buildModDeclOwnerMap_eq_list (modLoaded : Name → Bool)
    (modDeclsMap : NameMap (Array Decl)) :
    buildModDeclOwnerMap modLoaded modDeclsMap =
      buildModDeclOwnerMapList modLoaded modDeclsMap.toList := by
  unfold buildModDeclOwnerMap buildModDeclOwnerMapList
  exact Std.TreeMap.foldl_eq_foldl_toList

public theorem buildModDeclOwnerMap_mem_loaded_decl (modLoaded : Name → Bool)
    (modDeclsMap : NameMap (Array Decl)) (fn mod : Name)
    (hFound : (buildModDeclOwnerMap modLoaded modDeclsMap).get? fn = some mod) :
    modLoaded mod = true ∧
      ∃ decls, (mod, decls) ∈ modDeclsMap.toList ∧
        ∃ d ∈ decls.toList, irDeclName d = fn := by
  rw [buildModDeclOwnerMap_eq_list] at hFound
  unfold buildModDeclOwnerMapList at hFound
  apply buildModDeclOwnerMapList_foldl_owner_sound modLoaded modDeclsMap.toList
    modDeclsMap.toList {} (fun _ hp => hp) _ fn mod hFound
  intro fn' m' hEmpty
  have hNone : ({} : Std.TreeMap Name Name nameCmp)[fn']? = none := Std.TreeMap.getElem?_emptyc
  change ({} : Std.TreeMap Name Name nameCmp)[fn']? = some m' at hEmpty
  rw [hNone] at hEmpty
  cases hEmpty

public theorem buildModDeclOwnerMap_only_loaded (modLoaded : Name → Bool)
    (modDeclsMap : NameMap (Array Decl)) (fn mod : Name)
    (hFound : (buildModDeclOwnerMap modLoaded modDeclsMap).get? fn = some mod) :
    modLoaded mod = true :=
  (buildModDeclOwnerMap_mem_loaded_decl modLoaded modDeclsMap fn mod hFound).1

private theorem buildModDeclOwnerMapList_foldl_filter (modLoaded : Name → Bool) :
    ∀ (entries : List (Name × Array Decl)) (acc : Std.TreeMap Name Name nameCmp),
    entries.foldl (fun acc (mod, decls) =>
      if modLoaded mod then
        decls.foldl (init := acc) fun acc' decl => acc'.insert (irDeclName decl) mod
      else acc) acc =
    (entries.filter fun p => modLoaded p.1).foldl (fun acc (mod, decls) =>
      if modLoaded mod then
        decls.foldl (init := acc) fun acc' decl => acc'.insert (irDeclName decl) mod
      else acc) acc
  | [], _ => rfl
  | (mod, decls) :: rest, acc => by
    simp only [List.foldl_cons, List.filter_cons]
    cases hLoaded : modLoaded mod with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact buildModDeclOwnerMapList_foldl_filter modLoaded rest acc
    | true =>
      simp only [↓reduceIte, List.foldl_cons]
      simp only [hLoaded, ↓reduceIte]
      exact buildModDeclOwnerMapList_foldl_filter modLoaded rest _

public theorem buildModDeclOwnerMap_eq_of_loaded_toList_eq (modLoaded : Name → Bool)
    (modDeclsMap₁ modDeclsMap₂ : NameMap (Array Decl))
    (hEq : modDeclsMap₁.toList.filter (fun p => modLoaded p.1) =
      modDeclsMap₂.toList.filter (fun p => modLoaded p.1)) :
    buildModDeclOwnerMap modLoaded modDeclsMap₁ =
      buildModDeclOwnerMap modLoaded modDeclsMap₂ := by
  rw [buildModDeclOwnerMap_eq_list, buildModDeclOwnerMap_eq_list]
  unfold buildModDeclOwnerMapList
  rw [buildModDeclOwnerMapList_foldl_filter, hEq, ← buildModDeclOwnerMapList_foldl_filter]

public theorem buildModDeclOwnerMap_empty_of_all_unloaded (modLoaded : Name → Bool)
    (modDeclsMap : NameMap (Array Decl))
    (hAllUnloaded : ∀ p ∈ modDeclsMap.toList, modLoaded p.1 = false) :
    buildModDeclOwnerMap modLoaded modDeclsMap = {} := by
  have hFilter : modDeclsMap.toList.filter (fun p => modLoaded p.1) = [] := by
    rw [List.filter_eq_nil_iff]
    intro p hMem
    simp [hAllUnloaded p hMem]
  rw [buildModDeclOwnerMap_eq_list]
  unfold buildModDeclOwnerMapList
  rw [buildModDeclOwnerMapList_foldl_filter, hFilter]
  rfl

public theorem buildEnvCostedIRLookup_unloaded_modDecls_noninterference
    (env : Environment) (admittedSet : NameSet)
    (cIndexes : NameMap CFunctionIndex)
    (staticConstsMap : NameMap (Std.TreeMap String StaticConstCounts compare))
    (modDeclsMap₁ modDeclsMap₂ : NameMap (Array Decl))
    (hLoadedList :
      modDeclsMap₁.toList.filter (fun p => (env.getModuleIdx? p.1).isSome) =
      modDeclsMap₂.toList.filter (fun p => (env.getModuleIdx? p.1).isSome))
    (hLoadedFind : ∀ mod, (env.getModuleIdx? mod).isSome = true →
      modDeclsMap₁.find? mod = modDeclsMap₂.find? mod) :
    let lu₁ := buildEnvCostedIRLookup env admittedSet cIndexes staticConstsMap modDeclsMap₁
    let lu₂ := buildEnvCostedIRLookup env admittedSet cIndexes staticConstsMap modDeclsMap₂
    lu₁.isIntraClosure = lu₂.isIntraClosure ∧
    lu₁.verifyDeclC = lu₂.verifyDeclC ∧
    lu₁.moduleDecls = lu₂.moduleDecls ∧
    lu₁.isCostedCombinator = lu₂.isCostedCombinator ∧
    lu₁.declOwnerMod? = lu₂.declOwnerMod? := by
  have hMapEq :
      buildModDeclOwnerMap (fun mod => (env.getModuleIdx? mod).isSome) modDeclsMap₁ =
      buildModDeclOwnerMap (fun mod => (env.getModuleIdx? mod).isSome) modDeclsMap₂ :=
    buildModDeclOwnerMap_eq_of_loaded_toList_eq _ modDeclsMap₁ modDeclsMap₂ hLoadedList
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · funext fn
    unfold buildEnvCostedIRLookup
    dsimp only
    rw [hMapEq]
  · funext name decl
    unfold buildEnvCostedIRLookup
    dsimp only
    rw [hMapEq]
  · funext mod
    unfold buildEnvCostedIRLookup
    dsimp only
    by_cases hMod : (env.getModuleIdx? mod).isSome = true
    · simp only [hMod, ↓reduceIte]
      exact hLoadedFind mod hMod
    · simp [hMod]
  · funext fn
    unfold buildEnvCostedIRLookup
    dsimp only
    rw [hMapEq]
  · funext fn
    unfold buildEnvCostedIRLookup
    dsimp only
    rw [hMapEq]

private theorem mem_compilerSuffixChainAux_self : ∀ (fuel : Nat) (n : Name),
    n ∈ compilerSuffixChainAux fuel n
  | 0, _ => by simp [compilerSuffixChainAux]
  | _ + 1, .anonymous => by simp [compilerSuffixChainAux]
  | _ + 1, .num _ _ => by simp [compilerSuffixChainAux]
  | _ + 1, .str p s => by
    unfold compilerSuffixChainAux
    split <;> simp

private theorem mem_irNameAttrCandidates_direct (fn x : Name)
    (h : x ∈ compilerSuffixChainAux 8 fn) : x ∈ irNameAttrCandidates fn := by
  unfold irNameAttrCandidates
  exact List.mem_append_left _ h

private theorem mem_irNameAttrCandidates_spec_lhs (fn lhs x : Name)
    (hLhs : specLhsRaw? fn = some lhs) (h : x ∈ compilerSuffixChainAux 8 lhs) :
    x ∈ irNameAttrCandidates fn := by
  unfold irNameAttrCandidates
  rw [hLhs]
  exact List.mem_append_right _ (List.mem_append_right _ h)

public theorem buildEnvCostedIRLookup_inlinePrim_rejects_imported_csimp
    (env : Environment) (admittedSet : NameSet)
    (cIndexes : NameMap CFunctionIndex)
    (staticConstsMap : NameMap (Std.TreeMap String StaticConstCounts compare))
    (modDeclsMap : NameMap (Array Decl))
    (fn : Name) (i : Nat)
    (e : ScopedEnvExtension.Entry Lean.Compiler.CSimp.Entry)
    (hLt : i < env.header.moduleData.size)
    (hMem : e ∈ (Lean.Compiler.CSimp.ext.ext.getModuleEntries env i).toList)
    (hFrom : csimpEntryFromDeclName e = fn) :
    (buildEnvCostedIRLookup env admittedSet cIndexes staticConstsMap modDeclsMap).isInlineCompiledPrimitive fn =
      false := by
  have hCSimp : hasCSimpReplacement env fn = true :=
    hasCSimpReplacement_of_imported_entry env fn i e hLt hMem hFrom
  have hWith : hasCSimpReplacementWith (collectImportedCSimpTargets env) env fn = true := by
    rw [hasCSimpReplacementWith_collect_eq]
    exact hCSimp
  have hMemCand : fn ∈ irNameAttrCandidates fn :=
    mem_irNameAttrCandidates_direct fn fn (mem_compilerSuffixChainAux_self 8 fn)
  have hAny : hasCustomCompilerLoweringNormalized
      (hasCSimpReplacementWith (collectImportedCSimpTargets env) env) env fn = true := by
    unfold hasCustomCompilerLoweringNormalized
    exact List.any_eq_true.mpr ⟨fn, hMemCand, by simp [hasCustomCompilerLoweringWith, hWith]⟩
  unfold buildEnvCostedIRLookup
  dsimp only
  simp [hAny]

public theorem buildEnvCostedIRLookup_inlinePrim_rejects_implementedBy
    (env : Environment) (admittedSet : NameSet)
    (cIndexes : NameMap CFunctionIndex)
    (staticConstsMap : NameMap (Std.TreeMap String StaticConstCounts compare))
    (modDeclsMap : NameMap (Array Decl)) (fn : Name)
    (hImpl : (Lean.Compiler.getImplementedBy? env fn).isSome = true) :
    (buildEnvCostedIRLookup env admittedSet cIndexes staticConstsMap modDeclsMap).isInlineCompiledPrimitive fn =
      false := by
  have hMemCand : fn ∈ irNameAttrCandidates fn :=
    mem_irNameAttrCandidates_direct fn fn (mem_compilerSuffixChainAux_self 8 fn)
  have hAny : hasCustomCompilerLoweringNormalized
      (hasCSimpReplacementWith (collectImportedCSimpTargets env) env) env fn = true := by
    unfold hasCustomCompilerLoweringNormalized
    exact List.any_eq_true.mpr ⟨fn, hMemCand, by simp [hasCustomCompilerLoweringWith, hImpl]⟩
  unfold buildEnvCostedIRLookup
  dsimp only
  simp [hAny]

public theorem buildEnvCostedIRLookup_erasedThmAux_rejects_custom_lowering
    (env : Environment) (admittedSet : NameSet)
    (cIndexes : NameMap CFunctionIndex)
    (staticConstsMap : NameMap (Std.TreeMap String StaticConstCounts compare))
    (modDeclsMap : NameMap (Array Decl)) (fn : Name)
    (hCust : hasCustomCompilerLowering env fn = true) :
    (buildEnvCostedIRLookup env admittedSet cIndexes staticConstsMap modDeclsMap).isErasedTheoremAux fn =
      false := by
  have hWith :
      hasCustomCompilerLoweringWith (hasCSimpReplacementWith (collectImportedCSimpTargets env) env) env fn =
        true := by
    rw [hasCustomCompilerLoweringWith_collect_eq]
    exact hCust
  have hMemCand : fn ∈ irNameAttrCandidates fn :=
    mem_irNameAttrCandidates_direct fn fn (mem_compilerSuffixChainAux_self 8 fn)
  have hAny : hasCustomCompilerLoweringNormalized
      (hasCSimpReplacementWith (collectImportedCSimpTargets env) env) env fn = true := by
    unfold hasCustomCompilerLoweringNormalized
    exact List.any_eq_true.mpr ⟨fn, hMemCand, hWith⟩
  unfold buildEnvCostedIRLookup
  dsimp only
  simp [isEnvErasedTheoremAux, hAny]

public theorem buildEnvCostedIRLookup_parentKernelAux_rejects_custom_lowering
    (env : Environment) (admittedSet : NameSet)
    (cIndexes : NameMap CFunctionIndex)
    (staticConstsMap : NameMap (Std.TreeMap String StaticConstCounts compare))
    (modDeclsMap : NameMap (Array Decl)) (fn : Name)
    (hCust : hasCustomCompilerLowering env fn = true) :
    (buildEnvCostedIRLookup env admittedSet cIndexes staticConstsMap modDeclsMap).isParentKernelAux fn =
      false := by
  have hWith :
      hasCustomCompilerLoweringWith (hasCSimpReplacementWith (collectImportedCSimpTargets env) env) env fn =
        true := by
    rw [hasCustomCompilerLoweringWith_collect_eq]
    exact hCust
  have hMemCand : fn ∈ irNameAttrCandidates fn :=
    mem_irNameAttrCandidates_direct fn fn (mem_compilerSuffixChainAux_self 8 fn)
  have hAny : hasCustomCompilerLoweringNormalized
      (hasCSimpReplacementWith (collectImportedCSimpTargets env) env) env fn = true := by
    unfold hasCustomCompilerLoweringNormalized
    exact List.any_eq_true.mpr ⟨fn, hMemCand, hWith⟩
  unfold buildEnvCostedIRLookup
  dsimp only
  simp [isEnvParentKernelAux, hAny]

public theorem buildEnvCostedIRLookup_forbiddenLowering_of_imported_csimp
    (env : Environment) (admittedSet : NameSet)
    (cIndexes : NameMap CFunctionIndex)
    (staticConstsMap : NameMap (Std.TreeMap String StaticConstCounts compare))
    (modDeclsMap : NameMap (Array Decl))
    (fn : Name) (i : Nat)
    (e : ScopedEnvExtension.Entry Lean.Compiler.CSimp.Entry)
    (hLt : i < env.header.moduleData.size)
    (hMem : e ∈ (Lean.Compiler.CSimp.ext.ext.getModuleEntries env i).toList)
    (hFrom : csimpEntryFromDeclName e = fn) :
    (buildEnvCostedIRLookup env admittedSet cIndexes staticConstsMap modDeclsMap).hasForbiddenCustomLowering fn =
      true := by
  have hCSimp : hasCSimpReplacement env fn = true :=
    hasCSimpReplacement_of_imported_entry env fn i e hLt hMem hFrom
  have hWith : hasCSimpReplacementWith (collectImportedCSimpTargets env) env fn = true := by
    rw [hasCSimpReplacementWith_collect_eq]
    exact hCSimp
  have hMemCand : fn ∈ irNameAttrCandidates fn :=
    mem_irNameAttrCandidates_direct fn fn (mem_compilerSuffixChainAux_self 8 fn)
  unfold buildEnvCostedIRLookup
  dsimp only
  unfold hasForbiddenCustomLoweringNormalized
  exact List.any_eq_true.mpr
    ⟨fn, hMemCand, hasForbiddenIntraClosureLoweringWith_of_csimp _ env fn hWith⟩

private theorem stripCompilerSuffixesAux_mem_chain : ∀ (fuel : Nat) (n : Name),
    stripCompilerSuffixesAux fuel n ∈ compilerSuffixChainAux fuel n
  | 0, _ => by simp [stripCompilerSuffixesAux, compilerSuffixChainAux]
  | _ + 1, .anonymous => by simp [stripCompilerSuffixesAux, compilerSuffixChainAux]
  | _ + 1, .num _ _ => by simp [stripCompilerSuffixesAux, compilerSuffixChainAux]
  | k + 1, .str p s => by
    unfold stripCompilerSuffixesAux compilerSuffixChainAux
    split
    · exact List.mem_cons_of_mem _ (stripCompilerSuffixesAux_mem_chain k p)
    · simp

private theorem hasForbiddenIntraClosureLoweringWith_collect_eq (env : Environment) (c : Name) :
    hasForbiddenIntraClosureLoweringWith
      (hasCSimpReplacementWith (collectImportedCSimpTargets env) env) env c =
      hasForbiddenIntraClosureLoweringWith (hasCSimpReplacement env) env c := by
  have hFun : hasCSimpReplacementWith (collectImportedCSimpTargets env) env =
      hasCSimpReplacement env := funext (hasCSimpReplacementWith_collect_eq env)
  rw [hFun]

private theorem verifiedCompilerCtorIdxImpl_collect_eq (env : Environment) (c : Name) :
    verifiedCompilerCtorIdxImpl?
      (hasCSimpReplacementWith (collectImportedCSimpTargets env) env) env c =
      verifiedCompilerCtorIdxImpl? (hasCSimpReplacement env) env c := by
  have hFun : hasCSimpReplacementWith (collectImportedCSimpTargets env) env =
      hasCSimpReplacement env := funext (hasCSimpReplacementWith_collect_eq env)
  rw [hFun]

private theorem findSome?_isSome_of_mem {α β : Type} (f : α → Option β) :
    ∀ (xs : List α) (x : α) (y : β), x ∈ xs → f x = some y → (xs.findSome? f).isSome = true
  | [], _, _, hMem, _ => by cases hMem
  | a :: rest, x, y, hMem, hFx => by
    unfold List.findSome?
    cases hFa : f a with
    | some _ => rfl
    | none =>
      cases hMem with
      | head => rw [hFx] at hFa; cases hFa
      | tail _ hTail => exact findSome?_isSome_of_mem f rest x y hTail hFx

public theorem buildEnvCostedIRLookup_forbiddenLowering_of_compiler_suffix
    (env : Environment) (admittedSet : NameSet)
    (cIndexes : NameMap CFunctionIndex)
    (staticConstsMap : NameMap (Std.TreeMap String StaticConstCounts compare))
    (modDeclsMap : NameMap (Array Decl))
    (fn : Name) (seg : String)
    (hSfx : isCompilerSuffixSeg seg = true)
    (hForb : hasForbiddenIntraClosureLoweringWith (hasCSimpReplacement env) env fn = true) :
    (buildEnvCostedIRLookup env admittedSet cIndexes staticConstsMap modDeclsMap).hasForbiddenCustomLowering
      (.str fn seg) = true := by
  have hInChain : fn ∈ compilerSuffixChainAux 8 (.str fn seg) := by
    unfold compilerSuffixChainAux
    simp only [hSfx, ↓reduceIte]
    exact List.mem_cons_of_mem _ (mem_compilerSuffixChainAux_self 7 fn)
  have hMemCand : fn ∈ irNameAttrCandidates (.str fn seg) :=
    mem_irNameAttrCandidates_direct (.str fn seg) fn hInChain
  unfold buildEnvCostedIRLookup
  dsimp only
  unfold hasForbiddenCustomLoweringNormalized
  refine List.any_eq_true.mpr ⟨fn, hMemCand, ?_⟩
  rw [hasForbiddenIntraClosureLoweringWith_collect_eq]
  exact hForb

public theorem buildEnvCostedIRLookup_forbiddenLowering_of_stripped_variant
    (env : Environment) (admittedSet : NameSet)
    (cIndexes : NameMap CFunctionIndex)
    (staticConstsMap : NameMap (Std.TreeMap String StaticConstCounts compare))
    (modDeclsMap : NameMap (Array Decl))
    (fn variant : Name)
    (hStrip : stripCompilerSuffixesAux 8 variant = fn)
    (hForb : hasForbiddenIntraClosureLoweringWith (hasCSimpReplacement env) env fn = true) :
    (buildEnvCostedIRLookup env admittedSet cIndexes staticConstsMap modDeclsMap).hasForbiddenCustomLowering
      variant = true := by
  have hInChain : fn ∈ compilerSuffixChainAux 8 variant := by
    rw [← hStrip]
    exact stripCompilerSuffixesAux_mem_chain 8 variant
  have hMemCand : fn ∈ irNameAttrCandidates variant :=
    mem_irNameAttrCandidates_direct variant fn hInChain
  unfold buildEnvCostedIRLookup
  dsimp only
  unfold hasForbiddenCustomLoweringNormalized
  refine List.any_eq_true.mpr ⟨fn, hMemCand, ?_⟩
  rw [hasForbiddenIntraClosureLoweringWith_collect_eq]
  exact hForb

public theorem buildEnvCostedIRLookup_forbiddenLowering_of_spec_lhs
    (env : Environment) (admittedSet : NameSet)
    (cIndexes : NameMap CFunctionIndex)
    (staticConstsMap : NameMap (Std.TreeMap String StaticConstCounts compare))
    (modDeclsMap : NameMap (Array Decl))
    (fn lhs variant : Name)
    (hLhs : specLhsRaw? variant = some lhs)
    (hStrip : stripCompilerSuffixesAux 8 lhs = fn)
    (hForb : hasForbiddenIntraClosureLoweringWith (hasCSimpReplacement env) env fn = true) :
    (buildEnvCostedIRLookup env admittedSet cIndexes staticConstsMap modDeclsMap).hasForbiddenCustomLowering
      variant = true := by
  have hInLhs : fn ∈ compilerSuffixChainAux 8 lhs := by
    rw [← hStrip]
    exact stripCompilerSuffixesAux_mem_chain 8 lhs
  have hMemCand : fn ∈ irNameAttrCandidates variant :=
    mem_irNameAttrCandidates_spec_lhs variant lhs fn hLhs hInLhs
  unfold buildEnvCostedIRLookup
  dsimp only
  unfold hasForbiddenCustomLoweringNormalized
  refine List.any_eq_true.mpr ⟨fn, hMemCand, ?_⟩
  rw [hasForbiddenIntraClosureLoweringWith_collect_eq]
  exact hForb

public theorem buildEnvCostedIRLookup_verifiedCtorIdxImpl_of_compiler_suffix
    (env : Environment) (admittedSet : NameSet)
    (cIndexes : NameMap CFunctionIndex)
    (staticConstsMap : NameMap (Std.TreeMap String StaticConstCounts compare))
    (modDeclsMap : NameMap (Array Decl))
    (fn impl : Name) (seg : String)
    (hSfx : isCompilerSuffixSeg seg = true)
    (hImpl : verifiedCompilerCtorIdxImpl? (hasCSimpReplacement env) env fn = some impl) :
    ((buildEnvCostedIRLookup env admittedSet cIndexes staticConstsMap modDeclsMap).verifiedCtorIdxImpl?
      (.str fn seg)).isSome = true := by
  have hInChain : fn ∈ compilerSuffixChainAux 8 (.str fn seg) := by
    unfold compilerSuffixChainAux
    simp only [hSfx, ↓reduceIte]
    exact List.mem_cons_of_mem _ (mem_compilerSuffixChainAux_self 7 fn)
  have hMemCand : fn ∈ irNameAttrCandidates (.str fn seg) :=
    mem_irNameAttrCandidates_direct (.str fn seg) fn hInChain
  unfold buildEnvCostedIRLookup
  dsimp only
  unfold verifiedCtorIdxImplNormalized?
  refine findSome?_isSome_of_mem _ (irNameAttrCandidates (.str fn seg)) fn impl hMemCand ?_
  rw [verifiedCompilerCtorIdxImpl_collect_eq]
  exact hImpl

public theorem buildEnvCostedIRLookup_verifiedCtorIdxImpl_of_spec_lhs
    (env : Environment) (admittedSet : NameSet)
    (cIndexes : NameMap CFunctionIndex)
    (staticConstsMap : NameMap (Std.TreeMap String StaticConstCounts compare))
    (modDeclsMap : NameMap (Array Decl))
    (fn lhs impl variant : Name)
    (hLhs : specLhsRaw? variant = some lhs)
    (hStrip : stripCompilerSuffixesAux 8 lhs = fn)
    (hImpl : verifiedCompilerCtorIdxImpl? (hasCSimpReplacement env) env fn = some impl) :
    ((buildEnvCostedIRLookup env admittedSet cIndexes staticConstsMap modDeclsMap).verifiedCtorIdxImpl?
      variant).isSome = true := by
  have hInLhs : fn ∈ compilerSuffixChainAux 8 lhs := by
    rw [← hStrip]
    exact stripCompilerSuffixesAux_mem_chain 8 lhs
  have hMemCand : fn ∈ irNameAttrCandidates variant :=
    mem_irNameAttrCandidates_spec_lhs variant lhs fn hLhs hInLhs
  unfold buildEnvCostedIRLookup
  dsimp only
  unfold verifiedCtorIdxImplNormalized?
  refine findSome?_isSome_of_mem _ (irNameAttrCandidates variant) fn impl hMemCand ?_
  rw [verifiedCompilerCtorIdxImpl_collect_eq]
  exact hImpl

private theorem nameSegs_nameOfSegsAux : ∀ (acc : Name) (segs : List NameSeg),
    nameSegs (nameOfSegsAux acc segs) = nameSegs acc ++ segs
  | _, [] => by simp [nameOfSegsAux]
  | acc, .str s :: rest => by
    simp only [nameOfSegsAux, nameSegs_nameOfSegsAux, nameSegs, List.append_assoc,
      List.singleton_append]
  | acc, .num n :: rest => by
    simp only [nameOfSegsAux, nameSegs_nameOfSegsAux, nameSegs, List.append_assoc,
      List.singleton_append]

private theorem nameSegs_nameOfSegs (segs : List NameSeg) :
    nameSegs (nameOfSegs segs) = segs := by
  unfold nameOfSegs
  rw [nameSegs_nameOfSegsAux]
  rfl

private theorem nameOfSegsAux_append (acc : Name) : ∀ (xs ys : List NameSeg),
    nameOfSegsAux acc (xs ++ ys) = nameOfSegsAux (nameOfSegsAux acc xs) ys
  | [], _ => rfl
  | .str s :: rest, ys => by
    simp only [List.cons_append, nameOfSegsAux]
    exact nameOfSegsAux_append (.str acc s) rest ys
  | .num n :: rest, ys => by
    simp only [List.cons_append, nameOfSegsAux]
    exact nameOfSegsAux_append (.num acc n) rest ys

private theorem nameOfSegs_nameSegs : ∀ n : Name, nameOfSegs (nameSegs n) = n
  | .anonymous => rfl
  | .str p s => by
    unfold nameSegs nameOfSegs
    rw [nameOfSegsAux_append]
    change nameOfSegsAux (nameOfSegs (nameSegs p)) [.str s] = .str p s
    rw [nameOfSegs_nameSegs p]
    rfl
  | .num p k => by
    unfold nameSegs nameOfSegs
    rw [nameOfSegsAux_append]
    change nameOfSegsAux (nameOfSegs (nameSegs p)) [.num k] = .num p k
    rw [nameOfSegs_nameSegs p]
    rfl

private theorem name_eq_of_nameSegs_eq {a b : Name} (h : nameSegs a = nameSegs b) : a = b := by
  rw [← nameOfSegs_nameSegs a, ← nameOfSegs_nameSegs b, h]

private theorem hasSpecSeg_append : ∀ (xs ys : List NameSeg),
    hasSpecSeg (xs ++ ys) = (hasSpecSeg xs || hasSpecSeg ys)
  | [], _ => rfl
  | .str s :: rest, ys => by
    simp only [List.cons_append, hasSpecSeg, hasSpecSeg_append rest ys, Bool.or_assoc]
  | .num _ :: rest, ys => by
    simp only [List.cons_append, hasSpecSeg, hasSpecSeg_append rest ys]

private theorem hasSpecGrammarMarkerSeg_append : ∀ (xs ys : List NameSeg),
    hasSpecGrammarMarkerSeg (xs ++ ys) =
      (hasSpecGrammarMarkerSeg xs || hasSpecGrammarMarkerSeg ys)
  | [], _ => rfl
  | .str s :: rest, ys => by
    simp only [List.cons_append, hasSpecGrammarMarkerSeg,
      hasSpecGrammarMarkerSeg_append rest ys, Bool.or_assoc]
  | .num _ :: rest, ys => by
    simp only [List.cons_append, hasSpecGrammarMarkerSeg,
      hasSpecGrammarMarkerSeg_append rest ys]

private theorem hasSpecGrammarMarkerSeg_reverse : ∀ (xs : List NameSeg),
    hasSpecGrammarMarkerSeg xs.reverse = hasSpecGrammarMarkerSeg xs
  | [] => rfl
  | .str s :: rest => by
    simp only [List.reverse_cons, hasSpecGrammarMarkerSeg_append,
      hasSpecGrammarMarkerSeg_reverse rest, hasSpecGrammarMarkerSeg, Bool.or_false]
    cases s == "_at_" <;> cases isSpecSeg s <;> simp
  | .num n :: rest => by
    simp only [List.reverse_cons, hasSpecGrammarMarkerSeg_append,
      hasSpecGrammarMarkerSeg_reverse rest, hasSpecGrammarMarkerSeg, Bool.or_false]

private theorem hasSpecSeg_stripNonKernelCompilerSuffixes (k : Name → Bool) :
    ∀ (n : Name), hasSpecSeg (nameSegs n) = false →
      hasSpecSeg (nameSegs (stripNonKernelCompilerSuffixes k n)) = false
  | .anonymous, h => h
  | .num _ _, h => h
  | .str p s, h => by
    unfold stripNonKernelCompilerSuffixes
    split
    · have hp : hasSpecSeg (nameSegs p) = false := by
        simp only [nameSegs, hasSpecSeg_append, hasSpecSeg, Bool.or_false,
          Bool.or_eq_false_iff] at h
        exact h.1
      exact hasSpecSeg_stripNonKernelCompilerSuffixes k p hp
    · exact h

private theorem hasSpecGrammarMarkerSeg_stripNonKernelCompilerSuffixes (k : Name → Bool) :
    ∀ (n : Name), hasSpecGrammarMarkerSeg (nameSegs n) = false →
      hasSpecGrammarMarkerSeg (nameSegs (stripNonKernelCompilerSuffixes k n)) = false
  | .anonymous, h => h
  | .num _ _, h => h
  | .str p s, h => by
    unfold stripNonKernelCompilerSuffixes
    split
    · have hp : hasSpecGrammarMarkerSeg (nameSegs p) = false := by
        simp only [nameSegs, hasSpecGrammarMarkerSeg_append, hasSpecGrammarMarkerSeg,
          Bool.or_false, Bool.or_eq_false_iff] at h
        exact h.1
      exact hasSpecGrammarMarkerSeg_stripNonKernelCompilerSuffixes k p hp
    · exact h

private theorem splitOuterSpec?_none_of_no_specSeg (n : Name)
    (hNoSpec : hasSpecSeg (nameSegs n) = false) : splitOuterSpec? n = none := by
  cases n with
  | anonymous => rfl
  | num _ _ => rfl
  | str p s =>
    have hs : isSpecSeg s = false := by
      simp only [nameSegs, hasSpecSeg_append, hasSpecSeg, Bool.or_false,
        Bool.or_eq_false_iff] at hNoSpec
      exact hNoSpec.2
    simp [splitOuterSpec?, hs]

private theorem splitOuterSpec?_none_of_no_marker (n : Name)
    (hPlain : hasSpecGrammarMarkerSeg (nameSegs n) = false) : splitOuterSpec? n = none := by
  cases n with
  | anonymous => rfl
  | num _ _ => rfl
  | str p s =>
    have hs : isSpecSeg s = false := by
      simp only [nameSegs, hasSpecGrammarMarkerSeg_append, hasSpecGrammarMarkerSeg,
        Bool.or_false, Bool.or_eq_false_iff] at hPlain
      exact hPlain.2.2
    simp [splitOuterSpec?, hs]

private theorem isValidSpecTreeAux_of_plain (k : Name → Bool) (fuel : Nat) (n : Name)
    (hPlain : hasSpecGrammarMarkerSeg (nameSegs n) = false) :
    isValidSpecTreeAux k (fuel + 1) n = true := by
  have hCorePlain := hasSpecGrammarMarkerSeg_stripNonKernelCompilerSuffixes k n hPlain
  unfold isValidSpecTreeAux
  by_cases hK : k (stripNonKernelCompilerSuffixes k n) = true
  · simp [hK, hCorePlain]
  · simp [hK, splitOuterSpec?_none_of_no_marker _ hCorePlain, hCorePlain]

private theorem hasStrPrefix_false_of_head_ne (s pfx : String) (c1 c2 : Char)
    (r1 r2 : List Char) (hs : s.toList = c1 :: r1) (hp : pfx.toList = c2 :: r2)
    (hne : c1 ≠ c2) : hasStrPrefix s pfx = false := by
  unfold hasStrPrefix
  rw [hs, hp]
  simp only [List.isPrefixOf, Bool.and_eq_false_iff, beq_eq_false_iff_ne]
  exact Or.inl hne.symm

private theorem str_beq_false_of_head_ne (s t : String) (c1 c2 : Char)
    (r1 r2 : List Char) (hs : s.toList = c1 :: r1) (ht : t.toList = c2 :: r2)
    (hne : c1 ≠ c2) : (s == t) = false := by
  cases hEq : (s == t)
  · rfl
  · have hEq' : s = t := eq_of_beq hEq
    subst hEq'
    rw [hs] at ht
    injection ht with hHead
    exact absurd hHead hne

private theorem isSpecSeg_not_compilerSuffix (s : String) (hSpec : isSpecSeg s = true) :
    isCompilerSuffixSeg s = false := by
  unfold isSpecSeg at hSpec
  split at hSpec
  · next rest hList =>
    have h1 := str_beq_false_of_head_ne s "_redArg" 's' '_' _ _ hList rfl (by decide)
    have h2 := str_beq_false_of_head_ne s "_boxed" 's' '_' _ _ hList rfl (by decide)
    have h3 := hasStrPrefix_false_of_head_ne s "_boxed_const_" 's' '_' _ _ hList rfl (by decide)
    have h4 := str_beq_false_of_head_ne s "_lam" 's' '_' _ _ hList rfl (by decide)
    have h5 := hasStrPrefix_false_of_head_ne s "_lam_" 's' '_' _ _ hList rfl (by decide)
    have h6 := str_beq_false_of_head_ne s "_elam" 's' '_' _ _ hList rfl (by decide)
    have h7 := hasStrPrefix_false_of_head_ne s "_elam_" 's' '_' _ _ hList rfl (by decide)
    have h8 := hasStrPrefix_false_of_head_ne s "_elambda" 's' '_' _ _ hList rfl (by decide)
    have h9 := str_beq_false_of_head_ne s "_closed" 's' '_' _ _ hList rfl (by decide)
    have h10 := hasStrPrefix_false_of_head_ne s "_closed_" 's' '_' _ _ hList rfl (by decide)
    have h11 := str_beq_false_of_head_ne s "_jp" 's' '_' _ _ hList rfl (by decide)
    have h12 := hasStrPrefix_false_of_head_ne s "_jp_" 's' '_' _ _ hList rfl (by decide)
    have h13 := hasStrPrefix_false_of_head_ne s "_cstage" 's' '_' _ _ hList rfl (by decide)
    simp [isCompilerSuffixSeg, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13]
  · cases hSpec

private theorem splitRightmostBalancedAtAux_plain (depth : Nat) :
    ∀ (revPlain acc revRest : List NameSeg),
    hasSpecGrammarMarkerSeg revPlain = false →
    splitRightmostBalancedAtAux depth acc (revPlain ++ revRest) =
      splitRightmostBalancedAtAux depth (revPlain.reverse ++ acc) revRest
  | [], acc, revRest, _ => by simp
  | .str s :: rest, acc, revRest, hPlain => by
    simp only [hasSpecGrammarMarkerSeg, Bool.or_eq_false_iff] at hPlain
    rcases hPlain with ⟨⟨hNotAt, hNotSpec⟩, hRest⟩
    simp only [List.cons_append, List.reverse_cons, List.append_assoc,
      splitRightmostBalancedAtAux, hNotAt, hNotSpec, Bool.false_eq_true, ↓reduceIte]
    exact splitRightmostBalancedAtAux_plain depth rest (.str s :: acc) revRest hRest
  | .num n :: rest, acc, revRest, hPlain => by
    simp only [hasSpecGrammarMarkerSeg] at hPlain
    simp only [List.cons_append, List.reverse_cons, List.append_assoc,
      splitRightmostBalancedAtAux]
    exact splitRightmostBalancedAtAux_plain depth rest (.num n :: acc) revRest hPlain

public theorem stripNonKernelCompilerSuffixes_stops_at_kernel
    (isKernelConst : Name → Bool) (k : Name) (hKernel : isKernelConst k = true) :
    stripNonKernelCompilerSuffixes isKernelConst k = k := by
  cases k with
  | anonymous => rfl
  | num _ _ => rfl
  | str p s => simp [stripNonKernelCompilerSuffixes, hKernel]

public theorem stripNonKernelCompilerSuffixes_suffix_of_kernel
    (isKernelConst : Name → Bool) (k : Name) (seg : String)
    (hKernel : isKernelConst k = true)
    (hSfx : isCompilerSuffixSeg seg = true)
    (hNonKernel : isKernelConst (.str k seg) = false) :
    stripNonKernelCompilerSuffixes isKernelConst (.str k seg) = k := by
  unfold stripNonKernelCompilerSuffixes
  simp only [hNonKernel, Bool.not_false, hSfx, Bool.and_self, ↓reduceIte]
  exact stripNonKernelCompilerSuffixes_stops_at_kernel isKernelConst k hKernel

public theorem isSpecVariantOf_of_lhs_spec (declName cand : Name)
    (callerSegs : List NameSeg) (specSeg : String)
    (hNonEmpty : (nameSegs declName).isEmpty = false)
    (hDeclPlain : hasSpecGrammarMarkerSeg (nameSegs declName) = false)
    (hCallerNonEmpty : callerSegs.isEmpty = false)
    (hCallerPlain : hasSpecGrammarMarkerSeg callerSegs = false)
    (hCand : nameSegs cand = nameSegs declName ++ [.str "_at_"] ++ callerSegs ++ [.str specSeg])
    (hSpec : isSpecSeg specSeg = true) :
    isSpecVariantOf declName cand = true ∧ isCompiledVariantOf declName cand = true := by
  let inner := nameOfSegs (nameSegs declName ++ [.str "_at_"] ++ callerSegs)
  have hCandEq : cand = .str inner specSeg := by
    apply name_eq_of_nameSegs_eq
    rw [hCand]
    simp [inner, nameSegs, nameSegs_nameOfSegs]
  have hNotSfx := isSpecSeg_not_compilerSuffix specSeg hSpec
  have hStrip : stripNonKernelCompilerSuffixes (fun _ => false) cand = .str inner specSeg := by
    rw [hCandEq]
    simp [stripNonKernelCompilerSuffixes, hNotSfx]
  have hRevPlain : hasSpecGrammarMarkerSeg callerSegs.reverse = false := by
    rw [hasSpecGrammarMarkerSeg_reverse]
    exact hCallerPlain
  have hSplitInner : splitRightmostBalancedAtAux 0 [] (nameSegs inner).reverse =
      some (nameSegs declName, callerSegs) := by
    have hInnerSegs : (nameSegs inner).reverse =
        callerSegs.reverse ++ (.str "_at_" :: (nameSegs declName).reverse) := by
      simp [inner, nameSegs_nameOfSegs, List.reverse_append, List.append_assoc]
    rw [hInnerSegs, splitRightmostBalancedAtAux_plain 0 callerSegs.reverse [] _ hRevPlain]
    simp [splitRightmostBalancedAtAux, hNonEmpty, hCallerNonEmpty]
  have hSplit : splitOuterSpec? (.str inner specSeg) =
      some (declName, nameOfSegs callerSegs, specSeg) := by
    simp [splitOuterSpec?, hSpec, hSplitInner, nameOfSegs_nameSegs]
  have hValidDecl : isValidSpecTreeAux (fun _ => false) 7 declName = true :=
    isValidSpecTreeAux_of_plain _ 6 declName hDeclPlain
  have hValidCaller : isValidSpecTreeAux (fun _ => false) 7 (nameOfSegs callerSegs) = true :=
    isValidSpecTreeAux_of_plain _ 6 (nameOfSegs callerSegs) (by rw [nameSegs_nameOfSegs]; exact hCallerPlain)
  have hDirect : isDirectVariantOfWith (fun _ => false) declName declName = true := by
    simp [isDirectVariantOfWith, (nameEq_iff declName declName).mpr rfl]
  have hSpecOk : isSpecVariantOf declName cand = true := by
    unfold isSpecVariantOf isSpecVariantOfWith isSpecVariantOfWithAux
    simp only [hNonEmpty, Bool.false_eq_true, ↓reduceIte, hStrip, hSplit,
      hValidDecl, hValidCaller, hDirect, Bool.true_or, Bool.and_self]
  exact ⟨hSpecOk, by
    unfold isCompiledVariantOf isCompiledVariantOfWith
    have hW : isSpecVariantOfWith (fun _ => false) declName cand = true := hSpecOk
    simp [hW]⟩

public theorem isSpecVariantOf_of_nested_at (declName cand : Name)
    (outerLhs innerCallerSegs : List NameSeg) (innerSpecSeg outerSpecSeg : String)
    (hNonEmpty : (nameSegs declName).isEmpty = false)
    (hDeclPlain : hasSpecGrammarMarkerSeg (nameSegs declName) = false)
    (hOuterNonEmpty : outerLhs.isEmpty = false)
    (hOuterPlain : hasSpecGrammarMarkerSeg outerLhs = false)
    (hCallerNonEmpty : innerCallerSegs.isEmpty = false)
    (hCallerPlain : hasSpecGrammarMarkerSeg innerCallerSegs = false)
    (hCand : nameSegs cand =
      outerLhs ++ [.str "_at_"] ++ nameSegs declName ++ [.str "_at_"] ++
        innerCallerSegs ++ [.str innerSpecSeg, .str outerSpecSeg])
    (hInnerSpec : isSpecSeg innerSpecSeg = true)
    (hOuterSpec : isSpecSeg outerSpecSeg = true) :
    isSpecVariantOf declName cand = true ∧ isCompiledVariantOf declName cand = true := by
  let callerInner := nameOfSegs (nameSegs declName ++ [.str "_at_"] ++ innerCallerSegs)
  let callerName : Name := .str callerInner innerSpecSeg
  let outerInner := nameOfSegs (outerLhs ++ [.str "_at_"] ++ nameSegs callerName)
  have hCandEq : cand = .str outerInner outerSpecSeg := by
    apply name_eq_of_nameSegs_eq
    rw [hCand]
    simp [outerInner, callerName, callerInner, nameSegs, nameSegs_nameOfSegs, List.append_assoc]
  have hNotSfxOuter := isSpecSeg_not_compilerSuffix outerSpecSeg hOuterSpec
  have hNotSfxInner := isSpecSeg_not_compilerSuffix innerSpecSeg hInnerSpec
  have hStripOuter : stripNonKernelCompilerSuffixes (fun _ => false) cand =
      .str outerInner outerSpecSeg := by
    rw [hCandEq]
    simp [stripNonKernelCompilerSuffixes, hNotSfxOuter]
  have hStripCaller : stripNonKernelCompilerSuffixes (fun _ => false) callerName =
      .str callerInner innerSpecSeg := by
    simp [callerName, stripNonKernelCompilerSuffixes, hNotSfxInner]
  have hRevCallerPlain : hasSpecGrammarMarkerSeg innerCallerSegs.reverse = false := by
    rw [hasSpecGrammarMarkerSeg_reverse]; exact hCallerPlain
  have hRevDeclPlain : hasSpecGrammarMarkerSeg (nameSegs declName).reverse = false := by
    rw [hasSpecGrammarMarkerSeg_reverse]; exact hDeclPlain
  have hSplitCallerInner : splitRightmostBalancedAtAux 0 [] (nameSegs callerInner).reverse =
      some (nameSegs declName, innerCallerSegs) := by
    have hSegs : (nameSegs callerInner).reverse =
        innerCallerSegs.reverse ++ (.str "_at_" :: (nameSegs declName).reverse) := by
      simp [callerInner, nameSegs_nameOfSegs, List.reverse_append, List.append_assoc]
    rw [hSegs, splitRightmostBalancedAtAux_plain 0 innerCallerSegs.reverse [] _ hRevCallerPlain]
    simp [splitRightmostBalancedAtAux, hNonEmpty, hCallerNonEmpty]
  have hSplitCaller : splitOuterSpec? callerName =
      some (declName, nameOfSegs innerCallerSegs, innerSpecSeg) := by
    simp [callerName, splitOuterSpec?, hInnerSpec, hSplitCallerInner, nameOfSegs_nameSegs]
  have hOuterAtBeq : (innerSpecSeg == "_at_") = false := by
    cases hEq : (innerSpecSeg == "_at_")
    · rfl
    · have hS : innerSpecSeg = "_at_" := eq_of_beq hEq
      subst hS
      simp [isSpecSeg] at hInnerSpec
  have hSplitOuterInner : splitRightmostBalancedAtAux 0 [] (nameSegs outerInner).reverse =
      some (outerLhs, nameSegs callerName) := by
    have hSegs : (nameSegs outerInner).reverse =
        .str innerSpecSeg ::
          (innerCallerSegs.reverse ++
            (.str "_at_" :: ((nameSegs declName).reverse ++ (.str "_at_" :: outerLhs.reverse)))) := by
      simp [outerInner, callerName, callerInner, nameSegs, nameSegs_nameOfSegs,
        List.reverse_append, List.append_assoc]
    rw [hSegs]
    simp only [splitRightmostBalancedAtAux, hOuterAtBeq, Bool.false_eq_true, ↓reduceIte, hInnerSpec]
    rw [splitRightmostBalancedAtAux_plain 1 innerCallerSegs.reverse [.str innerSpecSeg] _ hRevCallerPlain]
    have h10 : ((1 : Nat) == 0) = false := rfl
    simp only [splitRightmostBalancedAtAux, beq_self_eq_true, ↓reduceIte, h10,
      Bool.false_eq_true, Nat.sub_self]
    rw [splitRightmostBalancedAtAux_plain 0 (nameSegs declName).reverse _ _ hRevDeclPlain]
    have hCallerSegsEq :
        nameSegs declName ++ (.str "_at_" :: (innerCallerSegs ++ [.str innerSpecSeg])) =
          nameSegs callerName := by
      simp [callerName, callerInner, nameSegs, nameSegs_nameOfSegs, List.append_assoc]
    have hCallerNonEmptyFull : (nameSegs callerName).isEmpty = false := by
      simp [callerName, nameSegs]
    simp only [splitRightmostBalancedAtAux, beq_self_eq_true, ↓reduceIte,
      List.reverse_reverse, hCallerSegsEq, hOuterNonEmpty, hCallerNonEmptyFull,
      Bool.or_self, Bool.false_eq_true]
  have hSplitOuter : splitOuterSpec? (.str outerInner outerSpecSeg) =
      some (nameOfSegs outerLhs, callerName, outerSpecSeg) := by
    simp [splitOuterSpec?, hOuterSpec, hSplitOuterInner, nameOfSegs_nameSegs]
  have hValidOuter : isValidSpecTreeAux (fun _ => false) 7 (nameOfSegs outerLhs) = true :=
    isValidSpecTreeAux_of_plain _ 6 (nameOfSegs outerLhs) (by rw [nameSegs_nameOfSegs]; exact hOuterPlain)
  have hValidDecl : isValidSpecTreeAux (fun _ => false) 6 declName = true :=
    isValidSpecTreeAux_of_plain _ 5 declName hDeclPlain
  have hValidInnerCaller : isValidSpecTreeAux (fun _ => false) 6 (nameOfSegs innerCallerSegs) = true :=
    isValidSpecTreeAux_of_plain _ 5 (nameOfSegs innerCallerSegs)
      (by rw [nameSegs_nameOfSegs]; exact hCallerPlain)
  have hValidCaller : isValidSpecTreeAux (fun _ => false) 7 callerName = true := by
    unfold isValidSpecTreeAux
    simp only [hStripCaller, Bool.false_eq_true, ↓reduceIte]
    change (match splitOuterSpec? callerName with
      | some (callee, caller, _) =>
        isValidSpecTreeAux (fun _ => false) 6 callee &&
          isValidSpecTreeAux (fun _ => false) 6 caller
      | none => !hasSpecGrammarMarkerSeg (nameSegs callerName)) = true
    rw [hSplitCaller]
    simp [hValidDecl, hValidInnerCaller]
  have hDirect : isDirectVariantOfWith (fun _ => false) declName declName = true := by
    simp [isDirectVariantOfWith, (nameEq_iff declName declName).mpr rfl]
  have hSubCaller : isSpecVariantOfWithAux (fun _ => false) declName 7 callerName = true := by
    unfold isSpecVariantOfWithAux
    simp only [hStripCaller, Bool.false_eq_true, ↓reduceIte]
    change (match splitOuterSpec? callerName with
      | some (callee, caller, _) =>
        isValidSpecTreeAux (fun _ => false) 6 callee &&
        isValidSpecTreeAux (fun _ => false) 6 caller &&
        (isDirectVariantOfWith (fun _ => false) declName callee ||
          isDirectVariantOfWith (fun _ => false) declName caller ||
          isSpecVariantOfWithAux (fun _ => false) declName 6 callee ||
          isSpecVariantOfWithAux (fun _ => false) declName 6 caller)
      | none => false) = true
    rw [hSplitCaller]
    simp [hValidDecl, hValidInnerCaller, hDirect]
  have hSpecOk : isSpecVariantOf declName cand = true := by
    unfold isSpecVariantOf isSpecVariantOfWith isSpecVariantOfWithAux
    simp only [hNonEmpty, Bool.false_eq_true, ↓reduceIte, hStripOuter, hSplitOuter,
      hValidOuter, hValidCaller, hSubCaller, Bool.or_true, Bool.and_self]
  exact ⟨hSpecOk, by
    unfold isCompiledVariantOf isCompiledVariantOfWith
    have hW : isSpecVariantOfWith (fun _ => false) declName cand = true := hSpecOk
    simp [hW]⟩

private theorem isAuditedSpecCallerInModAux_none (lu : CostedIRLookup)
    (auditedCosted : Std.TreeMap Name Name nameCmp)
    (entry : CostedDeclAudit) (ratchetOwner : Name) (allowComb : Bool) :
    ∀ (fuel : Nat) (caller : Name),
    isAuditedSpecCallerInModAux lu auditedCosted entry ratchetOwner allowComb none false fuel caller =
      false
  | 0, _ => rfl
  | fuel + 1, caller => by
    have hModNone : ∀ d, isAuditedCostedDeclInMod auditedCosted none d = false := fun d => by
      unfold isAuditedCostedDeclInMod
      cases auditedCosted.get? d <;> rfl
    unfold isAuditedSpecCallerInModAux
    simp only [Bool.false_and, hModNone, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    split
    · rfl
    · cases splitOuterSpec? (stripNonKernelCompilerSuffixes lu.isKernelConst caller) with
      | none => rfl
      | some val =>
        rcases val with ⟨cCallee, cCaller, _⟩
        dsimp only
        rw [isAuditedSpecCallerInModAux_none lu auditedCosted entry ratchetOwner allowComb fuel cCaller]
        simp

public theorem isAuditedCostedTarget_rejects_nonCosted_clean_callee
    (lu : CostedIRLookup) (auditedCosted : Std.TreeMap Name Name nameCmp)
    (entry : CostedDeclAudit) (ratchetOwner : Name) (allowComb : Bool) (target : Name)
    (hNotCombT : lu.isCostedCombinator target = false)
    (hNotExactSelf : AcornArtifacts.nameEq target entry.declName = false)
    (hNotBaseSelf : AcornArtifacts.nameEq
      (stripNonKernelCompilerSuffixes lu.isKernelConst target) entry.declName = false)
    (hNotExactAud : isAuditedCostedDeclInMod auditedCosted (lu.declOwnerMod? target) target = false)
    (hNotBaseAud : isAuditedCostedDeclInMod auditedCosted (lu.declOwnerMod? target)
      (stripNonKernelCompilerSuffixes lu.isKernelConst target) = false)
    (hCleanEntry : isLegacyCostedDeclPrefix entry.declName = false)
    (hCleanOwner : isLegacyCostedDeclPrefix ratchetOwner = false)
    (hNoSpec : hasSpecSeg (nameSegs target) = false) :
    isAuditedCostedTarget lu auditedCosted entry ratchetOwner allowComb target = false := by
  have hBaseNoSpec := hasSpecSeg_stripNonKernelCompilerSuffixes lu.isKernelConst target hNoSpec
  have hNoSplit := splitOuterSpec?_none_of_no_specSeg _ hBaseNoSpec
  unfold isAuditedCostedTarget
  simp only [hNotCombT, hNotExactSelf, hNotBaseSelf, hNotExactAud, hNotBaseAud,
    hCleanEntry, hCleanOwner, Bool.or_self, Bool.and_false, Bool.false_and,
    Bool.false_eq_true, ↓reduceIte]
  split
  · rfl
  · simp [hNoSplit]

public theorem isAuditedCostedTarget_rejects_unaudited_kernel_const
    (lu : CostedIRLookup) (auditedCosted : Std.TreeMap Name Name nameCmp)
    (entry : CostedDeclAudit) (ratchetOwner : Name) (allowComb : Bool) (target : Name)
    (hKernel : lu.isKernelConst target = true)
    (hNotCombT : lu.isCostedCombinator target = false)
    (hNotExactSelf : AcornArtifacts.nameEq target entry.declName = false)
    (hNotExactAud : isAuditedCostedDeclInMod auditedCosted (lu.declOwnerMod? target) target = false)
    (hCleanEntry : isLegacyCostedDeclPrefix entry.declName = false)
    (hCleanOwner : isLegacyCostedDeclPrefix ratchetOwner = false) :
    isAuditedCostedTarget lu auditedCosted entry ratchetOwner allowComb target = false := by
  have hBase := stripNonKernelCompilerSuffixes_stops_at_kernel lu.isKernelConst target hKernel
  unfold isAuditedCostedTarget
  simp [hBase, hKernel, hNotCombT, hNotExactSelf, hNotExactAud, hCleanEntry, hCleanOwner]

public theorem isAuditedCostedTarget_rejects_cross_module_self_suffix
    (lu : CostedIRLookup) (auditedCosted : Std.TreeMap Name Name nameCmp)
    (entry : CostedDeclAudit) (ratchetOwner : Name) (allowComb : Bool)
    (target otherMod : Name)
    (hOwner : lu.declOwnerMod? target = some otherMod)
    (hDiffMod : AcornArtifacts.nameEq otherMod entry.mod = false)
    (hNotCombT : lu.isCostedCombinator target = false)
    (hNotExactAud : isAuditedCostedDeclInMod auditedCosted (some otherMod) target = false)
    (hNotBaseAud : isAuditedCostedDeclInMod auditedCosted (some otherMod)
      (stripNonKernelCompilerSuffixes lu.isKernelConst target) = false)
    (hCleanEntry : isLegacyCostedDeclPrefix entry.declName = false)
    (hCleanOwner : isLegacyCostedDeclPrefix ratchetOwner = false)
    (hNoSpec : hasSpecSeg (nameSegs target) = false) :
    isAuditedCostedTarget lu auditedCosted entry ratchetOwner allowComb target = false := by
  have hBaseNoSpec := hasSpecSeg_stripNonKernelCompilerSuffixes lu.isKernelConst target hNoSpec
  have hNoSplit := splitOuterSpec?_none_of_no_specSeg _ hBaseNoSpec
  unfold isAuditedCostedTarget
  simp only [hOwner, hDiffMod, hNotCombT, hNotExactAud, hNotBaseAud,
    hCleanEntry, hCleanOwner, Bool.or_self, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  split
  · rfl
  · simp [hNoSplit]

public theorem isAuditedCostedTarget_rejects_missing_declOwnerMod
    (lu : CostedIRLookup) (auditedCosted : Std.TreeMap Name Name nameCmp)
    (entry : CostedDeclAudit) (ratchetOwner : Name) (allowComb : Bool) (target : Name)
    (hNoOwner : lu.declOwnerMod? target = none)
    (hNotCombT : lu.isCostedCombinator target = false)
    (hCleanEntry : isLegacyCostedDeclPrefix entry.declName = false)
    (hCleanOwner : isLegacyCostedDeclPrefix ratchetOwner = false) :
    isAuditedCostedTarget lu auditedCosted entry ratchetOwner allowComb target = false := by
  have hModNone : ∀ d, isAuditedCostedDeclInMod auditedCosted none d = false := fun d => by
    unfold isAuditedCostedDeclInMod
    cases auditedCosted.get? d <;> rfl
  unfold isAuditedCostedTarget
  simp only [hNoOwner, hNotCombT, hCleanEntry, hCleanOwner, hModNone,
    Bool.false_and, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  split
  · rfl
  · cases splitOuterSpec? (stripNonKernelCompilerSuffixes lu.isKernelConst target) with
    | none => rfl
    | some val =>
      rcases val with ⟨callee, caller, _⟩
      dsimp only
      rw [isAuditedSpecCallerInModAux_none]
      simp

public theorem isAuditedCostedTarget_rejects_combinator_suffix_spoof
    (lu : CostedIRLookup) (auditedCosted : Std.TreeMap Name Name nameCmp)
    (entry : CostedDeclAudit) (ratchetOwner : Name) (allowComb : Bool) (target : Name)
    (_hCombBase : lu.isCostedCombinator (stripCompilerSuffixesAux 8 target) = true)
    (hNotCombT : lu.isCostedCombinator target = false)
    (hNotExactSelf : AcornArtifacts.nameEq target entry.declName = false)
    (hNotBaseSelf : AcornArtifacts.nameEq
      (stripNonKernelCompilerSuffixes lu.isKernelConst target) entry.declName = false)
    (hNotExactAud : isAuditedCostedDeclInMod auditedCosted (lu.declOwnerMod? target) target = false)
    (hNotBaseAud : isAuditedCostedDeclInMod auditedCosted (lu.declOwnerMod? target)
      (stripNonKernelCompilerSuffixes lu.isKernelConst target) = false)
    (hCleanEntry : isLegacyCostedDeclPrefix entry.declName = false)
    (hCleanOwner : isLegacyCostedDeclPrefix ratchetOwner = false)
    (hNoSpec : hasSpecSeg (nameSegs target) = false) :
    isAuditedCostedTarget lu auditedCosted entry ratchetOwner allowComb target = false :=
  isAuditedCostedTarget_rejects_nonCosted_clean_callee lu auditedCosted entry ratchetOwner
    allowComb target hNotCombT hNotExactSelf hNotBaseSelf hNotExactAud hNotBaseAud
    hCleanEntry hCleanOwner hNoSpec

public theorem isAuditedCostedTarget_rejects_kernel_const_compiler_aux
    (lu : CostedIRLookup) (auditedCosted : Std.TreeMap Name Name nameCmp)
    (entry : CostedDeclAudit) (ratchetOwner : Name) (allowComb : Bool)
    (k target : Name)
    (hKernel : lu.isKernelConst k = true)
    (hStrip : stripNonKernelCompilerSuffixes lu.isKernelConst target = k)
    (hNotCombT : lu.isCostedCombinator target = false)
    (hNotExactSelf : AcornArtifacts.nameEq target entry.declName = false)
    (hNotKSelf : AcornArtifacts.nameEq k entry.declName = false)
    (hNotExactAud : isAuditedCostedDeclInMod auditedCosted (lu.declOwnerMod? target) target = false)
    (hNotKAud : isAuditedCostedDeclInMod auditedCosted (lu.declOwnerMod? target) k = false)
    (hCleanEntry : isLegacyCostedDeclPrefix entry.declName = false)
    (hCleanOwner : isLegacyCostedDeclPrefix ratchetOwner = false) :
    isAuditedCostedTarget lu auditedCosted entry ratchetOwner allowComb target = false := by
  unfold isAuditedCostedTarget
  simp [hStrip, hKernel, hNotCombT, hNotExactSelf, hNotKSelf,
    hNotExactAud, hNotKAud, hCleanEntry, hCleanOwner]

public theorem isAuditedCostedTarget_rejects_specialized_kernel_const_lhs
    (lu : CostedIRLookup) (auditedCosted : Std.TreeMap Name Name nameCmp)
    (entry : CostedDeclAudit) (ratchetOwner : Name) (allowComb : Bool)
    (target specCore callee caller k : Name) (specSeg : String)
    (hStripT : stripNonKernelCompilerSuffixes lu.isKernelConst target = specCore)
    (hSplit : splitOuterSpec? specCore = some (callee, caller, specSeg))
    (hStripCallee : stripNonKernelCompilerSuffixes lu.isKernelConst callee = k)
    (hKernelK : lu.isKernelConst k = true)
    (hNotLhsK : isAuditedCostedLhs lu auditedCosted entry ratchetOwner allowComb k = false)
    (hNotCombT : lu.isCostedCombinator target = false)
    (hNotExactSelf : AcornArtifacts.nameEq target entry.declName = false)
    (hNotCoreSelf : AcornArtifacts.nameEq specCore entry.declName = false)
    (hNotExactAud : isAuditedCostedDeclInMod auditedCosted (lu.declOwnerMod? target) target = false)
    (hNotCoreAud : isAuditedCostedDeclInMod auditedCosted (lu.declOwnerMod? target) specCore = false)
    (hCleanEntry : isLegacyCostedDeclPrefix entry.declName = false)
    (hCleanOwner : isLegacyCostedDeclPrefix ratchetOwner = false) :
    isAuditedCostedTarget lu auditedCosted entry ratchetOwner allowComb target = false := by
  have hCalleeFalse :
      isAuditedSpecCalleeAux lu auditedCosted entry ratchetOwner allowComb 7 callee = false := by
    unfold isAuditedSpecCalleeAux
    simp [hStripCallee, hNotLhsK, hKernelK]
  unfold isAuditedCostedTarget
  simp only [hStripT, hNotCombT, hNotExactSelf, hNotCoreSelf, hNotExactAud, hNotCoreAud,
    hCleanEntry, hCleanOwner, Bool.or_self, Bool.and_false, Bool.false_and,
    Bool.false_eq_true, ↓reduceIte]
  split
  · rfl
  · simp [hSplit, hCalleeFalse]

public theorem isAuditedCostedTarget_rejects_post_spec_trailing_segment
    (lu : CostedIRLookup) (auditedCosted : Std.TreeMap Name Name nameCmp)
    (entry : CostedDeclAudit) (ratchetOwner : Name) (allowComb : Bool)
    (target parent : Name) (tailSeg : String)
    (hStripT : stripNonKernelCompilerSuffixes lu.isKernelConst target = .str parent tailSeg)
    (hNotSpec : isSpecSeg tailSeg = false)
    (hNotCombT : lu.isCostedCombinator target = false)
    (hNotExactSelf : AcornArtifacts.nameEq target entry.declName = false)
    (hNotBaseSelf : AcornArtifacts.nameEq (.str parent tailSeg) entry.declName = false)
    (hNotExactAud : isAuditedCostedDeclInMod auditedCosted (lu.declOwnerMod? target) target = false)
    (hNotBaseAud : isAuditedCostedDeclInMod auditedCosted (lu.declOwnerMod? target)
      (.str parent tailSeg) = false)
    (hCleanEntry : isLegacyCostedDeclPrefix entry.declName = false)
    (hCleanOwner : isLegacyCostedDeclPrefix ratchetOwner = false) :
    isAuditedCostedTarget lu auditedCosted entry ratchetOwner allowComb target = false := by
  have hNoSplit : splitOuterSpec? (.str parent tailSeg) = none := by
    simp [splitOuterSpec?, hNotSpec]
  unfold isAuditedCostedTarget
  simp only [hStripT, hNotCombT, hNotExactSelf, hNotBaseSelf, hNotExactAud, hNotBaseAud,
    hCleanEntry, hCleanOwner, Bool.or_self, Bool.and_false, Bool.false_and,
    Bool.false_eq_true, ↓reduceIte]
  split
  · rfl
  · simp [hNoSplit]

public theorem isAuditedCostedTarget_rejects_nested_at_non_spec_callee
    (lu : CostedIRLookup) (auditedCosted : Std.TreeMap Name Name nameCmp)
    (entry : CostedDeclAudit) (ratchetOwner : Name) (allowComb : Bool)
    (target specCore callee caller calleeParent : Name) (specSeg calleeTail : String)
    (hStripT : stripNonKernelCompilerSuffixes lu.isKernelConst target = specCore)
    (hSplit : splitOuterSpec? specCore = some (callee, caller, specSeg))
    (hStripCallee : stripNonKernelCompilerSuffixes lu.isKernelConst callee =
      .str calleeParent calleeTail)
    (hNotSpecTail : isSpecSeg calleeTail = false)
    (hNotLhs : isAuditedCostedLhs lu auditedCosted entry ratchetOwner allowComb
      (.str calleeParent calleeTail) = false)
    (hNotCombT : lu.isCostedCombinator target = false)
    (hNotExactSelf : AcornArtifacts.nameEq target entry.declName = false)
    (hNotCoreSelf : AcornArtifacts.nameEq specCore entry.declName = false)
    (hNotExactAud : isAuditedCostedDeclInMod auditedCosted (lu.declOwnerMod? target) target = false)
    (hNotCoreAud : isAuditedCostedDeclInMod auditedCosted (lu.declOwnerMod? target) specCore = false)
    (hCleanEntry : isLegacyCostedDeclPrefix entry.declName = false)
    (hCleanOwner : isLegacyCostedDeclPrefix ratchetOwner = false) :
    isAuditedCostedTarget lu auditedCosted entry ratchetOwner allowComb target = false := by
  have hCalleeNoSplit : splitOuterSpec? (.str calleeParent calleeTail) = none := by
    simp [splitOuterSpec?, hNotSpecTail]
  have hCalleeFalse :
      isAuditedSpecCalleeAux lu auditedCosted entry ratchetOwner allowComb 7 callee = false := by
    unfold isAuditedSpecCalleeAux
    simp only [hStripCallee, hNotLhs, Bool.false_eq_true, ↓reduceIte]
    split
    · rfl
    · simp [hCalleeNoSplit]
  unfold isAuditedCostedTarget
  simp only [hStripT, hNotCombT, hNotExactSelf, hNotCoreSelf, hNotExactAud, hNotCoreAud,
    hCleanEntry, hCleanOwner, Bool.or_self, Bool.and_false, Bool.false_and,
    Bool.false_eq_true, ↓reduceIte]
  split
  · rfl
  · simp [hSplit, hCalleeFalse]

public theorem isAuditedCostedTarget_rejects_unaudited_kernel_const_spec_caller
    (lu : CostedIRLookup) (auditedCosted : Std.TreeMap Name Name nameCmp)
    (entry : CostedDeclAudit) (ratchetOwner : Name) (allowComb : Bool)
    (target specCore callee caller k : Name) (specSeg : String)
    (hStripT : stripNonKernelCompilerSuffixes lu.isKernelConst target = specCore)
    (hSplit : splitOuterSpec? specCore = some (callee, caller, specSeg))
    (hStripCaller : stripNonKernelCompilerSuffixes lu.isKernelConst caller = k)
    (hKernelK : lu.isKernelConst k = true)
    (hNotCallerSelf : AcornArtifacts.nameEq caller entry.declName = false)
    (hNotKSelf : AcornArtifacts.nameEq k entry.declName = false)
    (hNotCallerAud : isAuditedCostedDeclInMod auditedCosted (lu.declOwnerMod? target) caller = false)
    (hNotKAud : isAuditedCostedDeclInMod auditedCosted (lu.declOwnerMod? target) k = false)
    (hNotCombT : lu.isCostedCombinator target = false)
    (hNotExactSelf : AcornArtifacts.nameEq target entry.declName = false)
    (hNotCoreSelf : AcornArtifacts.nameEq specCore entry.declName = false)
    (hNotExactAud : isAuditedCostedDeclInMod auditedCosted (lu.declOwnerMod? target) target = false)
    (hNotCoreAud : isAuditedCostedDeclInMod auditedCosted (lu.declOwnerMod? target) specCore = false)
    (hCleanEntry : isLegacyCostedDeclPrefix entry.declName = false)
    (hCleanOwner : isLegacyCostedDeclPrefix ratchetOwner = false) :
    isAuditedCostedTarget lu auditedCosted entry ratchetOwner allowComb target = false := by
  have hCallerFalse : ∀ sm,
      isAuditedSpecCallerInModAux lu auditedCosted entry ratchetOwner allowComb
        (lu.declOwnerMod? target) sm 7 caller = false := fun sm => by
    unfold isAuditedSpecCallerInModAux
    simp [hStripCaller, hNotCallerSelf, hNotKSelf, hNotCallerAud, hNotKAud, hKernelK]
  unfold isAuditedCostedTarget
  simp only [hStripT, hNotCombT, hNotExactSelf, hNotCoreSelf, hNotExactAud, hNotCoreAud,
    hCleanEntry, hCleanOwner, Bool.or_self, Bool.and_false, Bool.false_and,
    Bool.false_eq_true, ↓reduceIte]
  split
  · rfl
  · simp [hSplit, hCallerFalse]

public theorem isCompiledVariantOfWith_rejects_kernel_const_compiler_aux
    (isKernelConst : Name → Bool) (declName k cand : Name)
    (hKernel : isKernelConst k = true)
    (hStrip : stripNonKernelCompilerSuffixes isKernelConst cand = k)
    (hNotExact : AcornArtifacts.nameEq cand declName = false)
    (hNotK : AcornArtifacts.nameEq k declName = false) :
    isCompiledVariantOfWith isKernelConst declName cand = false := by
  unfold isCompiledVariantOfWith isDirectVariantOfWith isSpecVariantOfWith
  simp only [hNotExact, hStrip, hNotK, Bool.or_self, Bool.false_or]
  split
  · rfl
  · unfold isSpecVariantOfWithAux
    simp [hStrip, hKernel]

public theorem isSpecVariantOfWith_rejects_malformed_nested_callee
    (isKernelConst : Name → Bool) (declName cand specCore callee caller calleeParent : Name)
    (specSeg calleeTail : String)
    (hStripCand : stripNonKernelCompilerSuffixes isKernelConst cand = specCore)
    (hSplit : splitOuterSpec? specCore = some (callee, caller, specSeg))
    (hStripCallee : stripNonKernelCompilerSuffixes isKernelConst callee =
      .str calleeParent calleeTail)
    (hNotSpecTail : isSpecSeg calleeTail = false)
    (hHasMarker : hasSpecGrammarMarkerSeg (nameSegs (.str calleeParent calleeTail)) = true) :
    isSpecVariantOfWith isKernelConst declName cand = false := by
  have hCalleeNoSplit : splitOuterSpec? (.str calleeParent calleeTail) = none := by
    simp [splitOuterSpec?, hNotSpecTail]
  have hInvalidCallee : isValidSpecTreeAux isKernelConst 7 callee = false := by
    unfold isValidSpecTreeAux
    simp only [hStripCallee]
    split
    · simp [hHasMarker]
    · simp [hCalleeNoSplit, hHasMarker]
  unfold isSpecVariantOfWith
  split
  · rfl
  · unfold isSpecVariantOfWithAux
    simp only [hStripCand]
    split
    · rfl
    · simp [hSplit, hInvalidCallee]

private theorem isAuditedSpecCallerInModAux_covered (lu : CostedIRLookup)
    (auditedCosted : Std.TreeMap Name Name nameCmp)
    (entry : CostedDeclAudit) (ratchetOwner : Name) (allowComb : Bool)
    (targetMod? : Option Name) (sameModWithEntry : Bool) :
    ∀ (fuel : Nat) (caller : Name),
    isValidSpecTreeAux lu.isKernelConst fuel caller = true →
    isAuditedSpecCallerInModAux lu auditedCosted entry ratchetOwner allowComb
      targetMod? sameModWithEntry fuel caller = true →
    ∃ d,
      ((sameModWithEntry = true ∧ d = entry.declName) ∨
        isAuditedCostedDeclInMod auditedCosted targetMod? d = true) ∧
      (isDirectVariantOfWith lu.isKernelConst d caller = true ∨
        isSpecVariantOfWithAux lu.isKernelConst d fuel caller = true)
  | 0, _, _, hAud => by simp [isAuditedSpecCallerInModAux] at hAud
  | fuel + 1, caller, hValid, hAud => by
    let base := stripNonKernelCompilerSuffixes lu.isKernelConst caller
    unfold isAuditedSpecCallerInModAux at hAud
    dsimp only at hAud
    by_cases hDirect :
        ((sameModWithEntry &&
            (AcornArtifacts.nameEq caller entry.declName ||
              AcornArtifacts.nameEq base entry.declName)) ||
          isAuditedCostedDeclInMod auditedCosted targetMod? caller ||
          isAuditedCostedDeclInMod auditedCosted targetMod? base) = true
    · simp only [Bool.or_eq_true, Bool.and_eq_true] at hDirect
      rcases hDirect with (⟨hSm, hSelf⟩ | hAudCaller) | hAudBase
      · refine ⟨entry.declName, Or.inl ⟨hSm, rfl⟩, Or.inl ?_⟩
        unfold isDirectVariantOfWith
        simp only [Bool.or_eq_true]
        exact hSelf
      · refine ⟨caller, Or.inr hAudCaller, Or.inl ?_⟩
        unfold isDirectVariantOfWith
        simp [(nameEq_iff caller caller).mpr rfl]
      · refine ⟨base, Or.inr hAudBase, Or.inl ?_⟩
        unfold isDirectVariantOfWith
        simp [base, (nameEq_iff _ _).mpr rfl]
    · have hDirectF :
          ((sameModWithEntry &&
              (AcornArtifacts.nameEq caller entry.declName ||
                AcornArtifacts.nameEq base entry.declName)) ||
            isAuditedCostedDeclInMod auditedCosted targetMod? caller ||
            isAuditedCostedDeclInMod auditedCosted targetMod? base) = false :=
        Bool.eq_false_iff.mpr hDirect
      simp only [base] at hDirectF
      simp only [hDirectF, Bool.false_eq_true, ↓reduceIte] at hAud
      by_cases hKern : lu.isKernelConst base = true
      · simp only [base] at hKern
        simp [hKern] at hAud
      · have hKernF : lu.isKernelConst base = false := Bool.eq_false_iff.mpr hKern
        simp only [base] at hKernF
        simp only [hKernF, Bool.false_eq_true, ↓reduceIte] at hAud
        cases hSp : splitOuterSpec? (stripNonKernelCompilerSuffixes lu.isKernelConst caller) with
        | none => simp [hSp] at hAud
        | some val =>
          rcases val with ⟨cCallee, cCaller, specSeg⟩
          simp only [hSp, Bool.and_eq_true] at hAud
          unfold isValidSpecTreeAux at hValid
          simp only [hKernF, Bool.false_eq_true, ↓reduceIte, hSp, Bool.and_eq_true] at hValid
          rcases isAuditedSpecCallerInModAux_covered lu auditedCosted entry ratchetOwner
            allowComb targetMod? sameModWithEntry fuel cCaller hValid.2 hAud.2 with
            ⟨d, hDAud, hDCov⟩
          refine ⟨d, hDAud, Or.inr ?_⟩
          unfold isSpecVariantOfWithAux
          simp only [hKernF, Bool.false_eq_true, ↓reduceIte, hSp, hValid.1, hValid.2,
            Bool.true_and]
          rcases hDCov with hDir | hSpec
          · simp [hDir]
          · simp [hSpec]

public theorem isAuditedCostedTarget_covered_by_compiledVariant
    (lu : CostedIRLookup) (auditedCosted : Std.TreeMap Name Name nameCmp)
    (entry : CostedDeclAudit) (ratchetOwner : Name) (allowComb : Bool) (target : Name)
    (hAud : isAuditedCostedTarget lu auditedCosted entry ratchetOwner allowComb target = true)
    (hNotComb : lu.isCostedCombinator target = false)
    (hNotRatchet :
      ((isLegacyCostedDeclPrefix entry.declName || isLegacyCostedDeclPrefix ratchetOwner) &&
        entry.ratchetedOps.any (fun r =>
          AcornArtifacts.nameEq r target ||
            AcornArtifacts.nameEq r (stripNonKernelCompilerSuffixes lu.isKernelConst target) ||
            match splitOuterSpec? (stripNonKernelCompilerSuffixes lu.isKernelConst target) with
            | some (lhs, _, _) =>
              AcornArtifacts.nameEq r lhs ||
              AcornArtifacts.nameEq r (stripNonKernelCompilerSuffixes lu.isKernelConst lhs)
            | none => false)) = false)
    (hEntryNonEmpty : (nameSegs entry.declName).isEmpty = false)
    (hAudNonEmpty : ∀ d m, auditedCosted.get? d = some m → (nameSegs d).isEmpty = false) :
    ∃ d,
      ((lu.declOwnerMod? target = some entry.mod ∧ d = entry.declName) ∨
        isAuditedCostedDeclInMod auditedCosted (lu.declOwnerMod? target) d = true) ∧
      isCompiledVariantOfWith lu.isKernelConst d target = true := by
  let base := stripNonKernelCompilerSuffixes lu.isKernelConst target
  let targetMod? := lu.declOwnerMod? target
  let sameModWithEntry := match targetMod? with
    | some tMod => AcornArtifacts.nameEq tMod entry.mod
    | none => false
  have hSameModEq : sameModWithEntry = true → lu.declOwnerMod? target = some entry.mod := by
    intro hSm
    change (match lu.declOwnerMod? target with
      | some tMod => AcornArtifacts.nameEq tMod entry.mod
      | none => false) = true at hSm
    cases hMod : lu.declOwnerMod? target with
    | none => simp [hMod] at hSm
    | some tMod =>
      simp only [hMod] at hSm
      have hEq : tMod = entry.mod := (nameEq_iff tMod entry.mod).mp hSm
      subst hEq
      rfl
  unfold isAuditedCostedTarget at hAud
  simp only [hNotComb, Bool.false_eq_true, ↓reduceIte] at hAud
  by_cases hSelf :
      (sameModWithEntry &&
        (AcornArtifacts.nameEq target entry.declName ||
          AcornArtifacts.nameEq base entry.declName)) = true
  · simp only [Bool.and_eq_true, Bool.or_eq_true] at hSelf
    refine ⟨entry.declName, Or.inl ⟨hSameModEq hSelf.1, rfl⟩, ?_⟩
    unfold isCompiledVariantOfWith isDirectVariantOfWith
    simp only [Bool.or_eq_true]
    exact Or.inl hSelf.2
  · have hSelfF :
        (sameModWithEntry &&
          (AcornArtifacts.nameEq target entry.declName ||
            AcornArtifacts.nameEq base entry.declName)) = false :=
      Bool.eq_false_iff.mpr hSelf
    change (if sameModWithEntry &&
        (AcornArtifacts.nameEq target entry.declName ||
          AcornArtifacts.nameEq base entry.declName) then true
      else if isAuditedCostedDeclInMod auditedCosted targetMod? target ||
          isAuditedCostedDeclInMod auditedCosted targetMod? base then true
      else if (isLegacyCostedDeclPrefix entry.declName || isLegacyCostedDeclPrefix ratchetOwner) &&
          entry.ratchetedOps.any (fun r =>
            AcornArtifacts.nameEq r target || AcornArtifacts.nameEq r base ||
              match splitOuterSpec? base with
              | some (lhs, _, _) =>
                AcornArtifacts.nameEq r lhs ||
                AcornArtifacts.nameEq r (stripNonKernelCompilerSuffixes lu.isKernelConst lhs)
              | none => false) then true
      else if lu.isKernelConst base then false
      else
        match splitOuterSpec? base with
        | some (callee, caller, _) =>
          isValidSpecTreeAux lu.isKernelConst 7 callee &&
          isValidSpecTreeAux lu.isKernelConst 7 caller &&
          isAuditedSpecCalleeAux lu auditedCosted entry ratchetOwner allowComb 7 callee &&
          isAuditedSpecCallerInModAux lu auditedCosted entry ratchetOwner allowComb
            targetMod? sameModWithEntry 7 caller
        | none => false) = true at hAud
    simp only [hSelfF, Bool.false_eq_true, ↓reduceIte] at hAud
    by_cases hAudHit :
        (isAuditedCostedDeclInMod auditedCosted targetMod? target ||
          isAuditedCostedDeclInMod auditedCosted targetMod? base) = true
    · simp only [Bool.or_eq_true] at hAudHit
      rcases hAudHit with hT | hB
      · refine ⟨target, Or.inr hT, ?_⟩
        unfold isCompiledVariantOfWith isDirectVariantOfWith
        simp [(nameEq_iff target target).mpr rfl]
      · refine ⟨base, Or.inr hB, ?_⟩
        unfold isCompiledVariantOfWith isDirectVariantOfWith
        simp [base, (nameEq_iff _ _).mpr rfl]
    · have hAudHitF :
          (isAuditedCostedDeclInMod auditedCosted targetMod? target ||
            isAuditedCostedDeclInMod auditedCosted targetMod? base) = false :=
        Bool.eq_false_iff.mpr hAudHit
      simp only [hAudHitF, Bool.false_eq_true, ↓reduceIte] at hAud
      have hNotRatchet' :
          ((isLegacyCostedDeclPrefix entry.declName || isLegacyCostedDeclPrefix ratchetOwner) &&
            entry.ratchetedOps.any (fun r =>
              AcornArtifacts.nameEq r target || AcornArtifacts.nameEq r base ||
                match splitOuterSpec? base with
                | some (lhs, _, _) =>
                  AcornArtifacts.nameEq r lhs ||
                  AcornArtifacts.nameEq r (stripNonKernelCompilerSuffixes lu.isKernelConst lhs)
                | none => false)) = false := hNotRatchet
      simp only [hNotRatchet', Bool.false_eq_true, ↓reduceIte] at hAud
      by_cases hKern : lu.isKernelConst base = true
      · simp [hKern] at hAud
      · have hKernF : lu.isKernelConst base = false := Bool.eq_false_iff.mpr hKern
        simp only [hKernF, Bool.false_eq_true, ↓reduceIte] at hAud
        cases hSp : splitOuterSpec? base with
        | none => simp [hSp] at hAud
        | some val =>
          rcases val with ⟨callee, caller, specSeg⟩
          simp only [hSp, Bool.and_eq_true] at hAud
          rcases hAud with ⟨⟨⟨hValidCallee, hValidCaller⟩, _hAudCallee⟩, hAudCaller⟩
          rcases isAuditedSpecCallerInModAux_covered lu auditedCosted entry ratchetOwner
            allowComb targetMod? sameModWithEntry 7 caller hValidCaller hAudCaller with
            ⟨d, hDAud, hDCov⟩
          have hDNonEmpty : (nameSegs d).isEmpty = false := by
            rcases hDAud with ⟨_, hDEq⟩ | hDMod
            · subst hDEq; exact hEntryNonEmpty
            · unfold isAuditedCostedDeclInMod at hDMod
              cases hGet : auditedCosted.get? d with
              | none =>
                rw [hGet] at hDMod
                cases hDMod
              | some m => exact hAudNonEmpty d m hGet
          have hDAudOut :
              (lu.declOwnerMod? target = some entry.mod ∧ d = entry.declName) ∨
                isAuditedCostedDeclInMod auditedCosted (lu.declOwnerMod? target) d = true := by
            rcases hDAud with ⟨hSm, hDEq⟩ | hDMod
            · exact Or.inl ⟨hSameModEq hSm, hDEq⟩
            · exact Or.inr hDMod
          refine ⟨d, hDAudOut, ?_⟩
          unfold isCompiledVariantOfWith isSpecVariantOfWith
          simp only [hDNonEmpty, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true]
          right
          unfold isSpecVariantOfWithAux
          change (if lu.isKernelConst base then false
            else match splitOuterSpec? base with
            | some (callee, caller, _) =>
              isValidSpecTreeAux lu.isKernelConst 7 callee &&
              isValidSpecTreeAux lu.isKernelConst 7 caller &&
              (isDirectVariantOfWith lu.isKernelConst d callee ||
                isDirectVariantOfWith lu.isKernelConst d caller ||
                isSpecVariantOfWithAux lu.isKernelConst d 7 callee ||
                isSpecVariantOfWithAux lu.isKernelConst d 7 caller)
            | none => false) = true
          simp only [hKernF, Bool.false_eq_true, ↓reduceIte, hSp, hValidCallee, hValidCaller,
            Bool.true_and]
          rcases hDCov with hDir | hSpec
          · simp [hDir]
          · simp [hSpec]

public theorem verifyCostedDeclIR_rejects_unaudited_intra_callee_fap
    (lu : CostedIRLookup) (entry : CostedDeclAudit)
    (budgetOf : ExecPackageBucket → CodecBudgetSpec) (fnFuel : Nat)
    (auditedCosted : Std.TreeMap Name Name nameCmp)
    (params : Array Param) (ty : IRType) (x : VarId) (vt : IRType)
    (callee : Name) (args : Array Arg) (rest : FnBody) (info : DeclInfo)
    (modDecls : Array Decl) (cStatus : CVerifyStatus)
    (hRet : entry.returnsCosted = true)
    (hNoRed : lu.findIRDecl (.str entry.declName "_redArg") = none)
    (hBase : lu.findIRDecl entry.declName =
      some (.fdecl entry.declName params ty (.vdecl x vt (.fap callee args) rest) info))
    (hMod : lu.moduleDecls entry.mod = some modDecls)
    (hVerC : lu.verifyDeclC entry.declName
      (.fdecl entry.declName params ty (.vdecl x vt (.fap callee args) rest) info) = .ok cStatus)
    (hIntra : lu.isIntraClosure callee = true)
    (hNotAud : isAuditedCostedTarget lu auditedCosted entry entry.declName
      (entry.counts.combinatorCalls > 0 || entry.counts.costedHelperCalls > 0) callee = false)
    (hExtractFail : (extractOpFnAux lu
      (fun irFn => legacyCostedIRSelfTailBound? entry.declName irFn <|>
        legacyCostedIRSelfTailBound? entry.declName irFn)
      (fun irFn c => isLegacyCostedIRLinearRatcheted entry.declName irFn c ||
        isLegacyCostedIRLinearRatcheted entry.declName irFn c)
      fnFuel [] [] callee).isOk = false) :
    (verifyCostedDeclIR lu entry budgetOf fnFuel auditedCosted).isOk = false := by
  unfold verifyCostedDeclIR
  by_cases hDecl : lu.hasForbiddenCustomLowering entry.declName = true
  · simp [hDecl, bind, Except.bind, throw, throwThe, MonadExceptOf.throw,
      Except.isOk, Except.toBool]
  · simp only [hDecl, ↓reduceIte, hRet, Bool.not_true, Bool.false_and, Bool.false_eq_true,
      bind, Except.bind]
    cases checkNoForbiddenCustomLowering lu entry.declName entry.opHelpers.toList with
    | error _ => rfl
    | ok _ =>
      have hPrim : resolvePrimaryIRNames lu entry.declName = [entry.declName] := by
        unfold resolvePrimaryIRNames
        simp [hNoRed, hBase]
      simp only [hPrim, List.isEmpty_cons, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
        hMod, verifyCostedPrimaries, bind, Except.bind]
      by_cases hCtor : (lu.hasForbiddenCustomLowering entry.declName ||
          (lu.verifiedCtorIdxImpl? entry.declName).isSome) = true
      · simp [hCtor, throw, throwThe, MonadExceptOf.throw, Except.isOk, Except.toBool]
      · simp only [hCtor, Bool.false_eq_true, ↓reduceIte, hBase, hVerC]
        split
        · rfl
        · next res hPrimOk =>
          split at hPrimOk
          · cases hPrimOk
          · next st' hChk =>
            have hFail : (Except.ok st' : Except String (OpMemo × IRMetrics)).isOk = false := by
              rw [← hChk]
              unfold checkDeclExternalIR
              apply checkDeclExternalIRBody_rejects_unaudited_intra_fap
              · exact hIntra
              · exact hNotAud
              · cases hEx : extractOpFnAux lu
                    (fun irFn => legacyCostedIRSelfTailBound? entry.declName irFn <|>
                      legacyCostedIRSelfTailBound? entry.declName irFn)
                    (fun irFn c' => isLegacyCostedIRLinearRatcheted entry.declName irFn c' ||
                      isLegacyCostedIRLinearRatcheted entry.declName irFn c')
                    fnFuel [] [] callee with
                | error _ => rfl
                | ok _ => rw [hEx] at hExtractFail; cases hExtractFail
            cases hFail

public theorem verifyCostedDeclIR_returnsCosted_never_skips_erasedThmAux
    (lu : CostedIRLookup) (entry : CostedDeclAudit)
    (budgetOf : ExecPackageBucket → CodecBudgetSpec) (fnFuel : Nat)
    (auditedCosted : Std.TreeMap Name Name nameCmp) (helper : Name)
    (hRet : entry.returnsCosted = true)
    (hMem : helper ∈ entry.opHelpers.toList)
    (hCust : lu.hasForbiddenCustomLowering helper = true) :
    (verifyCostedDeclIR lu entry budgetOf fnFuel auditedCosted).isOk = false :=
  verifyCostedDeclIR_rejects_opHelper_custom_lowering lu entry budgetOf fnFuel auditedCosted
    helper (by simp [hRet]) hMem hCust

public theorem isEnvErasedTheoremAux_rejects_non_erased_type
    (hasCSimp : Name → Bool) (env : Environment) (n : Name)
    (hNonErased : isEnvErasedTypeOrPropDecl env n = false) :
    isEnvErasedTheoremAux hasCSimp env n = false := by
  unfold isEnvErasedTheoremAux
  simp [hNonErased]

public theorem isEnvRegisteredMatcher_of_module_entry
    (env : Environment) (n : Name) (modIdx : ModuleIdx)
    (e : Lean.Meta.Match.Extension.Entry)
    (hMod : env.getModuleIdxFor? n = some modIdx)
    (hMem : e ∈ (Lean.Meta.Match.Extension.extension.getModuleEntries env modIdx).toList)
    (hName : e.name = n) :
    isEnvRegisteredMatcher env n = true := by
  unfold isEnvRegisteredMatcher
  simp only [hMod]
  have hAny :
      (Lean.Meta.Match.Extension.extension.getModuleEntries env modIdx).any
        (fun e => AcornArtifacts.nameEq e.name n) = true := by
    rw [← Array.any_toList]
    exact List.any_eq_true.mpr ⟨e, hMem, (nameEq_iff e.name n).mpr hName⟩
  rw [hAny, Bool.true_or]

public theorem isKernelMatchSplitter_rejects_unregistered
    (hasCSimp : Name → Bool) (env : Environment) (n : Name)
    (hNotMatcher : isEnvRegisteredMatcher env n = false)
    (hNotSparse : Lean.isSparseCasesOn env n = false)
    (hNotLike : Lean.Meta.isMatcherLikeCore env n = false) :
    isKernelMatchSplitter hasCSimp env n = false := by
  unfold isKernelMatchSplitter
  simp [hNotMatcher, hNotSparse, hNotLike]

public theorem verifyCostedDeclIR_empty_primaries_still_checks_variants
    (lu : CostedIRLookup) (entry : CostedDeclAudit)
    (budgetOf : ExecPackageBucket → CodecBudgetSpec) (fnFuel : Nat)
    (auditedCosted : Std.TreeMap Name Name nameCmp) (badVar : Decl)
    (hRet : entry.returnsCosted = true)
    (hEmptyPrim : resolvePrimaryIRNames lu entry.declName = [])
    (hInline : lu.isInlineCompiledPrimitive entry.declName = true)
    (hMod : lu.moduleDecls entry.mod = some #[badVar])
    (hVar : isCompiledVariantOfWith lu.isKernelConst entry.declName (irDeclName badVar) = true)
    (hCustVar : lu.hasForbiddenCustomLowering (irDeclName badVar) = true) :
    (verifyCostedDeclIR lu entry budgetOf fnFuel auditedCosted).isOk = false := by
  unfold verifyCostedDeclIR
  by_cases hDecl : lu.hasForbiddenCustomLowering entry.declName = true
  · simp [hDecl, bind, Except.bind, throw, throwThe, MonadExceptOf.throw,
      Except.isOk, Except.toBool]
  · simp only [hDecl, ↓reduceIte, hRet, Bool.not_true, Bool.false_and, Bool.false_eq_true,
      bind, Except.bind]
    cases checkNoForbiddenCustomLowering lu entry.declName entry.opHelpers.toList with
    | error _ => rfl
    | ok _ =>
      simp [hEmptyPrim, hInline, hMod, verifyCostedPrimaries, verifyCostedModVariants,
        hVar, hCustVar, bind, Except.bind, pure, Except.pure, throw, throwThe,
        MonadExceptOf.throw, Except.isOk, Except.toBool]

public theorem buildEnvCostedIRLookup_verifiedCtorIdxImplExact_eq
    (env : Environment) (admittedSet : NameSet)
    (cIndexes : NameMap CFunctionIndex)
    (staticConstsMap : NameMap (Std.TreeMap String StaticConstCounts compare))
    (modDeclsMap : NameMap (Array Decl)) (fn : Name) :
    (buildEnvCostedIRLookup env admittedSet cIndexes staticConstsMap modDeclsMap).verifiedCtorIdxImplExact?
      fn = verifiedCompilerCtorIdxImpl? (hasCSimpReplacement env) env fn := by
  unfold buildEnvCostedIRLookup
  dsimp only
  exact verifiedCompilerCtorIdxImpl_collect_eq env fn

public theorem buildEnvCostedIRLookup_parentKernelAux_rejects_custom_parent
    (env : Environment) (admittedSet : NameSet)
    (cIndexes : NameMap CFunctionIndex)
    (staticConstsMap : NameMap (Std.TreeMap String StaticConstCounts compare))
    (modDeclsMap : NameMap (Array Decl)) (parent : Name) (seg : String)
    (hCust : hasCustomCompilerLowering env parent = true) :
    (buildEnvCostedIRLookup env admittedSet cIndexes staticConstsMap modDeclsMap).isParentKernelAux
      (.str parent seg) = false := by
  have hWith :
      hasCustomCompilerLoweringWith (hasCSimpReplacementWith (collectImportedCSimpTargets env) env)
        env parent = true := by
    rw [hasCustomCompilerLoweringWith_collect_eq]
    exact hCust
  have hMemCand : parent ∈ irNameAttrCandidates parent :=
    mem_irNameAttrCandidates_direct parent parent (mem_compilerSuffixChainAux_self 8 parent)
  have hAny : hasCustomCompilerLoweringNormalized
      (hasCSimpReplacementWith (collectImportedCSimpTargets env) env) env parent = true := by
    unfold hasCustomCompilerLoweringNormalized
    exact List.any_eq_true.mpr ⟨parent, hMemCand, hWith⟩
  unfold buildEnvCostedIRLookup
  dsimp only
  simp [isEnvParentKernelAux, hAny]

public theorem buildEnvCostedIRLookup_parentKernelAux_rejects_extern_parent
    (env : Environment) (admittedSet : NameSet)
    (cIndexes : NameMap CFunctionIndex)
    (staticConstsMap : NameMap (Std.TreeMap String StaticConstCounts compare))
    (modDeclsMap : NameMap (Array Decl)) (parent : Name) (seg : String)
    (hNoFdecl : match Lean.IR.findEnvDecl env parent with | some (.fdecl ..) => false | _ => true)
    (hNoRedFdecl : match Lean.IR.findEnvDecl env (.str parent "_redArg") with
      | some (.fdecl ..) => false | _ => true) :
    (buildEnvCostedIRLookup env admittedSet cIndexes staticConstsMap modDeclsMap).isParentKernelAux
      (.str parent seg) = false := by
  have h1 : (match Lean.IR.findEnvDecl env parent with | some (.fdecl ..) => true | _ => false) =
      false := by
    cases hP : Lean.IR.findEnvDecl env parent with
    | none => rfl
    | some d =>
      cases d with
      | fdecl _ _ _ _ _ => rw [hP] at hNoFdecl; cases hNoFdecl
      | extern _ _ _ _ => rfl
  have h2 : (match Lean.IR.findEnvDecl env (.str parent "_redArg") with
      | some (.fdecl ..) => true | _ => false) = false := by
    cases hR : Lean.IR.findEnvDecl env (.str parent "_redArg") with
    | none => rfl
    | some d =>
      cases d with
      | fdecl _ _ _ _ _ => rw [hR] at hNoRedFdecl; cases hNoRedFdecl
      | extern _ _ _ _ => rfl
  unfold buildEnvCostedIRLookup
  dsimp only
  simp [isEnvParentKernelAux]
  intro _ _ _
  exact ⟨h1, h2⟩

public theorem extractOpFnAux_rejects_verifiedCtorIdxImpl
    (lu : CostedIRLookup) (allowSelf : Name → Option Nat) (allowLin : Name → Name → Bool)
    (fnFuel : Nat) (stack : List Name) (memo : OpMemo) (fn : Name)
    (hCtor : (lu.verifiedCtorIdxImpl? fn).isSome = true) :
    (extractOpFnAux lu allowSelf allowLin fnFuel stack memo fn).isOk = false := by
  cases fnFuel with
  | zero => rfl
  | succ k =>
    unfold extractOpFnAux
    simp [hCtor, bind, Except.bind, throw, throwThe, MonadExceptOf.throw, Except.isOk, Except.toBool]

public theorem resolveExactCtorIdxRedirect_eq_none_of_nonExact
    (lu : CostedIRLookup) (helper : Name)
    (hNoExact : ∀ impl, lu.verifiedCtorIdxImplExact? helper = some impl →
      impl ≠ .str helper "_impl") :
    resolveExactCtorIdxRedirect? lu helper = none := by
  unfold resolveExactCtorIdxRedirect?
  cases helper with
  | anonymous => rfl
  | num _ _ => rfl
  | str p s =>
    by_cases hs : s = "ctorIdx"
    · subst hs
      cases hEx : lu.verifiedCtorIdxImplExact? (.str p "ctorIdx") with
      | none => rfl
      | some impl =>
        have hNe : impl ≠ .str (.str p "ctorIdx") "_impl" := hNoExact impl hEx
        have hEqF : AcornArtifacts.nameEq impl (.str (.str p "ctorIdx") "_impl") = false := by
          cases hB : AcornArtifacts.nameEq impl (.str (.str p "ctorIdx") "_impl") with
          | false => rfl
          | true => exact False.elim (hNe ((nameEq_iff _ _).mp hB))
        simp [hEqF]
    · simp [hs]

private theorem verifyCostedOpHelpers_rejects_mem_nonExact_ctorIdx
    (lu : CostedIRLookup) (declName ratchetOwner : Name)
    (allowSelf : Name → Option Nat) (allowLin : Name → Name → Bool)
    (budget : CodecBudgetSpec) (fnFuel : Nat) (helper : Name)
    (hRedir : resolveExactCtorIdxRedirect? lu helper = none)
    (hHelperFails :
      (resolvePrimaryIRNames lu helper = [] ∧
        lu.isInlineCompiledPrimitive helper = false ∧
        lu.isErasedTheoremAux helper = false ∧
        lu.isParentKernelAux helper = false) ∨
      (lu.findIRDecl (.str helper "_redArg") = none ∧
        (lu.findIRDecl helper).isSome = true ∧
        ∀ memo, (extractOpFnAux lu allowSelf allowLin fnFuel [] memo helper).isOk = false)) :
    ∀ (helpers : List Name) (memo : OpMemo) (maxM : IRMetrics) (opC selfE linE : Nat),
      helper ∈ helpers →
      (verifyCostedOpHelpers lu declName ratchetOwner allowSelf allowLin budget fnFuel
        helpers memo maxM opC selfE linE).isOk = false
  | [], _, _, _, _, _, hMem => by cases hMem
  | h :: rest, memo, maxM, opC, selfE, linE, hMem => by
    cases hMem with
    | head =>
      unfold verifyCostedOpHelpers
      simp only [hRedir]
      rcases hHelperFails with ⟨hEmpty, hInline, hErased, hParent⟩ | ⟨hNoRed, hBase, hExtFail⟩
      · simp [hEmpty, hInline, hErased, hParent, throw, throwThe, MonadExceptOf.throw,
          Except.isOk, Except.toBool]
      · have hTargets : resolvePrimaryIRNames lu helper = [helper] := by
          unfold resolvePrimaryIRNames
          simp [hNoRed, hBase]
        have hF := hExtFail memo
        cases hEx : extractOpFnAux lu allowSelf allowLin fnFuel [] memo helper with
        | ok _ => rw [hEx] at hF; cases hF
        | error msg =>
          simp [hTargets, verifyCostedHelperTargets, hEx, bind, Except.bind, throw, throwThe,
            MonadExceptOf.throw, Except.isOk, Except.toBool]
    | tail _ hTail =>
      unfold verifyCostedOpHelpers
      cases resolveExactCtorIdxRedirect? lu h with
      | some implName =>
        dsimp only
        by_cases hE : (resolvePrimaryIRNames lu implName).isEmpty = true
        · simp only [hE, ↓reduceIte]
          exact verifyCostedOpHelpers_rejects_mem_nonExact_ctorIdx lu declName ratchetOwner
            allowSelf allowLin budget fnFuel helper hRedir hHelperFails rest _ _ _ _ _ hTail
        · simp only [hE, bind, Except.bind]
          cases verifyCostedImplTargets lu declName budget fnFuel
              (resolvePrimaryIRNames lu implName) memo maxM with
          | error _ => rfl
          | ok p =>
            rcases p with ⟨memo', maxM'⟩
            exact verifyCostedOpHelpers_rejects_mem_nonExact_ctorIdx lu declName ratchetOwner
              allowSelf allowLin budget fnFuel helper hRedir hHelperFails rest memo' maxM'
              _ _ _ hTail
      | none =>
        dsimp only
        by_cases hE : (resolvePrimaryIRNames lu h).isEmpty = true
        · simp only [hE, ↓reduceIte]
          by_cases hI : lu.isInlineCompiledPrimitive h = true
          · simp only [hI, ↓reduceIte]
            exact verifyCostedOpHelpers_rejects_mem_nonExact_ctorIdx lu declName ratchetOwner
              allowSelf allowLin budget fnFuel helper hRedir hHelperFails rest _ _ _ _ _ hTail
          · simp only [hI]
            by_cases hEP : (lu.isErasedTheoremAux h || lu.isParentKernelAux h) = true
            · simp only [hEP, ↓reduceIte]
              exact verifyCostedOpHelpers_rejects_mem_nonExact_ctorIdx lu declName ratchetOwner
                allowSelf allowLin budget fnFuel helper hRedir hHelperFails rest _ _ _ _ _ hTail
            · simp [hEP, throw, throwThe, MonadExceptOf.throw, Except.isOk, Except.toBool]
        · simp only [hE, bind, Except.bind]
          cases verifyCostedHelperTargets lu declName ratchetOwner allowSelf allowLin budget
              fnFuel (resolvePrimaryIRNames lu h) memo maxM false false with
          | error _ => rfl
          | ok p =>
            rcases p with ⟨memo', maxM', _, _⟩
            exact verifyCostedOpHelpers_rejects_mem_nonExact_ctorIdx lu declName ratchetOwner
              allowSelf allowLin budget fnFuel helper hRedir hHelperFails rest memo' maxM'
              _ _ _ hTail

public theorem verifyCostedDeclIR_never_redirects_nonExact_ctorIdx
    (lu : CostedIRLookup) (entry : CostedDeclAudit)
    (budgetOf : ExecPackageBucket → CodecBudgetSpec) (fnFuel : Nat)
    (auditedCosted : Std.TreeMap Name Name nameCmp) (helper : Name)
    (hMem : helper ∈ entry.opHelpers.toList)
    (hNotSkip : entry.returnsCosted = true ∨ lu.isErasedTheoremAux entry.declName = false)
    (hNoExact : ∀ impl, lu.verifiedCtorIdxImplExact? helper = some impl →
      impl ≠ .str helper "_impl")
    (hHelperFails :
      (resolvePrimaryIRNames lu helper = [] ∧
        lu.isInlineCompiledPrimitive helper = false ∧
        lu.isErasedTheoremAux helper = false ∧
        lu.isParentKernelAux helper = false) ∨
      (lu.findIRDecl (.str helper "_redArg") = none ∧
        (lu.findIRDecl helper).isSome = true ∧
        ∀ allowS allowL memo,
          (extractOpFnAux lu allowS allowL fnFuel [] memo helper).isOk = false)) :
    (verifyCostedDeclIR lu entry budgetOf fnFuel auditedCosted).isOk = false := by
  have hRedir : resolveExactCtorIdxRedirect? lu helper = none :=
    resolveExactCtorIdxRedirect_eq_none_of_nonExact lu helper hNoExact
  unfold verifyCostedDeclIR
  by_cases hDecl : lu.hasForbiddenCustomLowering entry.declName = true
  · simp [hDecl, bind, Except.bind, throw, throwThe, MonadExceptOf.throw,
      Except.isOk, Except.toBool]
  · have hNotErasedCond :
        (!entry.returnsCosted && (resolvePrimaryIRNames lu entry.declName).isEmpty &&
          lu.isErasedTheoremAux entry.declName) = false := by
      rcases hNotSkip with hR | hE
      · simp [hR]
      · simp [hE]
    simp only [hDecl, Bool.false_eq_true, ↓reduceIte, hNotErasedCond, bind, Except.bind]
    cases checkNoForbiddenCustomLowering lu entry.declName entry.opHelpers.toList with
    | error _ => rfl
    | ok _ =>
      dsimp only
      have hFinish :
          ∀ (ratchetOwner0 : Name) (allowS : Name → Option Nat) (allowL : Name → Name → Bool)
            (memo0 : OpMemo) (maxM0 : IRMetrics) (variantsChecked declChecked : Nat),
          (Except.bind
            (verifyCostedOpHelpers lu entry.declName ratchetOwner0 allowS allowL
              (budgetOf entry.bucket) fnFuel entry.opHelpers.toList memo0 maxM0 0 0 0)
            fun p =>
              Except.ok ({
                costedDeclsVerified := declChecked
                costedVariantsVerified := variantsChecked
                opHelpersVerified := p.2.2.1
                ratchetedSelfTailEdges := p.2.2.2.1
                ratchetedLinearEdges := p.2.2.2.2
                maxOpIrOps := p.2.1.irOps
                maxOpHeapObjects := p.2.1.heapObjects
                maxOpHeapBytes := p.2.1.heapBytes
                maxOpClosureAllocs := p.2.1.closureAllocs
                maxOpIndirectCalls := p.2.1.indirectCalls
                maxOpBoxAllocs := p.2.1.boxAllocs
              } : CostedIRSummary)).isOk = false := by
        intro ratchetOwner0 allowS allowL memo0 maxM0 variantsChecked declChecked
        have hOpErr :
            (verifyCostedOpHelpers lu entry.declName ratchetOwner0 allowS allowL
              (budgetOf entry.bucket) fnFuel entry.opHelpers.toList memo0 maxM0 0 0 0).isOk =
              false := by
          apply verifyCostedOpHelpers_rejects_mem_nonExact_ctorIdx lu entry.declName ratchetOwner0
            allowS allowL (budgetOf entry.bucket) fnFuel helper hRedir _ entry.opHelpers.toList
            memo0 maxM0 0 0 0 hMem
          rcases hHelperFails with hM | ⟨hNoRed, hBase, hExt⟩
          · exact Or.inl hM
          · exact Or.inr ⟨hNoRed, hBase, fun memo => hExt allowS allowL memo⟩
        cases hOps : verifyCostedOpHelpers lu entry.declName ratchetOwner0 allowS allowL
            (budgetOf entry.bucket) fnFuel entry.opHelpers.toList memo0 maxM0 0 0 0 with
        | error _ => rfl
        | ok _ => rw [hOps] at hOpErr; cases hOpErr
      cases hRet : entry.returnsCosted with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, pure, Except.pure]
        exact hFinish _ _ _ [] IRMetrics.zero 0 0
      | true =>
        simp only [↓reduceIte]
        split
        · rfl
        · cases hMod : lu.moduleDecls entry.mod with
          | none => rfl
          | some modDecls =>
            dsimp only
            cases verifyCostedPrimaries lu entry.mod _ _ _
                (resolvePrimaryIRNames lu entry.declName) [] 0 ([], IRMetrics.zero) with
            | error _ => rfl
            | ok p1 =>
              rcases p1 with ⟨verifiedNames, count1, st1⟩
              dsimp only
              cases verifyCostedModVariants lu entry.mod entry.declName _ _ _
                  modDecls.toList verifiedNames count1 st1 with
              | error _ => rfl
              | ok p2 =>
                rcases p2 with ⟨_, count2, memo', declMax'⟩
                simp only [pure, Except.pure]
                exact hFinish _ _ _ memo' declMax' count2 _

end AcornNativeRuntimeResources
