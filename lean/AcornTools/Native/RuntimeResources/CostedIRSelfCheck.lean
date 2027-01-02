module

public import Lean.Compiler.IR.Basic
public import Std.Data.TreeMap.Basic
public import AcornTools.Native.RuntimeResources.Metrics
public import AcornTools.Native.RuntimeResources.CEmit
public import AcornTools.Native.RuntimeResources.StaticConsts
public import AcornTools.Native.RuntimeResources.Policy
public import AcornTools.Native.RuntimeResources.CostedCheck
public import AcornTools.Native.RuntimeResources.Costed
public import AcornTools.Native.RuntimeResources.CostedIR
public import AcornTools.Artifacts

namespace AcornNativeRuntimeResources
open Lean Lean.IR

@[expose] public def mkVar (n : Nat) : VarId := ⟨n⟩
@[expose] public def mkJp (n : Nat) : JoinPointId := ⟨n⟩
@[expose] public def mkParam (n : Nat) (ty : IRType := .object) : Param := ⟨⟨n⟩, false, ty⟩
@[expose] public def mkHeapCtor (size : Nat := 2) : CtorInfo := ⟨`Test.Pair.mk, 0, size, 0, 0⟩
@[expose] public def mkScalarCtor : CtorInfo := ⟨`Bool.true, 1, 0, 0, 0⟩

@[expose] public def mkFDecl (name : Name) (body : FnBody)
    (params : Array Param := #[mkParam 0]) : Decl :=
  .fdecl name params .object body { maxVar := 8, maxJp := 8 }

@[expose] public def mkExternDecl (name : Name) : Decl :=
  .extern name #[mkParam 0] .object ⟨[]⟩

@[expose] public def mkConstRetBody : FnBody :=
  .ret (.var (mkVar 0))

@[expose] public def mkHeapCtorBody (size : Nat := 2) : FnBody :=
  .vdecl (mkVar 1) .object (.ctor (mkHeapCtor size) #[.var (mkVar 0), .var (mkVar 0)])
    (.ret (.var (mkVar 1)))

@[expose] public def mkLookup (decls : List (Name × Decl)) (intra : List Name)
    (modDecls : List (Name × Array Decl) := [])
    (verifyC : Name → Decl → Except String CVerifyStatus := fun n _ => .ok (.fnVerified (formatName n)))
    (inlinePrims : List Name := [])
    (parentAux : List Name := [])
    (erasedThmAux : List Name := [])
    (forbiddenCustom : List Name := [])
    (ctorIdxImpls : List (Name × Name) := [])
    (costedCombinators : List Name := [])
    (kernelConsts : List Name := []) : CostedIRLookup where
  findIRDecl := fun fn => (decls.find? fun (k, _) => AcornArtifacts.nameEq k fn).map Prod.snd
  isIntraClosure := fun fn => intra.any (AcornArtifacts.nameEq · fn)
  isAllowedExternalIR := isAllowedO1ExternalIRCore
  isInlineCompiledPrimitive := fun fn => inlinePrims.any (AcornArtifacts.nameEq · fn)
  isErasedTheoremAux := fun fn => erasedThmAux.any (AcornArtifacts.nameEq · fn)
  isParentKernelAux := fun fn => parentAux.any (AcornArtifacts.nameEq · fn)
  hasForbiddenCustomLowering := fun fn =>
    (irNameAttrCandidates fn).any fun cand => forbiddenCustom.any (AcornArtifacts.nameEq · cand)
  verifiedCtorIdxImpl? := fun fn =>
    (irNameAttrCandidates fn).findSome? fun cand =>
      (ctorIdxImpls.find? fun (k, _) => AcornArtifacts.nameEq k cand).map Prod.snd
  verifiedCtorIdxImplExact? := fun fn =>
    (ctorIdxImpls.find? fun (k, _) => AcornArtifacts.nameEq k fn).map Prod.snd
  isCostedCombinator := fun fn => costedCombinators.any (AcornArtifacts.nameEq · fn)
  declOwnerMod? := fun fn =>
    (modDecls.find? fun (_, ds) => ds.toList.any fun d => AcornArtifacts.nameEq (irDeclName d) fn).map Prod.fst
  isKernelConst := fun fn => kernelConsts.any (AcornArtifacts.nameEq · fn)
  moduleDecls := fun mod => (modDecls.find? fun (k, _) => AcornArtifacts.nameEq k mod).map Prod.snd
  verifyDeclC := verifyC

public theorem selfCheck_costedIR_missing_and_extern :
    let dCosted := mkFDecl `Test.stepCosted mkConstRetBody
    let dExt := mkExternDecl `Test.extOp
    let dCallsExt := mkFDecl `Test.wrapExt
      (.vdecl (mkVar 1) .object (.fap `Test.extOp #[.var (mkVar 0)]) (.ret (.var (mkVar 1))))
    let dWrongName := mkFDecl `Test.otherName mkConstRetBody
    let luMissingCosted := mkLookup [] []
    let eCosted : CostedDeclAudit := {
      mod := `Test.Mod, bucket := .primitivesExec, declName := `Test.stepCosted,
      returnsCosted := true, opHelpers := #[]
    }
    let luMissingHelper := mkLookup [(`Test.stepCosted, dCosted)] [`Test.stepCosted]
      [(`Test.Mod, #[dCosted])]
    let eMissingHelper : CostedDeclAudit := {
      mod := `Test.Mod, bucket := .primitivesExec, declName := `Test.stepCosted,
      returnsCosted := true, opHelpers := #[`Test.missingHelper]
    }
    let luExternCosted := mkLookup [(`Test.extOp, dExt)] [`Test.extOp] [(`Test.Mod, #[dExt])]
      (fun n d => verifyIRDeclAgainstCEmit (formatName n) (formatName n) d
        (some {}) false {})
    let eExternCosted : CostedDeclAudit := {
      mod := `Test.Mod, bucket := .primitivesExec, declName := `Test.extOp,
      returnsCosted := true, opHelpers := #[]
    }
    let luExternHelper := mkLookup
      [(`Test.stepCosted, dCosted), (`Test.extOp, dExt), (`Test.wrapExt, dCallsExt)]
      [`Test.stepCosted, `Test.extOp, `Test.wrapExt]
      [(`Test.Mod, #[dCosted, dExt, dCallsExt])]
    let eExternDirect : CostedDeclAudit := {
      mod := `Test.Mod, bucket := .primitivesExec, declName := `Test.stepCosted,
      returnsCosted := true, opHelpers := #[`Test.extOp]
    }
    let eExternTransitive : CostedDeclAudit := {
      mod := `Test.Mod, bucket := .primitivesExec, declName := `Test.stepCosted,
      returnsCosted := true, opHelpers := #[`Test.wrapExt]
    }
    let luMismatchedName := mkLookup
      [(`Test.stepCosted, dCosted), (`Test.badKey, dWrongName)]
      [`Test.stepCosted, `Test.badKey]
      [(`Test.Mod, #[dCosted])]
    let eMismatchedName : CostedDeclAudit := {
      mod := `Test.Mod, bucket := .primitivesExec, declName := `Test.stepCosted,
      returnsCosted := true, opHelpers := #[`Test.badKey]
    }
    let luInlinePrim := mkLookup [(`Test.stepCosted, dCosted)] [`Test.stepCosted]
      [(`Test.Mod, #[dCosted])]
      (fun n _ => .ok (.fnVerified (formatName n)))
      [`Test.inlineProj]
    let eInlinePrim : CostedDeclAudit := {
      mod := `Test.Mod, bucket := .primitivesExec, declName := `Test.stepCosted,
      returnsCosted := true, opHelpers := #[`Test.inlineProj]
    }
    (verifyCostedDeclIR luMissingCosted eCosted).isOk = false ∧
    (verifyCostedDeclIR luMissingHelper eMissingHelper).isOk = false ∧
    (verifyCostedDeclIR luExternCosted eExternCosted).isOk = false ∧
    (verifyCostedDeclIR luExternHelper eExternDirect).isOk = false ∧
    (verifyCostedDeclIR luExternHelper eExternTransitive).isOk = false ∧
    (verifyCostedDeclIR luMismatchedName eMismatchedName).isOk = false ∧
    (verifyCostedDeclIR luInlinePrim eInlinePrim).isOk = true := by
  decide

public theorem selfCheck_costedIR_c_correspondence :
    let dCtor := mkFDecl `Test.mkPair (mkHeapCtorBody 2)
    let dClos := mkFDecl `Test.mkClos
      (.vdecl (mkVar 1) .object (.pap `Test.leaf #[.var (mkVar 0)]) (.ret (.var (mkVar 1))))
    let dApply := mkFDecl `Test.doApply
      (.vdecl (mkVar 1) .object (.ap (mkVar 0) #[.var (mkVar 0)]) (.ret (.var (mkVar 1))))
    let dBox := mkFDecl `Test.doBox
      (.vdecl (mkVar 1) .object (.box .uint64 (mkVar 0)) (.ret (.var (mkVar 1))))
    let dConstCtor := mkFDecl `Test.staticPair (mkHeapCtorBody 1) #[]
    let dConstScalar := mkFDecl `Test.staticZero
      (.vdecl (mkVar 0) .object (.ctor mkScalarCtor #[]) (.ret (.var (mkVar 0)))) #[]
    let dExt := mkExternDecl `Test.extFn
    let staticOk : Std.TreeMap String StaticConstCounts compare :=
      ({} : Std.TreeMap String StaticConstCounts compare).insert "Test_staticPair"
        { ctorObjs := 1, closureObjs := 0 }
    let staticBad : Std.TreeMap String StaticConstCounts compare :=
      ({} : Std.TreeMap String StaticConstCounts compare).insert "Test_staticPair"
        { ctorObjs := 2, closureObjs := 0 }
    let dBase := mkFDecl `Test.fnCosted mkConstRetBody
    let dLam := mkFDecl `Test.fnCosted._lam_0 (mkHeapCtorBody 2)
    let luBadVariant := mkLookup
      [(`Test.fnCosted, dBase), (`Test.fnCosted._lam_0, dLam)]
      [`Test.fnCosted, `Test.fnCosted._lam_0]
      [(`Test.Mod, #[dBase, dLam])]
      (fun n d =>
        if AcornArtifacts.nameEq n `Test.fnCosted then
          verifyIRDeclAgainstCEmit "l_Test_fnCosted" "Test_fnCosted" d (some {}) false {}
        else
          verifyIRDeclAgainstCEmit "l_Test_fnCosted_lam0" "Test_fnCosted_lam0" d
            (some { allocCtor := 0 }) false {})
    let eVariant : CostedDeclAudit := {
      mod := `Test.Mod, bucket := .primitivesExec, declName := `Test.fnCosted,
      returnsCosted := true, opHelpers := #[]
    }
    let isStatus (r : Except String CVerifyStatus) (expected : CVerifyStatus) : Bool :=
      match r, expected with
      | .ok (.fnVerified a), .fnVerified b => a == b
      | .ok (.staticConstVerified a), .staticConstVerified b => a == b
      | .ok (.zeroAllocScalarConst a), .zeroAllocScalarConst b => a == b
      | _, _ => false
    (verifyIRDeclAgainstCEmit "l_ext" "ext" dExt (some {}) false {}).isOk = false ∧
    isStatus (verifyIRDeclAgainstCEmit "l_ctor" "ctor" dCtor (some { allocCtor := 1 }) false {})
      (.fnVerified "l_ctor") = true ∧
    (verifyIRDeclAgainstCEmit "l_ctor" "ctor" dCtor (some { allocCtor := 2 }) false {}).isOk = false ∧
    (verifyIRDeclAgainstCEmit "l_ctor" "ctor" dCtor (some { allocCtor := 0 }) false {}).isOk = false ∧
    (verifyIRDeclAgainstCEmit "l_ctor" "ctor" dCtor none false {}).isOk = false ∧
    (verifyIRDeclAgainstCEmit "l_ctor" "ctor" dCtor none true {}).isOk = false ∧
    isStatus (verifyIRDeclAgainstCEmit "l_clos" "clos" dClos (some { allocClosure := 1 }) false {})
      (.fnVerified "l_clos") = true ∧
    (verifyIRDeclAgainstCEmit "l_clos" "clos" dClos (some { allocClosure := 2 }) false {}).isOk = false ∧
    isStatus (verifyIRDeclAgainstCEmit "l_app" "app" dApply (some { indirectApply := 1 }) false {})
      (.fnVerified "l_app") = true ∧
    (verifyIRDeclAgainstCEmit "l_app" "app" dApply (some { indirectApply := 0 }) false {}).isOk = false ∧
    isStatus (verifyIRDeclAgainstCEmit "l_box" "box" dBox (some { heapBox := 1 }) false {})
      (.fnVerified "l_box") = true ∧
    (verifyIRDeclAgainstCEmit "l_box" "box" dBox (some { heapBox := 0 }) false {}).isOk = false ∧
    isStatus (verifyIRDeclAgainstCEmit "l_sp" "Test_staticPair" dConstCtor none false staticOk)
      (.staticConstVerified "l_sp") = true ∧
    (verifyIRDeclAgainstCEmit "l_sp" "Test_staticPair" dConstCtor none false staticBad).isOk = false ∧
    (verifyIRDeclAgainstCEmit "l_sp" "Test_staticPair" dConstCtor none true staticOk).isOk = false ∧
    isStatus (verifyIRDeclAgainstCEmit "l_sz" "Test_staticZero" dConstScalar none false {})
      (.zeroAllocScalarConst "l_sz") = true ∧
    (verifyCostedDeclIR luBadVariant eVariant).isOk = false := by
  decide

public theorem selfCheck_costedIR_recursion_and_cycles :
    let dSelfTail := mkFDecl `Test.selfTail
      (.vdecl (mkVar 1) .object (.fap `Test.selfTail #[.var (mkVar 0)]) (.ret (.var (mkVar 1))))
    let dSelfNonTail := mkFDecl `Test.selfNonTail
      (.vdecl (mkVar 1) .object (.fap `Test.selfNonTail #[.var (mkVar 0)])
        (.vdecl (mkVar 2) .object (.ctor (mkHeapCtor 1) #[.var (mkVar 1)])
          (.ret (.var (mkVar 2)))))
    let dWrapSelf := mkFDecl `Test.wrapSelf
      (.vdecl (mkVar 1) .object (.fap `Test.selfTail #[.var (mkVar 0)]) (.ret (.var (mkVar 1))))
    let dPapSelf := mkFDecl `Test.papSelf
      (.vdecl (mkVar 1) .object (.pap `Test.papSelf #[.var (mkVar 0)]) (.ret (.var (mkVar 1))))
    let dMutA := mkFDecl `Test.mutA
      (.vdecl (mkVar 1) .object (.fap `Test.mutB #[.var (mkVar 0)]) (.ret (.var (mkVar 1))))
    let dMutB := mkFDecl `Test.mutB
      (.vdecl (mkVar 1) .object (.fap `Test.mutA #[.var (mkVar 0)]) (.ret (.var (mkVar 1))))
    let dTriA := mkFDecl `Test.triA
      (.vdecl (mkVar 1) .object (.fap `Test.triB #[.var (mkVar 0)]) (.ret (.var (mkVar 1))))
    let dTriB := mkFDecl `Test.triB
      (.vdecl (mkVar 1) .object (.fap `Test.triC #[.var (mkVar 0)]) (.ret (.var (mkVar 1))))
    let dTriC := mkFDecl `Test.triC
      (.vdecl (mkVar 1) .object (.fap `Test.triA #[.var (mkVar 0)]) (.ret (.var (mkVar 1))))
    let dPapMutA := mkFDecl `Test.papMutA
      (.vdecl (mkVar 1) .object (.pap `Test.papMutB #[.var (mkVar 0)]) (.ret (.var (mkVar 1))))
    let dPapMutB := mkFDecl `Test.papMutB
      (.vdecl (mkVar 1) .object (.fap `Test.papMutA #[.var (mkVar 0)]) (.ret (.var (mkVar 1))))
    let dBadJmp := mkFDecl `Test.badJmp (.jmp (mkJp 0) #[])
    let dBadJmpArity := mkFDecl `Test.badJmpArity
      (.jdecl (mkJp 0) #[mkParam 1] mkConstRetBody (.jmp (mkJp 0) #[]))
    let dLeaf := mkFDecl `Test.dagD (mkHeapCtorBody 1)
    let dDagB := mkFDecl `Test.dagB
      (.vdecl (mkVar 1) .object (.fap `Test.dagD #[.var (mkVar 0)]) (.ret (.var (mkVar 1))))
    let dDagC := mkFDecl `Test.dagC
      (.vdecl (mkVar 1) .object (.fap `Test.dagD #[.var (mkVar 0)]) (.ret (.var (mkVar 1))))
    let dDagA := mkFDecl `Test.dagA
      (.vdecl (mkVar 1) .object (.fap `Test.dagB #[.var (mkVar 0)])
        (.vdecl (mkVar 2) .object (.fap `Test.dagC #[.var (mkVar 1)])
          (.ret (.var (mkVar 2)))))
    let allDecls := [
      (`Test.selfTail, dSelfTail), (`Test.selfNonTail, dSelfNonTail),
      (`Test.wrapSelf, dWrapSelf), (`Test.papSelf, dPapSelf),
      (`Test.mutA, dMutA), (`Test.mutB, dMutB),
      (`Test.triA, dTriA), (`Test.triB, dTriB), (`Test.triC, dTriC),
      (`Test.papMutA, dPapMutA), (`Test.papMutB, dPapMutB),
      (`Test.badJmp, dBadJmp), (`Test.badJmpArity, dBadJmpArity),
      (`Test.dagD, dLeaf), (`Test.dagB, dDagB), (`Test.dagC, dDagC), (`Test.dagA, dDagA)
    ]
    let lu := mkLookup allDecls (allDecls.map Prod.fst)
    (extractTransitiveOpMetrics lu 64 `Test.selfTail).isOk = false ∧
    (extractTransitiveOpMetrics lu 64 `Test.selfNonTail).isOk = false ∧
    (extractTransitiveOpMetrics lu 64 `Test.wrapSelf).isOk = false ∧
    (extractTransitiveOpMetrics lu 64 `Test.papSelf).isOk = false ∧
    (extractTransitiveOpMetrics lu 64 `Test.mutA).isOk = false ∧
    (extractTransitiveOpMetrics lu 64 `Test.triA).isOk = false ∧
    (extractTransitiveOpMetrics lu 64 `Test.papMutA).isOk = false ∧
    (extractTransitiveOpMetrics lu 64 `Test.badJmp).isOk = false ∧
    (extractTransitiveOpMetrics lu 64 `Test.badJmpArity).isOk = false ∧
    (match extractTransitiveOpMetrics lu 64 `Test.dagA with
     | .ok m => m.heapObjects == 2 && m.heapBytes == 32 && m.irOps == 11
     | .error _ => false) = true := by
  decide

public theorem selfCheck_costedIR_budgets_and_multiplicity :
    let dCosted := mkFDecl `Acorn.Or3.cleanCosted mkConstRetBody
    let dUnit := mkFDecl `Acorn.Or3.allocOne (mkHeapCtorBody 2)
    let dTwice := mkFDecl `Acorn.Or3.allocTwice
      (.vdecl (mkVar 1) .object (.fap `Acorn.Or3.allocOne #[.var (mkVar 0)])
        (.vdecl (mkVar 2) .object (.fap `Acorn.Or3.allocOne #[.var (mkVar 1)])
          (.ret (.var (mkVar 2)))))
    let dBranch := mkFDecl `Acorn.Or3.branchOp
      (.case `Bool (mkVar 0) .uint8 #[
        .ctor mkScalarCtor mkConstRetBody,
        .default (.vdecl (mkVar 1) .object (.fap `Acorn.Or3.allocOne #[.var (mkVar 0)])
          (.ret (.var (mkVar 1))))
      ])
    let dClos := mkFDecl `Acorn.Or3.closOp
      (.vdecl (mkVar 1) .object (.pap `Nat.add #[.var (mkVar 0)]) (.ret (.var (mkVar 1))))
    let dInd := mkFDecl `Acorn.Or3.indOp
      (.vdecl (mkVar 1) .object (.ap (mkVar 0) #[.var (mkVar 0)]) (.ret (.var (mkVar 1))))
    let dBox := mkFDecl `Acorn.Or3.boxOp
      (.vdecl (mkVar 1) .object (.box .uint64 (mkVar 0)) (.ret (.var (mkVar 1))))
    let dLinear := mkFDecl `Acorn.Or3.badLinear
      (.vdecl (mkVar 1) .object (.fap `Array.replicate #[.var (mkVar 0)]) (.ret (.var (mkVar 1))))
    let dPowTail := mkFDecl `Acorn.Portable.powLoopWord
      (.case `Bool (mkVar 0) .uint8 #[
        .ctor mkScalarCtor mkConstRetBody,
        .default (.vdecl (mkVar 1) .object
          (.fap `Acorn.Portable.powLoopWord #[.var (mkVar 0)])
          (.ret (.var (mkVar 1))))
      ])
    let dPowNonTail := mkFDecl `Acorn.Portable.powLoopWord
      (.vdecl (mkVar 1) .object (.fap `Acorn.Portable.powLoopWord #[.var (mkVar 0)])
        (.vdecl (mkVar 2) .object (.ctor (mkHeapCtor 1) #[.var (mkVar 1)])
          (.ret (.var (mkVar 2)))))
    let dLegacyCosted := mkFDecl `Acorn.Features.Controller.smdpStepCosted mkConstRetBody
    let allClean := [
      (`Acorn.Or3.cleanCosted, dCosted), (`Acorn.Or3.allocOne, dUnit),
      (`Acorn.Or3.allocTwice, dTwice), (`Acorn.Or3.branchOp, dBranch),
      (`Acorn.Or3.closOp, dClos), (`Acorn.Or3.indOp, dInd),
      (`Acorn.Or3.boxOp, dBox), (`Acorn.Or3.badLinear, dLinear),
      (`Acorn.Portable.powLoopWord, dPowTail),
      (`Acorn.Features.Controller.smdpStepCosted, dLegacyCosted)
    ]
    let lu := mkLookup allClean (allClean.map Prod.fst)
      [(`Acorn.Or3, #[dCosted]), (`Acorn.Features.Controller, #[dLegacyCosted])]
    let luNonTailPow := mkLookup
      [(`Acorn.Features.Controller.smdpStepCosted, dLegacyCosted),
       (`Acorn.Portable.powLoopWord, dPowNonTail)]
      [`Acorn.Features.Controller.smdpStepCosted, `Acorn.Portable.powLoopWord]
      [(`Acorn.Features.Controller, #[dLegacyCosted])]
    let mkEntry (d : Name) (h : Name) : CostedDeclAudit := {
      mod := if AcornArtifacts.nameEq d `Acorn.Or3.cleanCosted then `Acorn.Or3
        else `Acorn.Features.Controller,
      bucket := .primitivesExec, declName := d, returnsCosted := true, opHelpers := #[h]
    }
    let bSingle : CodecBudgetSpec := ⟨10, 1, 32, 0, 0, 0⟩
    let bOpsTight : CodecBudgetSpec := ⟨1, 10, 256, 10, 10, 10⟩
    let bObjTight : CodecBudgetSpec := ⟨64, 0, 256, 10, 10, 10⟩
    let bBytesTight : CodecBudgetSpec := ⟨64, 10, 16, 10, 10, 10⟩
    let bClosTight : CodecBudgetSpec := ⟨64, 10, 256, 0, 10, 10⟩
    let bIndTight : CodecBudgetSpec := ⟨64, 10, 256, 10, 0, 10⟩
    let bBoxTight : CodecBudgetSpec := ⟨64, 10, 256, 10, 10, 0⟩
    let bBranchExact : CodecBudgetSpec := ⟨5, 1, 24, 0, 0, 0⟩
    let bBranchTooLow : CodecBudgetSpec := ⟨4, 1, 24, 0, 0, 0⟩
    let bPowTooLow : CodecBudgetSpec := ⟨98, 0, 0, 0, 0, 0⟩
    let bPowExact : CodecBudgetSpec := ⟨99, 0, 0, 0, 0, 0⟩
    (verifyCostedDeclIR lu (mkEntry `Acorn.Or3.cleanCosted `Acorn.Or3.allocOne)
      (fun _ => bSingle)).isOk = true ∧
    (verifyCostedDeclIR lu (mkEntry `Acorn.Or3.cleanCosted `Acorn.Or3.allocTwice)
      (fun _ => bSingle)).isOk = false ∧
    (verifyCostedDeclIR lu (mkEntry `Acorn.Or3.cleanCosted `Acorn.Or3.allocOne)
      (fun _ => bOpsTight)).isOk = false ∧
    (verifyCostedDeclIR lu (mkEntry `Acorn.Or3.cleanCosted `Acorn.Or3.allocOne)
      (fun _ => bObjTight)).isOk = false ∧
    (verifyCostedDeclIR lu (mkEntry `Acorn.Or3.cleanCosted `Acorn.Or3.allocOne)
      (fun _ => bBytesTight)).isOk = false ∧
    (verifyCostedDeclIR lu (mkEntry `Acorn.Or3.cleanCosted `Acorn.Or3.closOp)
      (fun _ => bClosTight)).isOk = false ∧
    (verifyCostedDeclIR lu (mkEntry `Acorn.Or3.cleanCosted `Acorn.Or3.indOp)
      (fun _ => bIndTight)).isOk = false ∧
    (verifyCostedDeclIR lu (mkEntry `Acorn.Or3.cleanCosted `Acorn.Or3.boxOp)
      (fun _ => bBoxTight)).isOk = false ∧
    (verifyCostedDeclIR lu (mkEntry `Acorn.Or3.cleanCosted `Acorn.Or3.branchOp)
      (fun _ => bBranchExact)).isOk = true ∧
    (verifyCostedDeclIR lu (mkEntry `Acorn.Or3.cleanCosted `Acorn.Or3.branchOp)
      (fun _ => bBranchTooLow)).isOk = false ∧
    (verifyCostedDeclIR lu (mkEntry `Acorn.Or3.cleanCosted `Acorn.Or3.badLinear)).isOk = false ∧
    (verifyCostedDeclIR lu (mkEntry `Acorn.Or3.cleanCosted `Acorn.Portable.powLoopWord)).isOk = false ∧
    (verifyCostedDeclIR luNonTailPow
      (mkEntry `Acorn.Features.Controller.smdpStepCosted `Acorn.Portable.powLoopWord)).isOk = false ∧
    (verifyCostedDeclIR lu
      (mkEntry `Acorn.Features.Controller.smdpStepCosted `Acorn.Portable.powLoopWord)
      (fun _ => bPowTooLow)).isOk = false ∧
    (match verifyCostedDeclIR lu
        (mkEntry `Acorn.Features.Controller.smdpStepCosted `Acorn.Portable.powLoopWord)
        (fun _ => bPowExact) with
     | .ok s => s.ratchetedSelfTailEdges == 1 && s.maxOpIrOps == 99
     | .error _ => false) = true := by
  decide

public theorem selfCheck_costedIR_external_allowlist_and_parent_aux :
    let dClean := mkFDecl `Acorn.Or3.cleanCosted mkConstRetBody
    let dLegacyNoPrev := mkFDecl `Acorn.V2.Agent.stepPlannerNoPrevCosted mkConstRetBody
    let dRecParent := mkFDecl `Acorn.Or2.recStepCosted mkConstRetBody
    let dUnknownExt := mkFDecl `Acorn.Or3.callUnknownExt
      (.vdecl (mkVar 1) .object (.fap `Init.UnknownExternalOp #[.var (mkVar 0)])
        (.ret (.var (mkVar 1))))
    let dUnknownPap := mkFDecl `Acorn.Or3.papUnknownExt
      (.vdecl (mkVar 1) .object (.pap `Init.UnknownClosure._boxed #[.var (mkVar 0)])
        (.ret (.var (mkVar 1))))
    let dSuffixedLinear := mkFDecl `Acorn.Or3.callArrayOfFnRed
      (.vdecl (mkVar 1) .object (.fap `Array.ofFn._redArg #[.var (mkVar 0)])
        (.ret (.var (mkVar 1))))
    let dSuffixedPapLinear := mkFDecl `Acorn.Or3.papArrayReplicateBoxed
      (.vdecl (mkVar 1) .object (.pap `Array.replicate._boxed #[.var (mkVar 0)])
        (.ret (.var (mkVar 1))))
    let dAllowedExt := mkFDecl `Acorn.Or3.callAllowedExt
      (.vdecl (mkVar 1) .object (.fap `Array.getInternalBorrowed #[.var (mkVar 0)])
        (.vdecl (mkVar 2) .object (.fap `Nat.add._redArg #[.var (mkVar 1)])
          (.ret (.var (mkVar 2)))))
    let dLegacyOfFn := mkFDecl `Acorn.V2.Agent.v2OptionPolicyWithFallback._redArg
      (.vdecl (mkVar 1) .object (.fap `Array.ofFn._redArg #[.var (mkVar 0)])
        (.ret (.var (mkVar 1))))
    let dCyclic := mkFDecl `Acorn.Or2.cyclicOp
      (.vdecl (mkVar 1) .object (.fap `Acorn.Or2.cyclicOp #[.var (mkVar 0)])
        (.ret (.var (mkVar 1))))
    let dAlloc := mkFDecl `Acorn.Or2.allocOp (mkHeapCtorBody 2)
    let decls := [
      (`Acorn.Or3.cleanCosted, dClean),
      (`Acorn.V2.Agent.stepPlannerNoPrevCosted, dLegacyNoPrev),
      (`Acorn.Or2.recStepCosted, dRecParent),
      (`Acorn.Or3.callUnknownExt, dUnknownExt),
      (`Acorn.Or3.papUnknownExt, dUnknownPap),
      (`Acorn.Or3.callArrayOfFnRed, dSuffixedLinear),
      (`Acorn.Or3.papArrayReplicateBoxed, dSuffixedPapLinear),
      (`Acorn.Or3.callAllowedExt, dAllowedExt),
      (`Acorn.V2.Agent.v2OptionPolicyWithFallback._redArg, dLegacyOfFn),
      (`Acorn.Or2.cyclicOp, dCyclic),
      (`Acorn.Or2.allocOp, dAlloc)
    ]
    let lu := mkLookup decls (decls.map Prod.fst)
      [(`Acorn.Or3, #[dClean]), (`Acorn.V2.Agent, #[dLegacyNoPrev]), (`Acorn.Or2, #[dRecParent])]
      (fun n _ => .ok (.fnVerified (formatName n)))
      []
      [`Acorn.Or2.recStepCosted._f]
      [`Acorn.Or2.proofThm._f]
    let mkClean (h : Name) : CostedDeclAudit := {
      mod := `Acorn.Or3, bucket := .primitivesExec, declName := `Acorn.Or3.cleanCosted,
      returnsCosted := true, opHelpers := #[h]
    }
    let mkRecAux (h : Name) : CostedDeclAudit := {
      mod := `Acorn.Or2, bucket := .primitivesExec, declName := `Acorn.Or2.recStepCosted._f,
      returnsCosted := true, opHelpers := #[h]
    }
    let eLegacyOfFn : CostedDeclAudit := {
      mod := `Acorn.V2.Agent, bucket := .candidateExec,
      declName := `Acorn.V2.Agent.stepPlannerNoPrevCosted,
      returnsCosted := true, opHelpers := #[`Acorn.V2.Agent.v2OptionPolicyWithFallback]
    }
    let eErasedThmCosted : CostedDeclAudit := {
      mod := `Acorn.Or2, bucket := .primitivesExec, declName := `Acorn.Or2.proofThm._f,
      returnsCosted := true, opHelpers := #[`Acorn.Or2.cyclicOp]
    }
    let eErasedThmNonCosted : CostedDeclAudit := {
      mod := `Acorn.Or2, bucket := .primitivesExec, declName := `Acorn.Or2.proofThm._f,
      returnsCosted := false, opHelpers := #[`Acorn.Or2.cyclicOp]
    }
    let bZeroObj : CodecBudgetSpec := ⟨64, 0, 256, 10, 10, 10⟩
    isAllowedO1ExternalIRCore `Init.UnknownExternalOp = false ∧
    isAllowedO1ExternalIRCore `Array.ofFn._redArg = false ∧
    isAllowedO1ExternalIRCore `Array.replicate._boxed = false ∧
    isAllowedO1ExternalIRCore `Array.getInternalBorrowed = true ∧
    isAllowedO1ExternalIRCore `getObjTagNat = true ∧
    isAllowedO1ExternalIRCore `Nat.add._redArg = true ∧
    (verifyCostedDeclIR lu (mkClean `Acorn.Or3.callUnknownExt)).isOk = false ∧
    (verifyCostedDeclIR lu (mkClean `Acorn.Or3.papUnknownExt)).isOk = false ∧
    (verifyCostedDeclIR lu (mkClean `Acorn.Or3.callArrayOfFnRed)).isOk = false ∧
    (verifyCostedDeclIR lu (mkClean `Acorn.Or3.papArrayReplicateBoxed)).isOk = false ∧
    (verifyCostedDeclIR lu (mkClean `Acorn.V2.Agent.v2OptionPolicyWithFallback)).isOk = false ∧
    (verifyCostedDeclIR lu (mkClean `Acorn.Or3.callAllowedExt)).isOk = true ∧
    (match verifyCostedDeclIR lu eLegacyOfFn with
     | .ok s => s.ratchetedLinearEdges == 1 && s.opHelpersVerified == 1
     | .error _ => false) = true ∧
    (verifyCostedDeclIR lu (mkRecAux `Acorn.Or2.cyclicOp)).isOk = false ∧
    (verifyCostedDeclIR lu (mkRecAux `Acorn.Or3.callUnknownExt)).isOk = false ∧
    (verifyCostedDeclIR lu (mkRecAux `Acorn.Or2.allocOp) (fun _ => bZeroObj)).isOk = false ∧
    (match verifyCostedDeclIR lu (mkRecAux `Acorn.Or2.allocOp) with
     | .ok s => s.costedDeclsVerified == 0 && s.opHelpersVerified == 1 && s.maxOpHeapObjects == 1
     | .error _ => false) = true ∧
    (verifyCostedDeclIR lu eErasedThmCosted).isOk = false ∧
    (match verifyCostedDeclIR lu eErasedThmNonCosted with
     | .ok s => s.costedDeclsVerified == 0 && s.opHelpersVerified == 0
     | .error _ => false) = true := by
  decide

public theorem selfCheck_costedIR_positive_and_structured_audit :
    let dBase := mkFDecl `Acorn.Or3.stepCosted mkConstRetBody
    let dRed := mkFDecl `Acorn.Or3.stepCosted._redArg mkConstRetBody
    let dLam := mkFDecl `Acorn.Or3.stepCosted._lam_0 (mkHeapCtorBody 1)
    let dElam := mkFDecl `Acorn.Or3.stepCosted._elam_0 mkConstRetBody
    let dBoxedConst := mkFDecl `Acorn.Or3.stepCosted._boxed_const_1 mkConstRetBody
    let specName : Name :=
      .str (.str (.str (.str (.str (.str .anonymous "Init") "foo") "_at_") "Acorn") "Or3")
        "stepCosted"
    let specDeclName : Name := .str specName "spec_0"
    let specBoxedConstName : Name := .str (.str specName "_boxed_const_1") "spec_0"
    let specElamName : Name := .str (.str specName "_elam_0") "spec_0"
    let dSpec := mkFDecl specDeclName mkConstRetBody
    let dHelper := mkFDecl `Acorn.Or3.leafOp (mkHeapCtorBody 2)
    let decls := [
      (`Acorn.Or3.stepCosted, dBase), (`Acorn.Or3.stepCosted._redArg, dRed),
      (`Acorn.Or3.stepCosted._lam_0, dLam), (`Acorn.Or3.stepCosted._elam_0, dElam),
      (`Acorn.Or3.stepCosted._boxed_const_1, dBoxedConst),
      (specDeclName, dSpec), (`Acorn.Or3.leafOp, dHelper)
    ]
    let lu := mkLookup decls (decls.map Prod.fst)
      [(`Acorn.Or3, #[dBase, dRed, dLam, dElam, dBoxedConst, dSpec, dHelper])]
      (fun n d =>
        let counts : CEmitCounts :=
          if AcornArtifacts.nameEq n `Acorn.Or3.stepCosted._lam_0 ||
              AcornArtifacts.nameEq n `Acorn.Or3.leafOp then
            { allocCtor := 1 }
          else {}
        verifyIRDeclAgainstCEmit (formatName n) (formatName n) d (some counts) false {})
    let luBadBoxedConst := mkLookup decls (decls.map Prod.fst)
      [(`Acorn.Or3, #[dBase, dRed, dLam, dElam, dBoxedConst, dSpec, dHelper])]
      (fun n d =>
        if AcornArtifacts.nameEq n `Acorn.Or3.stepCosted._boxed_const_1 then
          verifyIRDeclAgainstCEmit (formatName n) (formatName n) d (some { allocCtor := 1 }) false {}
        else
          let counts : CEmitCounts :=
            if AcornArtifacts.nameEq n `Acorn.Or3.stepCosted._lam_0 ||
                AcornArtifacts.nameEq n `Acorn.Or3.leafOp then
              { allocCtor := 1 }
            else {}
          verifyIRDeclAgainstCEmit (formatName n) (formatName n) d (some counts) false {})
    let luBadElam := mkLookup decls (decls.map Prod.fst)
      [(`Acorn.Or3, #[dBase, dRed, dLam, dElam, dBoxedConst, dSpec, dHelper])]
      (fun n d =>
        if AcornArtifacts.nameEq n `Acorn.Or3.stepCosted._elam_0 then
          verifyIRDeclAgainstCEmit (formatName n) (formatName n) d (some { allocCtor := 1 }) false {}
        else
          let counts : CEmitCounts :=
            if AcornArtifacts.nameEq n `Acorn.Or3.stepCosted._lam_0 ||
                AcornArtifacts.nameEq n `Acorn.Or3.leafOp then
              { allocCtor := 1 }
            else {}
          verifyIRDeclAgainstCEmit (formatName n) (formatName n) d (some counts) false {})
    let report : CostedAuditReport := {
      totalAuditedDecls := 2,
      costedDecls := #[{
        mod := `Acorn.Or3, bucket := .primitivesExec, declName := `Acorn.Or3.stepCosted,
        returnsCosted := true, opHelpers := #[`Acorn.Or3.leafOp],
        counts := { opSites := 1 }
      }]
    }
    let eOpWithHelper : Lean.Expr :=
      .app (.app (.app (.app (.const `Acorn.CostedWith.op []) (.const `Acorn.Site []))
        (.const `Acorn.Binary32 [])) (.const `Acorn.Site.read []))
        (.app (.const `Test.HelperScalar []) (.bvar 0))
    let auditRes := checkCostedExprClosedSubsetAudit syntheticCostedLookup (fun _ => none)
      isAllowedSyntheticExternal true .primitivesExec `Acorn.Or3.stepCosted eOpWithHelper
    isCompiledVariantOf `Acorn.Or3.stepCosted `Acorn.Or3.stepCosted._redArg = true ∧
    isCompiledVariantOf `Acorn.Or3.stepCosted `Acorn.Or3.stepCosted._boxed = true ∧
    isCompiledVariantOf `Acorn.Or3.stepCosted `Acorn.Or3.stepCosted._boxed_const_1 = true ∧
    isCompiledVariantOf `Acorn.Or3.stepCosted `Acorn.Or3.stepCosted._lam_0 = true ∧
    isCompiledVariantOf `Acorn.Or3.stepCosted `Acorn.Or3.stepCosted._closed_1 = true ∧
    isCompiledVariantOf `Acorn.Or3.stepCosted `Acorn.Or3.stepCosted._elam_0 = true ∧
    isCompiledVariantOf `Acorn.Or3.stepCosted `Acorn.Or3.stepCosted._elam_0._redArg = true ∧
    isCompiledVariantOf `Acorn.Or3.stepCosted `Acorn.Or3.stepCosted._elambda_0 = true ∧
    isCompiledVariantOf `Acorn.Or3.stepCosted `Acorn.Or3.stepCosted._cstage_0 = true ∧
    isCompiledVariantOf `Acorn.Or3.stepCosted specDeclName = true ∧
    isCompiledVariantOf `Acorn.Or3.stepCosted specBoxedConstName = true ∧
    isCompiledVariantOf `Acorn.Or3.stepCosted specElamName = true ∧
    isCompiledVariantOf `Acorn.Or3.stepCosted `Acorn.Or3.otherCosted = false ∧
    (verifyCostedReportIR luBadBoxedConst report).isOk = false ∧
    (verifyCostedReportIR luBadElam report).isOk = false ∧
    (match verifyCostedReportIR lu report with
     | .ok s =>
       s.costedDeclsVerified == 1 && s.costedVariantsVerified == 6 &&
       s.opHelpersVerified == 1 && s.ratchetedSelfTailEdges == 0 &&
       s.ratchetedLinearEdges == 0 && s.maxOpIrOps == 2 &&
       s.maxOpHeapObjects == 1 && s.maxOpHeapBytes == 24
     | .error _ => false) = true ∧
    (match auditRes with
     | .ok a =>
       a.counts.opSites == 1 && a.counts.totalSites == 1 &&
       a.opHelpers.any (AcornArtifacts.nameEq · `Test.HelperScalar)
     | .error _ => false) = true := by
  decide

public theorem selfCheck_costedIR_extern_ctor_proj_and_slots :
    let dClean := mkFDecl `Acorn.Or3.cleanCosted mkConstRetBody
    let mkExtCall (n target : Name) : Decl :=
      mkFDecl n (.vdecl (mkVar 1) .object (.fap target #[.var (mkVar 0)]) (.ret (.var (mkVar 1))))
    let mkExtPap (n target : Name) : Decl :=
      mkFDecl n (.vdecl (mkVar 1) .object (.pap target #[.var (mkVar 0)]) (.ret (.var (mkVar 1))))
    let dByteMk := mkExtCall `Acorn.Or3.callByteMk `ByteArray.mk
    let dByteData := mkExtCall `Acorn.Or3.callByteData `ByteArray.data
    let dStrToBytes := mkExtCall `Acorn.Or3.callStrToBytes `String.toByteArray
    let dStrOfBytes := mkExtCall `Acorn.Or3.callStrOfBytes `String.ofByteArray
    let dFloatMk := mkExtCall `Acorn.Or3.callFloatMk `FloatArray.mk
    let dFloatData := mkExtCall `Acorn.Or3.callFloatData `FloatArray.data
    let dTaskGet := mkExtCall `Acorn.Or3.callTaskGet `Task.get
    let dByteMkPap := mkExtPap `Acorn.Or3.papByteMk `ByteArray.mk._boxed
    let dTaskGetPap := mkExtPap `Acorn.Or3.papTaskGet `Task.get._boxed
    let dThunkGet := mkExtCall `Acorn.Or3.callThunkGet `Thunk.get
    let dDirectBadCosted := mkExtCall `Acorn.Or3.directBadCosted `ByteArray.data
    let dVariantParent := mkFDecl `Acorn.Or3.variantParentCosted mkConstRetBody
    let dVariantBadLam := mkExtCall `Acorn.Or3.variantParentCosted._lam_0 `Array.toList
    let dVariantBadPap := mkExtPap `Acorn.Or3.variantParentCosted._lam_1 `Task.get._boxed
    let dVariantBadElam := mkExtCall `Acorn.Or3.variantParentCosted._elam_0 `ByteArray.data
    let variantSpecElamName : Name :=
      .str (.str (.str (.str (.str (.str (.str (.str .anonymous "Init") "foo") "_at_") "Acorn")
        "Or3") "variantParentCosted") "_elam_0") "spec_0"
    let dVariantBadElamSpec := mkExtCall variantSpecElamName `ByteArray.data
    let decls := [
      (`Acorn.Or3.cleanCosted, dClean),
      (`Acorn.Or3.callByteMk, dByteMk), (`Acorn.Or3.callByteData, dByteData),
      (`Acorn.Or3.callStrToBytes, dStrToBytes), (`Acorn.Or3.callStrOfBytes, dStrOfBytes),
      (`Acorn.Or3.callFloatMk, dFloatMk), (`Acorn.Or3.callFloatData, dFloatData),
      (`Acorn.Or3.callTaskGet, dTaskGet),
      (`Acorn.Or3.papByteMk, dByteMkPap), (`Acorn.Or3.papTaskGet, dTaskGetPap),
      (`Acorn.Or3.callThunkGet, dThunkGet)
    ]
    let lu := mkLookup decls (decls.map Prod.fst) [(`Acorn.Or3, #[dClean])]
    let luMissingMod := mkLookup [(`Acorn.Or3.cleanCosted, dClean)] [`Acorn.Or3.cleanCosted] []
    let luDirectBad := mkLookup [(`Acorn.Or3.directBadCosted, dDirectBadCosted)]
      [`Acorn.Or3.directBadCosted] [(`Acorn.Or3, #[dDirectBadCosted])]
    let luVariantBadLam := mkLookup
      [(`Acorn.Or3.variantParentCosted, dVariantParent),
       (`Acorn.Or3.variantParentCosted._lam_0, dVariantBadLam)]
      [`Acorn.Or3.variantParentCosted, `Acorn.Or3.variantParentCosted._lam_0]
      [(`Acorn.Or3, #[dVariantParent, dVariantBadLam])]
    let luVariantBadPap := mkLookup
      [(`Acorn.Or3.variantParentCosted, dVariantParent),
       (`Acorn.Or3.variantParentCosted._lam_1, dVariantBadPap)]
      [`Acorn.Or3.variantParentCosted, `Acorn.Or3.variantParentCosted._lam_1]
      [(`Acorn.Or3, #[dVariantParent, dVariantBadPap])]
    let luVariantBadElam := mkLookup
      [(`Acorn.Or3.variantParentCosted, dVariantParent),
       (`Acorn.Or3.variantParentCosted._elam_0, dVariantBadElam)]
      [`Acorn.Or3.variantParentCosted, `Acorn.Or3.variantParentCosted._elam_0]
      [(`Acorn.Or3, #[dVariantParent, dVariantBadElam])]
    let luVariantBadElamSpec := mkLookup
      [(`Acorn.Or3.variantParentCosted, dVariantParent),
       (variantSpecElamName, dVariantBadElamSpec)]
      [`Acorn.Or3.variantParentCosted, variantSpecElamName]
      [(`Acorn.Or3, #[dVariantParent, dVariantBadElamSpec])]
    let mkClean (h : Name) : CostedDeclAudit := {
      mod := `Acorn.Or3, bucket := .primitivesExec, declName := `Acorn.Or3.cleanCosted,
      returnsCosted := true, opHelpers := #[h]
    }
    let eEmptyHelpers : CostedDeclAudit := {
      mod := `Acorn.Or3, bucket := .primitivesExec, declName := `Acorn.Or3.cleanCosted,
      returnsCosted := true, opHelpers := #[]
    }
    let eDirectBad : CostedDeclAudit := {
      mod := `Acorn.Or3, bucket := .primitivesExec, declName := `Acorn.Or3.directBadCosted,
      returnsCosted := true, opHelpers := #[]
    }
    let eVariantBad : CostedDeclAudit := {
      mod := `Acorn.Or3, bucket := .primitivesExec, declName := `Acorn.Or3.variantParentCosted,
      returnsCosted := true, opHelpers := #[]
    }
    let mkOpProjExpr (sName : Name) : Lean.Expr :=
      .app (.app (.app (.app (.const `Acorn.CostedWith.op []) (.const `Acorn.Site []))
        (.const `Acorn.Binary32 [])) (.const `Acorn.Site.read []))
        (.proj sName 0 (.bvar 0))
    let checkProjInOp (sName : Name) : Bool :=
      (checkCostedDeclClosedSubset (fun _ => none) (fun _ => none)
        isAllowedSyntheticExternal true .primitivesExec `Acorn.Or3.cleanCosted
        (mkOpProjExpr sName)).isOk
    let checkProjDirect (sName : Name) : Bool :=
      (checkCostedDeclClosedSubset (fun _ => none) (fun _ => none)
        isAllowedSyntheticExternal true .primitivesExec `Acorn.Or3.cleanCosted
        (.proj sName 0 (.bvar 0))).isOk
    let e0 : CostedDeclAudit := {
      mod := `Acorn.Or2, bucket := .primitivesExec, declName := `Acorn.Or2.a,
      returnsCosted := true, opHelpers := #[]
    }
    let e1 : CostedDeclAudit := {
      mod := `Acorn.Or3, bucket := .primitivesExec, declName := `Acorn.Or3.b,
      returnsCosted := true, opHelpers := #[]
    }
    let forbiddenExternNames : List Name := [
      `ByteArray.mk, `ByteArray.data, `String.toByteArray, `String.ofByteArray,
      `FloatArray.mk, `FloatArray.data, `Task.get, `Task.pure,
      `Thunk.mk, `Thunk.fn, `Thunk.get, `Float.toModel, `Float32.toModel
    ]
    let forbiddenIRCoreExtra : List Name := [
      `ByteArray.mk._boxed, `ByteArray.data._redArg, `Task.get._boxed,
      `Array.mk, `Array.toList
    ]
    let forbiddenBuiltinProjs : List Name := [
      `Array, `ByteArray, `FloatArray, `String, `Task, `Thunk, `Float, `Float32
    ]
    let badHelperNames : List Name := [
      `Acorn.Or3.callByteMk, `Acorn.Or3.callByteData, `Acorn.Or3.callStrToBytes,
      `Acorn.Or3.callStrOfBytes, `Acorn.Or3.callFloatMk, `Acorn.Or3.callFloatData,
      `Acorn.Or3.callTaskGet, `Acorn.Or3.papByteMk, `Acorn.Or3.papTaskGet,
      `Acorn.Or3.callThunkGet
    ]
    let eDirectBadWithComb : CostedDeclAudit := {
      mod := `Acorn.Or3, bucket := .primitivesExec, declName := `Acorn.Or3.directBadCosted,
      returnsCosted := true, opHelpers := #[], counts := { combinatorCalls := 1 }
    }
    forbiddenExternNames.all (fun n =>
      !isAllowedO1ExternalOp n && !isAllowedO1ExternalIRCore n &&
        !isAllowedCostedCombinatorInlinedIR n) = true ∧
    forbiddenIRCoreExtra.all (fun n =>
      !isAllowedO1ExternalOp n && !isAllowedO1ExternalIRCore n) = true ∧
    isAllowedCostedCombinatorInlinedIR `List.replicate = false ∧
    isAllowedCostedCombinatorInlinedIR `List.replicateTR = false ∧
    isAllowedCostedCombinatorInlinedIR `Array.mk = false ∧
    forbiddenBuiltinProjs.all (fun s => !checkProjInOp s && !checkProjDirect s) = true ∧
    badHelperNames.all (fun h => !(verifyCostedDeclIR lu (mkClean h)).isOk) = true ∧
    (verifyCostedDeclIR luDirectBad eDirectBad).isOk = false ∧
    (verifyCostedDeclIR luDirectBad eDirectBadWithComb).isOk = false ∧
    (verifyCostedDeclIR luVariantBadLam eVariantBad).isOk = false ∧
    (verifyCostedDeclIR luVariantBadPap eVariantBad).isOk = false ∧
    (verifyCostedDeclIR luVariantBadElam eVariantBad).isOk = false ∧
    (verifyCostedDeclIR luVariantBadElamSpec eVariantBad).isOk = false ∧
    (verifyCostedDeclIR luMissingMod eEmptyHelpers).isOk = false ∧
    (verifyCostedDeclIR lu eEmptyHelpers).isOk = true ∧
    (match assembleCostedAuditPieces 0 #[] with
     | .ok r => r.totalAuditedDecls == 0 && r.costedDecls.isEmpty
     | .error _ => false) = true ∧
    (match assembleCostedAuditPieces 2 #[(1, 3, #[e1]), (0, 2, #[e0])] with
     | .ok r =>
       r.totalAuditedDecls == 5 &&
       match r.costedDecls.toList with
       | [a, b] =>
         AcornArtifacts.nameEq a.declName `Acorn.Or2.a &&
         AcornArtifacts.nameEq b.declName `Acorn.Or3.b
       | _ => false
     | .error _ => false) = true ∧
    (assembleCostedAuditPieces 1 #[]).isOk = false ∧
    (assembleCostedAuditPieces 2 #[(0, 2, #[e0])]).isOk = false ∧
    (assembleCostedAuditPieces 1 #[(0, 2, #[e0]), (1, 3, #[e1])]).isOk = false ∧
    (assembleCostedAuditPieces 1 #[(2, 2, #[e0])]).isOk = false ∧
    (assembleCostedAuditPieces 2 #[(0, 2, #[e0]), (0, 3, #[e1])]).isOk = false ∧
    (assembleCostedAuditPieces 2 #[(0, 2, #[e0]), (1, 3, #[e1]), (1, 4, #[e1])]).isOk = false := by
  decide

public theorem selfCheck_costedIR_unloaded_modDecls_and_csimp_entries :
    let dMain := mkFDecl `main mkConstRetBody
    let dClosed := mkFDecl `main._closed_0 mkConstRetBody
    let dOnlyA := mkFDecl `Entry.AcornCore.onlyA mkConstRetBody
    let dOnlyW := mkFDecl `Entry.WorldCertificates.onlyW mkConstRetBody
    let dShared := mkFDecl `Acorn.Shared.helper mkConstRetBody
    let entries1 : List (Name × Array Decl) := [
      (`Entry.AcornCore, #[dMain, dClosed, dOnlyA]),
      (`Entry.Forever, #[dMain, dClosed]),
      (`Entry.WireAgent, #[dMain, dClosed]),
      (`Entry.WorldCertificates, #[dMain, dClosed, dOnlyW]),
      (`Acorn.Shared, #[dShared])
    ]
    let entries2 : List (Name × Array Decl) := [
      (`Entry.WorldCertificates, #[dMain, dClosed, dOnlyW]),
      (`Entry.WireAgent, #[dMain, dClosed]),
      (`Acorn.Shared, #[dShared]),
      (`Entry.Forever, #[dMain, dClosed]),
      (`Entry.AcornCore, #[dMain, dClosed, dOnlyA])
    ]
    let loadedWire (m : Name) : Bool :=
      AcornArtifacts.nameEq m `Entry.WireAgent || AcornArtifacts.nameEq m `Acorn.Shared
    let loadedCore (m : Name) : Bool :=
      AcornArtifacts.nameEq m `Entry.AcornCore || AcornArtifacts.nameEq m `Acorn.Shared
    let owWire1 := buildModDeclOwnerMapList loadedWire entries1
    let owWire2 := buildModDeclOwnerMapList loadedWire entries2
    let owCore1 := buildModDeclOwnerMapList loadedCore entries1
    let owCore2 := buildModDeclOwnerMapList loadedCore entries2
    let eqOptName (a b : Option Name) : Bool :=
      match a, b with
      | none, none => true
      | some x, some y => AcornArtifacts.nameEq x y
      | _, _ => false
    let csimpEntry : Lean.Compiler.CSimp.Entry := {
      fromDeclName := `Thunk.fn
      toDeclName := `Thunk.fnImpl
      thmName := `Thunk.fn_eq_fnImpl
    }
    eqOptName (owWire1.get? `main) (some `Entry.WireAgent) = true ∧
    eqOptName (owWire2.get? `main) (some `Entry.WireAgent) = true ∧
    eqOptName (owWire1.get? `main._closed_0) (some `Entry.WireAgent) = true ∧
    eqOptName (owWire2.get? `main._closed_0) (some `Entry.WireAgent) = true ∧
    eqOptName (owWire1.get? `Acorn.Shared.helper) (some `Acorn.Shared) = true ∧
    eqOptName (owWire1.get? `Entry.AcornCore.onlyA) none = true ∧
    eqOptName (owWire1.get? `Entry.WorldCertificates.onlyW) none = true ∧
    eqOptName (owCore1.get? `main) (some `Entry.AcornCore) = true ∧
    eqOptName (owCore2.get? `main) (some `Entry.AcornCore) = true ∧
    eqOptName (owCore1.get? `Entry.AcornCore.onlyA) (some `Entry.AcornCore) = true ∧
    eqOptName (owCore1.get? `Entry.WorldCertificates.onlyW) none = true ∧
    AcornArtifacts.nameEq (csimpEntryFromDeclName (.global csimpEntry)) `Thunk.fn = true ∧
    AcornArtifacts.nameEq (csimpEntryFromDeclName (.scoped `Init csimpEntry)) `Thunk.fn = true := by
  decide

public theorem selfCheck_costedIR_custom_lowering_and_ctorIdx_impl :
    let dClean := mkFDecl `Acorn.Or3.cleanCosted mkConstRetBody
    let dCSimpHelper := mkFDecl `Acorn.Or3.csimpHelper mkConstRetBody
    let dCallsCSimpFap := mkFDecl `Acorn.Or3.callsCSimpFap
      (.vdecl (mkVar 1) .object (.fap `Acorn.Or3.csimpHelper #[.var (mkVar 0)])
        (.ret (.var (mkVar 1))))
    let dCallsCSimpPap := mkFDecl `Acorn.Or3.callsCSimpPap
      (.vdecl (mkVar 1) .object (.pap `Acorn.Or3.csimpHelper #[.var (mkVar 0)])
        (.ret (.var (mkVar 1))))
    let dGoodCtorIdxImpl := mkFDecl `Acorn.Or3.MyEnum.ctorIdx._impl
      (.vdecl (mkVar 1) .object (.fap `getObjTagNat #[.var (mkVar 0)])
        (.ret (.var (mkVar 1))))
    let dRecCtorIdxImpl := mkFDecl `Acorn.Or3.BadEnum.ctorIdx._impl
      (.vdecl (mkVar 1) .object (.fap `Acorn.Or3.BadEnum.ctorIdx._impl #[.var (mkVar 0)])
        (.ret (.var (mkVar 1))))
    let dBadExtCtorIdxImpl := mkFDecl `Acorn.Or3.ExtEnum.ctorIdx._impl
      (.vdecl (mkVar 1) .object (.fap `ByteArray.data #[.var (mkVar 0)])
        (.ret (.var (mkVar 1))))
    let dBadBothCtorIdx := mkFDecl `Acorn.Or3.BadBothEnum.ctorIdx mkConstRetBody
    let dBadBothCtorIdxImpl := mkFDecl `Acorn.Or3.BadBothEnum.ctorIdx._impl
      (.vdecl (mkVar 1) .object (.fap `Acorn.Or3.BadBothEnum.ctorIdx._impl #[.var (mkVar 0)])
        (.ret (.var (mkVar 1))))
    let decls := [
      (`Acorn.Or3.cleanCosted, dClean),
      (`Acorn.Or3.csimpHelper, dCSimpHelper),
      (`Acorn.Or3.callsCSimpFap, dCallsCSimpFap),
      (`Acorn.Or3.callsCSimpPap, dCallsCSimpPap),
      (`Acorn.Or3.MyEnum.ctorIdx._impl, dGoodCtorIdxImpl),
      (`Acorn.Or3.BadEnum.ctorIdx._impl, dRecCtorIdxImpl),
      (`Acorn.Or3.ExtEnum.ctorIdx._impl, dBadExtCtorIdxImpl),
      (`Acorn.Or3.BadBothEnum.ctorIdx, dBadBothCtorIdx),
      (`Acorn.Or3.BadBothEnum.ctorIdx._impl, dBadBothCtorIdxImpl)
    ]
    let lu := mkLookup decls (decls.map Prod.fst)
      [(`Acorn.Or3, #[dClean, dCallsCSimpFap, dCallsCSimpPap])]
      (fun n _ => .ok (.fnVerified (formatName n)))
      []
      [`Acorn.Or3.badAux._f]
      [`Acorn.Or3.badThm._f]
      [`Acorn.Or3.csimpHelper, `Acorn.Or3.badAux._f, `Acorn.Or3.badThm._f,
       `Acorn.Or3.MyEnum.toCtorIdx, `Acorn.Or3.MyEnum.noConfusionType]
      [(`Acorn.Or3.MyEnum.ctorIdx, `Acorn.Or3.MyEnum.ctorIdx._impl),
       (`Acorn.Or3.BadEnum.ctorIdx, `Acorn.Or3.BadEnum.ctorIdx._impl),
       (`Acorn.Or3.ExtEnum.ctorIdx, `Acorn.Or3.ExtEnum.ctorIdx._impl),
       (`Acorn.Or3.BadBothEnum.ctorIdx, `Acorn.Or3.BadBothEnum.ctorIdx._impl),
       (`Acorn.Or3.InlinedEnum.ctorIdx, `Acorn.Or3.InlinedEnum.ctorIdx._impl)]
    let luBadCImpl := mkLookup decls (decls.map Prod.fst)
      [(`Acorn.Or3, #[dClean])]
      (fun n _ =>
        if AcornArtifacts.nameEq n `Acorn.Or3.MyEnum.ctorIdx._impl then .error "bad C"
        else .ok (.fnVerified (formatName n)))
      [] [] [] []
      [(`Acorn.Or3.MyEnum.ctorIdx, `Acorn.Or3.MyEnum.ctorIdx._impl)]
    let mkClean (h : Name) : CostedDeclAudit := {
      mod := `Acorn.Or3, bucket := .primitivesExec, declName := `Acorn.Or3.cleanCosted,
      returnsCosted := true, opHelpers := #[h]
    }
    let eDeclCSimp : CostedDeclAudit := {
      mod := `Acorn.Or3, bucket := .primitivesExec, declName := `Acorn.Or3.csimpHelper,
      returnsCosted := true, opHelpers := #[]
    }
    let eDeclBadThm : CostedDeclAudit := {
      mod := `Acorn.Or3, bucket := .primitivesExec, declName := `Acorn.Or3.badThm._f,
      returnsCosted := true, opHelpers := #[]
    }
    let eDeclFap : CostedDeclAudit := {
      mod := `Acorn.Or3, bucket := .primitivesExec, declName := `Acorn.Or3.callsCSimpFap,
      returnsCosted := true, opHelpers := #[]
    }
    let eDeclPap : CostedDeclAudit := {
      mod := `Acorn.Or3, bucket := .primitivesExec, declName := `Acorn.Or3.callsCSimpPap,
      returnsCosted := true, opHelpers := #[]
    }
    let u0 : Level := .param `u
    let goodCtorIdxVal : Lean.Expr :=
      .lam `α (.sort (.succ u0))
        (.lam `x (.app (.const `Acorn.Or3.Box [u0]) (.bvar 0))
          (.app (.app (.const `getObjTagNat [u0])
            (.app (.const `Acorn.Or3.Box [u0]) (.bvar 1))) (.bvar 0)) .default) .default
    let badTagFnVal : Lean.Expr :=
      .lam `α (.sort (.succ u0))
        (.lam `x (.app (.const `Acorn.Or3.Box [u0]) (.bvar 0))
          (.app (.app (.const `Acorn.Or3.evilTag [u0])
            (.app (.const `Acorn.Or3.Box [u0]) (.bvar 1))) (.bvar 0)) .default) .default
    let badIndVal : Lean.Expr :=
      .lam `α (.sort (.succ u0))
        (.lam `x (.app (.const `Acorn.Or3.Box [u0]) (.bvar 0))
          (.app (.app (.const `getObjTagNat [u0])
            (.app (.const `Acorn.Or3.Other [u0]) (.bvar 1))) (.bvar 0)) .default) .default
    let badVarVal : Lean.Expr :=
      .lam `α (.sort (.succ u0))
        (.lam `x (.app (.const `Acorn.Or3.Box [u0]) (.bvar 0))
          (.app (.app (.const `getObjTagNat [u0])
            (.app (.const `Acorn.Or3.Box [u0]) (.bvar 1))) (.bvar 1)) .default) .default
    (verifyCostedDeclIR lu (mkClean `Acorn.Or3.csimpHelper)).isOk = false ∧
    (verifyCostedDeclIR lu (mkClean `Acorn.Or3.badAux._f)).isOk = false ∧
    (verifyCostedDeclIR lu (mkClean `Acorn.Or3.badThm._f)).isOk = false ∧
    (verifyCostedDeclIR lu (mkClean `Acorn.Or3.MyEnum.toCtorIdx)).isOk = false ∧
    (verifyCostedDeclIR lu (mkClean `Acorn.Or3.MyEnum.noConfusionType)).isOk = false ∧
    (verifyCostedDeclIR lu eDeclCSimp).isOk = false ∧
    (verifyCostedDeclIR lu eDeclBadThm).isOk = false ∧
    (verifyCostedDeclIR lu eDeclFap).isOk = false ∧
    (verifyCostedDeclIR lu eDeclPap).isOk = false ∧
    (extractOpFnAux lu (fun _ => none) (fun _ _ => false) 16 [] [] `Acorn.Or3.csimpHelper).isOk = false ∧
    (verifyCostedDeclIR lu (mkClean `Acorn.Or3.MyEnum.ctorIdx)).isOk = true ∧
    (verifyCostedDeclIR lu (mkClean `Acorn.Or3.InlinedEnum.ctorIdx)).isOk = true ∧
    (verifyCostedDeclIR lu (mkClean `Acorn.Or3.BadEnum.ctorIdx)).isOk = false ∧
    (verifyCostedDeclIR lu (mkClean `Acorn.Or3.ExtEnum.ctorIdx)).isOk = false ∧
    (verifyCostedDeclIR lu (mkClean `Acorn.Or3.BadBothEnum.ctorIdx)).isOk = false ∧
    (extractOpFnAux lu (fun _ => none) (fun _ _ => false) 16 [] []
      `Acorn.Or3.BadBothEnum.ctorIdx).isOk = false ∧
    (verifyCostedDeclIR luBadCImpl (mkClean `Acorn.Or3.MyEnum.ctorIdx)).isOk = false ∧
    isVerifiedCompilerCtorIdxBody `Acorn.Or3.Box [`u] 1 goodCtorIdxVal = true ∧
    isVerifiedCompilerCtorIdxBody `Acorn.Or3.Box [`u] 1 badTagFnVal = false ∧
    isVerifiedCompilerCtorIdxBody `Acorn.Or3.Box [`u] 1 badIndVal = false ∧
    isVerifiedCompilerCtorIdxBody `Acorn.Or3.Box [`u] 1 badVarVal = false := by
  decide

public theorem selfCheck_costedIR_r2_soundness_closures :
    let dFast := mkFDecl `Acorn.Or3.fastOp mkConstRetBody
    let dSlowCyclic := mkFDecl `Acorn.Or3.slowCyclic
      (.vdecl (mkVar 1) .object (.fap `Acorn.Or3.slowCyclic #[.var (mkVar 0)])
        (.ret (.var (mkVar 1))))
    let dSlowCyclicBoxed := mkFDecl `Acorn.Or3.slowCyclic._boxed
      (.vdecl (mkVar 1) .object (.fap `Acorn.Or3.slowCyclic #[.var (mkVar 0)])
        (.ret (.var (mkVar 1))))
    let dSlowExtern := mkFDecl `Acorn.Or3.slowExtern
      (.vdecl (mkVar 1) .object (.fap `Array.toList #[.var (mkVar 0)])
        (.ret (.var (mkVar 1))))
    let dSlowAlloc := mkFDecl `Acorn.Or3.slowAlloc (mkHeapCtorBody 2)
    let dRecCosted := mkFDecl `Acorn.Or3.otherRecCosted
      (.vdecl (mkVar 1) .object (.fap `Acorn.Or3.otherRecCosted #[.var (mkVar 0)])
        (.ret (.var (mkVar 1))))
    let dCostedCombinator := mkFDecl `Acorn.CostedWith.foldl._redArg
      (.vdecl (mkVar 1) .object (.fap `Acorn.CostedWith.foldl._redArg #[.var (mkVar 0)])
        (.ret (.var (mkVar 1))))
    let dStepCallsSlowCyclic := mkFDecl `Acorn.Or3.stepSlowCyclic
      (.vdecl (mkVar 1) .object (.fap `Acorn.Or3.slowCyclic #[.var (mkVar 0)])
        (.ret (.var (mkVar 1))))
    let dStepCallsSlowExtern := mkFDecl `Acorn.Or3.stepSlowExtern
      (.vdecl (mkVar 1) .object (.fap `Acorn.Or3.slowExtern #[.var (mkVar 0)])
        (.ret (.var (mkVar 1))))
    let dStepPapSlowCyclic := mkFDecl `Acorn.Or3.stepPapSlowCyclic
      (.vdecl (mkVar 1) .object (.pap `Acorn.Or3.slowCyclic._boxed #[.var (mkVar 0)])
        (.ret (.var (mkVar 1))))
    let dStepCallsSlowAlloc := mkFDecl `Acorn.Or3.stepSlowAlloc
      (.vdecl (mkVar 1) .object (.fap `Acorn.Or3.slowAlloc #[.var (mkVar 0)])
        (.ret (.var (mkVar 1))))
    let dStepCallsRecCosted := mkFDecl `Acorn.Or3.stepCallsRecCosted
      (.vdecl (mkVar 1) .object (.fap `Acorn.Or3.otherRecCosted #[.var (mkVar 0)])
        (.ret (.var (mkVar 1))))
    let dStepCallsCombinator := mkFDecl `Acorn.Or3.stepCallsCombinator
      (.vdecl (mkVar 1) .object (.fap `Acorn.CostedWith.foldl._redArg #[.var (mkVar 0)])
        (.ret (.var (mkVar 1))))
    let slowPolySpecName : Name :=
      nameOfSegs [.str "Acorn", .str "Or3", .str "slowPoly", .str "_at_",
        .str "Acorn", .str "Or3", .str "stepSlowPoly", .str "spec_0"]
    let dSlowPolySpec := mkFDecl slowPolySpecName
      (.vdecl (mkVar 1) .object (.fap slowPolySpecName #[.var (mkVar 0)])
        (.ret (.var (mkVar 1))))
    let dStepSlowPoly := mkFDecl `Acorn.Or3.stepSlowPoly
      (.vdecl (mkVar 1) .object (.fap slowPolySpecName #[.var (mkVar 0)])
        (.ret (.var (mkVar 1))))
    let dFooBoxed := mkFDecl `Acorn.Or3.custFoo._boxed mkConstRetBody
    let dFooRedArg := mkFDecl `Acorn.Or3.custFoo._redArg mkConstRetBody
    let dStepPapFooBoxed := mkFDecl `Acorn.Or3.stepPapFooBoxed
      (.vdecl (mkVar 1) .object (.pap `Acorn.Or3.custFoo._boxed #[.var (mkVar 0)])
        (.ret (.var (mkVar 1))))
    let dStepFapFooRedArg := mkFDecl `Acorn.Or3.stepFapFooRedArg
      (.vdecl (mkVar 1) .object (.fap `Acorn.Or3.custFoo._redArg #[.var (mkVar 0)])
        (.ret (.var (mkVar 1))))
    let dCtorIdxBoxed := mkFDecl `Acorn.Or3.MyEnum.ctorIdx._boxed mkConstRetBody
    let dStepPapCtorIdxBoxed := mkFDecl `Acorn.Or3.stepPapCtorIdxBoxed
      (.vdecl (mkVar 1) .object (.pap `Acorn.Or3.MyEnum.ctorIdx._boxed #[.var (mkVar 0)])
        (.ret (.var (mkVar 1))))
    let lhsSpecName : Name :=
      nameOfSegs [.str "Acorn", .str "Or3", .str "polyCosted", .str "_at_",
        .str "Acorn", .str "Or3", .str "nonCostedRun", .str "spec_0"]
    let lhsSpecSuffixedName : Name :=
      nameOfSegs [.str "Acorn", .str "Or3", .str "polyCosted", .str "_redArg", .str "_at_",
        .str "Acorn", .str "Or3", .str "nonCostedRun", .str "spec_0", .str "_boxed"]
    let nestedAtName : Name :=
      nameOfSegs [.str "Acorn", .str "Or3", .str "helper", .str "_at_",
        .str "Acorn", .str "Or3", .str "polyCosted", .str "_at_",
        .str "Acorn", .str "Or3", .str "nonCostedRun", .str "spec_0", .str "spec_1"]
    let nestedAtLamName : Name :=
      nameOfSegs [.str "Acorn", .str "Or3", .str "helper", .str "_at_",
        .str "Acorn", .str "Or3", .str "polyCosted", .str "_lam_0", .str "_at_",
        .str "Acorn", .str "Or3", .str "nonCostedRun", .str "spec_0", .str "spec_1", .str "_redArg"]
    let subSiblingSpecName : Name :=
      nameOfSegs [.str "Acorn", .str "Or3", .str "polyCosted", .str "sub", .str "_at_",
        .str "Acorn", .str "Or3", .str "nonCostedRun", .str "spec_0"]
    let noSpecAtName : Name :=
      nameOfSegs [.str "Acorn", .str "Or3", .str "polyCosted", .str "_at_",
        .str "Acorn", .str "Or3", .str "nonCostedRun"]
    let custSpecLhsName : Name :=
      nameOfSegs [.str "Acorn", .str "Or3", .str "custFoo", .str "_at_",
        .str "Acorn", .str "Or3", .str "nonCostedRun", .str "spec_0"]
    let specCacheReusedName : Name :=
      nameOfSegs [.str "Acorn", .str "Or3", .str "callee", .str "_at_",
        .str "Acorn", .str "Or3", .str "nonCostedWarm", .str "spec_0"]
    let dPolyCosted := mkFDecl `Acorn.Or3.polyCosted mkConstRetBody
    let dBadLhsSpec := mkFDecl lhsSpecName
      (.vdecl (mkVar 1) .object (.fap `ByteArray.data #[.var (mkVar 0)])
        (.ret (.var (mkVar 1))))
    let dBadNestedAt := mkFDecl nestedAtName
      (.vdecl (mkVar 1) .object (.fap `ByteArray.data #[.var (mkVar 0)])
        (.ret (.var (mkVar 1))))
    let dBadSpecCacheReused := mkFDecl specCacheReusedName
      (.vdecl (mkVar 1) .object (.fap `Array.toList #[.var (mkVar 0)])
        (.ret (.var (mkVar 1))))
    let dStepUsesSpecCache := mkFDecl `Acorn.Or3.stepUsesSpecCache
      (.vdecl (mkVar 1) .object (.fap specCacheReusedName #[.var (mkVar 0)])
        (.ret (.var (mkVar 1))))
    let dInlineBadLam := mkFDecl `Acorn.Or3.inlineCosted._lam_0
      (.vdecl (mkVar 1) .object (.fap `ByteArray.data #[.var (mkVar 0)])
        (.ret (.var (mkVar 1))))
    let dParentAuxBadLam := mkFDecl `Acorn.Or3.recParent._f._lam_0
      (.vdecl (mkVar 1) .object (.fap `ByteArray.data #[.var (mkVar 0)])
        (.ret (.var (mkVar 1))))
    let decls := [
      (`Acorn.Or3.fastOp, dFast),
      (`Acorn.Or3.slowCyclic, dSlowCyclic),
      (`Acorn.Or3.slowCyclic._boxed, dSlowCyclicBoxed),
      (`Acorn.Or3.slowExtern, dSlowExtern),
      (`Acorn.Or3.slowAlloc, dSlowAlloc),
      (`Acorn.Or3.otherRecCosted, dRecCosted),
      (`Acorn.CostedWith.foldl._redArg, dCostedCombinator),
      (`Acorn.Or3.stepSlowCyclic, dStepCallsSlowCyclic),
      (`Acorn.Or3.stepSlowExtern, dStepCallsSlowExtern),
      (`Acorn.Or3.stepPapSlowCyclic, dStepPapSlowCyclic),
      (`Acorn.Or3.stepSlowAlloc, dStepCallsSlowAlloc),
      (`Acorn.Or3.stepCallsRecCosted, dStepCallsRecCosted),
      (`Acorn.Or3.stepCallsCombinator, dStepCallsCombinator),
      (slowPolySpecName, dSlowPolySpec),
      (`Acorn.Or3.stepSlowPoly, dStepSlowPoly),
      (`Acorn.Or3.custFoo._boxed, dFooBoxed),
      (`Acorn.Or3.custFoo._redArg, dFooRedArg),
      (`Acorn.Or3.stepPapFooBoxed, dStepPapFooBoxed),
      (`Acorn.Or3.stepFapFooRedArg, dStepFapFooRedArg),
      (`Acorn.Or3.MyEnum.ctorIdx._boxed, dCtorIdxBoxed),
      (`Acorn.Or3.stepPapCtorIdxBoxed, dStepPapCtorIdxBoxed),
      (`Acorn.Or3.polyCosted, dPolyCosted),
      (lhsSpecName, dBadLhsSpec),
      (nestedAtName, dBadNestedAt),
      (specCacheReusedName, dBadSpecCacheReused),
      (`Acorn.Or3.stepUsesSpecCache, dStepUsesSpecCache),
      (`Acorn.Or3.inlineCosted._lam_0, dInlineBadLam),
      (`Acorn.Or3.recParent._f._lam_0, dParentAuxBadLam)
    ]
    let intra := decls.map Prod.fst
    let luBase := mkLookup decls intra
      [(`Acorn.Or3, #[dFast, dSlowCyclic, dSlowCyclicBoxed, dSlowExtern, dSlowAlloc,
        dRecCosted, dStepCallsSlowCyclic, dStepCallsSlowExtern, dStepPapSlowCyclic,
        dStepCallsSlowAlloc, dStepCallsRecCosted, dStepCallsCombinator, dSlowPolySpec,
        dStepSlowPoly, dFooBoxed, dFooRedArg, dStepPapFooBoxed, dStepFapFooRedArg,
        dCtorIdxBoxed, dStepPapCtorIdxBoxed, dBadSpecCacheReused, dStepUsesSpecCache]),
       (`AcornContracts.Cost, #[dCostedCombinator])]
      (fun n _ => .ok (.fnVerified (formatName n)))
      [`Acorn.Or3.inlineCosted]
      [`Acorn.Or3.recParent._f]
      [`Acorn.Or3.fakeThm._f]
      [`Acorn.Or3.custFoo]
      [(`Acorn.Or3.MyEnum.ctorIdx, `Acorn.Or3.MyEnum.ctorIdx._impl)]
      [`Acorn.CostedWith.foldl._redArg]
    let luBadLhsSpec := mkLookup decls intra
      [(`Acorn.Or3, #[dPolyCosted, dBadLhsSpec])]
    let luBadNestedAt := mkLookup decls intra
      [(`Acorn.Or3, #[dPolyCosted, dBadNestedAt])]
    let luInlineBadLam := mkLookup decls intra
      [(`Acorn.Or3, #[dInlineBadLam])]
      (fun n _ => .ok (.fnVerified (formatName n)))
      [`Acorn.Or3.inlineCosted]
    let luParentAuxBadLam := mkLookup decls intra
      [(`Acorn.Or3, #[dParentAuxBadLam])]
      (fun n _ => .ok (.fnVerified (formatName n)))
      []
      [`Acorn.Or3.recParent._f]
    let luInlineMissingMod := mkLookup decls intra []
      (fun n _ => .ok (.fnVerified (formatName n)))
      [`Acorn.Or3.inlineCosted]
    let mkStep (n : Name) (helpers : Array Name := #[`Acorn.Or3.fastOp])
        (combCalls : Nat := 0) : CostedDeclAudit := {
      mod := `Acorn.Or3, bucket := .primitivesExec, declName := n,
      returnsCosted := true, opHelpers := helpers, counts := { combinatorCalls := combCalls }
    }
    let auditedWithRec : Std.TreeMap Name Name nameCmp :=
      ({} : Std.TreeMap Name Name nameCmp).insert `Acorn.Or3.otherRecCosted `Acorn.Or3
    let bZeroObj : CodecBudgetSpec := ⟨64, 0, 256, 10, 10, 10⟩
    (verifyCostedDeclIR luBase (mkStep `Acorn.Or3.stepSlowCyclic)).isOk = false ∧
    (verifyCostedDeclIR luBase (mkStep `Acorn.Or3.stepSlowExtern)).isOk = false ∧
    (verifyCostedDeclIR luBase (mkStep `Acorn.Or3.stepPapSlowCyclic)).isOk = false ∧
    (verifyCostedDeclIR luBase (mkStep `Acorn.Or3.stepSlowAlloc) (fun _ => bZeroObj)).isOk = false ∧
    (verifyCostedDeclIR luBase (mkStep `Acorn.Or3.stepSlowAlloc)).isOk = true ∧
    (verifyCostedDeclIR luBase (mkStep `Acorn.Or3.stepSlowPoly #[] 1)).isOk = false ∧
    (verifyCostedDeclIR luBase (mkStep `Acorn.Or3.stepCallsRecCosted #[]) opHelperBudgetFor 64
      {}).isOk = false ∧
    (verifyCostedDeclIR luBase (mkStep `Acorn.Or3.stepCallsRecCosted #[]) opHelperBudgetFor 64
      auditedWithRec).isOk = true ∧
    (verifyCostedDeclIR luBase (mkStep `Acorn.Or3.stepCallsCombinator #[])).isOk = true ∧
    luBase.hasForbiddenCustomLowering `Acorn.Or3.custFoo._boxed = true ∧
    luBase.hasForbiddenCustomLowering `Acorn.Or3.custFoo._redArg = true ∧
    luBase.hasForbiddenCustomLowering `Acorn.Or3.custFoo._lam_0 = true ∧
    luBase.hasForbiddenCustomLowering custSpecLhsName = true ∧
    (luBase.verifiedCtorIdxImpl? `Acorn.Or3.MyEnum.ctorIdx._boxed).isSome = true ∧
    (verifyCostedDeclIR luBase (mkStep `Acorn.Or3.stepPapFooBoxed #[])).isOk = false ∧
    (verifyCostedDeclIR luBase (mkStep `Acorn.Or3.stepFapFooRedArg #[])).isOk = false ∧
    (verifyCostedDeclIR luBase (mkStep `Acorn.Or3.stepPapCtorIdxBoxed #[])).isOk = false ∧
    (extractOpFnAux luBase (fun _ => none) (fun _ _ => false) 16 [] []
      `Acorn.Or3.custFoo._boxed).isOk = false ∧
    (extractOpFnAux luBase (fun _ => none) (fun _ _ => false) 16 [] []
      `Acorn.Or3.custFoo._redArg).isOk = false ∧
    isCompiledVariantOf `Acorn.Or3.polyCosted lhsSpecName = true ∧
    isCompiledVariantOf `Acorn.Or3.polyCosted lhsSpecSuffixedName = true ∧
    isCompiledVariantOf `Acorn.Or3.polyCosted nestedAtName = true ∧
    isCompiledVariantOf `Acorn.Or3.polyCosted nestedAtLamName = true ∧
    isCompiledVariantOf `Acorn.Or3.polyCosted subSiblingSpecName = false ∧
    isCompiledVariantOf `Acorn.Or3.polyCosted noSpecAtName = false ∧
    (verifyCostedDeclIR luBadLhsSpec (mkStep `Acorn.Or3.polyCosted #[])).isOk = false ∧
    (verifyCostedDeclIR luBadNestedAt (mkStep `Acorn.Or3.polyCosted #[])).isOk = false ∧
    (verifyCostedDeclIR luBase (mkStep `Acorn.Or3.stepUsesSpecCache #[])).isOk = false ∧
    (verifyCostedDeclIR luInlineBadLam (mkStep `Acorn.Or3.inlineCosted #[])).isOk = false ∧
    (verifyCostedDeclIR luParentAuxBadLam (mkStep `Acorn.Or3.recParent._f #[])).isOk = false ∧
    (verifyCostedDeclIR luInlineMissingMod (mkStep `Acorn.Or3.inlineCosted #[])).isOk = false ∧
    (verifyCostedDeclIR luBase (mkStep `Acorn.Or3.fakeThm._f #[`Acorn.Or3.slowCyclic])).isOk =
      false := by
  decide

public theorem selfCheck_costedIR_f1_target_spoofing_closures :
    let dCombSpoof := mkFDecl `Acorn.CostedWith.foldl._lam_99
      (.vdecl (mkVar 1) .object (.fap `Acorn.CostedWith.foldl._lam_99 #[.var (mkVar 0)])
        (.ret (.var (mkVar 1))))
    let dCombNonKernelSpoof := mkFDecl `Acorn.CostedWith.foldl._lam_98
      (.vdecl (mkVar 1) .object (.fap `Acorn.CostedWith.foldl._lam_98 #[.var (mkVar 0)])
        (.ret (.var (mkVar 1))))
    let dCrossModSelfSpoof := mkFDecl `Acorn.Or3.stepCross._lam_99
      (.vdecl (mkVar 1) .object (.fap `Acorn.Or3.stepCross._lam_99 #[.var (mkVar 0)])
        (.ret (.var (mkVar 1))))
    let dSameModKernelSelfSpoof := mkFDecl `Acorn.Or3.stepKernelSelf._lam_99
      (.vdecl (mkVar 1) .object (.fap `Acorn.Or3.stepKernelSelf._lam_99 #[.var (mkVar 0)])
        (.ret (.var (mkVar 1))))
    let dOtherAudited := mkFDecl `Acorn.Or3.otherAudited
      (.vdecl (mkVar 1) .object (.fap `Acorn.Or3.otherAudited #[.var (mkVar 0)])
        (.ret (.var (mkVar 1))))
    let dOtherAuditedKernelSpoof := mkFDecl `Acorn.Or3.otherAudited._lam_99
      (.vdecl (mkVar 1) .object (.fap `Acorn.Or3.otherAudited._lam_99 #[.var (mkVar 0)])
        (.ret (.var (mkVar 1))))
    let dOtherAuditedRealRedArg := mkFDecl `Acorn.Or3.otherAudited._redArg
      (.vdecl (mkVar 1) .object (.fap `Acorn.Or3.otherAudited._redArg #[.var (mkVar 0)])
        (.ret (.var (mkVar 1))))
    let selfSpecSpoofName : Name :=
      nameOfSegs [.str "Acorn", .str "Or3", .str "stepKernelSpec", .str "_at_",
        .str "Acorn", .str "Or3", .str "stepKernelSpec", .str "spec_99"]
    let dSelfSpecSpoof := mkFDecl selfSpecSpoofName
      (.vdecl (mkVar 1) .object (.fap selfSpecSpoofName #[.var (mkVar 0)])
        (.ret (.var (mkVar 1))))
    let bindSpecSpoofName : Name :=
      nameOfSegs [.str "Bind", .str "bind", .str "_at_",
        .str "Acorn", .str "Or3", .str "stepBindSpec", .str "spec_99"]
    let dBindSpecSpoof := mkFDecl bindSpecSpoofName
      (.vdecl (mkVar 1) .object (.fap bindSpecSpoofName #[.var (mkVar 0)])
        (.ret (.var (mkVar 1))))
    let bindSpecRealName : Name :=
      nameOfSegs [.str "Bind", .str "bind", .str "_at_",
        .str "Acorn", .str "Or3", .str "stepGoodPos", .str "spec_0"]
    let dBindSpecReal := mkFDecl bindSpecRealName
      (.vdecl (mkVar 1) .object (.fap bindSpecRealName #[.var (mkVar 0)])
        (.ret (.var (mkVar 1))))
    let dStepCombSpoof := mkFDecl `Acorn.Or3.stepCombSpoof
      (.vdecl (mkVar 1) .object (.fap `Acorn.CostedWith.foldl._lam_99 #[.var (mkVar 0)])
        (.ret (.var (mkVar 1))))
    let dStepCombNonKernelSpoof := mkFDecl `Acorn.Or3.stepCombNonKernelSpoof
      (.vdecl (mkVar 1) .object (.fap `Acorn.CostedWith.foldl._lam_98 #[.var (mkVar 0)])
        (.ret (.var (mkVar 1))))
    let dStepCross := mkFDecl `Acorn.Or3.stepCross
      (.vdecl (mkVar 1) .object (.fap `Acorn.Or3.stepCross._lam_99 #[.var (mkVar 0)])
        (.ret (.var (mkVar 1))))
    let dStepKernelSelf := mkFDecl `Acorn.Or3.stepKernelSelf
      (.vdecl (mkVar 1) .object (.fap `Acorn.Or3.stepKernelSelf._lam_99 #[.var (mkVar 0)])
        (.ret (.var (mkVar 1))))
    let dStepKernelAud := mkFDecl `Acorn.Or3.stepKernelAud
      (.vdecl (mkVar 1) .object (.fap `Acorn.Or3.otherAudited._lam_99 #[.var (mkVar 0)])
        (.ret (.var (mkVar 1))))
    let dStepKernelSpec := mkFDecl `Acorn.Or3.stepKernelSpec
      (.vdecl (mkVar 1) .object (.fap selfSpecSpoofName #[.var (mkVar 0)])
        (.ret (.var (mkVar 1))))
    let dStepBindSpec := mkFDecl `Acorn.Or3.stepBindSpec
      (.vdecl (mkVar 1) .object (.fap bindSpecSpoofName #[.var (mkVar 0)])
        (.ret (.var (mkVar 1))))
    let dStepGoodPos := mkFDecl `Acorn.Or3.stepGoodPos
      (.vdecl (mkVar 1) .object (.fap `Acorn.Or3.otherAudited #[.var (mkVar 0)])
        (.vdecl (mkVar 2) .object (.fap `Acorn.Or3.otherAudited._redArg #[.var (mkVar 1)])
          (.vdecl (mkVar 3) .object (.fap bindSpecRealName #[.var (mkVar 2)])
            (.ret (.var (mkVar 3))))))
    let dStepGoodPosSelf := mkFDecl `Acorn.Or3.stepGoodPos._redArg
      (.vdecl (mkVar 1) .object (.fap `Acorn.Or3.stepGoodPos #[.var (mkVar 0)])
        (.ret (.var (mkVar 1))))
    let dMissingOwnerCyclic := mkFDecl `Acorn.Or3.stepMissingOwner
      (.vdecl (mkVar 1) .object (.fap `Acorn.Or3.stepMissingOwner #[.var (mkVar 0)])
        (.ret (.var (mkVar 1))))
    let decls := [
      (`Acorn.CostedWith.foldl._lam_99, dCombSpoof),
      (`Acorn.CostedWith.foldl._lam_98, dCombNonKernelSpoof),
      (`Acorn.Or3.stepCross._lam_99, dCrossModSelfSpoof),
      (`Acorn.Or3.stepKernelSelf._lam_99, dSameModKernelSelfSpoof),
      (`Acorn.Or3.otherAudited, dOtherAudited),
      (`Acorn.Or3.otherAudited._lam_99, dOtherAuditedKernelSpoof),
      (`Acorn.Or3.otherAudited._redArg, dOtherAuditedRealRedArg),
      (selfSpecSpoofName, dSelfSpecSpoof),
      (bindSpecSpoofName, dBindSpecSpoof),
      (bindSpecRealName, dBindSpecReal),
      (`Acorn.Or3.stepCombSpoof, dStepCombSpoof),
      (`Acorn.Or3.stepCombNonKernelSpoof, dStepCombNonKernelSpoof),
      (`Acorn.Or3.stepCross, dStepCross),
      (`Acorn.Or3.stepKernelSelf, dStepKernelSelf),
      (`Acorn.Or3.stepKernelAud, dStepKernelAud),
      (`Acorn.Or3.stepKernelSpec, dStepKernelSpec),
      (`Acorn.Or3.stepBindSpec, dStepBindSpec),
      (`Acorn.Or3.stepGoodPos, dStepGoodPos),
      (`Acorn.Or3.stepGoodPos._redArg, dStepGoodPosSelf),
      (`Acorn.Or3.stepMissingOwner, dMissingOwnerCyclic)
    ]
    let intra := decls.map Prod.fst
    let kernelConsts := [
      `Acorn.CostedWith.foldl._lam_99,
      `Acorn.Or3.stepKernelSelf._lam_99,
      `Acorn.Or3.otherAudited,
      `Acorn.Or3.otherAudited._lam_99,
      selfSpecSpoofName,
      bindSpecSpoofName,
      `Acorn.Or3.stepCombSpoof,
      `Acorn.Or3.stepCross,
      `Acorn.Or3.stepKernelSelf,
      `Acorn.Or3.stepKernelAud,
      `Acorn.Or3.stepKernelSpec,
      `Acorn.Or3.stepBindSpec,
      `Acorn.Or3.stepGoodPos
    ]
    let lu := mkLookup decls intra
      [(`Acorn.Or3, #[dCombSpoof, dCombNonKernelSpoof, dSameModKernelSelfSpoof, dOtherAudited,
        dOtherAuditedKernelSpoof, dOtherAuditedRealRedArg, dSelfSpecSpoof,
        dBindSpecSpoof, dBindSpecReal, dStepCombSpoof, dStepCombNonKernelSpoof, dStepCross,
        dStepKernelSelf, dStepKernelAud, dStepKernelSpec, dStepBindSpec, dStepGoodPos,
        dStepGoodPosSelf]),
       (`Acorn.OtherMod, #[dCrossModSelfSpoof])]
      (fun n _ => .ok (.fnVerified (formatName n)))
      [] [] [] [] []
      [`Acorn.CostedWith.foldl]
      kernelConsts
    let luNoOwner : CostedIRLookup := {
      lu with
      declOwnerMod? := fun _ => none
      moduleDecls := fun m => if AcornArtifacts.nameEq m `Acorn.Or3 then some #[] else none
    }
    let audited : Std.TreeMap Name Name nameCmp :=
      ({} : Std.TreeMap Name Name nameCmp).insert `Acorn.Or3.otherAudited `Acorn.Or3
    let mkStep (n : Name) : CostedDeclAudit := {
      mod := `Acorn.Or3, bucket := .primitivesExec, declName := n,
      returnsCosted := true, opHelpers := #[]
    }
    (verifyCostedDeclIR lu (mkStep `Acorn.Or3.stepCombSpoof) opHelperBudgetFor 64 audited).isOk =
      false ∧
    (verifyCostedDeclIR lu (mkStep `Acorn.Or3.stepCombNonKernelSpoof) opHelperBudgetFor 64
      audited).isOk = false ∧
    (verifyCostedDeclIR lu (mkStep `Acorn.Or3.stepCross) opHelperBudgetFor 64 audited).isOk =
      false ∧
    (verifyCostedDeclIR lu (mkStep `Acorn.Or3.stepKernelSelf) opHelperBudgetFor 64 audited).isOk =
      false ∧
    (verifyCostedDeclIR lu (mkStep `Acorn.Or3.stepKernelAud) opHelperBudgetFor 64 audited).isOk =
      false ∧
    (verifyCostedDeclIR lu (mkStep `Acorn.Or3.stepKernelSpec) opHelperBudgetFor 64 audited).isOk =
      false ∧
    (verifyCostedDeclIR lu (mkStep `Acorn.Or3.stepBindSpec) opHelperBudgetFor 64 audited).isOk =
      false ∧
    isAuditedCostedTarget luNoOwner audited (mkStep `Acorn.Or3.stepMissingOwner)
      `Acorn.Or3.stepMissingOwner true `Acorn.Or3.stepMissingOwner = false ∧
    isAuditedCostedTarget luNoOwner audited (mkStep `Acorn.Or3.stepMissingOwner)
      `Acorn.Or3.stepMissingOwner true `Acorn.Or3.otherAudited = false ∧
    (verifyCostedDeclIR luNoOwner (mkStep `Acorn.Or3.stepMissingOwner) opHelperBudgetFor 64
      audited).isOk = false ∧
    (verifyCostedDeclIR lu (mkStep `Acorn.Or3.stepGoodPos) opHelperBudgetFor 64 audited).isOk =
      true := by
  decide

public theorem selfCheck_costedIR_prefix_and_spec_grammar_closures :
    let dSelfLamRedArg := mkFDecl `Acorn.Or3.step1._lam_99._redArg
      (.vdecl (mkVar 1) .object (.fap `Acorn.Or3.step1._lam_99._redArg #[.var (mkVar 0)])
        (.ret (.var (mkVar 1))))
    let dOtherAud := mkFDecl `Acorn.Or3.otherAudited
      (.vdecl (mkVar 1) .object (.fap `Acorn.Or3.otherAudited #[.var (mkVar 0)])
        (.ret (.var (mkVar 1))))
    let dOtherAudLamRedArg := mkFDecl `Acorn.Or3.otherAudited._lam_99._redArg
      (.vdecl (mkVar 1) .object (.fap `Acorn.Or3.otherAudited._lam_99._redArg #[.var (mkVar 0)])
        (.ret (.var (mkVar 1))))
    let kSpecSpoof : Name :=
      nameOfSegs [.str "Bind", .str "bind", .str "_at_",
        .str "Acorn", .str "Or3", .str "step1Spec", .str "spec_99"]
    let kSpecSpoofRedArg : Name := .str kSpecSpoof "_redArg"
    let dKSpecSpoofRedArg := mkFDecl kSpecSpoofRedArg
      (.vdecl (mkVar 1) .object (.fap kSpecSpoofRedArg #[.var (mkVar 0)])
        (.ret (.var (mkVar 1))))
    let combLamSpecRedArg : Name :=
      nameOfSegs [.str "Acorn", .str "CostedWith", .str "foldl", .str "_lam_99", .str "_at_",
        .str "Acorn", .str "Or3", .str "step2Comb", .str "spec_0", .str "_redArg"]
    let dCombLamSpecRedArg := mkFDecl combLamSpecRedArg
      (.vdecl (mkVar 1) .object (.fap combLamSpecRedArg #[.var (mkVar 0)])
        (.ret (.var (mkVar 1))))
    let listMapLamSpecRedArg : Name :=
      nameOfSegs [.str "List", .str "map", .str "_lam_99", .str "_at_",
        .str "Acorn", .str "Or3", .str "step2List", .str "spec_0", .str "_redArg"]
    let dListMapLamSpecRedArg := mkFDecl listMapLamSpecRedArg
      (.vdecl (mkVar 1) .object (.fap listMapLamSpecRedArg #[.var (mkVar 0)])
        (.ret (.var (mkVar 1))))
    let combLamMultiSpecRedArg : Name :=
      nameOfSegs [.str "Acorn", .str "CostedWith", .str "foldl", .str "_lam_99", .str "_redArg",
        .str "_at_", .str "Acorn", .str "Or3", .str "step2Comb", .str "spec_0", .str "_redArg"]
    let evilHelperRedArg : Name :=
      nameOfSegs [.str "Bind", .str "bind", .str "_at_",
        .str "Acorn", .str "Or3", .str "step3", .str "spec_0", .str "evilHelper", .str "_redArg"]
    let dEvilHelperRedArg := mkFDecl evilHelperRedArg
      (.vdecl (mkVar 1) .object (.fap evilHelperRedArg #[.var (mkVar 0)])
        (.ret (.var (mkVar 1))))
    let evilNestedSpecRedArg : Name :=
      nameOfSegs [.str "Bind", .str "bind", .str "_at_",
        .str "Acorn", .str "Or3", .str "step4", .str "spec_0", .str "evilSpec", .str "_at_",
        .str "Acorn", .str "Or3", .str "step4", .str "spec_0", .str "_redArg"]
    let dEvilNestedSpecRedArg := mkFDecl evilNestedSpecRedArg
      (.vdecl (mkVar 1) .object (.fap evilNestedSpecRedArg #[.var (mkVar 0)])
        (.ret (.var (mkVar 1))))
    let spoofCallerSpecRedArg : Name :=
      nameOfSegs [.str "Bind", .str "bind", .str "_at_",
        .str "Acorn", .str "Or3", .str "step5", .str "_lam_99", .str "spec_0", .str "_redArg"]
    let dSpoofCallerSpecRedArg := mkFDecl spoofCallerSpecRedArg
      (.vdecl (mkVar 1) .object (.fap spoofCallerSpecRedArg #[.var (mkVar 0)])
        (.ret (.var (mkVar 1))))
    let dStep1 := mkFDecl `Acorn.Or3.step1
      (.vdecl (mkVar 1) .object (.fap `Acorn.Or3.step1._lam_99._redArg #[.var (mkVar 0)])
        (.ret (.var (mkVar 1))))
    let dStep1Aud := mkFDecl `Acorn.Or3.step1Aud
      (.vdecl (mkVar 1) .object (.fap `Acorn.Or3.otherAudited._lam_99._redArg #[.var (mkVar 0)])
        (.ret (.var (mkVar 1))))
    let dStep1Spec := mkFDecl `Acorn.Or3.step1Spec
      (.vdecl (mkVar 1) .object (.fap kSpecSpoofRedArg #[.var (mkVar 0)])
        (.ret (.var (mkVar 1))))
    let dStep2Comb := mkFDecl `Acorn.Or3.step2Comb
      (.vdecl (mkVar 1) .object (.fap combLamSpecRedArg #[.var (mkVar 0)])
        (.ret (.var (mkVar 1))))
    let dStep2List := mkFDecl `Acorn.Or3.step2List
      (.vdecl (mkVar 1) .object (.fap listMapLamSpecRedArg #[.var (mkVar 0)])
        (.ret (.var (mkVar 1))))
    let dStep3 := mkFDecl `Acorn.Or3.step3
      (.vdecl (mkVar 1) .object (.fap evilHelperRedArg #[.var (mkVar 0)])
        (.ret (.var (mkVar 1))))
    let dStep4 := mkFDecl `Acorn.Or3.step4
      (.vdecl (mkVar 1) .object (.fap evilNestedSpecRedArg #[.var (mkVar 0)])
        (.ret (.var (mkVar 1))))
    let dStep5 := mkFDecl `Acorn.Or3.step5
      (.vdecl (mkVar 1) .object (.fap spoofCallerSpecRedArg #[.var (mkVar 0)])
        (.ret (.var (mkVar 1))))
    let goodRightNested : Name :=
      nameOfSegs [.str "Bind", .str "bind", .str "_at_",
        .str "Acorn", .str "Or3", .str "otherAudited", .str "_at_",
        .str "Acorn", .str "Or3", .str "stepGood", .str "spec_0", .str "spec_1", .str "_redArg"]
    let dGoodRightNested := mkFDecl goodRightNested
      (.vdecl (mkVar 1) .object (.fap goodRightNested #[.var (mkVar 0)])
        (.ret (.var (mkVar 1))))
    let goodLeftNested : Name :=
      nameOfSegs [.str "Bind", .str "bind", .str "_at_",
        .str "Acorn", .str "Or3", .str "otherAudited", .str "spec_0", .str "_at_",
        .str "Acorn", .str "Or3", .str "stepGood", .str "spec_1", .str "_redArg"]
    let dGoodLeftNested := mkFDecl goodLeftNested
      (.vdecl (mkVar 1) .object (.fap goodLeftNested #[.var (mkVar 0)])
        (.ret (.var (mkVar 1))))
    let goodCombNested : Name :=
      nameOfSegs [.str "List", .str "mapTR", .str "loop", .str "_at_",
        .str "Acorn", .str "CostedWith", .str "map", .str "_at_",
        .str "Acorn", .str "Or3", .str "stepGood", .str "spec_0", .str "spec_1", .str "_redArg"]
    let dGoodCombNested := mkFDecl goodCombNested
      (.vdecl (mkVar 1) .object (.fap goodCombNested #[.var (mkVar 0)])
        (.ret (.var (mkVar 1))))
    let dGoodSelfLamBoxed := mkFDecl `Acorn.Or3.stepGood._lam_0._boxed
      (.vdecl (mkVar 1) .object (.fap `Acorn.Or3.stepGood #[.var (mkVar 0)])
        (.ret (.var (mkVar 1))))
    let dStepGood := mkFDecl `Acorn.Or3.stepGood
      (.vdecl (mkVar 1) .object (.fap `Acorn.Or3.stepGood._lam_0._boxed #[.var (mkVar 0)])
        (.vdecl (mkVar 2) .object (.fap goodRightNested #[.var (mkVar 1)])
          (.vdecl (mkVar 3) .object (.fap goodLeftNested #[.var (mkVar 2)])
            (.vdecl (mkVar 4) .object (.fap goodCombNested #[.var (mkVar 3)])
              (.ret (.var (mkVar 4)))))))
    let decls := [
      (`Acorn.Or3.step1._lam_99._redArg, dSelfLamRedArg),
      (`Acorn.Or3.otherAudited, dOtherAud),
      (`Acorn.Or3.otherAudited._lam_99._redArg, dOtherAudLamRedArg),
      (kSpecSpoofRedArg, dKSpecSpoofRedArg),
      (combLamSpecRedArg, dCombLamSpecRedArg),
      (listMapLamSpecRedArg, dListMapLamSpecRedArg),
      (evilHelperRedArg, dEvilHelperRedArg),
      (evilNestedSpecRedArg, dEvilNestedSpecRedArg),
      (spoofCallerSpecRedArg, dSpoofCallerSpecRedArg),
      (`Acorn.Or3.step1, dStep1),
      (`Acorn.Or3.step1Aud, dStep1Aud),
      (`Acorn.Or3.step1Spec, dStep1Spec),
      (`Acorn.Or3.step2Comb, dStep2Comb),
      (`Acorn.Or3.step2List, dStep2List),
      (`Acorn.Or3.step3, dStep3),
      (`Acorn.Or3.step4, dStep4),
      (`Acorn.Or3.step5, dStep5),
      (goodRightNested, dGoodRightNested),
      (goodLeftNested, dGoodLeftNested),
      (goodCombNested, dGoodCombNested),
      (`Acorn.Or3.stepGood._lam_0._boxed, dGoodSelfLamBoxed),
      (`Acorn.Or3.stepGood, dStepGood)
    ]
    let intra := decls.map Prod.fst
    let modDecls := [(`Acorn.Or3, #[dSelfLamRedArg, dOtherAud, dOtherAudLamRedArg,
      dKSpecSpoofRedArg, dCombLamSpecRedArg, dListMapLamSpecRedArg, dEvilHelperRedArg,
      dEvilNestedSpecRedArg, dSpoofCallerSpecRedArg, dStep1, dStep1Aud, dStep1Spec,
      dStep2Comb, dStep2List, dStep3, dStep4, dStep5, dGoodRightNested, dGoodLeftNested,
      dGoodCombNested, dGoodSelfLamBoxed, dStepGood])]
    let kernelConsts := [
      `Acorn.Or3.step1,
      `Acorn.Or3.step1._lam_99,
      `Acorn.Or3.otherAudited,
      `Acorn.Or3.otherAudited._lam_99,
      `Acorn.Or3.step1Aud,
      `Acorn.Or3.step1Spec,
      kSpecSpoof,
      `Acorn.CostedWith.foldl,
      `Acorn.CostedWith.foldl._lam_99,
      `List.map,
      `List.map._lam_99,
      `Acorn.Or3.step2Comb,
      `Acorn.Or3.step2List,
      `Acorn.Or3.step3,
      nameOfSegs [.str "Bind", .str "bind", .str "_at_",
        .str "Acorn", .str "Or3", .str "step3", .str "spec_0", .str "evilHelper"],
      `Acorn.Or3.step4,
      nameOfSegs [.str "Bind", .str "bind", .str "_at_",
        .str "Acorn", .str "Or3", .str "step4", .str "spec_0", .str "evilSpec"],
      `Acorn.Or3.step5,
      `Acorn.Or3.step5._lam_99,
      `Acorn.Or3.stepGood
    ]
    let lu := mkLookup decls intra modDecls
      (fun n _ => .ok (.fnVerified (formatName n)))
      [] [] [] [] []
      [`Acorn.CostedWith.foldl, `Acorn.CostedWith.map]
      kernelConsts
    let luNoKernel : CostedIRLookup := { lu with isKernelConst := fun _ => false }
    let audited : Std.TreeMap Name Name nameCmp :=
      ({} : Std.TreeMap Name Name nameCmp).insert `Acorn.Or3.otherAudited `Acorn.Or3
    let mkStep (n : Name) (combCalls : Nat := 1) : CostedDeclAudit := {
      mod := `Acorn.Or3, bucket := .primitivesExec, declName := n,
      returnsCosted := true, opHelpers := #[], counts := { combinatorCalls := combCalls }
    }
    isSpecSeg "spec_0" = true ∧
    isSpecSeg "spec_12" = true ∧
    isSpecSeg "spec_" = false ∧
    isSpecSeg "spec_evil" = false ∧
    isCompiledVariantOfWith lu.isKernelConst `Acorn.Or3.step1 `Acorn.Or3.step1._lam_99._redArg =
      false ∧
    isCompiledVariantOfWith lu.isKernelConst `Acorn.Or3.step1Spec kSpecSpoofRedArg = false ∧
    isCompiledVariantOfWith lu.isKernelConst `Acorn.Or3.step3 evilHelperRedArg = false ∧
    isCompiledVariantOfWith luNoKernel.isKernelConst `Acorn.Or3.step3 evilHelperRedArg = false ∧
    isCompiledVariantOfWith lu.isKernelConst `Acorn.Or3.step4 evilNestedSpecRedArg = false ∧
    isCompiledVariantOfWith luNoKernel.isKernelConst `Acorn.Or3.step4 evilNestedSpecRedArg =
      false ∧
    isAuditedCostedTarget lu audited (mkStep `Acorn.Or3.step2Comb) `Acorn.Or3.step2Comb true
      combLamMultiSpecRedArg = false ∧
    (verifyCostedDeclIR lu (mkStep `Acorn.Or3.step1) opHelperBudgetFor 64 audited).isOk = false ∧
    (verifyCostedDeclIR lu (mkStep `Acorn.Or3.step1Aud) opHelperBudgetFor 64 audited).isOk =
      false ∧
    (verifyCostedDeclIR lu (mkStep `Acorn.Or3.step1Spec) opHelperBudgetFor 64 audited).isOk =
      false ∧
    (verifyCostedDeclIR lu (mkStep `Acorn.Or3.step2Comb) opHelperBudgetFor 64 audited).isOk =
      false ∧
    (verifyCostedDeclIR lu (mkStep `Acorn.Or3.step2List) opHelperBudgetFor 64 audited).isOk =
      false ∧
    (verifyCostedDeclIR lu (mkStep `Acorn.Or3.step3) opHelperBudgetFor 64 audited).isOk = false ∧
    (verifyCostedDeclIR luNoKernel (mkStep `Acorn.Or3.step3) opHelperBudgetFor 64 audited).isOk =
      false ∧
    (verifyCostedDeclIR lu (mkStep `Acorn.Or3.step4) opHelperBudgetFor 64 audited).isOk = false ∧
    (verifyCostedDeclIR luNoKernel (mkStep `Acorn.Or3.step4) opHelperBudgetFor 64 audited).isOk =
      false ∧
    (verifyCostedDeclIR lu (mkStep `Acorn.Or3.step5) opHelperBudgetFor 64 audited).isOk = false ∧
    (verifyCostedDeclIR lu (mkStep `Acorn.Or3.stepGood) opHelperBudgetFor 64 audited).isOk =
      true := by
  decide

public theorem selfCheck_costedIR_target_variant_coverage_closures :
    let mkSpec (callee caller : Name) (specSeg : String) : Name :=
      .str ((callee.appendCore `_at_).appendCore caller) specSeg
    let specMarkerDecl : Name := `Acorn.Or3.spec_0
    let specMarkerSpec : Name := mkSpec specMarkerDecl `Acorn.Or3.stepMarker "spec_0"
    let dSpecMarkerSpec := mkFDecl specMarkerSpec
      (.vdecl (mkVar 1) .object (.fap specMarkerSpec #[.var (mkVar 0)]) (.ret (.var (mkVar 1))))
    let dStepMarker := mkFDecl `Acorn.Or3.stepMarker
      (.vdecl (mkVar 1) .object (.fap specMarkerSpec #[.var (mkVar 0)]) (.ret (.var (mkVar 1))))
    let balancedMarkerDecl : Name :=
      nameOfSegs [.str "Acorn", .str "Or3", .str "a", .str "_at_", .str "b", .str "spec_0"]
    let balancedMarkerSpec : Name := mkSpec `Bind.bind balancedMarkerDecl "spec_1"
    let dBalancedMarkerSpec := mkFDecl balancedMarkerSpec
      (.vdecl (mkVar 1) .object (.fap balancedMarkerSpec #[.var (mkVar 0)]) (.ret (.var (mkVar 1))))
    let dStepBalanced := mkFDecl `Acorn.Or3.stepBalanced
      (.vdecl (mkVar 1) .object (.fap balancedMarkerSpec #[.var (mkVar 0)]) (.ret (.var (mkVar 1))))
    let r1 := mkSpec `Bind.bind `Acorn.Or3.stepDepth "spec_0"
    let r2 := mkSpec `Bind.bind r1 "spec_1"
    let r3 := mkSpec `Bind.bind r2 "spec_2"
    let r4 := mkSpec `Bind.bind r3 "spec_3"
    let r5 := mkSpec `Bind.bind r4 "spec_4"
    let r6 := mkSpec `Bind.bind r5 "spec_5"
    let r7 := mkSpec `Bind.bind r6 "spec_6"
    let r8 := mkSpec `Bind.bind r7 "spec_7"
    let dR8 := mkFDecl r8
      (.vdecl (mkVar 1) .object (.fap r8 #[.var (mkVar 0)]) (.ret (.var (mkVar 1))))
    let dStepDepth8 := mkFDecl `Acorn.Or3.stepDepth
      (.vdecl (mkVar 1) .object (.fap r8 #[.var (mkVar 0)]) (.ret (.var (mkVar 1))))
    let l0 := `List.foldl._at_.Array.appendList.spec_0
    let l1 := mkSpec l0 `Acorn.Or3.stepAppendDepth "spec_0"
    let l2 := mkSpec l1 `Acorn.Or3.stepAppendDepth "spec_1"
    let l3 := mkSpec l2 `Acorn.Or3.stepAppendDepth "spec_2"
    let l4 := mkSpec l3 `Acorn.Or3.stepAppendDepth "spec_3"
    let l5 := mkSpec l4 `Acorn.Or3.stepAppendDepth "spec_4"
    let l6 := mkSpec l5 `Acorn.Or3.stepAppendDepth "spec_5"
    let l7 := mkSpec l6 `Acorn.Or3.stepAppendDepth "spec_6"
    let dL7 := mkFDecl l7
      (.vdecl (mkVar 1) .object (.fap l7 #[.var (mkVar 0)]) (.ret (.var (mkVar 1))))
    let dStepAppendDepth := mkFDecl `Acorn.Or3.stepAppendDepth
      (.vdecl (mkVar 1) .object (.fap l7 #[.var (mkVar 0)]) (.ret (.var (mkVar 1))))
    let dR6 := mkFDecl r6
      (.vdecl (mkVar 1) .object (.fap r6 #[.var (mkVar 0)]) (.ret (.var (mkVar 1))))
    let dStepDepthGood := mkFDecl `Acorn.Or3.stepDepthGood
      (.vdecl (mkVar 1) .object (.fap r6 #[.var (mkVar 0)]) (.ret (.var (mkVar 1))))
    let decls := [
      (specMarkerSpec, dSpecMarkerSpec),
      (`Acorn.Or3.stepMarker, dStepMarker),
      (balancedMarkerSpec, dBalancedMarkerSpec),
      (`Acorn.Or3.stepBalanced, dStepBalanced),
      (r8, dR8),
      (`Acorn.Or3.stepDepth, dStepDepth8),
      (l7, dL7),
      (`Acorn.Or3.stepAppendDepth, dStepAppendDepth),
      (r6, dR6),
      (`Acorn.Or3.stepDepthGood, dStepDepthGood)
    ]
    let intra := decls.map Prod.fst
    let modDecls := [(`Acorn.Or3, #[dSpecMarkerSpec, dStepMarker, dBalancedMarkerSpec,
      dStepBalanced, dR8, dStepDepth8, dL7, dStepAppendDepth, dR6, dStepDepthGood])]
    let kernelConsts := [
      specMarkerDecl,
      `Acorn.Or3.stepMarker,
      balancedMarkerDecl,
      `Acorn.Or3.stepBalanced,
      `Acorn.Or3.stepDepth,
      `Acorn.Or3.stepAppendDepth,
      `Acorn.Or3.stepDepthGood,
      `Bind.bind,
      `List.foldl,
      `Array.appendList
    ]
    let lu := mkLookup decls intra modDecls
      (fun n _ => .ok (.fnVerified (formatName n)))
      [] [] [] [] [] [] kernelConsts
    let audited : Std.TreeMap Name Name nameCmp :=
      (({} : Std.TreeMap Name Name nameCmp).insert specMarkerDecl `Acorn.Or3).insert
        balancedMarkerDecl `Acorn.Or3
    let auditedWithDepth : Std.TreeMap Name Name nameCmp :=
      audited.insert `Acorn.Or3.stepDepth `Acorn.Or3
    let mkStep (n : Name) : CostedDeclAudit := {
      mod := `Acorn.Or3, bucket := .primitivesExec, declName := n,
      returnsCosted := true, opHelpers := #[], counts := { combinatorCalls := 1 }
    }
    isAuditedCostedTarget lu audited (mkStep `Acorn.Or3.stepMarker) `Acorn.Or3.stepMarker true
      specMarkerSpec = false ∧
    isCompiledVariantOfWith lu.isKernelConst `Acorn.Or3.stepMarker specMarkerSpec = false ∧
    (verifyCostedDeclIR lu (mkStep `Acorn.Or3.stepMarker) opHelperBudgetFor 64 audited).isOk =
      false ∧
    isAuditedCostedTarget lu audited (mkStep `Acorn.Or3.stepBalanced) `Acorn.Or3.stepBalanced true
      balancedMarkerSpec = false ∧
    isCompiledVariantOfWith lu.isKernelConst balancedMarkerDecl balancedMarkerSpec = false ∧
    (verifyCostedDeclIR lu (mkStep `Acorn.Or3.stepBalanced) opHelperBudgetFor 64 audited).isOk =
      false ∧
    isAuditedCostedTarget lu audited (mkStep `Acorn.Or3.stepDepth) `Acorn.Or3.stepDepth true r8 =
      false ∧
    isCompiledVariantOfWith lu.isKernelConst `Acorn.Or3.stepDepth r8 = false ∧
    (verifyCostedDeclIR lu (mkStep `Acorn.Or3.stepDepth) opHelperBudgetFor 64 audited).isOk =
      false ∧
    isAuditedCostedTarget lu audited (mkStep `Acorn.Or3.stepAppendDepth)
      `Acorn.Or3.stepAppendDepth true l7 = false ∧
    isCompiledVariantOfWith lu.isKernelConst `Acorn.Or3.stepAppendDepth l7 = false ∧
    (verifyCostedDeclIR lu (mkStep `Acorn.Or3.stepAppendDepth) opHelperBudgetFor 64 audited).isOk =
      false ∧
    isAuditedCostedTarget lu auditedWithDepth (mkStep `Acorn.Or3.stepDepthGood)
      `Acorn.Or3.stepDepthGood true r6 = true ∧
    isCompiledVariantOfWith lu.isKernelConst `Acorn.Or3.stepDepth r6 = true ∧
    (verifyCostedDeclIR lu (mkStep `Acorn.Or3.stepDepthGood) opHelperBudgetFor 64
      auditedWithDepth).isOk = true := by
  decide

public theorem selfCheck_costedIR_ctorIdx_polarity_closures :
    let indCtorIdx : Name := `Acorn.Or3.MyInd.ctorIdx
    let indCtorIdxImpl : Name := `Acorn.Or3.MyInd.ctorIdx._impl
    let spoofCyclic : Name :=
      nameOfSegs [.str "Acorn", .str "Or3", .str "MyInd", .str "ctorIdx", .str "_at_",
        .str "Evil", .str "ctorIdx"]
    let spoofLinear : Name :=
      nameOfSegs [.str "Acorn", .str "Or3", .str "MyInd", .str "ctorIdx", .str "_redArg",
        .str "_at_", .str "EvilLin", .str "ctorIdx"]
    let spoofInlined : Name :=
      nameOfSegs [.str "Acorn", .str "Or3", .str "MyInd", .str "ctorIdx", .str "_at_",
        .str "EvilInline", .str "ctorIdx"]
    let otherCtorIdx : Name := `Acorn.Or3.Other.ctorIdx
    let dImpl := mkFDecl indCtorIdxImpl mkConstRetBody
    let dSpoofCyclic := mkFDecl spoofCyclic
      (.vdecl (mkVar 1) .object (.fap spoofCyclic #[.var (mkVar 0)]) (.ret (.var (mkVar 1))))
    let dSpoofLinear := mkFDecl spoofLinear
      (.vdecl (mkVar 1) .object (.fap `Array.toList #[.var (mkVar 0)]) (.ret (.var (mkVar 1))))
    let dOtherCyclic := mkFDecl otherCtorIdx
      (.vdecl (mkVar 1) .object (.fap otherCtorIdx #[.var (mkVar 0)]) (.ret (.var (mkVar 1))))
    let dCostedClean := mkFDecl `Acorn.Or3.stepClean mkConstRetBody
    let decls := [
      (indCtorIdxImpl, dImpl),
      (spoofCyclic, dSpoofCyclic),
      (spoofLinear, dSpoofLinear),
      (otherCtorIdx, dOtherCyclic),
      (`Acorn.Or3.stepClean, dCostedClean)
    ]
    let intra := decls.map Prod.fst ++ [spoofInlined]
    let modDecls := [(`Acorn.Or3, #[dImpl, dSpoofCyclic, dSpoofLinear, dOtherCyclic, dCostedClean])]
    let lu := mkLookup decls intra modDecls
      (fun n _ => .ok (.fnVerified (formatName n)))
      [] [] [] [] [(indCtorIdx, indCtorIdxImpl)]
    let luMismatch : CostedIRLookup := {
      lu with
      verifiedCtorIdxImplExact? := fun fn =>
        if AcornArtifacts.nameEq fn otherCtorIdx then some indCtorIdxImpl else none
    }
    let mkNonCosted (h : Name) : CostedDeclAudit := {
      mod := `Acorn.Or3, bucket := .primitivesExec, declName := `Acorn.Or3.helperWrap,
      returnsCosted := false, opHelpers := #[h]
    }
    let mkCosted (h : Name) : CostedDeclAudit := {
      mod := `Acorn.Or3, bucket := .primitivesExec, declName := `Acorn.Or3.stepClean,
      returnsCosted := true, opHelpers := #[h]
    }
    let optNameEq (o : Option Name) (expected : Name) : Bool :=
      match o with
      | some n => AcornArtifacts.nameEq n expected
      | none => false
    optNameEq (lu.verifiedCtorIdxImpl? spoofCyclic) indCtorIdxImpl = true ∧
    (lu.verifiedCtorIdxImplExact? spoofCyclic).isNone = true ∧
    (resolveExactCtorIdxRedirect? lu spoofCyclic).isNone = true ∧
    optNameEq (lu.verifiedCtorIdxImpl? spoofLinear) indCtorIdxImpl = true ∧
    (lu.verifiedCtorIdxImplExact? spoofLinear).isNone = true ∧
    (resolveExactCtorIdxRedirect? lu spoofLinear).isNone = true ∧
    optNameEq (lu.verifiedCtorIdxImpl? spoofInlined) indCtorIdxImpl = true ∧
    (lu.verifiedCtorIdxImplExact? spoofInlined).isNone = true ∧
    (resolveExactCtorIdxRedirect? lu spoofInlined).isNone = true ∧
    (verifyCostedDeclIR lu (mkNonCosted spoofCyclic)).isOk = false ∧
    (verifyCostedDeclIR lu (mkNonCosted spoofLinear)).isOk = false ∧
    (verifyCostedDeclIR lu (mkNonCosted spoofInlined)).isOk = false ∧
    (verifyCostedDeclIR lu (mkCosted spoofInlined)).isOk = false ∧
    (verifyCostedDeclIR lu (mkCosted spoofCyclic)).isOk = false ∧
    (resolveExactCtorIdxRedirect? luMismatch otherCtorIdx).isNone = true ∧
    (verifyCostedDeclIR luMismatch (mkNonCosted otherCtorIdx)).isOk = false ∧
    optNameEq (resolveExactCtorIdxRedirect? lu indCtorIdx) indCtorIdxImpl = true ∧
    (verifyCostedDeclIR lu (mkNonCosted indCtorIdx)).isOk = true ∧
    (verifyCostedDeclIR lu (mkCosted indCtorIdx)).isOk = true := by
  decide

end AcornNativeRuntimeResources
