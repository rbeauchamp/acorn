module

public import AcornTools.Native.RuntimeResources.Metrics
public import AcornTools.Native.RuntimeResources.CostedCheck
import AcornTools.Artifacts

namespace AcornNativeRuntimeResources
open Lean

public def syntheticCostedPropMask (n : Name) : Option (Bool × List Bool) :=
  if AcornArtifacts.nameEq n `Subtype.mk then some (false, [false, false, false, true])
  else if AcornArtifacts.nameEq n `Test.PropThm then some (true, [])
  else none

public theorem selfCheck_costed_closedSubset :
    let type0 := Lean.Expr.sort (.succ .zero)
    let eMk := Lean.Expr.const `Acorn.CostedWith.mk []
    let ePrivMk := Lean.Expr.const (mkPrivName `AcornContracts.Cost `Acorn.CostedWith.mk) []
    let ePureMkCosted := Lean.Expr.app (.app (.const `Pure.mk []) (.const `Acorn.Costed [])) (.bvar 0)
    let ePureMkAlias := Lean.Expr.app (.app (.const `Pure.mk []) (.const `Test.MyCosted [])) (.bvar 0)
    let ePureMkPoly := Lean.Expr.app (.app (.const `Pure.mk []) (.bvar 0)) (.bvar 1)
    let ePureMkTrans := Lean.Expr.app (.app (.const `Pure.mk [])
      (.app (.app (.const `StateT []) (.const `Nat [])) (.const `Test.MyCosted []))) (.bvar 0)
    let ePureMkOpt := Lean.Expr.app (.app (.const `Pure.mk []) (.const `Option [])) (.bvar 0)
    let eInstEscape := Lean.Expr.app (.const `Test.polyHelper [])
      (.app (.const `Acorn.CostedWith.instPure []) (.const `Acorn.Site []))
    let eDirectPureInst := Lean.Expr.app (.app (.app (.app (.const `Pure.pure [])
      (.app (.const `Acorn.CostedWith []) (.const `Acorn.Site [])))
      (.app (.const `Acorn.CostedWith.instPure []) (.const `Acorn.Site [])))
      (.const `Nat [])) (.bvar 0)
    let eCandPure := Lean.Expr.app (.app (.app (.const `Acorn.CostedWith.pure [])
      (.const `Acorn.Site [])) (.const `Nat [])) (.bvar 0)
    let eCandPureAlias := Lean.Expr.app (.app (.app (.const `Pure.pure [])
      (.const `Test.MyCosted [])) (.bvar 0)) (.bvar 1)
    let eCandPurePoly := Lean.Expr.app (.app (.app (.const `Pure.pure [])
      (.bvar 2)) (.bvar 1)) (.bvar 0)
    let eCandPureOpt := Lean.Expr.app (.app (.app (.const `Pure.pure [])
      (.const `Test.MyOpt [])) (.bvar 1)) (.bvar 0)
    let ePureMkCycle := Lean.Expr.app (.app (.const `Pure.mk []) (.const `Test.Cycle [])) (.bvar 0)
    let fWrapCosted := Lean.Expr.app (.const `Test.Wrap []) (.const `Acorn.Costed [])
    let fWrapOptCosted := Lean.Expr.app (.const `Test.WrapOpt []) (.const `Acorn.Costed [])
    let fWrapCustom := Lean.Expr.app (.const `Test.Wrap []) (.const `Test.Custom [])
    let fEtaIdCustom := Lean.Expr.lam `α type0
      (.app (.const `Id []) (.app (.const `Test.Custom []) (.bvar 0))) .default
    let fEtaStateCustom := Lean.Expr.lam `α type0
      (.app (.app (.app (.const `StateT []) (.const `Nat [])) (.const `Option []))
        (.app (.const `Test.Custom []) (.bvar 0))) .default
    let fEtaLooseBVar := Lean.Expr.lam `α type0
      (.app (.app (.const `Except []) (.bvar 0)) (.bvar 0)) .default
    let fNestedLam := Lean.Expr.lam `α type0
      (.lam `β type0 (.app (.const `Option []) (.bvar 0)) .default) .default
    let fEtaExcept := Lean.Expr.lam `α type0
      (.app (.app (.const `Except []) (.const `String [])) (.bvar 0)) .default
    let ePureMkWrapCosted := Lean.Expr.app (.app (.const `Pure.mk []) fWrapCosted) (.bvar 0)
    let eCandPureWrapCosted := Lean.Expr.app (.app (.app (.const `Pure.pure [])
      fWrapCosted) (.bvar 1)) (.bvar 0)
    let ePureMkWrapOptCosted := Lean.Expr.app (.app (.const `Pure.mk []) fWrapOptCosted) (.bvar 0)
    let ePureMkWrapCustom := Lean.Expr.app (.app (.const `Pure.mk []) fWrapCustom) (.bvar 0)
    let ePureMkEtaIdCustom := Lean.Expr.app (.app (.const `Pure.mk []) fEtaIdCustom) (.bvar 0)
    let eCandPureEtaIdCustom := Lean.Expr.app (.app (.app (.const `Pure.pure [])
      fEtaIdCustom) (.bvar 1)) (.bvar 0)
    let ePureMkEtaStateCustom := Lean.Expr.app (.app (.const `Pure.mk []) fEtaStateCustom) (.bvar 0)
    let ePureMkEtaLooseBVar := Lean.Expr.app (.app (.const `Pure.mk []) fEtaLooseBVar) (.bvar 0)
    let ePureMkNestedLam := Lean.Expr.app (.app (.const `Pure.mk []) fNestedLam) (.bvar 0)
    let ePureMkEtaExcept := Lean.Expr.app (.app (.const `Pure.mk []) fEtaExcept) (.bvar 0)
    let eCandPureEtaExcept := Lean.Expr.app (.app (.app (.const `Pure.pure [])
      fEtaExcept) (.bvar 1)) (.bvar 0)
    (checkCostedExprClosedSubset syntheticCostedLookup .baselineExec `Test.a eMk).isOk = false ∧
    (checkCostedExprClosedSubset syntheticCostedLookup .baselineExec `Test.b ePrivMk).isOk = false ∧
    (checkCostedExprClosedSubset syntheticCostedLookup .baselineExec `Test.c ePureMkCosted).isOk = false ∧
    (checkCostedExprClosedSubset syntheticCostedLookup .baselineExec `Test.d ePureMkAlias).isOk = false ∧
    (checkCostedExprClosedSubset syntheticCostedLookup .baselineExec `Test.e ePureMkPoly).isOk = false ∧
    (checkCostedExprClosedSubset syntheticCostedLookup .baselineExec `Test.f ePureMkTrans).isOk = false ∧
    (checkCostedExprClosedSubset syntheticCostedLookup .baselineExec `Test.g ePureMkCycle).isOk = false ∧
    (checkCostedExprClosedSubset syntheticCostedLookup .baselineExec `Test.h ePureMkOpt).isOk = true ∧
    (checkCostedExprClosedSubset syntheticCostedLookup .baselineExec `Test.i eInstEscape).isOk = false ∧
    (checkCostedExprClosedSubset syntheticCostedLookup .baselineExec `Test.j eDirectPureInst).isOk = true ∧
    (checkCostedExprClosedSubset syntheticCostedLookup .baselineExec `Test.k eCandPure).isOk = true ∧
    (checkCostedExprClosedSubset syntheticCostedLookup .candidateExec `Test.l eDirectPureInst).isOk = false ∧
    (checkCostedExprClosedSubset syntheticCostedLookup .candidateExec `Test.m eCandPure).isOk = false ∧
    (checkCostedExprClosedSubset syntheticCostedLookup .candidateExec `Test.n eCandPureAlias).isOk = false ∧
    (checkCostedExprClosedSubset syntheticCostedLookup .candidateExec `Test.o eCandPurePoly).isOk = false ∧
    (checkCostedExprClosedSubset syntheticCostedLookup .candidateExec `Test.p eCandPureOpt).isOk = true ∧
    (checkCostedExprClosedSubset syntheticCostedLookup .baselineExec `Test.q ePureMkWrapCosted).isOk = false ∧
    (checkCostedExprClosedSubset syntheticCostedLookup .candidateExec `Test.r eCandPureWrapCosted).isOk = false ∧
    (checkCostedExprClosedSubset syntheticCostedLookup .baselineExec `Test.s ePureMkWrapOptCosted).isOk = false ∧
    (checkCostedExprClosedSubset syntheticCostedLookup .baselineExec `Test.t ePureMkWrapCustom).isOk = false ∧
    (checkCostedExprClosedSubset syntheticCostedLookup .baselineExec `Test.u ePureMkEtaIdCustom).isOk = false ∧
    (checkCostedExprClosedSubset syntheticCostedLookup .candidateExec `Test.v eCandPureEtaIdCustom).isOk = false ∧
    (checkCostedExprClosedSubset syntheticCostedLookup .baselineExec `Test.w ePureMkEtaStateCustom).isOk = false ∧
    (checkCostedExprClosedSubset syntheticCostedLookup .baselineExec `Test.x ePureMkEtaLooseBVar).isOk = false ∧
    (checkCostedExprClosedSubset syntheticCostedLookup .baselineExec `Test.y ePureMkNestedLam).isOk = false ∧
    (checkCostedExprClosedSubset syntheticCostedLookup .baselineExec `Test.z ePureMkEtaExcept).isOk = true ∧
    (checkCostedExprClosedSubset syntheticCostedLookup .candidateExec `Test.aa eCandPureEtaExcept).isOk = true := by
  decide

public theorem selfCheck_costed_op_closedSubset :
    let mkOpWith (val : Lean.Expr) : Lean.Expr :=
      .app (.app (.app (.app (.const `Acorn.CostedWith.op []) (.const `Acorn.Site []))
        (.const `Nat [])) (.const `Acorn.Site.read [])) val
    let mkOp (val : Lean.Expr) : Lean.Expr :=
      .app (.app (.app (.const `Acorn.Costed.op []) (.const `Nat []))
        (.const `Acorn.Site.read [])) val
    let mkCall (c : Name) : Lean.Expr := .app (.const c []) (.bvar 0)
    let eGetElem?List :=
      .app (.app (.const `GetElem?.getElem? []) (.app (.const `List []) (.const `Nat []))) (.bvar 0)
    let eGetElemList :=
      .app (.app (.const `GetElem.getElem []) (.app (.const `List []) (.const `Nat []))) (.bvar 0)
    let eGetElemAliasList :=
      .app (.app (.const `GetElem?.getElem? []) (.app (.const `Test.MyList []) (.const `Nat [])))
        (.bvar 0)
    let eGetElemPoly :=
      .app (.app (.const `GetElem.getElem []) (.bvar 0)) (.bvar 1)
    let eGetElemArray :=
      .app (.app (.const `GetElem.getElem []) (.app (.const `Array []) (.const `Nat []))) (.bvar 0)
    let eGetElemArrayOfList :=
      .app (.app (.const `GetElem?.getElem? [])
        (.app (.const `Array []) (.app (.const `List []) (.const `Nat [])))) (.bvar 0)
    let eGetElemVector :=
      .app (.app (.const `GetElem.getElem [])
        (.app (.app (.const `Vector []) (.const `Nat [])) (.lit (.natVal 4)))) (.bvar 0)
    let eGetElemByteArray :=
      .app (.app (.const `GetElem.getElem []) (.const `ByteArray [])) (.bvar 0)
    let eGetElemAliasArr :=
      .app (.app (.const `GetElem?.getElem? []) (.app (.const `Test.MyArr []) (.const `Nat [])))
        (.bvar 0)
    let eGetElemArrayBadIdx :=
      .app (.app (.app (.const `GetElem.getElem []) (.app (.const `Array []) (.const `Nat [])))
        (.bvar 0)) (.app (.const `List.length []) (.bvar 1))
    let eScalarDirect :=
      .app (.app (.const `Acorn.Binary32.add [])
        (.app (.const `Acorn.Portable.tanh []) (.bvar 0)))
        (.app (.const `Acorn.PortableTrig.sin []) (.bvar 0))
    let eLetBad :=
      .letE `v (.const `Nat []) (.app (.const `List.length []) (.bvar 0))
        (mkOpWith (.bvar 0)) false
    let eBetaBad :=
      .app (.lam `v (.const `Nat []) (mkOpWith (.bvar 0)) .default)
        (.app (.const `List.map []) (.bvar 0))
    let ePartialOpWith :=
      .app (.app (.app (.const `Acorn.CostedWith.op []) (.const `Acorn.Site []))
        (.const `Nat [])) (.const `Acorn.Site.read [])
    let ePartialOp :=
      .app (.app (.const `Acorn.Costed.op []) (.const `Nat [])) (.const `Acorn.Site.read [])
    let eBareOpWith := Lean.Expr.const `Acorn.CostedWith.op []
    let eBadSite :=
      .app (.app (.app (.app (.const `Acorn.CostedWith.op []) (.const `Acorn.Site []))
        (.const `Nat [])) (.app (.const `List.length []) (.bvar 0))) (.lit (.natVal 0))
    (checkCostedExprClosedSubset syntheticCostedLookup .primitivesExec `Test.op1 (mkOpWith (mkCall `List.getElem?))).isOk = false ∧
    (checkCostedExprClosedSubset syntheticCostedLookup .primitivesExec `Test.op2 (mkOpWith (mkCall `List.getElem))).isOk = false ∧
    (checkCostedExprClosedSubset syntheticCostedLookup .primitivesExec `Test.op3 (mkOpWith (mkCall `List.getD))).isOk = false ∧
    (checkCostedExprClosedSubset syntheticCostedLookup .primitivesExec `Test.op4 (mkOpWith (mkCall `List.drop))).isOk = false ∧
    (checkCostedExprClosedSubset syntheticCostedLookup .primitivesExec `Test.op5 (mkOpWith (mkCall `List.take))).isOk = false ∧
    (checkCostedExprClosedSubset syntheticCostedLookup .primitivesExec `Test.op6 (mkOpWith (mkCall `List.length))).isOk = false ∧
    (checkCostedExprClosedSubset syntheticCostedLookup .primitivesExec `Test.op7 (mkOpWith (mkCall `List.foldl))).isOk = false ∧
    (checkCostedExprClosedSubset syntheticCostedLookup .primitivesExec `Test.op8 (mkOpWith (mkCall `List.foldr))).isOk = false ∧
    (checkCostedExprClosedSubset syntheticCostedLookup .primitivesExec `Test.op9 (mkOpWith (mkCall `List.map))).isOk = false ∧
    (checkCostedExprClosedSubset syntheticCostedLookup .primitivesExec `Test.op10 (mkOpWith (mkCall `List.find?))).isOk = false ∧
    (checkCostedExprClosedSubset syntheticCostedLookup .primitivesExec `Test.op11 (mkOpWith (mkCall `List.findIdx?))).isOk = false ∧
    (checkCostedExprClosedSubset syntheticCostedLookup .primitivesExec `Test.op12 (mkOpWith (mkCall `Array.foldl))).isOk = false ∧
    (checkCostedExprClosedSubset syntheticCostedLookup .primitivesExec `Test.op13 (mkOpWith (mkCall `Array.map))).isOk = false ∧
    (checkCostedExprClosedSubset syntheticCostedLookup .primitivesExec `Test.op14 (mkOpWith (mkCall `Acorn.Poly.ActionMask.firstLegal))).isOk = false ∧
    (checkCostedExprClosedSubset syntheticCostedLookup .primitivesExec `Test.op15 (mkOpWith (mkCall `List.instGetElemNatLtLength))).isOk = false ∧
    (checkCostedExprClosedSubset syntheticCostedLookup .primitivesExec `Test.op16 (mkOpWith (mkCall `List.instGetElem?NatLtLength))).isOk = false ∧
    (checkCostedExprClosedSubset syntheticCostedLookup .primitivesExec `Test.op17 (mkOpWith eGetElem?List)).isOk = false ∧
    (checkCostedExprClosedSubset syntheticCostedLookup .primitivesExec `Test.op18 (mkOpWith eGetElemList)).isOk = false ∧
    (checkCostedExprClosedSubset syntheticCostedLookup .primitivesExec `Test.op19 (mkOpWith eGetElemAliasList)).isOk = false ∧
    (checkCostedExprClosedSubset syntheticCostedLookup .primitivesExec `Test.op20 (mkOpWith eGetElemPoly)).isOk = false ∧
    (checkCostedExprClosedSubset syntheticCostedLookup .primitivesExec `Test.op21 (mkOpWith eGetElemArrayBadIdx)).isOk = false ∧
    (checkCostedExprClosedSubset syntheticCostedLookup .baselineExec `Test.op22 (mkOp (mkCall `List.length))).isOk = false ∧
    (checkCostedExprClosedSubset syntheticCostedLookup .baselineExec `Test.op23 (mkOp (mkCall `Test.HelperGetD))).isOk = false ∧
    (checkCostedExprClosedSubset syntheticCostedLookup .primitivesExec `Test.op24 (mkOpWith (mkCall `Test.HelperGetD))).isOk = false ∧
    (checkCostedExprClosedSubset syntheticCostedLookup .primitivesExec `Test.op25 (mkOpWith (mkCall `Test.HelperHop1))).isOk = false ∧
    (checkCostedExprClosedSubset syntheticCostedLookup .primitivesExec `Test.op26 (mkOpWith (mkCall `Test.HelperFirstLegal))).isOk = false ∧
    (checkCostedExprClosedSubset syntheticCostedLookup .primitivesExec `Test.op27 (mkOpWith (mkCall `Test.HelperListGetElem?))).isOk = false ∧
    (checkCostedExprClosedSubset syntheticCostedLookup .primitivesExec `Test.op28 eLetBad).isOk = false ∧
    (checkCostedExprClosedSubset syntheticCostedLookup .primitivesExec `Test.op29 eBetaBad).isOk = false ∧
    (checkCostedExprClosedSubset syntheticCostedLookup .primitivesExec `Test.op30 ePartialOpWith).isOk = false ∧
    (checkCostedExprClosedSubset syntheticCostedLookup .baselineExec `Test.op31 ePartialOp).isOk = false ∧
    (checkCostedExprClosedSubset syntheticCostedLookup .primitivesExec `Test.op32 eBareOpWith).isOk = false ∧
    (checkCostedExprClosedSubset syntheticCostedLookup .primitivesExec `Test.op33 eBadSite).isOk = false ∧
    (checkCostedExprClosedSubset syntheticCostedLookup .primitivesExec `Test.op34 (mkOpWith (mkCall `Test.HelperRecBad))).isOk = false ∧
    (checkCostedExprClosedSubset syntheticCostedLookup .primitivesExec
      `Test.op35 (mkOpWith (mkCall `Test.HelperRecSafe))).isOk = false ∧
    (checkCostedExprClosedSubset syntheticCostedLookup .primitivesExec
      `Test.op36 (mkOpWith (mkCall `Test.HelperMutA))).isOk = false ∧
    (checkCostedExprClosedSubset syntheticCostedLookup .primitivesExec `Test.op37 (mkOpWith eScalarDirect)).isOk = true ∧
    (checkCostedExprClosedSubset syntheticCostedLookup .baselineExec `Test.op38 (mkOp eScalarDirect)).isOk = true ∧
    (checkCostedExprClosedSubset syntheticCostedLookup .primitivesExec `Test.op39 (mkOpWith (mkCall `Test.HelperScalar))).isOk = true ∧
    (checkCostedExprClosedSubset syntheticCostedLookup .primitivesExec `Test.op40 (mkOpWith eGetElemArray)).isOk = true ∧
    (checkCostedExprClosedSubset syntheticCostedLookup .primitivesExec `Test.op41 (mkOpWith eGetElemArrayOfList)).isOk = true ∧
    (checkCostedExprClosedSubset syntheticCostedLookup .primitivesExec `Test.op42 (mkOpWith eGetElemVector)).isOk = true ∧
    (checkCostedExprClosedSubset syntheticCostedLookup .primitivesExec `Test.op43 (mkOpWith eGetElemByteArray)).isOk = true ∧
    (checkCostedExprClosedSubset syntheticCostedLookup .primitivesExec `Test.op44 (mkOpWith eGetElemAliasArr)).isOk = true ∧
    let eSubtypeProofFold :=
      .app (.app (.app (.app (.const `Subtype.mk []) (.const `Nat [])) (.bvar 0))
        (.lit (.natVal 1))) (.app (.const `List.foldl []) (.bvar 1))
    let eSubtypeValFold :=
      .app (.app (.app (.app (.const `Subtype.mk []) (.const `Nat [])) (.bvar 0))
        (.app (.const `List.foldl []) (.bvar 1))) (.bvar 2)
    let ePropThmFold :=
      .app (.const `Test.PropThm []) (.app (.const `List.foldl []) (.bvar 0))
    (checkCostedExprClosedSubsetWithPropMask syntheticCostedLookup syntheticCostedPropMask .primitivesExec `Test.op45 (mkOpWith eSubtypeProofFold)).isOk = true ∧
    (checkCostedExprClosedSubsetWithPropMask syntheticCostedLookup syntheticCostedPropMask .primitivesExec `Test.op46 (mkOpWith eSubtypeValFold)).isOk = false ∧
    (checkCostedExprClosedSubsetWithPropMask syntheticCostedLookup syntheticCostedPropMask .primitivesExec `Test.op47 (mkOpWith ePropThmFold)).isOk = true ∧
    let eMultiArgBetaBad :=
      .app (.app
        (.lam `s (.const `Acorn.Site [])
          (.lam `v (.const `Nat [])
            (.app (.app (.app (.app (.const `Acorn.CostedWith.op []) (.const `Acorn.Site []))
              (.const `Nat [])) (.bvar 1)) (.bvar 0))
            .default)
          .default)
        (.const `Acorn.Site.read []))
        (.app (.const `List.length []) (.bvar 0))
    let eMultiArgBetaOk :=
      .app (.app
        (.lam `s (.const `Acorn.Site [])
          (.lam `v (.const `Acorn.Binary32 [])
            (.app (.app (.app (.app (.const `Acorn.CostedWith.op []) (.const `Acorn.Site []))
              (.const `Acorn.Binary32 [])) (.bvar 1)) (.bvar 0))
            .default)
          .default)
        (.const `Acorn.Site.read []))
        eScalarDirect
    let tyCostedNat :=
      Lean.Expr.app (.app (.const `Acorn.CostedWith []) (.const `Acorn.Site [])) (.const `Nat [])
    let tyCostedBin :=
      Lean.Expr.app (.app (.const `Acorn.CostedWith []) (.const `Acorn.Site []))
        (.const `Acorn.Binary32 [])
    let tyFn1Nat := Lean.Expr.forallE `v (.const `Nat []) tyCostedNat .default
    let tyFn2Nat := Lean.Expr.forallE `s (.const `Acorn.Site []) tyFn1Nat .default
    let tyFn2Bin :=
      Lean.Expr.forallE `s (.const `Acorn.Site [])
        (.forallE `v (.const `Acorn.Binary32 []) tyCostedBin .default) .default
    let eLetEta1Bad :=
      .letE `f tyFn1Nat
        (.lam `v (.const `Nat []) (mkOpWith (.bvar 0)) .default)
        (.app (.bvar 0) (.app (.const `List.length []) (.bvar 1))) false
    let eLetEta2Bad :=
      .letE `f tyFn2Nat
        (.lam `s (.const `Acorn.Site [])
          (.lam `v (.const `Nat [])
            (.app (.app (.app (.app (.const `Acorn.CostedWith.op []) (.const `Acorn.Site []))
              (.const `Nat [])) (.bvar 1)) (.bvar 0))
            .default)
          .default)
        (.letE `y (.const `Nat []) (.app (.const `List.length []) (.bvar 1))
          (.app (.app (.bvar 1) (.const `Acorn.Site.read [])) (.bvar 0)) false) false
    let eLetCurriedEtaBad :=
      .letE `f tyFn2Nat
        (.lam `s (.const `Acorn.Site [])
          (.lam `v (.const `Nat [])
            (.app (.app (.app (.app (.const `Acorn.CostedWith.op []) (.const `Acorn.Site []))
              (.const `Nat [])) (.bvar 1)) (.bvar 0))
            .default)
          .default)
        (.letE `g tyFn1Nat (.app (.bvar 0) (.const `Acorn.Site.read []))
          (.app (.bvar 0) (.app (.const `List.length []) (.bvar 2))) false) false
    let eScalarDirectOuter :=
      .app (.app (.const `Acorn.Binary32.add [])
        (.app (.const `Acorn.Portable.tanh []) (.bvar 1)))
        (.app (.const `Acorn.PortableTrig.sin []) (.bvar 1))
    let eLetEta2Ok :=
      .letE `f tyFn2Bin
        (.lam `s (.const `Acorn.Site [])
          (.lam `v (.const `Acorn.Binary32 [])
            (.app (.app (.app (.app (.const `Acorn.CostedWith.op []) (.const `Acorn.Site []))
              (.const `Acorn.Binary32 [])) (.bvar 1)) (.bvar 0))
            .default)
          .default)
        (.app (.app (.bvar 0) (.const `Acorn.Site.read [])) eScalarDirectOuter) false
    (checkCostedExprClosedSubset syntheticCostedLookup .primitivesExec `Test.op48 eMultiArgBetaBad).isOk = false ∧
    (checkCostedExprClosedSubset syntheticCostedLookup .primitivesExec `Test.op49 eMultiArgBetaOk).isOk = true ∧
    (checkCostedExprClosedSubset syntheticCostedLookup .primitivesExec `Test.op50 eLetEta1Bad).isOk = false ∧
    (checkCostedExprClosedSubset syntheticCostedLookup .primitivesExec `Test.op51 eLetEta2Bad).isOk = false ∧
    (checkCostedExprClosedSubset syntheticCostedLookup .primitivesExec `Test.op52 eLetCurriedEtaBad).isOk = false ∧
    (checkCostedExprClosedSubset syntheticCostedLookup .primitivesExec `Test.op53 eLetEta2Ok).isOk = true ∧
    (checkCostedExprClosedSubset syntheticCostedLookup .primitivesExec `Test.op54 (mkOpWith (mkCall `Vector.foldl))).isOk = false ∧
    (checkCostedExprClosedSubset syntheticCostedLookup .primitivesExec `Test.op55 (mkOpWith (mkCall `Vector.foldlM))).isOk = false ∧
    (checkCostedExprClosedSubset syntheticCostedLookup .primitivesExec `Test.op56 (mkOpWith (mkCall `Vector.foldr))).isOk = false ∧
    (checkCostedExprClosedSubset syntheticCostedLookup .primitivesExec `Test.op57 (mkOpWith (mkCall `Vector.foldrM))).isOk = false ∧
    (checkCostedExprClosedSubset syntheticCostedLookup .primitivesExec `Test.op58 (mkOpWith (mkCall `Vector.map))).isOk = false ∧
    (checkCostedExprClosedSubset syntheticCostedLookup .primitivesExec `Test.op59 (mkOpWith (mkCall `Vector.mapM))).isOk = false ∧
    (checkCostedExprClosedSubset syntheticCostedLookup .primitivesExec `Test.op60 (mkOpWith (mkCall `Vector.find?))).isOk = false ∧
    (checkCostedExprClosedSubset syntheticCostedLookup .primitivesExec `Test.op61 (mkOpWith (mkCall `Vector.findIdx?))).isOk = false ∧
    (checkCostedExprClosedSubset syntheticCostedLookup .primitivesExec `Test.op62 (mkOpWith (mkCall `Array.find?))).isOk = false ∧
    (checkCostedExprClosedSubset syntheticCostedLookup .primitivesExec `Test.op63 (mkOpWith (mkCall `Array.findIdx?))).isOk = false := by
  decide

public def syntheticDeepHopLookup (n : Name) : Option Lean.Expr :=
  match n with
  | .num (.str .anonymous "DeepHop") 0 => some (.bvar 0)
  | .num (.str .anonymous "DeepHop") (k + 1) =>
    some (.app (.const (.num (.str .anonymous "DeepHop") k) []) (.bvar 0))
  | _ => syntheticCostedLookup n

public theorem selfCheck_costed_correspondence_tightened :
    let mkOpWith (val : Lean.Expr) : Lean.Expr :=
      .app (.app (.app (.app (.const `Acorn.CostedWith.op []) (.const `Acorn.Site []))
        (.const `Nat [])) (.const `Acorn.Site.read [])) val
    let mkPureWith (val : Lean.Expr) : Lean.Expr :=
      .app (.app (.app (.const `Acorn.CostedWith.pure []) (.const `Acorn.Site []))
        (.const `Nat [])) val
    let mkPure (val : Lean.Expr) : Lean.Expr :=
      .app (.app (.const `Acorn.Costed.pure []) (.const `Nat [])) val
    let mkDirectPure (val : Lean.Expr) : Lean.Expr :=
      .app (.app (.app (.app (.const `Pure.pure [])
        (.app (.const `Acorn.CostedWith []) (.const `Acorn.Site [])))
        (.app (.const `Acorn.CostedWith.instPure []) (.const `Acorn.Site [])))
        (.const `Nat [])) val
    let mkChargeWith (site rest : Lean.Expr) : Lean.Expr :=
      .app (.app (.app (.app (.const `Acorn.CostedWith.charge []) (.const `Acorn.Site []))
        (.const `Nat [])) site) rest
    let mkIteWith (instDec : Lean.Expr) : Lean.Expr :=
      .app (.app (.app (.app (.app (.app (.const `Acorn.CostedWith.ite [])
        (.const `Acorn.Site [])) (.const `Nat [])) (.const `True [])) instDec)
        (.lam `_ (.const `Unit []) (mkOpWith (.lit (.natVal 0))) .default))
        (.lam `_ (.const `Unit []) (mkOpWith (.lit (.natVal 1))) .default)
    let mkDiteWith (instDec : Lean.Expr) : Lean.Expr :=
      .app (.app (.app (.app (.app (.app (.const `Acorn.CostedWith.dite [])
        (.const `Acorn.Site [])) (.const `Nat [])) (.const `True [])) instDec)
        (.lam `_ (.const `True []) (mkOpWith (.lit (.natVal 0))) .default))
        (.lam `_ (.const `False []) (mkOpWith (.lit (.natVal 1))) .default)
    let mkCall (c : Name) : Lean.Expr := .app (.const c []) (.bvar 0)
    let eValEscape := mkOpWith (.app (.const `Acorn.CostedWith.val []) (.bvar 0))
    let eValEscapeShort := mkOpWith (.app (.const `Acorn.Costed.val []) (.bvar 0))
    let eProjEscape := mkOpWith (.proj `Acorn.CostedWith 0 (.bvar 0))
    let ePureBad := mkPureWith (mkCall `List.foldl)
    let ePureShortBad := mkPure (mkCall `List.length)
    let ePureOk := mkPureWith (.lit (.natVal 0))
    let eDirectPureBad := mkDirectPure (mkCall `Array.replicate)
    let eDirectPureOk := mkDirectPure (.lit (.natVal 0))
    let ePurePartial1 :=
      .app (.const `Acorn.CostedWith.pure []) (.const `Acorn.Site [])
    let ePurePartial2 :=
      .app (.app (.const `Acorn.CostedWith.pure []) (.const `Acorn.Site [])) (.const `Nat [])
    let eDirectPurePartial1 :=
      .app (.const `Pure.pure [])
        (.app (.const `Acorn.CostedWith []) (.const `Acorn.Site []))
    let eDirectPurePartial2 :=
      .app (.app (.const `Pure.pure [])
        (.app (.const `Acorn.CostedWith []) (.const `Acorn.Site [])))
        (.app (.const `Acorn.CostedWith.instPure []) (.const `Acorn.Site []))
    let eDirectPurePartial3 :=
      .app (.app (.app (.const `Pure.pure [])
        (.app (.const `Acorn.CostedWith []) (.const `Acorn.Site [])))
        (.app (.const `Acorn.CostedWith.instPure []) (.const `Acorn.Site [])))
        (.const `Nat [])
    let tyCostedNat :=
      Lean.Expr.app (.app (.const `Acorn.CostedWith []) (.const `Acorn.Site [])) (.const `Nat [])
    let eLetDirectPurePartial2 :=
      .letE `p (.forallE `f (.const `Test.Fn []) tyCostedNat .default)
        (.lam `f (.const `Test.Fn []) (.app (.bvar 0) (.const `Nat [])) .default)
        (.app (.bvar 0) eDirectPurePartial2) false
    let eLetPurePartialBad :=
      .letE `p (.forallE `v (.const `Nat []) tyCostedNat .default)
        (.app (.app (.const `Acorn.CostedWith.pure []) (.const `Acorn.Site [])) (.const `Nat []))
        (.app (.bvar 0) (mkCall `List.length)) false
    let eChargeSiteBad := mkChargeWith (mkCall `List.length) (mkOpWith (.lit (.natVal 0)))
    let eChargeOk := mkChargeWith (.const `Acorn.Site.read []) (mkOpWith (.lit (.natVal 0)))
    let ePartialCharge :=
      .app (.app (.app (.const `Acorn.CostedWith.charge []) (.const `Acorn.Site []))
        (.const `Nat [])) (.const `Acorn.Site.read [])
    let eIteCondBad := mkIteWith (mkCall `List.any)
    let eDiteCondBad := mkDiteWith (mkCall `Array.contains)
    let eIteOk := mkIteWith (.const `instDecidableTrue [])
    let eToArrayEmpty :=
      mkOpWith (.app (.app (.const `List.toArray []) (.const `Nat []))
        (.app (.const `List.nil []) (.const `Nat [])))
    let eToArrayNonEmpty :=
      mkOpWith (.app (.app (.const `List.toArray []) (.const `Nat [])) (.bvar 0))
    let eDeepFail :=
      Lean.Expr.app (.const (.num (.str .anonymous "DeepHop") 3) []) (.bvar 0)
    let eDeepOk :=
      Lean.Expr.app (.const (.num (.str .anonymous "DeepHop") 1) []) (.bvar 0)
    let chk (b : ExecPackageBucket) (n : Name) (e : Lean.Expr) : Bool :=
      (checkCostedExprClosedSubset syntheticCostedLookup b n e).isOk
    let chkDepth (n : Name) (e : Lean.Expr) : Bool :=
      (checkCostedOpValueAtDepth syntheticDeepHopLookup syntheticDeepHopLookup
        (fun _ => none) 2 n e).isOk
    chk .primitivesExec `Test.t1 eValEscape = false ∧
    chk .primitivesExec `Test.t2 eValEscapeShort = false ∧
    chk .primitivesExec `Test.t3 eProjEscape = false ∧
    chk .primitivesExec `Test.t4 ePureBad = false ∧
    chk .baselineExec `Test.t5 ePureShortBad = false ∧
    chk .primitivesExec `Test.t6 ePureOk = true ∧
    chk .primitivesExec `Test.t7 eDirectPureBad = false ∧
    chk .primitivesExec `Test.t8 eLetPurePartialBad = false ∧
    chk .primitivesExec `Test.t9 eChargeSiteBad = false ∧
    chk .primitivesExec `Test.t10 eChargeOk = true ∧
    chk .primitivesExec `Test.t11 ePartialCharge = false ∧
    chk .primitivesExec `Test.t12 eIteCondBad = false ∧
    chk .primitivesExec `Test.t13 eDiteCondBad = false ∧
    chk .primitivesExec `Test.t14 eIteOk = true ∧
    chk .primitivesExec `Test.t15 eToArrayEmpty = true ∧
    chk .primitivesExec `Test.t16 eToArrayNonEmpty = false ∧
    chk .primitivesExec `Test.t17 (mkOpWith (mkCall `List.replicate)) = false ∧
    chk .primitivesExec `Test.t18 (mkOpWith (mkCall `Array.replicate)) = false ∧
    chk .primitivesExec `Test.t19 (mkOpWith (mkCall `Vector.replicate)) = false ∧
    chk .primitivesExec `Test.t20 (mkOpWith (mkCall `List.reverse)) = false ∧
    chk .primitivesExec `Test.t21 (mkOpWith (mkCall `ForIn.forIn)) = false ∧
    chk .primitivesExec `Test.t22 (mkOpWith (mkCall `Nat.fold)) = false ∧
    chk .primitivesExec `Test.t23 (mkOpWith (mkCall `Acorn.R2A2Cap.foldNat)) = false ∧
    chkDepth `Test.t24 eDeepFail = false ∧
    chkDepth `Test.t25 eDeepOk = true ∧
    chk .primitivesExec `Acorn.R2A2Cap.stepCoreCosted
      (mkOpWith (mkCall `List.replicate)) = false ∧
    chk .primitivesExec `Acorn.V2.AmortizedPlanner.learnAndPlanCosted
      (mkOpWith (mkCall `List.foldl)) = false ∧
    chk .primitivesExec `Acorn.V2.AmortizedPlanner.learnAndPlanCosted
      (mkOpWith (mkCall `List.replicate)) = true ∧
    chk .primitivesExec `Test.t29 eDirectPureOk = true ∧
    chk .primitivesExec `Test.t30 ePurePartial1 = false ∧
    chk .primitivesExec `Test.t31 ePurePartial2 = false ∧
    chk .primitivesExec `Test.t32 eDirectPurePartial1 = false ∧
    chk .primitivesExec `Test.t33 eDirectPurePartial2 = false ∧
    chk .primitivesExec `Test.t34 eDirectPurePartial3 = false ∧
    chk .primitivesExec `Test.t35 eLetDirectPurePartial2 = false := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide⟩

public theorem selfCheck_costed_b1_b4_hardening :
    let tyCostedNat :=
      Lean.Expr.app (.app (.const `Acorn.CostedWith []) (.const `Acorn.Site [])) (.const `Nat [])
    let mkOpWith (val : Lean.Expr) : Lean.Expr :=
      .app (.app (.app (.app (.const `Acorn.CostedWith.op []) (.const `Acorn.Site []))
        (.const `Nat [])) (.const `Acorn.Site.read [])) val
    let mkCall (c : Name) : Lean.Expr := .app (.const c []) (.bvar 0)
    let eMatchFold :=
      .app (.app (.app (.app (.const `Nat.casesOn [])
        (.lam `_ (.const `Nat []) tyCostedNat .default))
        (mkCall `List.foldl))
        (mkOpWith (.lit (.natVal 0))))
        (.lam `_ (.const `Nat []) (mkOpWith (.lit (.natVal 1))) .default)
    let eMatchVal :=
      .app (.app (.app (.app (.const `Nat.casesOn [])
        (.lam `_ (.const `Nat []) tyCostedNat .default))
        (.app (.const `Acorn.CostedWith.val []) (.bvar 0)))
        (mkOpWith (.lit (.natVal 0))))
        (.lam `_ (.const `Nat []) (mkOpWith (.lit (.natVal 1))) .default)
    let eMatchOk :=
      .app (.app (.app (.app (.const `Nat.casesOn [])
        (.lam `_ (.const `Nat []) tyCostedNat .default))
        (.bvar 0))
        (mkOpWith (.lit (.natVal 0))))
        (.lam `_ (.const `Nat []) (mkOpWith (.lit (.natVal 1))) .default)
    let eLetPairFold :=
      .app (.app (.app (.app (.app (.const `Prod.casesOn []) (.const `Nat [])) (.const `Nat []))
        (.lam `_ (.app (.app (.const `Prod []) (.const `Nat [])) (.const `Nat []))
          tyCostedNat .default))
        (.app (.app (.const `Prod.mk []) (mkCall `List.foldl)) (.lit (.natVal 0))))
        (.lam `a (.const `Nat [])
          (.lam `_b (.const `Nat []) (mkOpWith (.bvar 1)) .default) .default)
    let ePlainIteBad :=
      .app (.app (.app (.app (.app (.const `ite []) tyCostedNat) (.const `True []))
        (mkCall `List.any))
        (mkOpWith (.lit (.natVal 0))))
        (mkOpWith (.lit (.natVal 1)))
    let ePlainIteOk :=
      .app (.app (.app (.app (.app (.const `ite []) tyCostedNat) (.const `True []))
        (.const `instDecidableTrue []))
        (mkOpWith (.lit (.natVal 0))))
        (mkOpWith (.lit (.natVal 1)))
    let eWrapOpFold :=
      .app (.const `Test.WrapOp []) (mkCall `List.foldl)
    let eWrapOpVal :=
      .app (.const `Test.WrapOp []) (.app (.const `Acorn.CostedWith.val []) (.bvar 0))
    let eReplicateFold :=
      .app (.app (.app (.app (.app (.const `Acorn.CostedWith.replicate [])
        (.const `Acorn.Site [])) (.const `Nat [])) (.const `Acorn.Site.instCostSiteSite []))
        (.lit (.natVal 0))) (mkCall `List.foldl)
    let eListFoldCostedPos :=
      .app (.app (.app (.const `List.foldl [])
        (.lam `acc tyCostedNat (.lam `_ (.const `Nat []) (.bvar 1) .default) .default))
        (mkOpWith (.lit (.natVal 0)))) (.bvar 0)
    let eQSortCostedPos :=
      .app (.const `Array.qsort []) (.bvar 0)
    let eArrayMkNil :=
      mkOpWith (.app (.app (.const `Array.mk []) (.const `Nat []))
        (.app (.const `List.nil []) (.const `Nat [])))
    let eArrayMkNonEmpty :=
      mkOpWith (.app (.app (.const `Array.mk []) (.const `Nat [])) (.bvar 0))
    let eTopLevelValAdapter :=
      .app (.const `Acorn.CostedWith.val []) (mkOpWith (.lit (.natVal 0)))
    let forgedRatchetName :=
      mkPrivName `FakeMod `Acorn.V2.AmortizedPlanner.learnAndPlanCosted
    let lookupWrap (n : Name) : Option Lean.Expr :=
      match n with
      | .str (.str .anonymous "Test") "WrapOp" =>
        some (.lam `x (.const `Nat []) (mkOpWith (.bvar 0)) .default)
      | _ => syntheticCostedLookup n
    let specWrap (n : Name) : Option DeclArgSpec :=
      match n with
      | .str (.str .anonymous "Test") "WrapOp" => some ⟨false, false, true, [.value]⟩
      | _ => none
    let chkCosted (n : Name) (e : Lean.Expr) : Bool :=
      (checkCostedDeclClosedSubset lookupWrap specWrap isAllowedSyntheticExternal
        true .primitivesExec n e).isOk
    let chkAdapter (n : Name) (e : Lean.Expr) : Bool :=
      (checkCostedDeclClosedSubset lookupWrap specWrap isAllowedSyntheticExternal
        false .primitivesExec n e).isOk
    chkCosted `Test.b1_natBrec (mkOpWith (mkCall `Nat.brecOn)) = false ∧
    chkCosted `Test.b1_listBrec (mkOpWith (mkCall `List.brecOn)) = false ∧
    chkCosted `Test.b1_wfFix (mkOpWith (mkCall `WellFounded.fix)) = false ∧
    chkCosted `Test.b1_wfNatFix (mkOpWith (mkCall `WellFounded.Nat.fix)) = false ∧
    chkCosted `Test.b1_accRec (mkOpWith (mkCall `Acc.rec)) = false ∧
    chkCosted `Test.b1_accRecPrime (mkOpWith (mkCall `Acc.rec')) = false ∧
    chkCosted `Test.b1_accRecOnPrime (mkOpWith (mkCall `Acc.recOn')) = false ∧
    chkCosted `Test.b1_accNdrecPrime (mkOpWith (mkCall `Acc.ndrec')) = false ∧
    chkCosted `Test.b1_accNdrecOnPrime (mkOpWith (mkCall `Acc.ndrecOn')) = false ∧
    chkCosted `Test.b1_accRecC (mkOpWith (mkCall `Acc.recC)) = false ∧
    chkCosted `Test.b1_natRec (mkOpWith (mkCall `Nat.rec)) = false ∧
    chkCosted `Test.b1_listRec (mkOpWith (mkCall `List.rec)) = false ∧
    chkCosted `Test.b2_matchFold eMatchFold = false ∧
    chkCosted `Test.b2_matchVal eMatchVal = false ∧
    chkCosted `Test.b2_matchOk eMatchOk = true ∧
    chkCosted `Test.b2_letPairFold eLetPairFold = false ∧
    chkCosted `Test.b2_plainIteBad ePlainIteBad = false ∧
    chkCosted `Test.b2_plainIteOk ePlainIteOk = true ∧
    chkCosted `Test.b2_wrapOpFold eWrapOpFold = false ∧
    chkCosted `Test.b2_wrapOpVal eWrapOpVal = false ∧
    chkCosted `Test.b2_replicateFold eReplicateFold = false ∧
    chkCosted `Test.b2_listFoldCostedPos eListFoldCostedPos = false ∧
    chkCosted `Test.b2_qsortCostedPos eQSortCostedPos = false ∧
    chkAdapter `Test.b2_topLevelAdapter eTopLevelValAdapter = true ∧
    chkCosted `Test.b3_unlistedExt (mkOpWith (mkCall `Test.UnlistedOpaque)) = false ∧
    chkCosted `Test.b4_arrayMkNil eArrayMkNil = true ∧
    chkCosted `Test.b4_arrayMkNonEmpty eArrayMkNonEmpty = false ∧
    chkCosted `Test.b4_listBEq (mkOpWith (mkCall `List.instBEq)) = false ∧
    chkCosted `Test.b4_arrayBEq (mkOpWith (mkCall `Array.instBEq)) = false ∧
    chkCosted `Test.b4_vectorBEq (mkOpWith (mkCall `Vector.instBEq)) = false ∧
    chkCosted `Test.b4_arrayQsort (mkOpWith (mkCall `Array.qsort)) = false ∧
    chkCosted `Test.b4_listMergeSort (mkOpWith (mkCall `List.mergeSort)) = false ∧
    chkCosted forgedRatchetName (mkOpWith (mkCall `List.replicate)) = false := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide⟩


end AcornNativeRuntimeResources
