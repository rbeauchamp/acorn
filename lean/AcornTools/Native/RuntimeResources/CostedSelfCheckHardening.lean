module

public import AcornTools.Artifacts
public import AcornTools.Native.RuntimeResources.Metrics
public import AcornTools.Native.RuntimeResources.CostedAllowlist
public import AcornTools.Native.RuntimeResources.CostedCheck
public import AcornTools.Native.RuntimeResources.Costed

namespace AcornNativeRuntimeResources
open Lean

public theorem selfCheck_costed_r2_b1_b4_hardening :
    let type0 := Lean.Expr.sort (.succ .zero)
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
    let eWrapOpFold := .app (.const `Test.WrapOp []) (mkCall `List.foldl)
    let eWrapOpOk := .app (.const `Test.WrapOp []) (.lit (.natVal 0))
    let tyBindFn :=
      Lean.Expr.forallE `c tyCostedNat
        (.forallE `k (.forallE `_ (.const `Nat []) tyCostedNat .default) tyCostedNat .default)
        .default
    let eLetBindAlias :=
      .letE `b tyBindFn
        (.app (.app (.app (.const `Acorn.CostedWith.bind []) (.const `Acorn.Site []))
          (.const `Nat [])) (.const `Nat []))
        (.app (.app (.bvar 0) eMatchFold)
          (.lam `x (.const `Nat []) (mkOpWith (.bvar 0)) .default)) false
    let tyIteFn :=
      Lean.Expr.forallE `t tyCostedNat (.forallE `f tyCostedNat tyCostedNat .default) .default
    let eLetIteAlias :=
      .letE `f tyIteFn
        (.app (.app (.app (.const `ite []) tyCostedNat) (.const `True []))
          (.const `instDecidableTrue []))
        (.app (.app (.bvar 0) eWrapOpFold) (mkOpWith (.lit (.natVal 0)))) false
    let tyFnNatToCosted := Lean.Expr.forallE `x (.const `Nat []) tyCostedNat .default
    let eLetParamAlias :=
      .lam `g tyFnNatToCosted
        (.letE `f tyFnNatToCosted (.bvar 0)
          (.app (.bvar 0) (mkCall `List.foldl)) false) .default
    let eProjSingleBad :=
      .proj `Prod 0
        (.app (.app (.app (.app (.const `Prod.mk []) tyCostedNat) (.const `Unit []))
          eWrapOpFold) (.const `Unit.unit []))
    let ePureOptionBad :=
      .app (.app (.app (.app (.const `Pure.pure []) (.const `Option []))
        (.const `Option.instInhabited [])) tyCostedNat) eWrapOpFold
    let ePureOptionOk :=
      .app (.app (.app (.app (.const `Pure.pure []) (.const `Option []))
        (.const `Option.instInhabited [])) tyCostedNat) eWrapOpOk
    let eSneakyPolyCall :=
      .app (.app (.app (.const `Test.SneakyPoly []) tyCostedNat) (.bvar 0)) eWrapOpOk
    let ePureMatchCall :=
      .app (.app (.app (.app (.const `Test.PureMatch [])
        (.lam `_ (.const `Nat []) tyCostedNat .default)) (.bvar 0))
        eWrapOpOk) (.lam `_ (.const `Nat []) eWrapOpOk .default)
    let ePhantomArgCall :=
      .app (.app (.const `Test.PhantomHolder []) tyCostedNat)
        (.app (.const `Test.MyScan []) (.bvar 0))
    let eNatRecNonCosted :=
      .app (.app (.app (.app (.const `Nat.rec [])
        (.lam `_ (.const `Nat []) (.const `Nat []) .default))
        (.lit (.natVal 0)))
        (.lam `_ (.const `Nat []) (.lam `ih (.const `Nat []) (.bvar 0) .default) .default))
        (.bvar 0)
    let tyBVarConstNat :=
      Lean.Expr.forallE `α type0
        (.forallE `x (.app (.const `Test.ConstNat []) (.bvar 0)) tyCostedNat .default) .default
    let eBVarConstNatBad :=
      .lam `f tyBVarConstNat
        (.app (.app (.bvar 0) tyCostedNat) eNatRecNonCosted) .default
    let lookupR2 (n : Name) : Option Lean.Expr :=
      match n with
      | .str (.str .anonymous "Test") "WrapOp" =>
        some (.lam `x (.const `Nat []) (mkOpWith (.bvar 0)) .default)
      | .str (.str .anonymous "Test") "ConstNat" =>
        some (.lam `_ type0 (.const `Nat []) .default)
      | .str (.str .anonymous "Test") "MyScan" =>
        some (.lam `xs (.app (.const `List []) (.const `Nat [])) (mkCall `List.foldl) .default)
      | .str (.str .anonymous "Test") "PhantomHolder" =>
        some (.lam `_ type0
          (.lam `_ (.const `Nat []) (mkOpWith (.lit (.natVal 0))) .default) .default)
      | .str (.str .anonymous "Test") "SneakyPoly" =>
        some (.lam `_ type0
          (.lam `xs (.app (.const `List []) (.const `Nat []))
            (.lam `x (.bvar 1)
              (.app (.app (.app (.app (.app (.const `ite []) (.bvar 2)) (.const `True []))
                (mkCall `List.any)) (.bvar 0)) (.bvar 0)) .default) .default) .default)
      | .str (.str .anonymous "Test") "PureMatch" =>
        some (.lam `m (.forallE `_ (.const `Nat []) type0 .default)
          (.lam `n (.const `Nat [])
            (.lam `z (.app (.bvar 1) (.lit (.natVal 0)))
              (.lam `s (.forallE `k (.const `Nat []) (.app (.bvar 3) (.bvar 0)) .default)
                (.app (.app (.app (.app (.const `Nat.casesOn []) (.bvar 3)) (.bvar 2)) (.bvar 1))
                  (.bvar 0)) .default) .default) .default) .default)
      | _ => syntheticCostedLookup n
    let inductR2 (n : Name) : Option InductLookup :=
      match n with
      | .str (.str .anonymous "Test") "Box" => some (.induct false false 0 [] [[tyCostedNat]])
      | .str (.str .anonymous "Test") "NestedBox" =>
        some (.induct false false 0 [] [[.const `Test.Box []]])
      | .str (.str .anonymous "Test") "MyPropInd" => some (.induct true false 0 [] [])
      | _ => none
    let specR2 (n : Name) : Option DeclArgSpec :=
      match n with
      | .str (.str .anonymous "Test") "WrapOp" => some ⟨false, false, true, [.value]⟩
      | .str (.str .anonymous "Test") "SneakyPoly" =>
        some ⟨false, false, false, [.erased, .value, .polyParams [0]]⟩
      | .str (.str .anonymous "Test") "PureMatch" =>
        some ⟨false, false, false, [.erased, .value, .polyParams [0], .polyParams [0]]⟩
      | .str (.str .anonymous "Test") "PhantomHolder" =>
        some ⟨false, false, true, [.erased, .polyParams [0]]⟩
      | .str (.str .anonymous "Test") "MyScan" => some ⟨false, false, false, [.value]⟩
      | _ => none
    let chk (n : Name) (e : Lean.Expr) : Bool :=
      (checkCostedDeclClosedSubsetWithInducts lookupR2 inductR2 specR2
        isAllowedSyntheticExternal true .primitivesExec n e).isOk
    let isCostedTy (t : Lean.Expr) : Bool :=
      typeReturnsCosted (fun n _ => lookupR2 n) (fun n _ => inductR2 n) t
    isAllowedO1ExternalOp `Fin.foldlTR = false ∧
    isAllowedO1ExternalOp `Fin.hIterate = false ∧
    isAllowedO1ExternalOp `Fin.induction = false ∧
    isAllowedO1ExternalOp `UInt32.instDecidableExists = false ∧
    isAllowedO1ExternalOp `BitVec.ofBoolListLE = false ∧
    isAllowedO1ExternalOp `Acorn.Fake.visit = false ∧
    isAllowedO1ExternalOp `Acorn.Fake.read = false ∧
    isAllowedO1ExternalOp `UInt32.add = true ∧
    isAllowedO1ExternalOp `Fin.succ = true ∧
    isAllowedO1ExternalOp `BitVec.xor = true ∧
    isAllowedO1ExternalOp `Acorn.Site.read = true ∧
    isCostedTy (.const `Test.Box []) = true ∧
    isCostedTy (.const `Test.NestedBox []) = true ∧
    isCostedTy (.app (.const `Test.PolyBox []) tyCostedNat) = true ∧
    isCostedTy (.app (.app (.const `Sigma []) (.const `Nat []))
      (.lam `_ (.const `Nat []) tyCostedNat .default)) = true ∧
    isCostedTy (.app (.app (.const `PSigma []) (.const `Nat []))
      (.lam `_ (.const `Nat []) tyCostedNat .default)) = true ∧
    isCostedTy (.app (.const `Test.MyPropInd []) tyCostedNat) = false ∧
    isCostedTy (.app (.const `Test.ConstNat []) tyCostedNat) = false ∧
    chk `Test.r2_sneakyPoly eSneakyPolyCall = false ∧
    chk `Test.r2_pureMatch ePureMatchCall = true ∧
    chk `Test.r2_letBindAlias eLetBindAlias = false ∧
    chk `Test.r2_letIteAlias eLetIteAlias = false ∧
    chk `Test.r2_letParamAlias eLetParamAlias = false ∧
    chk `Test.r2_projSingleBad eProjSingleBad = false ∧
    chk `Test.r2_pureOptionBad ePureOptionBad = false ∧
    chk `Test.r2_pureOptionOk ePureOptionOk = true ∧
    chk `Test.r2_phantomDefense ePhantomArgCall = false ∧
    isAllowedO1ExternalOp `Nat.Fake.add = false ∧
    isAllowedO1ExternalOp `UInt32.Fake.add = false ∧
    isAllowedO1ExternalOp `ite.evil = false ∧
    isAllowedO1ExternalOp `Acorn.CostedWith.casesOn = false ∧
    chk `Test.r2_casesOnEscape (mkOpWith (mkCall `Acorn.CostedWith.casesOn)) = false ∧
    chk `Test.r2_recEscape (mkOpWith (mkCall `Acorn.CostedWith.rec)) = false ∧
    chk `Test.r2_bareUnlistedConst (.const `Test.UnlistedOpaque []) = false ∧
    chk `Test.r2_nonCostedRecInPos eNatRecNonCosted = false ∧
    chk `Test.r2_bvarConstNat eBVarConstNatBad = false := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide⟩

public theorem selfCheck_costed_r3_b1_b2_hardening :
    let type0 := Lean.Expr.sort (.succ .zero)
    let tyCostedNat :=
      Lean.Expr.app (.app (.const `Acorn.CostedWith []) (.const `Acorn.Site [])) (.const `Nat [])
    let mkOpWith (val : Lean.Expr) : Lean.Expr :=
      .app (.app (.app (.app (.const `Acorn.CostedWith.op []) (.const `Acorn.Site []))
        (.const `Nat [])) (.const `Acorn.Site.read [])) val
    let envDefVal (n : Name) : Option Lean.Expr :=
      match n with
      | .str (.str .anonymous "Test") "MyType" => some type0
      | .str (.str .anonymous "Test") "MyType2" => some (.const `Test.MyType [])
      | .str (.str .anonymous "Test") "AliasCosted" => some tyCostedNat
      | .str (.str .anonymous "Test") "ValueDef" => some (.lit (.natVal 0))
      | _ => none
    let envDefTy (n : Name) : Option Lean.Expr :=
      match n with
      | .str (.str .anonymous "Test") "MyType" => some (.sort (.succ (.succ .zero)))
      | .str (.str .anonymous "Test") "MyType2" => some (.sort (.succ (.succ .zero)))
      | .str (.str .anonymous "Test") "AliasCosted" => some (.const `Test.MyType2 [])
      | .str (.str .anonymous "Test") "ValueDef" => some (.const `Nat [])
      | _ => none
    let lookupTypeDef (n : Name) : Option Lean.Expr :=
      match envDefTy n, envDefVal n with
      | some ty, some val => if exprReducesToSort (fun m _ => envDefVal m) ty then some val else none
      | _, _ => none
    let natRecTy :=
      Lean.Expr.forallE `motive (.forallE `_ (.const `Nat []) type0 .default)
        (.forallE `zero (.app (.bvar 0) (.lit (.natVal 0)))
          (.forallE `succ
            (.forallE `n (.const `Nat [])
              (.forallE `ih (.app (.bvar 2) (.bvar 0))
                (.app (.bvar 3) (.app (.const `Nat.succ []) (.bvar 1))) .default) .default)
            (.forallE `t (.const `Nat []) (.app (.bvar 3) (.bvar 0)) .default) .default)
          .default) .default
    let listRecTy :=
      Lean.Expr.forallE `α type0
        (.forallE `motive (.forallE `_ (.app (.const `List []) (.bvar 0)) type0 .default)
          (.forallE `nil (.app (.bvar 0) (.app (.const `List.nil []) (.bvar 1)))
            (.forallE `cons
              (.forallE `h (.bvar 2)
                (.forallE `t (.app (.const `List []) (.bvar 3))
                  (.forallE `ih (.app (.bvar 3) (.bvar 0))
                    (.app (.bvar 4) (.app (.app (.const `List.cons []) (.bvar 2)) (.bvar 1)))
                    .default) .default) .default)
              (.forallE `xs (.app (.const `List []) (.bvar 3))
                (.app (.bvar 3) (.bvar 0)) .default) .default) .default) .default) .default
    let recLookup (n : Name) : Option (Nat × Nat × Nat × Lean.Expr × List Nat) :=
      match n with
      | .str (.str .anonymous "Nat") "rec" => some (1, 1, 2, natRecTy, [0, 1])
      | .str (.str .anonymous "List") "rec" => some (1, 2, 2, listRecTy, [0, 2])
      | _ => none
    let natMotive := Lean.Expr.lam `_ (.const `Nat []) (.const `Nat []) .default
    let natArgsUnusedIH : List Lean.Expr := [
      natMotive,
      .lit (.natVal 0),
      .lam `n (.const `Nat []) (.lam `ih (.const `Nat []) (.bvar 1) .default) .default,
      .bvar 0
    ]
    let listMotive :=
      Lean.Expr.lam `_ (.app (.const `List []) (.const `Nat [])) (.const `Nat []) .default
    let listArgsUnusedIH : List Lean.Expr := [
      .const `Nat [],
      listMotive,
      .lit (.natVal 0),
      .lam `h (.const `Nat [])
        (.lam `t (.app (.const `List []) (.const `Nat []))
          (.lam `ih (.const `Nat []) (.bvar 2) .default) .default) .default,
      .bvar 0
    ]
    let listArgsUsedIH : List Lean.Expr := [
      .const `Nat [],
      listMotive,
      .lit (.natVal 0),
      .lam `h (.const `Nat [])
        (.lam `t (.app (.const `List []) (.const `Nat []))
          (.lam `ih (.const `Nat []) (.bvar 0) .default) .default) .default,
      .bvar 0
    ]
    let listArgsEtaMinor : List Lean.Expr := [
      .const `Nat [],
      listMotive,
      .lit (.natVal 0),
      .bvar 1,
      .bvar 0
    ]
    let mkAppList (fn : Lean.Expr) (as : List Lean.Expr) : Lean.Expr :=
      as.foldl .app fn
    let chkWithRec (n : Name) (e : Lean.Expr) : Bool :=
      (checkCostedDeclClosedSubsetWithRec lookupTypeDef syntheticCostedLookup
        (isNonRecursiveRecAppWith recLookup) .primitivesExec n e).isOk
    exprReducesToSort (fun n _ => envDefVal n) (.const `Test.MyType []) = true ∧
    exprReducesToSort (fun n _ => envDefVal n) (.const `Test.MyType2 []) = true ∧
    exprReducesToSort (fun n _ => envDefVal n) (.const `Nat []) = false ∧
    typeReturnsCostedFailClosed (fun n _ => lookupTypeDef n) (fun _ _ => none)
      (.const `Test.AliasCosted []) = true ∧
    typeReturnsCostedFailClosed (fun n _ => lookupTypeDef n) (fun _ _ => none)
      (.app (.const `Option []) (.const `Test.AliasCosted [])) = true ∧
    typeReturnsCostedFailClosed (fun n _ => lookupTypeDef n) (fun _ _ => none)
      (.const `Test.ValueDef []) = false ∧
    isNonRecursiveRecAppWith recLookup `Nat.rec natArgsUnusedIH = false ∧
    isNonRecursiveRecAppWith recLookup `List.rec listArgsUnusedIH = true ∧
    isNonRecursiveRecAppWith recLookup `List.rec listArgsUsedIH = false ∧
    isNonRecursiveRecAppWith recLookup `List.rec listArgsEtaMinor = false ∧
    chkWithRec `Test.r3_natRecUnusedIH
      (mkOpWith (mkAppList (.const `Nat.rec []) natArgsUnusedIH)) = false ∧
    chkWithRec `Test.r3_listRecUnusedIH
      (mkOpWith (mkAppList (.const `List.rec []) listArgsUnusedIH)) = true ∧
    chkWithRec `Test.r3_listRecUsedIH
      (mkOpWith (mkAppList (.const `List.rec []) listArgsUsedIH)) = false := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide⟩

public theorem selfCheck_costed_v1_functor_and_existential :
    let type0 := Lean.Expr.sort (.succ .zero)
    let typeArrow := Lean.Expr.forallE `α type0 type0 .default
    let tyCostedSite := Lean.Expr.app (.const `Acorn.CostedWith []) (.const `Acorn.Site [])
    let tyCostedNat := Lean.Expr.app tyCostedSite (.const `Nat [])
    let lookupF (n : Name) : Option Lean.Expr :=
      match n with
      | .str (.str .anonymous "Test") "EarlyReturnT" =>
        some (.lam `ρ type0
          (.lam `m typeArrow
            (.lam `α type0
              (.app (.app (.app (.const `ExceptT []) (.bvar 2)) (.bvar 1)) (.bvar 0)) .default)
            .default) .default)
      | .str (.str .anonymous "Test") "AtomicT" =>
        some (.app (.const `StateRefT' []) (.const `IO.RealWorld []))
      | .str (.str .anonymous "Test") "BreakT" =>
        some (.const `OptionT [])
      | _ => syntheticCostedLookup n
    let fStateRefSafe :=
      Lean.Expr.app (.app (.app (.const `StateRefT' []) (.const `IO.RealWorld [])) (.const `Nat []))
        (.const `BaseIO [])
    let fStateRefCosted :=
      Lean.Expr.app (.app (.app (.const `StateRefT' []) (.const `IO.RealWorld [])) (.const `Nat []))
        tyCostedSite
    let fStateRefCustom :=
      Lean.Expr.app (.app (.app (.const `StateRefT' []) (.const `IO.RealWorld [])) (.const `Nat []))
        (.const `Test.Custom [])
    let fStateRefShort :=
      Lean.Expr.app (.app (.const `StateRefT' []) (.const `IO.RealWorld [])) (.const `Nat [])
    let fEarlySafe :=
      Lean.Expr.app (.app (.const `Test.EarlyReturnT []) (.const `Nat [])) (.const `IO [])
    let fAtomicSafe :=
      Lean.Expr.app (.app (.const `Test.AtomicT []) (.const `Nat [])) (.const `BaseIO [])
    let fNestedEarly :=
      Lean.Expr.app (.app (.const `StateT []) (.const `Nat []))
        (.app (.app (.const `Test.EarlyReturnT []) (.const `Bool [])) (.const `IO []))
    let fEarlyCosted :=
      Lean.Expr.app (.app (.const `Test.EarlyReturnT []) (.const `Nat [])) tyCostedSite
    let fEarlyCustom :=
      Lean.Expr.app (.app (.const `Test.EarlyReturnT []) (.const `Nat [])) (.const `Test.Custom [])
    let fAtomicCustom :=
      Lean.Expr.app (.app (.const `Test.AtomicT []) (.const `Nat [])) (.const `Test.Custom [])
    let fEarlyPolyErr :=
      Lean.Expr.app (.app (.const `Test.EarlyReturnT []) (.bvar 0)) (.const `IO [])
    let fEarlyPolyM :=
      Lean.Expr.app (.app (.const `Test.EarlyReturnT []) (.const `Nat [])) (.bvar 0)
    let fBreakSafe := Lean.Expr.app (.const `Test.BreakT []) (.const `IO [])
    let ePureEarlySafe :=
      Lean.Expr.app (.app (.app (.app (.const `Pure.pure []) fEarlySafe)
        (.const `ExceptT.instMonad [])) (.const `Nat [])) (.bvar 0)
    let ePureAtomicSafe :=
      Lean.Expr.app (.app (.app (.app (.const `Pure.pure []) fAtomicSafe)
        (.const `StateRefT'.instMonad [])) (.const `Nat [])) (.bvar 0)
    let ePureAtomicCustom :=
      Lean.Expr.app (.app (.app (.app (.const `Pure.pure []) fAtomicCustom)
        (.const `StateRefT'.instMonad [])) (.const `Nat [])) (.bvar 0)
    let chkNonCosted (n : Name) (e : Lean.Expr) : Bool :=
      (checkCostedDeclClosedSubset lookupF (fun _ => none) isAllowedSyntheticExternal
        false .baselineExec n e).isOk
    let agentCBFields : List Lean.Expr := [
      type0,
      .forallE `_ (.bvar 2) (.bvar 1) .default,
      .forallE `_ (.bvar 1) (.bvar 4) .default
    ]
    let sigmaFields : List Lean.Expr := [
      .bvar 1,
      .app (.bvar 1) (.bvar 0)
    ]
    let inductEx (n : Name) : Option InductLookup :=
      match n with
      | .str .anonymous "Nat" => some (.induct false true 0 [] [[], [.const `Nat []]])
      | .str .anonymous "Option" => some (.induct false false 1 [type0] [[], [.bvar 0]])
      | .str .anonymous "Sigma" =>
        some (.induct false false 2 [type0, .forallE `_ (.bvar 0) type0 .default] [sigmaFields])
      | .str (.str .anonymous "Test") "SafeChosen" =>
        some (.induct false false 0 [] [[.const `Nat []]])
      | .str (.str .anonymous "Test") "AgentCB" =>
        some (.induct false false 2 [type0, type0] [agentCBFields])
      | .str (.str .anonymous "Test") "HiddenBox" =>
        some (.induct false false 0 [] [[type0, .bvar 0]])
      | _ => none
    let ctorEx (n : Name) : Option (Nat × Nat × List Lean.Expr) :=
      match n with
      | .str (.str .anonymous "Sigma") "mk" => some (2, 2, sigmaFields)
      | .str (.str .anonymous "Option") "some" => some (1, 1, [.bvar 0])
      | .str (.str .anonymous "Option") "none" => some (1, 0, [])
      | .str (.str (.str .anonymous "Test") "AgentCB") "mk" => some (2, 3, agentCBFields)
      | .str (.str (.str .anonymous "Test") "HiddenBox") "mk" => some (0, 2, [type0, .bvar 0])
      | _ => none
    let casesOnEx (n : Name) : Option (Nat × Nat) :=
      match n with
      | .str (.str .anonymous "Bool") "casesOn" => some (2, 2)
      | _ => none
    let mkAgentCB (aTy bTy chosenTy : Lean.Expr) : Lean.Expr :=
      .app (.app (.app (.app (.app (.const `Test.AgentCB.mk []) aTy) bTy) chosenTy)
        (.lam `x aTy (.bvar 0) .default))
        (.lam `x chosenTy (.bvar 0) .default)
    let mkSigmaId (wTy val : Lean.Expr) : Lean.Expr :=
      .app (.app (.app (.app (.const `Sigma.mk []) type0) (.lam `α type0 (.bvar 0) .default))
        wTy) val
    let tySigmaId :=
      Lean.Expr.app (.app (.const `Sigma []) type0) (.lam `α type0 (.bvar 0) .default)
    let eSafeCB := mkAgentCB (.const `Nat []) (.const `Nat []) (.const `Test.SafeChosen [])
    let eCostedCB := mkAgentCB (.const `Nat []) (.const `Nat []) tyCostedNat
    let ePolyWitnessCB :=
      Lean.Expr.lam `α type0 (mkAgentCB (.const `Nat []) (.const `Nat []) (.bvar 0)) .default
    let ePolyOptWitnessCB :=
      Lean.Expr.lam `α type0
        (mkAgentCB (.const `Nat []) (.const `Nat []) (.app (.const `Option []) (.bvar 0))) .default
    let ePolyParamCB :=
      Lean.Expr.lam `α type0
        (mkAgentCB (.bvar 0) (.const `Nat []) (.const `Test.SafeChosen [])) .default
    let eLetSafeCB :=
      Lean.Expr.letE `raw (.app (.app (.const `Test.AgentCB []) (.const `Nat [])) (.const `Nat []))
        (.const `Test.HelperSafeCB []) eSafeCB false
    let eNestedSigmaBad :=
      Lean.Expr.app (.app (.app (.app (.const `Sigma.mk []) type0)
        (.lam `_ type0 tySigmaId .default))
        (.const `Nat [])) (mkSigmaId tyCostedNat (.bvar 0))
    let eIteMixed :=
      Lean.Expr.app (.app (.app (.app (.app (.const `ite []) tySigmaId) (.const `True []))
        (.const `instDecidableTrue []))
        (mkSigmaId (.const `Nat []) (.lit (.natVal 0))))
        (mkSigmaId tyCostedNat (.bvar 0))
    let eIteSafe :=
      Lean.Expr.app (.app (.app (.app (.app (.const `ite []) tySigmaId) (.const `True []))
        (.const `instDecidableTrue []))
        (mkSigmaId (.const `Nat []) (.lit (.natVal 0))))
        (mkSigmaId (.const `Nat []) (.lit (.natVal 1)))
    let eCasesOnMixed :=
      Lean.Expr.app (.app (.app (.app (.const `Bool.casesOn [])
        (.lam `_ (.const `Bool []) tySigmaId .default)) (.bvar 0))
        (mkSigmaId (.const `Nat []) (.lit (.natVal 0))))
        (mkSigmaId tyCostedNat (.bvar 0))
    let helperEx (n : Name) : Option Lean.Expr :=
      match n with
      | .str (.str .anonymous "Test") "HelperSafeCB" => some eSafeCB
      | .str (.str .anonymous "Test") "HelperCycle" => some (.const `Test.HelperCycle [])
      | _ => none
    let lookupFL (n : Name) (_ : List Level) : Option Lean.Expr := lookupF n
    let inductExL (n : Name) (_ : List Level) : Option InductLookup := inductEx n
    let ctorExL (n : Name) (_ : List Level) : Option (Nat × Nat × List Lean.Expr) := ctorEx n
    let helperExL (n : Name) (_ : List Level) : Option Lean.Expr := helperEx n
    let chkExist (val : Lean.Expr) : Bool :=
      existentialBodyMayPackCosted (fun _ _ => none) inductExL ctorExL casesOnEx helperExL val
    functorIsSafeNonCosted lookupFL fStateRefSafe = true ∧
    functorIsSafeNonCosted lookupFL fStateRefCosted = false ∧
    functorIsSafeNonCosted lookupFL fStateRefCustom = false ∧
    functorIsSafeNonCosted lookupFL fStateRefShort = false ∧
    functorIsSafeNonCosted lookupFL fEarlySafe = true ∧
    functorIsSafeNonCosted lookupFL fAtomicSafe = true ∧
    functorIsSafeNonCosted lookupFL fNestedEarly = true ∧
    functorIsSafeNonCosted lookupFL fEarlyCosted = false ∧
    functorIsSafeNonCosted lookupFL fEarlyCustom = false ∧
    functorIsSafeNonCosted lookupFL fAtomicCustom = false ∧
    functorIsSafeNonCosted lookupFL fEarlyPolyErr = true ∧
    functorIsSafeNonCosted lookupFL fEarlyPolyM = false ∧
    functorIsSafeNonCosted lookupFL fBreakSafe = true ∧
    functorIsSafeNonCosted lookupFL (.app (.const `Test.Wrap []) (.const `Acorn.Costed [])) = false ∧
    functorIsSafeNonCosted lookupFL (.app (.const `Test.WrapOpt []) (.const `Acorn.Costed [])) = false ∧
    functorIsSafeNonCosted lookupFL (.app (.const `Test.Wrap []) (.const `Test.Custom [])) = false ∧
    chkNonCosted `Test.v1_pureEarlySafe ePureEarlySafe = true ∧
    chkNonCosted `Test.v1_pureAtomicSafe ePureAtomicSafe = true ∧
    chkNonCosted `Test.v1_pureAtomicCustom ePureAtomicCustom = false ∧
    typeReturnsCostedConcreteFailClosed (fun _ _ => none) inductExL
      (.app (.app (.const `Test.AgentCB []) (.const `Nat [])) (.const `Nat [])) = false ∧
    typeReturnsCostedFailClosed (fun _ _ => none) inductExL
      (.app (.app (.const `Test.AgentCB []) (.const `Nat [])) (.const `Nat [])) = true ∧
    typeReturnsCostedConcreteFailClosed (fun _ _ => none) inductExL
      (.app (.app (.const `Test.AgentCB []) tyCostedNat) (.const `Nat [])) = true ∧
    typeReturnsCostedConcreteFailClosed (fun _ _ => none) inductExL
      (.app (.const `Test.HiddenBox []) tyCostedNat) = true ∧
    chkExist eSafeCB = false ∧
    chkExist eLetSafeCB = false ∧
    chkExist (.const `Test.HelperSafeCB []) = false ∧
    chkExist eCostedCB = true ∧
    chkExist ePolyWitnessCB = true ∧
    chkExist ePolyOptWitnessCB = true ∧
    chkExist ePolyParamCB = true ∧
    chkExist (mkSigmaId tyCostedNat (.bvar 0)) = true ∧
    chkExist (mkSigmaId (.const `Nat []) (.lit (.natVal 0))) = false ∧
    chkExist eNestedSigmaBad = true ∧
    chkExist eIteMixed = true ∧
    chkExist eIteSafe = false ∧
    chkExist eCasesOnMixed = true ∧
    chkExist (.const `Test.HelperCycle []) = true ∧
    chkExist (.const `Test.OpaqueExternal []) = true ∧
    chkExist (mkSigmaId (.proj `Prod 0 (.const `Test.Pair [])) (.bvar 0)) = true ∧
    chkExist (mkSigmaId tySigmaId (.bvar 0)) = true := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

public theorem selfCheck_costed_591_sort_and_containers :
    let type0 := Lean.Expr.sort (.succ .zero)
    let type1 := Lean.Expr.sort (.succ (.succ .zero))
    let prop0 := Lean.Expr.sort .zero
    let tyCostedNat :=
      Lean.Expr.app (.app (.const `Acorn.CostedWith []) (.const `Acorn.Site [])) (.const `Nat [])
    let tyProdTypeNat := Lean.Expr.app (.app (.const `Prod []) type0) (.const `Nat [])
    let tyProdType1Nat := Lean.Expr.app (.app (.const `Prod []) type1) (.const `Nat [])
    let tyProdPairNat := Lean.Expr.app (.app (.const `Prod []) tyProdTypeNat) (.const `Nat [])
    let mkPair (aTy bTy a b : Lean.Expr) : Lean.Expr :=
      .app (.app (.app (.app (.const `Prod.mk []) aTy) bTy) a) b
    let eHiddenPairVal := mkPair type0 (.const `Nat []) tyCostedNat (.lit (.natVal 0))
    let eBenignPairVal := mkPair type0 (.const `Nat []) (.const `Nat []) (.lit (.natVal 0))
    let eHiddenSortPairVal := mkPair type1 (.const `Nat []) type0 (.lit (.natVal 0))
    let eHiddenPair2Val :=
      mkPair tyProdTypeNat (.const `Nat []) eHiddenPairVal (.lit (.natVal 1))
    let eHiddenCarrierVal :=
      Lean.Expr.app (.app (.const `Test.Carrier.mk []) tyCostedNat) (.lit (.natVal 0))
    let eProdFstVal :=
      Lean.Expr.lam `α type0
        (.lam `β type0
          (.lam `p (.app (.app (.const `Prod []) (.bvar 1)) (.bvar 0))
            (.proj `Prod 0 (.bvar 0)) .default) .default) .default
    let tyProdFst :=
      Lean.Expr.forallE `α type0
        (.forallE `β type0
          (.forallE `p (.app (.app (.const `Prod []) (.bvar 1)) (.bvar 0)) (.bvar 2) .default)
          .default) .default
    let tySneakHighSort :=
      Lean.Expr.forallE `α type1
        (.forallE `h (.app (.app (.app (.const `Eq []) type1) (.bvar 0)) tyProdTypeNat)
          (.bvar 1) .default) .default
    let tyHiddenMakerPair :=
      Lean.Expr.forallE `p tyProdType1Nat
        (.forallE `h (.app (.app (.app (.const `Eq []) type1) (.proj `Prod 0 (.bvar 0)))
          tyProdTypeNat) (.proj `Prod 0 (.bvar 1)) .default) .default
    let tyHiddenMakerBox :=
      Lean.Expr.forallE `b (.const `Test.SortBox [])
        (.forallE `h (.app (.app (.app (.const `Eq []) type1) (.proj `Test.SortBox 0 (.bvar 0)))
          tyProdTypeNat) (.proj `Test.SortBox 0 (.bvar 1)) .default) .default
    let eEqNdrecHidden :=
      Lean.Expr.lam `p tyProdType1Nat
        (.lam `h (.const `True [])
          (.app (.app (.const `Eq.ndrec []) eHiddenPairVal) (.bvar 0)) .default) .default
    let eHiddenSortBoxVal := mkPair type1 (.const `Nat []) tyProdTypeNat (.lit (.natVal 0))
    let eSortBoxVal := Lean.Expr.app (.const `Test.SortBox.mk []) tyProdTypeNat
    let tyPlainPoly :=
      Lean.Expr.forallE `α type0 (.forallE `x (.bvar 0) (.bvar 1) .default) .default
    let lvlMaxU1 := Level.succ (.max (.param `u) (.succ .zero))
    let tyULiftSort := Lean.Expr.sort lvlMaxU1
    let tyULiftProdTypeNat := Lean.Expr.app (.const `ULift []) tyProdTypeNat
    let tySneakULift :=
      Lean.Expr.forallE `α tyULiftSort
        (.forallE `h (.app (.app (.app (.const `Eq []) tyULiftSort) (.bvar 0)) tyULiftProdTypeNat)
          (.bvar 1) .default) .default
    let eEqNdrecULiftHidden :=
      Lean.Expr.lam `α tyULiftSort
        (.lam `h (.const `True [])
          (.app (.app (.const `Eq.ndrec []) (.app (.const `ULift.up []) eHiddenPairVal)) (.bvar 0))
          .default) .default
    let eLamHighSort :=
      Lean.Expr.lam `α type1 (.lam `h (.const `True []) (.bvar 1) .default) .default
    let eLamType0 :=
      Lean.Expr.lam `α type0 (.lam `x (.bvar 0) (.bvar 1) .default) .default
    let lvlU := Level.param `u
    let typeU := Lean.Expr.sort (.succ lvlU)
    let tyPolyMaker := Lean.Expr.forallE `β typeU (.sort (.succ (.succ lvlU))) .default
    let valPolyMaker :=
      Lean.Expr.lam `β typeU
        (.forallE `α typeU
          (.forallE `h (.app (.app (.app (.const `Eq [lvlU]) typeU) (.bvar 0)) (.bvar 1))
            (.bvar 1) .default) .default) .default
    let tyUsePolyMaker1 := Lean.Expr.app (.const `Test.PolyMaker [.succ .zero]) tyProdTypeNat
    let tyUsePolyMaker0 := Lean.Expr.app (.const `Test.PolyMaker [.zero]) (.const `Nat [])
    let tySneakExistPolyField0 :=
      Lean.Expr.forallE `α typeU
        (.forallE `h (.app (.app (.app (.const `Eq [lvlU]) typeU) (.bvar 0)) (.bvar 2))
          (.bvar 1) .default) .default
    let tySneakExistPolyField1 :=
      Lean.Expr.app (.bvar 1) (.app (.app (.bvar 0) (.bvar 2)) (.const `Eq.refl []))
    let tySneakExistPoly1 :=
      Lean.Expr.app (.app (.const `Test.SneakExistPoly [.succ .zero]) type0)
        (.lam `T type0 (.bvar 0) .default)
    let tySneakExistPoly0 :=
      Lean.Expr.app (.app (.const `Test.SneakExistPoly [.zero]) (.const `Nat []))
        (.lam `_ (.const `Nat []) (.const `Nat []) .default)
    let ePackSneakExistPoly1 :=
      Lean.Expr.app (.app (.app (.app (.const `Test.SneakExistPoly.mk [.succ .zero]) type0)
        (.lam `T type0 (.bvar 0) .default))
        (.lam `α type1 (.lam `h (.const `True []) tyCostedNat .default) .default))
        (.lit (.natVal 0))
    let ePackSneakExistPoly0 :=
      Lean.Expr.app (.app (.app (.app (.const `Test.SneakExistPoly.mk [.zero]) (.const `Nat []))
        (.lam `_ (.const `Nat []) (.const `Nat []) .default))
        (.lam `α type0 (.lam `h (.const `True []) (.lit (.natVal 0)) .default) .default))
        (.lit (.natVal 0))
    let envDef (n : Name) (us : List Level) : Option (Lean.Expr × Lean.Expr) :=
      match n with
      | .num (.str .anonymous "SortHop") 0 => some (type1, type0)
      | .num (.str .anonymous "SortHop") (k + 1) =>
        some (type1, .const (.num (.str .anonymous "SortHop") k) [])
      | .num (.str .anonymous "NatHop") 0 => some (type0, .const `Nat [])
      | .num (.str .anonymous "NatHop") (k + 1) =>
        some (type0, .const (.num (.str .anonymous "NatHop") k) [])
      | .str (.str .anonymous "Test") "HiddenPair" => some (tyProdTypeNat, eHiddenPairVal)
      | .str (.str .anonymous "Test") "BenignPair" => some (tyProdTypeNat, eBenignPairVal)
      | .str (.str .anonymous "Test") "HiddenSortPair" => some (tyProdType1Nat, eHiddenSortPairVal)
      | .str (.str .anonymous "Test") "HiddenPair2" => some (tyProdPairNat, eHiddenPair2Val)
      | .str (.str .anonymous "Test") "HiddenCarrier" =>
        some (.const `Test.Carrier [], eHiddenCarrierVal)
      | .str (.str .anonymous "Test") "SneakHighSort" =>
        some (tySneakHighSort, eHiddenPairVal)
      | .str (.str .anonymous "Test") "SneakULift" =>
        some (tySneakULift, eEqNdrecULiftHidden)
      | .str (.str .anonymous "Test") "PolyMaker" =>
        some (substLevelParams [`u] us tyPolyMaker, substLevelParams [`u] us valPolyMaker)
      | .str (.str .anonymous "Test") "UsePolyMaker" =>
        some (tyUsePolyMaker1, eEqNdrecHidden)
      | .str (.str .anonymous "Test") "UsePolyMakerBenign" =>
        some (tyUsePolyMaker0,
          .lam `α type0 (.lam `h (.const `True []) (.lit (.natVal 0)) .default) .default)
      | .str (.str .anonymous "Test") "HiddenSortBox" => some (tyProdType1Nat, eHiddenSortBoxVal)
      | .str (.str .anonymous "Test") "HiddenMakerPair" =>
        some (tyHiddenMakerPair, eEqNdrecHidden)
      | .str (.str .anonymous "Test") "SortBoxVal" =>
        some (.const `Test.SortBox [], eSortBoxVal)
      | .str (.str .anonymous "Test") "HiddenMakerBox" =>
        some (tyHiddenMakerBox, eEqNdrecHidden)
      | .str (.str .anonymous "Test") "PlainVal" => some (.const `Nat [], .lit (.natVal 0))
      | .str (.str .anonymous "Test") "PlainPoly" =>
        some (tyPlainPoly, .lam `α type0 (.lam `x (.bvar 0) (.bvar 0) .default) .default)
      | .str (.str .anonymous "Test") "PropDef" => some (prop0, .const `True [])
      | .str (.str .anonymous "Prod") "fst" => some (tyProdFst, eProdFstVal)
      | .str (.str (.str .anonymous "Acorn") "CostedWith") "val" =>
        some (tyPlainPoly, .lam `α type0 (.lam `x (.bvar 0) (.bvar 0) .default) .default)
      | _ => none
    let isProjFn (n : Name) : Bool :=
      match n with
      | .str (.str .anonymous "Prod") "fst" => true
      | .str (.str (.str .anonymous "Acorn") "CostedWith") "val" => true
      | _ => false
    let ctorArity (n : Name) : Option (Nat × Nat) :=
      match n with
      | .str (.str .anonymous "Prod") "mk" => some (2, 2)
      | .str (.str .anonymous "ULift") "up" => some (1, 1)
      | .str (.str (.str .anonymous "Test") "Carrier") "mk" => some (0, 2)
      | .str (.str (.str .anonymous "Test") "SortBox") "mk" => some (0, 1)
      | _ => none
    let inductInfo (n : Name) (us : List Level) : Option InductLookup :=
      match n with
      | .str .anonymous "Nat" => some (.induct false true 0 [] [[], [.const `Nat []]])
      | .str .anonymous "Option" => some (.induct false false 1 [type0] [[], [.bvar 0]])
      | .str .anonymous "Prod" => some (.induct false false 2 [type0, type0] [[.bvar 1, .bvar 0]])
      | .str .anonymous "Sigma" =>
        some (.induct false false 2 [type0, .forallE `_ (.bvar 0) type0 .default]
          [[.bvar 1, .app (.bvar 1) (.bvar 0)]])
      | .str .anonymous "ULift" => some (.induct false false 1 [type0] [[.bvar 0]])
      | .str (.str .anonymous "Eq") "ndrec" => some .nonInduct
      | .str (.str .anonymous "Test") "Carrier" =>
        some (.induct false false 0 [] [[type0, .const `Nat []]])
      | .str (.str .anonymous "Test") "SortBox" =>
        some (.induct false false 0 [] [[type1]])
      | .str (.str .anonymous "Test") "WrapHiddenPair" =>
        some (.induct false false 0 [] [[.proj `Prod 0 (.const `Test.HiddenPair [])]])
      | .str (.str .anonymous "Test") "WrapHiddenPairFn" =>
        some (.induct false false 0 [] [[.app (.app (.app (.const `Prod.fst []) type0) (.const `Nat []))
          (.const `Test.HiddenPair [])]])
      | .str (.str .anonymous "Test") "WrapBenignPair" =>
        some (.induct false false 0 [] [[.proj `Prod 0 (.const `Test.BenignPair [])]])
      | .str (.str .anonymous "Test") "WrapHiddenCarrier" =>
        some (.induct false false 0 [] [[.proj `Test.Carrier 0 (.const `Test.HiddenCarrier [])]])
      | .str (.str .anonymous "Test") "WrapHiddenMakerPair" =>
        some (.induct false false 0 [] [[.proj `Prod 0
          (.app (.app (.const `Test.HiddenMakerPair []) (.const `Test.HiddenSortBox []))
            (.const `Eq.refl []))]])
      | .str (.str .anonymous "Test") "WrapHiddenMakerBox" =>
        some (.induct false false 0 [] [[.proj `Prod 0
          (.app (.app (.const `Test.HiddenMakerBox []) (.const `Test.SortBoxVal []))
            (.const `Eq.refl []))]])
      | .str (.str .anonymous "Test") "SneakyExist" =>
        some (.induct false false 0 [] [[.proj `Prod 0 (.const `Test.HiddenSortPair []), .bvar 0]])
      | .str (.str .anonymous "Test") "SneakExistHighSort" =>
        some (.induct false false 0 [] [[tySneakHighSort, .app (.app (.bvar 0) type0) (.const `Eq.refl [])]])
      | .str (.str .anonymous "Test") "SneakExistPair" =>
        some (.induct false false 0 [] [[tyHiddenMakerPair,
          .proj `Prod 0 (.app (.app (.bvar 0) (.const `Test.HiddenSortBox []))
            (.const `Eq.refl []))]])
      | .str (.str .anonymous "Test") "SneakExistBox" =>
        some (.induct false false 0 [] [[tyHiddenMakerBox,
          .proj `Prod 0 (.app (.app (.bvar 0) (.const `Test.SortBoxVal []))
            (.const `Eq.refl []))]])
      | .str (.str .anonymous "Test") "BenignPolyField" =>
        some (.induct false false 0 [] [[tyPlainPoly,
          .app (.app (.bvar 0) (.const `Nat [])) (.lit (.natVal 0))]])
      | .str (.str .anonymous "Test") "WrapSneakULift" =>
        some (.induct false false 0 [] [[.proj `Prod 0 (.proj `ULift 0
          (.app (.app (.const `Test.SneakULift []) tyULiftProdTypeNat) (.const `Eq.refl [])))]])
      | .str (.str .anonymous "Test") "WrapPolyMaker" =>
        some (.induct false false 0 [] [[.proj `Prod 0
          (.app (.app (.const `Test.UsePolyMaker []) tyProdTypeNat) (.const `Eq.refl []))]])
      | .str (.str .anonymous "Test") "SneakExistPolyMaker" =>
        some (.induct false false 0 [] [[tyUsePolyMaker1,
          .proj `Prod 0 (.app (.app (.bvar 0) tyProdTypeNat) (.const `Eq.refl []))]])
      | .str (.str .anonymous "Test") "SneakExistPoly" =>
        some (.induct false false 2
          (substLevelParamsList [`u] us [typeU, .forallE `_ (.bvar 0) typeU .default])
          [substLevelParamsList [`u] us [tySneakExistPolyField0, tySneakExistPolyField1]])
      | _ => none
    let ctorInfoEx (n : Name) (us : List Level) : Option (Nat × Nat × List Lean.Expr) :=
      match n with
      | .str (.str .anonymous "Sigma") "mk" =>
        some (2, 2, [.bvar 1, .app (.bvar 1) (.bvar 0)])
      | .str (.str (.str .anonymous "Test") "SneakExistHighSort") "mk" =>
        some (0, 2, [tySneakHighSort, .app (.app (.bvar 0) type0) (.const `Eq.refl [])])
      | .str (.str (.str .anonymous "Test") "SneakExistPoly") "mk" =>
        some (2, 2, substLevelParamsList [`u] us [tySneakExistPolyField0, tySneakExistPolyField1])
      | _ => none
    let ePackSneakExist :=
      Lean.Expr.lam `f tySneakHighSort
        (.app (.app (.const `Test.SneakExistHighSort.mk []) (.bvar 0)) (.lit (.natVal 0))) .default
    let ePackSigmaFromHighSortParam :=
      Lean.Expr.lam `f tySneakHighSort
        (.app (.app (.app (.app (.const `Sigma.mk []) type0) (.lam `α type0 (.bvar 0) .default))
          (.app (.const `Option []) (.app (.app (.bvar 0) type0) (.const `Eq.refl []))))
          (.lit (.natVal 0))) .default
    let lookupTD (n : Name) (us : List Level) : Option Lean.Expr :=
      lookupTypeDefWith envDef inductInfo ctorArity isProjFn n us
    let deepForall20 : Lean.Expr :=
      (List.range 20).foldl
        (fun acc _ => Lean.Expr.forallE `_ (.const `Nat []) acc .default)
        (.const `Nat [])
    exprMentionsNonPropSortAux lookupTD inductInfo 16 []
      (.const (.num (.str .anonymous "SortHop") 17) []) ctorArity = true ∧
    exprMentionsNonPropSortAux lookupTD inductInfo 16 []
      (.const (.num (.str .anonymous "NatHop") 17) []) ctorArity = true ∧
    exprMentionsNonPropSortAux lookupTD inductInfo 16 []
      (.const (.num (.str .anonymous "NatHop") 3) []) ctorArity = false ∧
    exprMentionsNonPropSortAux lookupTD inductInfo 16 []
      (.const (.num (.str .anonymous "SortHop") 3) []) ctorArity = true ∧
    exprMentionsNonPropSortAux lookupTD inductInfo 16 []
      (.app (.bvar 0) type0) ctorArity = true ∧
    exprMentionsNonPropSortAux lookupTD inductInfo 16 []
      (.app (.fvar ⟨`x⟩) type0) ctorArity = true ∧
    exprMentionsNonPropSortAux lookupTD inductInfo 16 []
      (.app (.bvar 0) (.const `Nat [])) ctorArity = false ∧
    exprMentionsNonPropSortAux lookupTD inductInfo 16 []
      deepForall20 ctorArity = false ∧
    (lookupTD `Test.HiddenPair []).isSome = true ∧
    (lookupTD `Test.HiddenCarrier []).isSome = true ∧
    (lookupTD `Test.SneakHighSort []).isSome = true ∧
    (lookupTD `Test.HiddenMakerPair []).isSome = true ∧
    (lookupTD `Test.HiddenMakerBox []).isSome = true ∧
    (lookupTD `Test.PlainVal []).isNone = true ∧
    (lookupTD `Test.PlainPoly []).isNone = true ∧
    (lookupTD `Test.PropDef []).isNone = true ∧
    (lookupTD `Acorn.CostedWith.val []).isNone = true ∧
    typeReturnsCostedFailClosed lookupTD inductInfo
      (.const `Test.WrapHiddenPair []) ctorArity = true ∧
    typeReturnsCostedFailClosed lookupTD inductInfo
      (.const `Test.WrapHiddenPairFn []) ctorArity = true ∧
    typeReturnsCostedFailClosed lookupTD inductInfo
      (.const `Test.WrapBenignPair []) ctorArity = false ∧
    exprMentionsNonPropSortAux lookupTD inductInfo 16 []
      (.proj `Prod 0 (.const `Test.BenignPair [])) ctorArity = false ∧
    typeReturnsCostedFailClosed lookupTD inductInfo
      (.const `Test.WrapHiddenCarrier []) ctorArity = true ∧
    typeReturnsCostedFailClosed lookupTD inductInfo
      (.const `Test.WrapHiddenMakerPair []) ctorArity = true ∧
    typeReturnsCostedFailClosed lookupTD inductInfo
      (.const `Test.WrapHiddenMakerBox []) ctorArity = true ∧
    typeReturnsCostedFailClosed lookupTD inductInfo
      (.const `Test.SneakyExist []) ctorArity = true ∧
    typeReturnsCostedFailClosed lookupTD inductInfo
      (.proj `Prod 0 (.proj `Prod 0 (.const `Test.HiddenPair2 []))) ctorArity = true ∧
    levelGeTwo lvlMaxU1 = true ∧
    exprMentionsSortGeTwoAux envDef inductInfo ctorArity isProjFn 16 [] tyULiftSort = true ∧
    (lookupTD `Test.SneakULift []).isSome = true ∧
    typeReturnsCostedFailClosed lookupTD inductInfo
      (.const `Test.WrapSneakULift []) ctorArity = true ∧
    exprMentionsNonPropSortAux lookupTD inductInfo 16 [] tySneakULift ctorArity = true ∧
    exprMentionsNonPropSortAux lookupTD inductInfo 16 [] tySneakHighSort ctorArity = true ∧
    exprMentionsNonPropSortAux lookupTD inductInfo 16 [] tyHiddenMakerPair ctorArity = true ∧
    exprMentionsNonPropSortAux lookupTD inductInfo 16 [] tyHiddenMakerBox ctorArity = true ∧
    exprMentionsNonPropSortAux lookupTD inductInfo 16 [] tyPlainPoly ctorArity = false ∧
    exprMentionsNonPropSortAux lookupTD inductInfo 16 [] eLamHighSort ctorArity = true ∧
    exprMentionsNonPropSortAux lookupTD inductInfo 16 [] eLamType0 ctorArity = false ∧
    exprMentionsSortGeTwoAux envDef inductInfo ctorArity isProjFn 16 [] tySneakHighSort = true ∧
    exprMentionsSortGeTwoAux envDef inductInfo ctorArity isProjFn 16 [] tyHiddenMakerPair = true ∧
    exprMentionsSortGeTwoAux envDef inductInfo ctorArity isProjFn 16 [] tyHiddenMakerBox = true ∧
    exprMentionsSortGeTwoAux envDef inductInfo ctorArity isProjFn 16 [] tyPlainPoly = false ∧
    isTypeOrContainerTypeAux envDef inductInfo ctorArity isProjFn 16 [] [] eLamHighSort = true ∧
    isTypeOrContainerTypeAux envDef inductInfo ctorArity isProjFn 16 [] [] eLamType0 = false ∧
    typeReturnsCostedFailClosed lookupTD inductInfo
      (.const `Test.SneakExistHighSort []) ctorArity = true ∧
    typeReturnsCostedFailClosed lookupTD inductInfo
      (.const `Test.SneakExistPair []) ctorArity = true ∧
    typeReturnsCostedFailClosed lookupTD inductInfo
      (.const `Test.SneakExistBox []) ctorArity = true ∧
    typeReturnsCostedFailClosed lookupTD inductInfo
      (.const `Test.BenignPolyField []) ctorArity = false ∧
    existentialBodyMayPackCosted lookupTD inductInfo ctorInfoEx (fun _ => none) (fun _ _ => none)
      ePackSneakExist = true ∧
    existentialBodyMayPackCosted lookupTD inductInfo ctorInfoEx (fun _ => none) (fun _ _ => none)
      ePackSigmaFromHighSortParam = true ∧
    levelGeTwo (substLevelParamsLevel [`u] [.succ .zero] (.succ (.param `u))) = true ∧
    levelGeTwo (substLevelParamsLevel [`u] [.zero] (.succ (.param `u))) = false ∧
    exprMentionsSortGeTwoAux envDef inductInfo ctorArity isProjFn 16 [] tyUsePolyMaker1 = true ∧
    exprMentionsSortGeTwoAux envDef inductInfo ctorArity isProjFn 16 [] tyUsePolyMaker0 = false ∧
    exprMentionsNonPropSortAux lookupTD inductInfo 16 [] tyUsePolyMaker1 ctorArity = true ∧
    exprMentionsNonPropSortAux lookupTD inductInfo 16 [] tyUsePolyMaker0 ctorArity = false ∧
    (lookupTD `Test.UsePolyMaker []).isSome = true ∧
    (lookupTD `Test.UsePolyMakerBenign []).isNone = true ∧
    typeReturnsCostedFailClosed lookupTD inductInfo
      (.const `Test.WrapPolyMaker []) ctorArity = true ∧
    typeReturnsCostedFailClosed lookupTD inductInfo
      (.const `Test.SneakExistPolyMaker []) ctorArity = true ∧
    typeReturnsCostedFailClosed lookupTD inductInfo tySneakExistPoly1 ctorArity = true ∧
    typeReturnsCostedFailClosed lookupTD inductInfo tySneakExistPoly0 ctorArity = false ∧
    existentialBodyMayPackCosted lookupTD inductInfo ctorInfoEx (fun _ => none) (fun _ _ => none)
      ePackSneakExistPoly1 = true ∧
    existentialBodyMayPackCosted lookupTD inductInfo ctorInfoEx (fun _ => none) (fun _ _ => none)
      ePackSneakExistPoly0 = false := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

public theorem selfCheck_costed_591_allowlist_and_poly :
    let type0 := Lean.Expr.sort (.succ .zero)
    let fvarA : FVarId := ⟨`α⟩
    let typeFormerFVars : List (FVarId × Nat) := [(fvarA, 0)]
    let inductInfo (n : Name) (_ : List Level) : Option InductLookup :=
      match n with
      | .str .anonymous "Option" => some (.induct false false 1 [type0] [[], [.bvar 0]])
      | .str (.str .anonymous "Test") "PhantomBox" =>
        some (.induct false false 1 [type0] [[.const `Nat []]])
      | .str (.str .anonymous "Test") "StuckOpaque" => some .nonInduct
      | _ => none
    let collect (e : Lean.Expr) : List Nat :=
      collectTypeParamIdxsAux (fun _ _ => none) inductInfo (fun _ => none) (fun _ => none)
        typeFormerFVars 16 [] e []
    let chkCosted (n : Name) (e : Lean.Expr) : Bool :=
      (checkCostedDeclClosedSubset syntheticCostedLookup (fun _ => none)
        isAllowedSyntheticExternal true .primitivesExec n e).isOk
    let eSubtypeErased :=
      Lean.Expr.app (.app (.const `Subtype []) (.const `Nat []))
        (.lam `n (.const `Nat []) (.app (.const `Nonempty []) (.fvar fvarA)) .default)
    let eSubtypeCarrier :=
      Lean.Expr.app (.app (.const `Subtype []) (.fvar fvarA))
        (.lam `_ (.fvar fvarA) (.const `True []) .default)
    let eVectorIndex :=
      Lean.Expr.app (.app (.const `Vector []) (.const `Nat []))
        (.app (.const `Test.StuckOpaque []) (.fvar fvarA))
    let eIteCondErased :=
      Lean.Expr.app (.app (.app (.app (.app (.const `ite []) type0)
        (.app (.const `Nonempty []) (.fvar fvarA))) (.bvar 0))
        (.const `Nat [])) (.const `Nat [])
    let eOptContra :=
      Lean.Expr.app (.const `Option [])
        (.forallE `_ (.fvar fvarA) (.const `Nat []) .default)
    let eOptCov :=
      Lean.Expr.app (.const `Option [])
        (.forallE `_ (.const `Nat []) (.fvar fvarA) .default)
    let eBVarSubtypeErased :=
      Lean.Expr.app (.app (.const `Subtype []) (.const `Nat []))
        (.lam `n (.const `Nat []) (.app (.const `Nonempty []) (.bvar 1)) .default)
    isCostedLibraryHead `Acorn.CostedWith.op = true ∧
    isCostedLibraryHead `Acorn.CostedWith.bind = true ∧
    isCostedLibraryHead `Acorn.CostedWith.charge = true ∧
    isCostedLibraryHead `Acorn.CostedWith.foldl = true ∧
    isCostedLibraryHead `Acorn.CostedWith.mapSite = true ∧
    isCostedLibraryHead `Acorn.CostedWith.instBind = true ∧
    isCostedLibraryHead `Acorn.CostedWith.attach = true ∧
    isCostedLibraryHead `Acorn.CostedWith.findIdx? = true ∧
    isCostedLibraryHead `Acorn.CostedWith.sum = true ∧
    isCostedLibraryHead `Acorn.Costed.op = true ∧
    isCostedLibraryHead `Acorn.Costed.bind = true ∧
    isCostedLibraryHead `Acorn.Costed.foldl = true ∧
    isCostedLibraryHead `Acorn.Costed.attach = true ∧
    isCostedLibraryHead `Acorn.Costed.sum = true ∧
    isCostedLibraryHead `Acorn.CostedWith.mk = false ∧
    isCostedLibraryHead `Acorn.CostedWith.val = false ∧
    isCostedLibraryHead `Acorn.CostedWith.instPure = false ∧
    isCostedLibraryHead `Acorn.CostedWith.casesOn = false ∧
    isCostedLibraryHead `Acorn.CostedWith.rec = false ∧
    isCostedLibraryHead `Acorn.CostedWith.Within = false ∧
    isCostedLibraryHead `Acorn.CostedWith.work = false ∧
    isCostedLibraryHead `Acorn.CostedWith.single = false ∧
    isCostedLibraryHead `Acorn.CostedWith.foldlSteps = false ∧
    isCostedLibraryHead `Acorn.CostedWith.unknownHelper = false ∧
    isCostedLibraryHead `Acorn.CostedWith.unsafeEscape = false ∧
    isCostedLibraryHead `Acorn.Costed.unknownHelper = false ∧
    isCostedLibraryHead `Acorn.Costed.mapSite = false ∧
    isCostedLibraryHead `Acorn.Costed.instBind = false ∧
    isCostedLibraryHead `Acorn.CostedWith.Sub.op = false ∧
    isCostedLibraryHead (mkPrivName `FakeMod `Acorn.CostedWith.op) = false ∧
    chkCosted `Test.c591_unknownWith (.app (.const `Acorn.CostedWith.unknownHelper []) (.bvar 0)) = false ∧
    chkCosted `Test.c591_unknownShort (.app (.const `Acorn.Costed.unknownHelper []) (.bvar 0)) = false ∧
    collect eSubtypeErased = [] ∧
    collect eVectorIndex = [] ∧
    collect eIteCondErased = [] ∧
    collect eOptContra = [] ∧
    collect (.app (.const `Test.PhantomBox []) (.fvar fvarA)) = [] ∧
    collect (.app (.const `Test.StuckOpaque []) (.fvar fvarA)) = [] ∧
    collect (.app (.const `Option []) (.fvar fvarA)) = [0] ∧
    collect eSubtypeCarrier = [0] ∧
    collect eOptCov = [0] ∧
    typeUsesBVarAux (fun _ _ => none) 16 [] 0 eBVarSubtypeErased inductInfo = false ∧
    typeUsesBVarAux (fun _ _ => none) 16 [] 0
      (.app (.const `Test.PhantomBox []) (.bvar 0)) inductInfo = false ∧
    typeUsesBVarAux (fun _ _ => none) 16 [] 0
      (.app (.const `Option []) (.bvar 0)) inductInfo = true ∧
    typeUsesBVarAux (fun _ _ => none) 0 [] 0 (.bvar 0) inductInfo = false := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide⟩

public theorem selfCheck_costed_591_nested_unfold_and_induct :
    let type0 := Lean.Expr.sort (.succ .zero)
    let type1 := Lean.Expr.sort (.succ (.succ .zero))
    let tyCostedNat :=
      Lean.Expr.app (.app (.const `Acorn.CostedWith []) (.const `Acorn.Site [])) (.const `Nat [])
    let tyCostedFinFVar :=
      Lean.Expr.app (.app (.const `Acorn.CostedWith []) (.const `Acorn.Site []))
        (.app (.const `Fin []) (.fvar ⟨`n⟩))
    let tyCostedFinBVar :=
      Lean.Expr.app (.app (.const `Acorn.CostedWith []) (.const `Acorn.Site []))
        (.app (.const `Fin []) (.bvar 0))
    let tyProdTypeNat := Lean.Expr.app (.app (.const `Prod []) type0) (.const `Nat [])
    let tyProdPairNat := Lean.Expr.app (.app (.const `Prod []) tyProdTypeNat) (.const `Nat [])
    let mkPair (aTy bTy a b : Lean.Expr) : Lean.Expr :=
      .app (.app (.app (.app (.const `Prod.mk []) aTy) bTy) a) b
    let eHiddenPairVal := mkPair type0 (.const `Nat []) tyCostedNat (.lit (.natVal 0))
    let eBenignPairVal := mkPair type0 (.const `Nat []) (.const `Nat []) (.lit (.natVal 0))
    let eHiddenPair2Val :=
      mkPair tyProdTypeNat (.const `Nat []) eHiddenPairVal (.lit (.natVal 1))
    let eProdFstVal :=
      Lean.Expr.lam `α type0
        (.lam `β type0
          (.lam `p (.app (.app (.const `Prod []) (.bvar 1)) (.bvar 0))
            (.proj `Prod 0 (.bvar 0)) .default) .default) .default
    let tyProdFst :=
      Lean.Expr.forallE `α type0
        (.forallE `β type0
          (.forallE `p (.app (.app (.const `Prod []) (.bvar 1)) (.bvar 0)) (.bvar 2) .default)
          .default) .default
    let eFst2 :=
      Lean.Expr.app (.app (.app (.const `Prod.fst []) type0) (.const `Nat []))
        (.app (.app (.app (.const `Prod.fst []) tyProdTypeNat) (.const `Nat []))
          (.const `Test.HiddenPair2 []))
    let tyPairWithNat := Lean.Expr.forallE `α type1 type1 .default
    let valPairWithNat :=
      Lean.Expr.lam `α type1 (.app (.app (.const `Prod []) (.bvar 0)) (.const `Nat [])) .default
    let tyHiddenNested :=
      Lean.Expr.app (.const `Test.PairWithNat [])
        (.app (.const `Test.PairWithNat []) tyProdTypeNat)
    let eHiddenNestedVal :=
      mkPair (.app (.const `Test.PairWithNat []) tyProdTypeNat) (.const `Nat [])
        (mkPair tyProdTypeNat (.const `Nat []) eHiddenPairVal (.lit (.natVal 0)))
        (.lit (.natVal 0))
    let eBenignNestedVal :=
      mkPair (.app (.const `Test.PairWithNat []) tyProdTypeNat) (.const `Nat [])
        (mkPair tyProdTypeNat (.const `Nat []) eBenignPairVal (.lit (.natVal 0)))
        (.lit (.natVal 0))
    let lvlU := Level.param `u
    let lvlV := Level.param `v
    let typeU := Lean.Expr.sort (.succ lvlU)
    let typeV := Lean.Expr.sort (.succ lvlV)
    let tyPolyMaker2 :=
      Lean.Expr.forallE `β typeU
        (.forallE `γ typeV (.sort (.succ (.succ (.max lvlU lvlV)))) .default) .default
    let valPolyMaker2 :=
      Lean.Expr.lam `β typeU
        (.lam `γ typeV
          (.app (.app (.const `Prod [])
            (.forallE `α typeU
              (.forallE `h (.app (.app (.app (.const `Eq [lvlU]) typeU) (.bvar 0)) (.bvar 2))
                (.bvar 1) .default) .default))
            (.bvar 0)) .default) .default
    let tyUsePoly2 :=
      Lean.Expr.app (.app (.const `Test.PolyMaker2 [.zero, .succ .zero]) (.const `Nat []))
        (.app (.app (.const `Test.PolyMaker2 [.succ .zero, .zero]) tyProdTypeNat) (.const `Nat []))
    let tyUsePoly2Benign :=
      Lean.Expr.app (.app (.const `Test.PolyMaker2 [.zero, .zero]) (.const `Nat []))
        (.app (.app (.const `Test.PolyMaker2 [.zero, .zero]) (.const `Nat [])) (.const `Nat []))
    let eEqNdrecHidden :=
      Lean.Expr.lam `α type1
        (.lam `h (.const `True [])
          (.app (.app (.const `Eq.ndrec []) eHiddenPairVal) (.bvar 0)) .default) .default
    let eUsePoly2Val :=
      mkPair
        (.forallE `α type0 (.forallE `h (.const `True []) (.bvar 1) .default) .default)
        (.app (.app (.const `Test.PolyMaker2 [.succ .zero, .zero]) tyProdTypeNat) (.const `Nat []))
        (.lam `α type0 (.lam `h (.const `True []) (.lit (.natVal 0)) .default) .default)
        (mkPair
          (.forallE `α type1 (.forallE `h (.const `True []) (.bvar 1) .default) .default)
          (.const `Nat [])
          eEqNdrecHidden
          (.lit (.natVal 0)))
    let tySneakHighSort :=
      Lean.Expr.forallE `α type1
        (.forallE `h (.app (.app (.app (.const `Eq []) type1) (.bvar 0)) type0)
          (.bvar 1) .default) .default
    let tySneakNestedField0 :=
      Lean.Expr.app (.const `Test.PairWithNat [])
        (.app (.const `Test.PairWithNat []) tySneakHighSort)
    let tySneakNestedField1 :=
      Lean.Expr.app (.app (.proj `Prod 0 (.proj `Prod 0 (.bvar 0))) type0) (.const `Eq.refl [])
    let tyOptPair := Lean.Expr.forallE `α type0 type0 .default
    let valOptPair :=
      Lean.Expr.lam `α type0 (.app (.app (.const `Prod []) (.bvar 0)) (.const `Nat [])) .default
    let tyOptPairCosted :=
      Lean.Expr.app (.const `Test.OptPair []) (.app (.const `Test.OptPair []) tyCostedNat)
    let tyOptPairNat :=
      Lean.Expr.app (.const `Test.OptPair []) (.app (.const `Test.OptPair []) (.const `Nat []))
    let tyWrapSort := Lean.Expr.forallE `α type1 type1 .default
    let valWrapSort := Lean.Expr.lam `α type1 (.bvar 0) .default
    let eWrapSort2 :=
      Lean.Expr.app (.const `Test.WrapSort []) (.app (.const `Test.WrapSort []) type0)
    let tyIdAlias := Lean.Expr.forallE `α type0 type0 .default
    let valIdAlias := Lean.Expr.lam `α type0 (.bvar 0) .default
    let eIdAlias2Costed :=
      Lean.Expr.app (.const `Test.IdAlias []) (.app (.const `Test.IdAlias []) tyCostedNat)
    let envDef (n : Name) (us : List Level) : Option (Lean.Expr × Lean.Expr) :=
      match n with
      | .str (.str .anonymous "Prod") "fst" => some (tyProdFst, eProdFstVal)
      | .str (.str .anonymous "Test") "HiddenPair2" => some (tyProdPairNat, eHiddenPair2Val)
      | .str (.str .anonymous "Test") "PairWithNat" => some (tyPairWithNat, valPairWithNat)
      | .str (.str .anonymous "Test") "HiddenNested" => some (tyHiddenNested, eHiddenNestedVal)
      | .str (.str .anonymous "Test") "BenignNested" => some (tyHiddenNested, eBenignNestedVal)
      | .str (.str .anonymous "Test") "PolyMaker2" =>
        some (substLevelParams [`u, `v] us tyPolyMaker2, substLevelParams [`u, `v] us valPolyMaker2)
      | .str (.str .anonymous "Test") "UsePoly2" => some (tyUsePoly2, eUsePoly2Val)
      | .str (.str .anonymous "Test") "UsePoly2Benign" =>
        some (tyUsePoly2Benign, .lit (.natVal 0))
      | .str (.str .anonymous "Test") "OptPair" => some (tyOptPair, valOptPair)
      | .str (.str .anonymous "Test") "WrapSort" => some (tyWrapSort, valWrapSort)
      | .str (.str .anonymous "Test") "IdAlias" => some (tyIdAlias, valIdAlias)
      | _ => none
    let isProjFn (n : Name) : Bool :=
      match n with
      | .str (.str .anonymous "Prod") "fst" => true
      | _ => false
    let ctorArity (n : Name) : Option (Nat × Nat) :=
      match n with
      | .str (.str .anonymous "Prod") "mk" => some (2, 2)
      | _ => none
    let inductInfo (n : Name) (_ : List Level) : Option InductLookup :=
      match n with
      | .str .anonymous "Nat" => some (.induct false true 0 [] [[], [.const `Nat []]])
      | .str .anonymous "Option" => some (.induct false false 1 [type0] [[], [.bvar 0]])
      | .str .anonymous "List" =>
        some (.induct false true 1 [type0] [[], [.bvar 0, .app (.const `List []) (.bvar 1)]])
      | .str .anonymous "Prod" => some (.induct false false 2 [type0, type0] [[.bvar 1, .bvar 0]])
      | .str (.str .anonymous "Eq") "ndrec" => some .nonInduct
      | .str (.str .anonymous "Test") "BackList" =>
        some (.induct false true 1 [type0]
          [[], [.app (.const `Test.BackList []) (.bvar 0), .bvar 1]])
      | .str (.str .anonymous "Test") "WrapFst2" => some (.induct false false 0 [] [[eFst2]])
      | .str (.str .anonymous "Test") "WrapNested" =>
        some (.induct false false 0 []
          [[.proj `Prod 0 (.proj `Prod 0 (.proj `Prod 0 (.const `Test.HiddenNested [])))]])
      | .str (.str .anonymous "Test") "WrapBenignNested" =>
        some (.induct false false 0 []
          [[.proj `Prod 0 (.proj `Prod 0 (.proj `Prod 0 (.const `Test.BenignNested [])))]])
      | .str (.str .anonymous "Test") "WrapPoly2" =>
        some (.induct false false 0 [] [[.proj `Prod 0
          (.app (.app (.proj `Prod 0 (.proj `Prod 1 (.const `Test.UsePoly2 []))) tyProdTypeNat)
            (.const `Eq.refl []))]])
      | .str (.str .anonymous "Test") "SneakNestedExist" =>
        some (.induct false false 0 [] [[tySneakNestedField0, tySneakNestedField1]])
      | .str (.str .anonymous "Test") "WrapOptPair" =>
        some (.induct false false 0 [] [[tyOptPairCosted]])
      | .str (.str .anonymous "Test") "WrapOptPairBenign" =>
        some (.induct false false 0 [] [[tyOptPairNat]])
      | _ => none
    let lookupTD (n : Name) (us : List Level) : Option Lean.Expr :=
      lookupTypeDefWith envDef inductInfo ctorArity isProjFn n us
    typeReturnsCostedFailClosed lookupTD inductInfo (.const `Test.WrapFst2 []) ctorArity = true ∧
    typeReturnsCosted lookupTD inductInfo (.const `Test.WrapFst2 []) ctorArity = true ∧
    (lookupTD `Test.HiddenNested []).isSome = true ∧
    typeReturnsCostedFailClosed lookupTD inductInfo (.const `Test.WrapNested []) ctorArity = true ∧
    typeReturnsCostedFailClosed lookupTD inductInfo
      (.const `Test.WrapBenignNested []) ctorArity = false ∧
    exprMentionsSortGeTwoAux envDef inductInfo ctorArity isProjFn 16 [] tyUsePoly2 = true ∧
    exprMentionsSortGeTwoAux envDef inductInfo ctorArity isProjFn 16 [] tyUsePoly2Benign = false ∧
    (lookupTD `Test.UsePoly2 []).isSome = true ∧
    (lookupTD `Test.UsePoly2Benign []).isNone = true ∧
    typeReturnsCostedFailClosed lookupTD inductInfo (.const `Test.WrapPoly2 []) ctorArity = true ∧
    exprMentionsNonPropSortAux lookupTD inductInfo 16 [] tySneakNestedField0 ctorArity = true ∧
    typeReturnsCostedFailClosed lookupTD inductInfo
      (.const `Test.SneakNestedExist []) ctorArity = true ∧
    typeReturnsCostedConcreteFailClosed lookupTD inductInfo
      (.const `Test.SneakNestedExist []) ctorArity = false ∧
    typeReturnsCostedFailClosed lookupTD inductInfo
      (.const `Test.WrapOptPair []) ctorArity = true ∧
    typeReturnsCosted lookupTD inductInfo tyOptPairCosted ctorArity = true ∧
    typeReturnsCostedFailClosed lookupTD inductInfo
      (.const `Test.WrapOptPairBenign []) ctorArity = false ∧
    witnessTypeMayReturnCostedAux lookupTD inductInfo 32 []
      (.app (.const `Option []) tyOptPairCosted) ctorArity = true ∧
    witnessTypeMayReturnCostedAux lookupTD inductInfo 32 []
      (.app (.const `Option []) tyOptPairNat) ctorArity = false ∧
    exprReducesToSort (fun n us => (envDef n us).map Prod.snd) eWrapSort2 = true ∧
    isNonPropSortExprAux lookupTD 16 eWrapSort2 = true ∧
    motiveDirectlyReturnsCosted lookupTD eIdAlias2Costed = true ∧
    typeReturnsCostedFailClosed lookupTD inductInfo
      (.app (.const `Option []) (.app (.const `Option []) tyCostedNat)) ctorArity = true ∧
    typeReturnsCosted lookupTD inductInfo
      (.app (.const `Option []) (.app (.const `Option []) tyCostedNat)) ctorArity = true ∧
    typeReturnsCostedFailClosed lookupTD inductInfo
      (.app (.const `Option []) (.app (.const `Option []) tyCostedFinFVar)) ctorArity = true ∧
    typeReturnsCostedFailClosed lookupTD inductInfo
      (.app (.const `Option []) (.app (.const `Option []) tyCostedFinBVar)) ctorArity = true ∧
    typeReturnsCostedFailClosed lookupTD inductInfo
      (.app (.const `List []) (.app (.const `List []) tyCostedFinFVar)) ctorArity = true ∧
    typeReturnsCostedFailClosed lookupTD inductInfo
      (.app (.const `Test.BackList []) (.app (.const `Test.BackList []) tyCostedFinFVar))
      ctorArity = true ∧
    typeReturnsCostedFailClosed lookupTD inductInfo
      (.app (.const `Option []) (.app (.const `Option []) (.const `Nat []))) ctorArity = false ∧
    typeReturnsCostedFailClosed lookupTD inductInfo
      (.app (.const `List []) (.const `Nat [])) ctorArity = false ∧
    typeReturnsCostedFailClosed lookupTD inductInfo
      (.app (.const `List []) (.app (.const `List []) (.const `Nat []))) ctorArity = false ∧
    typeReturnsCostedFailClosed lookupTD inductInfo
      (.app (.const `Test.BackList []) (.const `Nat [])) ctorArity = false := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

@[expose] public def pureLevelEq : Level → Level → Bool
  | .zero, .zero => true
  | .succ l1, .succ l2 => pureLevelEq l1 l2
  | .max a1 b1, .max a2 b2 => pureLevelEq a1 a2 && pureLevelEq b1 b2
  | .imax a1 b1, .imax a2 b2 => pureLevelEq a1 a2 && pureLevelEq b1 b2
  | .param n1, .param n2 => AcornArtifacts.nameEq n1 n2
  | .mvar id1, .mvar id2 => AcornArtifacts.nameEq id1.name id2.name
  | _, _ => false

@[expose] public def pureLevelListEq : List Level → List Level → Bool
  | [], [] => true
  | l1 :: r1, l2 :: r2 => pureLevelEq l1 l2 && pureLevelListEq r1 r2
  | _, _ => false

@[expose] public def pureLitEq : Literal → Literal → Bool
  | .natVal n1, .natVal n2 => n1 == n2
  | .strVal s1, .strVal s2 => s1 == s2
  | _, _ => false

@[expose] public def pureExprEq : Lean.Expr → Lean.Expr → Bool
  | .bvar i1, .bvar i2 => i1 == i2
  | .fvar id1, .fvar id2 => AcornArtifacts.nameEq id1.name id2.name
  | .mvar id1, .mvar id2 => AcornArtifacts.nameEq id1.name id2.name
  | .sort l1, .sort l2 => pureLevelEq l1 l2
  | .const c1 us1, .const c2 us2 => AcornArtifacts.nameEq c1 c2 && pureLevelListEq us1 us2
  | .app f1 a1, .app f2 a2 => pureExprEq f1 f2 && pureExprEq a1 a2
  | .lam _ t1 b1 _, .lam _ t2 b2 _ => pureExprEq t1 t2 && pureExprEq b1 b2
  | .forallE _ t1 b1 _, .forallE _ t2 b2 _ => pureExprEq t1 t2 && pureExprEq b1 b2
  | .letE _ t1 v1 b1 _, .letE _ t2 v2 b2 _ =>
    pureExprEq t1 t2 && pureExprEq v1 v2 && pureExprEq b1 b2
  | .lit l1, .lit l2 => pureLitEq l1 l2
  | .mdata _ e1, .mdata _ e2 => pureExprEq e1 e2
  | .proj n1 i1 s1, .proj n2 i2 s2 =>
    AcornArtifacts.nameEq n1 n2 && i1 == i2 && pureExprEq s1 s2
  | _, _ => false

@[expose] public def pureMemoKeyEq (k1 k2 : UInt8 × Lean.Expr) : Bool :=
  k1.1.toNat == k2.1.toNat && pureExprEq k1.2 k2.2

@[expose] public def rec596EnvDef (n : Name) (_ : List Level) : Option (Lean.Expr × Lean.Expr) :=
  let type0 := Lean.Expr.sort (.succ .zero)
  let type1 := Lean.Expr.sort (.succ (.succ .zero))
  let typeArrow := Lean.Expr.forallE `α type0 type0 .default
  let lamId := Lean.Expr.lam `g type0 (.bvar 0) .default
  match n with
  | .str (.str .anonymous "Test") "TF" => some (type1, typeArrow)
  | .str (.str .anonymous "Test") "MyId" => some (typeArrow, lamId)
  | .str (.str .anonymous "Test") "WrapRec" =>
    some (typeArrow,
      .lam `b type0
        (.app (.app (.const `Test.RecApply []) (.const `Test.MyId [])) (.bvar 0)) .default)
  | .str (.str .anonymous "Test") "WrapRecAlias" =>
    some (typeArrow,
      .lam `b type0
        (.app (.app (.const `Test.RecAlias []) (.const `Test.MyId [])) (.bvar 0)) .default)
  | .str (.str .anonymous "Test") "DepFam" =>
    some (.forallE `_ (.const `Nat []) type0 .default,
      .lam `_ (.const `Nat []) (.const `Nat []) .default)
  | _ => none

@[expose] public def rec596CtorArity (n : Name) : Option (Nat × Nat) :=
  match n with
  | .str (.str (.str .anonymous "Test") "BoxF") "mk" => some (0, 1)
  | _ => none

@[expose] public def rec596InductInfo (n : Name) (us : List Level) : Option InductLookup :=
  let type0 := Lean.Expr.sort (.succ .zero)
  let typeArrow := Lean.Expr.forallE `α type0 type0 .default
  let typeU := Lean.Expr.sort (.succ (.param `u))
  let typeV := Lean.Expr.sort (.succ (.param `v))
  match n with
  | .str .anonymous "Nat" => some (.induct false true 0 [] [[], [.const `Nat []]])
  | .str .anonymous "Option" => some (.induct false false 1 [type0] [[], [.bvar 0]])
  | .str .anonymous "List" =>
    some (.induct false true 1 [type0] [[], [.bvar 0, .app (.const `List []) (.bvar 1)]])
  | .str (.str .anonymous "Test") "Tree" =>
    some (.induct false true 1 [type0]
      [[], [.bvar 0, .app (.const `Test.Tree []) (.bvar 1),
        .app (.const `Test.Tree []) (.bvar 2)]])
  | .str (.str .anonymous "Test") "RecNat" =>
    some (.induct false true 2 [.const `Nat [], type0]
      [[.bvar 0], [.app (.app (.const `Test.RecNat []) (.bvar 1)) (.bvar 0)]])
  | .str (.str .anonymous "Test") "RecApply" =>
    some (.induct false true 2 [typeArrow, type0]
      [[.app (.bvar 1) (.bvar 0)],
       [.app (.app (.const `Test.RecApply []) (.bvar 1)) (.bvar 0)]])
  | .str (.str .anonymous "Test") "RecAlias" =>
    some (.induct false true 2 [.const `Test.TF [], type0]
      [[.app (.bvar 1) (.bvar 0)],
       [.app (.app (.const `Test.RecAlias []) (.bvar 1)) (.bvar 0)]])
  | .str (.str .anonymous "Test") "BoxF" =>
    some (.induct false false 0 [] [[typeArrow]])
  | .str (.str .anonymous "Test") "RecBoxF" =>
    some (.induct false true 2 [.const `Test.BoxF [], type0]
      [[.app (.proj `Test.BoxF 0 (.bvar 1)) (.bvar 0)],
       [.app (.app (.const `Test.RecBoxF []) (.bvar 1)) (.bvar 0)]])
  | .str (.str .anonymous "Test") "RecCurried" =>
    some (.induct false true 2 [.forallE `_ (.const `Nat []) typeArrow .default, type0]
      [[.app (.app (.bvar 1) (.lit (.natVal 0))) (.bvar 0)],
       [.app (.app (.const `Test.RecCurried []) (.bvar 1)) (.bvar 0)]])
  | .str (.str .anonymous "Test") "RecMissingParams" =>
    some (.induct false true 1 [] [[.bvar 0], [.app (.const `Test.RecMissingParams []) (.bvar 0)]])
  | .str (.str .anonymous "Test") "RecSortLamArg" =>
    some (.induct false true 1 [type0] [[.bvar 0], [.app (.const `Test.RecSortLamArg []) (.bvar 0)]])
  | .str (.str (.str (.str .anonymous "Std") "DTreeMap") "Internal") "Impl" =>
    let pTys := substLevelParamsList [`u, `v] us
      [typeU, .forallE `_ (.bvar 0) typeV .default]
    let implApp (shift : Nat) :=
      Lean.Expr.app (.app (.const `Std.DTreeMap.Internal.Impl us) (.bvar (1 + shift)))
        (.bvar shift)
    some (.induct false true 2 pTys
      [[], [.const `Nat [], .bvar 2, .app (.bvar 2) (.bvar 0), implApp 3, implApp 4]])
  | _ => none

@[expose] public def rec596LookupTD (n : Name) (us : List Level) : Option Lean.Expr :=
  lookupTypeDefWith rec596EnvDef rec596InductInfo rec596CtorArity (fun _ => false) n us

@[expose] public def rec596RunMemo (fuelDefault checkExistential : Bool) (e : Lean.Expr) : Bool :=
  ((typeReturnsCostedMemoCore
    (m := StateM (List ((UInt8 × Lean.Expr) × Bool)))
    (exprIsClosedPure 0)
    (fun k => do
      let s : List ((UInt8 × Lean.Expr) × Bool) ← get
      pure ((s.find? fun p => pureMemoKeyEq p.1 k).map Prod.snd))
    (fun k v => modify fun (s : List ((UInt8 × Lean.Expr) × Bool)) => (k, v) :: s)
    (fun n us => pure (rec596LookupTD n us))
    (fun n us => pure (rec596InductInfo n us))
    (fun fuel sName idx s extra =>
      pure (reduceProjFieldAux rec596LookupTD rec596CtorArity fuel sName idx s extra))
    (fun fuel x =>
      pure (exprMentionsNonPropSortAux rec596LookupTD rec596InductInfo fuel [] x rec596CtorArity,
        infDepth, false))
    fuelDefault checkExistential 32 2048 [] [] e).run' []).1

@[expose] public def rec596RunMemoSeq (fuelDefault checkExistential : Bool)
    (es : List Lean.Expr) : List Bool :=
  let rec go : List Lean.Expr → StateM (List ((UInt8 × Lean.Expr) × Bool)) (List Bool)
    | [] => pure []
    | e :: rest => do
      let (r, _, _) ← typeReturnsCostedMemoCore
        (m := StateM (List ((UInt8 × Lean.Expr) × Bool)))
        (exprIsClosedPure 0)
        (fun k => do
          let s : List ((UInt8 × Lean.Expr) × Bool) ← get
          pure ((s.find? fun p => pureMemoKeyEq p.1 k).map Prod.snd))
        (fun k v => modify fun (s : List ((UInt8 × Lean.Expr) × Bool)) => (k, v) :: s)
        (fun n us => pure (rec596LookupTD n us))
        (fun n us => pure (rec596InductInfo n us))
        (fun fuel sName idx s extra =>
          pure (reduceProjFieldAux rec596LookupTD rec596CtorArity fuel sName idx s extra))
        (fun fuel x =>
          pure (exprMentionsNonPropSortAux rec596LookupTD rec596InductInfo fuel [] x rec596CtorArity,
            infDepth, false))
        fuelDefault checkExistential 32 2048 [] [] e
      let rs ← go rest
      pure (r :: rs)
  (go es).run' []

@[expose] public def rec596RunWitnessMemo (e : Lean.Expr) : Bool :=
  (witnessTypeMayReturnCostedMemoCore
    (m := StateM (List ((UInt8 × Lean.Expr) × Bool)))
    (exprIsClosedPure 0)
    (fun k => do
      let s : List ((UInt8 × Lean.Expr) × Bool) ← get
      pure ((s.find? fun p => pureMemoKeyEq p.1 k).map Prod.snd))
    (fun k v => modify fun (s : List ((UInt8 × Lean.Expr) × Bool)) => (k, v) :: s)
    (fun n us => pure (rec596LookupTD n us))
    (fun n us => pure (rec596InductInfo n us))
    (fun fuel sName idx s extra =>
      pure (reduceProjFieldAux rec596LookupTD rec596CtorArity fuel sName idx s extra))
    (fun fuel x =>
      pure (exprMentionsNonPropSortAux rec596LookupTD rec596InductInfo fuel [] x rec596CtorArity,
        infDepth, false))
    32 [] e).run' []

public theorem selfCheck_costed_596_first_order_pure :
    let type0 := Lean.Expr.sort (.succ .zero)
    let tyCostedNat :=
      Lean.Expr.app (.const `Acorn.Costed []) (.const `Nat [])
    let tyCostedWithNat :=
      Lean.Expr.app (.app (.const `Acorn.CostedWith []) (.const `Acorn.Site [])) (.const `Nat [])
    let lamId := Lean.Expr.lam `g type0 (.bvar 0) .default
    let lamRecOuter :=
      Lean.Expr.lam `b type0
        (.app (.app (.const `Test.RecApply []) lamId) (.bvar 0)) .default
    let eRecApplyWitness :=
      Lean.Expr.app (.app (.const `Test.RecApply []) lamRecOuter) tyCostedNat
    let eRecApplyWithWitness :=
      Lean.Expr.app (.app (.const `Test.RecApply []) lamRecOuter) tyCostedWithNat
    let eRecApplyNamedDef :=
      Lean.Expr.app (.app (.const `Test.RecApply []) (.const `Test.WrapRec [])) tyCostedNat
    let eRecApplyOptionNat :=
      Lean.Expr.app (.app (.const `Test.RecApply []) (.const `Option [])) (.const `Nat [])
    let eRecApplyConstLam :=
      Lean.Expr.app (.app (.const `Test.RecApply [])
        (.lam `_ type0 (.const `Nat []) .default)) (.const `Nat [])
    let eRecApplyPartial :=
      Lean.Expr.app (.const `Test.RecApply []) (.const `Option [])
    let eRecAliasNamed :=
      Lean.Expr.app (.app (.const `Test.RecAlias []) (.const `Test.WrapRecAlias [])) tyCostedNat
    let eBoxFInner :=
      Lean.Expr.app (.const `Test.BoxF.mk []) lamId
    let eBoxFOuter :=
      Lean.Expr.app (.const `Test.BoxF.mk [])
        (.lam `b type0
          (.app (.app (.const `Test.RecBoxF []) eBoxFInner) (.bvar 0)) .default)
    let eRecBoxFWitness :=
      Lean.Expr.app (.app (.const `Test.RecBoxF []) eBoxFOuter) tyCostedNat
    let eRecCurried :=
      Lean.Expr.app (.app (.const `Test.RecCurried [])
        (.lam `_ (.const `Nat []) (.const `Option []) .default)) (.const `Nat [])
    let eRecMissingParams :=
      Lean.Expr.app (.const `Test.RecMissingParams []) (.const `Nat [])
    let eRecSortLamArg :=
      Lean.Expr.app (.const `Test.RecSortLamArg []) lamId
    let eListNat := Lean.Expr.app (.const `List []) (.const `Nat [])
    let eListCosted := Lean.Expr.app (.const `List []) tyCostedNat
    let eListListNat := Lean.Expr.app (.const `List []) eListNat
    let eListListCosted := Lean.Expr.app (.const `List []) eListCosted
    let eTreeNat := Lean.Expr.app (.const `Test.Tree []) (.const `Nat [])
    let eTreeCosted := Lean.Expr.app (.const `Test.Tree []) tyCostedNat
    let eRecNatBenign :=
      Lean.Expr.app (.app (.const `Test.RecNat []) (.lit (.natVal 0))) (.const `Nat [])
    let eRecNatCosted :=
      Lean.Expr.app (.app (.const `Test.RecNat []) (.lit (.natVal 0))) tyCostedNat
    let eImplConstNat :=
      Lean.Expr.app (.app (.const `Std.DTreeMap.Internal.Impl [.zero, .zero]) (.const `Nat []))
        (.lam `_ (.const `Nat []) (.const `Nat []) .default)
    let eImplConstCosted :=
      Lean.Expr.app (.app (.const `Std.DTreeMap.Internal.Impl [.zero, .zero]) (.const `Nat []))
        (.lam `_ (.const `Nat []) tyCostedNat .default)
    let eImplNonConstDep :=
      Lean.Expr.app (.app (.const `Std.DTreeMap.Internal.Impl [.zero, .zero]) (.const `Nat []))
        (.lam `n (.const `Nat []) (.app (.const `Test.DepFam []) (.bvar 0)) .default)
    let eImplHighSort :=
      Lean.Expr.app (.app (.const `Std.DTreeMap.Internal.Impl [.succ .zero, .zero]) type0)
        (.lam `_ type0 (.const `Nat []) .default)
    typeReturnsCostedFailClosed rec596LookupTD rec596InductInfo eRecApplyWitness rec596CtorArity = true ∧
    typeReturnsCostedConcreteFailClosed rec596LookupTD rec596InductInfo eRecApplyWitness rec596CtorArity = true ∧
    typeReturnsCosted rec596LookupTD rec596InductInfo eRecApplyWitness rec596CtorArity = true ∧
    witnessTypeMayReturnCostedAux rec596LookupTD rec596InductInfo 32 [] eRecApplyWitness rec596CtorArity = true ∧
    typeReturnsCostedFailClosed rec596LookupTD rec596InductInfo eRecApplyWithWitness rec596CtorArity = true ∧
    typeReturnsCostedFailClosed rec596LookupTD rec596InductInfo eRecApplyNamedDef rec596CtorArity = true ∧
    typeReturnsCostedFailClosed rec596LookupTD rec596InductInfo eRecApplyOptionNat rec596CtorArity = true ∧
    typeReturnsCostedFailClosed rec596LookupTD rec596InductInfo eRecApplyConstLam rec596CtorArity = true ∧
    typeReturnsCostedFailClosed rec596LookupTD rec596InductInfo eRecApplyPartial rec596CtorArity = true ∧
    typeReturnsCostedFailClosed rec596LookupTD rec596InductInfo eRecAliasNamed rec596CtorArity = true ∧
    typeReturnsCostedFailClosed rec596LookupTD rec596InductInfo eRecBoxFWitness rec596CtorArity = true ∧
    typeReturnsCostedFailClosed rec596LookupTD rec596InductInfo eRecCurried rec596CtorArity = true ∧
    typeReturnsCostedFailClosed rec596LookupTD rec596InductInfo eRecMissingParams rec596CtorArity = true ∧
    typeReturnsCostedFailClosed rec596LookupTD rec596InductInfo eRecSortLamArg rec596CtorArity = true ∧
    typeReturnsCostedFailClosed rec596LookupTD rec596InductInfo eListNat rec596CtorArity = false ∧
    typeReturnsCosted rec596LookupTD rec596InductInfo eListNat rec596CtorArity = false ∧
    witnessTypeMayReturnCostedAux rec596LookupTD rec596InductInfo 32 [] eListNat rec596CtorArity = false ∧
    typeReturnsCostedFailClosed rec596LookupTD rec596InductInfo eListCosted rec596CtorArity = true ∧
    typeReturnsCosted rec596LookupTD rec596InductInfo eListCosted rec596CtorArity = true ∧
    witnessTypeMayReturnCostedAux rec596LookupTD rec596InductInfo 32 [] eListCosted rec596CtorArity = true ∧
    typeReturnsCostedFailClosed rec596LookupTD rec596InductInfo eListListNat rec596CtorArity = false ∧
    typeReturnsCostedFailClosed rec596LookupTD rec596InductInfo eListListCosted rec596CtorArity = true ∧
    typeReturnsCostedFailClosed rec596LookupTD rec596InductInfo eTreeNat rec596CtorArity = false ∧
    witnessTypeMayReturnCostedAux rec596LookupTD rec596InductInfo 32 [] eTreeNat rec596CtorArity = false ∧
    typeReturnsCostedFailClosed rec596LookupTD rec596InductInfo eTreeCosted rec596CtorArity = true ∧
    witnessTypeMayReturnCostedAux rec596LookupTD rec596InductInfo 32 [] eTreeCosted rec596CtorArity = true ∧
    typeReturnsCostedFailClosed rec596LookupTD rec596InductInfo eRecNatBenign rec596CtorArity = false ∧
    typeReturnsCostedFailClosed rec596LookupTD rec596InductInfo eRecNatCosted rec596CtorArity = true ∧
    typeReturnsCostedFailClosed rec596LookupTD rec596InductInfo eImplConstNat rec596CtorArity = false ∧
    witnessTypeMayReturnCostedAux rec596LookupTD rec596InductInfo 32 [] eImplConstNat rec596CtorArity = false ∧
    typeReturnsCostedFailClosed rec596LookupTD rec596InductInfo eImplConstCosted rec596CtorArity = true ∧
    witnessTypeMayReturnCostedAux rec596LookupTD rec596InductInfo 32 [] eImplConstCosted rec596CtorArity = true ∧
    typeReturnsCostedFailClosed rec596LookupTD rec596InductInfo eImplNonConstDep rec596CtorArity = true ∧
    typeReturnsCostedFailClosed rec596LookupTD rec596InductInfo eImplHighSort rec596CtorArity = true ∧
    typeReturnsCostedFailClosed rec596LookupTD rec596InductInfo (.const `Nat []) rec596CtorArity = false := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide⟩

public theorem selfCheck_costed_596_first_order_memo :
    let type0 := Lean.Expr.sort (.succ .zero)
    let tyCostedNat :=
      Lean.Expr.app (.const `Acorn.Costed []) (.const `Nat [])
    let tyCostedWithNat :=
      Lean.Expr.app (.app (.const `Acorn.CostedWith []) (.const `Acorn.Site [])) (.const `Nat [])
    let lamId := Lean.Expr.lam `g type0 (.bvar 0) .default
    let lamRecOuter :=
      Lean.Expr.lam `b type0
        (.app (.app (.const `Test.RecApply []) lamId) (.bvar 0)) .default
    let eRecApplyWitness :=
      Lean.Expr.app (.app (.const `Test.RecApply []) lamRecOuter) tyCostedNat
    let eRecApplyWithWitness :=
      Lean.Expr.app (.app (.const `Test.RecApply []) lamRecOuter) tyCostedWithNat
    let eRecApplyNamedDef :=
      Lean.Expr.app (.app (.const `Test.RecApply []) (.const `Test.WrapRec [])) tyCostedNat
    let eRecApplyOptionNat :=
      Lean.Expr.app (.app (.const `Test.RecApply []) (.const `Option [])) (.const `Nat [])
    let eRecApplyConstLam :=
      Lean.Expr.app (.app (.const `Test.RecApply [])
        (.lam `_ type0 (.const `Nat []) .default)) (.const `Nat [])
    let eRecApplyPartial :=
      Lean.Expr.app (.const `Test.RecApply []) (.const `Option [])
    let eRecAliasNamed :=
      Lean.Expr.app (.app (.const `Test.RecAlias []) (.const `Test.WrapRecAlias [])) tyCostedNat
    let eBoxFInner :=
      Lean.Expr.app (.const `Test.BoxF.mk []) lamId
    let eBoxFOuter :=
      Lean.Expr.app (.const `Test.BoxF.mk [])
        (.lam `b type0
          (.app (.app (.const `Test.RecBoxF []) eBoxFInner) (.bvar 0)) .default)
    let eRecBoxFWitness :=
      Lean.Expr.app (.app (.const `Test.RecBoxF []) eBoxFOuter) tyCostedNat
    let eRecCurried :=
      Lean.Expr.app (.app (.const `Test.RecCurried [])
        (.lam `_ (.const `Nat []) (.const `Option []) .default)) (.const `Nat [])
    let eRecMissingParams :=
      Lean.Expr.app (.const `Test.RecMissingParams []) (.const `Nat [])
    let eRecSortLamArg :=
      Lean.Expr.app (.const `Test.RecSortLamArg []) lamId
    let eListNat := Lean.Expr.app (.const `List []) (.const `Nat [])
    let eListCosted := Lean.Expr.app (.const `List []) tyCostedNat
    let eListListNat := Lean.Expr.app (.const `List []) eListNat
    let eListListCosted := Lean.Expr.app (.const `List []) eListCosted
    let eTreeNat := Lean.Expr.app (.const `Test.Tree []) (.const `Nat [])
    let eTreeCosted := Lean.Expr.app (.const `Test.Tree []) tyCostedNat
    let eRecNatBenign :=
      Lean.Expr.app (.app (.const `Test.RecNat []) (.lit (.natVal 0))) (.const `Nat [])
    let eRecNatCosted :=
      Lean.Expr.app (.app (.const `Test.RecNat []) (.lit (.natVal 0))) tyCostedNat
    let eImplConstNat :=
      Lean.Expr.app (.app (.const `Std.DTreeMap.Internal.Impl [.zero, .zero]) (.const `Nat []))
        (.lam `_ (.const `Nat []) (.const `Nat []) .default)
    let eImplConstCosted :=
      Lean.Expr.app (.app (.const `Std.DTreeMap.Internal.Impl [.zero, .zero]) (.const `Nat []))
        (.lam `_ (.const `Nat []) tyCostedNat .default)
    let eImplNonConstDep :=
      Lean.Expr.app (.app (.const `Std.DTreeMap.Internal.Impl [.zero, .zero]) (.const `Nat []))
        (.lam `n (.const `Nat []) (.app (.const `Test.DepFam []) (.bvar 0)) .default)
    let eImplHighSort :=
      Lean.Expr.app (.app (.const `Std.DTreeMap.Internal.Impl [.succ .zero, .zero]) type0)
        (.lam `_ type0 (.const `Nat []) .default)
    rec596RunMemo true true eRecApplyWitness = true ∧
    rec596RunMemo true false eRecApplyWitness = true ∧
    rec596RunMemo false false eRecApplyWitness = true ∧
    rec596RunWitnessMemo eRecApplyWitness = true ∧
    rec596RunMemo true true eRecApplyWithWitness = true ∧
    rec596RunMemo true true eRecApplyNamedDef = true ∧
    rec596RunMemo true true eRecApplyOptionNat = true ∧
    rec596RunMemo true true eRecApplyConstLam = true ∧
    rec596RunMemo true true eRecApplyPartial = true ∧
    rec596RunMemo true true eRecAliasNamed = true ∧
    rec596RunMemo true true eRecBoxFWitness = true ∧
    rec596RunMemo true true eRecCurried = true ∧
    rec596RunMemo true true eRecMissingParams = true ∧
    rec596RunMemo true true eRecSortLamArg = true ∧
    rec596RunMemo true true eListNat = false ∧
    rec596RunMemo false false eListNat = false ∧
    rec596RunWitnessMemo eListNat = false ∧
    rec596RunMemo true true eListCosted = true ∧
    rec596RunMemo false false eListCosted = true ∧
    rec596RunWitnessMemo eListCosted = true ∧
    rec596RunMemo true true eListListNat = false ∧
    rec596RunMemo true true eListListCosted = true ∧
    rec596RunMemo true true eTreeNat = false ∧
    rec596RunWitnessMemo eTreeNat = false ∧
    rec596RunMemo true true eTreeCosted = true ∧
    rec596RunWitnessMemo eTreeCosted = true ∧
    rec596RunMemo true true eRecNatBenign = false ∧
    rec596RunMemo true true eRecNatCosted = true ∧
    rec596RunMemo true true eImplConstNat = false ∧
    rec596RunWitnessMemo eImplConstNat = false ∧
    rec596RunMemo true true eImplConstCosted = true ∧
    rec596RunWitnessMemo eImplConstCosted = true ∧
    rec596RunMemo true true eImplNonConstDep = true ∧
    rec596RunMemo true true eImplHighSort = true ∧
    rec596RunMemo true true (.const `Nat []) = false ∧
    rec596RunMemoSeq true true
      [eRecApplyWitness, eListNat, eListCosted, eTreeNat, eTreeCosted,
        eImplConstNat, eImplConstCosted, eRecApplyWitness, eListNat] =
      [true, false, true, false, true, false, true, true, false] := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide⟩


end AcornNativeRuntimeResources
