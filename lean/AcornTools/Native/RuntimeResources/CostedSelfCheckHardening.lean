module

public import AcornTools.Native.RuntimeResources.Metrics
public import AcornTools.Native.RuntimeResources.CostedAllowlist
public import AcornTools.Native.RuntimeResources.CostedCheck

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
      | .str (.str .anonymous "Test") "Box" => some (.induct false 0 [[tyCostedNat]])
      | .str (.str .anonymous "Test") "NestedBox" =>
        some (.induct false 0 [[.const `Test.Box []]])
      | .str (.str .anonymous "Test") "MyPropInd" => some (.induct true 0 [])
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
      typeReturnsCosted lookupR2 inductR2 t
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
      | some ty, some val => if exprReducesToSort envDefVal ty then some val else none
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
    exprReducesToSort envDefVal (.const `Test.MyType []) = true ∧
    exprReducesToSort envDefVal (.const `Test.MyType2 []) = true ∧
    exprReducesToSort envDefVal (.const `Nat []) = false ∧
    typeReturnsCostedFailClosed lookupTypeDef (fun _ => none)
      (.const `Test.AliasCosted []) = true ∧
    typeReturnsCostedFailClosed lookupTypeDef (fun _ => none)
      (.app (.const `Option []) (.const `Test.AliasCosted [])) = true ∧
    typeReturnsCostedFailClosed lookupTypeDef (fun _ => none) (.const `Test.ValueDef []) = false ∧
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
      | .str .anonymous "Nat" => some (.induct false 0 [[], [.const `Nat []]])
      | .str .anonymous "Option" => some (.induct false 1 [[], [.bvar 0]])
      | .str .anonymous "Sigma" => some (.induct false 2 [sigmaFields])
      | .str (.str .anonymous "Test") "SafeChosen" => some (.induct false 0 [[.const `Nat []]])
      | .str (.str .anonymous "Test") "AgentCB" => some (.induct false 2 [agentCBFields])
      | .str (.str .anonymous "Test") "HiddenBox" => some (.induct false 0 [[type0, .bvar 0]])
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
    let chkExist (val : Lean.Expr) : Bool :=
      existentialBodyMayPackCosted (fun _ => none) inductEx ctorEx casesOnEx helperEx val
    functorIsSafeNonCosted lookupF fStateRefSafe = true ∧
    functorIsSafeNonCosted lookupF fStateRefCosted = false ∧
    functorIsSafeNonCosted lookupF fStateRefCustom = false ∧
    functorIsSafeNonCosted lookupF fStateRefShort = false ∧
    functorIsSafeNonCosted lookupF fEarlySafe = true ∧
    functorIsSafeNonCosted lookupF fAtomicSafe = true ∧
    functorIsSafeNonCosted lookupF fNestedEarly = true ∧
    functorIsSafeNonCosted lookupF fEarlyCosted = false ∧
    functorIsSafeNonCosted lookupF fEarlyCustom = false ∧
    functorIsSafeNonCosted lookupF fAtomicCustom = false ∧
    functorIsSafeNonCosted lookupF fEarlyPolyErr = true ∧
    functorIsSafeNonCosted lookupF fEarlyPolyM = false ∧
    functorIsSafeNonCosted lookupF fBreakSafe = true ∧
    functorIsSafeNonCosted lookupF (.app (.const `Test.Wrap []) (.const `Acorn.Costed [])) = false ∧
    functorIsSafeNonCosted lookupF (.app (.const `Test.WrapOpt []) (.const `Acorn.Costed [])) = false ∧
    functorIsSafeNonCosted lookupF (.app (.const `Test.Wrap []) (.const `Test.Custom [])) = false ∧
    chkNonCosted `Test.v1_pureEarlySafe ePureEarlySafe = true ∧
    chkNonCosted `Test.v1_pureAtomicSafe ePureAtomicSafe = true ∧
    chkNonCosted `Test.v1_pureAtomicCustom ePureAtomicCustom = false ∧
    typeReturnsCostedConcreteFailClosed (fun _ => none) inductEx
      (.app (.app (.const `Test.AgentCB []) (.const `Nat [])) (.const `Nat [])) = false ∧
    typeReturnsCostedFailClosed (fun _ => none) inductEx
      (.app (.app (.const `Test.AgentCB []) (.const `Nat [])) (.const `Nat [])) = true ∧
    typeReturnsCostedConcreteFailClosed (fun _ => none) inductEx
      (.app (.app (.const `Test.AgentCB []) tyCostedNat) (.const `Nat [])) = true ∧
    typeReturnsCostedConcreteFailClosed (fun _ => none) inductEx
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


end AcornNativeRuntimeResources
