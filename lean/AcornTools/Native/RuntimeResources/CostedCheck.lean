module

public import Lean.Environment
public import Lean.Compiler.ExternAttr
public import Lean.Compiler.ImplementedByAttr
public import Lean.Compiler.CSimpAttr
public import Std.Data.TreeSet.Basic
public import AcornTools.Artifacts
public import AcornTools.Native.RuntimeResources.Metrics
public import AcornTools.Native.RuntimeResources.CostedAllowlist
import Std.Data.TreeSet.Lemmas

@[expose] public section

namespace AcornNativeRuntimeResources
open Lean

inductive LocalBinding where
  | param (ty : Lean.Expr)
  | bound (id : Nat) (ty : Lean.Expr) (val : Lean.Expr) (env : List LocalBinding)

def localBindingType? (env : List LocalBinding) (idx : Nat) : Option Lean.Expr :=
  match env.drop idx with
  | .param ty :: _ => some ty
  | .bound _ ty _ _ :: _ => some ty
  | [] => none

structure CostedStructuralCounts where
  opSites : Nat := 0
  chargeSites : Nat := 0
  pureSites : Nat := 0
  branchSites : Nat := 0
  combinatorCalls : Nat := 0
  costedHelperCalls : Nat := 0
  deriving BEq, DecidableEq, Repr

def CostedStructuralCounts.add (a b : CostedStructuralCounts) : CostedStructuralCounts where
  opSites := a.opSites + b.opSites
  chargeSites := a.chargeSites + b.chargeSites
  pureSites := a.pureSites + b.pureSites
  branchSites := a.branchSites + b.branchSites
  combinatorCalls := a.combinatorCalls + b.combinatorCalls
  costedHelperCalls := a.costedHelperCalls + b.costedHelperCalls

def CostedStructuralCounts.totalSites (c : CostedStructuralCounts) : Nat :=
  c.opSites + c.chargeSites + c.pureSites + c.branchSites +
    c.combinatorCalls + c.costedHelperCalls

structure CostedExprAudit where
  opHelpers : List Name := []
  ratchetedOps : List Name := []
  counts : CostedStructuralCounts := {}
  deriving BEq, Repr

def dedupNamesRev : List Name → List Name → List Name
  | [], acc => acc
  | n :: rest, acc =>
    if acc.any (AcornArtifacts.nameEq · n) then
      dedupNamesRev rest acc
    else
      dedupNamesRev rest (n :: acc)

def normalizeCostedExprAudit (a : CostedExprAudit) : CostedExprAudit where
  opHelpers := dedupNamesRev a.opHelpers []
  ratchetedOps := dedupNamesRev a.ratchetedOps []
  counts := a.counts

def mergeOpAudit (acc : CostedExprAudit) (helpers ratchets : List Name) : CostedExprAudit :=
  { acc with
    opHelpers := helpers ++ acc.opHelpers
    ratchetedOps := ratchets ++ acc.ratchetedOps }

structure OpCheckState where
  checkedDefs : List (Name × Nat) := []
  checkedLets : List Nat := []
  nextLetId : Nat := 0
  visitedHelpers : List Name := []
  ratchetedOps : List Name := []

inductive ArgRole where
  | erased
  | costed
  | polyParams (typeArgIdxs : List Nat)
  | value
  deriving BEq, Repr

structure DeclArgSpec where
  retIsProp : Bool
  retIsPropType : Bool
  retReturnsCosted : Bool
  paramRoles : List ArgRole

def argSpecFromPropMask (propArgMask? : Name → Option (Bool × List Bool))
    (c : Name) : Option DeclArgSpec :=
  match propArgMask? c with
  | none => none
  | some (retIsProp, mask) =>
    some {
      retIsProp := retIsProp
      retIsPropType := false
      retReturnsCosted := false
      paramRoles := mask.map fun b => if b then ArgRole.erased else ArgRole.value
    }

def erasedCastArgSpec? (c : Name) : Option DeclArgSpec :=
  if AcornArtifacts.nameEq c `Eq.rec || AcornArtifacts.nameEq c `Eq.ndrec ||
      AcornArtifacts.nameEq c `Eq.drec || AcornArtifacts.nameEq c `Eq.ndrec_symm ||
      AcornArtifacts.nameEq c `HEq.rec || AcornArtifacts.nameEq c `HEq.ndrec then
    some ⟨false, false, false, [.erased, .erased, .erased, .polyParams [2], .erased, .erased]⟩
  else if AcornArtifacts.nameEq c `Eq.recOn || AcornArtifacts.nameEq c `Eq.ndrecOn ||
      AcornArtifacts.nameEq c `HEq.recOn then
    some ⟨false, false, false, [.erased, .erased, .erased, .erased, .erased, .polyParams [2]]⟩
  else if AcornArtifacts.nameEq c `cast then
    some ⟨false, false, false, [.erased, .erased, .erased, .polyParams [1]]⟩
  else none

def fallbackArgSpec (c : Name) : Option DeclArgSpec :=
  match erasedCastArgSpec? c with
  | some s => some s
  | none =>
  if AcornArtifacts.nameEq c `ite then
    some ⟨false, false, false, [.erased, .erased, .value, .polyParams [0], .polyParams [0]]⟩
  else if AcornArtifacts.nameEq c `dite then
    some ⟨false, false, false, [.erased, .erased, .value, .polyParams [0], .polyParams [0]]⟩
  else if AcornArtifacts.nameEq c `cond then
    some ⟨false, false, false, [.erased, .value, .polyParams [0], .polyParams [0]]⟩
  else if AcornArtifacts.nameEq c `Acorn.CostedWith.op then
    some ⟨false, false, true, [.erased, .erased, .value, .value]⟩
  else if AcornArtifacts.nameEq c `Acorn.Costed.op then
    some ⟨false, false, true, [.erased, .value, .value]⟩
  else if AcornArtifacts.nameEq c `Acorn.CostedWith.pure then
    some ⟨false, false, true, [.erased, .erased, .value]⟩
  else if AcornArtifacts.nameEq c `Acorn.Costed.pure then
    some ⟨false, false, true, [.erased, .value]⟩
  else if AcornArtifacts.nameEq c `Acorn.CostedWith.charge then
    some ⟨false, false, true, [.erased, .erased, .value, .costed]⟩
  else if AcornArtifacts.nameEq c `Acorn.Costed.charge then
    some ⟨false, false, true, [.erased, .value, .costed]⟩
  else if AcornArtifacts.nameEq c `Acorn.CostedWith.bind then
    some ⟨false, false, true, [.erased, .erased, .erased, .costed, .costed]⟩
  else if AcornArtifacts.nameEq c `Acorn.Costed.bind then
    some ⟨false, false, true, [.erased, .erased, .costed, .costed]⟩
  else if AcornArtifacts.nameEq c `Acorn.CostedWith.ite ||
      AcornArtifacts.nameEq c `Acorn.CostedWith.dite then
    some ⟨false, false, true, [.erased, .erased, .erased, .value, .costed, .costed]⟩
  else if AcornArtifacts.nameEq c `Acorn.Costed.ite ||
      AcornArtifacts.nameEq c `Acorn.Costed.dite then
    some ⟨false, false, true, [.erased, .erased, .value, .costed, .costed]⟩
  else if AcornArtifacts.nameEq c `Acorn.CostedWith.replicate then
    some ⟨false, false, true, [.erased, .erased, .erased, .value, .value]⟩
  else if AcornArtifacts.nameEq c `Nat.casesOn || AcornArtifacts.nameEq c `Bool.casesOn then
    some ⟨false, false, false, [.erased, .value, .polyParams [0], .polyParams [0]]⟩
  else if AcornArtifacts.nameEq c `Option.casesOn || AcornArtifacts.nameEq c `List.casesOn then
    some ⟨false, false, false, [.erased, .erased, .value, .polyParams [1], .polyParams [1]]⟩
  else if AcornArtifacts.nameEq c `Prod.casesOn then
    some ⟨false, false, false, [.erased, .erased, .erased, .value, .polyParams [2]]⟩
  else if AcornArtifacts.nameEq c `Unit.casesOn || AcornArtifacts.nameEq c `PUnit.casesOn then
    some ⟨false, false, false, [.erased, .value, .polyParams [0]]⟩
  else if AcornArtifacts.nameEq c `Prod.mk then
    some ⟨false, false, false, [.erased, .erased, .polyParams [0], .polyParams [1]]⟩
  else if AcornArtifacts.nameEq c `Option.some then
    some ⟨false, false, false, [.erased, .polyParams [0]]⟩
  else if AcornArtifacts.nameEq c `Pure.pure then
    some ⟨false, false, false, [.erased, .value, .erased, .value]⟩
  else if AcornArtifacts.nameEq c `Pure.mk then
    some ⟨false, false, false, [.erased, .value]⟩
  else none

def isAllowedSyntheticExternal (c : Name) : Bool :=
  if isKernelRecursionEliminator c || isEmptyListOnlyArrayCtor c || isGetElemOpName c ||
      isCostedValName c || isCostedMkName c || isCostedInstPureName c || isCostedElimName c then
    false
  else if isAllowedO1ExternalOp c then
    true
  else
    match c with
    | .str .anonymous s =>
      s == "Nat" || s == "Bool" || s == "Unit" || s == "PUnit" || s == "List" ||
      s == "Array" || s == "Vector" || s == "ByteArray" || s == "Option" || s == "Prod" ||
      s == "Subtype" || s == "True" || s == "False" || s == "Eq" || s == "HEq" ||
      s == "And" || s == "Or" || s == "Not" || s == "Ne" || s == "Exists" || s == "Iff" ||
      s == "Except" || s == "Id" || s == "StateT"
    | .str (.str .anonymous r) s =>
      match r with
      | "Nat" => s == "zero" || s == "succ" || s == "casesOn"
      | "Bool" => s == "true" || s == "false" || s == "casesOn"
      | "Unit" | "PUnit" => s == "unit" || s == "casesOn"
      | "List" => s == "nil" || s == "cons" || s == "casesOn"
      | "Option" => s == "none" || s == "some" || s == "casesOn"
      | "Prod" => s == "mk" || s == "casesOn"
      | "Subtype" => s == "mk"
      | "True" | "False" | "Eq" | "HEq" | "And" | "Or" | "Not" | "Ne" |
        "Exists" | "Iff" | "Except" | "Id" | "StateT" => true
      | "Acorn" => s == "Site" || s == "Binary32"
      | "Test" =>
        s == "Fn" || s == "Mask" || s == "MyArr" || s == "MyList" || s == "MyCosted" ||
        s == "MyOpt" || s == "Wrap" || s == "WrapOpt" || s == "Custom" ||
        s == "PropThm" || s == "polyHelper"
      | _ => false
    | .str (.str (.str .anonymous "Acorn") mid) s =>
      (mid == "Site" && (s == "visit" || s == "read" || s == "compare")) ||
      (mid == "Binary32" && (s == "add" || s == "sub" || s == "mul" || s == "div")) ||
      (mid == "Portable" && s == "tanh") ||
      (mid == "PortableTrig" && s == "sin")
    | _ => false

def forallLeadArity : Lean.Expr → Nat
  | .mdata _ inner => forallLeadArity inner
  | .forallE _ _ body _ => 1 + forallLeadArity body
  | _ => 0

def nthForallDomain? : Nat → Lean.Expr → Option Lean.Expr
  | 0, .forallE _ dom _ _ => some dom
  | n + 1, .forallE _ _ body _ => nthForallDomain? n body
  | n, .mdata _ inner => nthForallDomain? n inner
  | _, _ => none

def isNonRecursiveRecAppWith
    (lookupRec? : Name → Option (Nat × Nat × Nat × Lean.Expr × List Nat))
    (c : Name) (args : List Lean.Expr) : Bool :=
  if !AcornArtifacts.nameEq c `List.rec then
    false
  else
    match lookupRec? c with
    | some (allLen, minorStart, numMinors, recTy, ruleFields) =>
      if allLen != 1 || args.length < minorStart + numMinors then false
      else
        (ruleFields.zipIdx).all fun (nfields, idx) =>
          match nthForallDomain? (minorStart + idx) recTy, args[minorStart + idx]? with
          | some minorTy, some minorArg =>
            let totalBinders := forallLeadArity minorTy
            if totalBinders < nfields then false
            else
              let numIH := totalBinders - nfields
              if numIH == 0 then true
              else
                match peelLeadingLams totalBinders minorArg with
                | some body =>
                  (List.range numIH).all fun j => !exprHasLooseBVar j body
                | none => false
          | _, _ => false
    | none => false

def isEnvNonRecursiveRecApp (env : Environment) (c : Name)
    (args : List Lean.Expr) : Bool :=
  let lookupRec? : Name → Option (Nat × Nat × Nat × Lean.Expr × List Nat) := fun n =>
    match env.find? n with
    | some (.recInfo rv) =>
      some (rv.all.length, rv.numParams + rv.numMotives, rv.numMinors, rv.type,
        rv.rules.map (·.nfields))
    | _ => none
  isNonRecursiveRecAppWith lookupRec? c args

def syntheticRecMotiveIdxs? (c : Name) : Option (List Nat) :=
  if AcornArtifacts.nameEq c `Nat.rec || AcornArtifacts.nameEq c `Nat.recOn ||
      AcornArtifacts.nameEq c `Nat.brecOn then
    some [0]
  else if AcornArtifacts.nameEq c `List.rec || AcornArtifacts.nameEq c `List.recOn ||
      AcornArtifacts.nameEq c `List.brecOn ||
      AcornArtifacts.nameEq c `WellFounded.fix || AcornArtifacts.nameEq c `WellFounded.Nat.fix then
    some [1]
  else if AcornArtifacts.nameEq c `WellFounded.fixF ||
      AcornArtifacts.nameEq c `Acc.rec || AcornArtifacts.nameEq c `Acc.recOn ||
      AcornArtifacts.nameEq c `Acc.ndrec || AcornArtifacts.nameEq c `Acc.ndrecOn ||
      AcornArtifacts.nameEq c `Acc.rec' || AcornArtifacts.nameEq c `Acc.recOn' ||
      AcornArtifacts.nameEq c `Acc.ndrec' || AcornArtifacts.nameEq c `Acc.ndrecOn' ||
      AcornArtifacts.nameEq c `Acc.recC then
    some [2]
  else none

def envRecMotiveIdxs? (env : Environment) (c : Name) : Option (List Nat) :=
  if AcornArtifacts.nameEq c `WellFounded.fix || AcornArtifacts.nameEq c `WellFounded.Nat.fix then
    some [1]
  else if AcornArtifacts.nameEq c `WellFounded.fixF ||
      AcornArtifacts.nameEq c `Acc.ndrec || AcornArtifacts.nameEq c `Acc.ndrecOn ||
      AcornArtifacts.nameEq c `Acc.rec' || AcornArtifacts.nameEq c `Acc.recOn' ||
      AcornArtifacts.nameEq c `Acc.ndrec' || AcornArtifacts.nameEq c `Acc.ndrecOn' ||
      AcornArtifacts.nameEq c `Acc.recC then
    some [2]
  else
    match env.find? c with
    | some (.recInfo rv) =>
      if rv.numMotives > 0 then
        some ((List.range rv.numMotives).map (rv.numParams + ·))
      else none
    | _ =>
      if Lean.isRecOnRecursor env c || Lean.isBRecOnRecursor env c then
        match c with
        | .str p seg =>
          let recSeg :=
            if seg == "recOn" || seg == "brecOn" then "rec"
            else if seg.startsWith "recOn_" then "rec" ++ String.ofList (seg.toList.drop 5)
            else if seg.startsWith "brecOn_" then "rec" ++ String.ofList (seg.toList.drop 6)
            else ""
          if recSeg.isEmpty then none
          else
            match env.find? (.str p recSeg) with
            | some (.recInfo rv) =>
              if rv.numMotives > 0 then
                some ((List.range rv.numMotives).map (rv.numParams + ·))
              else none
            | _ => none
        | _ => none
      else
        none

def nameCmp : Name → Name → Ordering
  | .anonymous, .anonymous => .eq
  | .anonymous, _ => .lt
  | _, .anonymous => .gt
  | .num p1 k1, .num p2 k2 =>
    match compare k1 k2 with
    | .eq => nameCmp p1 p2
    | o => o
  | .num _ _, .str _ _ => .lt
  | .str _ _, .num _ _ => .gt
  | .str p1 s1, .str p2 s2 =>
    match compare s1 s2 with
    | .eq => nameCmp p1 p2
    | o => o

private theorem nameCmp_eq_swap : ∀ (a b : Name), nameCmp a b = (nameCmp b a).swap
  | .anonymous, .anonymous => rfl
  | .anonymous, .num _ _ => rfl
  | .anonymous, .str _ _ => rfl
  | .num _ _, .anonymous => rfl
  | .str _ _, .anonymous => rfl
  | .num _ _, .str _ _ => rfl
  | .str _ _, .num _ _ => rfl
  | .num p1 k1, .num p2 k2 => by
    unfold nameCmp
    have hSwap := Std.OrientedCmp.eq_swap (cmp := (compare : Nat → Nat → Ordering)) (a := k1) (b := k2)
    rw [hSwap]
    cases h : compare k2 k1 with
    | lt => simp
    | gt => simp
    | eq => simp [nameCmp_eq_swap p1 p2]
  | .str p1 s1, .str p2 s2 => by
    unfold nameCmp
    have hSwap := Std.OrientedCmp.eq_swap (cmp := (compare : String → String → Ordering)) (a := s1) (b := s2)
    rw [hSwap]
    cases h : compare s2 s1 with
    | lt => simp
    | gt => simp
    | eq => simp [nameCmp_eq_swap p1 p2]

private theorem nameCmp_isLE_trans :
    ∀ {a b c : Name}, (nameCmp a b).isLE → (nameCmp b c).isLE → (nameCmp a c).isLE
  | .anonymous, _, c, _, _ => by cases c <;> simp [nameCmp]
  | .num _ _, .anonymous, _, h1, _ => by simp [nameCmp] at h1
  | .str _ _, .anonymous, _, h1, _ => by simp [nameCmp] at h1
  | .num _ _, .num _ _, .anonymous, _, h2 => by simp [nameCmp] at h2
  | .num _ _, .num _ _, .str _ _, _, _ => by simp [nameCmp]
  | .num _ _, .str _ _, .anonymous, _, h2 => by simp [nameCmp] at h2
  | .num _ _, .str _ _, .num _ _, _, h2 => by simp [nameCmp] at h2
  | .num _ _, .str _ _, .str _ _, _, _ => by simp [nameCmp]
  | .str _ _, .num _ _, _, h1, _ => by simp [nameCmp] at h1
  | .str _ _, .str _ _, .anonymous, _, h2 => by simp [nameCmp] at h2
  | .str _ _, .str _ _, .num _ _, _, h2 => by simp [nameCmp] at h2
  | .num p1 k1, .num p2 k2, .num p3 k3, h1, h2 => by
    unfold nameCmp at h1 h2 ⊢
    cases hk1 : compare k1 k2 <;> cases hk2 : compare k2 k3
    · have hk3 : compare k1 k3 = .lt :=
        Std.TransCmp.lt_trans (cmp := (compare : Nat → Nat → Ordering)) hk1 hk2
      simp [hk3]
    · have hk3 : compare k1 k3 = .lt :=
        Std.TransCmp.lt_of_lt_of_eq (cmp := (compare : Nat → Nat → Ordering)) hk1 hk2
      simp [hk3]
    · simp [hk2] at h2
    · have hk3 : compare k1 k3 = .lt :=
        Std.TransCmp.lt_of_eq_of_lt (cmp := (compare : Nat → Nat → Ordering)) hk1 hk2
      simp [hk3]
    · have hk3 : compare k1 k3 = .eq :=
        Std.TransCmp.eq_trans (cmp := (compare : Nat → Nat → Ordering)) hk1 hk2
      simp only [hk1] at h1
      simp only [hk2] at h2
      simp only [hk3]
      exact nameCmp_isLE_trans h1 h2
    · simp [hk2] at h2
    · simp [hk1] at h1
    · simp [hk1] at h1
    · simp [hk1] at h1
  | .str p1 s1, .str p2 s2, .str p3 s3, h1, h2 => by
    unfold nameCmp at h1 h2 ⊢
    cases hs1 : compare s1 s2 <;> cases hs2 : compare s2 s3
    · have hs3 : compare s1 s3 = .lt :=
        Std.TransCmp.lt_trans (cmp := (compare : String → String → Ordering)) hs1 hs2
      simp [hs3]
    · have hs3 : compare s1 s3 = .lt :=
        Std.TransCmp.lt_of_lt_of_eq (cmp := (compare : String → String → Ordering)) hs1 hs2
      simp [hs3]
    · simp [hs2] at h2
    · have hs3 : compare s1 s3 = .lt :=
        Std.TransCmp.lt_of_eq_of_lt (cmp := (compare : String → String → Ordering)) hs1 hs2
      simp [hs3]
    · have hs3 : compare s1 s3 = .eq :=
        Std.TransCmp.eq_trans (cmp := (compare : String → String → Ordering)) hs1 hs2
      simp only [hs1] at h1
      simp only [hs2] at h2
      simp only [hs3]
      exact nameCmp_isLE_trans h1 h2
    · simp [hs2] at h2
    · simp [hs1] at h1
    · simp [hs1] at h1
    · simp [hs1] at h1

private theorem nameCmp_eq_of_compare : ∀ {a b : Name}, nameCmp a b = .eq → a = b
  | .anonymous, .anonymous, _ => rfl
  | .anonymous, .num _ _, h => by simp [nameCmp] at h
  | .anonymous, .str _ _, h => by simp [nameCmp] at h
  | .num _ _, .anonymous, h => by simp [nameCmp] at h
  | .str _ _, .anonymous, h => by simp [nameCmp] at h
  | .num _ _, .str _ _, h => by simp [nameCmp] at h
  | .str _ _, .num _ _, h => by simp [nameCmp] at h
  | .num p1 k1, .num p2 k2, h => by
    unfold nameCmp at h
    cases hk : compare k1 k2 with
    | lt => simp [hk] at h
    | gt => simp [hk] at h
    | eq =>
      simp only [hk] at h
      have hK : k1 = k2 := Std.LawfulEqCmp.eq_of_compare hk
      have hP : p1 = p2 := nameCmp_eq_of_compare h
      subst hK; subst hP; rfl
  | .str p1 s1, .str p2 s2, h => by
    unfold nameCmp at h
    cases hs : compare s1 s2 with
    | lt => simp [hs] at h
    | gt => simp [hs] at h
    | eq =>
      simp only [hs] at h
      have hS : s1 = s2 := Std.LawfulEqCmp.eq_of_compare hs
      have hP : p1 = p2 := nameCmp_eq_of_compare h
      subst hS; subst hP; rfl

instance instTransCmpNameCmp : Std.TransCmp nameCmp where
  eq_swap := nameCmp_eq_swap _ _
  isLE_trans := nameCmp_isLE_trans

instance instLawfulEqCmpNameCmp : Std.LawfulEqCmp nameCmp where
  eq_of_compare := nameCmp_eq_of_compare

theorem nameEq_iff_eq : ∀ (a b : Name), AcornArtifacts.nameEq a b = true ↔ a = b
  | .anonymous, .anonymous => by simp [AcornArtifacts.nameEq, AcornModuleInventory.nameEq]
  | .anonymous, .str _ _ => by simp [AcornArtifacts.nameEq, AcornModuleInventory.nameEq]
  | .anonymous, .num _ _ => by simp [AcornArtifacts.nameEq, AcornModuleInventory.nameEq]
  | .str _ _, .anonymous => by simp [AcornArtifacts.nameEq, AcornModuleInventory.nameEq]
  | .num _ _, .anonymous => by simp [AcornArtifacts.nameEq, AcornModuleInventory.nameEq]
  | .str _ _, .num _ _ => by simp [AcornArtifacts.nameEq, AcornModuleInventory.nameEq]
  | .num _ _, .str _ _ => by simp [AcornArtifacts.nameEq, AcornModuleInventory.nameEq]
  | .str p1 s1, .str p2 s2 => by
    simp only [AcornArtifacts.nameEq, AcornModuleInventory.nameEq, Bool.and_eq_true, beq_iff_eq]
    constructor
    · intro ⟨hS, hP⟩
      have hP' := (nameEq_iff_eq p1 p2).mp hP
      subst hS; subst hP'; rfl
    · intro hEq
      cases hEq
      exact ⟨rfl, (nameEq_iff_eq p1 p1).mpr rfl⟩
  | .num p1 k1, .num p2 k2 => by
    simp only [AcornArtifacts.nameEq, AcornModuleInventory.nameEq, Bool.and_eq_true, beq_iff_eq]
    constructor
    · intro ⟨hK, hP⟩
      have hP' := (nameEq_iff_eq p1 p2).mp hP
      subst hK; subst hP'; rfl
    · intro hEq
      cases hEq
      exact ⟨rfl, (nameEq_iff_eq p1 p1).mpr rfl⟩

abbrev CSimpTargetSet := Std.TreeSet Name nameCmp

def csimpEntryFromDeclName (e : ScopedEnvExtension.Entry Lean.Compiler.CSimp.Entry) : Name :=
  match e with
  | .global ce => ce.fromDeclName
  | .scoped _ ce => ce.fromDeclName

def importedCSimpTargetsGo (env : Environment) : Nat → CSimpTargetSet → CSimpTargetSet
  | 0, acc => acc
  | i + 1, acc =>
    let entries := Lean.Compiler.CSimp.ext.ext.getModuleEntries env i
    let acc' := entries.foldl (init := acc) fun s e => s.insert (csimpEntryFromDeclName e)
    importedCSimpTargetsGo env i acc'

def collectImportedCSimpTargets (env : Environment) : CSimpTargetSet :=
  importedCSimpTargetsGo env env.header.moduleData.size {}

def hasImportedCSimpEntry (env : Environment) (c : Name) : Nat → Bool
  | 0 => false
  | i + 1 =>
    (Lean.Compiler.CSimp.ext.ext.getModuleEntries env i).any (fun e =>
      AcornArtifacts.nameEq (csimpEntryFromDeclName e) c) ||
    hasImportedCSimpEntry env c i

def hasCSimpReplacementWith (importedCSimp : CSimpTargetSet) (env : Environment) (c : Name) : Bool :=
  importedCSimp.contains c ||
  ((Lean.Compiler.CSimp.ext.getState env).map.find? c).isSome

def hasCSimpReplacement (env : Environment) (c : Name) : Bool :=
  hasImportedCSimpEntry env c env.header.moduleData.size ||
  ((Lean.Compiler.CSimp.ext.getState env).map.find? c).isSome

def hasCustomCompilerLoweringWith (hasCSimp : Name → Bool) (env : Environment) (c : Name) : Bool :=
  (Lean.getExternAttrData? env c).isSome ||
  (Lean.Compiler.getImplementedBy? env c).isSome ||
  hasCSimp c

def hasCustomCompilerLowering (env : Environment) (c : Name) : Bool :=
  hasCustomCompilerLoweringWith (hasCSimpReplacement env) env c

def isForbiddenEliminatorOwnerWith (hasCSimp : Name → Bool) (env : Environment) (p : Name) : Bool :=
  isCostedTypeName p ||
  isForbiddenRuntimeBuiltinStruct p ||
  hasCustomCompilerLoweringWith hasCSimp env (.str p "casesOn") ||
  match env.find? p with
  | some (.inductInfo iv) =>
    iv.ctors.any fun ctor =>
      !isAllowedO1ExternalOp ctor && hasCustomCompilerLoweringWith hasCSimp env ctor
  | _ => false

def isForbiddenEliminatorOwner (env : Environment) (p : Name) : Bool :=
  isForbiddenEliminatorOwnerWith (hasCSimpReplacement env) env p

def isAllowedEnvExternalWith (hasCSimp : Name → Bool) (env : Environment) (c : Name) : Bool :=
  if isEnvKernelRecursionEliminator env c || isEmptyListOnlyArrayCtor c || isGetElemOpName c ||
      isCostedValName c || isCostedMkName c || isCostedInstPureName c || isCostedElimName c then
    false
  else if isAllowedO1ExternalOp c then
    true
  else if hasCustomCompilerLoweringWith hasCSimp env c then
    false
  else if isForbiddenEliminatorOwnerWith hasCSimp env (nameParent c) &&
      (Lean.isCasesOnRecursor env c || Lean.isNoConfusion env c || isEnvTagOp env c ||
        Lean.isRecOnRecursor env c ||
        match env.find? c with | some (.recInfo _) => true | _ => false) then
    false
  else if Lean.isCasesOnRecursor env c || Lean.isNoConfusion env c || isEnvTagOp env c then
    true
  else if env.isProjectionFn c then
    !isForbiddenEliminatorOwnerWith hasCSimp env (nameParent c)
  else
    match env.find? c with
    | some (.inductInfo _) => true
    | some (.ctorInfo _) => true
    | some (.thmInfo _) => true
    | some (.recInfo _) => !isEnvKernelRecursionEliminator env c
    | _ => Lean.isRecOnRecursor env c && !isEnvKernelRecursionEliminator env c

def isAllowedEnvExternal (env : Environment) (c : Name) : Bool :=
  isAllowedEnvExternalWith (hasCSimpReplacement env) env c

def checkCSimpDetectionSelfCheck (env : Environment) (importedCSimp : CSimpTargetSet) :
    Except String Unit := do
  unless (env.find? `Thunk.fn).isSome && env.isProjectionFn `Thunk.fn do
    throw "runtime resource: csimp self-check requires Init.Core Thunk.fn projection in environment"
  unless (Lean.getExternAttrData? env `Thunk.fn).isNone &&
      (Lean.Compiler.getImplementedBy? env `Thunk.fn).isNone do
    throw "runtime resource: csimp self-check expected Thunk.fn to rely solely on @[csimp]"
  let hasCSimp := hasCSimpReplacementWith importedCSimp env
  unless importedCSimp.contains `Thunk.fn &&
      hasImportedCSimpEntry env `Thunk.fn env.header.moduleData.size &&
      hasCSimp `Thunk.fn && hasCSimpReplacement env `Thunk.fn do
    throw "runtime resource: csimp self-check failed to detect imported @[csimp] target Thunk.fn"
  unless hasCustomCompilerLoweringWith hasCSimp env `Thunk.fn &&
      hasCustomCompilerLowering env `Thunk.fn &&
      !isAllowedEnvExternalWith hasCSimp env `Thunk.fn &&
      !isAllowedEnvExternal env `Thunk.fn do
    throw "runtime resource: csimp self-check failed to reject imported @[csimp] target Thunk.fn"
  unless importedCSimp.contains `Bool.and &&
      hasImportedCSimpEntry env `Bool.and env.header.moduleData.size &&
      hasCSimp `Bool.and && hasCSimpReplacement env `Bool.and do
    throw "runtime resource: csimp self-check failed to detect imported @[csimp] target Bool.and"
  unless !importedCSimp.contains `Prod.fst &&
      !hasImportedCSimpEntry env `Prod.fst env.header.moduleData.size &&
      !hasCSimp `Prod.fst && !hasCSimpReplacement env `Prod.fst do
    throw "runtime resource: csimp self-check falsely flagged non-csimp projection Prod.fst"

private theorem foldl_insert_csimp_contains (c : Name) :
    ∀ (xs : List (ScopedEnvExtension.Entry Lean.Compiler.CSimp.Entry)) (acc : CSimpTargetSet),
    (xs.foldl (fun s e => s.insert (csimpEntryFromDeclName e)) acc).contains c =
      (acc.contains c || xs.any (fun e => AcornArtifacts.nameEq (csimpEntryFromDeclName e) c))
  | [], acc => by simp
  | e :: rest, acc => by
    simp only [List.foldl_cons, List.any_cons]
    rw [foldl_insert_csimp_contains c rest (acc.insert (csimpEntryFromDeclName e))]
    rw [Std.TreeSet.contains_insert]
    have hEq : (nameCmp (csimpEntryFromDeclName e) c == .eq) =
        AcornArtifacts.nameEq (csimpEntryFromDeclName e) c := by
      apply Bool.eq_iff_iff.mpr
      simp only [beq_iff_eq, nameEq_iff_eq]
      exact ⟨Std.LawfulEqCmp.eq_of_compare, fun h => by subst h; exact Std.ReflCmp.compare_self⟩
    rw [hEq]
    cases acc.contains c <;>
      cases AcornArtifacts.nameEq (csimpEntryFromDeclName e) c <;>
      cases rest.any (fun e => AcornArtifacts.nameEq (csimpEntryFromDeclName e) c) <;>
      rfl

private theorem importedCSimpTargetsGo_contains (env : Environment) (c : Name) :
    ∀ (n : Nat) (acc : CSimpTargetSet),
    (importedCSimpTargetsGo env n acc).contains c =
      (acc.contains c || hasImportedCSimpEntry env c n)
  | 0, acc => by simp [importedCSimpTargetsGo, hasImportedCSimpEntry]
  | n + 1, acc => by
    unfold importedCSimpTargetsGo hasImportedCSimpEntry
    rw [importedCSimpTargetsGo_contains env c n]
    rw [← Array.foldl_toList]
    rw [foldl_insert_csimp_contains c]
    rw [Array.any_toList]
    exact Bool.or_assoc _ _ _

theorem collectImportedCSimpTargets_contains_eq (env : Environment) (c : Name) :
    (collectImportedCSimpTargets env).contains c =
      hasImportedCSimpEntry env c env.header.moduleData.size := by
  unfold collectImportedCSimpTargets
  rw [importedCSimpTargetsGo_contains]
  have hEmpty : ({} : CSimpTargetSet).contains c = false := Std.TreeSet.contains_emptyc
  rw [hEmpty, Bool.false_or]

theorem hasCSimpReplacementWith_collect_eq (env : Environment) (c : Name) :
    hasCSimpReplacementWith (collectImportedCSimpTargets env) env c =
      hasCSimpReplacement env c := by
  unfold hasCSimpReplacementWith hasCSimpReplacement
  rw [collectImportedCSimpTargets_contains_eq]

theorem hasCustomCompilerLoweringWith_collect_eq (env : Environment) (c : Name) :
    hasCustomCompilerLoweringWith (hasCSimpReplacementWith (collectImportedCSimpTargets env) env) env c =
      hasCustomCompilerLowering env c := by
  unfold hasCustomCompilerLowering hasCustomCompilerLoweringWith
  rw [hasCSimpReplacementWith_collect_eq]

theorem isAllowedEnvExternalWith_collect_eq (env : Environment) (c : Name) :
    isAllowedEnvExternalWith (hasCSimpReplacementWith (collectImportedCSimpTargets env) env) env c =
      isAllowedEnvExternal env c := by
  unfold isAllowedEnvExternal
  have hFun : hasCSimpReplacementWith (collectImportedCSimpTargets env) env =
      hasCSimpReplacement env := funext (hasCSimpReplacementWith_collect_eq env)
  rw [hFun]

private theorem hasImportedCSimpEntry_of_mem (env : Environment) (c : Name) :
    ∀ (n i : Nat) (e : ScopedEnvExtension.Entry Lean.Compiler.CSimp.Entry),
    i < n →
    e ∈ (Lean.Compiler.CSimp.ext.ext.getModuleEntries env i).toList →
    csimpEntryFromDeclName e = c →
    hasImportedCSimpEntry env c n = true
  | 0, _, _, hLt, _, _ => False.elim (Nat.not_lt_zero _ hLt)
  | n + 1, i, e, hLt, hMem, hFrom => by
    unfold hasImportedCSimpEntry
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hLt) with
    | inl hStrict =>
      rw [hasImportedCSimpEntry_of_mem env c n i e hStrict hMem hFrom, Bool.or_true]
    | inr hEq =>
      subst hEq
      have hAny :
          (Lean.Compiler.CSimp.ext.ext.getModuleEntries env i).any
            (fun e => AcornArtifacts.nameEq (csimpEntryFromDeclName e) c) = true := by
        rw [← Array.any_toList]
        exact List.any_eq_true.mpr ⟨e, hMem, (nameEq_iff_eq _ _).mpr hFrom⟩
      rw [hAny, Bool.true_or]

theorem hasCSimpReplacement_of_imported_entry (env : Environment) (c : Name) (i : Nat)
    (e : ScopedEnvExtension.Entry Lean.Compiler.CSimp.Entry)
    (hLt : i < env.header.moduleData.size)
    (hMem : e ∈ (Lean.Compiler.CSimp.ext.ext.getModuleEntries env i).toList)
    (hFrom : csimpEntryFromDeclName e = c) :
    hasCSimpReplacement env c = true := by
  unfold hasCSimpReplacement
  rw [hasImportedCSimpEntry_of_mem env c env.header.moduleData.size i e hLt hMem hFrom,
    Bool.true_or]

theorem isAllowedEnvExternal_rejects_extern_nonAllowlisted
    (env : Environment) (c : Name)
    (hNotO1 : isAllowedO1ExternalOp c = false)
    (hExt : (Lean.getExternAttrData? env c).isSome = true) :
    isAllowedEnvExternal env c = false := by
  unfold isAllowedEnvExternal isAllowedEnvExternalWith
  split
  · rfl
  · simp [hNotO1, hasCustomCompilerLoweringWith, hExt]

theorem isAllowedEnvExternal_rejects_implementedBy_nonAllowlisted
    (env : Environment) (c : Name)
    (hNotO1 : isAllowedO1ExternalOp c = false)
    (hImpl : (Lean.Compiler.getImplementedBy? env c).isSome = true) :
    isAllowedEnvExternal env c = false := by
  unfold isAllowedEnvExternal isAllowedEnvExternalWith
  split
  · rfl
  · simp [hNotO1, hasCustomCompilerLoweringWith, hImpl]

theorem isAllowedEnvExternal_rejects_csimp_nonAllowlisted
    (env : Environment) (c : Name)
    (hNotO1 : isAllowedO1ExternalOp c = false)
    (hCSimp : hasCSimpReplacement env c = true) :
    isAllowedEnvExternal env c = false := by
  unfold isAllowedEnvExternal isAllowedEnvExternalWith
  split
  · rfl
  · simp [hNotO1, hasCustomCompilerLoweringWith, hCSimp]

theorem isAllowedEnvExternal_rejects_imported_csimp_nonAllowlisted
    (env : Environment) (c : Name) (i : Nat)
    (e : ScopedEnvExtension.Entry Lean.Compiler.CSimp.Entry)
    (hNotO1 : isAllowedO1ExternalOp c = false)
    (hLt : i < env.header.moduleData.size)
    (hMem : e ∈ (Lean.Compiler.CSimp.ext.ext.getModuleEntries env i).toList)
    (hFrom : csimpEntryFromDeclName e = c) :
    isAllowedEnvExternal env c = false :=
  isAllowedEnvExternal_rejects_csimp_nonAllowlisted env c hNotO1
    (hasCSimpReplacement_of_imported_entry env c i e hLt hMem hFrom)

theorem isAllowedEnvExternal_rejects_forbidden_eliminator
    (env : Environment) (c : Name)
    (hNotO1 : isAllowedO1ExternalOp c = false)
    (hForbOwner : isForbiddenEliminatorOwner env (nameParent c) = true)
    (hIsElim :
      (Lean.isCasesOnRecursor env c || Lean.isNoConfusion env c || isEnvTagOp env c ||
        Lean.isRecOnRecursor env c ||
        match env.find? c with | some (.recInfo _) => true | _ => false) = true) :
    isAllowedEnvExternal env c = false := by
  unfold isAllowedEnvExternal isAllowedEnvExternalWith
  unfold isForbiddenEliminatorOwner at hForbOwner
  split
  · rfl
  · simp only [hNotO1, Bool.false_eq_true, ↓reduceIte]
    split
    · rfl
    · simp [hForbOwner, hIsElim]

theorem isAllowedEnvExternal_rejects_forbidden_projection
    (env : Environment) (c : Name)
    (hNotO1 : isAllowedO1ExternalOp c = false)
    (hForbOwner : isForbiddenEliminatorOwner env (nameParent c) = true)
    (hProj : env.isProjectionFn c = true) :
    isAllowedEnvExternal env c = false := by
  unfold isAllowedEnvExternal isAllowedEnvExternalWith
  unfold isForbiddenEliminatorOwner at hForbOwner
  split
  · rfl
  · simp only [hNotO1, hForbOwner, Bool.false_eq_true, Bool.true_and,
      Bool.not_true, ↓reduceIte]
    split
    · rfl
    · cases Lean.isCasesOnRecursor env c <;>
      cases Lean.isNoConfusion env c <;>
      cases isEnvTagOp env c <;>
      simp

def isErasedTypeTermAux (argSpec? : Name → Option DeclArgSpec) :
    Nat → Lean.Expr → Bool
  | 0, _ => false
  | fuel + 1, e =>
    match e with
    | .mdata _ inner => isErasedTypeTermAux argSpec? fuel inner
    | .sort _ => true
    | .forallE _ _ body _ => isErasedTypeTermAux argSpec? fuel body
    | other =>
      let (head, args) := appHeadAndArgs other
      match head with
      | .lam _ _ _ _ =>
        if args.isEmpty then false
        else isErasedTypeTermAux argSpec? fuel (peelMaxLams args.length head).2
      | .const c _ =>
        if AcornArtifacts.nameEq c `Eq || AcornArtifacts.nameEq c `HEq ||
            AcornArtifacts.nameEq c `And || AcornArtifacts.nameEq c `Or ||
            AcornArtifacts.nameEq c `Not || AcornArtifacts.nameEq c `Ne ||
            AcornArtifacts.nameEq c `True || AcornArtifacts.nameEq c `False ||
            AcornArtifacts.nameEq c `Exists || AcornArtifacts.nameEq c `Iff then
          true
        else
          match argSpec? c with
          | some spec => spec.retIsPropType
          | none => false
      | _ => false

def isErasedTypeTerm (argSpec? : Name → Option DeclArgSpec) (e : Lean.Expr) : Bool :=
  isErasedTypeTermAux argSpec? 16 e

def forallReturnType : Lean.Expr → Lean.Expr
  | .mdata _ inner => forallReturnType inner
  | .forallE _ _ body _ => forallReturnType body
  | other => other

def isInitGetObjTagNat (hasCSimp : Name → Bool) (env : Environment) : Bool :=
  !hasCSimp `getObjTagNat &&
  (Lean.Compiler.getImplementedBy? env `getObjTagNat).isNone &&
  match env.constants.map₁.findConstModIdxCached? `getObjTagNat with
  | some idx =>
    match env.header.moduleNames[idx]? with
    | some mod => (`Init).isPrefixOf mod
    | none => false
  | none => false

def isVerifiedCtorIdxTypeApp (ind : Name) (levelParams : List Name)
    (numArgs : Nat) (tyArg : Lean.Expr) : Bool :=
  let (head, args) := appHeadAndArgs tyArg
  match stripMData head with
  | .const c us =>
    AcornArtifacts.nameEq c ind &&
    us.length == levelParams.length &&
    (us.zip levelParams).all (fun (u, p) =>
      match u with
      | .param p' => AcornArtifacts.nameEq p' p
      | _ => false) &&
    args.length == numArgs &&
    (args.zipIdx).all (fun (a, i) =>
      match stripMData a with
      | .bvar j => j == numArgs - i
      | _ => false)
  | _ => false

def isVerifiedCompilerCtorIdxBody (ind : Name) (levelParams : List Name)
    (numArgs : Nat) (val : Lean.Expr) : Bool :=
  match peelLeadingLams (numArgs + 1) val with
  | some body =>
    match stripMData body with
    | .app (.app (.const tagFn [_]) tyArg) (.bvar 0) =>
      AcornArtifacts.nameEq tagFn `getObjTagNat &&
      isVerifiedCtorIdxTypeApp ind levelParams numArgs tyArg
    | _ => false
  | none => false

def verifiedCompilerCtorIdxImpl? (hasCSimp : Name → Bool) (env : Environment)
    (fn : Name) : Option Name :=
  if isPrivateName fn then
    none
  else
    match fn with
    | .str ind seg =>
      if seg != "ctorIdx" then
        none
      else if isCostedTypeName ind || isForbiddenEliminatorOwnerWith hasCSimp env ind then
        none
      else if (Lean.getExternAttrData? env fn).isSome || hasCSimp fn then
        none
      else
        let implName := Name.str fn "_impl"
        match Lean.Compiler.getImplementedBy? env fn with
        | some impl =>
          if !AcornArtifacts.nameEq impl implName ||
              hasCustomCompilerLoweringWith hasCSimp env implName ||
              !isInitGetObjTagNat hasCSimp env then
            none
          else
            match env.constants.map₁.findConstModIdxCached? ind,
                env.constants.map₁.findConstModIdxCached? fn,
                env.constants.map₁.findConstModIdxCached? implName with
            | some iIdx, some fIdx, some imIdx =>
              if iIdx != fIdx || fIdx != imIdx then
                none
              else
                match env.find? ind, env.find? fn, env.find? implName with
                | some (.inductInfo iv), some (.defnInfo dDef), some (.defnInfo dImpl) =>
                  let n := iv.numParams + iv.numIndices
                  if !iv.isUnsafe && iv.numCtors != 1 &&
                      dDef.safety == .safe && dDef.levelParams == iv.levelParams &&
                      dImpl.safety == .unsafe && dImpl.levelParams == dDef.levelParams &&
                      dImpl.type == dDef.type &&
                      forallLeadArity dImpl.type == n + 1 &&
                      stripMData (forallReturnType dImpl.type) == .const `Nat [] &&
                      isVerifiedCompilerCtorIdxBody ind iv.levelParams n dImpl.value then
                    some implName
                  else
                    none
                | _, _, _ => none
            | _, _, _ => none
        | none => none
    | _ => none

def hasForbiddenIntraClosureLoweringWith (hasCSimp : Name → Bool) (env : Environment)
    (fn : Name) : Bool :=
  hasCustomCompilerLoweringWith hasCSimp env fn &&
  (verifiedCompilerCtorIdxImpl? hasCSimp env fn).isNone

theorem verifiedCompilerCtorIdxImpl_rejects_other_suffix
    (hasCSimp : Name → Bool) (env : Environment) (p : Name) (seg : String)
    (hNe : seg ≠ "ctorIdx") :
    verifiedCompilerCtorIdxImpl? hasCSimp env (.str p seg) = none := by
  unfold verifiedCompilerCtorIdxImpl?
  split
  · rfl
  · simp [hNe]

theorem verifiedCompilerCtorIdxImpl_rejects_chained_lowering
    (hasCSimp : Name → Bool) (env : Environment) (fn : Name)
    (hChain : hasCustomCompilerLoweringWith hasCSimp env (.str fn "_impl") = true) :
    verifiedCompilerCtorIdxImpl? hasCSimp env fn = none := by
  unfold verifiedCompilerCtorIdxImpl?
  split
  · rfl
  · cases fn with
    | anonymous => rfl
    | num _ _ => rfl
    | str ind seg =>
      dsimp only
      split
      · rfl
      · split
        · rfl
        · split
          · rfl
          · cases Lean.Compiler.getImplementedBy? env (.str ind seg) with
            | none => rfl
            | some impl => simp [hChain]

theorem verifiedCompilerCtorIdxImpl_rejects_csimp
    (hasCSimp : Name → Bool) (env : Environment) (fn : Name)
    (hCSimp : hasCSimp fn = true) :
    verifiedCompilerCtorIdxImpl? hasCSimp env fn = none := by
  unfold verifiedCompilerCtorIdxImpl?
  split
  · rfl
  · cases fn with
    | anonymous => rfl
    | num _ _ => rfl
    | str ind seg =>
      dsimp only
      split
      · rfl
      · split
        · rfl
        · simp [hCSimp]

theorem verifiedCompilerCtorIdxImpl_rejects_extern
    (hasCSimp : Name → Bool) (env : Environment) (fn : Name)
    (hExt : (Lean.getExternAttrData? env fn).isSome = true) :
    verifiedCompilerCtorIdxImpl? hasCSimp env fn = none := by
  unfold verifiedCompilerCtorIdxImpl?
  split
  · rfl
  · cases fn with
    | anonymous => rfl
    | num _ _ => rfl
    | str ind seg =>
      dsimp only
      split
      · rfl
      · split
        · rfl
        · simp [hExt]

theorem verifiedCompilerCtorIdxImpl_rejects_non_impl_target
    (hasCSimp : Name → Bool) (env : Environment) (fn impl : Name)
    (hImpl : Lean.Compiler.getImplementedBy? env fn = some impl)
    (hNe : AcornArtifacts.nameEq impl (.str fn "_impl") = false) :
    verifiedCompilerCtorIdxImpl? hasCSimp env fn = none := by
  unfold verifiedCompilerCtorIdxImpl?
  split
  · rfl
  · cases fn with
    | anonymous => rfl
    | num _ _ => rfl
    | str ind seg =>
      dsimp only
      split
      · rfl
      · split
        · rfl
        · split
          · rfl
          · simp [hImpl, hNe]

theorem hasForbiddenIntraClosureLoweringWith_of_csimp
    (hasCSimp : Name → Bool) (env : Environment) (fn : Name)
    (hCSimp : hasCSimp fn = true) :
    hasForbiddenIntraClosureLoweringWith hasCSimp env fn = true := by
  unfold hasForbiddenIntraClosureLoweringWith
  rw [verifiedCompilerCtorIdxImpl_rejects_csimp hasCSimp env fn hCSimp]
  simp [hasCustomCompilerLoweringWith, hCSimp]

theorem hasForbiddenIntraClosureLoweringWith_of_extern
    (hasCSimp : Name → Bool) (env : Environment) (fn : Name)
    (hExt : (Lean.getExternAttrData? env fn).isSome = true) :
    hasForbiddenIntraClosureLoweringWith hasCSimp env fn = true := by
  unfold hasForbiddenIntraClosureLoweringWith
  rw [verifiedCompilerCtorIdxImpl_rejects_extern hasCSimp env fn hExt]
  simp [hasCustomCompilerLoweringWith, hExt]

theorem hasForbiddenIntraClosureLoweringWith_of_non_ctorIdx_impl
    (hasCSimp : Name → Bool) (env : Environment) (p : Name) (seg : String)
    (hNe : seg ≠ "ctorIdx")
    (hImpl : (Lean.Compiler.getImplementedBy? env (.str p seg)).isSome = true) :
    hasForbiddenIntraClosureLoweringWith hasCSimp env (.str p seg) = true := by
  unfold hasForbiddenIntraClosureLoweringWith
  rw [verifiedCompilerCtorIdxImpl_rejects_other_suffix hasCSimp env p seg hNe]
  simp [hasCustomCompilerLoweringWith, hImpl]

def resolveArgRole (typeReturnsCostedFn : Lean.Expr → Bool)
    (roles : List ArgRole) (args : List Lean.Expr) (idx : Nat) : ArgRole :=
  match roles[idx]? with
  | some .erased => .erased
  | some .costed => .costed
  | some (.polyParams js) =>
    if js.any fun j =>
        match args[j]? with
        | some t => typeReturnsCostedFn t
        | none => false then
      .costed
    else
      .value
  | some .value => .value
  | none => .value

def typeUsesBVarAux (lookupTypeDef? : Name → List Level → Option Lean.Expr)
    (fuel : Nat) (visited : List Name) (idx : Nat) (e : Lean.Expr)
    (lookupInductInfo? : Name → List Level → Option InductLookup := fun _ _ => none)
    (lookupCtorArity? : Name → Option (Nat × Nat) := fun _ => none) : Bool :=
  match fuel with
  | 0 => false
  | fuel + 1 =>
    match stripMData e with
    | .bvar i => i == idx
    | .forallE _ _ body _ =>
      typeUsesBVarAux lookupTypeDef? fuel visited (idx + 1) body lookupInductInfo? lookupCtorArity?
    | .lam _ _ body _ =>
      typeUsesBVarAux lookupTypeDef? fuel visited (idx + 1) body lookupInductInfo? lookupCtorArity?
    | .letE _ _ val body _ =>
      typeUsesBVarAux lookupTypeDef? fuel visited idx (substBVarsAt 1 [val] true 0 body)
        lookupInductInfo? lookupCtorArity?
    | core =>
      let (head, args) := appHeadAndArgs core
      match head with
      | .const c us =>
        if isKnownNonCostedPropOrBoolHead c || isKnownSmallScalarTypeName c then false
        else if AcornArtifacts.nameEq c `Subtype || AcornArtifacts.nameEq c `Vector then
          match args with
          | a :: _ =>
            typeUsesBVarAux lookupTypeDef? fuel visited idx a lookupInductInfo? lookupCtorArity?
          | [] => false
        else if AcornArtifacts.nameEq c `ite || AcornArtifacts.nameEq c `dite then
          let tHit := match args[3]? with
            | some t =>
              typeUsesBVarAux lookupTypeDef? fuel visited idx t lookupInductInfo? lookupCtorArity?
            | none => false
          tHit || match args[4]? with
            | some f =>
              typeUsesBVarAux lookupTypeDef? fuel visited idx f lookupInductInfo? lookupCtorArity?
            | none => false
        else if AcornArtifacts.nameEq c `cond then
          let tHit := match args[2]? with
            | some t =>
              typeUsesBVarAux lookupTypeDef? fuel visited idx t lookupInductInfo? lookupCtorArity?
            | none => false
          tHit || match args[3]? with
            | some f =>
              typeUsesBVarAux lookupTypeDef? fuel visited idx f lookupInductInfo? lookupCtorArity?
            | none => false
        else if AcornArtifacts.nameEq c `PSigma.casesOn ||
            AcornArtifacts.nameEq c `Sigma.casesOn ||
            AcornArtifacts.nameEq c `Prod.casesOn ||
            AcornArtifacts.nameEq c `PProd.casesOn then
          match args[4]? with
          | some branch =>
            typeUsesBVarAux lookupTypeDef? fuel visited idx branch lookupInductInfo?
              lookupCtorArity?
          | none => false
        else
          match lookupTypeDef? c us with
          | some body =>
            let (k, inner) := peelMaxLams args.length body
            let inst := if k == 0 then inner else substBVarsAt k (args.take k) true 0 inner
            let reduced := (args.drop k).foldl Lean.Expr.app inst
            typeUsesBVarAux lookupTypeDef? fuel visited idx reduced lookupInductInfo?
              lookupCtorArity?
          | none =>
            match lookupInductInfo? c us with
            | some .propHead => false
            | some (.induct isProp _ numParams _ ctorFields) =>
              if isProp || visited.any (AcornArtifacts.nameEq · c) then false
              else
                let paramArgs := args.take numParams
                let visited' := c :: visited
                ctorFields.any fun fields =>
                  (fields.zipIdx).any fun (fTy, j) =>
                    let instTy :=
                      if numParams == 0 || paramArgs.isEmpty then fTy
                      else substBVarsAt numParams paramArgs false j fTy
                    typeUsesBVarAux lookupTypeDef? fuel visited' (idx + j) instTy
                      lookupInductInfo? lookupCtorArity?
            | some .nonInduct => false
            | none =>
              args.any (fun a =>
                typeUsesBVarAux lookupTypeDef? fuel visited idx a lookupInductInfo?
                  lookupCtorArity?)
      | .lam _ _ _ _ =>
        if args.isEmpty then false
        else
          let (k, inner) := peelMaxLams args.length head
          let inst := substBVarsAt k (args.take k) true 0 inner
          let reduced := (args.drop k).foldl Lean.Expr.app inst
          typeUsesBVarAux lookupTypeDef? fuel visited idx reduced lookupInductInfo? lookupCtorArity?
      | .letE _ _ val body _ =>
        let inst := substBVarsAt 1 [val] true 0 body
        typeUsesBVarAux lookupTypeDef? fuel visited idx (args.foldl Lean.Expr.app inst)
          lookupInductInfo? lookupCtorArity?
      | .proj structName projIdx s =>
        match reduceProjFieldAux lookupTypeDef? lookupCtorArity? fuel structName projIdx s
            args with
        | some fieldExpr =>
          typeUsesBVarAux lookupTypeDef? fuel visited idx fieldExpr lookupInductInfo?
            lookupCtorArity?
        | none => false
      | .bvar i =>
        i == idx || args.any (fun a =>
          typeUsesBVarAux lookupTypeDef? fuel visited idx a lookupInductInfo? lookupCtorArity?)
      | _ => false

def lookupFVarIdx? (typeFormerFVars : List (FVarId × Nat)) (fid : FVarId) : Option Nat :=
  match typeFormerFVars with
  | [] => none
  | (id, idx) :: rest =>
    if AcornArtifacts.nameEq id.name fid.name then some idx
    else lookupFVarIdx? rest fid

def collectTypeParamIdxsAux
    (lookupTypeDef? : Name → List Level → Option Lean.Expr)
    (lookupInductInfo? : Name → List Level → Option InductLookup)
    (lookupCtorArity? : Name → Option (Nat × Nat))
    (lookupCasesOnInfo? : Name → Option (Nat × Nat))
    (typeFormerFVars : List (FVarId × Nat)) :
    Nat → List Name → Lean.Expr → List Nat → List Nat
  | 0, _, _, acc => acc
  | fuel + 1, visited, e, acc =>
    match stripMData e with
    | .fvar fid =>
      match lookupFVarIdx? typeFormerFVars fid with
      | some idx => if acc.contains idx then acc else idx :: acc
      | none => acc
    | .forallE _ _ body _ =>
      collectTypeParamIdxsAux lookupTypeDef? lookupInductInfo? lookupCtorArity?
        lookupCasesOnInfo? typeFormerFVars fuel visited body acc
    | .lam _ _ body _ =>
      collectTypeParamIdxsAux lookupTypeDef? lookupInductInfo? lookupCtorArity?
        lookupCasesOnInfo? typeFormerFVars fuel visited body acc
    | .letE _ _ val body _ =>
      collectTypeParamIdxsAux lookupTypeDef? lookupInductInfo? lookupCtorArity?
        lookupCasesOnInfo? typeFormerFVars fuel visited
        (substBVarsAt 1 [val] true 0 body) acc
    | core =>
      let (head, args) := appHeadAndArgs core
      match head with
      | .fvar fid =>
        match lookupFVarIdx? typeFormerFVars fid with
        | some idx =>
          let acc1 := if acc.contains idx then acc else idx :: acc
          args.foldl (fun a arg =>
            collectTypeParamIdxsAux lookupTypeDef? lookupInductInfo? lookupCtorArity?
              lookupCasesOnInfo? typeFormerFVars fuel visited arg a) acc1
        | none => acc
      | .const c us =>
        if isKnownNonCostedPropOrBoolHead c || isKnownSmallScalarTypeName c then acc
        else if AcornArtifacts.nameEq c `Subtype || AcornArtifacts.nameEq c `Vector then
          match args with
          | a :: _ =>
            collectTypeParamIdxsAux lookupTypeDef? lookupInductInfo? lookupCtorArity?
              lookupCasesOnInfo? typeFormerFVars fuel visited a acc
          | [] => acc
        else if AcornArtifacts.nameEq c `ite || AcornArtifacts.nameEq c `dite then
          let acc1 := match args[3]? with
            | some t =>
              collectTypeParamIdxsAux lookupTypeDef? lookupInductInfo? lookupCtorArity?
                lookupCasesOnInfo? typeFormerFVars fuel visited t acc
            | none => acc
          match args[4]? with
          | some f =>
            collectTypeParamIdxsAux lookupTypeDef? lookupInductInfo? lookupCtorArity?
              lookupCasesOnInfo? typeFormerFVars fuel visited f acc1
          | none => acc1
        else if AcornArtifacts.nameEq c `cond then
          let acc1 := match args[2]? with
            | some t =>
              collectTypeParamIdxsAux lookupTypeDef? lookupInductInfo? lookupCtorArity?
                lookupCasesOnInfo? typeFormerFVars fuel visited t acc
            | none => acc
          match args[3]? with
          | some f =>
            collectTypeParamIdxsAux lookupTypeDef? lookupInductInfo? lookupCtorArity?
              lookupCasesOnInfo? typeFormerFVars fuel visited f acc1
          | none => acc1
        else
          match lookupCasesOnInfo? c with
          | some (minorStart, numMinors) =>
            ((args.drop minorStart).take numMinors).foldl (fun a br =>
              collectTypeParamIdxsAux lookupTypeDef? lookupInductInfo? lookupCtorArity?
                lookupCasesOnInfo? typeFormerFVars fuel visited br a) acc
          | none =>
            match lookupTypeDef? c us with
            | some body =>
              let (k, inner) := peelMaxLams args.length body
              let inst := if k == 0 then inner else substBVarsAt k (args.take k) true 0 inner
              let reduced := (args.drop k).foldl Lean.Expr.app inst
              collectTypeParamIdxsAux lookupTypeDef? lookupInductInfo? lookupCtorArity?
                lookupCasesOnInfo? typeFormerFVars fuel visited reduced acc
            | none =>
              match lookupInductInfo? c us with
              | some .propHead => acc
              | some (.induct isProp _ numParams _ ctorFields) =>
                if isProp || visited.any (AcornArtifacts.nameEq · c) then acc
                else
                  let paramArgs := args.take numParams
                  let visited' := c :: visited
                  ctorFields.foldl (fun accF fields =>
                    (fields.zipIdx).foldl (fun a (fTy, j) =>
                      let instTy :=
                        if numParams == 0 || paramArgs.isEmpty then fTy
                        else substBVarsAt numParams paramArgs false j fTy
                      collectTypeParamIdxsAux lookupTypeDef? lookupInductInfo? lookupCtorArity?
                        lookupCasesOnInfo? typeFormerFVars fuel visited' instTy a) accF) acc
              | some .nonInduct => acc
              | none => acc
      | .lam _ _ _ _ =>
        if args.isEmpty then acc
        else
          let (k, inner) := peelMaxLams args.length head
          let inst := substBVarsAt k (args.take k) true 0 inner
          let reduced := (args.drop k).foldl Lean.Expr.app inst
          collectTypeParamIdxsAux lookupTypeDef? lookupInductInfo? lookupCtorArity?
            lookupCasesOnInfo? typeFormerFVars fuel visited reduced acc
      | .letE _ _ val body _ =>
        let inst := substBVarsAt 1 [val] true 0 body
        collectTypeParamIdxsAux lookupTypeDef? lookupInductInfo? lookupCtorArity?
          lookupCasesOnInfo? typeFormerFVars fuel visited (args.foldl Lean.Expr.app inst) acc
      | .proj structName idx s =>
        match reduceProjFieldAux lookupTypeDef? lookupCtorArity? fuel structName idx s
            args with
        | some fieldExpr =>
          collectTypeParamIdxsAux lookupTypeDef? lookupInductInfo? lookupCtorArity?
            lookupCasesOnInfo? typeFormerFVars fuel visited fieldExpr acc
        | none => acc
      | _ => acc

def isNonPropSortExprAux (lookupTypeDef? : Name → List Level → Option Lean.Expr) :
    Nat → Lean.Expr → Bool
  | 0, _ => false
  | fuel + 1, e =>
    let core := stripMData (forallReturnType e)
    match core with
    | .sort l => !levelIsZero l
    | .lam _ _ body _ => isNonPropSortExprAux lookupTypeDef? fuel body
    | .letE _ _ val body _ =>
      isNonPropSortExprAux lookupTypeDef? fuel (substBVarsAt 1 [val] true 0 body)
    | _ =>
      let (head, args) := appHeadAndArgs core
      match head with
      | .lam _ _ _ _ =>
        if args.isEmpty then false
        else
          let (k, inner) := peelMaxLams args.length head
          let inst := substBVarsAt k (args.take k) true 0 inner
          let reduced := (args.drop k).foldl Lean.Expr.app inst
          isNonPropSortExprAux lookupTypeDef? fuel reduced
      | .const c us =>
        match lookupTypeDef? c us with
        | some body =>
          let (k, inner) := peelMaxLams args.length body
          let inst := if k == 0 then inner else substBVarsAt k (args.take k) true 0 inner
          let reduced := (args.drop k).foldl Lean.Expr.app inst
          isNonPropSortExprAux lookupTypeDef? fuel reduced
        | none => false
      | _ => false

inductive ExistLocal where
  | param (hasNonPropSort : Bool)
  | bound (hasNonPropSort : Bool) (val : Lean.Expr) (env : List ExistLocal)

def existVarsOfLocalEnv (env : List ExistLocal) : List Nat :=
  (env.zipIdx).foldl (fun acc (entry, idx) =>
    let hasSort := match entry with
      | .param b => b
      | .bound b _ _ => b
    if hasSort then idx :: acc else acc) []

def witnessTypeMayReturnCostedAux (lookupTypeDef? : Name → List Level → Option Lean.Expr)
    (lookupInductInfo? : Name → List Level → Option InductLookup)
    (fuel : Nat) (existVars : List Nat) (e : Lean.Expr)
    (lookupCtorArity? : Name → Option (Nat × Nat) := fun _ => none) : Bool :=
  match fuel with
  | 0 => true
  | fuel + 1 =>
    match stripMData e with
    | .sort l => !levelIsZero l
    | .forallE _ dom body _ =>
      let domHasSort := exprHasAnyBVar existVars dom ||
        exprMentionsNonPropSortAux lookupTypeDef? lookupInductInfo? 32 [] dom lookupCtorArity?
      let shifted := if existVars.isEmpty then [] else existVars.map (· + 1)
      let exist' := if domHasSort then 0 :: shifted else shifted
      witnessTypeMayReturnCostedAux lookupTypeDef? lookupInductInfo? fuel exist' body
        lookupCtorArity?
    | .lam _ dom body _ =>
      let domHasSort := exprHasAnyBVar existVars dom ||
        exprMentionsNonPropSortAux lookupTypeDef? lookupInductInfo? 32 [] dom lookupCtorArity?
      let shifted := if existVars.isEmpty then [] else existVars.map (· + 1)
      let exist' := if domHasSort then 0 :: shifted else shifted
      witnessTypeMayReturnCostedAux lookupTypeDef? lookupInductInfo? fuel exist' body
        lookupCtorArity?
    | .letE _ _ val body _ =>
      witnessTypeMayReturnCostedAux lookupTypeDef? lookupInductInfo? fuel existVars
        (substBVarsAt 1 [val] true 0 body) lookupCtorArity?
    | core =>
      let (head, args) := appHeadAndArgs core
      match head with
      | .const c us =>
        if isCostedTypeName c then true
        else if isKnownNonCostedPropOrBoolHead c || isKnownSmallScalarTypeName c then false
        else
          match lookupTypeDef? c us with
          | some body =>
            let (k, inner) := peelMaxLams args.length body
            let inst := if k == 0 then inner else substBVarsAt k (args.take k) true 0 inner
            let reduced := (args.drop k).foldl Lean.Expr.app inst
            witnessTypeMayReturnCostedAux lookupTypeDef? lookupInductInfo? fuel
              existVars reduced lookupCtorArity?
          | none =>
            match lookupInductInfo? c us with
            | some .propHead => false
            | some (.induct _ _ _ _ _) =>
              typeReturnsCostedAux lookupTypeDef? lookupInductInfo? true true 32 2048 [] existVars
                core lookupCtorArity?
            | _ => true
      | .lam _ _ _ _ =>
        if args.isEmpty then true
        else
          let (k, inner) := peelMaxLams args.length head
          let inst := substBVarsAt k (args.take k) true 0 inner
          let reduced := (args.drop k).foldl Lean.Expr.app inst
          witnessTypeMayReturnCostedAux lookupTypeDef? lookupInductInfo? fuel existVars
            reduced lookupCtorArity?
      | .letE _ _ val body _ =>
        let inst := substBVarsAt 1 [val] true 0 body
        witnessTypeMayReturnCostedAux lookupTypeDef? lookupInductInfo? fuel existVars
          (args.foldl Lean.Expr.app inst) lookupCtorArity?
      | _ => true

def existentialBodyMayPackCostedAux (lookupTypeDef? : Name → List Level → Option Lean.Expr)
    (lookupInductInfo? : Name → List Level → Option InductLookup)
    (lookupCtorInfo? : Name → List Level → Option (Nat × Nat × List Lean.Expr))
    (lookupCasesOnInfo? : Name → Option (Nat × Nat))
    (lookupOpHelper? : Name → List Level → Option Lean.Expr) :
    Nat → List Name → List ExistLocal → Lean.Expr → Bool
  | 0, _, _, _ => true
  | fuel + 1, visited, localEnv, e =>
    let lookupCtorArity? (n : Name) : Option (Nat × Nat) :=
      (lookupCtorInfo? n []).map fun (np, nf, _) => (np, nf)
    match stripMData e with
    | .lam _ dom body _ =>
      let existVars := existVarsOfLocalEnv localEnv
      let domHasSort := exprHasAnyBVar existVars dom ||
        exprMentionsNonPropSortAux lookupTypeDef? lookupInductInfo? 32 [] dom lookupCtorArity?
      existentialBodyMayPackCostedAux lookupTypeDef? lookupInductInfo? lookupCtorInfo?
        lookupCasesOnInfo? lookupOpHelper? fuel visited (.param domHasSort :: localEnv) body
    | .letE _ ty val body _ =>
      let existVars := existVarsOfLocalEnv localEnv
      let tyHasSort := exprHasAnyBVar existVars ty ||
        exprMentionsNonPropSortAux lookupTypeDef? lookupInductInfo? 32 [] ty lookupCtorArity?
      existentialBodyMayPackCostedAux lookupTypeDef? lookupInductInfo? lookupCtorInfo?
        lookupCasesOnInfo? lookupOpHelper? fuel visited
        (.bound tyHasSort val localEnv :: localEnv) body
    | .bvar idx =>
      match localEnv.drop idx with
      | .bound _ boundVal boundEnv :: _ =>
        existentialBodyMayPackCostedAux lookupTypeDef? lookupInductInfo? lookupCtorInfo?
          lookupCasesOnInfo? lookupOpHelper? fuel visited boundEnv boundVal
      | _ => true
    | core =>
      let (head, args) := appHeadAndArgs core
      match head with
      | .const c us =>
        match lookupCtorInfo? c us with
        | some (numParams, numFields, fieldTys) =>
          if args.length != numParams + numFields || fieldTys.length != numFields then
            true
          else
            let paramArgs := args.take numParams
            let fieldArgs := args.drop numParams
            let existVars := existVarsOfLocalEnv localEnv
            (fieldTys.zipIdx).any fun (fTy, j) =>
              match fieldArgs[j]? with
              | none => true
              | some fArg =>
                let envArgs := paramArgs ++ fieldArgs.take j
                let instTy :=
                  if envArgs.isEmpty then fTy
                  else substBVarsAt envArgs.length envArgs false 0 fTy
                if isNonPropSortExprAux lookupTypeDef? 16 instTy then
                  witnessTypeMayReturnCostedAux lookupTypeDef? lookupInductInfo? 32
                    existVars fArg lookupCtorArity?
                else if typeReturnsCostedAux lookupTypeDef? lookupInductInfo? true false 32 2048
                    [] existVars instTy lookupCtorArity? then
                  true
                else if typeReturnsCostedAux lookupTypeDef? lookupInductInfo? true true 32 2048
                    [] existVars instTy lookupCtorArity? then
                  existentialBodyMayPackCostedAux lookupTypeDef? lookupInductInfo? lookupCtorInfo?
                    lookupCasesOnInfo? lookupOpHelper? fuel visited localEnv fArg
                else if exprMentionsNonPropSortAux lookupTypeDef? lookupInductInfo? 32 [] instTy
                    lookupCtorArity? then
                  true
                else
                  false
        | none =>
          if AcornArtifacts.nameEq c `ite || AcornArtifacts.nameEq c `dite then
            match args with
            | [_, _, _, tBranch, fBranch] =>
              existentialBodyMayPackCostedAux lookupTypeDef? lookupInductInfo? lookupCtorInfo?
                lookupCasesOnInfo? lookupOpHelper? fuel visited localEnv tBranch ||
              existentialBodyMayPackCostedAux lookupTypeDef? lookupInductInfo? lookupCtorInfo?
                lookupCasesOnInfo? lookupOpHelper? fuel visited localEnv fBranch
            | _ => true
          else if AcornArtifacts.nameEq c `cond then
            match args with
            | [_, _, tBranch, fBranch] =>
              existentialBodyMayPackCostedAux lookupTypeDef? lookupInductInfo? lookupCtorInfo?
                lookupCasesOnInfo? lookupOpHelper? fuel visited localEnv tBranch ||
              existentialBodyMayPackCostedAux lookupTypeDef? lookupInductInfo? lookupCtorInfo?
                lookupCasesOnInfo? lookupOpHelper? fuel visited localEnv fBranch
            | _ => true
          else
            match lookupCasesOnInfo? c with
            | some (minorStart, numMinors) =>
              if args.length != minorStart + numMinors then
                true
              else
                ((args.drop minorStart).take numMinors).any fun branch =>
                  existentialBodyMayPackCostedAux lookupTypeDef? lookupInductInfo? lookupCtorInfo?
                    lookupCasesOnInfo? lookupOpHelper? fuel visited localEnv branch
            | none =>
              if visited.any (AcornArtifacts.nameEq · c) then
                true
              else
                match lookupOpHelper? c us with
                | some body =>
                  let (k, inner) := peelMaxLams args.length body
                  let inst := if k == 0 then inner else substBVarsAt k (args.take k) true 0 inner
                  let reduced := (args.drop k).foldl Lean.Expr.app inst
                  let nextEnv := if args.isEmpty then [] else localEnv
                  existentialBodyMayPackCostedAux lookupTypeDef? lookupInductInfo? lookupCtorInfo?
                    lookupCasesOnInfo? lookupOpHelper? fuel (c :: visited) nextEnv reduced
                | none => true
      | _ => true

def existentialBodyMayPackCosted (lookupTypeDef? : Name → List Level → Option Lean.Expr)
    (lookupInductInfo? : Name → List Level → Option InductLookup)
    (lookupCtorInfo? : Name → List Level → Option (Nat × Nat × List Lean.Expr))
    (lookupCasesOnInfo? : Name → Option (Nat × Nat))
    (lookupOpHelper? : Name → List Level → Option Lean.Expr) (val : Lean.Expr) : Bool :=
  existentialBodyMayPackCostedAux lookupTypeDef? lookupInductInfo? lookupCtorInfo?
    lookupCasesOnInfo? lookupOpHelper? 64 [] [] val

def rolesFromFnTypeAux (lookupTypeDef? : Name → List Level → Option Lean.Expr)
    (typeReturnsCostedFn : Lean.Expr → Bool)
    (argSpec? : Name → Option DeclArgSpec)
    (n depth : Nat) (tfDepths : List Nat) (ty : Lean.Expr)
    (lookupInductInfo? : Name → List Level → Option InductLookup := fun _ _ => none)
    (lookupCtorArity? : Name → Option (Nat × Nat) := fun _ => none) : List ArgRole :=
  match n with
  | 0 => []
  | n + 1 =>
    match stripMData ty with
    | .forallE _ dom body _ =>
      let isEr := isErasedTypeTerm argSpec? dom
      let tfDepths' :=
        if isEr && isNonPropSortExprAux lookupTypeDef? 16 dom then depth :: tfDepths
        else tfDepths
      let role :=
        if isEr then ArgRole.erased
        else if typeReturnsCostedFn dom then ArgRole.costed
        else
          let polyIdxs := tfDepths.filter fun d =>
            typeUsesBVarAux lookupTypeDef? 16 [] (depth - 1 - d) dom lookupInductInfo?
              lookupCtorArity?
          if polyIdxs.isEmpty then ArgRole.value else ArgRole.polyParams polyIdxs
      role :: rolesFromFnTypeAux lookupTypeDef? typeReturnsCostedFn argSpec? n (depth + 1)
        tfDepths' body lookupInductInfo? lookupCtorArity?
    | core =>
      match (appHeadAndArgs core).1 with
      | .const c us =>
        match lookupTypeDef? c us with
        | some unfolded =>
          rolesFromFnTypeAux lookupTypeDef? typeReturnsCostedFn argSpec? n depth tfDepths unfolded
            lookupInductInfo? lookupCtorArity?
        | none => []
      | _ => []

def rolesFromFnType (lookupTypeDef? : Name → List Level → Option Lean.Expr)
    (typeReturnsCostedFn : Lean.Expr → Bool)
    (argSpec? : Name → Option DeclArgSpec) (arity : Nat) (ty : Lean.Expr)
    (lookupInductInfo? : Name → List Level → Option InductLookup := fun _ _ => none)
    (lookupCtorArity? : Name → Option (Nat × Nat) := fun _ => none) : List ArgRole :=
  rolesFromFnTypeAux lookupTypeDef? typeReturnsCostedFn argSpec? arity 0 [] ty lookupInductInfo?
    lookupCtorArity?

def checkCostedOpValueAux (lookupTypeDef? lookupOpHelper? : Name → List Level → Option Lean.Expr)
    (argSpec? : Name → Option DeclArgSpec) (isRecElim isAllowedExternal : Name → Bool)
    (isNonRecRecApp : Name → List Lean.Expr → Bool) (declName : Name) :
    Nat → Nat → List Name → List LocalBinding → Bool → Bool → Bool →
    OpCheckState → Lean.Expr → Except String (OpCheckState × Bool)
  | _, 0, _, _, _, _, _, _, _ =>
    throw (formatName declName ++ ": CostedWith.op value inspection depth exceeded")
  | unfoldDepth, walkFuel + 1, activeDefs, localEnv, allowGetElemHead, allowEmptyToArrayHead,
      allowNonRecRecHead, st, e =>
    match e with
    | .fvar _ | .mvar _ | .sort _ | .lit _ | .forallE _ _ _ _ =>
      .ok (st, false)
    | .bvar idx =>
      match localEnv.drop idx with
      | .bound id _ boundVal boundEnv :: _ =>
        if st.checkedLets.any (· == id) then
          .ok (st, false)
        else
          let st1 := { st with checkedLets := id :: st.checkedLets }
          checkCostedOpValueAux lookupTypeDef? lookupOpHelper? argSpec? isRecElim isAllowedExternal
            isNonRecRecApp declName unfoldDepth walkFuel activeDefs boundEnv
            false false false st1 boundVal
      | _ => .ok (st, false)
    | .mdata _ inner =>
      checkCostedOpValueAux lookupTypeDef? lookupOpHelper? argSpec? isRecElim isAllowedExternal
        isNonRecRecApp declName unfoldDepth walkFuel activeDefs localEnv allowGetElemHead
        allowEmptyToArrayHead allowNonRecRecHead st inner
    | .proj c _ s => do
      if isCostedTypeName c then
        throw (formatName declName ++
          ": forbidden CostedWith/Costed projection inside CostedWith value/condition")
      if isForbiddenRuntimeBuiltinStruct c then
        throw (formatName declName ++
          ": forbidden builtin runtime-type projection " ++ formatName c ++
          " inside CostedWith value/condition")
      checkCostedOpValueAux lookupTypeDef? lookupOpHelper? argSpec? isRecElim isAllowedExternal
        isNonRecRecApp declName unfoldDepth walkFuel activeDefs localEnv false false false st s
    | .lam _ ty body _ =>
      checkCostedOpValueAux lookupTypeDef? lookupOpHelper? argSpec? isRecElim isAllowedExternal
        isNonRecRecApp declName unfoldDepth walkFuel activeDefs (.param ty :: localEnv)
        false false false st body
    | .letE _ ty val body _ => do
      let id := st.nextLetId
      let st0 := { st with nextLetId := id + 1 }
      let (st1, cyc1) ←
        if isErasedTypeTerm argSpec? ty then
          pure (st0, false)
        else
          checkCostedOpValueAux lookupTypeDef? lookupOpHelper? argSpec? isRecElim isAllowedExternal
            isNonRecRecApp declName unfoldDepth walkFuel activeDefs localEnv
            false false false st0 val
      let st2 := { st1 with checkedLets := id :: st1.checkedLets }
      let (st3, cyc2) ← checkCostedOpValueAux lookupTypeDef? lookupOpHelper? argSpec?
        isRecElim isAllowedExternal isNonRecRecApp declName unfoldDepth walkFuel activeDefs
        (.bound id ty val localEnv :: localEnv) false false false st2 body
      return (st3, cyc1 || cyc2)
    | .const c us => do
      if isCostedValName c || isCostedElimName c then
        throw (formatName declName ++
          ": forbidden CostedWith/Costed escape " ++ formatName c ++
          " inside CostedWith value/condition")
      if isRecElim c && !allowNonRecRecHead && !isLegacyV2CostedRatcheted declName c then
        throw (formatName declName ++ ": forbidden kernel recursion eliminator " ++
          formatName c ++ " inside CostedWith value/condition")
      if isForbiddenCostedOpLinearName c && !isLegacyV2CostedRatcheted declName c then
        throw (formatName declName ++ ": forbidden linear collection/scan primitive " ++
          formatName c ++ " inside CostedWith.op/Costed.op")
      if isEmptyListOnlyArrayCtor c && !allowEmptyToArrayHead &&
          !isLegacyV2CostedRatcheted declName c then
        throw (formatName declName ++ ": forbidden non-empty or bare " ++
          formatName c ++ " inside CostedWith value/condition")
      if isGetElemOpName c && !allowGetElemHead then
        throw (formatName declName ++ ": forbidden bare or non-allowlisted " ++
          formatName c ++ " inside CostedWith.op/Costed.op")
      if let some spec := argSpec? c then
        if spec.retIsProp then
          return (st, false)
      if activeDefs.any (AcornArtifacts.nameEq · c) then
        throw (formatName declName ++
          ": forbidden unreviewed recursive helper " ++ formatName c ++
          " inside CostedWith value/condition")
      if st.checkedDefs.any (fun (n, d) => AcornArtifacts.nameEq n c && unfoldDepth ≤ d) then
        return (st, false)
      if isLegacyV2CostedRatcheted declName c then
        return ({ st with ratchetedOps := c :: st.ratchetedOps }, false)
      match lookupOpHelper? c us with
      | none =>
        if allowGetElemHead && isGetElemOpName c then
          return (st, false)
        else if allowEmptyToArrayHead && isEmptyListOnlyArrayCtor c then
          return (st, false)
        else if allowNonRecRecHead && isRecElim c then
          return (st, false)
        else if isAllowedExternal c then
          return (st, false)
        else
          throw (formatName declName ++ ": forbidden non-allowlisted external constant " ++
            formatName c ++ " inside CostedWith value/condition")
      | some body =>
        if unfoldDepth == 0 then
          throw (formatName declName ++
            ": CostedWith helper unfold depth exceeded at " ++ formatName c)
        let savedLets := st.checkedLets
        let (st1, bodyCyc) ← checkCostedOpValueAux lookupTypeDef? lookupOpHelper? argSpec?
          isRecElim isAllowedExternal isNonRecRecApp declName (unfoldDepth - 1) walkFuel
          (c :: activeDefs) [] false false false
          { st with checkedLets := [], visitedHelpers := c :: st.visitedHelpers } body
        let checkedDefs' :=
          if bodyCyc then st1.checkedDefs
          else (c, unfoldDepth) :: st1.checkedDefs
        let stOut : OpCheckState :=
          { checkedDefs := checkedDefs', checkedLets := savedLets, nextLetId := st1.nextLetId,
            visitedHelpers := st1.visitedHelpers, ratchetedOps := st1.ratchetedOps }
        return (stOut, bodyCyc)
    | .app fn arg => do
      match stripMData fn with
      | .lam _ ty body _ =>
        let (st1, cyc1) ←
          if isErasedTypeTerm argSpec? ty then
            pure (st, false)
          else
            checkCostedOpValueAux lookupTypeDef? lookupOpHelper? argSpec? isRecElim
              isAllowedExternal isNonRecRecApp declName unfoldDepth walkFuel activeDefs localEnv
              false false false st arg
        let (st2, cyc2) ← checkCostedOpValueAux lookupTypeDef? lookupOpHelper? argSpec?
          isRecElim isAllowedExternal isNonRecRecApp declName unfoldDepth walkFuel activeDefs
          (.param ty :: localEnv) false false false st1 body
        return (st2, cyc1 || cyc2)
      | _ =>
        let (head, args) := appHeadAndArgs (.app fn arg)
        let fnAllowNonRecRec :=
          allowNonRecRecHead ||
          match head with
          | .const c _ => isRecElim c && isNonRecRecApp c args
          | _ => false
        let (skipApp, skipArg) := match head with
          | .const c _ =>
            if isForbiddenCostedOpLinearName c || isEmptyListOnlyArrayCtor c ||
                (isRecElim c && !fnAllowNonRecRec) then
              (false, false)
            else
              match argSpec? c with
              | some spec =>
                if spec.retIsProp then (true, true)
                else
                  let isEr := match spec.paramRoles[args.length - 1]? with
                    | some .erased => true
                    | _ => false
                  (false, isEr)
              | none => (false, false)
          | _ => (false, false)
        if skipApp then
          return (st, false)
        let fnAllowEmptyToArray ←
          if allowEmptyToArrayHead then
            pure true
          else
            match head with
            | .const c _ =>
              if isEmptyListOnlyArrayCtor c then
                match args with
                | [_, listArg] =>
                  if isEmptyListExpr listArg || isLegacyV2CostedRatcheted declName c then
                    pure true
                  else
                    throw (formatName declName ++ ": forbidden " ++ formatName c ++
                      " on non-empty list inside CostedWith")
                | _ =>
                  if isLegacyV2CostedRatcheted declName c then pure true
                  else
                    throw (formatName declName ++ ": forbidden bare or partial " ++
                      formatName c ++ " inside CostedWith")
              else pure false
            | _ => pure false
        let fnAllowGetElem ←
          if allowGetElemHead then
            pure true
          else
            match head with
            | .const c _ =>
              if isGetElemOpName c then
                match args with
                | coll :: _ =>
                  if containerIsSafeGetElem lookupTypeDef? coll then
                    pure true
                  else
                    throw (formatName declName ++ ": forbidden " ++ formatName c ++
                      " on List or non-allowlisted container inside CostedWith.op/Costed.op")
                | [] =>
                  throw (formatName declName ++ ": forbidden bare " ++ formatName c ++
                    " inside CostedWith.op/Costed.op")
              else pure false
            | _ => pure false
        let (st1, cyc1) ← checkCostedOpValueAux lookupTypeDef? lookupOpHelper? argSpec?
          isRecElim isAllowedExternal isNonRecRecApp declName unfoldDepth walkFuel activeDefs
          localEnv fnAllowGetElem fnAllowEmptyToArray fnAllowNonRecRec st fn
        if skipArg then
          return (st1, cyc1)
        let (st2, cyc2) ← checkCostedOpValueAux lookupTypeDef? lookupOpHelper? argSpec?
          isRecElim isAllowedExternal isNonRecRecApp declName unfoldDepth walkFuel activeDefs
          localEnv false false false st1 arg
        return (st2, cyc1 || cyc2)

def checkCostedOpValueAtDepth (lookupTypeDef? lookupOpHelper? : Name → Option Lean.Expr)
    (propArgMask? : Name → Option (Bool × List Bool))
    (unfoldDepth : Nat) (declName : Name) (e : Lean.Expr) : Except String Unit := do
  let _ ← checkCostedOpValueAux (fun n _ => lookupTypeDef? n) (fun n _ => lookupOpHelper? n)
    (argSpecFromPropMask propArgMask?) isKernelRecursionEliminator isAllowedSyntheticExternal
    (fun _ _ => false) declName unfoldDepth 512 [] [] false false false { nextLetId := 0 } e
  return ()

def checkCostedOpValueAudit (lookupTypeDef? lookupOpHelper? : Name → List Level → Option Lean.Expr)
    (argSpec? : Name → Option DeclArgSpec) (isRecElim isAllowedExternal : Name → Bool)
    (isNonRecRecApp : Name → List Lean.Expr → Bool)
    (declName : Name) (localEnv : List LocalBinding) (nextLetId : Nat)
    (e : Lean.Expr) (acc : CostedExprAudit) : Except String CostedExprAudit := do
  let (stOut, _) ← checkCostedOpValueAux lookupTypeDef? lookupOpHelper? argSpec? isRecElim
    isAllowedExternal isNonRecRecApp declName 16 4096 [] localEnv false false false
    { nextLetId := nextLetId } e
  return mergeOpAudit acc stOut.visitedHelpers stOut.ratchetedOps

def checkCostedOpValue (lookupTypeDef? lookupOpHelper? : Name → List Level → Option Lean.Expr)
    (argSpec? : Name → Option DeclArgSpec) (isRecElim isAllowedExternal : Name → Bool)
    (isNonRecRecApp : Name → List Lean.Expr → Bool)
    (declName : Name) (localEnv : List LocalBinding) (nextLetId : Nat)
    (e : Lean.Expr) : Except String Unit := do
  let _ ← checkCostedOpValueAudit lookupTypeDef? lookupOpHelper? argSpec? isRecElim
    isAllowedExternal isNonRecRecApp declName localEnv nextLetId e {}
  return ()

def isAllowedCostedCombinatorSeg (s : String) : Bool :=
  match s with
  | "pure" | "op" | "charge" | "bind" | "ite" | "dite" | "attach" |
    "foldl" | "foldlArray" | "map" | "replicate" | "findIdx?" |
    "filter" | "filterMap" | "flatMap" | "mapVector" | "mapFinIdx" |
    "ofFn" | "toList" | "arrayToList" | "drop" | "finRange" | "length" |
    "mem" | "vectorEq" | "range" | "zipIdx" | "append" | "prepend" |
    "reverse" | "sum" => true
  | _ => false

def isCostedLibraryHead (c : Name) : Bool :=
  if AcornArtifacts.nameEq c `Bind.bind || AcornArtifacts.nameEq c `Pure.pure ||
      AcornArtifacts.nameEq c `Pure.mk || AcornArtifacts.nameEq c `Functor.map ||
      AcornArtifacts.nameEq c `Functor.mapConst || AcornArtifacts.nameEq c `Seq.seq ||
      AcornArtifacts.nameEq c `SeqLeft.seqLeft || AcornArtifacts.nameEq c `SeqRight.seqRight then
    true
  else
    match c with
    | .str (.str (.str .anonymous "Acorn") "CostedWith") s =>
      isAllowedCostedCombinatorSeg s || s == "mapSite" || s == "instBind"
    | .str (.str (.str .anonymous "Acorn") "Costed") s =>
      isAllowedCostedCombinatorSeg s
    | _ => false

def isDirectCostedInstPureApp (e : Lean.Expr) : Bool :=
  match appHeadAndArgs (stripMData e) with
  | (.const c _, [_]) => isCostedInstPureName c
  | _ => false

structure HeadBetaResult where
  expr : Lean.Expr
  env : List LocalBinding
  remainingArgs : List (Lean.Expr × List LocalBinding)
  typeExprs : List (Lean.Expr × List LocalBinding)
  valExprs : List (Lean.Expr × Lean.Expr × List LocalBinding)
  nextLetId : Nat

def isHeadReducible : Lean.Expr → Bool
  | .lam _ _ _ _ | .letE _ _ _ _ _ | .bvar _ => true
  | _ => false

def reduceHeadAppAux (declName : Name) :
    Nat → Lean.Expr → List LocalBinding →
    List (Lean.Expr × List LocalBinding) → List (Lean.Expr × List LocalBinding) →
    List (Lean.Expr × Lean.Expr × List LocalBinding) →
    Nat → Bool → Bool → Except String (Option HeadBetaResult)
  | 0, _, _, _, _, _, _, _, _ =>
    throw (formatName declName ++ ": CostedWith head beta-reduction depth exceeded")
  | fuel + 1, e, env, pendingArgs, typeExprs, valExprs, nextId, reduced, fromBVar =>
    let core := stripMData e
    let (head, args) := appHeadAndArgs core
    if !args.isEmpty && isHeadReducible head then
      let pairedArgs := args.map (·, env)
      reduceHeadAppAux declName fuel head env (pairedArgs ++ pendingArgs) typeExprs
        valExprs nextId reduced fromBVar
    else
      match core with
      | .letE _ ty val body _ =>
        let typeExprs' := if fromBVar then typeExprs else (ty, env) :: typeExprs
        let valExprs' := if fromBVar then valExprs else (val, ty, env) :: valExprs
        reduceHeadAppAux declName fuel body (.bound nextId ty val env :: env) pendingArgs
          typeExprs' valExprs' (nextId + 1) true fromBVar
      | .bvar idx =>
        match env.drop idx with
        | .bound _ _ boundVal boundEnv :: _ =>
          reduceHeadAppAux declName fuel boundVal boundEnv pendingArgs typeExprs valExprs
            nextId true true
        | _ =>
          if reduced then
            .ok (some {
              expr := core, env := env, remainingArgs := pendingArgs,
              typeExprs := typeExprs, valExprs := valExprs, nextLetId := nextId
            })
          else .ok none
      | .lam _ ty body _ =>
        match pendingArgs with
        | (argExpr, argEnv) :: restArgs =>
          let typeExprs' := if fromBVar then typeExprs else (ty, env) :: typeExprs
          let valExprs' := (argExpr, ty, argEnv) :: valExprs
          reduceHeadAppAux declName fuel body (.bound nextId ty argExpr argEnv :: env) restArgs
            typeExprs' valExprs' (nextId + 1) true false
        | [] =>
          if reduced then
            .ok (some {
              expr := core, env := env, remainingArgs := [],
              typeExprs := typeExprs, valExprs := valExprs, nextLetId := nextId
            })
          else .ok none
      | _ =>
        if reduced then
          .ok (some {
            expr := core, env := env, remainingArgs := pendingArgs,
            typeExprs := typeExprs, valExprs := valExprs, nextLetId := nextId
          })
        else .ok none

def isCostedCombinatorCallName (c : Name) : Bool :=
  match c with
  | .str (.str (.str .anonymous "Acorn") "CostedWith") s =>
    (isAllowedCostedCombinatorSeg s || s == "mapSite") &&
      s != "pure" && s != "op" && s != "charge" && s != "bind" && s != "ite" && s != "dite"
  | .str (.str (.str .anonymous "Acorn") "Costed") s =>
    isAllowedCostedCombinatorSeg s &&
      s != "pure" && s != "op" && s != "charge" && s != "bind" && s != "ite" && s != "dite"
  | _ => false

def isBranchDispatchHead (c : Name) : Bool :=
  isCostedBranchName c || AcornArtifacts.nameEq c `ite || AcornArtifacts.nameEq c `dite ||
    AcornArtifacts.nameEq c `cond || lastSegOf c == "casesOn"

def recordCostedHeadAudit (acc : CostedExprAudit) (declName c : Name)
    (rawArgs : List Lean.Expr) (functorSafeFn : Lean.Expr → Bool)
    (isOpHelper retCosted : Bool) : CostedExprAudit :=
  let acc0 :=
    if isLegacyV2CostedRatcheted declName c then
      { acc with ratchetedOps := c :: acc.ratchetedOps }
    else acc
  let cnt := acc0.counts
  let cnt' :=
    if isCostedOpName c then { cnt with opSites := cnt.opSites + 1 }
    else if isCostedChargeName c then { cnt with chargeSites := cnt.chargeSites + 1 }
    else if isCostedPureName c then { cnt with pureSites := cnt.pureSites + 1 }
    else if AcornArtifacts.nameEq c `Pure.pure then
      match rawArgs with
      | f :: _ => if !(functorSafeFn f) then { cnt with pureSites := cnt.pureSites + 1 } else cnt
      | [] => cnt
    else if isBranchDispatchHead c then { cnt with branchSites := cnt.branchSites + 1 }
    else if isCostedCombinatorCallName c then
      { cnt with combinatorCalls := cnt.combinatorCalls + 1 }
    else if isOpHelper && retCosted then
      { cnt with costedHelperCalls := cnt.costedHelperCalls + 1 }
    else cnt
  { acc0 with counts := cnt' }

def checkCostedExprAuditAux (lookupTypeDef? : Name → List Level → Option Lean.Expr)
    (lookupInductInfo? : Name → List Level → Option InductLookup)
    (lookupCtorArity? : Name → Option (Nat × Nat))
    (typeReturnsCostedFn functorSafeFn : Lean.Expr → Bool)
    (lookupOpHelper? : Name → List Level → Option Lean.Expr)
    (argSpec? : Name → Option DeclArgSpec) (isRecElim isAllowedExternal : Name → Bool)
    (isNonRecRecApp : Name → List Lean.Expr → Bool)
    (recMotiveIdxs? : Name → Option (List Nat))
    (bucket : ExecPackageBucket) (declName : Name) :
    Nat → Bool → Bool → Bool → Bool → Bool → Bool →
    List LocalBinding → Nat → CostedExprAudit → Lean.Expr → Except String CostedExprAudit
  | 0, _, _, _, _, _, _, _, _, _, _ =>
    throw (formatName declName ++ ": CostedWith expression audit depth exceeded")
  | exprFuel + 1, inCostedDecl, inCostedPos, allowBarePureHead, allowDirectInstPure,
      allowPureInstSpine, allowCostedOpHead, localEnv, nextLetId, acc, e =>
    match e with
    | .bvar _ | .fvar _ | .mvar _ | .sort _ | .lit _ => .ok acc
    | .mdata _ inner =>
      checkCostedExprAuditAux lookupTypeDef? lookupInductInfo? lookupCtorArity? typeReturnsCostedFn functorSafeFn lookupOpHelper? argSpec?
        isRecElim isAllowedExternal isNonRecRecApp recMotiveIdxs? bucket declName exprFuel
        inCostedDecl inCostedPos allowBarePureHead allowDirectInstPure allowPureInstSpine
        allowCostedOpHead localEnv nextLetId acc inner
    | .proj c _ s => do
      if inCostedDecl && isCostedTypeName c then
        throw (formatName declName ++
          ": forbidden CostedWith/Costed projection inside CostedWith declaration")
      if inCostedDecl && isForbiddenRuntimeBuiltinStruct c then
        throw (formatName declName ++
          ": forbidden builtin runtime-type projection " ++ formatName c ++
          " inside CostedWith declaration")
      checkCostedExprAuditAux lookupTypeDef? lookupInductInfo? lookupCtorArity? typeReturnsCostedFn functorSafeFn lookupOpHelper? argSpec?
        isRecElim isAllowedExternal isNonRecRecApp recMotiveIdxs? bucket declName exprFuel
        inCostedDecl inCostedPos false false false false localEnv nextLetId acc s
    | .lam _ ty body _ => do
      let acc1 ← checkCostedExprAuditAux lookupTypeDef? lookupInductInfo? lookupCtorArity? typeReturnsCostedFn functorSafeFn lookupOpHelper? argSpec?
        isRecElim isAllowedExternal isNonRecRecApp recMotiveIdxs? bucket declName exprFuel false
        false false false false false localEnv nextLetId acc ty
      checkCostedExprAuditAux lookupTypeDef? lookupInductInfo? lookupCtorArity? typeReturnsCostedFn functorSafeFn lookupOpHelper? argSpec?
        isRecElim isAllowedExternal isNonRecRecApp recMotiveIdxs? bucket declName exprFuel
        inCostedDecl inCostedPos false false false false (.param ty :: localEnv) nextLetId acc1 body
    | .forallE _ ty body _ => do
      let acc1 ← checkCostedExprAuditAux lookupTypeDef? lookupInductInfo? lookupCtorArity? typeReturnsCostedFn functorSafeFn lookupOpHelper? argSpec?
        isRecElim isAllowedExternal isNonRecRecApp recMotiveIdxs? bucket declName exprFuel false
        false false false false false localEnv nextLetId acc ty
      checkCostedExprAuditAux lookupTypeDef? lookupInductInfo? lookupCtorArity? typeReturnsCostedFn functorSafeFn lookupOpHelper? argSpec?
        isRecElim isAllowedExternal isNonRecRecApp recMotiveIdxs? bucket declName exprFuel false
        false false false false false (.param ty :: localEnv) nextLetId acc1 body
    | .letE _ ty val body _ => do
      let acc1 ← checkCostedExprAuditAux lookupTypeDef? lookupInductInfo? lookupCtorArity? typeReturnsCostedFn functorSafeFn lookupOpHelper? argSpec?
        isRecElim isAllowedExternal isNonRecRecApp recMotiveIdxs? bucket declName exprFuel false
        false false false false false localEnv nextLetId acc ty
      let valMentionsCosted :=
        if inCostedDecl then typeReturnsCostedFn ty else false
      let acc2 ←
        if inCostedDecl && !valMentionsCosted && !isErasedTypeTerm argSpec? ty then
          checkCostedOpValueAudit lookupTypeDef? lookupOpHelper? argSpec? isRecElim
            isAllowedExternal isNonRecRecApp declName localEnv nextLetId val acc1
        else pure acc1
      let acc3 ← checkCostedExprAuditAux lookupTypeDef? lookupInductInfo? lookupCtorArity? typeReturnsCostedFn functorSafeFn lookupOpHelper? argSpec?
        isRecElim isAllowedExternal isNonRecRecApp recMotiveIdxs? bucket declName exprFuel
        inCostedDecl (inCostedDecl && valMentionsCosted) false false false false localEnv nextLetId
        acc2 val
      checkCostedExprAuditAux lookupTypeDef? lookupInductInfo? lookupCtorArity? typeReturnsCostedFn functorSafeFn lookupOpHelper? argSpec?
        isRecElim isAllowedExternal isNonRecRecApp recMotiveIdxs? bucket declName exprFuel
        inCostedDecl inCostedPos false false false false
        (.bound nextLetId ty val localEnv :: localEnv) (nextLetId + 1) acc3 body
    | .const c us => do
      if isCostedMkName c then
        throw (formatName declName ++
          ": forbidden direct CostedWith.mk/Costed.mk constructor reference")
      if inCostedDecl && (isCostedValName c || isCostedElimName c) then
        throw (formatName declName ++
          ": forbidden CostedWith/Costed escape " ++ formatName c ++
          " inside CostedWith declaration")
      if AcornArtifacts.nameEq c `Pure.mk && !allowBarePureHead then
        throw (formatName declName ++
          ": forbidden bare Pure.mk reference outside allowlisted functor")
      if isCostedInstPureName c then
        if bucket == .candidateExec || !allowDirectInstPure then
          throw (formatName declName ++ ": forbidden Acorn.CostedWith.instPure escape")
      if bucket == .candidateExec then
        if isCostedPureName c then
          throw (formatName declName ++
            ": forbidden CostedWith.pure/Costed.pure in candidate module")
        if AcornArtifacts.nameEq c `Pure.pure && !allowBarePureHead then
          throw (formatName declName ++ ": forbidden bare Pure.pure in candidate module")
      if (isCostedOpName c || isCostedChargeName c || isCostedBranchName c) &&
          !allowCostedOpHead then
        throw (formatName declName ++
          ": forbidden bare or partially applied " ++ formatName c ++ " reference")
      if isCostedPureName c && !allowCostedOpHead then
        throw (formatName declName ++
          ": forbidden bare or partially applied " ++ formatName c ++ " reference")
      let atConstTop := !allowBarePureHead && !allowDirectInstPure &&
        !allowPureInstSpine && !allowCostedOpHead
      if inCostedDecl && inCostedPos && atConstTop then
        if isForbiddenCostedOpLinearName c && !isLegacyV2CostedRatcheted declName c then
          throw (formatName declName ++ ": forbidden linear collection/scan primitive " ++
            formatName c ++ " in CostedWith position")
        if isRecElim c && !isLegacyV2CostedRatcheted declName c then
          throw (formatName declName ++ ": forbidden bare recursion eliminator " ++
            formatName c ++ " in CostedWith position")
        match lookupOpHelper? c us with
        | some _ =>
          let retCosted := match argSpec? c <|> fallbackArgSpec c with
            | some spec => spec.retReturnsCosted
            | none => false
          if retCosted then
            return recordCostedHeadAudit acc declName c [] functorSafeFn true true
          else
            checkCostedOpValueAudit lookupTypeDef? lookupOpHelper? argSpec? isRecElim
              isAllowedExternal isNonRecRecApp declName localEnv nextLetId (.const c us) acc
        | none =>
          let isKnownConst :=
            isCostedLibraryHead c ||
            isAllowedExternal c ||
            isLegacyV2CostedRatcheted declName c
          unless isKnownConst do
            throw (formatName declName ++ ": forbidden non-allowlisted external constant " ++
              formatName c ++ " in CostedWith position")
          return recordCostedHeadAudit acc declName c [] functorSafeFn false false
      else
        return acc
    | .app fn arg => do
      let atAppTop := !allowBarePureHead && !allowDirectInstPure &&
        !allowPureInstSpine && !allowCostedOpHead
      let betaRes? ←
        if !atAppTop then
          pure none
        else
          reduceHeadAppAux declName 32 (.app fn arg) localEnv [] [] [] nextLetId false false
      let mut acc := acc
      let appInfo? : Option (Lean.Expr × List LocalBinding ×
          List (Lean.Expr × List LocalBinding) × Nat) ←
        match betaRes? with
        | some res =>
          for (vE, vTy, vEnv) in res.valExprs do
            if isErasedTypeTerm argSpec? vTy then
              pure ()
            else if inCostedDecl && typeReturnsCostedFn vTy then
              acc ← checkCostedExprAuditAux lookupTypeDef? lookupInductInfo? lookupCtorArity? typeReturnsCostedFn functorSafeFn lookupOpHelper?
                argSpec? isRecElim isAllowedExternal isNonRecRecApp recMotiveIdxs? bucket declName
                exprFuel inCostedDecl inCostedDecl false false false false vEnv res.nextLetId acc vE
            else
              if inCostedDecl then
                acc ← checkCostedOpValueAudit lookupTypeDef? lookupOpHelper? argSpec? isRecElim
                  isAllowedExternal isNonRecRecApp declName vEnv res.nextLetId vE acc
              acc ← checkCostedExprAuditAux lookupTypeDef? lookupInductInfo? lookupCtorArity? typeReturnsCostedFn functorSafeFn lookupOpHelper?
                argSpec? isRecElim isAllowedExternal isNonRecRecApp recMotiveIdxs? bucket declName
                exprFuel inCostedDecl false false false false false vEnv res.nextLetId acc vE
          for (te, teEnv) in res.typeExprs do
            acc ← checkCostedExprAuditAux lookupTypeDef? lookupInductInfo? lookupCtorArity? typeReturnsCostedFn functorSafeFn lookupOpHelper?
              argSpec? isRecElim isAllowedExternal isNonRecRecApp recMotiveIdxs? bucket declName
              exprFuel false false false false false false teEnv res.nextLetId acc te
          let (rHead, rArgs) := appHeadAndArgs (stripMData res.expr)
          let combinedArgs := (rArgs.map (·, res.env)) ++ res.remainingArgs
          if inCostedDecl && inCostedPos then
            if combinedArgs.isEmpty then
              return (← checkCostedExprAuditAux lookupTypeDef? lookupInductInfo? lookupCtorArity? typeReturnsCostedFn functorSafeFn lookupOpHelper?
                argSpec? isRecElim isAllowedExternal isNonRecRecApp recMotiveIdxs? bucket declName
                exprFuel inCostedDecl inCostedPos false false false false res.env res.nextLetId
                acc res.expr)
            else
              pure (some (rHead, res.env, combinedArgs, res.nextLetId))
          else
            for (ra, raEnv) in res.remainingArgs do
              acc ← checkCostedExprAuditAux lookupTypeDef? lookupInductInfo? lookupCtorArity? typeReturnsCostedFn functorSafeFn lookupOpHelper?
                argSpec? isRecElim isAllowedExternal isNonRecRecApp recMotiveIdxs? bucket declName
                exprFuel inCostedDecl false false false false false raEnv res.nextLetId acc ra
            match rHead with
            | .const c _ =>
              match costedCombinatorSpec? c with
              | some (arity, idxs) =>
                if combinedArgs.length == arity then
                  acc := recordCostedHeadAudit acc declName c (combinedArgs.map Prod.fst)
                    functorSafeFn false false
                  for idx in idxs do
                    if let some (valE, valEnv) := combinedArgs[idx]? then
                      acc ← checkCostedOpValueAudit lookupTypeDef? lookupOpHelper? argSpec?
                        isRecElim isAllowedExternal isNonRecRecApp declName valEnv res.nextLetId
                        valE acc
                else
                  throw (formatName declName ++
                    ": forbidden partially applied " ++ formatName c ++ " reference")
              | none =>
                if AcornArtifacts.nameEq c `Acorn.CostedWith.pure then
                  if bucket == .candidateExec then
                    throw (formatName declName ++
                      ": forbidden CostedWith.pure/Costed.pure in candidate module")
                  if combinedArgs.length == 3 then
                    acc := recordCostedHeadAudit acc declName c (combinedArgs.map Prod.fst)
                      functorSafeFn false false
                    if let some (valE, valEnv) := combinedArgs[2]? then
                      acc ← checkCostedOpValueAudit lookupTypeDef? lookupOpHelper? argSpec?
                        isRecElim isAllowedExternal isNonRecRecApp declName valEnv res.nextLetId
                        valE acc
                  else
                    throw (formatName declName ++
                      ": forbidden partially applied CostedWith.pure reference")
                else if AcornArtifacts.nameEq c `Acorn.Costed.pure then
                  if bucket == .candidateExec then
                    throw (formatName declName ++
                      ": forbidden CostedWith.pure/Costed.pure in candidate module")
                  if combinedArgs.length == 2 then
                    acc := recordCostedHeadAudit acc declName c (combinedArgs.map Prod.fst)
                      functorSafeFn false false
                    if let some (valE, valEnv) := combinedArgs[1]? then
                      acc ← checkCostedOpValueAudit lookupTypeDef? lookupOpHelper? argSpec?
                        isRecElim isAllowedExternal isNonRecRecApp declName valEnv res.nextLetId
                        valE acc
                  else
                    throw (formatName declName ++
                      ": forbidden partially applied Costed.pure reference")
                else if AcornArtifacts.nameEq c `Pure.pure then
                  match combinedArgs with
                  | (fE, _) :: _ =>
                    if !(functorSafeFn fE) then
                      if bucket == .candidateExec then
                        throw (formatName declName ++
                          ": forbidden Pure.pure on CostedWith or non-allowlisted functor")
                      if combinedArgs.length == 4 then
                        acc := recordCostedHeadAudit acc declName c (combinedArgs.map Prod.fst)
                          functorSafeFn false false
                        if let some (instE, instEnv) := combinedArgs[1]? then
                          unless isDirectCostedInstPureApp instE do
                            acc ← checkCostedOpValueAudit lookupTypeDef? lookupOpHelper? argSpec?
                              isRecElim isAllowedExternal isNonRecRecApp declName instEnv
                              res.nextLetId instE acc
                        if let some (valE, valEnv) := combinedArgs[3]? then
                          acc ← checkCostedOpValueAudit lookupTypeDef? lookupOpHelper? argSpec?
                            isRecElim isAllowedExternal isNonRecRecApp declName valEnv
                            res.nextLetId valE acc
                      else
                        throw (formatName declName ++
                          ": forbidden partially applied Pure.pure on non-allowlisted functor")
                  | [] => pure ()
            | _ => pure ()
            let allowHeadInRes :=
              !res.remainingArgs.isEmpty &&
              (match rHead with
                | .const c _ =>
                  (costedCombinatorSpec? c).isSome || isCostedPureName c
                | _ => false)
            return (← checkCostedExprAuditAux lookupTypeDef? lookupInductInfo? lookupCtorArity? typeReturnsCostedFn functorSafeFn lookupOpHelper?
              argSpec? isRecElim isAllowedExternal isNonRecRecApp recMotiveIdxs? bucket declName
              exprFuel inCostedDecl false false false false allowHeadInRes res.env res.nextLetId
              acc res.expr)
        | none =>
          if inCostedDecl && inCostedPos && atAppTop then
            let (head, args) := appHeadAndArgs (.app fn arg)
            pure (some (head, localEnv, args.map (·, localEnv), nextLetId))
          else
            pure none
      match appInfo? with
      | some (rHead, headEnv, pairedArgs, curNextLetId) =>
        let rawArgs := pairedArgs.map Prod.fst
        match rHead with
        | .const c us =>
          if isCostedMkName c then
            throw (formatName declName ++
              ": forbidden direct CostedWith.mk/Costed.mk constructor reference")
          if isCostedValName c || isCostedElimName c then
            throw (formatName declName ++
              ": forbidden CostedWith/Costed escape " ++ formatName c ++
              " inside CostedWith declaration")
          if isCostedInstPureName c then
            throw (formatName declName ++ ": forbidden Acorn.CostedWith.instPure escape")
          if isForbiddenCostedOpLinearName c && !isLegacyV2CostedRatcheted declName c then
            throw (formatName declName ++ ": forbidden linear collection/scan primitive " ++
              formatName c ++ " in CostedWith position")
          match lookupOpHelper? c us with
          | some _ =>
            let retCosted := match argSpec? c <|> fallbackArgSpec c with
              | some spec => spec.retReturnsCosted
              | none => false
            acc := recordCostedHeadAudit acc declName c rawArgs functorSafeFn true retCosted
            unless retCosted do
              acc ← checkCostedOpValueAudit lookupTypeDef? lookupOpHelper? argSpec? isRecElim
                isAllowedExternal isNonRecRecApp declName headEnv curNextLetId (.const c us) acc
          | none =>
            let isCostedRecElim :=
              isRecElim c &&
              (isNonRecRecApp c rawArgs ||
                match recMotiveIdxs? c with
                | some idxs =>
                  !idxs.isEmpty &&
                  idxs.all fun mIdx =>
                    match rawArgs[mIdx]? with
                    | some m => motiveDirectlyReturnsCosted lookupTypeDef? m
                    | none => false
                | none => false)
            let isKnownCostedPosHead :=
              isCostedLibraryHead c ||
              isAllowedExternal c ||
              isCostedRecElim ||
              (isGetElemOpName c &&
                match rawArgs with
                | coll :: _ => containerIsSafeGetElem lookupTypeDef? coll
                | [] => false) ||
              isLegacyV2CostedRatcheted declName c
            unless isKnownCostedPosHead do
              throw (formatName declName ++ ": forbidden non-allowlisted external constant " ++
                formatName c ++ " in CostedWith position")
            acc := recordCostedHeadAudit acc declName c rawArgs functorSafeFn false false
          if AcornArtifacts.nameEq c `Pure.mk then
            match rawArgs with
            | f :: _ =>
              unless functorSafeFn f do
                throw (formatName declName ++
                  ": forbidden Pure.mk targeting CostedWith or non-allowlisted functor")
            | [] => throw (formatName declName ++ ": forbidden bare Pure.mk")
          else if AcornArtifacts.nameEq c `Pure.pure then
            match rawArgs with
            | f :: _ =>
              if !(functorSafeFn f) then
                if bucket == .candidateExec then
                  throw (formatName declName ++
                    ": forbidden Pure.pure on CostedWith or non-allowlisted functor")
                if pairedArgs.length == 4 then
                  if let some (valE, valEnv) := pairedArgs[3]? then
                    acc ← checkCostedOpValueAudit lookupTypeDef? lookupOpHelper? argSpec? isRecElim
                      isAllowedExternal isNonRecRecApp declName valEnv curNextLetId valE acc
                else
                  throw (formatName declName ++
                    ": forbidden partially applied Pure.pure on non-allowlisted functor")
            | [] =>
              if bucket == .candidateExec then
                throw (formatName declName ++ ": forbidden bare Pure.pure in candidate module")
          else
            match costedCombinatorSpec? c with
            | some (arity, idxs) =>
              if pairedArgs.length == arity then
                for idx in idxs do
                  if let some (valE, valEnv) := pairedArgs[idx]? then
                    acc ← checkCostedOpValueAudit lookupTypeDef? lookupOpHelper? argSpec? isRecElim
                      isAllowedExternal isNonRecRecApp declName valEnv curNextLetId valE acc
              else
                throw (formatName declName ++
                  ": forbidden partially applied " ++ formatName c ++ " reference")
            | none =>
              if AcornArtifacts.nameEq c `Acorn.CostedWith.pure then
                if bucket == .candidateExec then
                  throw (formatName declName ++
                    ": forbidden CostedWith.pure/Costed.pure in candidate module")
                if pairedArgs.length == 3 then
                  if let some (valE, valEnv) := pairedArgs[2]? then
                    acc ← checkCostedOpValueAudit lookupTypeDef? lookupOpHelper? argSpec? isRecElim
                      isAllowedExternal isNonRecRecApp declName valEnv curNextLetId valE acc
                else
                  throw (formatName declName ++
                    ": forbidden partially applied CostedWith.pure reference")
              else if AcornArtifacts.nameEq c `Acorn.Costed.pure then
                if bucket == .candidateExec then
                  throw (formatName declName ++
                    ": forbidden CostedWith.pure/Costed.pure in candidate module")
                if pairedArgs.length == 2 then
                  if let some (valE, valEnv) := pairedArgs[1]? then
                    acc ← checkCostedOpValueAudit lookupTypeDef? lookupOpHelper? argSpec? isRecElim
                      isAllowedExternal isNonRecRecApp declName valEnv curNextLetId valE acc
                else
                  throw (formatName declName ++
                    ": forbidden partially applied Costed.pure reference")
          if AcornArtifacts.nameEq c `Pure.pure then
            let safeF := match rawArgs with
              | f :: _ => functorSafeFn f
              | [] => false
            for ((argE, argEnv), idx) in pairedArgs.zipIdx do
              if idx == 0 || idx == 2 then
                pure ()
              else if idx == 1 then
                let allowInst := !safeF && bucket != .candidateExec && pairedArgs.length == 4
                let directInst := allowInst && isDirectCostedInstPureApp argE
                if !directInst then
                  acc ← checkCostedOpValueAudit lookupTypeDef? lookupOpHelper? argSpec? isRecElim
                    isAllowedExternal isNonRecRecApp declName argEnv curNextLetId argE acc
                acc ← checkCostedExprAuditAux lookupTypeDef? lookupInductInfo? lookupCtorArity? typeReturnsCostedFn functorSafeFn lookupOpHelper?
                  argSpec? isRecElim isAllowedExternal isNonRecRecApp recMotiveIdxs? bucket
                  declName exprFuel inCostedDecl false false directInst false false argEnv
                  curNextLetId acc argE
              else if idx == 3 && safeF then
                let valIsCosted := match rawArgs[2]? with
                  | some aTy => typeReturnsCostedFn aTy
                  | none => false
                if valIsCosted then
                  acc ← checkCostedExprAuditAux lookupTypeDef? lookupInductInfo? lookupCtorArity? typeReturnsCostedFn functorSafeFn
                    lookupOpHelper? argSpec? isRecElim isAllowedExternal isNonRecRecApp
                    recMotiveIdxs? bucket declName exprFuel inCostedDecl true false false false
                    false argEnv curNextLetId acc argE
                else
                  acc ← checkCostedOpValueAudit lookupTypeDef? lookupOpHelper? argSpec? isRecElim
                    isAllowedExternal isNonRecRecApp declName argEnv curNextLetId argE acc
                  acc ← checkCostedExprAuditAux lookupTypeDef? lookupInductInfo? lookupCtorArity? typeReturnsCostedFn functorSafeFn
                    lookupOpHelper? argSpec? isRecElim isAllowedExternal isNonRecRecApp
                    recMotiveIdxs? bucket declName exprFuel inCostedDecl false false false false
                    false argEnv curNextLetId acc argE
              else
                if idx != 3 then
                  acc ← checkCostedOpValueAudit lookupTypeDef? lookupOpHelper? argSpec? isRecElim
                    isAllowedExternal isNonRecRecApp declName argEnv curNextLetId argE acc
                acc ← checkCostedExprAuditAux lookupTypeDef? lookupInductInfo? lookupCtorArity? typeReturnsCostedFn functorSafeFn lookupOpHelper?
                  argSpec? isRecElim isAllowedExternal isNonRecRecApp recMotiveIdxs? bucket
                  declName exprFuel inCostedDecl false false false false false argEnv curNextLetId
                  acc argE
          else
            let roles := match argSpec? c <|> fallbackArgSpec c with
              | some spec => spec.paramRoles
              | none => []
            for ((argE, argEnv), idx) in pairedArgs.zipIdx do
              match resolveArgRole typeReturnsCostedFn roles rawArgs idx with
              | .erased => pure ()
              | .costed =>
                acc ← checkCostedExprAuditAux lookupTypeDef? lookupInductInfo? lookupCtorArity? typeReturnsCostedFn functorSafeFn lookupOpHelper?
                  argSpec? isRecElim isAllowedExternal isNonRecRecApp recMotiveIdxs? bucket
                  declName exprFuel inCostedDecl true false false false false argEnv curNextLetId
                  acc argE
              | _ =>
                acc ← checkCostedOpValueAudit lookupTypeDef? lookupOpHelper? argSpec? isRecElim
                  isAllowedExternal isNonRecRecApp declName argEnv curNextLetId argE acc
                acc ← checkCostedExprAuditAux lookupTypeDef? lookupInductInfo? lookupCtorArity? typeReturnsCostedFn functorSafeFn lookupOpHelper?
                  argSpec? isRecElim isAllowedExternal isNonRecRecApp recMotiveIdxs? bucket
                  declName exprFuel inCostedDecl false false false false false argEnv curNextLetId
                  acc argE
          return acc
        | .bvar bIdx =>
          let roles := match localBindingType? headEnv bIdx with
            | some bTy =>
              rolesFromFnType lookupTypeDef? typeReturnsCostedFn argSpec? pairedArgs.length bTy
                lookupInductInfo? lookupCtorArity?
            | none => []
          for ((argE, argEnv), idx) in pairedArgs.zipIdx do
            match resolveArgRole typeReturnsCostedFn roles rawArgs idx with
            | .erased => pure ()
            | .costed =>
              acc ← checkCostedExprAuditAux lookupTypeDef? lookupInductInfo? lookupCtorArity? typeReturnsCostedFn functorSafeFn lookupOpHelper?
                argSpec? isRecElim isAllowedExternal isNonRecRecApp recMotiveIdxs? bucket declName
                exprFuel inCostedDecl true false false false false argEnv curNextLetId acc argE
            | _ =>
              acc ← checkCostedOpValueAudit lookupTypeDef? lookupOpHelper? argSpec? isRecElim
                isAllowedExternal isNonRecRecApp declName argEnv curNextLetId argE acc
              acc ← checkCostedExprAuditAux lookupTypeDef? lookupInductInfo? lookupCtorArity? typeReturnsCostedFn functorSafeFn lookupOpHelper?
                argSpec? isRecElim isAllowedExternal isNonRecRecApp recMotiveIdxs? bucket declName
                exprFuel inCostedDecl false false false false false argEnv curNextLetId acc argE
          return acc
        | _ =>
          acc ← checkCostedExprAuditAux lookupTypeDef? lookupInductInfo? lookupCtorArity? typeReturnsCostedFn functorSafeFn lookupOpHelper?
            argSpec? isRecElim isAllowedExternal isNonRecRecApp recMotiveIdxs? bucket declName
            exprFuel inCostedDecl true false false false false headEnv curNextLetId acc rHead
          for (argE, argEnv) in pairedArgs do
            acc ← checkCostedOpValueAudit lookupTypeDef? lookupOpHelper? argSpec? isRecElim
              isAllowedExternal isNonRecRecApp declName argEnv curNextLetId argE acc
            acc ← checkCostedExprAuditAux lookupTypeDef? lookupInductInfo? lookupCtorArity? typeReturnsCostedFn functorSafeFn lookupOpHelper?
              argSpec? isRecElim isAllowedExternal isNonRecRecApp recMotiveIdxs? bucket declName
              exprFuel inCostedDecl false false false false false argEnv curNextLetId acc argE
          return acc
      | none =>
        let (head, args) := appHeadAndArgs (.app fn arg)
        match head with
        | .const c _ =>
          if AcornArtifacts.nameEq c `Pure.mk then
            match args with
            | f :: _ =>
              unless functorSafeFn f do
                throw (formatName declName ++
                  ": forbidden Pure.mk targeting CostedWith or non-allowlisted functor")
            | [] =>
              throw (formatName declName ++ ": forbidden bare Pure.mk")
          else if AcornArtifacts.nameEq c `Pure.pure && bucket == .candidateExec then
            match args with
            | f :: _ =>
              unless functorSafeFn f do
                throw (formatName declName ++
                  ": forbidden Pure.pure on CostedWith or non-allowlisted functor")
            | [] =>
              throw (formatName declName ++ ": forbidden bare Pure.pure in candidate module")
          else if AcornArtifacts.nameEq c `Pure.pure && !allowBarePureHead then
            match args with
            | f :: _ =>
              if !(functorSafeFn f) then
                if args.length == 4 then
                  acc := recordCostedHeadAudit acc declName c args functorSafeFn false false
                  if let some instArg := args[1]? then
                    unless isDirectCostedInstPureApp instArg do
                      acc ← checkCostedOpValueAudit lookupTypeDef? lookupOpHelper? argSpec?
                        isRecElim isAllowedExternal isNonRecRecApp declName localEnv nextLetId
                        instArg acc
                  acc ← checkCostedOpValueAudit lookupTypeDef? lookupOpHelper? argSpec? isRecElim
                    isAllowedExternal isNonRecRecApp declName localEnv nextLetId arg acc
                else
                  throw (formatName declName ++
                    ": forbidden partially applied Pure.pure on non-allowlisted functor")
            | [] => pure ()
        | _ => pure ()
        let (skipNonCostedApp, argIsErased) := match head with
          | .const c _ =>
            match argSpec? c <|> fallbackArgSpec c with
            | some spec =>
              if spec.retIsProp then (true, true)
              else
                let isEr := match spec.paramRoles[args.length - 1]? with
                  | some .erased => true
                  | _ => false
                (false, isEr)
            | none => (false, false)
          | _ => (false, false)
        if skipNonCostedApp then
          return acc
        let fnAllowCostedOp ←
          if allowCostedOpHead then
            pure true
          else
            match head with
            | .const c _ =>
              match costedCombinatorSpec? c with
              | some (arity, idxs) =>
                if args.length == arity then
                  acc := recordCostedHeadAudit acc declName c args functorSafeFn false false
                  for idx in idxs do
                    if let some valArg := args[idx]? then
                      acc ← checkCostedOpValueAudit lookupTypeDef? lookupOpHelper? argSpec?
                        isRecElim isAllowedExternal isNonRecRecApp declName localEnv nextLetId
                        valArg acc
                  pure true
                else
                  throw (formatName declName ++
                    ": forbidden partially applied " ++ formatName c ++ " reference")
              | none =>
                if AcornArtifacts.nameEq c `Acorn.CostedWith.pure then
                  if args.length == 3 then
                    acc := recordCostedHeadAudit acc declName c args functorSafeFn false false
                    acc ← checkCostedOpValueAudit lookupTypeDef? lookupOpHelper? argSpec? isRecElim
                      isAllowedExternal isNonRecRecApp declName localEnv nextLetId arg acc
                    pure true
                  else
                    throw (formatName declName ++
                      ": forbidden partially applied CostedWith.pure reference")
                else if AcornArtifacts.nameEq c `Acorn.Costed.pure then
                  if args.length == 2 then
                    acc := recordCostedHeadAudit acc declName c args functorSafeFn false false
                    acc ← checkCostedOpValueAudit lookupTypeDef? lookupOpHelper? argSpec? isRecElim
                      isAllowedExternal isNonRecRecApp declName localEnv nextLetId arg acc
                    pure true
                  else
                    throw (formatName declName ++
                      ": forbidden partially applied Costed.pure reference")
                else pure false
            | _ => pure false
        let headIsPurePure := match head with
          | .const c _ => AcornArtifacts.nameEq c `Pure.pure
          | _ => false
        let headIsPureOrMk := headIsPurePure || match head with
          | .const c _ => AcornArtifacts.nameEq c `Pure.mk
          | _ => false
        let fnAllowPureInstSpine :=
          bucket != .candidateExec && headIsPurePure &&
          (if allowPureInstSpine then
            args.length == 3
          else
            !allowBarePureHead && args.length == 4)
        let argIsDirectInstPure :=
          allowPureInstSpine && bucket != .candidateExec && headIsPurePure && args.length == 2 &&
          isDirectCostedInstPureApp arg
        let fnAllowInst := allowDirectInstPure &&
          (match head with | .const c _ => isCostedInstPureName c | _ => false)
        acc ← checkCostedExprAuditAux lookupTypeDef? lookupInductInfo? lookupCtorArity? typeReturnsCostedFn functorSafeFn lookupOpHelper?
          argSpec? isRecElim isAllowedExternal isNonRecRecApp recMotiveIdxs? bucket declName
          exprFuel inCostedDecl false headIsPureOrMk fnAllowInst fnAllowPureInstSpine
          fnAllowCostedOp localEnv nextLetId acc fn
        checkCostedExprAuditAux lookupTypeDef? lookupInductInfo? lookupCtorArity? typeReturnsCostedFn functorSafeFn lookupOpHelper?
          argSpec? isRecElim isAllowedExternal isNonRecRecApp recMotiveIdxs? bucket declName
          exprFuel (if argIsErased then false else inCostedDecl) false false argIsDirectInstPure
          false false localEnv nextLetId acc arg

def checkCostedExprAux (lookupTypeDef? : Name → List Level → Option Lean.Expr)
    (lookupInductInfo? : Name → List Level → Option InductLookup)
    (lookupCtorArity? : Name → Option (Nat × Nat))
    (typeReturnsCostedFn functorSafeFn : Lean.Expr → Bool)
    (lookupOpHelper? : Name → List Level → Option Lean.Expr)
    (argSpec? : Name → Option DeclArgSpec) (isRecElim isAllowedExternal : Name → Bool)
    (isNonRecRecApp : Name → List Lean.Expr → Bool)
    (recMotiveIdxs? : Name → Option (List Nat))
    (bucket : ExecPackageBucket) (declName : Name)
    (exprFuel : Nat) (inCostedDecl inCostedPos allowBarePureHead allowDirectInstPure
      allowPureInstSpine allowCostedOpHead : Bool)
    (localEnv : List LocalBinding) (nextLetId : Nat) (e : Lean.Expr) : Except String Unit :=
  (checkCostedExprAuditAux lookupTypeDef? lookupInductInfo? lookupCtorArity? typeReturnsCostedFn
    functorSafeFn lookupOpHelper? argSpec? isRecElim isAllowedExternal isNonRecRecApp
    recMotiveIdxs? bucket declName exprFuel inCostedDecl inCostedPos allowBarePureHead
    allowDirectInstPure allowPureInstSpine allowCostedOpHead localEnv nextLetId {} e).map
    fun _ => ()

theorem checkCostedExprAux_eq_audit_map (lookupTypeDef? : Name → List Level → Option Lean.Expr)
    (lookupInductInfo? : Name → List Level → Option InductLookup)
    (lookupCtorArity? : Name → Option (Nat × Nat))
    (typeReturnsCostedFn functorSafeFn : Lean.Expr → Bool)
    (lookupOpHelper? : Name → List Level → Option Lean.Expr)
    (argSpec? : Name → Option DeclArgSpec) (isRecElim isAllowedExternal : Name → Bool)
    (isNonRecRecApp : Name → List Lean.Expr → Bool)
    (recMotiveIdxs? : Name → Option (List Nat))
    (bucket : ExecPackageBucket) (declName : Name)
    (exprFuel : Nat) (inCostedDecl inCostedPos allowBarePureHead allowDirectInstPure
      allowPureInstSpine allowCostedOpHead : Bool)
    (localEnv : List LocalBinding) (nextLetId : Nat) (e : Lean.Expr) :
    checkCostedExprAux lookupTypeDef? lookupInductInfo? lookupCtorArity? typeReturnsCostedFn
      functorSafeFn lookupOpHelper? argSpec? isRecElim isAllowedExternal isNonRecRecApp
      recMotiveIdxs? bucket declName exprFuel inCostedDecl inCostedPos allowBarePureHead
      allowDirectInstPure allowPureInstSpine allowCostedOpHead localEnv nextLetId e =
    (checkCostedExprAuditAux lookupTypeDef? lookupInductInfo? lookupCtorArity? typeReturnsCostedFn
      functorSafeFn lookupOpHelper? argSpec? isRecElim isAllowedExternal isNonRecRecApp
      recMotiveIdxs? bucket declName exprFuel inCostedDecl inCostedPos allowBarePureHead
      allowDirectInstPure allowPureInstSpine allowCostedOpHead localEnv nextLetId {} e).map
      fun _ => () :=
  rfl

theorem checkCostedOpValueAux_rejects_builtin_proj
    (lookupTypeDef? lookupOpHelper? : Name → List Level → Option Lean.Expr)
    (argSpec? : Name → Option DeclArgSpec) (isRecElim isAllowedExternal : Name → Bool)
    (isNonRecRecApp : Name → List Lean.Expr → Bool) (declName : Name)
    (unfoldDepth walkFuel : Nat) (activeDefs : List Name) (localEnv : List LocalBinding)
    (allowGetElemHead allowEmptyToArrayHead allowNonRecRecHead : Bool)
    (st : OpCheckState) (c : Name) (idx : Nat) (s : Lean.Expr)
    (hForb : isForbiddenRuntimeBuiltinStruct c = true) :
    (checkCostedOpValueAux lookupTypeDef? lookupOpHelper? argSpec? isRecElim isAllowedExternal
      isNonRecRecApp declName unfoldDepth (walkFuel + 1) activeDefs localEnv
      allowGetElemHead allowEmptyToArrayHead allowNonRecRecHead st (.proj c idx s)).isOk =
      false := by
  unfold checkCostedOpValueAux
  by_cases hC : isCostedTypeName c
  · simp [hC, bind, Except.bind, throw, throwThe, MonadExceptOf.throw,
      Except.isOk, Except.toBool]
  · simp [hC, hForb, bind, Except.bind, throw, throwThe,
      MonadExceptOf.throw, Except.isOk, Except.toBool]

theorem checkCostedExprAuditAux_rejects_builtin_proj
    (lookupTypeDef? : Name → List Level → Option Lean.Expr)
    (lookupInductInfo? : Name → List Level → Option InductLookup)
    (lookupCtorArity? : Name → Option (Nat × Nat))
    (typeReturnsCostedFn functorSafeFn : Lean.Expr → Bool)
    (lookupOpHelper? : Name → List Level → Option Lean.Expr)
    (argSpec? : Name → Option DeclArgSpec) (isRecElim isAllowedExternal : Name → Bool)
    (isNonRecRecApp : Name → List Lean.Expr → Bool)
    (recMotiveIdxs? : Name → Option (List Nat))
    (bucket : ExecPackageBucket) (declName : Name)
    (exprFuel : Nat) (inCostedPos allowBarePureHead allowDirectInstPure
      allowPureInstSpine allowCostedOpHead : Bool)
    (localEnv : List LocalBinding) (nextLetId : Nat) (acc : CostedExprAudit)
    (c : Name) (idx : Nat) (s : Lean.Expr)
    (hForb : isForbiddenRuntimeBuiltinStruct c = true) :
    (checkCostedExprAuditAux lookupTypeDef? lookupInductInfo? lookupCtorArity? typeReturnsCostedFn
      functorSafeFn lookupOpHelper? argSpec? isRecElim isAllowedExternal isNonRecRecApp
      recMotiveIdxs? bucket declName (exprFuel + 1) true inCostedPos allowBarePureHead
      allowDirectInstPure allowPureInstSpine allowCostedOpHead localEnv nextLetId acc
      (.proj c idx s)).isOk = false := by
  unfold checkCostedExprAuditAux
  by_cases hC : isCostedTypeName c
  · simp [hC, bind, Except.bind, throw, throwThe, MonadExceptOf.throw,
      Except.isOk, Except.toBool]
  · simp [hC, hForb, bind, Except.bind, throw, throwThe,
      MonadExceptOf.throw, Except.isOk, Except.toBool]

def checkCostedDeclClosedSubset (lookupDef? : Name → Option Lean.Expr)
    (argSpec? : Name → Option DeclArgSpec) (isAllowedExternal : Name → Bool)
    (inCostedDecl : Bool) (bucket : ExecPackageBucket) (declName : Name)
    (e : Lean.Expr) : Except String Unit :=
  let lookupDefL (n : Name) (_ : List Level) := lookupDef? n
  checkCostedExprAux lookupDefL (fun _ _ => none) (fun _ => none)
    (typeReturnsCosted lookupDefL (fun _ _ => none))
    (functorIsSafeNonCosted lookupDefL) lookupDefL argSpec?
    isKernelRecursionEliminator isAllowedExternal (fun _ _ => false) syntheticRecMotiveIdxs?
    bucket declName 2048 inCostedDecl inCostedDecl false false false false [] 0 e

def checkCostedDeclClosedSubsetWithInducts (lookupDef? : Name → Option Lean.Expr)
    (lookupInductInfo? : Name → Option InductLookup)
    (argSpec? : Name → Option DeclArgSpec) (isAllowedExternal : Name → Bool)
    (inCostedDecl : Bool) (bucket : ExecPackageBucket) (declName : Name)
    (e : Lean.Expr) : Except String Unit :=
  let lookupDefL (n : Name) (_ : List Level) := lookupDef? n
  let lookupInductL (n : Name) (_ : List Level) := lookupInductInfo? n
  checkCostedExprAux lookupDefL lookupInductL (fun _ => none)
    (typeReturnsCosted lookupDefL lookupInductL)
    (functorIsSafeNonCosted lookupDefL) lookupDefL argSpec?
    isKernelRecursionEliminator isAllowedExternal (fun _ _ => false) syntheticRecMotiveIdxs?
    bucket declName 2048 inCostedDecl inCostedDecl false false false false [] 0 e

def checkCostedDeclClosedSubsetWithRec
    (lookupTypeDef? lookupOpHelper? : Name → Option Lean.Expr)
    (isNonRecRecApp : Name → List Lean.Expr → Bool) (bucket : ExecPackageBucket)
    (declName : Name) (e : Lean.Expr) : Except String Unit :=
  let lookupTypeDefL (n : Name) (_ : List Level) := lookupTypeDef? n
  let lookupOpHelperL (n : Name) (_ : List Level) := lookupOpHelper? n
  checkCostedExprAux lookupTypeDefL (fun _ _ => none) (fun _ => none)
    (typeReturnsCosted lookupTypeDefL (fun _ _ => none))
    (functorIsSafeNonCosted lookupTypeDefL) lookupOpHelperL (fun _ => none)
    isKernelRecursionEliminator isAllowedSyntheticExternal isNonRecRecApp syntheticRecMotiveIdxs?
    bucket declName 2048 true true false false false false [] 0 e

def checkCostedExprClosedSubsetWithPropMask (lookupDef? : Name → Option Lean.Expr)
    (propArgMask? : Name → Option (Bool × List Bool))
    (bucket : ExecPackageBucket) (declName : Name) (e : Lean.Expr) : Except String Unit :=
  let lookupDefL (n : Name) (_ : List Level) := lookupDef? n
  checkCostedExprAux lookupDefL (fun _ _ => none) (fun _ => none)
    (typeReturnsCosted lookupDefL (fun _ _ => none))
    (functorIsSafeNonCosted lookupDefL) lookupDefL (argSpecFromPropMask propArgMask?)
    isKernelRecursionEliminator isAllowedSyntheticExternal (fun _ _ => false)
    syntheticRecMotiveIdxs? bucket declName 2048 true true false false false false [] 0 e

def checkCostedExprClosedSubset (lookupDef? : Name → Option Lean.Expr)
    (bucket : ExecPackageBucket) (declName : Name) (e : Lean.Expr) : Except String Unit :=
  checkCostedExprClosedSubsetWithPropMask lookupDef? (fun _ => none) bucket declName e

def checkCostedExprClosedSubsetAudit (lookupDef? : Name → Option Lean.Expr)
    (argSpec? : Name → Option DeclArgSpec) (isAllowedExternal : Name → Bool)
    (inCostedDecl : Bool) (bucket : ExecPackageBucket) (declName : Name)
    (e : Lean.Expr) : Except String CostedExprAudit :=
  let lookupDefL (n : Name) (_ : List Level) := lookupDef? n
  (checkCostedExprAuditAux lookupDefL (fun _ _ => none) (fun _ => none)
    (typeReturnsCosted lookupDefL (fun _ _ => none))
    (functorIsSafeNonCosted lookupDefL) lookupDefL argSpec?
    isKernelRecursionEliminator isAllowedExternal (fun _ _ => false) syntheticRecMotiveIdxs?
    bucket declName 2048 inCostedDecl inCostedDecl false false false false [] 0 {} e).map
    normalizeCostedExprAudit


def exprReducesToSortAux (lookupDef? : Name → List Level → Option Lean.Expr) :
    Nat → Lean.Expr → Bool
  | 0, _ => true
  | fuel + 1, e =>
    let core := stripMData (forallReturnType e)
    match core with
    | .sort _ => true
    | .lam _ _ body _ => exprReducesToSortAux lookupDef? fuel body
    | .letE _ _ val body _ =>
      exprReducesToSortAux lookupDef? fuel (substBVarsAt 1 [val] true 0 body)
    | _ =>
      let (head, args) := appHeadAndArgs core
      match head with
      | .lam _ _ _ _ =>
        if args.isEmpty then false
        else
          let (k, inner) := peelMaxLams args.length head
          let inst := substBVarsAt k (args.take k) true 0 inner
          let reduced := (args.drop k).foldl Lean.Expr.app inst
          exprReducesToSortAux lookupDef? fuel reduced
      | .letE _ _ val body _ =>
        let inst := substBVarsAt 1 [val] true 0 body
        exprReducesToSortAux lookupDef? fuel (args.foldl Lean.Expr.app inst)
      | .const c us =>
        match lookupDef? c us with
        | some body =>
          let (k, inner) := peelMaxLams args.length body
          let inst := if k == 0 then inner else substBVarsAt k (args.take k) true 0 inner
          let reduced := (args.drop k).foldl Lean.Expr.app inst
          exprReducesToSortAux lookupDef? fuel reduced
        | none => false
      | _ => false

def exprReducesToSort (lookupDef? : Name → List Level → Option Lean.Expr) (e : Lean.Expr) : Bool :=
  exprReducesToSortAux lookupDef? 16 e

def exprMentionsSortEnvAux (requireGeTwo : Bool)
    (lookupEnvDef? : Name → List Level → Option (Lean.Expr × Lean.Expr))
    (lookupInductInfo? : Name → List Level → Option InductLookup)
    (lookupCtorArity? : Name → Option (Nat × Nat))
    (isProjFn : Name → Bool) :
    Nat → List Name → List Nat → Lean.Expr → Bool
  | 0, _, _, _ => true
  | fuel + 1, visited, highSortVars, e =>
    let (highSortVars, stripped) :=
      peelForallsAndLamsHighSortWith
        (exprMentionsSortEnvAux true lookupEnvDef? lookupInductInfo? lookupCtorArity? isProjFn
          fuel [] [])
        highSortVars e
    match stripped with
    | .sort l => if requireGeTwo then levelGeTwo l else !levelIsZero l
    | .letE _ _ val body _ =>
      exprMentionsSortEnvAux requireGeTwo lookupEnvDef? lookupInductInfo? lookupCtorArity?
        isProjFn fuel visited highSortVars (substBVarsAt 1 [val] true 0 body)
    | core =>
      let (head, args) := appHeadAndArgs core
      match head with
      | .const c us =>
        if isKnownNonCostedPropOrBoolHead c || isKnownSmallScalarTypeName c then false
        else if AcornArtifacts.nameEq c `Subtype || AcornArtifacts.nameEq c `Vector then
          match args with
          | a :: _ =>
            exprMentionsSortEnvAux requireGeTwo lookupEnvDef? lookupInductInfo? lookupCtorArity?
              isProjFn fuel visited highSortVars a
          | [] => false
        else
          match subtypeValSortResultAt? requireGeTwo c args with
          | some b => b
          | none =>
            match lookupEnvDef? c us with
            | some (cTy, body) =>
              if exprIsProp (forallReturnType cTy) then false
              else if (isProjFn c && !isCostedValName c) ||
                  exprMentionsSortEnvAux requireGeTwo lookupEnvDef? lookupInductInfo?
                    lookupCtorArity? isProjFn fuel [] [] cTy then
                let (k, inner) := peelMaxLams args.length body
                let inst := if k == 0 then inner else substBVarsAt k (args.take k) true 0 inner
                let reduced := (args.drop k).foldl Lean.Expr.app inst
                let nextHigh := if args.isEmpty then [] else highSortVars
                exprMentionsSortEnvAux requireGeTwo lookupEnvDef? lookupInductInfo?
                  lookupCtorArity? isProjFn fuel visited nextHigh reduced
              else
                args.any
                  (exprMentionsSortEnvAux requireGeTwo lookupEnvDef? lookupInductInfo?
                    lookupCtorArity? isProjFn fuel visited highSortVars)
            | none =>
              match lookupInductInfo? c us with
              | some .propHead => false
              | some (.induct isProp isRec numParams _ ctorFields) =>
                if isProp then false
                else if args.any
                    (exprMentionsSortEnvAux requireGeTwo lookupEnvDef? lookupInductInfo?
                      lookupCtorArity? isProjFn fuel visited highSortVars) then
                  true
                else if isRec && visited.any (AcornArtifacts.nameEq · c) then false
                else
                  let paramArgs := args.take numParams
                  let visited' := if isRec then c :: visited else visited
                  ctorFields.any fun fields =>
                    (fields.zipIdx).any fun (fTy, j) =>
                      let instTy :=
                        if numParams == 0 || paramArgs.isEmpty then fTy
                        else substBVarsAt numParams paramArgs false j fTy
                      let nextHigh :=
                        if numParams == 0 || paramArgs.length < numParams then []
                        else if j == 0 then highSortVars
                        else highSortVars.map (· + j)
                      exprMentionsSortEnvAux requireGeTwo lookupEnvDef? lookupInductInfo?
                        lookupCtorArity? isProjFn fuel visited' nextHigh instTy
              | _ =>
                args.any
                  (exprMentionsSortEnvAux requireGeTwo lookupEnvDef? lookupInductInfo?
                    lookupCtorArity? isProjFn fuel visited highSortVars)
      | .lam _ _ _ _ =>
        if args.isEmpty then false
        else
          let (k, inner) := peelMaxLams args.length head
          let inst := substBVarsAt k (args.take k) true 0 inner
          let reduced := (args.drop k).foldl Lean.Expr.app inst
          exprMentionsSortEnvAux requireGeTwo lookupEnvDef? lookupInductInfo? lookupCtorArity?
            isProjFn fuel visited highSortVars reduced
      | .letE _ _ val body _ =>
        let inst := substBVarsAt 1 [val] true 0 body
        exprMentionsSortEnvAux requireGeTwo lookupEnvDef? lookupInductInfo? lookupCtorArity?
          isProjFn fuel visited highSortVars (args.foldl Lean.Expr.app inst)
      | .proj structName idx s =>
        let projLookup (n : Name) (us : List Level) : Option Lean.Expr :=
          match lookupEnvDef? n us with
          | some (nTy, nVal) => if exprIsProp (forallReturnType nTy) then none else some nVal
          | none => none
        match reduceProjFieldAux projLookup lookupCtorArity? fuel structName idx s
            args with
        | some fieldExpr =>
          exprMentionsSortEnvAux requireGeTwo lookupEnvDef? lookupInductInfo? lookupCtorArity?
            isProjFn fuel visited highSortVars fieldExpr
        | none =>
          exprMentionsSortEnvAux requireGeTwo lookupEnvDef? lookupInductInfo? lookupCtorArity?
            isProjFn fuel visited highSortVars s ||
            args.any
              (exprMentionsSortEnvAux requireGeTwo lookupEnvDef? lookupInductInfo? lookupCtorArity?
                isProjFn fuel visited highSortVars)
      | .bvar i =>
        highSortVars.any (· == i) ||
          args.any
            (exprMentionsSortEnvAux requireGeTwo lookupEnvDef? lookupInductInfo? lookupCtorArity?
              isProjFn fuel visited highSortVars)
      | .fvar _ =>
        args.any
          (exprMentionsSortEnvAux requireGeTwo lookupEnvDef? lookupInductInfo? lookupCtorArity?
            isProjFn fuel visited highSortVars)
      | _ => false

def exprMentionsSortGeTwoAux
    (lookupEnvDef? : Name → List Level → Option (Lean.Expr × Lean.Expr))
    (lookupInductInfo? : Name → List Level → Option InductLookup)
    (lookupCtorArity? : Name → Option (Nat × Nat))
    (isProjFn : Name → Bool)
    (fuel : Nat) (visited : List Name) (e : Lean.Expr) : Bool :=
  exprMentionsSortEnvAux true lookupEnvDef? lookupInductInfo? lookupCtorArity? isProjFn
    fuel visited [] e

def isTypeOrContainerTypeAux
    (lookupEnvDef? : Name → List Level → Option (Lean.Expr × Lean.Expr))
    (lookupInductInfo? : Name → List Level → Option InductLookup)
    (lookupCtorArity? : Name → Option (Nat × Nat))
    (isProjFn : Name → Bool)
    (fuel : Nat) (visited : List Name) (highSortVars : List Nat) (e : Lean.Expr) : Bool :=
  exprMentionsSortEnvAux false lookupEnvDef? lookupInductInfo? lookupCtorArity? isProjFn
    fuel visited highSortVars e

def isTypeOrContainerDefType
    (lookupEnvDef? : Name → List Level → Option (Lean.Expr × Lean.Expr))
    (lookupInductInfo? : Name → List Level → Option InductLookup)
    (lookupCtorArity? : Name → Option (Nat × Nat) := fun _ => none)
    (isProjFn : Name → Bool := fun _ => false)
    (ty : Lean.Expr) : Bool :=
  if exprIsProp (forallReturnType ty) then false
  else
    exprReducesToSort (fun n us => (lookupEnvDef? n us).map Prod.snd) ty ||
    isTypeOrContainerTypeAux lookupEnvDef? lookupInductInfo? lookupCtorArity? isProjFn 16 [] [] ty

def lookupTypeDefWith
    (lookupEnvDef? : Name → List Level → Option (Lean.Expr × Lean.Expr))
    (lookupInductInfo? : Name → List Level → Option InductLookup)
    (lookupCtorArity? : Name → Option (Nat × Nat) := fun _ => none)
    (isProjFn : Name → Bool := fun _ => false)
    (n : Name) (us : List Level) : Option Lean.Expr :=
  match lookupEnvDef? n us with
  | some (ty, val) =>
    if exprIsProp (forallReturnType ty) then none
    else if isProjFn n && !isCostedValName n then some val
    else if isTypeOrContainerDefType lookupEnvDef? lookupInductInfo? lookupCtorArity? isProjFn ty
        then
      some val
    else none
  | none => none



def syntheticCostedLookup (n : Name) : Option Lean.Expr :=
  let type0 := Lean.Expr.sort (.succ .zero)
  let typeArrow := Lean.Expr.forallE `α type0 type0 .default
  if AcornArtifacts.nameEq n `Test.MyCosted then some (.const `Acorn.Costed [])
  else if AcornArtifacts.nameEq n `Test.MyOpt then some (.const `Option [])
  else if AcornArtifacts.nameEq n `Test.Cycle then some (.const `Test.Cycle [])
  else if AcornArtifacts.nameEq n `Test.Wrap then
    some (.lam `f typeArrow
      (.lam `α type0 (.app (.const `Id []) (.app (.bvar 1) (.bvar 0))) .default) .default)
  else if AcornArtifacts.nameEq n `Test.WrapOpt then
    some (.lam `f typeArrow
      (.lam `α type0 (.app (.const `Option []) (.app (.bvar 1) (.bvar 0))) .default) .default)
  else if AcornArtifacts.nameEq n `Test.MyList then
    some (.lam `α type0 (.app (.const `List []) (.bvar 0)) .default)
  else if AcornArtifacts.nameEq n `Test.MyArr then
    some (.lam `α type0 (.app (.const `Array []) (.bvar 0)) .default)
  else if AcornArtifacts.nameEq n `Test.HelperGetD then
    some (.lam `xs (.app (.const `List []) (.const `Nat []))
      (.lam `i (.const `Nat [])
        (.app (.app (.app (.const `List.getD []) (.bvar 1)) (.bvar 0)) (.lit (.natVal 0)))
        .default) .default)
  else if AcornArtifacts.nameEq n `Test.HelperHop1 then
    some (.lam `xs (.app (.const `List []) (.const `Nat []))
      (.app (.app (.const `Test.HelperGetD []) (.bvar 0)) (.lit (.natVal 0))) .default)
  else if AcornArtifacts.nameEq n `Test.HelperFirstLegal then
    some (.lam `m (.const `Test.Mask [])
      (.app (.const `Acorn.Poly.ActionMask.firstLegal []) (.bvar 0)) .default)
  else if AcornArtifacts.nameEq n `Test.HelperListGetElem? then
    some (.lam `xs (.app (.const `List []) (.const `Nat []))
      (.app (.app (.const `GetElem?.getElem? []) (.app (.const `List []) (.const `Nat [])))
        (.bvar 0)) .default)
  else if AcornArtifacts.nameEq n `Test.HelperScalar then
    some (.lam `x (.const `Acorn.Binary32 [])
      (.app (.app (.const `Acorn.Binary32.add [])
        (.app (.const `Acorn.Portable.tanh []) (.bvar 0)))
        (.app (.const `Acorn.PortableTrig.sin []) (.bvar 0))) .default)
  else if AcornArtifacts.nameEq n `Test.HelperRecSafe then
    some (.lam `n (.const `Nat []) (.app (.const `Test.HelperRecSafe []) (.bvar 0)) .default)
  else if AcornArtifacts.nameEq n `Test.HelperRecBad then
    some (.lam `xs (.app (.const `List []) (.const `Nat []))
      (.app (.app (.const `Test.HelperRecBad []) (.bvar 0))
        (.app (.const `List.length []) (.bvar 0))) .default)
  else if AcornArtifacts.nameEq n `Test.HelperMutA then
    some (.app (.const `Test.HelperMutB []) (.bvar 0))
  else if AcornArtifacts.nameEq n `Test.HelperMutB then
    some (.app (.const `Test.HelperMutA []) (.bvar 0))
  else none


end AcornNativeRuntimeResources
