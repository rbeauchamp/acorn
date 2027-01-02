module

public import Lean.Environment
public import AcornTools.Artifacts

@[expose] public section

namespace AcornNativeRuntimeResources
open Lean

def userNameOf : Name → Name
  | .str (.num _ _) s => .str .anonymous s
  | .str p s =>
    match userNameOf p with
    | .anonymous => .str .anonymous s
    | p' => .str p' s
  | _ => .anonymous

def matchesLogicalName (c target : Name) : Bool :=
  AcornArtifacts.nameEq c target || AcornArtifacts.nameEq (userNameOf c) target

def isCostedTypeName (c : Name) : Bool :=
  AcornArtifacts.nameEq c `Acorn.CostedWith || AcornArtifacts.nameEq c `Acorn.Costed

def nameParent : Name → Name
  | .str p _ => p
  | .num p _ => p
  | .anonymous => .anonymous

def isForbiddenRuntimeBuiltinStruct (c : Name) : Bool :=
  AcornArtifacts.nameEq c `Array ||
  AcornArtifacts.nameEq c `ByteArray ||
  AcornArtifacts.nameEq c `FloatArray ||
  AcornArtifacts.nameEq c `String ||
  AcornArtifacts.nameEq c `Task ||
  AcornArtifacts.nameEq c `Thunk ||
  AcornArtifacts.nameEq c `Float ||
  AcornArtifacts.nameEq c `Float32

def isCostedMkName (c : Name) : Bool :=
  matchesLogicalName c `Acorn.CostedWith.mk || matchesLogicalName c `Acorn.Costed.mk

def isCostedPureName (c : Name) : Bool :=
  AcornArtifacts.nameEq c `Acorn.CostedWith.pure || AcornArtifacts.nameEq c `Acorn.Costed.pure

def isCostedInstPureName (c : Name) : Bool :=
  AcornArtifacts.nameEq c `Acorn.CostedWith.instPure

def isCostedOpName (c : Name) : Bool :=
  AcornArtifacts.nameEq c `Acorn.CostedWith.op || AcornArtifacts.nameEq c `Acorn.Costed.op

def isCostedValName (c : Name) : Bool :=
  matchesLogicalName c `Acorn.CostedWith.val || matchesLogicalName c `Acorn.Costed.val

def isCostedElimName (c : Name) : Bool :=
  match userNameOf c with
  | .str (.str (.str .anonymous "Acorn") cls) seg =>
    (cls == "CostedWith" || cls == "Costed") &&
    (seg == "casesOn" || seg == "rec" || seg == "recOn" || seg == "ndrec" ||
      seg == "ndrecOn" || seg == "drec" || seg == "noConfusion" ||
      seg == "noConfusionType")
  | _ => false

def isCostedChargeName (c : Name) : Bool :=
  AcornArtifacts.nameEq c `Acorn.CostedWith.charge || AcornArtifacts.nameEq c `Acorn.Costed.charge

def isCostedBranchName (c : Name) : Bool :=
  AcornArtifacts.nameEq c `Acorn.CostedWith.ite || AcornArtifacts.nameEq c `Acorn.Costed.ite ||
  AcornArtifacts.nameEq c `Acorn.CostedWith.dite || AcornArtifacts.nameEq c `Acorn.Costed.dite

def costedCombinatorSpec? (c : Name) : Option (Nat × List Nat) :=
  if AcornArtifacts.nameEq c `Acorn.CostedWith.op then some (4, [2, 3])
  else if AcornArtifacts.nameEq c `Acorn.Costed.op then some (3, [1, 2])
  else if AcornArtifacts.nameEq c `Acorn.CostedWith.charge then some (4, [2])
  else if AcornArtifacts.nameEq c `Acorn.Costed.charge then some (3, [1])
  else if AcornArtifacts.nameEq c `Acorn.CostedWith.ite then some (6, [3])
  else if AcornArtifacts.nameEq c `Acorn.Costed.ite then some (5, [2])
  else if AcornArtifacts.nameEq c `Acorn.CostedWith.dite then some (6, [3])
  else if AcornArtifacts.nameEq c `Acorn.Costed.dite then some (5, [2])
  else none

def forbiddenCostedOpListNames : List Name := [
  `List.getElem?, `List.getElem, `List.get, `List.get?Internal, `List.getD,
  `List.instGetElemNatLtLength, `List.instGetElem?NatLtLength,
  `List.drop, `List.dropLast, `List.take, `List.length,
  `List.foldl, `List.foldr, `List.foldlM, `List.foldrM,
  `List.map, `List.mapM, `List.filter, `List.filterMap, `List.flatMap,
  `List.reverse, `List.append, `List.instAppend, `List.replicate,
  `List.range, `List.finRange, `List.zipIdx, `List.sum,
  `List.elem, `List.contains, `List.any, `List.all,
  `List.count, `List.countP, `List.eraseDups, `List.beq,
  `List.forIn, `List.forIn', `List.find?, `List.findIdx?, `List.findIdx
]

def forbiddenCostedOpArrayNames : List Name := [
  `Array.foldl, `Array.foldlM, `Array.foldr, `Array.foldrM,
  `Array.map, `Array.mapM, `Array.mapFinIdx, `Array.filter, `Array.filterMap, `Array.flatMap,
  `Array.reverse, `Array.append, `Array.instAppend, `Array.replicate, `Array.range,
  `Array.ofFn, `Array.toList, `Array.any, `Array.all, `Array.contains,
  `Array.extract, `Array.zipIdx, `Array.isEqv, `Array.forIn, `Array.forIn',
  `Array.find?, `Array.findIdx?, `Array.findIdx
]

def forbiddenCostedOpVectorNames : List Name := [
  `Vector.foldl, `Vector.foldlM, `Vector.foldr, `Vector.foldrM,
  `Vector.map, `Vector.mapM, `Vector.mapFinIdx, `Vector.ofFn, `Vector.toList,
  `Vector.append, `Vector.reverse, `Vector.replicate, `Vector.any, `Vector.all,
  `Vector.contains, `Vector.isEqv, `Vector.forIn, `Vector.forIn',
  `Vector.find?, `Vector.findIdx?, `Vector.findIdx
]

def forbiddenCostedOpOtherNames : List Name := [
  `ForIn.forIn, `Std.Range.forIn, `Nat.fold, `Nat.foldRev, `Nat.forM, `Nat.repeat,
  `Acorn.R2A2Cap.foldNat, `Acorn.R2A2Cap.foldNatRec, `Acorn.R2A2Cap.initRandomWeights,
  `Acorn.Poly.ActionMask.firstLegal, `Acorn.Poly.findLegal, `Acorn.Poly.findLegalFrom
]

def forbiddenCostedOpLinearNames : List Name :=
  forbiddenCostedOpListNames ++ forbiddenCostedOpArrayNames ++
    forbiddenCostedOpVectorNames ++ forbiddenCostedOpOtherNames

def legacyV2CostedLinearRatchet : List (Name × Name) := [
  (`Acorn.CompactTrunk.drawWeightsCosted, `List.toArray),
  (`Acorn.V2.AmortizedPlanner.learnAndPlanCosted, `List.replicate),
  (`Acorn.V2.SmdpOptionPlanner.smdpLearnAndPlanCosted, `List.replicate),
  (`Acorn.V2.Agent.stepPlannerNoPrevCosted, `List.replicate),
  (`Acorn.V2.Agent.stepPlannerNoPrevCosted, `Vector.ofFn),
  (`Acorn.V2.Agent.stepPlannerWithPrevCosted, `List.replicate),
  (`Acorn.V2.Agent.stepPlannerWithPrevCosted, `Vector.ofFn),
  (`Acorn.V2.Agent.stepPlannerWithPrevCosted, `Vector.replicate),
  (`Acorn.V2.Agent.accumTokensCosted, `Vector.replicate),
  (`Acorn.V2.Agent.accumScalarsCosted, `Vector.replicate),
  (`Acorn.V2.LatentActionModel.stepCosted, `Acorn.V2.LatentActionModel.GvfDag.brecOn),
  (`Acorn.V2.LatentActionModel.stepCosted, `Acorn.V2.LatentActionModel.GvfDag.rec),
  (`Acorn.V2.SmdpOptionPlanner.smdpModelLearnCosted, `Acorn.V2.LatentActionModel.GvfDag.brecOn),
  (`Acorn.V2.SmdpOptionPlanner.smdpModelLearnCosted, `Acorn.V2.LatentActionModel.GvfDag.rec),
  (`Acorn.Features.DemonBank.stepCosted._f, `List.length),
  (`Acorn.Features.DemonBank.stepCosted._sunfold, `List.length),
  (`Acorn.Features.DemonBank.stepCosted._unsafe_rec, `List.length),
  (`Acorn.Features.Controller.persistentStepCosted, `WellFounded.Nat.fix),
  (`Acorn.Features.Controller.policyStepCosted, `WellFounded.Nat.fix),
  (`Acorn.Features.Controller.smdpStepCosted, `WellFounded.Nat.fix),
  (`Acorn.Features.Controller.closeStepCosted, `WellFounded.Nat.fix),
  (`Acorn.Features.ValueFunction.rankedValuesCosted, `Nat.brecOn),
  (`Acorn.Features.Transition.beginCosted, `Nat.brecOn),
  (`Acorn.Features.Transition.outcomeValuesCosted, `Nat.brecOn),
  (`Acorn.Features.Transition.terminalCosted, `Nat.brecOn),
  (`Acorn.Features.Transition.updateRowsCosted, `Nat.brecOn),
  (`Acorn.Features.Transition.stopCosted, `Nat.brecOn),
  (`Acorn.Features.Transition.stepCosted, `Nat.brecOn),
  (`Acorn.Features.Transition.restartCosted, `Nat.brecOn),
  (`Acorn.Features.Transition.expectedAtCosted, `Nat.brecOn),
  (`Acorn.Features.RankedFeatures.activeCosted, `Nat.brecOn),
  (`Acorn.Features.RankedFeatures.indicatorCosted, `Nat.brecOn),
  (`Acorn.Features.RankedFeatures.occupiedCosted, `Nat.brecOn),
  (`Acorn.Features.RankedFeatures.inputCosted, `Nat.brecOn),
  (`Acorn.Features.modelOperations, `Acorn.Features.Model.predict)
]

def isLegacyV2CostedRatcheted (declName c : Name) : Bool :=
  match declName with
  | .str (.str (.str .anonymous "Acorn") pkg) _
  | .str (.str (.str (.str .anonymous "Acorn") pkg) _) _
  | .str (.str (.str (.str (.str .anonymous "Acorn") pkg) _) _) _ =>
    if pkg == "V2" || pkg == "CompactTrunk" || pkg == "Features" then
      legacyV2CostedLinearRatchet.any fun (d, p) =>
        AcornArtifacts.nameEq declName d && AcornArtifacts.nameEq c p
    else
      false
  | _ => false

def isEmptyListOnlyArrayCtor (c : Name) : Bool :=
  AcornArtifacts.nameEq c `List.toArray || AcornArtifacts.nameEq c `Array.mk

def isGetElemOpName (c : Name) : Bool :=
  AcornArtifacts.nameEq c `GetElem.getElem ||
  AcornArtifacts.nameEq c `GetElem?.getElem? ||
  AcornArtifacts.nameEq c `GetElem?.getElem!

def rootSegOf : Name → String
  | .str .anonymous s => s
  | .str p _ => rootSegOf p
  | _ => ""

def lastSegOf : Name → String
  | .str _ s => s
  | _ => ""

def nonRecursiveRecElims : List Name := [
  `Eq.rec, `Eq.ndrec, `Eq.recOn, `Eq.ndrecOn, `Eq.drec,
  `HEq.rec, `HEq.ndrec, `HEq.recOn, `HEq.ndrecOn,
  `False.rec, `Empty.rec, `PEmpty.rec,
  `And.rec, `Or.rec, `Exists.rec
]

def isKernelRecursionEliminator (c : Name) : Bool :=
  if matchesLogicalName c `WellFounded.fix || matchesLogicalName c `WellFounded.Nat.fix ||
      matchesLogicalName c `WellFounded.fixF || matchesLogicalName c `WellFounded.Nat.fixF ||
      matchesLogicalName c `Acc.rec' || matchesLogicalName c `Acc.recOn' ||
      matchesLogicalName c `Acc.ndrec' || matchesLogicalName c `Acc.ndrecOn' ||
      matchesLogicalName c `Acc.recC then
    true
  else
    let seg := lastSegOf (userNameOf c)
    let isElim := seg == "rec" || seg == "recOn" || seg == "brecOn" ||
      seg == "ndrec" || seg == "ndrecOn" || seg == "binductionOn"
    isElim && !nonRecursiveRecElims.any (AcornArtifacts.nameEq c ·)

def isEnvKernelRecursionEliminator (env : Environment) (c : Name) : Bool :=
  if matchesLogicalName c `WellFounded.fix || matchesLogicalName c `WellFounded.Nat.fix ||
      matchesLogicalName c `WellFounded.fixF || matchesLogicalName c `WellFounded.Nat.fixF ||
      matchesLogicalName c `Acc.rec' || matchesLogicalName c `Acc.recOn' ||
      matchesLogicalName c `Acc.ndrec' || matchesLogicalName c `Acc.ndrecOn' ||
      matchesLogicalName c `Acc.recC then
    true
  else
    let u := userNameOf c
    let seg := lastSegOf u
    let isRecInfo := match env.find? c with | some (.recInfo _) => true | _ => false
    if seg == "brecOn" || seg == "binductionOn" || Lean.isBRecOnRecursor env c then
      true
    else if isRecInfo || seg == "rec" || seg == "recOn" || seg == "ndrec" || seg == "ndrecOn" ||
        seg == "drec" || seg == "recAux" || Lean.isRecOnRecursor env c then
      if nonRecursiveRecElims.any (AcornArtifacts.nameEq c ·) then
        false
      else
        match env.find? c.getPrefix with
        | some (.inductInfo iv) => iv.isRec || iv.isNested || iv.all.length > 1
        | _ => true
    else
      false

def isEnvTagOp (env : Environment) (c : Name) : Bool :=
  if isPrivateName c then
    false
  else
    match c with
    | .str p seg =>
      if seg == "ctorIdx" || seg == "toCtorIdx" || seg == "noConfusionType" then
        if isCostedTypeName p then
          false
        else
          match env.find? p with
          | some (.inductInfo _) =>
            match env.constants.map₁.findConstModIdxCached? c,
                env.constants.map₁.findConstModIdxCached? p with
            | some ci, some pi => ci == pi
            | _, _ => false
          | _ => false
      else
        false
    | _ => false

def isAllowedO1NatIntWordInst (s : String) : Bool :=
  match s with
  | "instAddNat" | "instSubNat" | "instMulNat" | "instDivNat" | "instModNat" |
    "instAndOpNat" | "instOrOpNat" | "instXorOpNat" | "instShiftLeftNat" | "instShiftRightNat" |
    "instLTNat" | "instLENat" | "instDecLtNat" | "instDecLeNat" | "instMinNat" | "instMaxNat" |
    "instOfNatNat" | "instInhabitedNat" | "instBEqNat" | "instDecidableEqNat" |
    "instLinearOrderPackageNat" |
    "instAddInt" | "instSubInt" | "instMulInt" | "instDivInt" | "instModInt" | "instNegInt" |
    "instLTInt" | "instLEInt" | "instDecLtInt" | "instDecLeInt" | "instMinInt" | "instMaxInt" |
    "instOfNatInt" | "instInhabitedInt" | "instBEqInt" | "instDecidableEqInt" |
    "instLinearOrderPackageInt" => true
  | _ => false

def isAllowedO1UInt8To32Inst (s : String) : Bool :=
  match s with
  | "instAddUInt8" | "instSubUInt8" | "instMulUInt8" | "instDivUInt8" | "instModUInt8" |
    "instNegUInt8" | "instAndOpUInt8" | "instOrOpUInt8" | "instXorOpUInt8" |
    "instShiftLeftUInt8" | "instShiftRightUInt8" | "instComplementUInt8" | "instLTUInt8" |
    "instLEUInt8" | "instDecLtUInt8" | "instDecLeUInt8" | "instMinUInt8" | "instMaxUInt8" |
    "instInhabitedUInt8" | "instBEqUInt8" | "instDecidableEqUInt8" |
    "instLinearOrderPackageUInt8" |
    "instAddUInt16" | "instSubUInt16" | "instMulUInt16" | "instDivUInt16" | "instModUInt16" |
    "instNegUInt16" | "instAndOpUInt16" | "instOrOpUInt16" | "instXorOpUInt16" |
    "instShiftLeftUInt16" | "instShiftRightUInt16" | "instComplementUInt16" | "instLTUInt16" |
    "instLEUInt16" | "instDecLtUInt16" | "instDecLeUInt16" | "instMinUInt16" | "instMaxUInt16" |
    "instInhabitedUInt16" | "instBEqUInt16" | "instDecidableEqUInt16" |
    "instLinearOrderPackageUInt16" => true
  | _ => false

def isAllowedO1UInt32Inst (s : String) : Bool :=
  match s with
  | "instAddUInt32" | "instSubUInt32" | "instMulUInt32" | "instDivUInt32" | "instModUInt32" |
    "instNegUInt32" | "instAndOpUInt32" | "instOrOpUInt32" | "instXorOpUInt32" |
    "instShiftLeftUInt32" | "instShiftRightUInt32" | "instComplementUInt32" | "instLTUInt32" |
    "instLEUInt32" | "instDecLtUInt32" | "instDecLeUInt32" | "instMinUInt32" | "instMaxUInt32" |
    "instInhabitedUInt32" | "instBEqUInt32" | "instDecidableEqUInt32" |
    "instLinearOrderPackageUInt32" => true
  | _ => false

def isAllowedO1UInt64USizeInst (s : String) : Bool :=
  match s with
  | "instAddUInt64" | "instSubUInt64" | "instMulUInt64" | "instDivUInt64" | "instModUInt64" |
    "instNegUInt64" | "instAndOpUInt64" | "instOrOpUInt64" | "instXorOpUInt64" |
    "instShiftLeftUInt64" | "instShiftRightUInt64" | "instComplementUInt64" | "instLTUInt64" |
    "instLEUInt64" | "instDecLtUInt64" | "instDecLeUInt64" | "instMinUInt64" | "instMaxUInt64" |
    "instInhabitedUInt64" | "instBEqUInt64" | "instDecidableEqUInt64" |
    "instLinearOrderPackageUInt64" |
    "instAddUSize" | "instSubUSize" | "instMulUSize" | "instDivUSize" | "instModUSize" |
    "instNegUSize" | "instAndOpUSize" | "instOrOpUSize" | "instXorOpUSize" |
    "instShiftLeftUSize" | "instShiftRightUSize" | "instComplementUSize" | "instLTUSize" |
    "instLEUSize" | "instDecLtUSize" | "instDecLeUSize" | "instMinUSize" | "instMaxUSize" |
    "instInhabitedUSize" | "instBEqUSize" | "instDecidableEqUSize" |
    "instLinearOrderPackageUSize" => true
  | _ => false

def isAllowedO1SignedAndFloatWordInst (s : String) : Bool :=
  match s with
  | "instAddInt8" | "instSubInt8" | "instMulInt8" | "instDivInt8" | "instModInt8" |
    "instNegInt8" | "instLTInt8" | "instLEInt8" | "instBEqInt8" | "instDecidableEqInt8" |
    "instAddInt16" | "instSubInt16" | "instMulInt16" | "instDivInt16" | "instModInt16" |
    "instNegInt16" | "instLTInt16" | "instLEInt16" | "instBEqInt16" | "instDecidableEqInt16" |
    "instAddInt32" | "instSubInt32" | "instMulInt32" | "instDivInt32" | "instModInt32" |
    "instNegInt32" | "instLTInt32" | "instLEInt32" | "instBEqInt32" | "instDecidableEqInt32" |
    "instAddInt64" | "instSubInt64" | "instMulInt64" | "instDivInt64" | "instModInt64" |
    "instNegInt64" | "instLTInt64" | "instLEInt64" | "instBEqInt64" | "instDecidableEqInt64" |
    "instAddISize" | "instSubISize" | "instMulISize" | "instDivISize" | "instModISize" |
    "instNegISize" | "instLTISize" | "instLEISize" | "instBEqISize" | "instDecidableEqISize" |
    "instAddFloat" | "instSubFloat" | "instMulFloat" | "instDivFloat" | "instNegFloat" |
    "instLTFloat" | "instLEFloat" | "instInhabitedFloat" | "instBEqFloat" |
    "instAddFloat32" | "instSubFloat32" | "instMulFloat32" | "instDivFloat32" |
    "instNegFloat32" | "instLTFloat32" | "instLEFloat32" | "instInhabitedFloat32" |
    "instBEqFloat32" => true
  | _ => false

def isAllowedO1ScalarMiscInst (s : String) : Bool :=
  match s with
  | "instLTFin" | "instLEFin" | "instDecLtFin" | "instDecLeFin" | "instOfNatFin" |
    "instInhabitedFin" | "instBEqFin" | "instDecidableEqFin" | "instLinearOrderPackageFin" |
    "instOfNatBitVec" | "instInhabitedBitVec" | "instBEqBitVec" | "instDecidableEqBitVec" |
    "instInhabitedBool" | "instBEqBool" | "instDecidableEqBool" | "instLinearOrderPackageBool" |
    "instInhabitedChar" | "instBEqChar" | "instDecidableEqChar" | "instLinearOrderPackageChar" |
    "instBEqOrdering" | "instDecidableEqOrdering" |
    "instInhabitedUnit" | "instBEqUnit" | "instDecidableEqUnit" |
    "instInhabitedPUnit" | "instBEqPUnit" | "instDecidableEqPUnit" => true
  | _ => false

def isAllowedO1WordInstName (s : String) : Bool :=
  isAllowedO1NatIntWordInst s || isAllowedO1UInt8To32Inst s ||
  isAllowedO1UInt32Inst s || isAllowedO1UInt64USizeInst s ||
  isAllowedO1SignedAndFloatWordInst s || isAllowedO1ScalarMiscInst s

def isAllowedO1CoreName (c : Name) : Bool :=
  match c with
  | .str .anonymous s =>
    match s with
    | "ite" | "dite" | "cond" | "id" | "cast" | "absurd" | "bne" | "minOfLe" | "maxOfLe" |
      "decidable_of_iff" | "decidable_of_iff'" | "decidable_of_decidable_of_iff" |
      "decidable_of_bool" | "instOfNat" |
      "instDecidableTrue" | "instDecidableFalse" | "instDecidableNot" |
      "instDecidableAnd" | "instDecidableOr" |
      "instDecidableEqOption" | "instDecidableEqProd" | "instDecidableEqSubtype" |
      "instBEqOfDecidableEq" | "instBEqOption" | "instBEqProd" | "instBEqSubtype" |
      "instHAdd" | "instHSub" | "instHMul" | "instHDiv" | "instHMod" |
      "instHAnd" | "instHOr" | "instHXor" | "instHShiftLeft" | "instHShiftRight" |
      "instHAddOfAdd" | "instHSubOfSub" | "instHMulOfMul" | "instHDivOfDiv" | "instHModOfMod" |
      "instHAndOfAndOp" | "instHOrOfOrOp" | "instHXorOfXorOp" |
      "instHShiftLeftOfShiftLeft" | "instHShiftRightOfShiftRight" |
      "instMinOfLE" | "instMaxOfLE" | "instInhabitedProd" | "instInhabitedOption" => true
    | _ => isAllowedO1WordInstName s
  | .str (.str .anonymous r) s =>
    match r with
    | "Decidable" => s == "decide" || s == "isTrue" || s == "isFalse" || s == "not" ||
        s == "and" || s == "or"
    | "Function" => s == "comp" || s == "const"
    | "BEq" => s == "beq"
    | "OfNat" => s == "ofNat"
    | "HAdd" => s == "hAdd"
    | "HSub" => s == "hSub"
    | "HMul" => s == "hMul"
    | "HDiv" => s == "hDiv"
    | "HMod" => s == "hMod"
    | "Neg" => s == "neg"
    | "HShiftLeft" => s == "hShiftLeft"
    | "HShiftRight" => s == "hShiftRight"
    | "HAnd" => s == "hAnd"
    | "HOr" => s == "hOr"
    | "HXor" => s == "hXor"
    | "Complement" => s == "complement"
    | "LT" => s == "lt"
    | "LE" => s == "le"
    | "GT" => s == "gt"
    | "GE" => s == "ge"
    | "Min" => s == "min"
    | "Max" => s == "max"
    | "Ord" => s == "compare"
    | "Add" => s == "add"
    | "Sub" => s == "sub"
    | "Mul" => s == "mul"
    | "Div" => s == "div"
    | "Mod" => s == "mod"
    | "AndOp" => s == "and"
    | "OrOp" => s == "or"
    | "XorOp" => s == "xor"
    | "ShiftLeft" => s == "shiftLeft"
    | "ShiftRight" => s == "shiftRight"
    | "Inhabited" => s == "default"
    | "Nonempty" => s == "intro"
    | "Subtype" => s == "val"
    | "Prod" => s == "fst" || s == "snd"
    | "Eq" => s == "rec" || s == "ndrec" || s == "recOn" || s == "ndrecOn" || s == "drec" ||
        s == "ndrec_symm"
    | "HEq" => s == "rec" || s == "ndrec" || s == "recOn" || s == "ndrecOn"
    | "False" => s == "rec" || s == "elim"
    | "Empty" | "PEmpty" | "And" | "Or" | "Exists" => s == "rec"
    | "Unit" | "PUnit" => s == "unit" || s == "instInhabited" || s == "instBEq" ||
        s == "instDecidableEq"
    | "Bool" => s == "and" || s == "or" || s == "not" || s == "xor" || s == "toNat" ||
        s == "decEq" || s == "instDecidableEq" || s == "instBEq" || s == "instInhabited" ||
        s == "instOrd"
    | "Option" => s == "getD" || s == "isSome" || s == "isNone" || s == "map" || s == "bind" ||
        s == "elim" || s == "get" || s == "get!" || s == "toBool" || s == "instInhabited" ||
        s == "instBEq" || s == "instDecidableEq"
    | "Ordering" => s == "isLT" || s == "isLE" || s == "isGT" || s == "isGE" || s == "isEq" ||
        s == "swap" || s == "then" || s == "instBEq" || s == "instDecidableEq"
    | "Char" => s == "val" || s == "toNat" || s == "ofNat" || s == "toUInt8" ||
        s == "instBEq" || s == "instDecidableEq"
    | "Acorn" => s == "instCostSiteSite"
    | _ => false
  | _ =>
    AcornArtifacts.nameEq c `Nat.Internal.elimOffset ||
    AcornArtifacts.nameEq c `Acorn.Site.instCostSiteSite ||
    AcornArtifacts.nameEq c `Acorn.Site.visit ||
    AcornArtifacts.nameEq c `Acorn.Site.compare ||
    AcornArtifacts.nameEq c `Acorn.Site.read ||
    AcornArtifacts.nameEq c `Acorn.CostSite.visit ||
    AcornArtifacts.nameEq c `Acorn.CostSite.compare ||
    AcornArtifacts.nameEq c `Acorn.CostSite.read

def isAllowedO1NatSeg (s : String) : Bool :=
  match s with
  | "add" | "sub" | "mul" | "div" | "mod" | "ble" | "blt" | "beq" | "decEq" | "decLt" |
    "decLe" | "land" | "lor" | "xor" | "shiftLeft" | "shiftRight" | "pred" | "succ" |
    "min" | "max" | "toUInt8" | "toUInt16" | "toUInt32" | "toUInt64" | "toUSize" |
    "toFloat" | "testBit" | "instAdd" | "instSub" | "instMul" | "instDiv" |
    "instMod" | "instLT" | "instLE" | "instDecidableEq" | "instDecidableLt" |
    "instDecidableLe" | "instBEq" | "instMin" | "instMax" | "instAndOp" | "instOrOp" |
    "instXorOp" | "instShiftLeft" | "instShiftRight" | "instOfNat" | "instInhabited" |
    "instOrd" => true
  | _ => false

def isAllowedO1IntSeg (s : String) : Bool :=
  match s with
  | "add" | "sub" | "mul" | "ediv" | "emod" | "tdiv" | "tmod" | "fdiv" | "fmod" | "neg" |
    "natAbs" | "toNat" | "ofNat" | "negSucc" | "decEq" | "decLt" | "decLe" | "ble" |
    "blt" | "beq" | "min" | "max" | "toUInt8" | "toUInt16" | "toUInt32" | "toUInt64" |
    "toUSize" | "instAdd" | "instSub" | "instMul" | "instDiv" | "instMod" | "instNeg" |
    "instNegInt" | "instLT" | "instLE" | "instDecidableEq" | "instDecidableLt" |
    "instDecidableLe" | "instBEq" | "instMin" | "instMax" | "instOfNat" | "instInhabited" |
    "instOrd" => true
  | _ => false

def isAllowedO1UIntArithSeg (s : String) : Bool :=
  match s with
  | "ofNat" | "ofNatCore" | "ofNatTruncate" | "toNat" | "toBitVec" | "ofBitVec" |
    "toUInt8" | "toUInt16" | "toUInt32" | "toUInt64" | "toUSize" |
    "toInt8" | "toInt16" | "toInt32" | "toInt64" | "toISize" | "toFloat" | "toFloat32" |
    "add" | "sub" | "mul" | "div" | "mod" | "neg" | "land" | "lor" | "xor" |
    "shiftLeft" | "shiftRight" | "complement" | "log2" | "lt" | "le" | "decLt" | "decLe" |
    "decEq" | "beq" | "blt" | "ble" | "min" | "max" | "compare" | "size" => true
  | _ => false

def isAllowedO1UIntInstSeg (s : String) : Bool :=
  match s with
  | "instAdd" | "instSub" | "instMul" | "instDiv" | "instMod" | "instNeg" |
    "instAndOp" | "instOrOp" | "instXorOp" | "instShiftLeft" | "instShiftRight" |
    "instComplement" | "instLT" | "instLE" | "instDecLt" | "instDecLe" |
    "instDecidableLt" | "instDecidableLe" | "instDecidableEq" | "instBEq" |
    "instMin" | "instMax" | "instOrd" | "instOfNat" | "instInhabited" |
    "instLinearOrderPackage" => true
  | _ => false

def isAllowedO1UIntSeg (s : String) : Bool :=
  isAllowedO1UIntArithSeg s || isAllowedO1UIntInstSeg s

def isAllowedO1SIntArithSeg (s : String) : Bool :=
  match s with
  | "ofNat" | "ofInt" | "toInt" | "toNat" | "toBitVec" | "ofBitVec" |
    "toInt8" | "toInt16" | "toInt32" | "toInt64" | "toISize" |
    "toUInt8" | "toUInt16" | "toUInt32" | "toUInt64" | "toUSize" | "toFloat" | "toFloat32" |
    "add" | "sub" | "mul" | "div" | "tdiv" | "fdiv" | "ediv" | "mod" | "tmod" | "fmod" |
    "emod" | "neg" | "abs" | "land" | "lor" | "xor" | "shiftLeft" | "shiftRight" |
    "complement" | "lt" | "le" | "decLt" | "decLe" | "decEq" | "beq" | "blt" | "ble" |
    "min" | "max" | "compare" | "minValue" | "maxValue" => true
  | _ => false

def isAllowedO1SIntSeg (s : String) : Bool :=
  isAllowedO1SIntArithSeg s || isAllowedO1UIntInstSeg s

def isAllowedO1FloatOpSeg (s : String) : Bool :=
  match s with
  | "ofBits" | "toBits" | "ofNat" | "ofInt" | "ofScientific" |
    "toUInt8" | "toUInt16" | "toUInt32" | "toUInt64" | "toUSize" |
    "toInt8" | "toInt16" | "toInt32" | "toInt64" | "toISize" | "toFloat" | "toFloat32" |
    "add" | "sub" | "mul" | "div" | "neg" | "abs" | "sqrt" | "exp" | "exp2" | "log" |
    "log2" | "log10" | "sin" | "cos" | "tan" | "asin" | "acos" | "atan" | "atan2" |
    "sinh" | "cosh" | "tanh" | "floor" | "ceil" | "round" | "pow" |
    "isNaN" | "isFinite" | "isInf" | "beq" | "decEq" | "blt" | "ble" | "lt" | "le" |
    "frExp" | "scaleB" => true
  | _ => false

def isAllowedO1FloatSeg (s : String) : Bool :=
  isAllowedO1FloatOpSeg s || isAllowedO1UIntInstSeg s

def isAllowedO1FinOpSeg (s : String) : Bool :=
  match s with
  | "mk" | "val" | "ofNat" | "ofNat'" | "cast" | "castLT" | "castLE" | "castSucc" |
    "succ" | "pred" | "add" | "sub" | "mul" | "div" | "mod" | "land" | "lor" | "xor" |
    "shiftLeft" | "shiftRight" | "lt" | "le" | "decLt" | "decLe" | "decEq" | "beq" |
    "min" | "max" | "compare" | "rev" | "last" | "zero" | "succAbove" | "predAbove" |
    "instGetElemFinVal" | "instGetElem?FinVal" => true
  | _ => false

def isAllowedO1FinSeg (s : String) : Bool :=
  isAllowedO1FinOpSeg s || isAllowedO1UIntInstSeg s

def isAllowedO1BitVecOpSeg (s : String) : Bool :=
  match s with
  | "ofNat" | "ofFin" | "ofInt" | "toNat" | "toFin" | "toInt" | "getLsbD" | "getMsbD" |
    "getElem" | "add" | "sub" | "mul" | "udiv" | "umod" | "sdiv" | "srem" | "smod" |
    "neg" | "abs" | "and" | "or" | "xor" | "not" | "shiftLeft" | "ushiftRight" |
    "sshiftRight" | "rotateLeft" | "rotateRight" | "zeroExtend" | "signExtend" |
    "setWidth" | "truncate" | "extractLsb" | "extractLsb'" | "append" | "cast" |
    "ult" | "ule" | "slt" | "sle" | "beq" | "decEq" | "allOnes" | "zero" => true
  | _ => false

def isAllowedO1BitVecSeg (s : String) : Bool :=
  isAllowedO1BitVecOpSeg s || isAllowedO1UIntInstSeg s

def isAllowedO1ArraySeg (s : String) : Bool :=
  match s with
  | "size" | "uget" | "get" | "getInternal" | "getD" | "get!" | "get?" |
    "set" | "set!" | "setIfInBounds" | "uset" | "push" | "pop" |
    "swap" | "swapAt" | "swapIfInBounds" | "empty" | "mkEmpty" |
    "emptyWithCapacity" | "isEmpty" | "back?" | "back!" |
    "instGetElemNatLtSize" | "instGetElem?NatLtSize" |
    "instGetElemNatLtSizeBool" | "instInhabited" => true
  | _ => false

def isAllowedO1VectorSeg (s : String) : Bool :=
  match s with
  | "size" | "get" | "getD" | "get?" | "set" | "setIfInBounds" |
    "push" | "pop" | "empty" | "mkEmpty" | "toArray" |
    "instGetElemNatLt" | "instGetElem?NatLt" => true
  | _ => false

def isAllowedO1ByteArraySeg (s : String) : Bool :=
  match s with
  | "size" | "get!" | "uget" | "get" | "get?" | "set!" | "set" | "push" |
    "empty" | "mkEmpty" | "emptyWithCapacity" | "isEmpty" |
    "instGetElemNatLtSize" | "instGetElem?NatLtSize" | "instInhabited" => true
  | _ => false

def isAllowedO1ListSeg (s : String) : Bool :=
  match s with
  | "isEmpty" | "head?" | "tail" | "tail?" | "instInhabited" => true
  | _ => false

def isAllowedO1ExternalOp (c : Name) : Bool :=
  if isKernelRecursionEliminator c || isEmptyListOnlyArrayCtor c || isGetElemOpName c ||
      isCostedElimName c then
    false
  else
    match c with
    | .str (.str .anonymous root) last =>
      match root with
      | "UInt8" | "UInt16" | "UInt32" | "UInt64" | "USize" => isAllowedO1UIntSeg last
      | "Int8" | "Int16" | "Int32" | "Int64" | "ISize" => isAllowedO1SIntSeg last
      | "Float" | "Float32" => isAllowedO1FloatSeg last
      | "Fin" => isAllowedO1FinSeg last
      | "BitVec" => isAllowedO1BitVecSeg last
      | "Nat" => isAllowedO1NatSeg last
      | "Int" => isAllowedO1IntSeg last
      | "Array" => isAllowedO1ArraySeg last
      | "Vector" => isAllowedO1VectorSeg last
      | "ByteArray" => isAllowedO1ByteArraySeg last
      | "List" => isAllowedO1ListSeg last
      | _ => isAllowedO1CoreName c
    | _ => isAllowedO1CoreName c

def isForbiddenCostedOpLinearName (c : Name) : Bool :=
  let bucket := match rootSegOf (userNameOf c) with
    | "List" => forbiddenCostedOpListNames
    | "Array" => forbiddenCostedOpArrayNames
    | "Vector" => forbiddenCostedOpVectorNames
    | _ => forbiddenCostedOpOtherNames
  bucket.any (matchesLogicalName c ·)

def safeCostedOpGetElemContainers : List (Name × Nat) := [
  (`Array, 1),
  (`Vector, 2),
  (`ByteArray, 0),
  (`Subarray, 1),
  (`BitVec, 1)
]

def safeCostedOpGetElemContainerArity? (c : Name) : Option Nat :=
  (safeCostedOpGetElemContainers.find? fun (n, _) => AcornArtifacts.nameEq n c).map Prod.snd

def safeNonCostedBaseFunctorArities : List (Name × Nat) := [
  (`Option, 0), (`Id, 0), (`IO, 0), (`List, 0), (`Array, 0), (`Task, 0), (`BaseIO, 0),
  (`Std.Async.Async, 0), (`Std.Async.BaseAsync, 0),
  (`Except, 1), (`EIO, 1), (`StateM, 1), (`Std.Async.EAsync, 1),
  (`EST, 2), (`EStateM, 2)
]

def safeNonCostedBaseFunctors : List Name :=
  safeNonCostedBaseFunctorArities.map Prod.fst

def safeNonCostedTransformerFunctorArities : List (Name × Nat) := [
  (`OptionT, 1), (`ExceptT, 2), (`StateT, 2), (`ReaderT, 2), (`StateRefT', 3)
]

def safeNonCostedTransformerFunctors : List Name :=
  safeNonCostedTransformerFunctorArities.map Prod.fst

def safeNonCostedBaseFunctorArity? (c : Name) : Option Nat :=
  (safeNonCostedBaseFunctorArities.find? fun (n, _) => AcornArtifacts.nameEq n c).map Prod.snd

def safeNonCostedTransformerFunctorArity? (c : Name) : Option Nat :=
  (safeNonCostedTransformerFunctorArities.find? fun (n, _) => AcornArtifacts.nameEq n c).map Prod.snd

def appHeadAndArgsAux : Lean.Expr → List Lean.Expr → Lean.Expr × List Lean.Expr
  | .mdata _ inner, acc => appHeadAndArgsAux inner acc
  | .app fn arg, acc => appHeadAndArgsAux fn (arg :: acc)
  | head, acc => (head, acc)

def appHeadAndArgs (e : Lean.Expr) : Lean.Expr × List Lean.Expr :=
  appHeadAndArgsAux e []

def stripMData : Lean.Expr → Lean.Expr
  | .mdata _ inner => stripMData inner
  | e => e

def isEmptyListExpr (e : Lean.Expr) : Bool :=
  match (appHeadAndArgs (stripMData e)).1 with
  | .const c _ => AcornArtifacts.nameEq c `List.nil
  | _ => false

def exprHasLooseBVar (idx : Nat) : Lean.Expr → Bool
  | .bvar i => i == idx
  | .mdata _ inner => exprHasLooseBVar idx inner
  | .proj _ _ s => exprHasLooseBVar idx s
  | .app fn arg => exprHasLooseBVar idx fn || exprHasLooseBVar idx arg
  | .lam _ ty body _ => exprHasLooseBVar idx ty || exprHasLooseBVar (idx + 1) body
  | .forallE _ ty body _ => exprHasLooseBVar idx ty || exprHasLooseBVar (idx + 1) body
  | .letE _ ty val body _ =>
    exprHasLooseBVar idx ty || exprHasLooseBVar idx val || exprHasLooseBVar (idx + 1) body
  | _ => false

def exprHasAnyBVar (vars : List Nat) (e : Lean.Expr) : Bool :=
  vars.any (exprHasLooseBVar · e)

def exprHasAnyLooseBVar (minDepth : Nat) : Lean.Expr → Bool
  | .bvar i => minDepth ≤ i
  | .mdata _ inner => exprHasAnyLooseBVar minDepth inner
  | .proj _ _ s => exprHasAnyLooseBVar minDepth s
  | .app fn arg => exprHasAnyLooseBVar minDepth fn || exprHasAnyLooseBVar minDepth arg
  | .lam _ ty body _ => exprHasAnyLooseBVar minDepth ty || exprHasAnyLooseBVar (minDepth + 1) body
  | .forallE _ ty body _ =>
    exprHasAnyLooseBVar minDepth ty || exprHasAnyLooseBVar (minDepth + 1) body
  | .letE _ ty val body _ =>
    exprHasAnyLooseBVar minDepth ty || exprHasAnyLooseBVar minDepth val ||
      exprHasAnyLooseBVar (minDepth + 1) body
  | _ => false

def exprIsClosedPure (minDepth : Nat) : Lean.Expr → Bool
  | .bvar i => i < minDepth
  | .fvar _ => false
  | .mvar _ => false
  | .mdata _ inner => exprIsClosedPure minDepth inner
  | .proj _ _ s => exprIsClosedPure minDepth s
  | .app fn arg => exprIsClosedPure minDepth fn && exprIsClosedPure minDepth arg
  | .lam _ ty body _ => exprIsClosedPure minDepth ty && exprIsClosedPure (minDepth + 1) body
  | .forallE _ ty body _ =>
    exprIsClosedPure minDepth ty && exprIsClosedPure (minDepth + 1) body
  | .letE _ ty val body _ =>
    exprIsClosedPure minDepth ty && exprIsClosedPure minDepth val &&
      exprIsClosedPure (minDepth + 1) body
  | _ => true

def peelEtaFunctor? (e : Lean.Expr) : Option Lean.Expr :=
  match stripMData e with
  | .lam _ _ body _ =>
    match stripMData body with
    | .app fn arg =>
      match stripMData arg with
      | .bvar 0 => if exprHasLooseBVar 0 fn then none else some fn
      | _ => none
    | _ => none
  | other => some other

def exprMentionsCostedConstAux (lookupDef? : Name → List Level → Option Lean.Expr) :
    Nat → Nat → List Name → Lean.Expr → Bool
  | _, 0, _, _ => true
  | unfoldFuel, walkFuel + 1, visited, e =>
    match e with
    | .mdata _ inner => exprMentionsCostedConstAux lookupDef? unfoldFuel walkFuel visited inner
    | .const c us =>
      if isCostedTypeName c || isCostedMkName c || isCostedPureName c || isCostedInstPureName c then
        true
      else if visited.any (AcornArtifacts.nameEq · c) then false
      else
        match lookupDef? c us with
        | some body =>
          if unfoldFuel == 0 then true
          else exprMentionsCostedConstAux lookupDef? (unfoldFuel - 1) walkFuel (c :: visited) body
        | none => false
    | .app fn arg =>
      exprMentionsCostedConstAux lookupDef? unfoldFuel walkFuel visited fn ||
      exprMentionsCostedConstAux lookupDef? unfoldFuel walkFuel visited arg
    | .lam _ ty body _ =>
      exprMentionsCostedConstAux lookupDef? unfoldFuel walkFuel visited ty ||
      exprMentionsCostedConstAux lookupDef? unfoldFuel walkFuel visited body
    | .forallE _ ty body _ =>
      exprMentionsCostedConstAux lookupDef? unfoldFuel walkFuel visited ty ||
      exprMentionsCostedConstAux lookupDef? unfoldFuel walkFuel visited body
    | .letE _ ty val body _ =>
      exprMentionsCostedConstAux lookupDef? unfoldFuel walkFuel visited ty ||
      exprMentionsCostedConstAux lookupDef? unfoldFuel walkFuel visited val ||
      exprMentionsCostedConstAux lookupDef? unfoldFuel walkFuel visited body
    | .proj _ _ s => exprMentionsCostedConstAux lookupDef? unfoldFuel walkFuel visited s
    | _ => false

def exprMentionsCostedConst (lookupDef? : Name → List Level → Option Lean.Expr)
    (unfoldFuel : Nat) (visited : List Name) (e : Lean.Expr) : Bool :=
  exprMentionsCostedConstAux lookupDef? unfoldFuel 2048 visited e

def peelLeadingLams : Nat → Lean.Expr → Option Lean.Expr
  | 0, e => some (stripMData e)
  | n + 1, e =>
    match stripMData e with
    | .lam _ _ body _ => peelLeadingLams n body
    | _ => none

inductive InductLookup where
  | nonInduct
  | propHead
  | induct (isProp : Bool) (isRec : Bool) (numParams : Nat)
      (paramTypes : List Lean.Expr) (ctorFields : List (List Lean.Expr))

def liftBVars (minDepth delta : Nat) : Lean.Expr → Lean.Expr
  | .bvar i => if minDepth ≤ i then .bvar (i + delta) else .bvar i
  | .mdata md inner => .mdata md (liftBVars minDepth delta inner)
  | .proj c idx s => .proj c idx (liftBVars minDepth delta s)
  | .app fn arg => .app (liftBVars minDepth delta fn) (liftBVars minDepth delta arg)
  | .lam n ty body bi =>
    .lam n (liftBVars minDepth delta ty) (liftBVars (minDepth + 1) delta body) bi
  | .forallE n ty body bi =>
    .forallE n (liftBVars minDepth delta ty) (liftBVars (minDepth + 1) delta body) bi
  | .letE n ty val body nd =>
    .letE n (liftBVars minDepth delta ty) (liftBVars minDepth delta val)
      (liftBVars (minDepth + 1) delta body) nd
  | other => other

def substBVarsAt (numSubst : Nat) (args : List Lean.Expr) (shiftOuter : Bool) :
    Nat → Lean.Expr → Lean.Expr
  | depth, .bvar i =>
    if depth ≤ i && i < depth + numSubst then
      let idx := numSubst - 1 - (i - depth)
      match args[idx]? with
      | some arg => if depth == 0 then arg else liftBVars 0 depth arg
      | none => .bvar i
    else if shiftOuter && depth + numSubst ≤ i then
      .bvar (i - numSubst)
    else .bvar i
  | depth, .mdata md inner => .mdata md (substBVarsAt numSubst args shiftOuter depth inner)
  | depth, .proj c idx s => .proj c idx (substBVarsAt numSubst args shiftOuter depth s)
  | depth, .app fn arg =>
    .app (substBVarsAt numSubst args shiftOuter depth fn)
      (substBVarsAt numSubst args shiftOuter depth arg)
  | depth, .lam n ty body bi =>
    .lam n (substBVarsAt numSubst args shiftOuter depth ty)
      (substBVarsAt numSubst args shiftOuter (depth + 1) body) bi
  | depth, .forallE n ty body bi =>
    .forallE n (substBVarsAt numSubst args shiftOuter depth ty)
      (substBVarsAt numSubst args shiftOuter (depth + 1) body) bi
  | depth, .letE n ty val body nd =>
    .letE n (substBVarsAt numSubst args shiftOuter depth ty)
      (substBVarsAt numSubst args shiftOuter depth val)
      (substBVarsAt numSubst args shiftOuter (depth + 1) body) nd
  | _, other => other

def isKnownNonCostedPropOrBoolHead (c : Name) : Bool :=
  AcornArtifacts.nameEq c `Eq || AcornArtifacts.nameEq c `HEq ||
  AcornArtifacts.nameEq c `And || AcornArtifacts.nameEq c `Or ||
  AcornArtifacts.nameEq c `Not || AcornArtifacts.nameEq c `Ne ||
  AcornArtifacts.nameEq c `True || AcornArtifacts.nameEq c `False ||
  AcornArtifacts.nameEq c `Exists || AcornArtifacts.nameEq c `Iff ||
  AcornArtifacts.nameEq c `Decidable || AcornArtifacts.nameEq c `Acc ||
  AcornArtifacts.nameEq c `Nonempty || AcornArtifacts.nameEq c `Subsingleton ||
  AcornArtifacts.nameEq c `SizeOf

def isKnownSmallScalarTypeName (c : Name) : Bool :=
  match c with
  | .str .anonymous s =>
    match s with
    | "Nat" | "Int" | "Bool" | "Char" | "String" | "Float" | "Float32" |
      "UInt8" | "UInt16" | "UInt32" | "UInt64" | "USize" |
      "Int8" | "Int16" | "Int32" | "Int64" | "ISize" |
      "Unit" | "PUnit" | "Empty" | "PEmpty" | "Ordering" |
      "ByteArray" | "Fin" | "BitVec" => true
    | _ => false
  | _ => false

def peelMaxLams : Nat → Lean.Expr → Nat × Lean.Expr
  | 0, e => (0, stripMData e)
  | n + 1, e =>
    match stripMData e with
    | .lam _ _ body _ =>
      let (k, inner) := peelMaxLams n body
      (k + 1, inner)
    | other => (0, other)

def levelIsZero : Level → Bool
  | .zero => true
  | .max l1 l2 => levelIsZero l1 && levelIsZero l2
  | .imax _ l2 => levelIsZero l2
  | _ => false

def levelLe : Nat → Level → Bool
  | _, .zero => true
  | 0, .succ _ => false
  | k + 1, .succ l => levelLe k l
  | k, .max l1 l2 => levelLe k l1 && levelLe k l2
  | k, .imax l1 l2 => levelIsZero l2 || (levelLe k l1 && levelLe k l2)
  | _, _ => false

def levelLeOne (l : Level) : Bool :=
  levelLe 1 l

def levelGe : Nat → Level → Bool
  | 0, _ => true
  | k + 1, .succ l => levelGe k l
  | k + 1, .max l1 l2 => levelGe (k + 1) l1 || levelGe (k + 1) l2
  | k + 1, .imax l1 l2 =>
    !levelIsZero l2 && (levelGe (k + 1) l1 || levelGe (k + 1) l2)
  | _ + 1, _ => false

def levelGeTwo (l : Level) : Bool :=
  levelGe 2 l

def lookupLevelParam? (ps : List Name) (ls : List Level) (target : Name) : Option Level :=
  match ps, ls with
  | p :: ps', l :: ls' =>
    if AcornArtifacts.nameEq p target then some l
    else lookupLevelParam? ps' ls' target
  | _, _ => none

def substLevelParamsLevel (ps : List Name) (ls : List Level) : Level → Level
  | .zero => .zero
  | .succ l => .succ (substLevelParamsLevel ps ls l)
  | .max l1 l2 => .max (substLevelParamsLevel ps ls l1) (substLevelParamsLevel ps ls l2)
  | .imax l1 l2 => .imax (substLevelParamsLevel ps ls l1) (substLevelParamsLevel ps ls l2)
  | .param p => (lookupLevelParam? ps ls p).getD (.param p)
  | .mvar id => .mvar id

def substLevelParamsExpr (ps : List Name) (ls : List Level) : Lean.Expr → Lean.Expr
  | .bvar i => .bvar i
  | .fvar id => .fvar id
  | .mvar id => .mvar id
  | .sort l => .sort (substLevelParamsLevel ps ls l)
  | .const c us => .const c (us.map (substLevelParamsLevel ps ls))
  | .app fn arg => .app (substLevelParamsExpr ps ls fn) (substLevelParamsExpr ps ls arg)
  | .lam n ty body bi =>
    .lam n (substLevelParamsExpr ps ls ty) (substLevelParamsExpr ps ls body) bi
  | .forallE n ty body bi =>
    .forallE n (substLevelParamsExpr ps ls ty) (substLevelParamsExpr ps ls body) bi
  | .letE n ty val body nd =>
    .letE n (substLevelParamsExpr ps ls ty) (substLevelParamsExpr ps ls val)
      (substLevelParamsExpr ps ls body) nd
  | .lit v => .lit v
  | .mdata md inner => .mdata md (substLevelParamsExpr ps ls inner)
  | .proj s idx e => .proj s idx (substLevelParamsExpr ps ls e)

def substLevelParams (ps : List Name) (ls : List Level) (e : Lean.Expr) : Lean.Expr :=
  if ps.isEmpty || ls.isEmpty then e
  else substLevelParamsExpr ps ls e

def substLevelParamsList (ps : List Name) (ls : List Level) (es : List Lean.Expr) :
    List Lean.Expr :=
  if ps.isEmpty || ls.isEmpty then es
  else es.map (substLevelParamsExpr ps ls)

def namePrefix : Name → Name
  | .str p _ => p
  | .num p _ => p
  | .anonymous => .anonymous

def exprIsProp : Lean.Expr → Bool
  | .mdata _ inner => exprIsProp inner
  | .sort l => levelIsZero l
  | _ => false

inductive ProjStackFrame where
  | proj (structName : Name) (idx : Nat)
  | app (args : List Lean.Expr)

def pushProjApp (args : List Lean.Expr) (stack : List ProjStackFrame) : List ProjStackFrame :=
  if args.isEmpty then stack
  else
    match stack with
    | .app moreArgs :: rest => .app (args ++ moreArgs) :: rest
    | _ => .app args :: stack

def finishProjStack? (e : Lean.Expr) : List ProjStackFrame → Option Lean.Expr
  | [] => some e
  | [.app args] => some (args.foldl Lean.Expr.app e)
  | _ => none

def reduceProjStackAux (lookupTypeDef? : Name → List Level → Option Lean.Expr)
    (lookupCtorArity? : Name → Option (Nat × Nat)) :
    Nat → List ProjStackFrame → Lean.Expr → Option Lean.Expr
  | 0, _, _ => none
  | fuel + 1, stack, e =>
    match finishProjStack? e stack with
    | some doneExpr => some doneExpr
    | none =>
      match stripMData e with
      | .letE _ _ val body _ =>
        reduceProjStackAux lookupTypeDef? lookupCtorArity? fuel stack
          (substBVarsAt 1 [val] true 0 body)
      | .proj structName idx s =>
        reduceProjStackAux lookupTypeDef? lookupCtorArity? fuel
          (.proj structName idx :: stack) s
      | core =>
        let (head, args) := appHeadAndArgs core
        let stack' := pushProjApp args stack
        match head with
        | .const c us =>
          match lookupCtorArity? c with
          | some (numParams, numFields) =>
            let (ctorArgs, restAfterArgs) :=
              match stack' with
              | .app a :: rest => (a, rest)
              | other => ([], other)
            match restAfterArgs with
            | .proj structName idx :: restStack =>
              if AcornArtifacts.nameEq (namePrefix c) structName &&
                  idx < numFields && ctorArgs.length == numParams + numFields then
                match ctorArgs[numParams + idx]? with
                | some fieldExpr =>
                  reduceProjStackAux lookupTypeDef? lookupCtorArity? fuel restStack fieldExpr
                | none => none
              else none
            | _ => none
          | none =>
            match lookupTypeDef? c us with
            | some body =>
              let (callArgs, restStack) :=
                match stack' with
                | .app a :: rest => (a, rest)
                | other => ([], other)
              let (k, inner) := peelMaxLams callArgs.length body
              let inst := if k == 0 then inner else substBVarsAt k (callArgs.take k) true 0 inner
              let nextStack := pushProjApp (callArgs.drop k) restStack
              reduceProjStackAux lookupTypeDef? lookupCtorArity? fuel nextStack inst
            | none => none
        | .lam _ _ _ _ =>
          match stack' with
          | .app callArgs :: restStack =>
            if callArgs.isEmpty then none
            else
              let (k, inner) := peelMaxLams callArgs.length head
              let inst := substBVarsAt k (callArgs.take k) true 0 inner
              let nextStack := pushProjApp (callArgs.drop k) restStack
              reduceProjStackAux lookupTypeDef? lookupCtorArity? fuel nextStack inst
          | _ => none
        | .letE _ _ val body _ =>
          let inst := substBVarsAt 1 [val] true 0 body
          reduceProjStackAux lookupTypeDef? lookupCtorArity? fuel stack' inst
        | .proj structName idx s =>
          reduceProjStackAux lookupTypeDef? lookupCtorArity? fuel
            (.proj structName idx :: stack') s
        | _ => none

def reduceProjFieldAux (lookupTypeDef? : Name → List Level → Option Lean.Expr)
    (lookupCtorArity? : Name → Option (Nat × Nat))
    (fuel : Nat) (structName : Name) (idx : Nat)
    (s : Lean.Expr) (extraArgs : List Lean.Expr := []) : Option Lean.Expr :=
  let initStack :=
    if extraArgs.isEmpty then [ProjStackFrame.proj structName idx]
    else [ProjStackFrame.proj structName idx, ProjStackFrame.app extraArgs]
  reduceProjStackAux lookupTypeDef? lookupCtorArity? fuel initStack s

def subtypeValSortResultAt? (requireGeTwo : Bool) (c : Name) (args : List Lean.Expr) :
    Option Bool :=
  if AcornArtifacts.nameEq c `Subtype.val then
    match args with
    | [tyArg, _, _] =>
      match stripMData tyArg with
      | .sort l => some (if requireGeTwo then levelGe 3 l else !levelLeOne l)
      | _ => none
    | _ => none
  else none

def peelForallsAndLamsHighSortWith (domIsHighSort : Lean.Expr → Bool)
    (highSortVars : List Nat) : Lean.Expr → List Nat × Lean.Expr
  | .mdata _ inner => peelForallsAndLamsHighSortWith domIsHighSort highSortVars inner
  | .forallE _ dom body _ | .lam _ dom body _ =>
    let domIsHigh := exprHasAnyBVar highSortVars dom || domIsHighSort dom
    let shifted := if highSortVars.isEmpty then [] else highSortVars.map (· + 1)
    let nextHigh := if domIsHigh then 0 :: shifted else shifted
    peelForallsAndLamsHighSortWith domIsHighSort nextHigh body
  | other => (highSortVars, other)

def exprMentionsSortAux (requireGeTwo : Bool)
    (lookupTypeDef? : Name → List Level → Option Lean.Expr)
    (lookupInductInfo? : Name → List Level → Option InductLookup)
    (lookupCtorArity? : Name → Option (Nat × Nat)) :
    Nat → List Name → List Nat → Lean.Expr → Bool
  | 0, _, _, _ => true
  | fuel + 1, visited, highSortVars, e =>
    let (highSortVars, stripped) :=
      peelForallsAndLamsHighSortWith
        (exprMentionsSortAux true lookupTypeDef? lookupInductInfo? lookupCtorArity? fuel [] [])
        highSortVars e
    match stripped with
    | .sort l => if requireGeTwo then levelGeTwo l else !levelIsZero l
    | .letE _ _ val body _ =>
      exprMentionsSortAux requireGeTwo lookupTypeDef? lookupInductInfo? lookupCtorArity?
        fuel visited highSortVars (substBVarsAt 1 [val] true 0 body)
    | core =>
      let (head, args) := appHeadAndArgs core
      match head with
      | .const c us =>
        if isKnownNonCostedPropOrBoolHead c || isKnownSmallScalarTypeName c then false
        else if AcornArtifacts.nameEq c `Subtype || AcornArtifacts.nameEq c `Vector then
          match args with
          | a :: _ =>
            exprMentionsSortAux requireGeTwo lookupTypeDef? lookupInductInfo? lookupCtorArity?
              fuel visited highSortVars a
          | [] => false
        else
          match subtypeValSortResultAt? requireGeTwo c args with
          | some b => b
          | none =>
            match lookupTypeDef? c us with
            | some body =>
              let (k, inner) := peelMaxLams args.length body
              let inst := if k == 0 then inner else substBVarsAt k (args.take k) true 0 inner
              let reduced := (args.drop k).foldl Lean.Expr.app inst
              let nextHigh := if args.isEmpty then [] else highSortVars
              exprMentionsSortAux requireGeTwo lookupTypeDef? lookupInductInfo? lookupCtorArity?
                fuel visited nextHigh reduced
            | none =>
              match lookupInductInfo? c us with
              | some .propHead => false
              | some (.induct isProp isRec numParams _ ctorFields) =>
                if isProp then false
                else if args.any
                    (exprMentionsSortAux requireGeTwo lookupTypeDef? lookupInductInfo?
                      lookupCtorArity? fuel visited highSortVars) then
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
                      exprMentionsSortAux requireGeTwo lookupTypeDef? lookupInductInfo?
                        lookupCtorArity? fuel visited' nextHigh instTy
              | _ =>
                args.any
                  (exprMentionsSortAux requireGeTwo lookupTypeDef? lookupInductInfo?
                    lookupCtorArity? fuel visited highSortVars)
      | .lam _ _ _ _ =>
        if args.isEmpty then false
        else
          let (k, inner) := peelMaxLams args.length head
          let inst := substBVarsAt k (args.take k) true 0 inner
          let reduced := (args.drop k).foldl Lean.Expr.app inst
          exprMentionsSortAux requireGeTwo lookupTypeDef? lookupInductInfo? lookupCtorArity?
            fuel visited highSortVars reduced
      | .letE _ _ val body _ =>
        let inst := substBVarsAt 1 [val] true 0 body
        exprMentionsSortAux requireGeTwo lookupTypeDef? lookupInductInfo? lookupCtorArity?
          fuel visited highSortVars (args.foldl Lean.Expr.app inst)
      | .proj structName idx s =>
        match reduceProjFieldAux lookupTypeDef? lookupCtorArity? fuel structName idx s
            args with
        | some fieldExpr =>
          exprMentionsSortAux requireGeTwo lookupTypeDef? lookupInductInfo? lookupCtorArity?
            fuel visited highSortVars fieldExpr
        | none =>
          exprMentionsSortAux requireGeTwo lookupTypeDef? lookupInductInfo? lookupCtorArity?
            fuel visited highSortVars s ||
            args.any
              (exprMentionsSortAux requireGeTwo lookupTypeDef? lookupInductInfo? lookupCtorArity?
                fuel visited highSortVars)
      | .bvar i =>
        highSortVars.any (· == i) ||
          args.any
            (exprMentionsSortAux requireGeTwo lookupTypeDef? lookupInductInfo? lookupCtorArity?
              fuel visited highSortVars)
      | .fvar _ =>
        args.any
          (exprMentionsSortAux requireGeTwo lookupTypeDef? lookupInductInfo? lookupCtorArity?
            fuel visited highSortVars)
      | _ => false

def exprMentionsNonPropSortAux (lookupTypeDef? : Name → List Level → Option Lean.Expr)
    (lookupInductInfo? : Name → List Level → Option InductLookup)
    (fuel : Nat) (visited : List Name) (e : Lean.Expr)
    (lookupCtorArity? : Name → Option (Nat × Nat) := fun _ => none) : Bool :=
  exprMentionsSortAux false lookupTypeDef? lookupInductInfo? lookupCtorArity? fuel visited [] e

@[specialize] def reduceParamHeadCore {m : Type → Type} [Monad m]
    (lookupTypeDef : Name → List Level → m (Option Lean.Expr))
    (reduceProjField : Nat → Name → Nat → Lean.Expr → List Lean.Expr → m (Option Lean.Expr)) :
    Nat → Lean.Expr → m (Option Lean.Expr)
  | 0, _ => pure none
  | fuel + 1, e => do
    match stripMData e with
    | .letE _ _ val body _ =>
      reduceParamHeadCore lookupTypeDef reduceProjField fuel (substBVarsAt 1 [val] true 0 body)
    | core =>
      let (head, args) := appHeadAndArgs core
      match head with
      | .const c us =>
        match ← lookupTypeDef c us with
        | some body =>
          let (k, inner) := peelMaxLams args.length body
          let inst := if k == 0 then inner else substBVarsAt k (args.take k) true 0 inner
          let reduced := (args.drop k).foldl Lean.Expr.app inst
          reduceParamHeadCore lookupTypeDef reduceProjField fuel reduced
        | none => pure (some core)
      | .lam _ _ _ _ =>
        if args.isEmpty then pure (some core)
        else
          let (k, inner) := peelMaxLams args.length head
          let inst := substBVarsAt k (args.take k) true 0 inner
          let reduced := (args.drop k).foldl Lean.Expr.app inst
          reduceParamHeadCore lookupTypeDef reduceProjField fuel reduced
      | .letE _ _ val body _ =>
        let inst := substBVarsAt 1 [val] true 0 body
        reduceParamHeadCore lookupTypeDef reduceProjField fuel (args.foldl Lean.Expr.app inst)
      | .proj structName idx s =>
        match ← reduceProjField fuel structName idx s args with
        | some fieldExpr =>
          reduceParamHeadCore lookupTypeDef reduceProjField fuel fieldExpr
        | none => pure (some core)
      | _ => pure (some core)

@[specialize] def peelForallDomainsAndCodomainCore {m : Type → Type} [Monad m]
    (lookupTypeDef : Name → List Level → m (Option Lean.Expr))
    (reduceProjField : Nat → Name → Nat → Lean.Expr → List Lean.Expr → m (Option Lean.Expr)) :
    Nat → List Lean.Expr → Lean.Expr → m (Option (List Lean.Expr × Lean.Expr))
  | 0, _, _ => pure none
  | fuel + 1, domsRev, e => do
    match ← reduceParamHeadCore lookupTypeDef reduceProjField 32 e with
    | none => pure none
    | some (.forallE _ dom body _) =>
      peelForallDomainsAndCodomainCore lookupTypeDef reduceProjField fuel (dom :: domsRev) body
    | some core => pure (some (domsRev.reverse, core))

@[specialize] def isConstLamChainCore {m : Type → Type} [Monad m]
    (lookupTypeDef : Name → List Level → m (Option Lean.Expr))
    (reduceProjField : Nat → Name → Nat → Lean.Expr → List Lean.Expr → m (Option Lean.Expr)) :
    Nat → Lean.Expr → m (Bool × Bool)
  | 0, e => do
    match ← reduceParamHeadCore lookupTypeDef reduceProjField 32 e with
    | some (.lam _ _ _ _) => pure (false, false)
    | some _ => pure (true, false)
    | none => pure (false, true)
  | k + 1, e => do
    match ← reduceParamHeadCore lookupTypeDef reduceProjField 32 e with
    | none => pure (false, true)
    | some (.lam _ _ body _) =>
      if exprHasLooseBVar 0 body then pure (false, false)
      else isConstLamChainCore lookupTypeDef reduceProjField k body
    | some _ => pure (false, false)

@[specialize] def isFirstOrderRecParamCore {m : Type → Type} [Monad m]
    (lookupTypeDef : Name → List Level → m (Option Lean.Expr))
    (reduceProjField : Nat → Name → Nat → Lean.Expr → List Lean.Expr → m (Option Lean.Expr))
    (exprMentionsNonPropSort : Nat → Lean.Expr → m (Bool × Nat × Bool))
    (paramArgs : List Lean.Expr) (idx : Nat) (pTy : Lean.Expr) : m (Bool × Bool) := do
  let prevArgs := paramArgs.take idx
  if prevArgs.length < idx && exprHasAnyLooseBVar 0 pTy then
    pure (false, false)
  else
    let instTy :=
      if idx == 0 then pTy
      else substBVarsAt idx prevArgs false 0 pTy
    match ← reduceParamHeadCore lookupTypeDef reduceProjField 32 instTy with
    | none => pure (false, true)
    | some (.sort l) =>
      if levelGeTwo l then pure (false, false)
      else
        match paramArgs[idx]? with
        | none => pure (true, false)
        | some pa =>
          match ← reduceParamHeadCore lookupTypeDef reduceProjField 32 pa with
          | none => pure (false, true)
          | some (.lam _ _ _ _) => pure (false, false)
          | some _ => pure (true, false)
    | some redTy =>
      let (hasSort, _, sortFc) ← exprMentionsNonPropSort 32 redTy
      if !hasSort then
        pure (true, sortFc)
      else
        match ← peelForallDomainsAndCodomainCore lookupTypeDef reduceProjField 32 [] redTy with
        | none => pure (false, true)
        | some (doms, .sort l) =>
          if doms.isEmpty || levelIsZero l || levelGeTwo l then
            pure (false, sortFc)
          else
            let rec checkDoms (fc : Bool) : List Lean.Expr → m (Bool × Bool)
              | [] => pure (false, fc)
              | d :: ds => do
                let (dh, _, df) ← exprMentionsNonPropSort 32 d
                let fc' := fc || df
                if dh then pure (true, fc')
                else checkDoms fc' ds
            let (domHit, domFc) ← checkDoms sortFc doms
            if domHit then
              pure (false, domFc)
            else
              match paramArgs[idx]? with
              | some pa =>
                let (ok, lamFc) ← isConstLamChainCore lookupTypeDef reduceProjField doms.length pa
                pure (ok, domFc || lamFc)
              | none => pure (false, domFc)
        | some _ => pure (false, sortFc)

@[specialize] def recInductParamsFirstOrderCore {m : Type → Type} [Monad m]
    (lookupTypeDef : Name → List Level → m (Option Lean.Expr))
    (reduceProjField : Nat → Name → Nat → Lean.Expr → List Lean.Expr → m (Option Lean.Expr))
    (exprMentionsNonPropSort : Nat → Lean.Expr → m (Bool × Nat × Bool))
    (numParams : Nat) (paramTypes paramArgs : List Lean.Expr) : m (Bool × Bool) :=
  if paramTypes.length != numParams then
    pure (false, false)
  else
    let rec checkParams (idx : Nat) (fc : Bool) : List Lean.Expr → m (Bool × Bool)
      | [] => pure (true, fc)
      | pTy :: rest => do
        let (ok, pFc) ← isFirstOrderRecParamCore lookupTypeDef reduceProjField
          exprMentionsNonPropSort paramArgs idx pTy
        let fc' := fc || pFc
        if !ok then pure (false, fc')
        else checkParams (idx + 1) fc' rest
    checkParams 0 false paramTypes

def typeReturnsCostedAux (lookupTypeDef? : Name → List Level → Option Lean.Expr)
    (lookupInductInfo? : Name → List Level → Option InductLookup) (fuelDefault checkExistential : Bool)
    (unfoldFuel walkFuel : Nat) (visited : List (Name × List Bool)) (existTypeVars : List Nat)
    (e : Lean.Expr) (lookupCtorArity? : Name → Option (Nat × Nat) := fun _ => none) : Bool :=
  match walkFuel with
  | 0 => fuelDefault
  | walkFuel + 1 =>
    match stripMData e with
    | .forallE _ _ body _ =>
      let exist' := if existTypeVars.isEmpty then [] else existTypeVars.map (· + 1)
      typeReturnsCostedAux lookupTypeDef? lookupInductInfo? fuelDefault checkExistential unfoldFuel
        walkFuel visited exist' body lookupCtorArity?
    | .lam _ _ body _ =>
      let exist' := if existTypeVars.isEmpty then [] else existTypeVars.map (· + 1)
      typeReturnsCostedAux lookupTypeDef? lookupInductInfo? fuelDefault checkExistential unfoldFuel
        walkFuel visited exist' body lookupCtorArity?
    | .letE _ _ val body _ =>
      if unfoldFuel == 0 then fuelDefault
      else
        typeReturnsCostedAux lookupTypeDef? lookupInductInfo? fuelDefault checkExistential
          (unfoldFuel - 1) walkFuel visited existTypeVars (substBVarsAt 1 [val] true 0 body)
          lookupCtorArity?
    | core =>
      let (head, args) := appHeadAndArgs core
      match head with
      | .const c us =>
        if isCostedTypeName c then true
        else if isKnownNonCostedPropOrBoolHead c || isKnownSmallScalarTypeName c then false
        else if AcornArtifacts.nameEq c `Subtype || AcornArtifacts.nameEq c `Vector then
          match args with
          | a :: _ =>
            typeReturnsCostedAux lookupTypeDef? lookupInductInfo? fuelDefault checkExistential
              unfoldFuel walkFuel visited existTypeVars a lookupCtorArity?
          | [] => false
        else
          match lookupTypeDef? c us with
          | some body =>
            if unfoldFuel == 0 then fuelDefault
            else
              let (k, inner) := peelMaxLams args.length body
              let inst := if k == 0 then inner else substBVarsAt k (args.take k) true 0 inner
              let reduced := (args.drop k).foldl Lean.Expr.app inst
              typeReturnsCostedAux lookupTypeDef? lookupInductInfo? fuelDefault checkExistential
                (unfoldFuel - 1) walkFuel visited existTypeVars reduced lookupCtorArity?
          | none =>
            match lookupInductInfo? c us with
            | some .propHead => false
            | some .nonInduct =>
              if fuelDefault then
                args.any (fun a =>
                  typeReturnsCostedAux lookupTypeDef? lookupInductInfo? fuelDefault
                    checkExistential unfoldFuel walkFuel visited existTypeVars a lookupCtorArity?)
              else if AcornArtifacts.nameEq c `PSigma.casesOn ||
                  AcornArtifacts.nameEq c `Sigma.casesOn ||
                  AcornArtifacts.nameEq c `Prod.casesOn ||
                  AcornArtifacts.nameEq c `PProd.casesOn then
                match args[4]? with
                | some branch =>
                  typeReturnsCostedAux lookupTypeDef? lookupInductInfo? fuelDefault
                    checkExistential unfoldFuel walkFuel visited existTypeVars branch
                    lookupCtorArity?
                | none => false
              else if AcornArtifacts.nameEq c `ite || AcornArtifacts.nameEq c `dite then
                match args[3]?, args[4]? with
                | some tBranch, some fBranch =>
                  typeReturnsCostedAux lookupTypeDef? lookupInductInfo? fuelDefault
                    checkExistential unfoldFuel walkFuel visited existTypeVars tBranch
                    lookupCtorArity? &&
                  typeReturnsCostedAux lookupTypeDef? lookupInductInfo? fuelDefault
                    checkExistential unfoldFuel walkFuel visited existTypeVars fBranch
                    lookupCtorArity?
                | _, _ => false
              else false
            | some (.induct isProp isRec numParams paramTypes ctorFields) =>
              if isProp then false
              else
                let paramArgs := args.take numParams
                let indexArgs := args.drop numParams
                if isRec &&
                    !(Id.run (recInductParamsFirstOrderCore
                      (fun n us => pure (lookupTypeDef? n us))
                      (fun fuel sName idx s extra =>
                        pure (reduceProjFieldAux lookupTypeDef? lookupCtorArity? fuel sName idx s
                          extra))
                      (fun fuel x =>
                        pure (exprMentionsNonPropSortAux lookupTypeDef? lookupInductInfo? fuel [] x
                          lookupCtorArity?, 0, false))
                      numParams paramTypes paramArgs)).1 then
                  true
                else if fuelDefault &&
                    indexArgs.any (fun a =>
                      typeReturnsCostedAux lookupTypeDef? lookupInductInfo? fuelDefault
                        checkExistential unfoldFuel walkFuel visited existTypeVars a
                        lookupCtorArity?) then
                  true
                else
                  let paramMask : List Bool :=
                    if numParams == 0 || paramArgs.isEmpty then []
                    else
                      paramArgs.map (fun pa =>
                        typeReturnsCostedAux lookupTypeDef? lookupInductInfo? fuelDefault
                          checkExistential unfoldFuel walkFuel visited existTypeVars pa
                          lookupCtorArity?)
                  if isRec &&
                      visited.any (fun (n, m) => AcornArtifacts.nameEq n c && m == paramMask) then
                    false
                  else if unfoldFuel == 0 then fuelDefault
                  else
                    let visited' := if isRec then (c, paramMask) :: visited else visited
                    let effectiveParamArgs : List Lean.Expr :=
                      if numParams == 0 || paramArgs.isEmpty then []
                      else
                        (paramArgs.zip paramMask).map fun (pa, pr) =>
                          if pr then .const `Acorn.Costed [] else pa
                    ctorFields.any fun fields =>
                      let totalFields := fields.length
                      (fields.foldl (fun (acc : Nat × List Nat × Bool) fTy =>
                        let (j, ctorTypeIdxs, hit) := acc
                        if hit then (j + 1, ctorTypeIdxs, true)
                        else
                          let instTy :=
                            if numParams == 0 || effectiveParamArgs.isEmpty then fTy
                            else substBVarsAt numParams effectiveParamArgs false j fTy
                          let fieldExistVars :=
                            if fuelDefault then
                              let localExist :=
                                if checkExistential then ctorTypeIdxs.map fun p => j - 1 - p
                                else []
                              localExist ++
                                (if j == 0 then existTypeVars else existTypeVars.map (· + j))
                            else []
                          if typeReturnsCostedAux lookupTypeDef? lookupInductInfo? fuelDefault
                              checkExistential (unfoldFuel - 1) walkFuel visited' fieldExistVars
                              instTy lookupCtorArity? then
                            (j + 1, ctorTypeIdxs, true)
                          else
                            let ctorTypeIdxs' :=
                              if fuelDefault && checkExistential && j + 1 < totalFields then
                                let sortInstTy :=
                                  if numParams == 0 || paramArgs.isEmpty then fTy
                                  else substBVarsAt numParams paramArgs false j fTy
                                if exprMentionsNonPropSortAux lookupTypeDef? lookupInductInfo? 32
                                    [] sortInstTy lookupCtorArity? then
                                  j :: ctorTypeIdxs
                                else ctorTypeIdxs
                              else ctorTypeIdxs
                            (j + 1, ctorTypeIdxs', false)) (0, [], false)).2.2
            | none =>
              args.any (fun a =>
                typeReturnsCostedAux lookupTypeDef? lookupInductInfo? fuelDefault checkExistential
                  unfoldFuel walkFuel visited existTypeVars a lookupCtorArity?)
      | .lam _ _ _ _ =>
        if args.isEmpty then false
        else if unfoldFuel == 0 then fuelDefault
        else
          let (k, inner) := peelMaxLams args.length head
          let inst := substBVarsAt k (args.take k) true 0 inner
          let reduced := (args.drop k).foldl Lean.Expr.app inst
          typeReturnsCostedAux lookupTypeDef? lookupInductInfo? fuelDefault checkExistential
            (unfoldFuel - 1) walkFuel visited existTypeVars reduced lookupCtorArity?
      | .letE _ _ val body _ =>
        if unfoldFuel == 0 then fuelDefault
        else
          let inst := substBVarsAt 1 [val] true 0 body
          let reduced := args.foldl Lean.Expr.app inst
          typeReturnsCostedAux lookupTypeDef? lookupInductInfo? fuelDefault checkExistential
            (unfoldFuel - 1) walkFuel visited existTypeVars reduced lookupCtorArity?
      | .proj structName idx s =>
        match reduceProjFieldAux lookupTypeDef? lookupCtorArity? unfoldFuel
            structName idx s args with
        | some fieldExpr =>
          if unfoldFuel == 0 then fuelDefault
          else
            typeReturnsCostedAux lookupTypeDef? lookupInductInfo? fuelDefault checkExistential
              (unfoldFuel - 1) walkFuel visited existTypeVars fieldExpr lookupCtorArity?
        | none =>
          fuelDefault &&
            (typeReturnsCostedAux lookupTypeDef? lookupInductInfo? fuelDefault checkExistential
                unfoldFuel walkFuel visited existTypeVars s lookupCtorArity? ||
              args.any (fun a =>
                typeReturnsCostedAux lookupTypeDef? lookupInductInfo? fuelDefault checkExistential
                  unfoldFuel walkFuel visited existTypeVars a lookupCtorArity?))
      | .bvar i =>
        fuelDefault &&
          (existTypeVars.any (· == i) ||
            args.any (fun a =>
              typeReturnsCostedAux lookupTypeDef? lookupInductInfo? fuelDefault checkExistential
                unfoldFuel walkFuel visited existTypeVars a lookupCtorArity?))
      | .fvar _ =>
        fuelDefault &&
          args.any (fun a =>
            typeReturnsCostedAux lookupTypeDef? lookupInductInfo? fuelDefault checkExistential
              unfoldFuel walkFuel visited existTypeVars a lookupCtorArity?)
      | _ => false

def typeReturnsCosted (lookupTypeDef? : Name → List Level → Option Lean.Expr)
    (lookupInductInfo? : Name → List Level → Option InductLookup) (e : Lean.Expr)
    (lookupCtorArity? : Name → Option (Nat × Nat) := fun _ => none) : Bool :=
  typeReturnsCostedAux lookupTypeDef? lookupInductInfo? false false 32 2048 [] [] e
    lookupCtorArity?

def typeReturnsCostedConcreteFailClosed (lookupTypeDef? : Name → List Level → Option Lean.Expr)
    (lookupInductInfo? : Name → List Level → Option InductLookup) (e : Lean.Expr)
    (lookupCtorArity? : Name → Option (Nat × Nat) := fun _ => none) : Bool :=
  typeReturnsCostedAux lookupTypeDef? lookupInductInfo? true false 32 2048 [] [] e
    lookupCtorArity?

def typeReturnsCostedFailClosed (lookupTypeDef? : Name → List Level → Option Lean.Expr)
    (lookupInductInfo? : Name → List Level → Option InductLookup) (e : Lean.Expr)
    (lookupCtorArity? : Name → Option (Nat × Nat) := fun _ => none) : Bool :=
  typeReturnsCostedAux lookupTypeDef? lookupInductInfo? true true 32 2048 [] [] e
    lookupCtorArity?

def motiveDirectlyReturnsCostedAux (lookupTypeDef? : Name → List Level → Option Lean.Expr) :
    Nat → Nat → Lean.Expr → Bool
  | _, 0, _ => false
  | unfoldFuel, walkFuel + 1, e =>
    match stripMData e with
    | .forallE _ _ body _ =>
      motiveDirectlyReturnsCostedAux lookupTypeDef? unfoldFuel walkFuel body
    | .lam _ _ body _ =>
      motiveDirectlyReturnsCostedAux lookupTypeDef? unfoldFuel walkFuel body
    | .letE _ _ val body _ =>
      if unfoldFuel == 0 then false
      else
        motiveDirectlyReturnsCostedAux lookupTypeDef? (unfoldFuel - 1) walkFuel
          (substBVarsAt 1 [val] true 0 body)
    | core =>
      let (head, args) := appHeadAndArgs core
      match head with
      | .const c us =>
        if isCostedTypeName c then true
        else if AcornArtifacts.nameEq c `PSigma.casesOn ||
            AcornArtifacts.nameEq c `Sigma.casesOn ||
            AcornArtifacts.nameEq c `Prod.casesOn ||
            AcornArtifacts.nameEq c `PProd.casesOn then
          match args[4]? with
          | some branch =>
            motiveDirectlyReturnsCostedAux lookupTypeDef? unfoldFuel walkFuel branch
          | none => false
        else if AcornArtifacts.nameEq c `ite || AcornArtifacts.nameEq c `dite then
          match args[3]?, args[4]? with
          | some tBranch, some fBranch =>
            motiveDirectlyReturnsCostedAux lookupTypeDef? unfoldFuel walkFuel tBranch &&
            motiveDirectlyReturnsCostedAux lookupTypeDef? unfoldFuel walkFuel fBranch
          | _, _ => false
        else
          match lookupTypeDef? c us with
          | some body =>
            if unfoldFuel == 0 then false
            else
              let (k, inner) := peelMaxLams args.length body
              let inst := if k == 0 then inner else substBVarsAt k (args.take k) true 0 inner
              let reduced := (args.drop k).foldl Lean.Expr.app inst
              motiveDirectlyReturnsCostedAux lookupTypeDef? (unfoldFuel - 1) walkFuel reduced
          | none => false
      | .lam _ _ _ _ =>
        if args.isEmpty || unfoldFuel == 0 then false
        else
          let (k, inner) := peelMaxLams args.length head
          let inst := substBVarsAt k (args.take k) true 0 inner
          let reduced := (args.drop k).foldl Lean.Expr.app inst
          motiveDirectlyReturnsCostedAux lookupTypeDef? (unfoldFuel - 1) walkFuel reduced
      | .letE _ _ val body _ =>
        if unfoldFuel == 0 then false
        else
          let inst := substBVarsAt 1 [val] true 0 body
          let reduced := args.foldl Lean.Expr.app inst
          motiveDirectlyReturnsCostedAux lookupTypeDef? (unfoldFuel - 1) walkFuel reduced
      | _ => false

def motiveDirectlyReturnsCosted (lookupTypeDef? : Name → List Level → Option Lean.Expr)
    (e : Lean.Expr) : Bool :=
  motiveDirectlyReturnsCostedAux lookupTypeDef? 32 2048 e

def functorIsSafeNonCostedAux (lookupDef? : Name → List Level → Option Lean.Expr) :
    Nat → List Name → Lean.Expr → Bool
  | 0, _, _ => false
  | fuel + 1, visited, e =>
    if exprMentionsCostedConst lookupDef? 32 [] e then false
    else
      match peelEtaFunctor? e with
      | none => false
      | some core =>
        let (head, args) := appHeadAndArgs core
        match head with
        | .const c us =>
          match safeNonCostedBaseFunctorArity? c with
          | some expectedArity => args.length == expectedArity
          | none =>
            match safeNonCostedTransformerFunctorArity? c with
            | some expectedArity =>
              if args.length == expectedArity then
                match args[expectedArity - 1]? with
                | some innerM => functorIsSafeNonCostedAux lookupDef? fuel visited innerM
                | none => false
              else false
            | none =>
              if visited.any (AcornArtifacts.nameEq · c) then false
              else
                match lookupDef? c us with
                | some body =>
                  let (k, inner) := peelMaxLams args.length body
                  let inst := if k == 0 then inner else substBVarsAt k (args.take k) true 0 inner
                  let reduced := (args.drop k).foldl Lean.Expr.app inst
                  functorIsSafeNonCostedAux lookupDef? fuel (c :: visited) reduced
                | none => false
        | _ => false

def functorIsSafeNonCosted (lookupDef? : Name → List Level → Option Lean.Expr) (e : Lean.Expr) :
    Bool :=
  functorIsSafeNonCostedAux lookupDef? 32 [] e

def containerIsSafeGetElemAux (lookupDef? : Name → List Level → Option Lean.Expr) :
    Nat → List Name → Lean.Expr → Bool
  | 0, _, _ => false
  | fuel + 1, visited, e =>
    let (head, args) := appHeadAndArgs (stripMData e)
    match head with
    | .const c us =>
      match safeCostedOpGetElemContainerArity? c with
      | some expectedArity => args.length == expectedArity
      | none =>
        if visited.any (AcornArtifacts.nameEq · c) then false
        else
          match lookupDef? c us with
          | some body =>
            match peelLeadingLams args.length body with
            | some inner => containerIsSafeGetElemAux lookupDef? fuel (c :: visited) inner
            | none => false
          | none => false
    | _ => false

def containerIsSafeGetElem (lookupDef? : Name → List Level → Option Lean.Expr) (e : Lean.Expr) :
    Bool :=
  containerIsSafeGetElemAux lookupDef? 16 [] e


end AcornNativeRuntimeResources
