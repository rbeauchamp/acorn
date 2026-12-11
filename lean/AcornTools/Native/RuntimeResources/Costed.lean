module

public import Lean.Environment
public import AcornTools.Native.RuntimeResources.Metrics
import Lean.Meta.InferType
import AcornTools.Artifacts
import AcornTools.ModuleInventory

namespace AcornNativeRuntimeResources
open Lean

private def userNameOf : Name → Name
  | .str (.num _ _) s => .str .anonymous s
  | .str p s =>
    match userNameOf p with
    | .anonymous => .str .anonymous s
    | p' => .str p' s
  | _ => .anonymous

private def matchesLogicalName (c target : Name) : Bool :=
  AcornArtifacts.nameEq c target || AcornArtifacts.nameEq (userNameOf c) target

public def isCostedTypeName (c : Name) : Bool :=
  AcornArtifacts.nameEq c `Acorn.CostedWith || AcornArtifacts.nameEq c `Acorn.Costed

public def isCostedMkName (c : Name) : Bool :=
  matchesLogicalName c `Acorn.CostedWith.mk || matchesLogicalName c `Acorn.Costed.mk

public def isCostedPureName (c : Name) : Bool :=
  AcornArtifacts.nameEq c `Acorn.CostedWith.pure || AcornArtifacts.nameEq c `Acorn.Costed.pure

public def isCostedInstPureName (c : Name) : Bool :=
  AcornArtifacts.nameEq c `Acorn.CostedWith.instPure

public def isCostedOpName (c : Name) : Bool :=
  AcornArtifacts.nameEq c `Acorn.CostedWith.op || AcornArtifacts.nameEq c `Acorn.Costed.op

public def isCostedValName (c : Name) : Bool :=
  matchesLogicalName c `Acorn.CostedWith.val || matchesLogicalName c `Acorn.Costed.val

public def isCostedElimName (c : Name) : Bool :=
  match userNameOf c with
  | .str (.str (.str .anonymous "Acorn") cls) seg =>
    (cls == "CostedWith" || cls == "Costed") &&
    (seg == "casesOn" || seg == "rec" || seg == "recOn" || seg == "ndrec" ||
      seg == "ndrecOn" || seg == "drec" || seg == "noConfusion" ||
      seg == "noConfusionType")
  | _ => false

public def isCostedChargeName (c : Name) : Bool :=
  AcornArtifacts.nameEq c `Acorn.CostedWith.charge || AcornArtifacts.nameEq c `Acorn.Costed.charge

public def isCostedBranchName (c : Name) : Bool :=
  AcornArtifacts.nameEq c `Acorn.CostedWith.ite || AcornArtifacts.nameEq c `Acorn.Costed.ite ||
  AcornArtifacts.nameEq c `Acorn.CostedWith.dite || AcornArtifacts.nameEq c `Acorn.Costed.dite

private def costedCombinatorSpec? (c : Name) : Option (Nat × List Nat) :=
  if AcornArtifacts.nameEq c `Acorn.CostedWith.op then some (4, [2, 3])
  else if AcornArtifacts.nameEq c `Acorn.Costed.op then some (3, [1, 2])
  else if AcornArtifacts.nameEq c `Acorn.CostedWith.charge then some (4, [2])
  else if AcornArtifacts.nameEq c `Acorn.Costed.charge then some (3, [1])
  else if AcornArtifacts.nameEq c `Acorn.CostedWith.ite then some (6, [3])
  else if AcornArtifacts.nameEq c `Acorn.Costed.ite then some (5, [2])
  else if AcornArtifacts.nameEq c `Acorn.CostedWith.dite then some (6, [3])
  else if AcornArtifacts.nameEq c `Acorn.Costed.dite then some (5, [2])
  else none

private def forbiddenCostedOpListNames : List Name := [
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

private def forbiddenCostedOpArrayNames : List Name := [
  `Array.foldl, `Array.foldlM, `Array.foldr, `Array.foldrM,
  `Array.map, `Array.mapM, `Array.mapFinIdx, `Array.filter, `Array.filterMap, `Array.flatMap,
  `Array.reverse, `Array.append, `Array.instAppend, `Array.replicate, `Array.range,
  `Array.ofFn, `Array.toList, `Array.any, `Array.all, `Array.contains,
  `Array.extract, `Array.zipIdx, `Array.isEqv, `Array.forIn, `Array.forIn',
  `Array.find?, `Array.findIdx?, `Array.findIdx
]

private def forbiddenCostedOpVectorNames : List Name := [
  `Vector.foldl, `Vector.foldlM, `Vector.foldr, `Vector.foldrM,
  `Vector.map, `Vector.mapM, `Vector.mapFinIdx, `Vector.ofFn, `Vector.toList,
  `Vector.append, `Vector.reverse, `Vector.replicate, `Vector.any, `Vector.all,
  `Vector.contains, `Vector.isEqv, `Vector.forIn, `Vector.forIn',
  `Vector.find?, `Vector.findIdx?, `Vector.findIdx
]

private def forbiddenCostedOpOtherNames : List Name := [
  `ForIn.forIn, `Std.Range.forIn, `Nat.fold, `Nat.foldRev, `Nat.forM, `Nat.repeat,
  `Acorn.R2A2Cap.foldNat, `Acorn.R2A2Cap.foldNatRec, `Acorn.R2A2Cap.initRandomWeights,
  `Acorn.Poly.ActionMask.firstLegal, `Acorn.Poly.findLegal, `Acorn.Poly.findLegalFrom
]

public def forbiddenCostedOpLinearNames : List Name :=
  forbiddenCostedOpListNames ++ forbiddenCostedOpArrayNames ++
    forbiddenCostedOpVectorNames ++ forbiddenCostedOpOtherNames

public def legacyV2CostedLinearRatchet : List (Name × Name) := [
  (`Acorn.CompactTrunk.drawWeightsCosted, `List.toArray),
  (`Acorn.V2.AmortizedPlanner.learnAndPlanCosted, `List.replicate),
  (`Acorn.V2.SmdpOptionPlanner.smdpLearnAndPlanCosted, `List.replicate),
  (`Acorn.V2.Agent.stepPlannerNoPrevCosted, `List.replicate),
  (`Acorn.V2.Agent.stepPlannerNoPrevCosted, `Vector.ofFn),
  (`Acorn.V2.Agent.stepPlannerWithPrevCosted, `List.replicate),
  (`Acorn.V2.Agent.stepPlannerWithPrevCosted, `Vector.ofFn),
  (`Acorn.V2.Agent.stepPlannerWithPrevCosted, `Vector.replicate),
  (`Acorn.V2.Agent.updateTrunkAndRtuCosted, `Vector.ofFn),
  (`Acorn.V2.Agent.encodeAndRtuCosted, `Vector.ofFn),
  (`Acorn.V2.Agent.accumTokensCosted, `Vector.replicate),
  (`Acorn.V2.Agent.accumScalarsCosted, `Vector.replicate),
  (`Acorn.V2.LatentActionModel.stepCosted, `Acorn.V2.LatentActionModel.GvfDag.brecOn),
  (`Acorn.V2.LatentActionModel.stepCosted, `Acorn.V2.LatentActionModel.GvfDag.rec),
  (`Acorn.V2.SmdpOptionPlanner.smdpModelLearnCosted, `Acorn.V2.LatentActionModel.GvfDag.brecOn),
  (`Acorn.V2.SmdpOptionPlanner.smdpModelLearnCosted, `Acorn.V2.LatentActionModel.GvfDag.rec),
  (`Acorn.V2.Agent.defaultTrackEventCosted, `Nat.brecOn),
  (`Acorn.V2.Agent.plannerActionValuesCosted, `Nat.brecOn),
  (`Acorn.V2.Agent.stepPlannerNoPrevCosted, `Nat.brecOn),
  (`Acorn.V2.Agent.stepPlannerWithPrevCosted, `Nat.brecOn),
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

private def isLegacyV2CostedRatcheted (declName c : Name) : Bool :=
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

private def isEmptyListOnlyArrayCtor (c : Name) : Bool :=
  AcornArtifacts.nameEq c `List.toArray || AcornArtifacts.nameEq c `Array.mk

private def isGetElemOpName (c : Name) : Bool :=
  AcornArtifacts.nameEq c `GetElem.getElem ||
  AcornArtifacts.nameEq c `GetElem?.getElem? ||
  AcornArtifacts.nameEq c `GetElem?.getElem!

private def rootSegOf : Name → String
  | .str .anonymous s => s
  | .str p _ => rootSegOf p
  | _ => ""

private def lastSegOf : Name → String
  | .str _ s => s
  | _ => ""

private def nonRecursiveRecElims : List Name := [
  `Eq.rec, `Eq.ndrec, `Eq.recOn, `Eq.ndrecOn, `Eq.drec,
  `HEq.rec, `HEq.ndrec, `HEq.recOn, `HEq.ndrecOn,
  `False.rec, `Empty.rec, `PEmpty.rec,
  `And.rec, `Or.rec, `Exists.rec
]

public def isKernelRecursionEliminator (c : Name) : Bool :=
  if matchesLogicalName c `WellFounded.fix || matchesLogicalName c `WellFounded.Nat.fix ||
      matchesLogicalName c `WellFounded.fixF || matchesLogicalName c `WellFounded.Nat.fixF then
    true
  else
    let seg := lastSegOf (userNameOf c)
    let isElim := seg == "rec" || seg == "recOn" || seg == "brecOn" ||
      seg == "ndrec" || seg == "ndrecOn" || seg == "binductionOn"
    isElim && !nonRecursiveRecElims.any (AcornArtifacts.nameEq c ·)

private def isEnvKernelRecursionEliminator (env : Environment) (c : Name) : Bool :=
  if matchesLogicalName c `WellFounded.fix || matchesLogicalName c `WellFounded.Nat.fix ||
      matchesLogicalName c `WellFounded.fixF || matchesLogicalName c `WellFounded.Nat.fixF then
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

private def isEnvTagOp (env : Environment) (c : Name) : Bool :=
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
          | some (.inductInfo _) => env.getModuleIdxFor? c == env.getModuleIdxFor? p
          | _ => false
      else
        false
    | _ => false

private def isAllowedO1NatIntWordInst (s : String) : Bool :=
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

private def isAllowedO1UInt8To32Inst (s : String) : Bool :=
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

private def isAllowedO1UInt32Inst (s : String) : Bool :=
  match s with
  | "instAddUInt32" | "instSubUInt32" | "instMulUInt32" | "instDivUInt32" | "instModUInt32" |
    "instNegUInt32" | "instAndOpUInt32" | "instOrOpUInt32" | "instXorOpUInt32" |
    "instShiftLeftUInt32" | "instShiftRightUInt32" | "instComplementUInt32" | "instLTUInt32" |
    "instLEUInt32" | "instDecLtUInt32" | "instDecLeUInt32" | "instMinUInt32" | "instMaxUInt32" |
    "instInhabitedUInt32" | "instBEqUInt32" | "instDecidableEqUInt32" |
    "instLinearOrderPackageUInt32" => true
  | _ => false

private def isAllowedO1UInt64USizeInst (s : String) : Bool :=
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

private def isAllowedO1SignedAndFloatWordInst (s : String) : Bool :=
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

private def isAllowedO1ScalarMiscInst (s : String) : Bool :=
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

private def isAllowedO1WordInstName (s : String) : Bool :=
  isAllowedO1NatIntWordInst s || isAllowedO1UInt8To32Inst s ||
  isAllowedO1UInt32Inst s || isAllowedO1UInt64USizeInst s ||
  isAllowedO1SignedAndFloatWordInst s || isAllowedO1ScalarMiscInst s

private def isAllowedO1CoreName (c : Name) : Bool :=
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

private def isAllowedO1NatSeg (s : String) : Bool :=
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

private def isAllowedO1IntSeg (s : String) : Bool :=
  match s with
  | "add" | "sub" | "mul" | "ediv" | "emod" | "tdiv" | "tmod" | "fdiv" | "fmod" | "neg" |
    "natAbs" | "toNat" | "ofNat" | "negSucc" | "decEq" | "decLt" | "decLe" | "ble" |
    "blt" | "beq" | "min" | "max" | "toUInt8" | "toUInt16" | "toUInt32" | "toUInt64" |
    "toUSize" | "instAdd" | "instSub" | "instMul" | "instDiv" | "instMod" | "instNeg" |
    "instNegInt" | "instLT" | "instLE" | "instDecidableEq" | "instDecidableLt" |
    "instDecidableLe" | "instBEq" | "instMin" | "instMax" | "instOfNat" | "instInhabited" |
    "instOrd" => true
  | _ => false

private def isAllowedO1UIntArithSeg (s : String) : Bool :=
  match s with
  | "ofNat" | "ofNatCore" | "ofNatTruncate" | "toNat" | "toBitVec" | "ofBitVec" |
    "toUInt8" | "toUInt16" | "toUInt32" | "toUInt64" | "toUSize" |
    "toInt8" | "toInt16" | "toInt32" | "toInt64" | "toISize" | "toFloat" | "toFloat32" |
    "add" | "sub" | "mul" | "div" | "mod" | "neg" | "land" | "lor" | "xor" |
    "shiftLeft" | "shiftRight" | "complement" | "log2" | "lt" | "le" | "decLt" | "decLe" |
    "decEq" | "beq" | "blt" | "ble" | "min" | "max" | "compare" | "size" => true
  | _ => false

private def isAllowedO1UIntInstSeg (s : String) : Bool :=
  match s with
  | "instAdd" | "instSub" | "instMul" | "instDiv" | "instMod" | "instNeg" |
    "instAndOp" | "instOrOp" | "instXorOp" | "instShiftLeft" | "instShiftRight" |
    "instComplement" | "instLT" | "instLE" | "instDecLt" | "instDecLe" |
    "instDecidableLt" | "instDecidableLe" | "instDecidableEq" | "instBEq" |
    "instMin" | "instMax" | "instOrd" | "instOfNat" | "instInhabited" |
    "instLinearOrderPackage" => true
  | _ => false

private def isAllowedO1UIntSeg (s : String) : Bool :=
  isAllowedO1UIntArithSeg s || isAllowedO1UIntInstSeg s

private def isAllowedO1SIntArithSeg (s : String) : Bool :=
  match s with
  | "ofNat" | "ofInt" | "toInt" | "toNat" | "toBitVec" | "ofBitVec" |
    "toInt8" | "toInt16" | "toInt32" | "toInt64" | "toISize" |
    "toUInt8" | "toUInt16" | "toUInt32" | "toUInt64" | "toUSize" | "toFloat" | "toFloat32" |
    "add" | "sub" | "mul" | "div" | "tdiv" | "fdiv" | "ediv" | "mod" | "tmod" | "fmod" |
    "emod" | "neg" | "abs" | "land" | "lor" | "xor" | "shiftLeft" | "shiftRight" |
    "complement" | "lt" | "le" | "decLt" | "decLe" | "decEq" | "beq" | "blt" | "ble" |
    "min" | "max" | "compare" | "minValue" | "maxValue" => true
  | _ => false

private def isAllowedO1SIntSeg (s : String) : Bool :=
  isAllowedO1SIntArithSeg s || isAllowedO1UIntInstSeg s

private def isAllowedO1FloatOpSeg (s : String) : Bool :=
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

private def isAllowedO1FloatSeg (s : String) : Bool :=
  isAllowedO1FloatOpSeg s || isAllowedO1UIntInstSeg s

private def isAllowedO1FinOpSeg (s : String) : Bool :=
  match s with
  | "mk" | "val" | "ofNat" | "ofNat'" | "cast" | "castLT" | "castLE" | "castSucc" |
    "succ" | "pred" | "add" | "sub" | "mul" | "div" | "mod" | "land" | "lor" | "xor" |
    "shiftLeft" | "shiftRight" | "lt" | "le" | "decLt" | "decLe" | "decEq" | "beq" |
    "min" | "max" | "compare" | "rev" | "last" | "zero" | "succAbove" | "predAbove" |
    "instGetElemFinVal" | "instGetElem?FinVal" => true
  | _ => false

private def isAllowedO1FinSeg (s : String) : Bool :=
  isAllowedO1FinOpSeg s || isAllowedO1UIntInstSeg s

private def isAllowedO1BitVecOpSeg (s : String) : Bool :=
  match s with
  | "ofNat" | "ofFin" | "ofInt" | "toNat" | "toFin" | "toInt" | "getLsbD" | "getMsbD" |
    "getElem" | "add" | "sub" | "mul" | "udiv" | "umod" | "sdiv" | "srem" | "smod" |
    "neg" | "abs" | "and" | "or" | "xor" | "not" | "shiftLeft" | "ushiftRight" |
    "sshiftRight" | "rotateLeft" | "rotateRight" | "zeroExtend" | "signExtend" |
    "setWidth" | "truncate" | "extractLsb" | "extractLsb'" | "append" | "cast" |
    "ult" | "ule" | "slt" | "sle" | "beq" | "decEq" | "allOnes" | "zero" => true
  | _ => false

private def isAllowedO1BitVecSeg (s : String) : Bool :=
  isAllowedO1BitVecOpSeg s || isAllowedO1UIntInstSeg s

private def isAllowedO1ArraySeg (s : String) : Bool :=
  match s with
  | "size" | "uget" | "get" | "getInternal" | "getD" | "get!" | "get?" |
    "set" | "set!" | "setIfInBounds" | "uset" | "push" | "pop" |
    "swap" | "swapAt" | "swapIfInBounds" | "empty" | "mkEmpty" |
    "emptyWithCapacity" | "isEmpty" | "back?" | "back!" |
    "instGetElemNatLtSize" | "instGetElem?NatLtSize" |
    "instGetElemNatLtSizeBool" | "instInhabited" => true
  | _ => false

private def isAllowedO1VectorSeg (s : String) : Bool :=
  match s with
  | "size" | "get" | "getD" | "get?" | "set" | "setIfInBounds" |
    "push" | "pop" | "empty" | "mkEmpty" | "toArray" |
    "instGetElemNatLt" | "instGetElem?NatLt" => true
  | _ => false

private def isAllowedO1ByteArraySeg (s : String) : Bool :=
  match s with
  | "size" | "get!" | "uget" | "get" | "get?" | "set!" | "set" | "push" |
    "empty" | "mkEmpty" | "emptyWithCapacity" | "isEmpty" |
    "instGetElemNatLtSize" | "instGetElem?NatLtSize" | "instInhabited" => true
  | _ => false

private def isAllowedO1ListSeg (s : String) : Bool :=
  match s with
  | "isEmpty" | "head?" | "tail" | "tail?" | "instInhabited" => true
  | _ => false

public def isAllowedO1ExternalOp (c : Name) : Bool :=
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

public def isForbiddenCostedOpLinearName (c : Name) : Bool :=
  let bucket := match rootSegOf (userNameOf c) with
    | "List" => forbiddenCostedOpListNames
    | "Array" => forbiddenCostedOpArrayNames
    | "Vector" => forbiddenCostedOpVectorNames
    | _ => forbiddenCostedOpOtherNames
  bucket.any (matchesLogicalName c ·)

public def safeCostedOpGetElemContainers : List (Name × Nat) := [
  (`Array, 1),
  (`Vector, 2),
  (`ByteArray, 0),
  (`Subarray, 1),
  (`BitVec, 1)
]

private def safeCostedOpGetElemContainerArity? (c : Name) : Option Nat :=
  (safeCostedOpGetElemContainers.find? fun (n, _) => AcornArtifacts.nameEq n c).map Prod.snd

public def safeNonCostedBaseFunctorArities : List (Name × Nat) := [
  (`Option, 0), (`Id, 0), (`IO, 0), (`List, 0), (`Array, 0), (`Task, 0), (`BaseIO, 0),
  (`Std.Async.Async, 0), (`Std.Async.BaseAsync, 0),
  (`Except, 1), (`EIO, 1), (`StateM, 1), (`Std.Async.EAsync, 1),
  (`EST, 2), (`EStateM, 2)
]

public def safeNonCostedBaseFunctors : List Name :=
  safeNonCostedBaseFunctorArities.map Prod.fst

public def safeNonCostedTransformerFunctorArities : List (Name × Nat) := [
  (`OptionT, 1), (`ExceptT, 2), (`StateT, 2), (`ReaderT, 2), (`StateRefT', 3)
]

public def safeNonCostedTransformerFunctors : List Name :=
  safeNonCostedTransformerFunctorArities.map Prod.fst

private def safeNonCostedBaseFunctorArity? (c : Name) : Option Nat :=
  (safeNonCostedBaseFunctorArities.find? fun (n, _) => AcornArtifacts.nameEq n c).map Prod.snd

private def safeNonCostedTransformerFunctorArity? (c : Name) : Option Nat :=
  (safeNonCostedTransformerFunctorArities.find? fun (n, _) => AcornArtifacts.nameEq n c).map Prod.snd

private def appHeadAndArgsAux : Lean.Expr → List Lean.Expr → Lean.Expr × List Lean.Expr
  | .mdata _ inner, acc => appHeadAndArgsAux inner acc
  | .app fn arg, acc => appHeadAndArgsAux fn (arg :: acc)
  | head, acc => (head, acc)

private def appHeadAndArgs (e : Lean.Expr) : Lean.Expr × List Lean.Expr :=
  appHeadAndArgsAux e []

private def stripMData : Lean.Expr → Lean.Expr
  | .mdata _ inner => stripMData inner
  | e => e

private def isEmptyListExpr (e : Lean.Expr) : Bool :=
  match (appHeadAndArgs (stripMData e)).1 with
  | .const c _ => AcornArtifacts.nameEq c `List.nil
  | _ => false

private def exprHasLooseBVar (idx : Nat) : Lean.Expr → Bool
  | .bvar i => i == idx
  | .mdata _ inner => exprHasLooseBVar idx inner
  | .proj _ _ s => exprHasLooseBVar idx s
  | .app fn arg => exprHasLooseBVar idx fn || exprHasLooseBVar idx arg
  | .lam _ ty body _ => exprHasLooseBVar idx ty || exprHasLooseBVar (idx + 1) body
  | .forallE _ ty body _ => exprHasLooseBVar idx ty || exprHasLooseBVar (idx + 1) body
  | .letE _ ty val body _ =>
    exprHasLooseBVar idx ty || exprHasLooseBVar idx val || exprHasLooseBVar (idx + 1) body
  | _ => false

private def peelEtaFunctor? (e : Lean.Expr) : Option Lean.Expr :=
  match stripMData e with
  | .lam _ _ body _ =>
    match stripMData body with
    | .app fn arg =>
      match stripMData arg with
      | .bvar 0 => if exprHasLooseBVar 0 fn then none else some fn
      | _ => none
    | _ => none
  | other => some other

private def exprMentionsCostedConstAux (lookupDef? : Name → Option Lean.Expr) :
    Nat → Nat → List Name → Lean.Expr → Bool
  | _, 0, _, _ => true
  | unfoldFuel, walkFuel + 1, visited, e =>
    match e with
    | .mdata _ inner => exprMentionsCostedConstAux lookupDef? unfoldFuel walkFuel visited inner
    | .const c _ =>
      if isCostedTypeName c || isCostedMkName c || isCostedPureName c || isCostedInstPureName c then
        true
      else if visited.any (AcornArtifacts.nameEq · c) then false
      else
        match lookupDef? c with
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

private def exprMentionsCostedConst (lookupDef? : Name → Option Lean.Expr)
    (unfoldFuel : Nat) (visited : List Name) (e : Lean.Expr) : Bool :=
  exprMentionsCostedConstAux lookupDef? unfoldFuel 2048 visited e

private def peelLeadingLams : Nat → Lean.Expr → Option Lean.Expr
  | 0, e => some (stripMData e)
  | n + 1, e =>
    match stripMData e with
    | .lam _ _ body _ => peelLeadingLams n body
    | _ => none

public inductive InductLookup where
  | nonInduct
  | propHead
  | induct (isProp : Bool) (numParams : Nat) (ctorFields : List (List Lean.Expr))

private def liftBVars (minDepth delta : Nat) : Lean.Expr → Lean.Expr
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

private def substBVarsAt (numSubst : Nat) (args : List Lean.Expr) (shiftOuter : Bool) :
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

private def isKnownNonCostedPropOrBoolHead (c : Name) : Bool :=
  AcornArtifacts.nameEq c `Eq || AcornArtifacts.nameEq c `HEq ||
  AcornArtifacts.nameEq c `And || AcornArtifacts.nameEq c `Or ||
  AcornArtifacts.nameEq c `Not || AcornArtifacts.nameEq c `Ne ||
  AcornArtifacts.nameEq c `True || AcornArtifacts.nameEq c `False ||
  AcornArtifacts.nameEq c `Exists || AcornArtifacts.nameEq c `Iff ||
  AcornArtifacts.nameEq c `Decidable || AcornArtifacts.nameEq c `Acc ||
  AcornArtifacts.nameEq c `Nonempty || AcornArtifacts.nameEq c `Subsingleton ||
  AcornArtifacts.nameEq c `SizeOf

private def peelMaxLams : Nat → Lean.Expr → Nat × Lean.Expr
  | 0, e => (0, stripMData e)
  | n + 1, e =>
    match stripMData e with
    | .lam _ _ body _ =>
      let (k, inner) := peelMaxLams n body
      (k + 1, inner)
    | other => (0, other)

private def levelLeOne : Level → Bool
  | .zero => true
  | .succ .zero => true
  | .max l1 l2 => levelLeOne l1 && levelLeOne l2
  | .imax l1 l2 => l2 == .zero || (levelLeOne l1 && levelLeOne l2)
  | _ => false

private def subtypeValSortResult? (c : Name) (args : List Lean.Expr) : Option Bool :=
  if AcornArtifacts.nameEq c `Subtype.val then
    match args with
    | [tyArg, _, _] =>
      match stripMData tyArg with
      | .sort l => some (!levelLeOne l.normalize)
      | _ => none
    | _ => none
  else none

private def exprMentionsNonPropSortAux (lookupTypeDef? : Name → Option Lean.Expr)
    (lookupInductInfo? : Name → Option InductLookup) :
    Nat → List Name → Lean.Expr → Bool
  | 0, _, _ => false
  | fuel + 1, visited, e =>
    match stripMData e with
    | .sort .zero => false
    | .sort _ => true
    | .forallE _ _ body _ =>
      exprMentionsNonPropSortAux lookupTypeDef? lookupInductInfo? fuel visited body
    | .lam _ _ body _ =>
      exprMentionsNonPropSortAux lookupTypeDef? lookupInductInfo? fuel visited body
    | .letE _ _ val body _ =>
      exprMentionsNonPropSortAux lookupTypeDef? lookupInductInfo? fuel visited
        (substBVarsAt 1 [val] true 0 body)
    | core =>
      let (head, args) := appHeadAndArgs core
      match head with
      | .const c _ =>
        if isKnownNonCostedPropOrBoolHead c then false
        else
          match subtypeValSortResult? c args with
          | some b => b
          | none =>
            match lookupTypeDef? c with
            | some body =>
              let (k, inner) := peelMaxLams args.length body
              let isProjBVar := match inner with | .bvar _ => true | _ => false
              if !isProjBVar && visited.any (AcornArtifacts.nameEq · c) then false
              else
                let inst := if k == 0 then inner else substBVarsAt k (args.take k) true 0 inner
                let reduced := (args.drop k).foldl Lean.Expr.app inst
                let visited' := if isProjBVar then visited else c :: visited
                exprMentionsNonPropSortAux lookupTypeDef? lookupInductInfo? fuel visited' reduced
            | none =>
              match lookupInductInfo? c with
              | some .propHead => false
              | some (.induct isProp numParams ctorFields) =>
                if isProp then false
                else if args.any
                    (exprMentionsNonPropSortAux lookupTypeDef? lookupInductInfo? fuel visited) then
                  true
                else if visited.any (AcornArtifacts.nameEq · c) then false
                else
                  let paramArgs := args.take numParams
                  ctorFields.any fun fields =>
                    (fields.zipIdx).any fun (fTy, j) =>
                      let instTy :=
                        if numParams == 0 || paramArgs.isEmpty then fTy
                        else substBVarsAt numParams paramArgs false j fTy
                      exprMentionsNonPropSortAux lookupTypeDef? lookupInductInfo? fuel
                        (c :: visited) instTy
              | _ =>
                args.any (exprMentionsNonPropSortAux lookupTypeDef? lookupInductInfo? fuel visited)
      | .lam _ _ _ _ =>
        if args.isEmpty then false
        else
          let (k, inner) := peelMaxLams args.length head
          let inst := substBVarsAt k (args.take k) true 0 inner
          let reduced := (args.drop k).foldl Lean.Expr.app inst
          exprMentionsNonPropSortAux lookupTypeDef? lookupInductInfo? fuel visited reduced
      | .letE _ _ val body _ =>
        let inst := substBVarsAt 1 [val] true 0 body
        exprMentionsNonPropSortAux lookupTypeDef? lookupInductInfo? fuel visited
          (args.foldl Lean.Expr.app inst)
      | .proj _ _ s =>
        exprMentionsNonPropSortAux lookupTypeDef? lookupInductInfo? fuel visited s ||
          args.any (exprMentionsNonPropSortAux lookupTypeDef? lookupInductInfo? fuel visited)
      | _ => false

private def typeReturnsCostedAux (lookupTypeDef? : Name → Option Lean.Expr)
    (lookupInductInfo? : Name → Option InductLookup) (fuelDefault checkExistential : Bool) :
    Nat → Nat → List (Name × List Bool) → List Nat → Lean.Expr → Bool
  | _, 0, _, _, _ => fuelDefault
  | unfoldFuel, walkFuel + 1, visited, existTypeVars, e =>
    match stripMData e with
    | .forallE _ _ body _ =>
      let exist' := if existTypeVars.isEmpty then [] else existTypeVars.map (· + 1)
      typeReturnsCostedAux lookupTypeDef? lookupInductInfo? fuelDefault checkExistential unfoldFuel
        walkFuel visited exist' body
    | .lam _ _ body _ =>
      let exist' := if existTypeVars.isEmpty then [] else existTypeVars.map (· + 1)
      typeReturnsCostedAux lookupTypeDef? lookupInductInfo? fuelDefault checkExistential unfoldFuel
        walkFuel visited exist' body
    | .letE _ _ val body _ =>
      if unfoldFuel == 0 then fuelDefault
      else
        typeReturnsCostedAux lookupTypeDef? lookupInductInfo? fuelDefault checkExistential
          (unfoldFuel - 1) walkFuel visited existTypeVars (substBVarsAt 1 [val] true 0 body)
    | core =>
      let (head, args) := appHeadAndArgs core
      match head with
      | .const c _ =>
        if isCostedTypeName c then true
        else if isKnownNonCostedPropOrBoolHead c then false
        else if AcornArtifacts.nameEq c `Subtype || AcornArtifacts.nameEq c `Vector then
          match args with
          | a :: _ =>
            typeReturnsCostedAux lookupTypeDef? lookupInductInfo? fuelDefault checkExistential
              unfoldFuel walkFuel visited existTypeVars a
          | [] => false
        else
          match lookupTypeDef? c with
          | some body =>
            let (k, inner) := peelMaxLams args.length body
            let isProjBVar := match inner with | .bvar _ => true | _ => false
            if !isProjBVar && visited.any (fun (n, _) => AcornArtifacts.nameEq n c) then false
            else if unfoldFuel == 0 then fuelDefault
            else
              let inst := if k == 0 then inner else substBVarsAt k (args.take k) true 0 inner
              let reduced := (args.drop k).foldl Lean.Expr.app inst
              let visited' := if isProjBVar then visited else (c, []) :: visited
              typeReturnsCostedAux lookupTypeDef? lookupInductInfo? fuelDefault checkExistential
                (unfoldFuel - 1) walkFuel visited' existTypeVars reduced
          | none =>
            match lookupInductInfo? c with
            | some .propHead => false
            | some .nonInduct =>
              if fuelDefault then
                args.any
                  (typeReturnsCostedAux lookupTypeDef? lookupInductInfo? fuelDefault
                    checkExistential unfoldFuel walkFuel visited existTypeVars)
              else if AcornArtifacts.nameEq c `PSigma.casesOn ||
                  AcornArtifacts.nameEq c `Sigma.casesOn ||
                  AcornArtifacts.nameEq c `Prod.casesOn ||
                  AcornArtifacts.nameEq c `PProd.casesOn then
                match args[4]? with
                | some branch =>
                  typeReturnsCostedAux lookupTypeDef? lookupInductInfo? fuelDefault
                    checkExistential unfoldFuel walkFuel visited existTypeVars branch
                | none => false
              else if AcornArtifacts.nameEq c `ite || AcornArtifacts.nameEq c `dite then
                match args[3]?, args[4]? with
                | some tBranch, some fBranch =>
                  typeReturnsCostedAux lookupTypeDef? lookupInductInfo? fuelDefault
                    checkExistential unfoldFuel walkFuel visited existTypeVars tBranch &&
                  typeReturnsCostedAux lookupTypeDef? lookupInductInfo? fuelDefault
                    checkExistential unfoldFuel walkFuel visited existTypeVars fBranch
                | _, _ => false
              else false
            | some (.induct isProp numParams ctorFields) =>
              if isProp then false
              else
                let paramArgs := args.take numParams
                let indexArgs := args.drop numParams
                if fuelDefault &&
                    indexArgs.any
                      (typeReturnsCostedAux lookupTypeDef? lookupInductInfo? fuelDefault
                        checkExistential unfoldFuel walkFuel visited existTypeVars) then
                  true
                else
                  let paramMask : List Bool :=
                    if numParams == 0 || paramArgs.isEmpty then []
                    else
                      paramArgs.map
                        (typeReturnsCostedAux lookupTypeDef? lookupInductInfo? fuelDefault
                          checkExistential unfoldFuel walkFuel visited existTypeVars)
                  if visited.any (fun (n, m) => AcornArtifacts.nameEq n c && m == paramMask) then
                    false
                  else if unfoldFuel == 0 then fuelDefault
                  else
                    let visited' := (c, paramMask) :: visited
                    ctorFields.any fun fields =>
                      let totalFields := fields.length
                      (fields.foldl (fun (acc : Nat × List Nat × Bool) fTy =>
                        let (j, ctorTypeIdxs, hit) := acc
                        if hit then (j + 1, ctorTypeIdxs, true)
                        else
                          let instTy :=
                            if numParams == 0 || paramArgs.isEmpty then fTy
                            else substBVarsAt numParams paramArgs false j fTy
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
                              instTy then
                            (j + 1, ctorTypeIdxs, true)
                          else
                            let ctorTypeIdxs' :=
                              if fuelDefault && checkExistential && j + 1 < totalFields &&
                                  exprMentionsNonPropSortAux lookupTypeDef? lookupInductInfo? 16
                                    [] instTy then
                                j :: ctorTypeIdxs
                              else ctorTypeIdxs
                            (j + 1, ctorTypeIdxs', false)) (0, [], false)).2.2
            | none =>
              args.any
                (typeReturnsCostedAux lookupTypeDef? lookupInductInfo? fuelDefault checkExistential
                  unfoldFuel walkFuel visited existTypeVars)
      | .lam _ _ _ _ =>
        if args.isEmpty then false
        else if unfoldFuel == 0 then fuelDefault
        else
          let (k, inner) := peelMaxLams args.length head
          let inst := substBVarsAt k (args.take k) true 0 inner
          let reduced := (args.drop k).foldl Lean.Expr.app inst
          typeReturnsCostedAux lookupTypeDef? lookupInductInfo? fuelDefault checkExistential
            (unfoldFuel - 1) walkFuel visited existTypeVars reduced
      | .letE _ _ val body _ =>
        if unfoldFuel == 0 then fuelDefault
        else
          let inst := substBVarsAt 1 [val] true 0 body
          let reduced := args.foldl Lean.Expr.app inst
          typeReturnsCostedAux lookupTypeDef? lookupInductInfo? fuelDefault checkExistential
            (unfoldFuel - 1) walkFuel visited existTypeVars reduced
      | .proj _ _ s =>
        fuelDefault &&
          (typeReturnsCostedAux lookupTypeDef? lookupInductInfo? fuelDefault checkExistential
              unfoldFuel walkFuel visited existTypeVars s ||
            args.any
              (typeReturnsCostedAux lookupTypeDef? lookupInductInfo? fuelDefault checkExistential
                unfoldFuel walkFuel visited existTypeVars))
      | .bvar i =>
        fuelDefault &&
          (existTypeVars.any (· == i) ||
            args.any
              (typeReturnsCostedAux lookupTypeDef? lookupInductInfo? fuelDefault checkExistential
                unfoldFuel walkFuel visited existTypeVars))
      | .fvar _ =>
        fuelDefault &&
          args.any
            (typeReturnsCostedAux lookupTypeDef? lookupInductInfo? fuelDefault checkExistential
              unfoldFuel walkFuel visited existTypeVars)
      | _ => false

public def typeReturnsCosted (lookupTypeDef? : Name → Option Lean.Expr)
    (lookupInductInfo? : Name → Option InductLookup) (e : Lean.Expr) : Bool :=
  typeReturnsCostedAux lookupTypeDef? lookupInductInfo? false false 32 2048 [] [] e

public def typeReturnsCostedConcreteFailClosed (lookupTypeDef? : Name → Option Lean.Expr)
    (lookupInductInfo? : Name → Option InductLookup) (e : Lean.Expr) : Bool :=
  typeReturnsCostedAux lookupTypeDef? lookupInductInfo? true false 32 2048 [] [] e

public def typeReturnsCostedFailClosed (lookupTypeDef? : Name → Option Lean.Expr)
    (lookupInductInfo? : Name → Option InductLookup) (e : Lean.Expr) : Bool :=
  typeReturnsCostedAux lookupTypeDef? lookupInductInfo? true true 32 2048 [] [] e

private def motiveDirectlyReturnsCostedAux (lookupTypeDef? : Name → Option Lean.Expr) :
    Nat → Nat → List Name → Lean.Expr → Bool
  | _, 0, _, _ => false
  | unfoldFuel, walkFuel + 1, visited, e =>
    match stripMData e with
    | .forallE _ _ body _ =>
      motiveDirectlyReturnsCostedAux lookupTypeDef? unfoldFuel walkFuel visited body
    | .lam _ _ body _ =>
      motiveDirectlyReturnsCostedAux lookupTypeDef? unfoldFuel walkFuel visited body
    | .letE _ _ val body _ =>
      if unfoldFuel == 0 then false
      else
        motiveDirectlyReturnsCostedAux lookupTypeDef? (unfoldFuel - 1) walkFuel visited
          (substBVarsAt 1 [val] true 0 body)
    | core =>
      let (head, args) := appHeadAndArgs core
      match head with
      | .const c _ =>
        if isCostedTypeName c then true
        else if AcornArtifacts.nameEq c `PSigma.casesOn ||
            AcornArtifacts.nameEq c `Sigma.casesOn ||
            AcornArtifacts.nameEq c `Prod.casesOn ||
            AcornArtifacts.nameEq c `PProd.casesOn then
          match args[4]? with
          | some branch =>
            motiveDirectlyReturnsCostedAux lookupTypeDef? unfoldFuel walkFuel visited branch
          | none => false
        else if AcornArtifacts.nameEq c `ite || AcornArtifacts.nameEq c `dite then
          match args[3]?, args[4]? with
          | some tBranch, some fBranch =>
            motiveDirectlyReturnsCostedAux lookupTypeDef? unfoldFuel walkFuel visited tBranch &&
            motiveDirectlyReturnsCostedAux lookupTypeDef? unfoldFuel walkFuel visited fBranch
          | _, _ => false
        else
          match lookupTypeDef? c with
          | some body =>
            let (k, inner) := peelMaxLams args.length body
            let isProjBVar := match inner with | .bvar _ => true | _ => false
            if !isProjBVar && visited.any (AcornArtifacts.nameEq · c) then false
            else if unfoldFuel == 0 then false
            else
              let inst := if k == 0 then inner else substBVarsAt k (args.take k) true 0 inner
              let reduced := (args.drop k).foldl Lean.Expr.app inst
              let visited' := if isProjBVar then visited else c :: visited
              motiveDirectlyReturnsCostedAux lookupTypeDef? (unfoldFuel - 1) walkFuel visited'
                reduced
          | none => false
      | .lam _ _ _ _ =>
        if args.isEmpty || unfoldFuel == 0 then false
        else
          let (k, inner) := peelMaxLams args.length head
          let inst := substBVarsAt k (args.take k) true 0 inner
          let reduced := (args.drop k).foldl Lean.Expr.app inst
          motiveDirectlyReturnsCostedAux lookupTypeDef? (unfoldFuel - 1) walkFuel visited reduced
      | .letE _ _ val body _ =>
        if unfoldFuel == 0 then false
        else
          let inst := substBVarsAt 1 [val] true 0 body
          let reduced := args.foldl Lean.Expr.app inst
          motiveDirectlyReturnsCostedAux lookupTypeDef? (unfoldFuel - 1) walkFuel visited reduced
      | _ => false

public def motiveDirectlyReturnsCosted (lookupTypeDef? : Name → Option Lean.Expr)
    (e : Lean.Expr) : Bool :=
  motiveDirectlyReturnsCostedAux lookupTypeDef? 32 2048 [] e

private def functorIsSafeNonCostedAux (lookupDef? : Name → Option Lean.Expr) :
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
        | .const c _ =>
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
                match lookupDef? c with
                | some body =>
                  let (k, inner) := peelMaxLams args.length body
                  let inst := if k == 0 then inner else substBVarsAt k (args.take k) true 0 inner
                  let reduced := (args.drop k).foldl Lean.Expr.app inst
                  functorIsSafeNonCostedAux lookupDef? fuel (c :: visited) reduced
                | none => false
        | _ => false

public def functorIsSafeNonCosted (lookupDef? : Name → Option Lean.Expr) (e : Lean.Expr) : Bool :=
  functorIsSafeNonCostedAux lookupDef? 32 [] e

private def containerIsSafeGetElemAux (lookupDef? : Name → Option Lean.Expr) :
    Nat → List Name → Lean.Expr → Bool
  | 0, _, _ => false
  | fuel + 1, visited, e =>
    let (head, args) := appHeadAndArgs (stripMData e)
    match head with
    | .const c _ =>
      match safeCostedOpGetElemContainerArity? c with
      | some expectedArity => args.length == expectedArity
      | none =>
        if visited.any (AcornArtifacts.nameEq · c) then false
        else
          match lookupDef? c with
          | some body =>
            match peelLeadingLams args.length body with
            | some inner => containerIsSafeGetElemAux lookupDef? fuel (c :: visited) inner
            | none => false
          | none => false
    | _ => false

public def containerIsSafeGetElem (lookupDef? : Name → Option Lean.Expr) (e : Lean.Expr) : Bool :=
  containerIsSafeGetElemAux lookupDef? 16 [] e

private inductive LocalBinding where
  | param (ty : Lean.Expr)
  | bound (id : Nat) (ty : Lean.Expr) (val : Lean.Expr) (env : List LocalBinding)

private def localBindingType? (env : List LocalBinding) (idx : Nat) : Option Lean.Expr :=
  match env.drop idx with
  | .param ty :: _ => some ty
  | .bound _ ty _ _ :: _ => some ty
  | [] => none

private structure OpCheckState where
  checkedDefs : List (Name × Nat) := []
  checkedLets : List Nat := []
  nextLetId : Nat := 0

public inductive ArgRole where
  | erased
  | costed
  | polyParams (typeArgIdxs : List Nat)
  | value
  deriving BEq, Repr

public structure DeclArgSpec where
  retIsProp : Bool
  retIsPropType : Bool
  retReturnsCosted : Bool
  paramRoles : List ArgRole

private def argSpecFromPropMask (propArgMask? : Name → Option (Bool × List Bool))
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

private def erasedCastArgSpec? (c : Name) : Option DeclArgSpec :=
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

private def fallbackArgSpec (c : Name) : Option DeclArgSpec :=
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

public def isAllowedSyntheticExternal (c : Name) : Bool :=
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

private def forallLeadArity : Lean.Expr → Nat
  | .mdata _ inner => forallLeadArity inner
  | .forallE _ _ body _ => 1 + forallLeadArity body
  | _ => 0

private def nthForallDomain? : Nat → Lean.Expr → Option Lean.Expr
  | 0, .forallE _ dom _ _ => some dom
  | n + 1, .forallE _ _ body _ => nthForallDomain? n body
  | n, .mdata _ inner => nthForallDomain? n inner
  | _, _ => none

public def isNonRecursiveRecAppWith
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

private def isEnvNonRecursiveRecApp (env : Environment) (c : Name)
    (args : List Lean.Expr) : Bool :=
  let lookupRec? : Name → Option (Nat × Nat × Nat × Lean.Expr × List Nat) := fun n =>
    match env.find? n with
    | some (.recInfo rv) =>
      some (rv.all.length, rv.numParams + rv.numMotives, rv.numMinors, rv.type,
        rv.rules.map (·.nfields))
    | _ => none
  isNonRecursiveRecAppWith lookupRec? c args

private def syntheticRecMotiveIdxs? (c : Name) : Option (List Nat) :=
  if AcornArtifacts.nameEq c `Nat.rec || AcornArtifacts.nameEq c `Nat.recOn ||
      AcornArtifacts.nameEq c `Nat.brecOn then
    some [0]
  else if AcornArtifacts.nameEq c `List.rec || AcornArtifacts.nameEq c `List.recOn ||
      AcornArtifacts.nameEq c `List.brecOn ||
      AcornArtifacts.nameEq c `WellFounded.fix || AcornArtifacts.nameEq c `WellFounded.Nat.fix then
    some [1]
  else if AcornArtifacts.nameEq c `WellFounded.fixF ||
      AcornArtifacts.nameEq c `Acc.rec || AcornArtifacts.nameEq c `Acc.ndrec ||
      AcornArtifacts.nameEq c `Acc.ndrecOn then
    some [2]
  else none

private def envRecMotiveIdxs? (env : Environment) (c : Name) : Option (List Nat) :=
  if AcornArtifacts.nameEq c `WellFounded.fix || AcornArtifacts.nameEq c `WellFounded.Nat.fix then
    some [1]
  else if AcornArtifacts.nameEq c `WellFounded.fixF ||
      AcornArtifacts.nameEq c `Acc.ndrec || AcornArtifacts.nameEq c `Acc.ndrecOn then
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

private def isAllowedEnvExternal (env : Environment) (c : Name) : Bool :=
  if isEnvKernelRecursionEliminator env c || isEmptyListOnlyArrayCtor c || isGetElemOpName c ||
      isCostedValName c || isCostedMkName c || isCostedInstPureName c || isCostedElimName c then
    false
  else if isAllowedO1ExternalOp c then
    true
  else if Lean.isCasesOnRecursor env c || Lean.isNoConfusion env c || isEnvTagOp env c then
    true
  else if env.isProjectionFn c then
    true
  else
    match env.find? c with
    | some (.inductInfo _) => true
    | some (.ctorInfo _) => true
    | some (.thmInfo _) => true
    | some (.recInfo _) => !isEnvKernelRecursionEliminator env c
    | _ => Lean.isRecOnRecursor env c && !isEnvKernelRecursionEliminator env c

private def isErasedTypeTermAux (argSpec? : Name → Option DeclArgSpec) :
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

private def isErasedTypeTerm (argSpec? : Name → Option DeclArgSpec) (e : Lean.Expr) : Bool :=
  isErasedTypeTermAux argSpec? 16 e

private def forallReturnType : Lean.Expr → Lean.Expr
  | .mdata _ inner => forallReturnType inner
  | .forallE _ _ body _ => forallReturnType body
  | other => other

private def resolveArgRole (typeReturnsCostedFn : Lean.Expr → Bool)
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

private def typeUsesBVarAux (lookupTypeDef? : Name → Option Lean.Expr) :
    Nat → List Name → Nat → Lean.Expr → Bool
  | 0, _, idx, e => exprHasLooseBVar idx e
  | fuel + 1, visited, idx, e =>
    match stripMData e with
    | .bvar i => i == idx
    | .forallE _ _ body _ => typeUsesBVarAux lookupTypeDef? fuel visited (idx + 1) body
    | .lam _ _ body _ => typeUsesBVarAux lookupTypeDef? fuel visited (idx + 1) body
    | .letE _ _ val body _ =>
      typeUsesBVarAux lookupTypeDef? fuel visited idx (substBVarsAt 1 [val] true 0 body)
    | core =>
      let (head, args) := appHeadAndArgs core
      match head with
      | .const c _ =>
        match lookupTypeDef? c with
        | some body =>
          if visited.any (AcornArtifacts.nameEq · c) then false
          else
            let (k, inner) := peelMaxLams args.length body
            (args.zipIdx).any fun (a, j) =>
              let isUsed := if j < k then exprHasLooseBVar (k - 1 - j) inner else true
              isUsed && typeUsesBVarAux lookupTypeDef? fuel (c :: visited) idx a
        | none =>
          args.any (typeUsesBVarAux lookupTypeDef? fuel visited idx)
      | .lam _ _ _ _ =>
        if args.isEmpty then false
        else
          let (k, inner) := peelMaxLams args.length head
          let inst := substBVarsAt k (args.take k) true 0 inner
          let reduced := (args.drop k).foldl Lean.Expr.app inst
          typeUsesBVarAux lookupTypeDef? fuel visited idx reduced
      | .bvar i => i == idx || args.any (typeUsesBVarAux lookupTypeDef? fuel visited idx)
      | other =>
        exprHasLooseBVar idx other || args.any (typeUsesBVarAux lookupTypeDef? fuel visited idx)

private def isNonPropSortExprAux (lookupTypeDef? : Name → Option Lean.Expr) :
    Nat → List Name → Lean.Expr → Bool
  | 0, _, _ => false
  | fuel + 1, visited, e =>
    let core := stripMData (forallReturnType e)
    match core with
    | .sort .zero => false
    | .sort _ => true
    | .lam _ _ body _ => isNonPropSortExprAux lookupTypeDef? fuel visited body
    | .letE _ _ val body _ =>
      isNonPropSortExprAux lookupTypeDef? fuel visited (substBVarsAt 1 [val] true 0 body)
    | _ =>
      let (head, args) := appHeadAndArgs core
      match head with
      | .lam _ _ _ _ =>
        if args.isEmpty then false
        else
          let (k, inner) := peelMaxLams args.length head
          let inst := substBVarsAt k (args.take k) true 0 inner
          let reduced := (args.drop k).foldl Lean.Expr.app inst
          isNonPropSortExprAux lookupTypeDef? fuel visited reduced
      | .const c _ =>
        match lookupTypeDef? c with
        | some body =>
          let (k, inner) := peelMaxLams args.length body
          let isProjBVar := match inner with | .bvar _ => true | _ => false
          if !isProjBVar && visited.any (AcornArtifacts.nameEq · c) then false
          else
            let inst := if k == 0 then inner else substBVarsAt k (args.take k) true 0 inner
            let reduced := (args.drop k).foldl Lean.Expr.app inst
            let visited' := if isProjBVar then visited else c :: visited
            isNonPropSortExprAux lookupTypeDef? fuel visited' reduced
        | none => false
      | _ => false

private inductive ExistLocal where
  | param (hasNonPropSort : Bool)
  | bound (hasNonPropSort : Bool) (val : Lean.Expr) (env : List ExistLocal)

private def existVarsOfLocalEnv (env : List ExistLocal) : List Nat :=
  (env.zipIdx).foldl (fun acc (entry, idx) =>
    let hasSort := match entry with
      | .param b => b
      | .bound b _ _ => b
    if hasSort then idx :: acc else acc) []

private def exprHasAnyBVar (vars : List Nat) (e : Lean.Expr) : Bool :=
  vars.any (exprHasLooseBVar · e)

private def witnessTypeMayReturnCostedAux (lookupTypeDef? : Name → Option Lean.Expr)
    (lookupInductInfo? : Name → Option InductLookup) :
    Nat → List Name → List Nat → Lean.Expr → Bool
  | 0, _, _, _ => true
  | fuel + 1, visited, existVars, e =>
    match stripMData e with
    | .sort .zero => false
    | .sort _ => true
    | .forallE _ dom body _ =>
      let domHasSort := exprHasAnyBVar existVars dom ||
        exprMentionsNonPropSortAux lookupTypeDef? lookupInductInfo? 16 [] dom
      let shifted := if existVars.isEmpty then [] else existVars.map (· + 1)
      let exist' := if domHasSort then 0 :: shifted else shifted
      witnessTypeMayReturnCostedAux lookupTypeDef? lookupInductInfo? fuel visited exist' body
    | .lam _ dom body _ =>
      let domHasSort := exprHasAnyBVar existVars dom ||
        exprMentionsNonPropSortAux lookupTypeDef? lookupInductInfo? 16 [] dom
      let shifted := if existVars.isEmpty then [] else existVars.map (· + 1)
      let exist' := if domHasSort then 0 :: shifted else shifted
      witnessTypeMayReturnCostedAux lookupTypeDef? lookupInductInfo? fuel visited exist' body
    | .letE _ _ val body _ =>
      witnessTypeMayReturnCostedAux lookupTypeDef? lookupInductInfo? fuel visited existVars
        (substBVarsAt 1 [val] true 0 body)
    | core =>
      let (head, args) := appHeadAndArgs core
      match head with
      | .const c _ =>
        if isCostedTypeName c then true
        else if isKnownNonCostedPropOrBoolHead c then false
        else
          match lookupTypeDef? c with
          | some body =>
            let (k, inner) := peelMaxLams args.length body
            let isProjBVar := match inner with | .bvar _ => true | _ => false
            if !isProjBVar && visited.any (AcornArtifacts.nameEq · c) then true
            else
              let inst := if k == 0 then inner else substBVarsAt k (args.take k) true 0 inner
              let reduced := (args.drop k).foldl Lean.Expr.app inst
              let visited' := if isProjBVar then visited else c :: visited
              witnessTypeMayReturnCostedAux lookupTypeDef? lookupInductInfo? fuel visited'
                existVars reduced
          | none =>
            match lookupInductInfo? c with
            | some .propHead => false
            | some (.induct _ _ _) =>
              typeReturnsCostedAux lookupTypeDef? lookupInductInfo? true true 32 2048 [] existVars
                core
            | _ => true
      | .lam _ _ _ _ =>
        if args.isEmpty then true
        else
          let (k, inner) := peelMaxLams args.length head
          let inst := substBVarsAt k (args.take k) true 0 inner
          let reduced := (args.drop k).foldl Lean.Expr.app inst
          witnessTypeMayReturnCostedAux lookupTypeDef? lookupInductInfo? fuel visited existVars
            reduced
      | .letE _ _ val body _ =>
        let inst := substBVarsAt 1 [val] true 0 body
        witnessTypeMayReturnCostedAux lookupTypeDef? lookupInductInfo? fuel visited existVars
          (args.foldl Lean.Expr.app inst)
      | _ => true

private def existentialBodyMayPackCostedAux (lookupTypeDef? : Name → Option Lean.Expr)
    (lookupInductInfo? : Name → Option InductLookup)
    (lookupCtorInfo? : Name → Option (Nat × Nat × List Lean.Expr))
    (lookupCasesOnInfo? : Name → Option (Nat × Nat))
    (lookupOpHelper? : Name → Option Lean.Expr) :
    Nat → List Name → List ExistLocal → Lean.Expr → Bool
  | 0, _, _, _ => true
  | fuel + 1, visited, localEnv, e =>
    match stripMData e with
    | .lam _ dom body _ =>
      let existVars := existVarsOfLocalEnv localEnv
      let domHasSort := exprHasAnyBVar existVars dom ||
        exprMentionsNonPropSortAux lookupTypeDef? lookupInductInfo? 16 [] dom
      existentialBodyMayPackCostedAux lookupTypeDef? lookupInductInfo? lookupCtorInfo?
        lookupCasesOnInfo? lookupOpHelper? fuel visited (.param domHasSort :: localEnv) body
    | .letE _ ty val body _ =>
      let existVars := existVarsOfLocalEnv localEnv
      let tyHasSort := exprHasAnyBVar existVars ty ||
        exprMentionsNonPropSortAux lookupTypeDef? lookupInductInfo? 16 [] ty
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
      | .const c _ =>
        match lookupCtorInfo? c with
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
                if isNonPropSortExprAux lookupTypeDef? 16 [] instTy then
                  witnessTypeMayReturnCostedAux lookupTypeDef? lookupInductInfo? 32 []
                    existVars fArg
                else if typeReturnsCostedAux lookupTypeDef? lookupInductInfo? true false 32 2048
                    [] existVars instTy then
                  true
                else if typeReturnsCostedAux lookupTypeDef? lookupInductInfo? true true 32 2048
                    [] existVars instTy then
                  existentialBodyMayPackCostedAux lookupTypeDef? lookupInductInfo? lookupCtorInfo?
                    lookupCasesOnInfo? lookupOpHelper? fuel visited localEnv fArg
                else if exprMentionsNonPropSortAux lookupTypeDef? lookupInductInfo? 16 [] instTy then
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
                match lookupOpHelper? c with
                | some body =>
                  let (k, inner) := peelMaxLams args.length body
                  let inst := if k == 0 then inner else substBVarsAt k (args.take k) true 0 inner
                  let reduced := (args.drop k).foldl Lean.Expr.app inst
                  let nextEnv := if args.isEmpty then [] else localEnv
                  existentialBodyMayPackCostedAux lookupTypeDef? lookupInductInfo? lookupCtorInfo?
                    lookupCasesOnInfo? lookupOpHelper? fuel (c :: visited) nextEnv reduced
                | none => true
      | _ => true

public def existentialBodyMayPackCosted (lookupTypeDef? : Name → Option Lean.Expr)
    (lookupInductInfo? : Name → Option InductLookup)
    (lookupCtorInfo? : Name → Option (Nat × Nat × List Lean.Expr))
    (lookupCasesOnInfo? : Name → Option (Nat × Nat))
    (lookupOpHelper? : Name → Option Lean.Expr) (val : Lean.Expr) : Bool :=
  existentialBodyMayPackCostedAux lookupTypeDef? lookupInductInfo? lookupCtorInfo?
    lookupCasesOnInfo? lookupOpHelper? 64 [] [] val

private def rolesFromFnTypeAux (lookupTypeDef? : Name → Option Lean.Expr)
    (typeReturnsCostedFn : Lean.Expr → Bool)
    (argSpec? : Name → Option DeclArgSpec) :
    Nat → Nat → List Nat → Lean.Expr → List ArgRole
  | 0, _, _, _ => []
  | n + 1, depth, tfDepths, ty =>
    match stripMData ty with
    | .forallE _ dom body _ =>
      let isEr := isErasedTypeTerm argSpec? dom
      let tfDepths' :=
        if isEr && isNonPropSortExprAux lookupTypeDef? 16 [] dom then depth :: tfDepths
        else tfDepths
      let role :=
        if isEr then ArgRole.erased
        else if typeReturnsCostedFn dom then ArgRole.costed
        else
          let polyIdxs := tfDepths.filter fun d =>
            typeUsesBVarAux lookupTypeDef? 16 [] (depth - 1 - d) dom
          if polyIdxs.isEmpty then ArgRole.value else ArgRole.polyParams polyIdxs
      role :: rolesFromFnTypeAux lookupTypeDef? typeReturnsCostedFn argSpec? n (depth + 1)
        tfDepths' body
    | core =>
      match (appHeadAndArgs core).1 with
      | .const c _ =>
        match lookupTypeDef? c with
        | some unfolded =>
          rolesFromFnTypeAux lookupTypeDef? typeReturnsCostedFn argSpec? n depth tfDepths unfolded
        | none => []
      | _ => []

private def rolesFromFnType (lookupTypeDef? : Name → Option Lean.Expr)
    (typeReturnsCostedFn : Lean.Expr → Bool)
    (argSpec? : Name → Option DeclArgSpec) (arity : Nat) (ty : Lean.Expr) : List ArgRole :=
  rolesFromFnTypeAux lookupTypeDef? typeReturnsCostedFn argSpec? arity 0 [] ty

private def checkCostedOpValueAux (lookupTypeDef? lookupOpHelper? : Name → Option Lean.Expr)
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
    | .const c _ => do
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
        return (st, false)
      match lookupOpHelper? c with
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
          (c :: activeDefs) [] false false false { st with checkedLets := [] } body
        let checkedDefs' :=
          if bodyCyc then st1.checkedDefs
          else (c, unfoldDepth) :: st1.checkedDefs
        let stOut : OpCheckState :=
          { checkedDefs := checkedDefs', checkedLets := savedLets, nextLetId := st1.nextLetId }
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

public def checkCostedOpValueAtDepth (lookupTypeDef? lookupOpHelper? : Name → Option Lean.Expr)
    (propArgMask? : Name → Option (Bool × List Bool))
    (unfoldDepth : Nat) (declName : Name) (e : Lean.Expr) : Except String Unit := do
  let _ ← checkCostedOpValueAux lookupTypeDef? lookupOpHelper?
    (argSpecFromPropMask propArgMask?) isKernelRecursionEliminator isAllowedSyntheticExternal
    (fun _ _ => false) declName unfoldDepth 512 [] [] false false false { nextLetId := 0 } e
  return ()

private def checkCostedOpValue (lookupTypeDef? lookupOpHelper? : Name → Option Lean.Expr)
    (argSpec? : Name → Option DeclArgSpec) (isRecElim isAllowedExternal : Name → Bool)
    (isNonRecRecApp : Name → List Lean.Expr → Bool)
    (declName : Name) (localEnv : List LocalBinding) (nextLetId : Nat)
    (e : Lean.Expr) : Except String Unit := do
  let _ ← checkCostedOpValueAux lookupTypeDef? lookupOpHelper? argSpec? isRecElim isAllowedExternal
    isNonRecRecApp declName 16 4096 [] localEnv false false false { nextLetId := nextLetId } e
  return ()

private def isCostedLibraryHead (c : Name) : Bool :=
  if AcornArtifacts.nameEq c `Bind.bind || AcornArtifacts.nameEq c `Pure.pure ||
      AcornArtifacts.nameEq c `Pure.mk || AcornArtifacts.nameEq c `Functor.map ||
      AcornArtifacts.nameEq c `Functor.mapConst || AcornArtifacts.nameEq c `Seq.seq ||
      AcornArtifacts.nameEq c `SeqLeft.seqLeft || AcornArtifacts.nameEq c `SeqRight.seqRight then
    true
  else
    match c with
    | .str (.str (.str .anonymous "Acorn") cls) s =>
      (cls == "CostedWith" || cls == "Costed") &&
      (s != "mk" && s != "val" && s != "instPure" && !isCostedElimName c)
    | _ => false

private def isDirectCostedInstPureApp (e : Lean.Expr) : Bool :=
  match appHeadAndArgs (stripMData e) with
  | (.const c _, [_]) => isCostedInstPureName c
  | _ => false

private structure HeadBetaResult where
  expr : Lean.Expr
  env : List LocalBinding
  remainingArgs : List (Lean.Expr × List LocalBinding)
  typeExprs : List (Lean.Expr × List LocalBinding)
  valExprs : List (Lean.Expr × Lean.Expr × List LocalBinding)
  nextLetId : Nat

private def isHeadReducible : Lean.Expr → Bool
  | .lam _ _ _ _ | .letE _ _ _ _ _ | .bvar _ => true
  | _ => false

private def reduceHeadAppAux (declName : Name) :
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

private def checkCostedExprAux (lookupTypeDef? : Name → Option Lean.Expr)
    (typeReturnsCostedFn functorSafeFn : Lean.Expr → Bool)
    (lookupOpHelper? : Name → Option Lean.Expr)
    (argSpec? : Name → Option DeclArgSpec) (isRecElim isAllowedExternal : Name → Bool)
    (isNonRecRecApp : Name → List Lean.Expr → Bool)
    (recMotiveIdxs? : Name → Option (List Nat))
    (bucket : ExecPackageBucket) (declName : Name) :
    Nat → Bool → Bool → Bool → Bool → Bool → Bool →
    List LocalBinding → Nat → Lean.Expr → Except String Unit
  | 0, _, _, _, _, _, _, _, _, _ =>
    throw (formatName declName ++ ": CostedWith expression audit depth exceeded")
  | exprFuel + 1, inCostedDecl, inCostedPos, allowBarePureHead, allowDirectInstPure,
      allowPureInstSpine, allowCostedOpHead, localEnv, nextLetId, e =>
    match e with
    | .bvar _ | .fvar _ | .mvar _ | .sort _ | .lit _ => .ok ()
    | .mdata _ inner =>
      checkCostedExprAux lookupTypeDef? typeReturnsCostedFn functorSafeFn lookupOpHelper? argSpec?
        isRecElim isAllowedExternal isNonRecRecApp recMotiveIdxs? bucket declName exprFuel
        inCostedDecl inCostedPos allowBarePureHead allowDirectInstPure allowPureInstSpine
        allowCostedOpHead localEnv nextLetId inner
    | .proj c _ s => do
      if inCostedDecl && isCostedTypeName c then
        throw (formatName declName ++
          ": forbidden CostedWith/Costed projection inside CostedWith declaration")
      checkCostedExprAux lookupTypeDef? typeReturnsCostedFn functorSafeFn lookupOpHelper? argSpec?
        isRecElim isAllowedExternal isNonRecRecApp recMotiveIdxs? bucket declName exprFuel
        inCostedDecl inCostedPos false false false false localEnv nextLetId s
    | .lam _ ty body _ => do
      checkCostedExprAux lookupTypeDef? typeReturnsCostedFn functorSafeFn lookupOpHelper? argSpec?
        isRecElim isAllowedExternal isNonRecRecApp recMotiveIdxs? bucket declName exprFuel false
        false false false false false localEnv nextLetId ty
      checkCostedExprAux lookupTypeDef? typeReturnsCostedFn functorSafeFn lookupOpHelper? argSpec?
        isRecElim isAllowedExternal isNonRecRecApp recMotiveIdxs? bucket declName exprFuel
        inCostedDecl inCostedPos false false false false (.param ty :: localEnv) nextLetId body
    | .forallE _ ty body _ => do
      checkCostedExprAux lookupTypeDef? typeReturnsCostedFn functorSafeFn lookupOpHelper? argSpec?
        isRecElim isAllowedExternal isNonRecRecApp recMotiveIdxs? bucket declName exprFuel false
        false false false false false localEnv nextLetId ty
      checkCostedExprAux lookupTypeDef? typeReturnsCostedFn functorSafeFn lookupOpHelper? argSpec?
        isRecElim isAllowedExternal isNonRecRecApp recMotiveIdxs? bucket declName exprFuel false
        false false false false false (.param ty :: localEnv) nextLetId body
    | .letE _ ty val body _ => do
      checkCostedExprAux lookupTypeDef? typeReturnsCostedFn functorSafeFn lookupOpHelper? argSpec?
        isRecElim isAllowedExternal isNonRecRecApp recMotiveIdxs? bucket declName exprFuel false
        false false false false false localEnv nextLetId ty
      let valMentionsCosted :=
        if inCostedDecl then typeReturnsCostedFn ty else false
      if inCostedDecl && !valMentionsCosted && !isErasedTypeTerm argSpec? ty then
        checkCostedOpValue lookupTypeDef? lookupOpHelper? argSpec? isRecElim isAllowedExternal
          isNonRecRecApp declName localEnv nextLetId val
      checkCostedExprAux lookupTypeDef? typeReturnsCostedFn functorSafeFn lookupOpHelper? argSpec?
        isRecElim isAllowedExternal isNonRecRecApp recMotiveIdxs? bucket declName exprFuel
        inCostedDecl (inCostedDecl && valMentionsCosted) false false false false localEnv nextLetId
        val
      checkCostedExprAux lookupTypeDef? typeReturnsCostedFn functorSafeFn lookupOpHelper? argSpec?
        isRecElim isAllowedExternal isNonRecRecApp recMotiveIdxs? bucket declName exprFuel
        inCostedDecl inCostedPos false false false false
        (.bound nextLetId ty val localEnv :: localEnv) (nextLetId + 1) body
    | .const c _ => do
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
        match lookupOpHelper? c with
        | some _ =>
          let retCosted := match argSpec? c <|> fallbackArgSpec c with
            | some spec => spec.retReturnsCosted
            | none => false
          unless retCosted do
            checkCostedOpValue lookupTypeDef? lookupOpHelper? argSpec? isRecElim
              isAllowedExternal isNonRecRecApp declName localEnv nextLetId (.const c [])
        | none =>
          let isKnownConst :=
            isCostedLibraryHead c ||
            isAllowedExternal c ||
            isLegacyV2CostedRatcheted declName c
          unless isKnownConst do
            throw (formatName declName ++ ": forbidden non-allowlisted external constant " ++
              formatName c ++ " in CostedWith position")
    | .app fn arg => do
      let atAppTop := !allowBarePureHead && !allowDirectInstPure &&
        !allowPureInstSpine && !allowCostedOpHead
      let betaRes? ←
        if !atAppTop then
          pure none
        else
          reduceHeadAppAux declName 32 (.app fn arg) localEnv [] [] [] nextLetId false false
      let appInfo? : Option (Lean.Expr × List LocalBinding ×
          List (Lean.Expr × List LocalBinding) × Nat) ←
        match betaRes? with
        | some res =>
          for (vE, vTy, vEnv) in res.valExprs do
            if isErasedTypeTerm argSpec? vTy then
              pure ()
            else if inCostedDecl && typeReturnsCostedFn vTy then
              checkCostedExprAux lookupTypeDef? typeReturnsCostedFn functorSafeFn lookupOpHelper?
                argSpec? isRecElim isAllowedExternal isNonRecRecApp recMotiveIdxs? bucket declName
                exprFuel inCostedDecl inCostedDecl false false false false vEnv res.nextLetId vE
            else
              if inCostedDecl then
                checkCostedOpValue lookupTypeDef? lookupOpHelper? argSpec? isRecElim
                  isAllowedExternal isNonRecRecApp declName vEnv res.nextLetId vE
              checkCostedExprAux lookupTypeDef? typeReturnsCostedFn functorSafeFn lookupOpHelper?
                argSpec? isRecElim isAllowedExternal isNonRecRecApp recMotiveIdxs? bucket declName
                exprFuel inCostedDecl false false false false false vEnv res.nextLetId vE
          for (te, teEnv) in res.typeExprs do
            checkCostedExprAux lookupTypeDef? typeReturnsCostedFn functorSafeFn lookupOpHelper?
              argSpec? isRecElim isAllowedExternal isNonRecRecApp recMotiveIdxs? bucket declName
              exprFuel false false false false false false teEnv res.nextLetId te
          let (rHead, rArgs) := appHeadAndArgs (stripMData res.expr)
          let combinedArgs := (rArgs.map (·, res.env)) ++ res.remainingArgs
          if inCostedDecl && inCostedPos then
            if combinedArgs.isEmpty then
              checkCostedExprAux lookupTypeDef? typeReturnsCostedFn functorSafeFn lookupOpHelper?
                argSpec? isRecElim isAllowedExternal isNonRecRecApp recMotiveIdxs? bucket declName
                exprFuel inCostedDecl inCostedPos false false false false res.env res.nextLetId
                res.expr
              return ()
            else
              pure (some (rHead, res.env, combinedArgs, res.nextLetId))
          else
            for (ra, raEnv) in res.remainingArgs do
              checkCostedExprAux lookupTypeDef? typeReturnsCostedFn functorSafeFn lookupOpHelper?
                argSpec? isRecElim isAllowedExternal isNonRecRecApp recMotiveIdxs? bucket declName
                exprFuel inCostedDecl false false false false false raEnv res.nextLetId ra
            match rHead with
            | .const c _ =>
              match costedCombinatorSpec? c with
              | some (arity, idxs) =>
                if combinedArgs.length == arity then
                  for idx in idxs do
                    if let some (valE, valEnv) := combinedArgs[idx]? then
                      checkCostedOpValue lookupTypeDef? lookupOpHelper? argSpec? isRecElim
                        isAllowedExternal isNonRecRecApp declName valEnv res.nextLetId valE
                else
                  throw (formatName declName ++
                    ": forbidden partially applied " ++ formatName c ++ " reference")
              | none =>
                if AcornArtifacts.nameEq c `Acorn.CostedWith.pure then
                  if bucket == .candidateExec then
                    throw (formatName declName ++
                      ": forbidden CostedWith.pure/Costed.pure in candidate module")
                  if combinedArgs.length == 3 then
                    if let some (valE, valEnv) := combinedArgs[2]? then
                      checkCostedOpValue lookupTypeDef? lookupOpHelper? argSpec? isRecElim
                        isAllowedExternal isNonRecRecApp declName valEnv res.nextLetId valE
                  else
                    throw (formatName declName ++
                      ": forbidden partially applied CostedWith.pure reference")
                else if AcornArtifacts.nameEq c `Acorn.Costed.pure then
                  if bucket == .candidateExec then
                    throw (formatName declName ++
                      ": forbidden CostedWith.pure/Costed.pure in candidate module")
                  if combinedArgs.length == 2 then
                    if let some (valE, valEnv) := combinedArgs[1]? then
                      checkCostedOpValue lookupTypeDef? lookupOpHelper? argSpec? isRecElim
                        isAllowedExternal isNonRecRecApp declName valEnv res.nextLetId valE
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
                        if let some (instE, instEnv) := combinedArgs[1]? then
                          unless isDirectCostedInstPureApp instE do
                            checkCostedOpValue lookupTypeDef? lookupOpHelper? argSpec? isRecElim
                              isAllowedExternal isNonRecRecApp declName instEnv res.nextLetId instE
                        if let some (valE, valEnv) := combinedArgs[3]? then
                          checkCostedOpValue lookupTypeDef? lookupOpHelper? argSpec? isRecElim
                            isAllowedExternal isNonRecRecApp declName valEnv res.nextLetId valE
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
            checkCostedExprAux lookupTypeDef? typeReturnsCostedFn functorSafeFn lookupOpHelper?
              argSpec? isRecElim isAllowedExternal isNonRecRecApp recMotiveIdxs? bucket declName
              exprFuel inCostedDecl false false false false allowHeadInRes res.env res.nextLetId
              res.expr
            return ()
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
        | .const c _ =>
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
          match lookupOpHelper? c with
          | some _ =>
            let retCosted := match argSpec? c <|> fallbackArgSpec c with
              | some spec => spec.retReturnsCosted
              | none => false
            unless retCosted do
              checkCostedOpValue lookupTypeDef? lookupOpHelper? argSpec? isRecElim
                isAllowedExternal isNonRecRecApp declName headEnv curNextLetId (.const c [])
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
                    checkCostedOpValue lookupTypeDef? lookupOpHelper? argSpec? isRecElim
                      isAllowedExternal isNonRecRecApp declName valEnv curNextLetId valE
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
                    checkCostedOpValue lookupTypeDef? lookupOpHelper? argSpec? isRecElim
                      isAllowedExternal isNonRecRecApp declName valEnv curNextLetId valE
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
                    checkCostedOpValue lookupTypeDef? lookupOpHelper? argSpec? isRecElim
                      isAllowedExternal isNonRecRecApp declName valEnv curNextLetId valE
                else
                  throw (formatName declName ++
                    ": forbidden partially applied CostedWith.pure reference")
              else if AcornArtifacts.nameEq c `Acorn.Costed.pure then
                if bucket == .candidateExec then
                  throw (formatName declName ++
                    ": forbidden CostedWith.pure/Costed.pure in candidate module")
                if pairedArgs.length == 2 then
                  if let some (valE, valEnv) := pairedArgs[1]? then
                    checkCostedOpValue lookupTypeDef? lookupOpHelper? argSpec? isRecElim
                      isAllowedExternal isNonRecRecApp declName valEnv curNextLetId valE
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
                  checkCostedOpValue lookupTypeDef? lookupOpHelper? argSpec? isRecElim
                    isAllowedExternal isNonRecRecApp declName argEnv curNextLetId argE
                checkCostedExprAux lookupTypeDef? typeReturnsCostedFn functorSafeFn lookupOpHelper?
                  argSpec? isRecElim isAllowedExternal isNonRecRecApp recMotiveIdxs? bucket
                  declName exprFuel inCostedDecl false false directInst false false argEnv
                  curNextLetId argE
              else if idx == 3 && safeF then
                let valIsCosted := match rawArgs[2]? with
                  | some aTy => typeReturnsCostedFn aTy
                  | none => false
                if valIsCosted then
                  checkCostedExprAux lookupTypeDef? typeReturnsCostedFn functorSafeFn
                    lookupOpHelper? argSpec? isRecElim isAllowedExternal isNonRecRecApp
                    recMotiveIdxs? bucket declName exprFuel inCostedDecl true false false false
                    false argEnv curNextLetId argE
                else
                  checkCostedOpValue lookupTypeDef? lookupOpHelper? argSpec? isRecElim
                    isAllowedExternal isNonRecRecApp declName argEnv curNextLetId argE
                  checkCostedExprAux lookupTypeDef? typeReturnsCostedFn functorSafeFn
                    lookupOpHelper? argSpec? isRecElim isAllowedExternal isNonRecRecApp
                    recMotiveIdxs? bucket declName exprFuel inCostedDecl false false false false
                    false argEnv curNextLetId argE
              else
                if idx != 3 then
                  checkCostedOpValue lookupTypeDef? lookupOpHelper? argSpec? isRecElim
                    isAllowedExternal isNonRecRecApp declName argEnv curNextLetId argE
                checkCostedExprAux lookupTypeDef? typeReturnsCostedFn functorSafeFn lookupOpHelper?
                  argSpec? isRecElim isAllowedExternal isNonRecRecApp recMotiveIdxs? bucket
                  declName exprFuel inCostedDecl false false false false false argEnv curNextLetId
                  argE
          else
            let roles := match argSpec? c <|> fallbackArgSpec c with
              | some spec => spec.paramRoles
              | none => []
            for ((argE, argEnv), idx) in pairedArgs.zipIdx do
              match resolveArgRole typeReturnsCostedFn roles rawArgs idx with
              | .erased => pure ()
              | .costed =>
                checkCostedExprAux lookupTypeDef? typeReturnsCostedFn functorSafeFn lookupOpHelper?
                  argSpec? isRecElim isAllowedExternal isNonRecRecApp recMotiveIdxs? bucket
                  declName exprFuel inCostedDecl true false false false false argEnv curNextLetId
                  argE
              | _ =>
                checkCostedOpValue lookupTypeDef? lookupOpHelper? argSpec? isRecElim
                  isAllowedExternal isNonRecRecApp declName argEnv curNextLetId argE
                checkCostedExprAux lookupTypeDef? typeReturnsCostedFn functorSafeFn lookupOpHelper?
                  argSpec? isRecElim isAllowedExternal isNonRecRecApp recMotiveIdxs? bucket
                  declName exprFuel inCostedDecl false false false false false argEnv curNextLetId
                  argE
        | .bvar bIdx =>
          let roles := match localBindingType? headEnv bIdx with
            | some bTy =>
              rolesFromFnType lookupTypeDef? typeReturnsCostedFn argSpec? pairedArgs.length bTy
            | none => []
          for ((argE, argEnv), idx) in pairedArgs.zipIdx do
            match resolveArgRole typeReturnsCostedFn roles rawArgs idx with
            | .erased => pure ()
            | .costed =>
              checkCostedExprAux lookupTypeDef? typeReturnsCostedFn functorSafeFn lookupOpHelper?
                argSpec? isRecElim isAllowedExternal isNonRecRecApp recMotiveIdxs? bucket declName
                exprFuel inCostedDecl true false false false false argEnv curNextLetId argE
            | _ =>
              checkCostedOpValue lookupTypeDef? lookupOpHelper? argSpec? isRecElim
                isAllowedExternal isNonRecRecApp declName argEnv curNextLetId argE
              checkCostedExprAux lookupTypeDef? typeReturnsCostedFn functorSafeFn lookupOpHelper?
                argSpec? isRecElim isAllowedExternal isNonRecRecApp recMotiveIdxs? bucket declName
                exprFuel inCostedDecl false false false false false argEnv curNextLetId argE
        | _ =>
          checkCostedExprAux lookupTypeDef? typeReturnsCostedFn functorSafeFn lookupOpHelper?
            argSpec? isRecElim isAllowedExternal isNonRecRecApp recMotiveIdxs? bucket declName
            exprFuel inCostedDecl true false false false false headEnv curNextLetId rHead
          for (argE, argEnv) in pairedArgs do
            checkCostedOpValue lookupTypeDef? lookupOpHelper? argSpec? isRecElim
              isAllowedExternal isNonRecRecApp declName argEnv curNextLetId argE
            checkCostedExprAux lookupTypeDef? typeReturnsCostedFn functorSafeFn lookupOpHelper?
              argSpec? isRecElim isAllowedExternal isNonRecRecApp recMotiveIdxs? bucket declName
              exprFuel inCostedDecl false false false false false argEnv curNextLetId argE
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
                  if let some instArg := args[1]? then
                    unless isDirectCostedInstPureApp instArg do
                      checkCostedOpValue lookupTypeDef? lookupOpHelper? argSpec? isRecElim
                        isAllowedExternal isNonRecRecApp declName localEnv nextLetId instArg
                  checkCostedOpValue lookupTypeDef? lookupOpHelper? argSpec? isRecElim
                    isAllowedExternal isNonRecRecApp declName localEnv nextLetId arg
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
          return ()
        let fnAllowCostedOp ←
          if allowCostedOpHead then
            pure true
          else
            match head with
            | .const c _ =>
              match costedCombinatorSpec? c with
              | some (arity, idxs) =>
                if args.length == arity then
                  for idx in idxs do
                    if let some valArg := args[idx]? then
                      checkCostedOpValue lookupTypeDef? lookupOpHelper? argSpec? isRecElim
                        isAllowedExternal isNonRecRecApp declName localEnv nextLetId valArg
                  pure true
                else
                  throw (formatName declName ++
                    ": forbidden partially applied " ++ formatName c ++ " reference")
              | none =>
                if AcornArtifacts.nameEq c `Acorn.CostedWith.pure then
                  if args.length == 3 then
                    checkCostedOpValue lookupTypeDef? lookupOpHelper? argSpec? isRecElim
                      isAllowedExternal isNonRecRecApp declName localEnv nextLetId arg
                    pure true
                  else
                    throw (formatName declName ++
                      ": forbidden partially applied CostedWith.pure reference")
                else if AcornArtifacts.nameEq c `Acorn.Costed.pure then
                  if args.length == 2 then
                    checkCostedOpValue lookupTypeDef? lookupOpHelper? argSpec? isRecElim
                      isAllowedExternal isNonRecRecApp declName localEnv nextLetId arg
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
        checkCostedExprAux lookupTypeDef? typeReturnsCostedFn functorSafeFn lookupOpHelper?
          argSpec? isRecElim isAllowedExternal isNonRecRecApp recMotiveIdxs? bucket declName
          exprFuel inCostedDecl false headIsPureOrMk fnAllowInst fnAllowPureInstSpine
          fnAllowCostedOp localEnv nextLetId fn
        checkCostedExprAux lookupTypeDef? typeReturnsCostedFn functorSafeFn lookupOpHelper?
          argSpec? isRecElim isAllowedExternal isNonRecRecApp recMotiveIdxs? bucket declName
          exprFuel (if argIsErased then false else inCostedDecl) false false argIsDirectInstPure
          false false localEnv nextLetId arg

public def checkCostedDeclClosedSubset (lookupDef? : Name → Option Lean.Expr)
    (argSpec? : Name → Option DeclArgSpec) (isAllowedExternal : Name → Bool)
    (inCostedDecl : Bool) (bucket : ExecPackageBucket) (declName : Name)
    (e : Lean.Expr) : Except String Unit :=
  checkCostedExprAux lookupDef? (typeReturnsCosted lookupDef? (fun _ => none))
    (functorIsSafeNonCosted lookupDef?) lookupDef? argSpec?
    isKernelRecursionEliminator isAllowedExternal (fun _ _ => false) syntheticRecMotiveIdxs?
    bucket declName 2048 inCostedDecl inCostedDecl false false false false [] 0 e

public def checkCostedDeclClosedSubsetWithInducts (lookupDef? : Name → Option Lean.Expr)
    (lookupInductInfo? : Name → Option InductLookup)
    (argSpec? : Name → Option DeclArgSpec) (isAllowedExternal : Name → Bool)
    (inCostedDecl : Bool) (bucket : ExecPackageBucket) (declName : Name)
    (e : Lean.Expr) : Except String Unit :=
  checkCostedExprAux lookupDef? (typeReturnsCosted lookupDef? lookupInductInfo?)
    (functorIsSafeNonCosted lookupDef?) lookupDef? argSpec?
    isKernelRecursionEliminator isAllowedExternal (fun _ _ => false) syntheticRecMotiveIdxs?
    bucket declName 2048 inCostedDecl inCostedDecl false false false false [] 0 e

public def checkCostedDeclClosedSubsetWithRec
    (lookupTypeDef? lookupOpHelper? : Name → Option Lean.Expr)
    (isNonRecRecApp : Name → List Lean.Expr → Bool) (bucket : ExecPackageBucket)
    (declName : Name) (e : Lean.Expr) : Except String Unit :=
  checkCostedExprAux lookupTypeDef? (typeReturnsCosted lookupTypeDef? (fun _ => none))
    (functorIsSafeNonCosted lookupTypeDef?) lookupOpHelper? (fun _ => none)
    isKernelRecursionEliminator isAllowedSyntheticExternal isNonRecRecApp syntheticRecMotiveIdxs?
    bucket declName 2048 true true false false false false [] 0 e

public def checkCostedExprClosedSubsetWithPropMask (lookupDef? : Name → Option Lean.Expr)
    (propArgMask? : Name → Option (Bool × List Bool))
    (bucket : ExecPackageBucket) (declName : Name) (e : Lean.Expr) : Except String Unit :=
  checkCostedExprAux lookupDef? (typeReturnsCosted lookupDef? (fun _ => none))
    (functorIsSafeNonCosted lookupDef?) lookupDef? (argSpecFromPropMask propArgMask?)
    isKernelRecursionEliminator isAllowedSyntheticExternal (fun _ _ => false)
    syntheticRecMotiveIdxs? bucket declName 2048 true true false false false false [] 0 e

public def checkCostedExprClosedSubset (lookupDef? : Name → Option Lean.Expr)
    (bucket : ExecPackageBucket) (declName : Name) (e : Lean.Expr) : Except String Unit :=
  checkCostedExprClosedSubsetWithPropMask lookupDef? (fun _ => none) bucket declName e

private def infDepth : Nat := 1000000

private def typeCostedMode (fuelDefault checkExistential : Bool) : UInt8 :=
  (if fuelDefault then 2 else 0) + (if checkExistential then 1 else 0)

private structure WorkerCtx where
  env : Environment
  execModIdxMask : Array Bool

private structure WorkerCache where
  typeDef : Std.HashMap Name (Option Lean.Expr) := {}
  inductInfo : Std.HashMap Name (Option InductLookup) := {}
  ctorInfo : Std.HashMap Name (Option (Nat × Nat × List Lean.Expr)) := {}
  casesOnInfo : Std.HashMap Name (Option (Nat × Nat)) := {}
  opHelper : Std.HashMap Name (Option Lean.Expr) := {}
  recElim : Std.HashMap Name Bool := {}
  allowedExt : Std.HashMap Name Bool := {}
  recMotiveIdxs : Std.HashMap Name (Option (List Nat)) := {}
  argSpec : Std.HashMap Name DeclArgSpec := {}
  isPropClosed : Std.HashMap Lean.Expr Bool := {}
  whnfDeep : Std.HashMap (Nat × Lean.Expr) Lean.Expr := {}
  typeCosted : Std.HashMap (UInt8 × Lean.Expr) Bool := {}
  nonPropSort : Std.HashMap Lean.Expr Bool := {}
  declRetMeta : Std.HashMap Lean.Expr (Bool × Bool) := {}
  isTypeOrCont : Std.HashMap Lean.Expr Bool := {}
  functorSafe : Std.HashMap Lean.Expr Bool := {}

private def envDefValue? (env : Environment) (n : Name) : Option Lean.Expr :=
  match env.find? n with
  | some (.defnInfo di) => some di.value
  | some (.opaqueInfo oi) => some oi.value
  | _ => none

private def isPropDeclTypeM (cacheRef : IO.Ref WorkerCache) (ty : Lean.Expr) : Meta.MetaM Bool := do
  let retTy := forallReturnType ty
  let key := if !retTy.hasLooseBVars && !retTy.hasFVar && !retTy.hasMVar then retTy else ty
  let canCache := !key.hasLooseBVars && !key.hasFVar && !key.hasMVar
  if canCache then
    if let some res := (← cacheRef.get).isPropClosed.get? key then
      return res
  let saved ← Meta.saveState
  let res? ← Core.withCurrHeartbeats <| tryCatchRuntimeEx (do
    let r ← Meta.isProp key
    return some r) (fun _ => do
    saved.restore
    return none)
  match res? with
  | some res =>
    if canCache then
      cacheRef.modify fun c => { c with isPropClosed := c.isPropClosed.insert key res }
    return res
  | none => return false

private def collectTypeParamIdxs (typeFormerFVars : Array (FVarId × Nat)) :
    Lean.Expr → List Nat → List Nat
  | .fvar fid, acc =>
    match typeFormerFVars.find? (fun (id, _) => id == fid) with
    | some (_, idx) => if acc.contains idx then acc else idx :: acc
    | none => acc
  | .mdata _ inner, acc => collectTypeParamIdxs typeFormerFVars inner acc
  | .app fn arg, acc =>
    let acc1 := collectTypeParamIdxs typeFormerFVars fn acc
    collectTypeParamIdxs typeFormerFVars arg acc1
  | .forallE _ dom body _, acc =>
    let acc1 := collectTypeParamIdxs typeFormerFVars dom acc
    collectTypeParamIdxs typeFormerFVars body acc1
  | .lam _ dom body _, acc =>
    let acc1 := collectTypeParamIdxs typeFormerFVars dom acc
    collectTypeParamIdxs typeFormerFVars body acc1
  | .letE _ ty val body _, acc =>
    let acc1 := collectTypeParamIdxs typeFormerFVars ty acc
    let acc2 := collectTypeParamIdxs typeFormerFVars val acc1
    collectTypeParamIdxs typeFormerFVars body acc2
  | .proj _ _ s, acc => collectTypeParamIdxs typeFormerFVars s acc
  | _, acc => acc

private def exprReducesToSortAux (lookupDef? : Name → Option Lean.Expr) :
    Nat → List Name → Lean.Expr → Bool
  | 0, _, _ => true
  | fuel + 1, visited, e =>
    let core := stripMData (forallReturnType e)
    match core with
    | .sort _ => true
    | .lam _ _ body _ => exprReducesToSortAux lookupDef? fuel visited body
    | .letE _ _ val body _ =>
      exprReducesToSortAux lookupDef? fuel visited (substBVarsAt 1 [val] true 0 body)
    | _ =>
      let (head, args) := appHeadAndArgs core
      match head with
      | .lam _ _ _ _ =>
        if args.isEmpty then false
        else
          let (k, inner) := peelMaxLams args.length head
          let inst := substBVarsAt k (args.take k) true 0 inner
          let reduced := (args.drop k).foldl Lean.Expr.app inst
          exprReducesToSortAux lookupDef? fuel visited reduced
      | .letE _ _ val body _ =>
        let inst := substBVarsAt 1 [val] true 0 body
        exprReducesToSortAux lookupDef? fuel visited (args.foldl Lean.Expr.app inst)
      | .const c _ =>
        match lookupDef? c with
        | some body =>
          let (k, inner) := peelMaxLams args.length body
          let isProjBVar := match inner with | .bvar _ => true | _ => false
          if !isProjBVar && visited.any (AcornArtifacts.nameEq · c) then false
          else
            let inst := if k == 0 then inner else substBVarsAt k (args.take k) true 0 inner
            let reduced := (args.drop k).foldl Lean.Expr.app inst
            let visited' := if isProjBVar then visited else c :: visited
            exprReducesToSortAux lookupDef? fuel visited' reduced
        | none => false
      | _ => false

public def exprReducesToSort (lookupDef? : Name → Option Lean.Expr) (e : Lean.Expr) : Bool :=
  exprReducesToSortAux lookupDef? 16 [] e

private def levelGeTwo : Level → Bool
  | .succ (.succ _) => true
  | .max l1 l2 => levelGeTwo l1 || levelGeTwo l2
  | .imax _ l2 => levelGeTwo l2
  | _ => false

private def extractCtorFields (numParams : Nat) (ctorTy : Lean.Expr) : List Lean.Expr :=
  let rec dropParams : Nat → Lean.Expr → Lean.Expr
    | 0, e => stripMData e
    | k + 1, e =>
      match stripMData e with
      | .forallE _ _ body _ => dropParams k body
      | other => other
  let rec collectFields : Nat → Lean.Expr → List Lean.Expr → List Lean.Expr
    | 0, _, fs => fs.reverse
    | fuel + 1, e, fs =>
      match stripMData e with
      | .forallE _ dom body _ =>
        collectFields fuel body (dom :: fs)
      | .letE _ _ val body _ =>
        collectFields fuel (substBVarsAt 1 [val] true 0 body) fs
      | _ => fs.reverse
  collectFields 256 (dropParams numParams ctorTy) []

private def lookupTypeDefUncached (env : Environment) (n : Name) : Option Lean.Expr :=
  match env.find? n with
  | some (.defnInfo di) =>
    if (forallReturnType di.type).isProp then none
    else if exprReducesToSort (envDefValue? env) di.type then some di.value else none
  | some (.opaqueInfo oi) =>
    if (forallReturnType oi.type).isProp then none
    else if exprReducesToSort (envDefValue? env) oi.type then some oi.value else none
  | _ => none

private def lookupInductInfoUncached (env : Environment) (n : Name) : Option InductLookup :=
  match env.find? n with
  | some (.inductInfo iv) =>
    if (forallReturnType iv.type).isProp then
      some (.induct true iv.numParams [])
    else
      let ctorFields := iv.ctors.foldl (fun acc ctorName =>
        match env.find? ctorName with
        | some (.ctorInfo ci) => extractCtorFields iv.numParams ci.type :: acc
        | _ => acc) []
      some (.induct false iv.numParams ctorFields)
  | some info =>
    if (forallReturnType info.type).isProp then some .propHead else some .nonInduct
  | none => none

private def lookupCtorInfoUncached (env : Environment) (n : Name) :
    Option (Nat × Nat × List Lean.Expr) :=
  match env.find? n with
  | some (.ctorInfo ci) =>
    let fields := extractCtorFields ci.numParams ci.type
    if fields.length == ci.numFields then some (ci.numParams, ci.numFields, fields) else none
  | _ => none

private def lookupCasesOnInfoUncached (env : Environment) (n : Name) : Option (Nat × Nat) :=
  if Lean.isCasesOnRecursor env n then
    match env.find? n.getPrefix with
    | some (.inductInfo iv) =>
      if iv.all.length == 1 then some (iv.numParams + iv.numIndices + 2, iv.ctors.length)
      else none
    | _ => none
  else none

private def lookupOpHelperUncached (ctx : WorkerCtx) (isRecElim : Bool) (n : Name) :
    Option Lean.Expr :=
  match ctx.env.getModuleIdxFor? n with
  | some modIdx =>
    if ctx.execModIdxMask[modIdx.toNat]?.getD false &&
        !Lean.isCasesOnRecursor ctx.env n && !Lean.isNoConfusion ctx.env n && !isRecElim then
      match ctx.env.find? n with
      | some (.defnInfo di) => some di.value
      | some (.opaqueInfo oi) => some oi.value
      | _ => none
    else none
  | none => none

private def lookupTypeDefM (ctx : WorkerCtx) (cacheRef : IO.Ref WorkerCache) (n : Name) :
    IO (Option Lean.Expr) := do
  if let some v := (← cacheRef.get).typeDef.get? n then
    return v
  let v := lookupTypeDefUncached ctx.env n
  cacheRef.modify fun c => { c with typeDef := c.typeDef.insert n v }
  return v

private def lookupInductInfoM (ctx : WorkerCtx) (cacheRef : IO.Ref WorkerCache) (n : Name) :
    IO (Option InductLookup) := do
  if let some v := (← cacheRef.get).inductInfo.get? n then
    return v
  let v := lookupInductInfoUncached ctx.env n
  cacheRef.modify fun c => { c with inductInfo := c.inductInfo.insert n v }
  return v

private def lookupCtorInfoM (ctx : WorkerCtx) (cacheRef : IO.Ref WorkerCache) (n : Name) :
    IO (Option (Nat × Nat × List Lean.Expr)) := do
  if let some v := (← cacheRef.get).ctorInfo.get? n then
    return v
  let v := lookupCtorInfoUncached ctx.env n
  cacheRef.modify fun c => { c with ctorInfo := c.ctorInfo.insert n v }
  return v

private def lookupCasesOnInfoM (ctx : WorkerCtx) (cacheRef : IO.Ref WorkerCache) (n : Name) :
    IO (Option (Nat × Nat)) := do
  if let some v := (← cacheRef.get).casesOnInfo.get? n then
    return v
  let v := lookupCasesOnInfoUncached ctx.env n
  cacheRef.modify fun c => { c with casesOnInfo := c.casesOnInfo.insert n v }
  return v

private def isRecElimM (ctx : WorkerCtx) (cacheRef : IO.Ref WorkerCache) (n : Name) : IO Bool := do
  if let some v := (← cacheRef.get).recElim.get? n then
    return v
  let v := isEnvKernelRecursionEliminator ctx.env n
  cacheRef.modify fun c => { c with recElim := c.recElim.insert n v }
  return v

private def isAllowedExtM (ctx : WorkerCtx) (cacheRef : IO.Ref WorkerCache) (n : Name) :
    IO Bool := do
  if let some v := (← cacheRef.get).allowedExt.get? n then
    return v
  let v := isAllowedEnvExternal ctx.env n
  cacheRef.modify fun c => { c with allowedExt := c.allowedExt.insert n v }
  return v

private def recMotiveIdxsM (ctx : WorkerCtx) (cacheRef : IO.Ref WorkerCache) (n : Name) :
    IO (Option (List Nat)) := do
  if let some v := (← cacheRef.get).recMotiveIdxs.get? n then
    return v
  let v := envRecMotiveIdxs? ctx.env n
  cacheRef.modify fun c => { c with recMotiveIdxs := c.recMotiveIdxs.insert n v }
  return v

private def lookupOpHelperM (ctx : WorkerCtx) (cacheRef : IO.Ref WorkerCache) (n : Name) :
    IO (Option Lean.Expr) := do
  if let some v := (← cacheRef.get).opHelper.get? n then
    return v
  let recE ← isRecElimM ctx cacheRef n
  let v := lookupOpHelperUncached ctx recE n
  cacheRef.modify fun c => { c with opHelper := c.opHelper.insert n v }
  return v

private def exprMentionsNonPropSortM (ctx : WorkerCtx) (cacheRef : IO.Ref WorkerCache) :
    Nat → List (Name × Nat) → Lean.Expr → IO (Bool × Nat × Bool)
  | 0, _, _ => pure (false, infDepth, true)
  | fuel + 1, visited, e => do
    let isClosed := !e.hasLooseBVars && !e.hasFVar && !e.hasMVar
    if isClosed then
      if let some b := (← cacheRef.get).nonPropSort.get? e then
        return (b, infDepth, false)
    let myDepth := visited.length
    let (res, minD, fuelCap) ← match stripMData e with
      | .sort .zero => pure (false, infDepth, false)
      | .sort _ => pure (true, infDepth, false)
      | .forallE _ _ body _ => exprMentionsNonPropSortM ctx cacheRef fuel visited body
      | .lam _ _ body _ => exprMentionsNonPropSortM ctx cacheRef fuel visited body
      | .letE _ _ val body _ =>
        exprMentionsNonPropSortM ctx cacheRef fuel visited (substBVarsAt 1 [val] true 0 body)
      | core =>
        let (head, args) := appHeadAndArgs core
        match head with
        | .const c _ =>
          if isKnownNonCostedPropOrBoolHead c then
            pure (false, infDepth, false)
          else
            match subtypeValSortResult? c args with
            | some b => pure (b, infDepth, false)
            | none =>
              match ← lookupTypeDefM ctx cacheRef c with
              | some body =>
                let (k, inner) := peelMaxLams args.length body
                let isProjBVar := match inner with | .bvar _ => true | _ => false
                match if isProjBVar then none
                    else (visited.find? fun (n, _) => AcornArtifacts.nameEq n c).map Prod.snd with
                | some d => pure (false, d, false)
                | none =>
                  let inst := if k == 0 then inner else substBVarsAt k (args.take k) true 0 inner
                  let reduced := (args.drop k).foldl Lean.Expr.app inst
                  let visited' := if isProjBVar then visited else (c, myDepth) :: visited
                  exprMentionsNonPropSortM ctx cacheRef fuel visited' reduced
              | none =>
                match ← lookupInductInfoM ctx cacheRef c with
                | some .propHead => pure (false, infDepth, false)
                | some (.induct isProp numParams ctorFields) =>
                  if isProp then
                    pure (false, infDepth, false)
                  else do
                    let mut hit := false
                    let mut minD := infDepth
                    let mut fc := false
                    for a in args do
                      let (r, d, f) ← exprMentionsNonPropSortM ctx cacheRef fuel visited a
                      if r then hit := true; break
                      if d < minD then minD := d
                      if f then fc := true
                    if hit then
                      pure (true, infDepth, false)
                    else
                      match (visited.find? fun (n, _) => AcornArtifacts.nameEq n c).map Prod.snd with
                      | some d => pure (false, min minD d, fc)
                      | none =>
                        let paramArgs := args.take numParams
                        let visited' := (c, myDepth) :: visited
                        for fields in ctorFields do
                          let mut j := 0
                          for fTy in fields do
                            let instTy :=
                              if numParams == 0 || paramArgs.isEmpty then fTy
                              else substBVarsAt numParams paramArgs false j fTy
                            let (r, d, f) ←
                              exprMentionsNonPropSortM ctx cacheRef fuel visited' instTy
                            if r then hit := true; break
                            if d < minD then minD := d
                            if f then fc := true
                            j := j + 1
                          if hit then break
                        if hit then pure (true, infDepth, false)
                        else pure (false, minD, fc)
                | _ => do
                  let mut hit := false
                  let mut minD := infDepth
                  let mut fc := false
                  for a in args do
                    let (r, d, f) ← exprMentionsNonPropSortM ctx cacheRef fuel visited a
                    if r then hit := true; break
                    if d < minD then minD := d
                    if f then fc := true
                  if hit then pure (true, infDepth, false) else pure (false, minD, fc)
        | .lam _ _ _ _ =>
          if args.isEmpty then pure (false, infDepth, false)
          else
            let (k, inner) := peelMaxLams args.length head
            let inst := substBVarsAt k (args.take k) true 0 inner
            let reduced := (args.drop k).foldl Lean.Expr.app inst
            exprMentionsNonPropSortM ctx cacheRef fuel visited reduced
        | .letE _ _ val body _ =>
          let inst := substBVarsAt 1 [val] true 0 body
          exprMentionsNonPropSortM ctx cacheRef fuel visited (args.foldl Lean.Expr.app inst)
        | .proj _ _ s => do
          let (r0, d0, f0) ← exprMentionsNonPropSortM ctx cacheRef fuel visited s
          if r0 then pure (true, infDepth, false)
          else
            let mut hit := false
            let mut minD := d0
            let mut fc := f0
            for a in args do
              let (r, d, f) ← exprMentionsNonPropSortM ctx cacheRef fuel visited a
              if r then hit := true; break
              if d < minD then minD := d
              if f then fc := true
            if hit then pure (true, infDepth, false) else pure (false, minD, fc)
        | _ => pure (false, infDepth, false)
    if res then
      if isClosed && !fuelCap then
        cacheRef.modify fun c => { c with nonPropSort := c.nonPropSort.insert e true }
      return (true, infDepth, fuelCap)
    else if isClosed && !fuelCap && myDepth ≤ minD then
      cacheRef.modify fun c => { c with nonPropSort := c.nonPropSort.insert e false }
      return (false, infDepth, false)
    else
      return (false, minD, fuelCap)

private def isTypeOrTypeContainerM (cacheRef : IO.Ref WorkerCache) (aTy : Lean.Expr) :
    Meta.MetaM Bool := do
  let isClosed := !aTy.hasFVar && !aTy.hasMVar && !aTy.hasLooseBVars
  if isClosed then
    if let some res := (← cacheRef.get).isTypeOrCont.get? aTy then
      return res
  let res ← Meta.withTransparency .all do
    if ← Meta.isTypeFormerType aTy then
      return true
    let sort ← try Meta.whnf (← Meta.inferType aTy) catch _ => pure (.sort .zero)
    match sort with
    | .sort l => return levelGeTwo l.normalize
    | _ => return false
  if isClosed then
    cacheRef.modify fun c => { c with isTypeOrCont := c.isTypeOrCont.insert aTy res }
  return res

private def whnfTypeDeepM (cacheRef : IO.Ref WorkerCache) :
    Nat → Lean.Expr → Meta.MetaM Lean.Expr
  | 0, e => pure e
  | fuel + 1, e => do
    let isClosed := !e.hasFVar && !e.hasMVar && !e.hasLooseBVars
    if isClosed then
      if let some cached := (← cacheRef.get).whnfDeep.get? (fuel + 1, e) then
        return cached
    let e' ← Meta.withTransparency .all (Meta.whnf e)
    let res ← match e' with
      | .forallE n dom body bi =>
        let dom' ← whnfTypeDeepM cacheRef fuel dom
        Meta.withLocalDecl n bi dom' fun fvar => do
          let body' ← whnfTypeDeepM cacheRef fuel (body.instantiate1 fvar)
          Meta.mkForallFVars #[fvar] body'
      | .lam n dom body bi =>
        let dom' ← whnfTypeDeepM cacheRef fuel dom
        Meta.withLocalDecl n bi dom' fun fvar => do
          let body' ← whnfTypeDeepM cacheRef fuel (body.instantiate1 fvar)
          Meta.mkLambdaFVars #[fvar] body'
      | .app _ _ =>
        e'.withApp fun head args => do
          let head' ← match head with
            | .proj _ _ _ => whnfTypeDeepM cacheRef fuel head
            | _ => pure head
          let args' ← args.mapM fun a => do
            let aTy ← try Meta.inferType a catch _ => pure (.const `Nat [])
            if ← isTypeOrTypeContainerM cacheRef aTy then
              whnfTypeDeepM cacheRef fuel a
            else
              pure a
          let res := mkAppN head' args'
          if head' == head then
            pure res
          else
            let resRed ← Meta.withTransparency .all (Meta.whnf res)
            if resRed == res then pure res else whnfTypeDeepM cacheRef fuel resRed
      | .proj structName idx s => do
        let s' ← whnfTypeDeepM cacheRef fuel s
        let proj' := Lean.Expr.proj structName idx s'
        let projRed ← Meta.withTransparency .all (Meta.whnf proj')
        if projRed == proj' then pure proj' else whnfTypeDeepM cacheRef fuel projRed
      | _ => pure e'
    if isClosed then
      cacheRef.modify fun c => { c with whnfDeep := c.whnfDeep.insert (fuel + 1, e) res }
    return res

private def typeReturnsCostedM (ctx : WorkerCtx) (cacheRef : IO.Ref WorkerCache)
    (fuelDefault checkExistential : Bool) :
    Nat → Nat → List (Name × List Bool × Nat) → List Nat → Lean.Expr →
    IO (Bool × Nat × Bool)
  | _, 0, _, _, _ => pure (fuelDefault, infDepth, true)
  | unfoldFuel, walkFuel + 1, visited, existTypeVars, e => do
    let mode := typeCostedMode fuelDefault checkExistential
    let canMemo := !e.hasLooseBVars && !e.hasFVar && !e.hasMVar && existTypeVars.isEmpty
    if canMemo then
      if let some b := (← cacheRef.get).typeCosted.get? (mode, e) then
        return (b, infDepth, false)
    let myDepth := visited.length
    let evalOrList (xs : List Lean.Expr) (uF : Nat)
        (vis : List (Name × List Bool × Nat)) (exV : List Nat) (initMinD : Nat)
        (initFc : Bool) : IO (Bool × Nat × Bool) := do
      let mut minD := initMinD
      let mut fc := initFc
      for x in xs do
        let (r, d, f) ←
          typeReturnsCostedM ctx cacheRef fuelDefault checkExistential uF walkFuel vis exV x
        if r then return (true, infDepth, f)
        if d < minD then minD := d
        if f then fc := true
      return (false, minD, fc)
    let (res, minD, fuelCap) ← match stripMData e with
      | .forallE _ _ body _ =>
        let exist' := if existTypeVars.isEmpty then [] else existTypeVars.map (· + 1)
        typeReturnsCostedM ctx cacheRef fuelDefault checkExistential unfoldFuel walkFuel visited
          exist' body
      | .lam _ _ body _ =>
        let exist' := if existTypeVars.isEmpty then [] else existTypeVars.map (· + 1)
        typeReturnsCostedM ctx cacheRef fuelDefault checkExistential unfoldFuel walkFuel visited
          exist' body
      | .letE _ _ val body _ =>
        if unfoldFuel == 0 then pure (fuelDefault, infDepth, true)
        else
          typeReturnsCostedM ctx cacheRef fuelDefault checkExistential (unfoldFuel - 1) walkFuel
            visited existTypeVars (substBVarsAt 1 [val] true 0 body)
      | core =>
        let (head, args) := appHeadAndArgs core
        match head with
        | .const c _ =>
          if isCostedTypeName c then pure (true, infDepth, false)
          else if isKnownNonCostedPropOrBoolHead c then pure (false, infDepth, false)
          else if AcornArtifacts.nameEq c `Subtype || AcornArtifacts.nameEq c `Vector then
            match args with
            | a :: _ =>
              typeReturnsCostedM ctx cacheRef fuelDefault checkExistential unfoldFuel walkFuel
                visited existTypeVars a
            | [] => pure (false, infDepth, false)
          else
            match ← lookupTypeDefM ctx cacheRef c with
            | some body =>
              let (k, inner) := peelMaxLams args.length body
              let isProjBVar := match inner with | .bvar _ => true | _ => false
              match if isProjBVar then none
                  else (visited.find? fun (n, _, _) => AcornArtifacts.nameEq n c).map (·.2.2) with
              | some d => pure (false, d, false)
              | none =>
                if unfoldFuel == 0 then pure (fuelDefault, infDepth, true)
                else
                  let inst := if k == 0 then inner else substBVarsAt k (args.take k) true 0 inner
                  let reduced := (args.drop k).foldl Lean.Expr.app inst
                  let visited' := if isProjBVar then visited else (c, [], myDepth) :: visited
                  typeReturnsCostedM ctx cacheRef fuelDefault checkExistential (unfoldFuel - 1)
                    walkFuel visited' existTypeVars reduced
            | none =>
              match ← lookupInductInfoM ctx cacheRef c with
              | some .propHead => pure (false, infDepth, false)
              | some .nonInduct =>
                if fuelDefault then
                  evalOrList args unfoldFuel visited existTypeVars infDepth false
                else if AcornArtifacts.nameEq c `PSigma.casesOn ||
                    AcornArtifacts.nameEq c `Sigma.casesOn ||
                    AcornArtifacts.nameEq c `Prod.casesOn ||
                    AcornArtifacts.nameEq c `PProd.casesOn then
                  match args[4]? with
                  | some branch =>
                    typeReturnsCostedM ctx cacheRef fuelDefault checkExistential unfoldFuel walkFuel
                      visited existTypeVars branch
                  | none => pure (false, infDepth, false)
                else if AcornArtifacts.nameEq c `ite || AcornArtifacts.nameEq c `dite then
                  match args[3]?, args[4]? with
                  | some tBranch, some fBranch => do
                    let (rt, dt, ft) ← typeReturnsCostedM ctx cacheRef fuelDefault checkExistential
                      unfoldFuel walkFuel visited existTypeVars tBranch
                    if !rt then pure (false, dt, ft)
                    else
                      let (rf, df, ff) ← typeReturnsCostedM ctx cacheRef fuelDefault
                        checkExistential unfoldFuel walkFuel visited existTypeVars fBranch
                      if rf then pure (true, infDepth, ft || ff)
                      else pure (false, df, ft || ff)
                  | _, _ => pure (false, infDepth, false)
                else pure (false, infDepth, false)
              | some (.induct isProp numParams ctorFields) =>
                if isProp then pure (false, infDepth, false)
                else do
                  let paramArgs := args.take numParams
                  let indexArgs := args.drop numParams
                  let (idxHit, idxMinD, idxFc) ←
                    if fuelDefault then
                      evalOrList indexArgs unfoldFuel visited existTypeVars infDepth false
                    else pure (false, infDepth, false)
                  if idxHit then
                    pure (true, infDepth, idxFc)
                  else
                    let mut minD := idxMinD
                    let mut fc := idxFc
                    let mut maskRev : List Bool := []
                    if numParams != 0 && !paramArgs.isEmpty then
                      for pa in paramArgs do
                        let (pr, pd, pf) ← typeReturnsCostedM ctx cacheRef fuelDefault
                          checkExistential unfoldFuel walkFuel visited existTypeVars pa
                        maskRev := pr :: maskRev
                        if !pr && pd < minD then minD := pd
                        if pf then fc := true
                    let paramMask := maskRev.reverse
                    match (visited.find? fun (n, m, _) =>
                        AcornArtifacts.nameEq n c && m == paramMask).map (·.2.2) with
                    | some d => pure (false, min minD d, fc)
                    | none =>
                      if unfoldFuel == 0 then pure (fuelDefault, infDepth, true)
                      else
                        let visited' := (c, paramMask, myDepth) :: visited
                        let mut hit := false
                        let mut hitFc := false
                        for fields in ctorFields do
                          let totalFields := fields.length
                          let mut ctorTypeIdxs : List Nat := []
                          let mut j := 0
                          for fTy in fields do
                            let instTy :=
                              if numParams == 0 || paramArgs.isEmpty then fTy
                              else substBVarsAt numParams paramArgs false j fTy
                            let fieldExistVars :=
                              if fuelDefault then
                                let localExist :=
                                  if checkExistential then ctorTypeIdxs.map fun p => j - 1 - p
                                  else []
                                localExist ++
                                  (if j == 0 then existTypeVars else existTypeVars.map (· + j))
                              else []
                            let (fr, fd, ff) ← typeReturnsCostedM ctx cacheRef fuelDefault
                              checkExistential (unfoldFuel - 1) walkFuel visited' fieldExistVars
                              instTy
                            if fr then
                              hit := true
                              hitFc := ff
                              break
                            if fd < minD then minD := fd
                            if ff then fc := true
                            if fuelDefault && checkExistential && j + 1 < totalFields then
                              let (hasSort, _, sortFc) ←
                                exprMentionsNonPropSortM ctx cacheRef 16 [] instTy
                              if hasSort then ctorTypeIdxs := j :: ctorTypeIdxs
                              if sortFc then fc := true
                            j := j + 1
                          if hit then break
                        if hit then pure (true, infDepth, hitFc)
                        else pure (false, minD, fc)
              | none =>
                evalOrList args unfoldFuel visited existTypeVars infDepth false
        | .lam _ _ _ _ =>
          if args.isEmpty then pure (false, infDepth, false)
          else if unfoldFuel == 0 then pure (fuelDefault, infDepth, true)
          else
            let (k, inner) := peelMaxLams args.length head
            let inst := substBVarsAt k (args.take k) true 0 inner
            let reduced := (args.drop k).foldl Lean.Expr.app inst
            typeReturnsCostedM ctx cacheRef fuelDefault checkExistential (unfoldFuel - 1) walkFuel
              visited existTypeVars reduced
        | .letE _ _ val body _ =>
          if unfoldFuel == 0 then pure (fuelDefault, infDepth, true)
          else
            let inst := substBVarsAt 1 [val] true 0 body
            let reduced := args.foldl Lean.Expr.app inst
            typeReturnsCostedM ctx cacheRef fuelDefault checkExistential (unfoldFuel - 1) walkFuel
              visited existTypeVars reduced
        | .proj _ _ s =>
          if !fuelDefault then pure (false, infDepth, false)
          else do
            let (rs, ds, fs) ← typeReturnsCostedM ctx cacheRef fuelDefault checkExistential
              unfoldFuel walkFuel visited existTypeVars s
            if rs then pure (true, infDepth, fs)
            else evalOrList args unfoldFuel visited existTypeVars ds fs
        | .bvar i =>
          if !fuelDefault then pure (false, infDepth, false)
          else if existTypeVars.any (· == i) then pure (true, infDepth, false)
          else evalOrList args unfoldFuel visited existTypeVars infDepth false
        | .fvar _ =>
          if !fuelDefault then pure (false, infDepth, false)
          else evalOrList args unfoldFuel visited existTypeVars infDepth false
        | _ => pure (false, infDepth, false)
    if res then
      if canMemo && !fuelCap then
        cacheRef.modify fun c => { c with typeCosted := c.typeCosted.insert (mode, e) true }
      return (true, infDepth, fuelCap)
    else if canMemo && !fuelCap && myDepth ≤ minD then
      cacheRef.modify fun c => { c with typeCosted := c.typeCosted.insert (mode, e) false }
      return (false, infDepth, false)
    else
      return (false, minD, fuelCap)

private def isNonPropSortExprM (ctx : WorkerCtx) (cacheRef : IO.Ref WorkerCache) :
    Nat → List Name → Lean.Expr → IO Bool
  | 0, _, _ => pure false
  | fuel + 1, visited, e => do
    let core := stripMData (forallReturnType e)
    match core with
    | .sort .zero => pure false
    | .sort _ => pure true
    | .lam _ _ body _ => isNonPropSortExprM ctx cacheRef fuel visited body
    | .letE _ _ val body _ =>
      isNonPropSortExprM ctx cacheRef fuel visited (substBVarsAt 1 [val] true 0 body)
    | _ =>
      let (head, args) := appHeadAndArgs core
      match head with
      | .lam _ _ _ _ =>
        if args.isEmpty then pure false
        else
          let (k, inner) := peelMaxLams args.length head
          let inst := substBVarsAt k (args.take k) true 0 inner
          let reduced := (args.drop k).foldl Lean.Expr.app inst
          isNonPropSortExprM ctx cacheRef fuel visited reduced
      | .const c _ =>
        match ← lookupTypeDefM ctx cacheRef c with
        | some body =>
          let (k, inner) := peelMaxLams args.length body
          let isProjBVar := match inner with | .bvar _ => true | _ => false
          if !isProjBVar && visited.any (AcornArtifacts.nameEq · c) then pure false
          else
            let inst := if k == 0 then inner else substBVarsAt k (args.take k) true 0 inner
            let reduced := (args.drop k).foldl Lean.Expr.app inst
            let visited' := if isProjBVar then visited else c :: visited
            isNonPropSortExprM ctx cacheRef fuel visited' reduced
        | none => pure false
      | _ => pure false

private def witnessTypeMayReturnCostedM (ctx : WorkerCtx) (cacheRef : IO.Ref WorkerCache) :
    Nat → List Name → List Nat → Lean.Expr → IO Bool
  | 0, _, _, _ => pure true
  | fuel + 1, visited, existVars, e => do
    match stripMData e with
    | .sort .zero => pure false
    | .sort _ => pure true
    | .forallE _ dom body _ =>
      let domHasSort ←
        if exprHasAnyBVar existVars dom then pure true
        else do pure (← exprMentionsNonPropSortM ctx cacheRef 16 [] dom).1
      let shifted := if existVars.isEmpty then [] else existVars.map (· + 1)
      let exist' := if domHasSort then 0 :: shifted else shifted
      witnessTypeMayReturnCostedM ctx cacheRef fuel visited exist' body
    | .lam _ dom body _ =>
      let domHasSort ←
        if exprHasAnyBVar existVars dom then pure true
        else do pure (← exprMentionsNonPropSortM ctx cacheRef 16 [] dom).1
      let shifted := if existVars.isEmpty then [] else existVars.map (· + 1)
      let exist' := if domHasSort then 0 :: shifted else shifted
      witnessTypeMayReturnCostedM ctx cacheRef fuel visited exist' body
    | .letE _ _ val body _ =>
      witnessTypeMayReturnCostedM ctx cacheRef fuel visited existVars
        (substBVarsAt 1 [val] true 0 body)
    | core =>
      let (head, args) := appHeadAndArgs core
      match head with
      | .const c _ =>
        if isCostedTypeName c then pure true
        else if isKnownNonCostedPropOrBoolHead c then pure false
        else
          match ← lookupTypeDefM ctx cacheRef c with
          | some body =>
            let (k, inner) := peelMaxLams args.length body
            let isProjBVar := match inner with | .bvar _ => true | _ => false
            if !isProjBVar && visited.any (AcornArtifacts.nameEq · c) then pure true
            else
              let inst := if k == 0 then inner else substBVarsAt k (args.take k) true 0 inner
              let reduced := (args.drop k).foldl Lean.Expr.app inst
              let visited' := if isProjBVar then visited else c :: visited
              witnessTypeMayReturnCostedM ctx cacheRef fuel visited' existVars reduced
          | none =>
            match ← lookupInductInfoM ctx cacheRef c with
            | some .propHead => pure false
            | some (.induct _ _ _) =>
              pure (← typeReturnsCostedM ctx cacheRef true true 32 2048 [] existVars core).1
            | _ => pure true
      | .lam _ _ _ _ =>
        if args.isEmpty then pure true
        else
          let (k, inner) := peelMaxLams args.length head
          let inst := substBVarsAt k (args.take k) true 0 inner
          let reduced := (args.drop k).foldl Lean.Expr.app inst
          witnessTypeMayReturnCostedM ctx cacheRef fuel visited existVars reduced
      | .letE _ _ val body _ =>
        let inst := substBVarsAt 1 [val] true 0 body
        witnessTypeMayReturnCostedM ctx cacheRef fuel visited existVars
          (args.foldl Lean.Expr.app inst)
      | _ => pure true

private def existentialBodyMayPackCostedM (ctx : WorkerCtx) (cacheRef : IO.Ref WorkerCache) :
    Nat → List Name → List ExistLocal → Lean.Expr → IO Bool
  | 0, _, _, _ => pure true
  | fuel + 1, visited, localEnv, e => do
    match stripMData e with
    | .lam _ dom body _ =>
      let existVars := existVarsOfLocalEnv localEnv
      let domHasSort ←
        if exprHasAnyBVar existVars dom then pure true
        else do pure (← exprMentionsNonPropSortM ctx cacheRef 16 [] dom).1
      existentialBodyMayPackCostedM ctx cacheRef fuel visited (.param domHasSort :: localEnv) body
    | .letE _ ty val body _ =>
      let existVars := existVarsOfLocalEnv localEnv
      let tyHasSort ←
        if exprHasAnyBVar existVars ty then pure true
        else do pure (← exprMentionsNonPropSortM ctx cacheRef 16 [] ty).1
      existentialBodyMayPackCostedM ctx cacheRef fuel visited
        (.bound tyHasSort val localEnv :: localEnv) body
    | .bvar idx =>
      match localEnv.drop idx with
      | .bound _ boundVal boundEnv :: _ =>
        existentialBodyMayPackCostedM ctx cacheRef fuel visited boundEnv boundVal
      | _ => pure true
    | core =>
      let (head, args) := appHeadAndArgs core
      match head with
      | .const c _ =>
        match ← lookupCtorInfoM ctx cacheRef c with
        | some (numParams, numFields, fieldTys) =>
          if args.length != numParams + numFields || fieldTys.length != numFields then
            pure true
          else
            let paramArgs := args.take numParams
            let fieldArgs := args.drop numParams
            let existVars := existVarsOfLocalEnv localEnv
            let mut j := 0
            for fTy in fieldTys do
              let some fArg := fieldArgs[j]? | return true
              let envArgs := paramArgs ++ fieldArgs.take j
              let instTy :=
                if envArgs.isEmpty then fTy
                else substBVarsAt envArgs.length envArgs false 0 fTy
              if ← isNonPropSortExprM ctx cacheRef 16 [] instTy then
                if ← witnessTypeMayReturnCostedM ctx cacheRef 32 [] existVars fArg then
                  return true
              else if (← typeReturnsCostedM ctx cacheRef true false 32 2048 [] existVars instTy).1 then
                return true
              else if (← typeReturnsCostedM ctx cacheRef true true 32 2048 [] existVars instTy).1 then
                if ← existentialBodyMayPackCostedM ctx cacheRef fuel visited localEnv fArg then
                  return true
              else if (← exprMentionsNonPropSortM ctx cacheRef 16 [] instTy).1 then
                return true
              j := j + 1
            return false
        | none =>
          if AcornArtifacts.nameEq c `ite || AcornArtifacts.nameEq c `dite then
            match args with
            | [_, _, _, tBranch, fBranch] => do
              if ← existentialBodyMayPackCostedM ctx cacheRef fuel visited localEnv tBranch then
                return true
              existentialBodyMayPackCostedM ctx cacheRef fuel visited localEnv fBranch
            | _ => pure true
          else if AcornArtifacts.nameEq c `cond then
            match args with
            | [_, _, tBranch, fBranch] => do
              if ← existentialBodyMayPackCostedM ctx cacheRef fuel visited localEnv tBranch then
                return true
              existentialBodyMayPackCostedM ctx cacheRef fuel visited localEnv fBranch
            | _ => pure true
          else
            match ← lookupCasesOnInfoM ctx cacheRef c with
            | some (minorStart, numMinors) =>
              if args.length != minorStart + numMinors then
                pure true
              else do
                for branch in (args.drop minorStart).take numMinors do
                  if ← existentialBodyMayPackCostedM ctx cacheRef fuel visited localEnv branch then
                    return true
                return false
            | none =>
              if visited.any (AcornArtifacts.nameEq · c) then
                pure true
              else
                match ← lookupOpHelperM ctx cacheRef c with
                | some body =>
                  let (k, inner) := peelMaxLams args.length body
                  let inst := if k == 0 then inner else substBVarsAt k (args.take k) true 0 inner
                  let reduced := (args.drop k).foldl Lean.Expr.app inst
                  let nextEnv := if args.isEmpty then [] else localEnv
                  existentialBodyMayPackCostedM ctx cacheRef fuel (c :: visited) nextEnv reduced
                | none => pure true
      | _ => pure true

private def exprMentionsCostedConstM (ctx : WorkerCtx) (cacheRef : IO.Ref WorkerCache) :
    Nat → Nat → List Name → Lean.Expr → IO Bool
  | _, 0, _, _ => pure true
  | unfoldFuel, walkFuel + 1, visited, e => do
    match e with
    | .mdata _ inner => exprMentionsCostedConstM ctx cacheRef unfoldFuel walkFuel visited inner
    | .const c _ =>
      if isCostedTypeName c || isCostedMkName c || isCostedPureName c || isCostedInstPureName c then
        pure true
      else if visited.any (AcornArtifacts.nameEq · c) then pure false
      else
        match ← lookupTypeDefM ctx cacheRef c with
        | some body =>
          if unfoldFuel == 0 then pure true
          else exprMentionsCostedConstM ctx cacheRef (unfoldFuel - 1) walkFuel (c :: visited) body
        | none => pure false
    | .app fn arg => do
      if ← exprMentionsCostedConstM ctx cacheRef unfoldFuel walkFuel visited fn then pure true
      else exprMentionsCostedConstM ctx cacheRef unfoldFuel walkFuel visited arg
    | .lam _ ty body _ => do
      if ← exprMentionsCostedConstM ctx cacheRef unfoldFuel walkFuel visited ty then pure true
      else exprMentionsCostedConstM ctx cacheRef unfoldFuel walkFuel visited body
    | .forallE _ ty body _ => do
      if ← exprMentionsCostedConstM ctx cacheRef unfoldFuel walkFuel visited ty then pure true
      else exprMentionsCostedConstM ctx cacheRef unfoldFuel walkFuel visited body
    | .letE _ ty val body _ => do
      if ← exprMentionsCostedConstM ctx cacheRef unfoldFuel walkFuel visited ty then pure true
      else if ← exprMentionsCostedConstM ctx cacheRef unfoldFuel walkFuel visited val then pure true
      else exprMentionsCostedConstM ctx cacheRef unfoldFuel walkFuel visited body
    | .proj _ _ s => exprMentionsCostedConstM ctx cacheRef unfoldFuel walkFuel visited s
    | _ => pure false

private def functorIsSafeNonCostedAuxM (ctx : WorkerCtx) (cacheRef : IO.Ref WorkerCache) :
    Nat → List Name → Lean.Expr → IO Bool
  | 0, _, _ => pure false
  | fuel + 1, visited, e => do
    if ← exprMentionsCostedConstM ctx cacheRef 32 2048 [] e then
      return false
    match peelEtaFunctor? e with
    | none => return false
    | some core =>
      let (head, args) := appHeadAndArgs core
      match head with
      | .const c _ =>
        match safeNonCostedBaseFunctorArity? c with
        | some expectedArity => return args.length == expectedArity
        | none =>
          match safeNonCostedTransformerFunctorArity? c with
          | some expectedArity =>
            if args.length == expectedArity then
              match args[expectedArity - 1]? with
              | some innerM => functorIsSafeNonCostedAuxM ctx cacheRef fuel visited innerM
              | none => return false
            else return false
          | none =>
            if visited.any (AcornArtifacts.nameEq · c) then return false
            else
              match ← lookupTypeDefM ctx cacheRef c with
              | some body =>
                let (k, inner) := peelMaxLams args.length body
                let inst := if k == 0 then inner else substBVarsAt k (args.take k) true 0 inner
                let reduced := (args.drop k).foldl Lean.Expr.app inst
                functorIsSafeNonCostedAuxM ctx cacheRef fuel (c :: visited) reduced
              | none => return false
      | _ => return false

private def functorIsSafeNonCostedM (ctx : WorkerCtx) (cacheRef : IO.Ref WorkerCache)
    (e : Lean.Expr) : IO Bool := do
  let isClosed := !e.hasLooseBVars && !e.hasFVar && !e.hasMVar
  if isClosed then
    if let some b := (← cacheRef.get).functorSafe.get? e then
      return b
  let res ← functorIsSafeNonCostedAuxM ctx cacheRef 32 [] e
  if isClosed then
    cacheRef.modify fun c => { c with functorSafe := c.functorSafe.insert e res }
  return res

private def computeDeclArgSpecM (ctx : WorkerCtx) (cacheRef : IO.Ref WorkerCache)
    (c : Name) : Meta.MetaM DeclArgSpec := do
  if let some s := (← cacheRef.get).argSpec.get? c then
    return s
  let res ←
    if let some s := erasedCastArgSpec? c then
      pure s
    else
      match ctx.env.find? c with
      | none => pure ⟨false, false, false, []⟩
      | some (.thmInfo _) => pure ⟨true, false, false, []⟩
      | some info =>
        let saved ← Meta.saveState
        let res? ← Core.withCurrHeartbeats <| tryCatchRuntimeEx (do
          Meta.forallTelescope info.type fun xs body => do
            let retProp ← Meta.isProp body
            let retIsPropType := body.isProp
            if retProp then
              return some ⟨true, retIsPropType, false, []⟩
            let bodyRed ← whnfTypeDeepM cacheRef 12 body
            let retReturnsCosted :=
              (← typeReturnsCostedM ctx cacheRef false false 32 2048 [] [] bodyRed).1
            let mut typeFormerFVars : Array (FVarId × Nat) := #[]
            let mut roles : Array ArgRole := Array.mkEmpty xs.size
            for i in [:xs.size] do
              if h : i < xs.size then
                let x := xs[i]
                let ty ← Meta.inferType x
                let isP ← Meta.withTransparency .all (Meta.isProp ty)
                let isTF ← Meta.withTransparency .all (Meta.isTypeFormerType ty)
                let isNonPropTF ←
                  if !isTF then pure false
                  else
                    Meta.withTransparency .all do
                      Meta.forallTelescopeReducing ty fun _ ret => do
                        let r ← Meta.whnf ret
                        pure (r.isSort && !r.isProp)
                if isNonPropTF then
                  typeFormerFVars := typeFormerFVars.push (x.fvarId!, i)
                if isP || isTF then
                  roles := roles.push .erased
                else
                  let tyRed ← whnfTypeDeepM cacheRef 12 ty
                  if (← typeReturnsCostedM ctx cacheRef false false 32 2048 [] [] tyRed).1 then
                    roles := roles.push .costed
                  else
                    let polyIdxs := collectTypeParamIdxs typeFormerFVars (forallReturnType tyRed) []
                    if polyIdxs.isEmpty then
                      roles := roles.push .value
                    else
                      roles := roles.push (.polyParams polyIdxs)
            return some ⟨false, retIsPropType, retReturnsCosted, roles.toList⟩) (fun _ => do
          saved.restore
          return none)
        match res? with
        | some s =>
          cacheRef.modify fun cache => { cache with argSpec := cache.argSpec.insert c s }
          return s
        | none => return ⟨false, false, false, []⟩
  cacheRef.modify fun cache => { cache with argSpec := cache.argSpec.insert c res }
  return res

private def collectDirectExprConsts : Lean.Expr → Std.HashSet Name → Std.HashSet Name
  | .const c _, acc => acc.insert c
  | .app fn arg, acc => collectDirectExprConsts arg (collectDirectExprConsts fn acc)
  | .lam _ ty body _, acc => collectDirectExprConsts body (collectDirectExprConsts ty acc)
  | .forallE _ ty body _, acc => collectDirectExprConsts body (collectDirectExprConsts ty acc)
  | .letE _ ty val body _, acc =>
    collectDirectExprConsts body (collectDirectExprConsts val (collectDirectExprConsts ty acc))
  | .mdata _ inner, acc => collectDirectExprConsts inner acc
  | .proj _ _ s, acc => collectDirectExprConsts s acc
  | _, acc => acc

private def collectExprConstsTransitiveM (ctx : WorkerCtx) (cacheRef : IO.Ref WorkerCache)
    (e : Lean.Expr) : IO (Std.HashSet Name) := do
  let mut all : Std.HashSet Name := collectDirectExprConsts e {}
  let mut frontier : List Name := all.toList
  let mut expanded : Std.HashSet Name := {}
  for _ in [:16] do
    if frontier.isEmpty then break
    let mut nextFrontier : List Name := []
    for c in frontier do
      if !expanded.contains c then
        expanded := expanded.insert c
        match ← lookupOpHelperM ctx cacheRef c with
        | some body =>
          let found := collectDirectExprConsts body {}
          for d in found do
            if !all.contains d then
              all := all.insert d
              nextFrontier := d :: nextFrontier
        | none => pure ()
    frontier := nextFrontier
  return all

private def buildArgSpecMapM (ctx : WorkerCtx) (cacheRef : IO.Ref WorkerCache)
    (e : Lean.Expr) : Meta.MetaM Unit := do
  let consts ← collectExprConstsTransitiveM ctx cacheRef e
  for c in consts do
    discard (computeDeclArgSpecM ctx cacheRef c)
    discard (isRecElimM ctx cacheRef c)
    discard (isAllowedExtM ctx cacheRef c)
    discard (recMotiveIdxsM ctx cacheRef c)
    discard (lookupTypeDefM ctx cacheRef c)
    discard (lookupOpHelperM ctx cacheRef c)

private def computeDeclRetMetaM (ctx : WorkerCtx) (cacheRef : IO.Ref WorkerCache)
    (closedRet : Bool) (retTy ty : Lean.Expr) : Meta.MetaM (Option (Bool × Bool)) := do
  if (← typeReturnsCostedM ctx cacheRef true false 32 2048 [] [] retTy).1 then
    return some (true, false)
  let rawExist := (← typeReturnsCostedM ctx cacheRef true true 32 2048 [] [] retTy).1
  let saved ← Meta.saveState
  Core.withCurrHeartbeats <| tryCatchRuntimeEx (do
    let targetTy := if closedRet then retTy else ty
    Meta.forallTelescope targetTy fun _ body => do
      if ← Meta.isProp body then
        return some (false, false)
      let bodyRed ← whnfTypeDeepM cacheRef 12 body
      let cBody ←
        if body == retTy then pure false
        else do pure (← typeReturnsCostedM ctx cacheRef true false 32 2048 [] [] body).1
      let cRed ←
        if cBody then pure true
        else if bodyRed == body then pure false
        else do pure (← typeReturnsCostedM ctx cacheRef true false 32 2048 [] [] bodyRed).1
      if cRed then
        return some (true, false)
      let eBody ←
        if rawExist then pure true
        else if body == retTy then pure false
        else do pure (← typeReturnsCostedM ctx cacheRef true true 32 2048 [] [] body).1
      let eRed ←
        if eBody then pure true
        else if bodyRed == body then pure false
        else do pure (← typeReturnsCostedM ctx cacheRef true true 32 2048 [] [] bodyRed).1
      return some (false, eRed)) (fun _ => do
    saved.restore
    return none)

private def declReturnsCostedM (ctx : WorkerCtx) (cacheRef : IO.Ref WorkerCache)
    (ty val : Lean.Expr) : Meta.MetaM Bool := do
  let retTy := forallReturnType ty
  let closedRet := !retTy.hasLooseBVars && !retTy.hasFVar && !retTy.hasMVar
  let (concrete, exist) ←
    if closedRet then
      match (← cacheRef.get).declRetMeta.get? retTy with
      | some cached => pure cached
      | none =>
        match ← computeDeclRetMetaM ctx cacheRef true retTy ty with
        | some p =>
          cacheRef.modify fun c => { c with declRetMeta := c.declRetMeta.insert retTy p }
          pure p
        | none => pure (true, false)
    else
      pure ((← computeDeclRetMetaM ctx cacheRef false retTy ty).getD (true, false))
  if concrete then
    return true
  else if exist then
    existentialBodyMayPackCostedM ctx cacheRef 64 [] [] val
  else
    return false

private def preWarmExprAuxM (ctx : WorkerCtx) (cacheRef : IO.Ref WorkerCache)
    (seenRef : IO.Ref (Std.HashSet Lean.Expr)) (inCosted : Bool) : Nat → Lean.Expr → IO Unit
  | 0, _ => pure ()
  | fuel + 1, e => do
    if (← seenRef.get).contains e then return ()
    seenRef.modify fun s => s.insert e
    match e with
    | .mdata _ inner => preWarmExprAuxM ctx cacheRef seenRef inCosted fuel inner
    | .proj _ _ s => preWarmExprAuxM ctx cacheRef seenRef inCosted fuel s
    | .lam _ ty body _ =>
      if inCosted && !ty.hasLooseBVars && !ty.hasFVar && !ty.hasMVar then
        discard (typeReturnsCostedM ctx cacheRef false false 32 2048 [] [] ty)
      preWarmExprAuxM ctx cacheRef seenRef inCosted fuel ty
      preWarmExprAuxM ctx cacheRef seenRef inCosted fuel body
    | .forallE _ ty body _ =>
      preWarmExprAuxM ctx cacheRef seenRef inCosted fuel ty
      preWarmExprAuxM ctx cacheRef seenRef inCosted fuel body
    | .letE _ ty val body _ =>
      if inCosted && !ty.hasLooseBVars && !ty.hasFVar && !ty.hasMVar then
        discard (typeReturnsCostedM ctx cacheRef false false 32 2048 [] [] ty)
      preWarmExprAuxM ctx cacheRef seenRef inCosted fuel ty
      preWarmExprAuxM ctx cacheRef seenRef inCosted fuel val
      preWarmExprAuxM ctx cacheRef seenRef inCosted fuel body
    | .app _ _ =>
      let (head, args) := appHeadAndArgs e
      match head with
      | .const c _ =>
        if AcornArtifacts.nameEq c `Pure.pure || AcornArtifacts.nameEq c `Pure.mk then
          if let f :: _ := args then
            if !f.hasLooseBVars && !f.hasFVar && !f.hasMVar then
              discard (functorIsSafeNonCostedM ctx cacheRef f)
          if inCosted && AcornArtifacts.nameEq c `Pure.pure then
            if let some aTy := args[2]? then
              if !aTy.hasLooseBVars && !aTy.hasFVar && !aTy.hasMVar then
                discard (typeReturnsCostedM ctx cacheRef false false 32 2048 [] [] aTy)
        if inCosted then
          let spec? := (← cacheRef.get).argSpec.get? c <|> fallbackArgSpec c
          if let some spec := spec? then
            for role in spec.paramRoles do
              if let .polyParams js := role then
                for j in js do
                  if let some t := args[j]? then
                    if !t.hasLooseBVars && !t.hasFVar && !t.hasMVar then
                      discard (typeReturnsCostedM ctx cacheRef false false 32 2048 [] [] t)
      | _ =>
        preWarmExprAuxM ctx cacheRef seenRef inCosted fuel head
      for a in args do
        preWarmExprAuxM ctx cacheRef seenRef inCosted fuel a
    | _ => pure ()

private def runCheckWithCacheSnap (ctx : WorkerCtx) (snap : WorkerCache)
    (useArgSpecs inCosted : Bool) (bucket : ExecPackageBucket) (name : Name)
    (val : Lean.Expr) : Except String Unit :=
  let lookupTypeDef? (n : Name) : Option Lean.Expr :=
    match snap.typeDef.get? n with
    | some v => v
    | none => lookupTypeDefUncached ctx.env n
  let lookupInductInfo? (n : Name) : Option InductLookup :=
    match snap.inductInfo.get? n with
    | some v => v
    | none => lookupInductInfoUncached ctx.env n
  let isRecElim (n : Name) : Bool :=
    match snap.recElim.get? n with
    | some v => v
    | none => isEnvKernelRecursionEliminator ctx.env n
  let isAllowedExt (n : Name) : Bool :=
    match snap.allowedExt.get? n with
    | some v => v
    | none => isAllowedEnvExternal ctx.env n
  let recMotiveIdxs (n : Name) : Option (List Nat) :=
    match snap.recMotiveIdxs.get? n with
    | some v => v
    | none => envRecMotiveIdxs? ctx.env n
  let lookupOpHelper? (n : Name) : Option Lean.Expr :=
    match snap.opHelper.get? n with
    | some v => v
    | none => lookupOpHelperUncached ctx (isRecElim n) n
  let typeReturnsCostedFn (e : Lean.Expr) : Bool :=
    if !e.hasLooseBVars && !e.hasFVar && !e.hasMVar then
      match snap.typeCosted.get? (0, e) with
      | some b => b
      | none => typeReturnsCosted lookupTypeDef? lookupInductInfo? e
    else
      typeReturnsCosted lookupTypeDef? lookupInductInfo? e
  let functorSafeFn (e : Lean.Expr) : Bool :=
    if !e.hasLooseBVars && !e.hasFVar && !e.hasMVar then
      match snap.functorSafe.get? e with
      | some b => b
      | none => functorIsSafeNonCosted lookupTypeDef? e
    else
      functorIsSafeNonCosted lookupTypeDef? e
  let argSpec? : Name → Option DeclArgSpec :=
    if useArgSpecs then snap.argSpec.get? else fun _ => none
  let isNonRecRec := isEnvNonRecursiveRecApp ctx.env
  checkCostedExprAux lookupTypeDef? typeReturnsCostedFn functorSafeFn lookupOpHelper? argSpec?
    isRecElim isAllowedExt isNonRecRec recMotiveIdxs bucket name 2048 inCosted inCosted false false
    false false [] 0 val

private def auditCostedOneDeclM (ctx : WorkerCtx) (cacheRef : IO.Ref WorkerCache)
    (bucket : ExecPackageBucket) (name : Name) (ty val : Lean.Expr) :
    Meta.MetaM (Except String Unit) := do
  let returnsCosted ← declReturnsCostedM ctx cacheRef ty val
  if returnsCosted then
    if ← isPropDeclTypeM cacheRef ty then
      return .ok ()
    buildArgSpecMapM ctx cacheRef val
    let seenRef ← IO.mkRef ({} : Std.HashSet Lean.Expr)
    preWarmExprAuxM ctx cacheRef seenRef true 2048 val
    let snap ← cacheRef.get
    return runCheckWithCacheSnap ctx snap true true bucket name val
  else
    let seenRef ← IO.mkRef ({} : Std.HashSet Lean.Expr)
    preWarmExprAuxM ctx cacheRef seenRef false 2048 val
    let snap ← cacheRef.get
    match runCheckWithCacheSnap ctx snap false false bucket name val with
    | .ok () => return .ok ()
    | .error _ =>
      if ← isPropDeclTypeM cacheRef ty then
        return .ok ()
      buildArgSpecMapM ctx cacheRef val
      let snap2 ← cacheRef.get
      return runCheckWithCacheSnap ctx snap2 true false bucket name val

private def auditCostedOneModuleM (ctx : WorkerCtx) (cacheRef : IO.Ref WorkerCache)
    (mod : Name) (bucket : ExecPackageBucket) : Meta.MetaM (Except String Nat) := do
  if AcornArtifacts.nameEq mod `AcornContracts.Cost then return .ok 0
  let some modIdx := ctx.env.getModuleIdx? mod
    | return .error s!"runtime resource: missing module index for {mod}"
  let some mdata := ctx.env.header.moduleData[modIdx.toNat]?
    | return .error s!"runtime resource: missing module data for {mod}"
  let mut auditedDecls := 0
  let mut errs : Array String := #[]
  for info in mdata.constants do
    match info with
    | .defnInfo dinfo =>
      auditedDecls := auditedDecls + 1
      match ← auditCostedOneDeclM ctx cacheRef bucket dinfo.name dinfo.type dinfo.value with
      | .ok () => pure ()
      | .error err => errs := errs.push s!"[{bucket.label}/{mod}] {err}"
    | .opaqueInfo oinfo =>
      auditedDecls := auditedDecls + 1
      match ← auditCostedOneDeclM ctx cacheRef bucket oinfo.name oinfo.type oinfo.value with
      | .ok () => pure ()
      | .error err => errs := errs.push s!"[{bucket.label}/{mod}] {err}"
    | _ => continue
  unless errs.isEmpty do
    return .error (String.intercalate "\n" errs.toList)
  return .ok auditedDecls

public def auditCostedClosedSubset (env : Environment)
    (loadedModuleBuckets : Array (Name × ExecPackageBucket)) : IO Nat := do
  let executingMods : NameSet :=
    loadedModuleBuckets.foldl (fun acc (m, _) => acc.insert m) {}
  let execModIdxMask : Array Bool :=
    env.header.moduleNames.map fun mod =>
      !AcornArtifacts.nameEq mod `AcornContracts.Cost &&
      (executingMods.contains mod ||
        match AcornModuleInventory.rootModuleTier? mod with
        | some tier => tier.isExecuting
        | none => false)
  let ctx : WorkerCtx := { env, execModIdxMask }
  let runWorker (indices : Array Nat) : IO (Nat × Array (Nat × String)) := do
    let cacheRef ← IO.mkRef ({} : WorkerCache)
    let act : Meta.MetaM (Nat × Array (Nat × String)) := do
      let mut sum := 0
      let mut errs : Array (Nat × String) := #[]
      for idx in indices do
        if h : idx < loadedModuleBuckets.size then
          let (mod, bucket) := loadedModuleBuckets[idx]
          match ← auditCostedOneModuleM ctx cacheRef mod bucket with
          | .ok n => sum := sum + n
          | .error msg => errs := errs.push (idx, msg)
          modify fun (s : Meta.State) => { s with cache := {} }
      return (sum, errs)
    let (res, _) ← (Meta.MetaM.run' act).toIO { fileName := "", fileMap := default } { env }
    return res
  if loadedModuleBuckets.size ≤ 1 then
    let (total, errs) ← runWorker (Array.range loadedModuleBuckets.size)
    unless errs.isEmpty do
      throw (IO.userError (String.intercalate "\n" (errs.toList.map Prod.snd)))
    return total
  let workers := min 8 loadedModuleBuckets.size
  let mut tasks : Array (Task (Except IO.Error (Nat × Array (Nat × String)))) := #[]
  for w in [:workers] do
    let mut workerIndices : Array Nat := #[]
    let mut i := w
    while i < loadedModuleBuckets.size do
      workerIndices := workerIndices.push i
      i := i + workers
    tasks := tasks.push <| ← IO.asTask (runWorker workerIndices)
  let mut total := 0
  let mut allErrs : Array (Nat × String) := #[]
  for task in tasks do
    match task.get with
    | .error err =>
      allErrs := allErrs.push (loadedModuleBuckets.size, toString err)
    | .ok (n, errs) =>
      total := total + n
      allErrs := allErrs ++ errs
  unless allErrs.isEmpty do
    let sorted := allErrs.qsort (fun a b => a.1 < b.1)
    let msgs := (sorted.toList.take 40).map Prod.snd
    throw (IO.userError (String.intercalate "\n" msgs))
  return total

public def syntheticCostedLookup (n : Name) : Option Lean.Expr :=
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
    by decide, by decide, by decide, by decide⟩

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
