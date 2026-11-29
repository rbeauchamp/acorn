module

public import Lean.Environment
public import Lean.Compiler.IR.Basic
public import Lean.Data.NameMap.Basic
public import AcornVerif.Resource.WordKernel
public import AcornTools.Artifacts
import Lean.Compiler.IR.CompilerM
import Lean.Compiler.IR.EmitUtil
import Lean.Compiler.IR.Format
import Lean.Compiler.ModPkgExt
import Lean.Compiler.NameMangling

namespace AcornNativeResourceAudit
open Lean Lean.IR AcornVerif.Resource

public def wordType : IRType → Bool
  | .uint8 | .uint32 | .uint64 | .float | .float32 => true
  | _ => false

public def primitive (name : Name) : Bool :=
  #[`UInt64.land, `UInt64.lor, `UInt64.xor, `UInt64.add, `UInt64.sub,
    `UInt64.div, `UInt64.mod, `UInt64.log2, `UInt32.toUInt64,
    `UInt32.xor, `UInt32.land, `UInt32.shiftRight, `Float32.ofBits, `Float32.toFloat, `UInt64.neg, `UInt64.toFloat, `Float.toBits, `Float.ofBits, `Float.add, `Float.sub, `Float.mul, `Float.div,
    `Float.toFloat32, `Float32.toBits, `Float32.add, `Float32.sub, `Float32.mul, `Float32.div, `UInt64.toFloat32, `UInt32.shiftLeft, `UInt32.lor, `UInt32.sub,
    `UInt32.add, `UInt32.mod, `UInt64.mul, `UInt32.decEq, `UInt32.decLt, `UInt32.decLe,
    `UInt64.shiftLeft, `UInt64.shiftRight, `UInt64.decLt, `UInt64.decLe,
    `UInt64.decEq, `UInt64.toUInt32, `Int32.neg, `Int64.toInt, `Int64.ofInt, `UInt32.toNat, `Int64.neg, `Int32.sub, `Int32.toInt64].contains name

public def intervalReader (name : Name) : Bool :=
  #[`Acorn.Interval32.instDecidableContains, `Acorn.Interval32.saturate].contains name

public def integerEgress (name : Name) : Bool :=
  #[`Int64.toInt, `Int64.ofInt, `UInt32.toNat, `Acorn.Conversion.toI64,
    `Acorn.Host.coordinateCast, `Acorn.Features.durationRemaining].contains name

public def integerIngress (name : Name) : Bool :=
  #[`Int64.ofInt, `Acorn.Host.coordinateFloat, `Acorn.Host.coordinateWord].contains name

public def admittedSignature (declaration : Decl) : Bool :=
  if integerIngress declaration.name then
    declaration.params.size == 1 && declaration.params[0]!.ty == .tobject &&
      declaration.params[0]!.borrow && wordType declaration.resultType
  else if intervalReader declaration.name then
    declaration.params.size == 2 && declaration.params[0]!.ty == .object &&
      declaration.params[0]!.borrow && declaration.params[1]!.ty == .uint32 &&
      wordType declaration.resultType
  else declaration.params.all (fun p => wordType p.ty) &&
    (wordType declaration.resultType ||
      (integerEgress declaration.name && declaration.resultType == .tobject))

public abbrev Joins := List (JoinPointId × Array Param × FnBody)

public inductive Request where
  | decl (name : Name) (calls : List Name)
  | body (owner : Name) (body : FnBody) (calls : List Name)
      (joins : Joins) (jumps : List JoinPointId)

public def extract (env : Environment) (onceSymbols globalSymbols : List String) (startup : Bool) (cutTail : Option Name) (power : Option WordTree) : Nat → Request → Except String WordTree
  | 0, _ => .error "resource extraction depth exceeded"
  | fuel + 1, request => do
    match request with
    | .decl name calls =>
      if calls.contains name then throw s!"recursive resource path: {name}"
      let some declaration := Lean.IR.findEnvDecl env name
        | throw s!"missing compiler IR: {name}"
      unless admittedSignature declaration || (startup && declaration.params.isEmpty &&
          (declaration.resultType == .object || declaration.resultType == .tobject)) do
        throw s!"non-word signature: {name}"
      if name == `Acorn.Portable.powLoopWord then
        if let some body := power then return body.repeatBody 33
      match declaration with
      | .extern .. =>
        unless primitive name do throw s!"unadmitted native primitive: {name}"
        return .step (.primitive name.toString) .done
      | .fdecl _ _ _ body _ => extract env onceSymbols globalSymbols startup cutTail power fuel (.body name body (name :: calls) [] [])
    | .body owner body calls joins jumps =>
      let next (b : FnBody) := extract env onceSymbols globalSymbols startup cutTail power fuel (.body owner b calls joins jumps)
      match body with
      | .vdecl _ ty expression rest =>
        let egress := match expression with
          | .fap name _ => integerEgress owner && integerEgress name && ty == .tobject
          | _ => false
        unless wordType ty || egress || (startup && (ty == .object || ty == .tobject || ty == .tagged)) do throw s!"non-word local in {owner}"
        let instruction ← match expression with
          | .lit (.num _) => pure (.step .literal .done)
          | .ctor info args => do
            unless startup && #[`List.cons, `List.nil, `Option.some, `Option.none].contains info.name &&
                args.size == info.size && info.usize == 0 && info.ssize == 0 do
              throw "unadmitted startup constructor"
            pure (.step (.allocate info.size info.ssize) .done)
          | .box scalar _ => do
            unless startup && wordType scalar do throw "unadmitted scalar boxing"
            pure (.step (.box (toString (repr scalar))) .done)
          | .sproj 0 offset record => do
            let some declaration := Lean.IR.findEnvDecl env owner
              | throw "missing interval reader"
            unless intervalReader owner && admittedSignature declaration &&
                declaration.params[0]!.x == record && ty == .uint32 &&
                (offset == 0 || offset == 4) do throw "unadmitted record projection"
            pure (.step .scalarRead .done)
          | .fap name arguments => do
            if onceSymbols.contains (Lean.getSymbolStem env name) ||
                globalSymbols.contains (Lean.getSymbolStem env name) then
              unless arguments.isEmpty do throw s!"once-cell arguments: {name}"
              let some declaration := Lean.IR.findEnvDecl env name
                | throw s!"missing once-cell IR: {name}"
              unless declaration.params.isEmpty &&
                  (wordType declaration.resultType || (startup &&
                    (declaration.resultType == .object || declaration.resultType == .tobject))) do
                throw s!"non-scalar once-cell: {name}"
              pure (.step (.cacheRead name.toString (onceSymbols.contains (Lean.getSymbolStem env name))) .done)
            else
              let called ← if cutTail == some owner && name == owner then
                  match rest with
                  | .ret (.var _) => pure WordTree.done
                  | _ => throw s!"non-tail cut in {owner}"
                else extract env onceSymbols globalSymbols startup cutTail power fuel (.decl name calls)
              pure (.step (.call name.toString) called)
          | _ => throw s!"unadmitted scalar expression in {owner}"
        return .seq instruction (← next rest)
      | .jdecl id parameters target rest =>
        unless parameters.all (fun p => wordType p.ty) do
          throw s!"non-word join in {owner}"
        if joins.any (fun entry => entry.1 == id) then throw s!"duplicate join in {owner}"
        extract env onceSymbols globalSymbols startup cutTail power fuel (.body owner rest calls ((id, parameters, target) :: joins) jumps)
      | .jmp id arguments =>
        if jumps.contains id then throw s!"cyclic join in {owner}"
        let some (_, parameters, target) := joins.find? (fun entry => entry.1 == id)
          | throw s!"missing join in {owner}"
        unless arguments.size == parameters.size do throw s!"join arity in {owner}"
        return .step .transfer (← extract env onceSymbols globalSymbols startup cutTail power fuel (.body owner target calls joins (id :: jumps)))
      | .case tid _ ty alternatives =>
        unless (tid == `Bool || tid == `UInt8) && ty == .uint8 && alternatives.size == 2 do
          throw s!"unadmitted branch domain in {owner}: {tid}, {repr ty}, {alternatives.size}"
        let mut branches := #[]
        for alternative in alternatives do
          match alternative with
          | .ctor info b =>
            unless (info.name == `Bool.false || info.name == `Bool.true) && !info.isRef do
              throw s!"unadmitted branch constructor in {owner}: {repr info}"
            branches := branches.push (← next b)
          | .default b => branches := branches.push (← next b)
        let some left := branches[0]? | throw s!"missing left branch in {owner}"
        let some right := branches[1]? | throw s!"missing right branch in {owner}"
        return .branch left right
      | .inc _ count _ _ rest =>
        unless startup && count == 1 do throw "unadmitted reference-count operation"
        return .step .retain (← next rest)
      | .ret (.var _) => return .step .transfer .done
      | _ => throw s!"unadmitted control or heap operation in {owner}: {Lean.IR.formatFnBodyHead body}"

public inductive CounterOrigin where
  | counter
  | literal (value : Nat)
  | half
  | zeroGuard
  | other
  deriving BEq

public abbrev Origins := List (VarId × CounterOrigin)

public def origin (facts : Origins) : Arg → CounterOrigin
  | .var id => (facts.find? (fun entry => entry.1 == id)).map Prod.snd |>.getD .other
  | _ => .other

public def expressionOrigin (facts : Origins) : IR.Expr → CounterOrigin
  | .lit (.num value) => .literal value
  | .fap name args =>
    if args.size != 2 then .other
    else if name == `UInt32.shiftRight && origin facts args[0]! == .counter &&
        origin facts args[1]! == .literal 1 then .half
    else if name == `UInt32.decEq && origin facts args[0]! == .counter &&
        origin facts args[1]! == .literal 0 then .zeroGuard
    else .other
  | _ => .other

public def checkHalving (owner : Name) : Nat → FnBody → Origins → Joins →
    List JoinPointId → Option Bool → Except String Nat
  | 0, _, _, _, _, _ => .error "halving extraction depth exceeded"
  | fuel + 1, body, facts, joins, jumps, nonzero => do
    match body with
    | .vdecl id ty expression rest =>
      match expression with
      | .fap name args =>
        if name == owner then
          unless nonzero == some true && args.size == 3 &&
              origin facts args[2]! == .half && ty == .uint64 do
            throw "unproved halving back edge"
          match rest with
          | .ret (.var result) =>
            unless result == id do throw "halving call result is not returned"
            return 1
          | _ => throw "halving call is not in tail position"
      | _ => pure ()
      checkHalving owner fuel rest ((id, expressionOrigin facts expression) :: facts)
        joins jumps nonzero
    | .jdecl id parameters target rest =>
      if joins.any (fun entry => entry.1 == id) then throw "duplicate halving join"
      checkHalving owner fuel rest facts ((id, parameters, target) :: joins) jumps nonzero
    | .jmp id arguments =>
      if jumps.contains id then throw "cyclic halving join"
      let some (_, parameters, target) := joins.find? (fun entry => entry.1 == id)
        | throw "missing halving join"
      unless arguments.size == parameters.size do throw "halving join arity"
      let assigned := (parameters.zip arguments).toList.map fun (parameter, argument) =>
        (parameter.x, origin facts argument)
      checkHalving owner fuel target (assigned ++ facts) joins (id :: jumps) nonzero
    | .case _ id _ alternatives =>
      let guard := origin facts (.var id) == .zeroGuard
      let mut edges := 0
      for alternative in alternatives do
        match alternative with
        | .ctor info branch =>
          let state ← if guard then
              if info.name == `Bool.false then pure (some true)
              else if info.name == `Bool.true then pure (some false)
              else throw "unknown halving guard constructor"
            else pure nonzero
          edges := edges + (← checkHalving owner fuel branch facts joins jumps state)
        | .default branch =>
          if guard then throw "ambiguous halving guard default"
          edges := edges + (← checkHalving owner fuel branch facts joins jumps nonzero)
      return edges
    | .ret (.var _) =>
      unless nonzero == some false do throw "halving return without zero guard"
      return 0
    | _ => throw "unadmitted halving control"

public def extractHalving (env : Environment) (onceSymbols globalSymbols : List String) (owner : Name) : Except String WordTree := do
  let some (.fdecl _ parameters result body _) := Lean.IR.findEnvDecl env owner
    | throw "missing halving compiler declaration"
  unless parameters.size == 3 && parameters[0]!.ty == .uint64 &&
      parameters[1]!.ty == .uint64 && parameters[2]!.ty == .uint32 && result == .uint64 do
    throw "unexpected halving signature"
  let edges ← checkHalving owner 4096 body [(parameters[2]!.x, .counter)] [] [] none
  unless 0 < edges do throw "halving declaration has no recurrence"
  extract env onceSymbols globalSymbols false (some owner) none 4096 (.decl owner [])

public def onceNames : WordTree → List String
  | .done => []
  | .step (.cacheRead name _) next => name :: onceNames next
  | .step _ next => onceNames next
  | .seq first next | .branch first next => onceNames first ++ onceNames next

public def initializerClosure (env : Environment) (onceSymbols globalSymbols : List String) : Nat → List (String × List String) → List InitCell →
    Except String (List InitCell)
  | 0, _, _ => .error "initializer closure depth exceeded"
  | fuel + 1, pending, admitted => do
    match pending with
    | [] => return admitted
    | (name, ancestors) :: rest =>
      if ancestors.contains name then throw s!"cyclic initializer: {name}"
      if admitted.any (fun cell => cell.name == name) then
        initializerClosure env onceSymbols globalSymbols fuel rest admitted
      else
        let tree ← extract env onceSymbols globalSymbols true none none 4096 (.decl name.toName [])
        initializerClosure env onceSymbols globalSymbols fuel
          ((onceNames tree).map (fun child => (child, name :: ancestors)) ++ rest)
          (⟨name, tree⟩ :: admitted)

public def roots : Array (Name × Nat) :=
  #[(`Acorn.Binary32.add, 9), (`Acorn.Binary32.sub, 9),
    (`Acorn.Binary32.mul, 9), (`Acorn.Binary32.div, 9), (`Acorn.Binary32.ofUInt64, 5),
    (`Acorn.Binary64.add, 9), (`Acorn.Binary64.sub, 9), (`Acorn.Binary64.mul, 9),
    (`Acorn.Binary64.div, 9), (`Acorn.Binary64.ofUInt64, 5),
    (`Acorn.Word.multiplyHigh, 69), (`Acorn.Word.below, 71),
    (`Acorn.Host.coordinateFloatWord, 18), (`Acorn.Host.coordinateFloat, 22),
    (`Acorn.Host.coordinateWord, 3), (`Acorn.Binary64.less, 48), (`Acorn.Conversion.toI32Word, 59), (`Acorn.Portable.powerOfTwoWord, 9),
    (`Acorn.Rounding.nearestEvenWord, 24), (`Acorn.Rounding.wordShift64, 35),
    (`Acorn.Conversion.roundedNormal, 46), (`Acorn.Conversion.subnormalFractionWord, 70),
    (`Acorn.Conversion.normalMagnitude, 78),
    (`Acorn.Conversion.ofI64Word, 15), (`Acorn.Conversion.ofI32Word, 19),
    (`Acorn.Conversion.narrow, 105), (`Acorn.Portable.expSeries, 254),
    (`Acorn.Portable.lnSeries, 186), (`Acorn.Conversion.widen, 65), (`Acorn.Binary32.less, 48),
    (`Acorn.Binary32.numericallyEqual, 54), (`Acorn.Binary32.lessOrEqual, 70),
    (`Acorn.Binary32.isZero, 7), (`Acorn.Conversion.toI64Word, 60),
    (`Acorn.Host.floor32, 69), (`Acorn.Portable.exp, 762), (`Acorn.Portable.ln, 658), (`Acorn.Portable.pow, 1396), (`Acorn.Conversion.cappedTrunc128, 45),
    (`Acorn.Features.durationWord, 128), (`Acorn.Binary32.positiveDecidable, 22),
    (`Acorn.Binary32.instDecidableFinite, 9), (`Acorn.Binary64.instDecidableFinite, 9),
    (`Acorn.Interval32.orderedDecidable, 70),
    (`Acorn.Interval32.instDecidableContains, 113), (`Acorn.Interval32.saturate, 114), (`Acorn.Conversion.toI64, 64),
    (`Acorn.Host.coordinateCast, 143), (`Acorn.Features.durationRemaining, 132)]

private def splitOnSepAux (sep : List Char) : Nat → List Char → List Char → List (List Char)
  | 0, rest, cur => [(cur.reverse ++ rest)]
  | _ + 1, [], cur => [cur.reverse]
  | fuel + 1, c :: rest, cur =>
    if !sep.isEmpty && sep.isPrefixOf (c :: rest) then
      cur.reverse :: splitOnSepAux sep fuel ((c :: rest).drop sep.length) []
    else
      splitOnSepAux sep fuel rest (c :: cur)

private def splitOnSep (s sep : String) : List String :=
  let cs := s.toList
  (splitOnSepAux sep.toList (cs.length + 1) cs []).map String.ofList

public def splitEagerInitializerLine (pkgPrefix line : String) : Except String (Option (String × String)) := do
  let parts := splitOnSep line " = _init_"
  match parts with
  | [_] => return none
  | [symbol, rhs] =>
    unless rhs == symbol ++ "();" do
      throw s!"ambiguous numerical initializer: {line}"
    let symChars := symbol.toList
    let pfxChars := pkgPrefix.toList
    unless pfxChars.isPrefixOf symChars do
      throw s!"unrecognized numerical symbol (expected prefix {pkgPrefix}): {symbol}"
    let body := String.ofList (symChars.drop pfxChars.length)
    if body.isEmpty then
      throw s!"empty mangled initializer stem: {symbol}"
    return some (symbol, body)
  | _ => throw s!"malformed numerical initializer: {line}"

private def readVerifiedC (irCPaths : NameMap System.FilePath) (owner : Name) : IO String := do
  let some path := irCPaths.find? owner
    | throw (IO.userError s!"native resource: missing verified C artifact for {owner}")
  let entryMeta ← path.symlinkMetadata
  unless entryMeta.type == .file do
    throw (IO.userError s!"native resource: non-regular C artifact for {owner}: {path}")
  IO.FS.readFile path

public def readOnceSymbols (env : Environment) (admitted : Array Name)
    (irCPaths : NameMap System.FilePath) : IO (List String) := do
  let mut result := []
  for owner in admitted do
    if (env.getModuleIdx? owner).isSome then
      let lines := (← readVerifiedC irCPaths owner).splitOn "\n"
      let declarations := ["uint8_t", "uint32_t", "uint64_t", "float", "double", "lean_object*"].map
        fun ty => (ty, lines.filter (·.contains s!"static {ty} "))
      for line in lines do
        let declarationStart := "static lean_once_cell_t "
        let suffix := "_once = LEAN_ONCE_CELL_INITIALIZER;"
        if line.startsWith declarationStart && line.endsWith suffix then
          let symbol := ((line.drop declarationStart.length).toString.dropEnd suffix.length).toString
          unless declarations.any (fun (ty, held) =>
              held.any (·.contains s!"static {ty} {symbol};")) do
            continue
          result := symbol :: result
  return result

public def eagerInitializers (env : Environment) (admitted : Array Name)
    (irCPaths : NameMap System.FilePath) : IO (Array (Name × Name × String)) := do
  let mut entries : Array (Name × Name × String) := #[]
  for mod in admitted do
    let some modIdx := env.getModuleIdx? mod | continue
    let pkgPrefix := Lean.mkPackageSymbolPrefix (env.getModulePackageByIdx? modIdx)
    let source ← readVerifiedC irCPaths mod
    for line in source.splitOn "\n" do
      if let some (symbol, body) ← IO.ofExcept (splitEagerInitializerLine pkgPrefix line) then
        let some name := Lean.Name.demangle? body
          | throw (IO.userError s!"malformed mangled initializer symbol in {mod}: {symbol}")
        unless Lean.getSymbolStem env name == symbol && (Lean.IR.findEnvDecl env name).isSome do
          throw (IO.userError s!"initializer without matching IR in {mod}: {symbol}")
        entries := entries.push (mod, name, symbol)
  if entries.isEmpty then
    throw (IO.userError "no eager initializers discovered across admitted native modules")
  return entries

private def declOwner? (env : Environment) (name : Name) : Option Name := do
  let idx ← env.getModuleIdxFor? name
  env.header.moduleNames[idx.toNat]?

private def deriveRootModules (env : Environment) (admitted : Array Name)
    (seedDecls : Array Name) : IO NameSet := do
  let mut pending := seedDecls
  let mut seenDecls : NameSet := {}
  let mut modules : NameSet := {}
  while !pending.isEmpty do
    let some decl := pending.back? | throw (IO.userError "lost IR root-module work item")
    pending := pending.pop
    if seenDecls.contains decl then continue
    seenDecls := seenDecls.insert decl
    if let some owner := declOwner? env decl then
      if admitted.contains owner then
        modules := modules.insert owner
        if let some irDecl := Lean.IR.findEnvDecl env decl then
          if !irDecl.isExtern then
            pending := pending ++ Lean.IR.collectUsedDecls env [irDecl]
  if modules.isEmpty then
    throw (IO.userError "native resource: derived empty root module inventory")
  for mod in modules do
    unless admitted.contains mod && (env.getModuleIdx? mod).isSome do
      throw (IO.userError s!"native resource: unadmitted root module {mod}")
  return modules

@[expose] public def reviewedNonNumericalInitializers : List (Name × Name) :=
  [(`Acorn.Host.Geometry, `Acorn.Host.RawWorldConfig.maxSide),
    (`Acorn.SwiftTd, `Acorn.SwiftTd.ExploreRate.never),
    (`Acorn.SwiftTd, `Acorn.NumericState.firstLoopElement._redArg._boxed_const_1),
    (`Acorn.SwiftTd, `Acorn.NumericState.checksumMultiplier)]

@[expose] public def isReviewedNonNumericalInitializer (mod declName : Name) : Bool :=
  reviewedNonNumericalInitializers.any fun (m, d) =>
    AcornArtifacts.nameEq m mod && AcornArtifacts.nameEq d declName

public unsafe def audit (closure : AcornArtifacts.AdmittedClosure) (admitted : Array Name)
    (irCPaths : NameMap System.FilePath) : IO Unit := do
  if admitted.isEmpty then
    throw (IO.userError "native resource: empty admitted native module set")
  let nonEntry := admitted.filter fun mod => !(`Entry).isPrefixOf mod
  if nonEntry.isEmpty then
    throw (IO.userError "native resource: no non-entry native modules to import")
  let imports := nonEntry.map fun mod => { module := mod, importAll := true : Import }
  AcornArtifacts.withAdmittedImportModules closure imports {}
    (checkLakeOutputs := true)
    (requireObj := fun mod => admitted.contains mod)
    fun env => do
      for mod in nonEntry do
        unless (env.getModuleIdx? mod).isSome do
          throw (IO.userError s!"native resource: admitted module {mod} did not enter environment")
      for entry in env.header.modules do
        let mod := entry.module
        if (`Init).isPrefixOf mod || (`Std).isPrefixOf mod then
          unless closure.coreArtifacts.contains mod do
            throw (IO.userError s!"native resource: standard module {mod} is absent from admitted sysroot")
        else
          unless admitted.contains mod do
            throw (IO.userError s!"native resource: unadmitted module {mod} entered compiled environment")
          let some info := closure.verified.find? mod
            | throw (IO.userError s!"native resource: module {mod} is absent from admitted build closure")
          unless AcornArtifacts.execPackageImportAllowed info.pkgName? mod do
            throw (IO.userError s!"native resource: proof/tooling module {mod} entered compiled environment")
      let eagerEntries ← eagerInitializers env admitted irCPaths
      let globalSymbols := eagerEntries.toList.map (·.2.2)
      let onceSymbols ← readOnceSymbols env admitted irCPaths
      let seedDecls := #[`Acorn.Portable.powLoopWord] ++ roots.map Prod.fst
      let rootModules ← deriveRootModules env admitted seedDecls
      let loop ← match extractHalving env onceSymbols globalSymbols `Acorn.Portable.powLoopWord with
        | .ok tree => pure tree
        | .error reason => throw (IO.userError s!"native resource: {reason}")
      IO.println s!"native resource: powLoopWord: ≤ 33 × {loop.bound} abstract units; checked u32 halving"
      let mut reachedCaches := onceNames loop
      for (root, limit) in roots do
        match extract env onceSymbols globalSymbols false none (some loop) 4096 (.decl root []) with
        | .error reason => throw (IO.userError s!"native resource: {reason}")
        | .ok tree =>
          reachedCaches := reachedCaches ++ onceNames tree
          let some admittedTree := tree.admit limit
            | throw (IO.userError s!"native resource: {root}: bound {tree.bound} exceeds budget {limit}")
          IO.println s!"native resource: {root}: ≤ {admittedTree.tree.bound}/{limit} abstract units; only admitted scalar operations and bounded integer adapters"
      for (mod, declName) in reviewedNonNumericalInitializers do
        unless rootModules.contains mod &&
            eagerEntries.any (fun (m, d, _) => m == mod && d == declName) do
          throw (IO.userError s!"native resource: stale reviewed non-numerical initializer ({mod}, {declName})")
      let mut startupEager : List String := []
      for (mod, declName, _) in eagerEntries do
        if rootModules.contains mod && !isReviewedNonNumericalInitializer mod declName then
          startupEager := declName.toString :: startupEager
      if startupEager.isEmpty then
        throw (IO.userError "native resource: derived empty numerical startup initializer set")
      let cells ← match initializerClosure env onceSymbols globalSymbols 4096
          ((startupEager ++ reachedCaches).map (·, [])) [] with
        | .ok cells => pure cells
        | .error reason => throw (IO.userError s!"native resource: {reason}")
      unless cells.length ≤ 68 && initCredit (fun _ => 1) cells ≤ 575 do
        throw (IO.userError s!"numerical initializer count ({cells.length}) or startup budget ({initCredit (fun _ => 1) cells}) exceeded")
      IO.println s!"native resource: {cells.length} distinct numerical cached initializers; startup/first-use bound {initCredit (fun _ => 1) cells} abstract units"

private def splitInitResultMatches (expected : Option (String × String)) :
    Except String (Option (String × String)) → Bool
  | .ok actual => actual == expected
  | .error _ => false

private theorem splitEagerInitializerLine_acorn_ok :
    splitInitResultMatches (some ("lp_acorn_A_x", "A_x"))
      (splitEagerInitializerLine "lp_acorn_"
        "lp_acorn_A_x = _init_lp_acorn_A_x();") = true := by decide

private theorem splitEagerInitializerLine_external_pkg_ok :
    splitInitResultMatches (some ("lp_p_x2dq_M_x", "M_x"))
      (splitEagerInitializerLine "lp_p_x2dq_"
        "lp_p_x2dq_M_x = _init_lp_p_x2dq_M_x();") = true := by decide

private theorem splitEagerInitializerLine_wrong_prefix_rejected :
    (splitEagerInitializerLine "lp_acorn_"
      "lp_other_F = _init_lp_other_F();").isOk = false := by decide

private theorem splitEagerInitializerLine_ambiguous_rhs_rejected :
    (splitEagerInitializerLine "lp_acorn_"
      "lp_acorn_A = _init_lp_acorn_B();").isOk = false := by decide

private theorem splitEagerInitializerLine_empty_stem_rejected :
    (splitEagerInitializerLine "lp_acorn_"
      "lp_acorn_ = _init_lp_acorn_();").isOk = false := by decide

private theorem splitEagerInitializerLine_multiple_eq_rejected :
    (splitEagerInitializerLine "lp_acorn_"
      "lp_acorn_A = _init_lp_acorn_A = _init_lp_acorn_A();").isOk = false := by decide

private theorem isReviewedNonNumericalInitializer_closed :
    isReviewedNonNumericalInitializer `Acorn.Host.Geometry `Acorn.Host.RawWorldConfig.maxSide = true ∧
    isReviewedNonNumericalInitializer `Acorn.SwiftTd `Acorn.SwiftTd.ExploreRate.never = true ∧
    isReviewedNonNumericalInitializer `Acorn.SwiftTd `Acorn.NumericState.firstLoopElement._redArg._boxed_const_1 = true ∧
    isReviewedNonNumericalInitializer `Acorn.SwiftTd `Acorn.NumericState.checksumMultiplier = true ∧
    isReviewedNonNumericalInitializer `Acorn.SwiftTd `Acorn.Binary32.one = false ∧
    isReviewedNonNumericalInitializer `Acorn.Encoding `Acorn.Host.RawWorldConfig.maxSide = false ∧
    isReviewedNonNumericalInitializer `Acorn.Host.Geometry `Acorn.Host.coordinateFloat = false ∧
    isReviewedNonNumericalInitializer `Acorn.Portable `Acorn.Portable.expCoefficients = false := by
  decide

end AcornNativeResourceAudit
