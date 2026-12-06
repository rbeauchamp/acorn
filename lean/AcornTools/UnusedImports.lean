module

public import Lean.Setup
public import AcornTools.ModuleInventory
public import AcornTools.Ownership
import Lean.ExtraModUses
import Lean.Parser.Module
import Lean.Elab.Import
import Lean.ResolveName
import Lean.Util.Path
import AcornTools.Artifacts
import AcornTools.CollisionAudit

public section

namespace AcornUnusedImports
open Lean

@[expose] def nameEq : Name → Name → Bool := AcornModuleInventory.nameEq

@[expose] def nameIn (xs : List Name) (n : Name) : Bool :=
  xs.any (nameEq n)

@[expose] def entryModules : List Name :=
  `Bootstrap :: AcornOwnership.executables.toList.map Prod.snd

@[expose] def hotBarrelRoots : List Name := [
  `Acorn,
  `AcornVerif,
  `AcornTools,
  `NativeApp,
  `Acorn.Host.Checkpoint.Codec,
  `Acorn.Host.Checkpoint.Format,
  `AcornContractsVerif.LeanIntentBridge
]

@[expose] def deferredHostAppBarrelRoots : List Name := [
  `Acorn.Host.Viewer.AgentTelemetry,
  `Acorn.Host.Viewer.Buffer,
  `Acorn.Host.Viewer.CoreTelemetry,
  `Acorn.Host.Viewer.FeatureTelemetry,
  `Acorn.Host.Viewer.GoalAchievement,
  `Acorn.Host.Viewer.GoalProtocol,
  `Acorn.Host.Viewer.LifetimeTelemetry,
  `Acorn.Host.Viewer.Line,
  `Acorn.Host.Viewer.NativeContext,
  `Acorn.Host.Viewer.NativeCore,
  `Acorn.Host.Viewer.NativeResources,
  `Acorn.Host.Viewer.TelemetryValue,
  `Acorn.Host.Viewer.WireNumber,
  `Acorn.Host.Viewer.WorldTelemetry
]

@[expose] def allBarrelRoots : List Name :=
  hotBarrelRoots ++ deferredHostAppBarrelRoots

@[expose] def hotReflectionPinModules : List Name := [
  `AcornTools.AxiomPins.AcornCore,
  `AcornTools.AxiomPins.CurrentLearner,
  `AcornTools.AxiomPins.CurrentNumerics,
  `AcornTools.AxiomPins.CurrentWorld,
  `AcornTools.AxiomPins.Host,
  `AcornTools.AxiomPins.Kernel,
  `AcornTools.AxiomPins.V2Primitives,
  `AcornTools.AxiomPins.VerifCore
]

@[expose] def deferredHostAppReflectionPinModules : List Name := [
  `AcornTools.AxiomPins.Viewer
]

@[expose] def allReflectionPinModules : List Name :=
  hotReflectionPinModules ++ deferredHostAppReflectionPinModules

structure AllowedUnusedImport where
  module : Name
  imported : Name
  isExported : Bool
  isMeta : Bool
  reason : String
  deriving DecidableEq, Repr

@[expose] def allowlistedImports : List AllowedUnusedImport := []

@[expose] def AllowedUnusedImport.matchesImport (a : AllowedUnusedImport) (mod : Name)
    (imp : Import) : Bool :=
  nameEq a.module mod && nameEq a.imported imp.module &&
    a.isExported == imp.isExported && a.isMeta == imp.isMeta && !imp.importAll

@[expose] def importSubsumes (a b : Import) : Bool :=
  nameEq a.module b.module &&
    a.isMeta == b.isMeta &&
    (!b.isExported || a.isExported) &&
    (!b.importAll || a.importAll)

@[expose] def importIsSubsumedBy (imp : Import) (prev next : List Import) : Bool :=
  prev.any (fun other => importSubsumes other imp) ||
    next.any (fun other => importSubsumes other imp && !importSubsumes imp other)

@[expose] def findDuplicateImportsAux : List Import → List Import → List Import
  | _, [] => []
  | prev, imp :: rest =>
    if importIsSubsumedBy imp prev rest then
      imp :: findDuplicateImportsAux (imp :: prev) rest
    else
      findDuplicateImportsAux (imp :: prev) rest

@[expose] def isRedundantPrivateInit (hasPrelude : Bool) (imp : Import) : Bool :=
  !hasPrelude && nameEq imp.module `Init &&
    !imp.isExported && !imp.isMeta && !imp.importAll

@[expose] def findRedundantPrivateInits (hasPrelude : Bool) (imps : List Import) : List Import :=
  imps.filter (isRedundantPrivateInit hasPrelude)

@[expose] def findDuplicateImports (imps : List Import) : List Import :=
  findDuplicateImportsAux [] imps

structure Bitset where
  toNat : Nat
  deriving Inhabited, DecidableEq, Repr

@[expose] def Bitset.empty : Bitset := ⟨0⟩

@[expose] def Bitset.singleton (i : Nat) : Bitset := ⟨1 <<< i⟩

@[expose] def Bitset.union (a b : Bitset) : Bitset := ⟨a.toNat ||| b.toNat⟩

@[expose] def Bitset.has (s : Bitset) (i : Nat) : Bool := s.toNat.testBit i

structure NeedsKind where
  isExported : Bool
  isMeta : Bool
  deriving Inhabited, DecidableEq, Repr

@[expose] def NeedsKind.priv : NeedsKind := ⟨false, false⟩

@[expose] def NeedsKind.pub : NeedsKind := ⟨true, false⟩

@[expose] def NeedsKind.metaPriv : NeedsKind := ⟨false, true⟩

@[expose] def NeedsKind.metaPub : NeedsKind := ⟨true, true⟩

@[expose] def NeedsKind.all : List NeedsKind := [.pub, .priv, .metaPub, .metaPriv]

structure Needs where
  pub : Bitset := Bitset.empty
  priv : Bitset := Bitset.empty
  metaPub : Bitset := Bitset.empty
  metaPriv : Bitset := Bitset.empty
  deriving Inhabited, DecidableEq, Repr

@[expose] def Needs.get (n : Needs) (k : NeedsKind) : Bitset :=
  match k.isExported, k.isMeta with
  | true, false => n.pub
  | false, false => n.priv
  | true, true => n.metaPub
  | false, true => n.metaPriv

@[expose] def Needs.set (n : Needs) (k : NeedsKind) (s : Bitset) : Needs :=
  match k.isExported, k.isMeta with
  | true, false => { n with pub := s }
  | false, false => { n with priv := s }
  | true, true => { n with metaPub := s }
  | false, true => { n with metaPriv := s }

@[expose] def Needs.has (n : Needs) (k : NeedsKind) (i : Nat) : Bool := (n.get k).has i

@[expose] def Needs.union (n : Needs) (k : NeedsKind) (s : Bitset) : Needs :=
  n.set k ((n.get k).union s)

@[expose] def Needs.unionAll (a b : Needs) : Needs :=
  ⟨a.pub.union b.pub, a.priv.union b.priv, a.metaPub.union b.metaPub, a.metaPriv.union b.metaPriv⟩

@[expose] def Needs.coversKind (avail req : Needs) (k : NeedsKind) : Bool :=
  let r := req.get k
  let a := avail.get k
  let a' := if !k.isExported then a.union (avail.get { k with isExported := true }) else a
  (r.toNat ^^^ (r.toNat &&& a'.toNat)) == 0

@[expose] def Needs.covers (avail req : Needs) : Bool :=
  NeedsKind.all.all (Needs.coversKind avail req)

@[expose] def addTransitiveImps (transImps : Needs) (imp : Import) (j : Nat)
    (impTransImps : Needs) : Needs :=
  let sj := Bitset.singleton j
  let t :=
    if imp.isExported && !imp.isMeta then
      (transImps.union .pub sj).union .pub (impTransImps.get .pub)
    else transImps
  let t :=
    if !imp.isExported && !imp.isMeta then
      let t := (t.union .priv sj).union .priv (impTransImps.get .pub)
      if imp.importAll then
        t.union .priv ((impTransImps.get .pub).union (impTransImps.get .priv))
      else t
    else t
  let t :=
    if imp.isExported then
      let t := t.union .metaPub (impTransImps.get .metaPub)
      if imp.isMeta then
        (t.union .metaPub sj).union .metaPub
          ((impTransImps.get .pub).union (impTransImps.get .metaPub))
      else t
    else t
  if !imp.isExported then
    let t :=
      if imp.isMeta then
        (t.union .metaPriv sj).union .metaPriv
          ((impTransImps.get .pub).union (impTransImps.get .metaPub))
      else t
    if imp.importAll then
      t.union .metaPriv ((impTransImps.get .metaPub).union (impTransImps.get .metaPriv))
    else
      t.union .metaPriv (impTransImps.get .metaPub)
  else t

@[expose] def unionContribs (xs : List (Import × Needs)) : Needs :=
  xs.foldl (fun acc p => acc.unionAll p.2) {}

@[expose] def greedyRedundantSplit (base needs : Needs) :
    List (Import × Needs) → List (Import × Needs) → List Import × List (Import × Needs)
  | keptRev, [] => ([], keptRev)
  | keptRev, (imp, c) :: rest =>
    let avail := (base.unionAll (unionContribs keptRev)).unionAll (unionContribs rest)
    if avail.covers needs then
      let (dropped, kept) := greedyRedundantSplit base needs keptRev rest
      (imp :: dropped, kept)
    else
      greedyRedundantSplit base needs ((imp, c) :: keptRev) rest

@[expose] def greedyRedundant (base needs : Needs) (cands : List (Import × Needs)) : List Import :=
  (greedyRedundantSplit base needs [] cands).1

structure ObservedUnused where
  module : Name
  isEmptyModule : Bool
  imp : Import
  deriving BEq, Repr

@[expose] def matchesBarrelRoot (root : Name) (obs : ObservedUnused) : Bool :=
  nameEq obs.module root && obs.isEmptyModule &&
    obs.imp.isExported && !obs.imp.isMeta && !obs.imp.importAll

@[expose] def matchesReflectionPinModule (pinMod : Name) (obs : ObservedUnused) : Bool :=
  nameEq obs.module pinMod &&
    !obs.imp.isExported && !obs.imp.isMeta && !obs.imp.importAll

@[expose] def isAllowlistedObserved (barrels reflectionPins : List Name)
    (allowlist : List AllowedUnusedImport) (obs : ObservedUnused) : Bool :=
  barrels.any (fun b => matchesBarrelRoot b obs) ||
    reflectionPins.any (fun p => matchesReflectionPinModule p obs) ||
    allowlist.any (fun a => a.matchesImport obs.module obs.imp)

structure UnusedImportVerdict where
  unexpected : List ObservedUnused
  staleBarrels : List Name
  staleReflectionPins : List Name
  staleAllowlist : List AllowedUnusedImport
  deriving BEq, Repr

@[expose] def judgeUnusedImports (barrels reflectionPins : List Name)
    (allowlist : List AllowedUnusedImport) (observed : List ObservedUnused) :
    UnusedImportVerdict where
  unexpected := observed.filter fun obs =>
    !isAllowlistedObserved barrels reflectionPins allowlist obs
  staleBarrels := barrels.filter fun b =>
    !(observed.any fun obs => matchesBarrelRoot b obs)
  staleReflectionPins := reflectionPins.filter fun p =>
    !(observed.any fun obs => matchesReflectionPinModule p obs)
  staleAllowlist := allowlist.filter fun a =>
    !(observed.any fun obs => a.matchesImport obs.module obs.imp)

@[expose] def UnusedImportVerdict.isOk (v : UnusedImportVerdict) : Bool :=
  v.unexpected.isEmpty && v.staleBarrels.isEmpty &&
    v.staleReflectionPins.isEmpty && v.staleAllowlist.isEmpty

def formatImport (imp : Import) : String :=
  let pub := if imp.isExported then "public " else ""
  let meta_ := if imp.isMeta then "meta " else ""
  let all_ := if imp.importAll then "all " else ""
  s!"{pub}{meta_}import {all_}{imp.module}"

def formatAllowedUnused (a : AllowedUnusedImport) : String :=
  let pub := if a.isExported then "public " else ""
  let meta_ := if a.isMeta then "meta " else ""
  s!"{a.module} -> {pub}{meta_}import {a.imported} ({a.reason})"

private def isDeclMeta' (env : Environment) (declName : Name) : Bool :=
  let inferFor :=
    match declName with
    | .str p s => if s.startsWith "match_" || s == "_unsafe_rec" then p else declName
    | _ => declName
  isMarkedMeta env inferFor || isDeclMeta env inferFor

private def getDepConstName? (env : Environment) (selfConsts : NameSet) (ref : Name) : Option Name :=
  if selfConsts.contains ref || isReservedName env ref ||
      AcornCollisionAudit.isRealizedTheoremName ref then
    none
  else
    match ref with
    | .str p s => if s.startsWith "_simp_" then some p else some ref
    | _ => some ref

private def needsHasCovering (avail : Needs) (k : NeedsKind) (j : Nat) : Bool :=
  avail.has k j || (!k.isExported && avail.has { k with isExported := true } j)

private def addCoveredNeed (selfTrans : Needs) (deps : Needs) (k : NeedsKind) (j : Nat) : Needs :=
  let kEff :=
    if needsHasCovering selfTrans k j then
      k
    else if !k.isMeta && needsHasCovering selfTrans { k with isMeta := true } j then
      { k with isMeta := true }
    else if k.isExported && needsHasCovering selfTrans { k with isExported := false } j then
      { k with isExported := false }
    else if k.isExported && !k.isMeta && needsHasCovering selfTrans .metaPriv j then
      .metaPriv
    else
      k
  deps.union kEff (Bitset.singleton j)

private def visitExprNeeds (env : Environment) (selfConsts : NameSet)
    (indirectUses : Std.HashMap Name (Array ModuleIdx)) (selfTrans : Needs)
    (selfIdx : Nat) (k : NeedsKind) (e : Expr) (deps : Needs) : Needs :=
  Expr.foldConsts e deps fun c deps =>
    match getDepConstName? env selfConsts c with
    | none => deps
    | some c =>
      match env.getModuleIdxFor? c with
      | none => deps
      | some j =>
        let k' := { k with isMeta := k.isMeta && !isDeclMeta' env c }
        if j.toNat != selfIdx then
          let deps := addCoveredNeed selfTrans deps k' j.toNat
          (indirectUses.getD c #[]).foldl (init := deps) fun deps indMod =>
            if needsHasCovering selfTrans k' indMod.toNat ||
                (!k'.isMeta && needsHasCovering selfTrans { k' with isMeta := true } indMod.toNat) then
              addCoveredNeed selfTrans deps k' indMod.toNat
            else deps
        else deps

private def calcModuleNeeds (env : Environment)
    (indirectUses : Std.HashMap Name (Array ModuleIdx)) (selfTrans : Needs)
    (revPreserve : Array Nat) (i : Nat) : Except String Needs := do
  let some modData := env.header.moduleData[i]?
    | throw s!"unused-imports: missing module data at index {i}"
  let mut selfConsts : NameSet := {}
  for cname in modData.constNames do
    selfConsts := selfConsts.insert cname
  let mut needs : Needs := {}
  for ci in modData.constants do
    let pubCI? := if isPrivateName ci.name then none else (env.setExporting true).find? ci.name
    let k : NeedsKind := ⟨pubCI?.isSome, isDeclMeta' env ci.name⟩
    needs := visitExprNeeds env selfConsts indirectUses selfTrans i k ci.type needs
    if let some e := ci.value? (allowOpaque := true) then
      let kv : NeedsKind :=
        if k.isMeta then k
        else ⟨pubCI?.any (·.hasValue (allowOpaque := true)), false⟩
      needs := visitExprNeeds env selfConsts indirectUses selfTrans i kv e needs
  for use in getExtraModUses env i do
    let some j := env.getModuleIdx? use.module
      | throw s!"unused-imports: loaded environment missing extra-use module {use.module}"
    needs := addCoveredNeed selfTrans needs ⟨use.isExported, use.isMeta⟩ j.toNat
  for j in revPreserve do
    for k in NeedsKind.all do
      if selfTrans.has k j then
        needs := needs.union { k with isExported := false } (Bitset.singleton j)
  return needs

private def collectTransDeps (env : Environment) :
    Except String (Std.HashMap Name (Array ModuleIdx) × Array Needs × Array Nat) := do
  let modData := env.header.moduleData
  let mut indirectUses : Std.HashMap Name (Array ModuleIdx) := {}
  let mut transDeps : Array Needs := Array.mkEmpty modData.size
  let mut revPreserve : Array Nat := #[]
  for i in [:modData.size] do
    for e in getIndirectModUses env i do
      indirectUses := indirectUses.alter e.declName fun prev => some ((prev.getD #[]).push i)
    if isExtraRevModUse env i then
      revPreserve := revPreserve.push i
    let some mod := modData[i]?
      | throw s!"unused-imports: missing module data at index {i}"
    let mut t : Needs := {}
    for imp in mod.imports do
      let some j := env.getModuleIdx? imp.module
        | throw s!"unused-imports: loaded environment missing imported module {imp.module}"
      let some depTrans := transDeps[j.toNat]?
        | throw s!"unused-imports: non-topological module index {j.toNat} for import {imp.module}"
      t := addTransitiveImps t imp j.toNat depTrans
    transDeps := transDeps.push t
  return (indirectUses, transDeps, revPreserve)

private def isDirectlyNeeded (imp : Import) (needs : Needs) (jn : Nat) : Bool :=
  if imp.isMeta then
    needs.has .metaPriv jn || (imp.isExported && needs.has .metaPub jn)
  else
    needs.has .priv jn || (imp.isExported && needs.has .pub jn)

private def impArrayEq (a b : Array Import) : Bool :=
  a.size == b.size &&
    List.isEqv a.toList b.toList fun x y =>
      nameEq x.module y.module && x.isExported == y.isExported &&
        x.isMeta == y.isMeta && x.importAll == y.importAll

private def analyzeEnvSlice (env : Environment)
    (indirectUses : Std.HashMap Name (Array ModuleIdx)) (transDeps : Array Needs)
    (revPreserve : Array Nat) (expectedImports? : Option (Std.HashMap Name (Array Import)))
    (targets : Array Name) (start stop : Nat) :
    Except String (Array ObservedUnused × Nat) := do
  let mut observed : Array ObservedUnused := #[]
  let mut checkedCount := 0
  for idx in [start:stop] do
    let some modName := targets[idx]?
      | throw s!"unused-imports: target slice index {idx} out of bounds"
    let some targetIdx := env.getModuleIdx? modName
      | throw s!"unused-imports: target module {modName} absent from loaded environment"
    let i := targetIdx.toNat
    let some modData := env.header.moduleData[i]?
      | throw s!"unused-imports: missing module data for {modName}"
    if let some expectedMap := expectedImports? then
      if let some expected := expectedMap[modName]? then
        unless impArrayEq modData.imports expected do
          throw s!"unused-imports: module {modName} compiled .olean imports disagree with source header (stale artifact)"
    let some selfTrans := transDeps[i]?
      | throw s!"unused-imports: missing transitive dependency map for {modName}"
    let needs ← calcModuleNeeds env indirectUses selfTrans revPreserve i
    let mut baseAvail : Needs := {}
    let mut cands : Array (Nat × Import × Needs) := #[]
    for imp in modData.imports do
      let some j := env.getModuleIdx? imp.module
        | throw s!"unused-imports: missing imported module {imp.module} in {modName}"
      let some depTrans := transDeps[j.toNat]?
        | throw s!"unused-imports: missing transitive map for {imp.module} in {modName}"
      let jn := j.toNat
      let contrib := addTransitiveImps {} imp jn depTrans
      if nameEq imp.module `Init || imp.importAll || isDirectlyNeeded imp needs jn then
        baseAvail := baseAvail.unionAll contrib
      else
        cands := cands.push (jn, imp, contrib)
    let sortedCands := (cands.qsort fun a b => a.1 > b.1).toList.map fun p => (p.2.1, p.2.2)
    unless (baseAvail.unionAll (unionContribs sortedCands)).covers needs do
      throw s!"unused-imports: module {modName} has import needs not covered by its declared imports"
    let redundant := greedyRedundant baseAvail needs sortedCands
    let isEmpty := modData.constants.isEmpty
    for imp in redundant do
      observed := observed.push { module := modName, isEmptyModule := isEmpty, imp }
    checkedCount := checkedCount + 1
  return (observed, checkedCount)

private def analyzeEnvTargets (env : Environment) (targets : Array Name)
    (expectedImports? : Option (Std.HashMap Name (Array Import)) := none) :
    IO (Array ObservedUnused × Nat) := do
  let (indirectUses, transDeps, revPreserve) ← IO.ofExcept (collectTransDeps env)
  if targets.size < 32 then
    IO.ofExcept (analyzeEnvSlice env indirectUses transDeps revPreserve expectedImports?
      targets 0 targets.size)
  else
    let numChunks := 4
    let chunkSize := (targets.size + numChunks - 1) / numChunks
    let mut tasks : Array (Task (Except String (Array ObservedUnused × Nat))) := #[]
    let mut pos := 0
    while pos < targets.size do
      let stop := min (pos + chunkSize) targets.size
      let start := pos
      tasks := tasks.push (Task.spawn fun _ =>
        analyzeEnvSlice env indirectUses transDeps revPreserve expectedImports?
          targets start stop)
      pos := stop
    let results := tasks.map Task.get
    let mut observed : Array ObservedUnused := #[]
    let mut checkedCount := 0
    for r in results do
      let (obs, cnt) ← IO.ofExcept r
      observed := observed ++ obs
      checkedCount := checkedCount + cnt
    return (observed, checkedCount)

private structure HeaderCheckResult where
  errs : List String
  dups : List (Name × Import)
  redundantInits : List (Name × Import)
  compiledImports : Array Import

private def checkSourceHeader (mod : Name) (path : System.FilePath) : IO HeaderCheckResult := do
  let text ← IO.FS.readFile path
  let inputCtx := Parser.mkInputContext text path.toString
  let (header, _, messages) ← Parser.parseHeader inputCtx
  if messages.hasErrors then
    return {
      errs := [s!"header parse error in {path}"]
      dups := []
      redundantInits := []
      compiledImports := #[]
    }
  let compiledImports := Elab.headerToImports header (includeInit := true)
  let explicitImports := Elab.headerToImports header (includeInit := false)
  let hasPrelude := compiledImports.size == explicitImports.size
  let explicitList := explicitImports.toList
  let dups := (findDuplicateImports explicitList).map fun imp => (mod, imp)
  let redundantInits :=
    (findRedundantPrivateInits hasPrelude explicitList).filterMap fun imp =>
      if dups.any (fun p => nameEq p.2.module imp.module && p.2.isExported == imp.isExported &&
          p.2.isMeta == imp.isMeta && p.2.importAll == imp.importAll) then
        none
      else
        some (mod, imp)
  return { errs := [], dups, redundantInits, compiledImports }

private def moduleSourcePath (pkgDir : System.FilePath) (mod : Name) :
    IO System.FilePath := do
  let some parts := AcornArtifacts.moduleComponents? mod
    | throw (IO.userError s!"unused-imports: invalid module path components for {mod}")
  return AcornArtifacts.moduleRelPath pkgDir parts "lean"

private def discoverLocalWorkspaceModules (ctx : AcornArtifacts.GuardContext)
    (rootTracked : Array Name) (requireClean : Bool) :
    IO (Array (Name × Option Name × System.FilePath) × Nat) := do
  let declaredLocalDirs := (ctx.deps.filter (·.isLocalWorkspace)).toList.map (·.dirName)
  if let some pkgsMeta ← AcornArtifacts.symlinkMetadata? "../packages" then
    unless pkgsMeta.type == .dir do
      throw (IO.userError "unused-imports: non-directory local workspace root ../packages")
    let realRoot ← IO.FS.realPath ".."
    let realPackages ← IO.FS.realPath "../packages"
    unless realPackages == realRoot / "packages" do
      throw (IO.userError "unused-imports: ../packages resolves outside repository")
    for entry in ← (System.FilePath.mk "../packages").readDir do
      let name := entry.fileName
      let some _ := AcornModuleInventory.localWorkspacePackageByDir? name
        | throw (IO.userError s!"unused-imports: unadmitted entry in ../packages: {name}")
    for wp in AcornModuleInventory.localWorkspacePackages do
      let wpDir : System.FilePath := wp.relFromLean
      if let some wpMeta ← AcornArtifacts.symlinkMetadata? wpDir then
        unless wpMeta.type == .dir do
          throw (IO.userError s!"unused-imports: non-directory local package {wpDir}")
        let realWp ← IO.FS.realPath wpDir
        unless realWp == realPackages / wp.dirName do
          throw (IO.userError s!"unused-imports: local package {wpDir} resolves outside {realPackages}")
        if (← AcornArtifacts.symlinkMetadata? (wpDir / ".git")).isSome then
          throw (IO.userError s!"unused-imports: local package {wpDir} must not contain nested .git")
        unless declaredLocalDirs.contains wp.dirName do
          throw (IO.userError
            s!"unused-imports: local package packages/{wp.dirName} is absent from lake-manifest.json")
  let mut localDeps : Array (AcornArtifacts.LockedDep × AcornModuleInventory.WorkspacePackage) := #[]
  for dep in ctx.deps do
    if dep.isLocalWorkspace then
      let some wp := AcornModuleInventory.localWorkspacePackageByDir? dep.dirName
        | throw (IO.userError s!"unused-imports: unlisted local workspace package {dep.dirName}")
      localDeps := localDeps.push (dep, wp)
  let pkgTasks ← localDeps.mapM fun (dep, wp) =>
    IO.asTask (prio := .dedicated) do
      let pkgMods ← AcornModuleInventory.localPackageModules wp requireClean
      return (dep, wp, pkgMods)
  let pkgResults := pkgTasks.map Task.get
  let mut out : Array (Name × Option Name × System.FilePath) := #[]
  let mut seen : NameSet := {}
  let mut pkgCount := 0
  for r in pkgResults do
    let (dep, wp, pkgMods) ← match r with
      | .ok v => pure v
      | .error e => throw e
    pkgCount := pkgCount + 1
    for mod in pkgMods do
      if rootTracked.contains mod || seen.contains mod then
        throw (IO.userError
          s!"unused-imports: local workspace module {mod} collides across packages ({dep.dirName})")
      if AcornModuleInventory.isToolingModule mod || AcornModuleInventory.isArchiveModule mod then
        throw (IO.userError
          s!"unused-imports: unsupported tooling or archive module {mod} in {dep.dirName}")
      seen := seen.insert mod
      out := out.push (mod, some dep.name, System.FilePath.mk wp.relFromLean)
  return (out, pkgCount)

private def loadAdmittedModules (arts : NameMap ImportArtifacts) (mods : Array Name)
    (leakEnv : Bool) (base : ImportState := default) : IO Environment := do
  let imps := mods.map fun m => ({ module := m, isExported := true } : Import)
  let (_, state) ← (importModulesCore imps (arts := arts) (isExported := true)).run base
  let state := state.markAllExported
  finalizeImport state (isModule := true) imps {} (leakEnv := leakEnv) (loadExts := false)

private def collectGroupDeps (admitted : AcornArtifacts.AdmittedClosure)
    (allEntries group : Array Name) : IO (Array Import) := do
  let mut seen : NameSet := {}
  let mut out : Array Import := #[]
  for em in group do
    let imps ← AcornArtifacts.readVerifiedImports admitted em
    for imp in imps do
      if !allEntries.contains imp.module && !seen.contains imp.module then
        seen := seen.insert imp.module
        out := out.push { module := imp.module, isExported := true }
  return out

private def analyzeEntryGroup (admitted : AcornArtifacts.AdmittedClosure)
    (arts : NameMap ImportArtifacts) (allEntries group : Array Name)
    (expectedImports : Std.HashMap Name (Array Import)) :
    IO (ImportState × Array ObservedUnused × Nat) := do
  if group.isEmpty then return (default, #[], 0)
  let baseImps ← collectGroupDeps admitted allEntries group
  let (_, baseStateRaw) ← (importModulesCore baseImps (arts := arts) (isExported := true)).run
  let baseState := baseStateRaw.markAllExported
  let mut observed : Array ObservedUnused := #[]
  let mut totalChecked := 0
  for em in group do
    let imps := #[({ module := em, isExported := true } : Import)]
    let (_, state) ← (importModulesCore imps (arts := arts) (isExported := true)).run baseState
    let state := state.markAllExported
    let env ← finalizeImport state (isModule := true) imps {} (leakEnv := false) (loadExts := false)
    let (obs, cnt) ← analyzeEnvTargets env #[em] (some expectedImports)
    observed := observed ++ obs
    totalChecked := totalChecked + cnt
  return (baseStateRaw, observed, totalChecked)

private def awaitTask {α : Type} (t : Task (Except IO.Error α)) : IO α :=
  match t.get with
  | .ok v => pure v
  | .error e => throw e

def audit (includeHostApps : Bool := false) (requireClean : Bool := true) : IO Unit := do
  let allTracked ← AcornModuleInventory.allTrackedModules (requireClean := requireClean)
  let ctx ← AcornArtifacts.newGuardContext allTracked requireClean (some "acorn")
  initSearchPath ctx.sysroot
  let rootActive := allTracked.filter fun mod =>
    !AcornModuleInventory.isArchiveModule mod &&
      (includeHostApps || !AcornModuleInventory.isDeferredHostAppModule mod)
  let (localTagged, localPkgCount) ← discoverLocalWorkspaceModules ctx allTracked requireClean
  let mut tagged : Array (Name × Option Name × System.FilePath) :=
    rootActive.map fun mod => (mod, none, System.FilePath.mk ".")
  tagged := tagged ++ localTagged
  tagged := tagged.qsort fun a b => a.1.toString < b.1.toString
  if tagged.isEmpty then
    throw (IO.userError "unused-imports: no workspace modules discovered")
  let headerTask ← IO.asTask (prio := .dedicated) do
    let mut headerErrs : List String := []
    let mut dupImports : List (Name × Import) := []
    let mut redundantInits : List (Name × Import) := []
    let mut expectedImports : Std.HashMap Name (Array Import) := {}
    for (mod, _, pkgDir) in tagged do
      let srcPath ← moduleSourcePath pkgDir mod
      let res ← checkSourceHeader mod srcPath
      headerErrs := headerErrs ++ res.errs
      dupImports := dupImports ++ res.dups
      redundantInits := redundantInits ++ res.redundantInits
      if res.errs.isEmpty then
        expectedImports := expectedImports.insert mod res.compiledImports
    return (headerErrs, dupImports, redundantInits, expectedImports)
  let requiredMods := tagged.map Prod.fst
  let admitted ← try
    AcornArtifacts.admitBuildClosure ctx requiredMods
      (requireModule := fun _ => true) (includeDeps := true)
  catch err =>
    let _ := headerTask.get
    throw err
  let (headerErrs, dupImports, redundantInits, expectedImports) ← awaitTask headerTask
  for (mod, expectedPkg?, _) in tagged do
    let some info := admitted.verified.find? mod
      | throw (IO.userError s!"unused-imports: module {mod} is absent from admitted build closure")
    unless info.pkgName? == expectedPkg? do
      throw (IO.userError s!"unused-imports: module {mod} package ownership disagrees with manifest")
    unless info.artifacts.companions?.isSome do
      throw (IO.userError s!"unused-imports: module {mod} lacks complete Lean 4 module .olean parts")
  let arts := admitted.importArtifactsMap
  let (entries, shared) := requiredMods.partition fun mod => nameIn entryModules mod
  let (toolEntries, execEntries) := entries.partition AcornModuleInventory.isToolingModule
  let origSearchPath ← searchPathRef.get
  let (observed, totalChecked) ← withImporting do
    try
      searchPathRef.set []
      let mut observed : Array ObservedUnused := #[]
      let mut totalChecked := 0
      let (_, execObs, execCnt) ←
        analyzeEntryGroup admitted arts entries execEntries expectedImports
      observed := observed ++ execObs
      totalChecked := totalChecked + execCnt
      let (toolsBaseRaw, toolObs, toolCnt) ←
        analyzeEntryGroup admitted arts entries toolEntries expectedImports
      observed := observed ++ toolObs
      totalChecked := totalChecked + toolCnt
      if !shared.isEmpty then
        let common ← loadAdmittedModules arts shared true toolsBaseRaw
        let (sharedObs, sharedCnt) ← analyzeEnvTargets common shared (some expectedImports)
        observed := observed ++ sharedObs
        totalChecked := totalChecked + sharedCnt
      return (observed, totalChecked)
    finally
      searchPathRef.set origSearchPath
  unless totalChecked == tagged.size do
    throw (IO.userError s!"unused-imports: inspected {totalChecked} of {tagged.size} workspace modules")
  let activeBarrels := if includeHostApps then allBarrelRoots else hotBarrelRoots
  let activePins := if includeHostApps then allReflectionPinModules else hotReflectionPinModules
  let verdict := judgeUnusedImports activeBarrels activePins allowlistedImports observed.toList
  if headerErrs.isEmpty && dupImports.isEmpty && redundantInits.isEmpty && verdict.isOk then
    IO.println (s!"unused-imports: {tagged.size} workspace modules ({localPkgCount} local packages) " ++
      s!"and {tagged.size} source headers clean ({activeBarrels.length} barrel roots, " ++
      s!"{activePins.length} reflection pin modules, {allowlistedImports.length} allowlisted imports, " ++
      s!"0 duplicates)")
    return
  let mut lines : Array String := #[]
  for e in headerErrs do
    lines := lines.push s!"  header error: {e}"
  for (mod, imp) in dupImports do
    lines := lines.push s!"  duplicate/subsumed import in {mod}: {formatImport imp}"
  for (mod, imp) in redundantInits do
    lines := lines.push s!"  redundant explicit private import in {mod}: {formatImport imp}"
  for obs in verdict.unexpected do
    lines := lines.push s!"  unused direct import in {obs.module}: {formatImport obs.imp}"
  for b in verdict.staleBarrels do
    lines := lines.push s!"  stale barrel root allowlist entry: {b}"
  for p in verdict.staleReflectionPins do
    lines := lines.push s!"  stale reflection pin module allowlist entry: {p}"
  for a in verdict.staleAllowlist do
    lines := lines.push s!"  stale explicit allowlist entry: {formatAllowedUnused a}"
  let shown := (lines.extract 0 80).toList
  let suffix := if lines.size > 80 then s!"\n  ... and {lines.size - 80} more issue(s)" else ""
  throw (IO.userError
    s!"unused-imports: {lines.size} issue(s) detected:\n{String.intercalate "\n" shown}{suffix}")

private structure InspectSpec where
  module : Name
  modStr : String
  olean? : Option System.FilePath := none
  source? : Option System.FilePath := none

private def parseInspectSpecs (args : List String) : Except String (Array InspectSpec) := do
  let rec go (cur? : Option InspectSpec) (acc : Array InspectSpec) :
      List String → Except String (Array InspectSpec)
    | [] =>
      match cur? with
      | none => pure acc
      | some spec => pure (acc.push spec)
    | "--module" :: modStr :: rest =>
      if modStr.isEmpty || modStr.startsWith "-" then
        throw s!"invalid --module value: {modStr}"
      else
        let nextAcc := match cur? with | none => acc | some spec => acc.push spec
        let mod := modStr.toName
        if mod.isAnonymous then
          throw s!"invalid module name: {modStr}"
        else if nextAcc.any (fun s => nameEq s.module mod) then
          throw s!"duplicate --module argument: {modStr}"
        else
          go (some { module := mod, modStr }) nextAcc rest
    | "--olean" :: path :: rest =>
      match cur? with
      | none => throw "--olean requires a preceding --module"
      | some spec =>
        if spec.olean?.isSome then
          throw s!"duplicate --olean for {spec.modStr}"
        else if path.isEmpty then
          throw s!"empty --olean path for {spec.modStr}"
        else
          go (some { spec with olean? := some path }) acc rest
    | "--source" :: path :: rest =>
      match cur? with
      | none => throw "--source requires a preceding --module"
      | some spec =>
        if spec.source?.isSome then
          throw s!"duplicate --source for {spec.modStr}"
        else if path.isEmpty then
          throw s!"empty --source path for {spec.modStr}"
        else
          go (some { spec with source? := some path }) acc rest
    | bad :: _ => throw s!"unexpected --inspect argument: {bad}"
  go none #[] args

private def buildInspectImportArtifacts (olean : System.FilePath) : IO ImportArtifacts := do
  let server := OLeanLevel.server.adjustFileName olean
  let priv := OLeanLevel.private.adjustFileName olean
  let irSig := olean.withExtension "ir.sig"
  let ir := olean.withExtension "ir"
  let mut oleanArr := #[olean]
  if ← server.pathExists then oleanArr := oleanArr.push server
  if ← priv.pathExists then oleanArr := oleanArr.push priv
  let mut irArr := #[]
  if ← irSig.pathExists then irArr := irArr.push irSig
  if ← ir.pathExists then irArr := irArr.push ir
  return ImportArtifacts.ofArrays #[oleanArr, irArr]

def inspect (args : List String) : IO Unit := do
  let specs ← IO.ofExcept (parseInspectSpecs args)
  if specs.isEmpty then return
  let mut expectedImports : Std.HashMap Name (Array Import) := {}
  for spec in specs do
    if let some srcPath := spec.source? then
      let res ← checkSourceHeader spec.module srcPath
      unless res.errs.isEmpty do
        throw (IO.userError (String.intercalate "\n" res.errs))
      expectedImports := expectedImports.insert spec.module res.compiledImports
      for (_, imp) in res.dups do
        IO.println s!"DUP\t{spec.modStr}\t{formatImport imp}"
      for (_, imp) in res.redundantInits do
        IO.println s!"UNUSED\t{spec.modStr}\t{formatImport imp}"
  initSearchPath (← findSysroot)
  let mut arts : NameMap ImportArtifacts := {}
  for spec in specs do
    if let some oleanPath := spec.olean? then
      let ia ← buildInspectImportArtifacts oleanPath
      arts := arts.insert spec.module ia
  let (entrySpecs, sharedSpecs) := specs.partition fun s => nameIn entryModules s.module
  let reportObs (obsArr : Array ObservedUnused) (specMap : Std.HashMap Name String) : IO Unit := do
    for obs in obsArr do
      unless isAllowlistedObserved allBarrelRoots allReflectionPinModules allowlistedImports obs do
        let modStr := specMap.getD obs.module obs.module.toString
        IO.println s!"UNUSED\t{modStr}\t{formatImport obs.imp}"
  let mut specMap : Std.HashMap Name String := {}
  for spec in specs do
    specMap := specMap.insert spec.module spec.modStr
  let expected? := if expectedImports.isEmpty then none else some expectedImports
  withImporting do
    if !sharedSpecs.isEmpty then
      let imps := sharedSpecs.map fun s => ({ module := s.module, isExported := true } : Import)
      let (_, state) ← (importModulesCore imps (arts := arts) (isExported := true)).run
      let state := state.markAllExported
      let env ← finalizeImport state (isModule := true) imps {} (leakEnv := true) (loadExts := false)
      let (obs, _) ← analyzeEnvTargets env (sharedSpecs.map (·.module)) expected?
      reportObs obs specMap
    for spec in entrySpecs do
      let imps := #[({ module := spec.module, isExported := true } : Import)]
      let (_, state) ← (importModulesCore imps (arts := arts) (isExported := true)).run
      let state := state.markAllExported
      let env ← finalizeImport state (isModule := true) imps {} (leakEnv := false) (loadExts := false)
      let (obs, _) ← analyzeEnvTargets env #[spec.module] expected?
      reportObs obs specMap

def run (args : List String) : IO Unit := do
  match args with
  | [] => audit false true
  | ["--host-apps"] => audit true true
  | "--inspect" :: rest => inspect rest
  | _ => throw (IO.userError
      "usage: acorn-gates unused-imports [--host-apps | --inspect --module <mod> [--olean <path>] [--source <path>] ...]")

private theorem bitset_union_assoc (a b c : Bitset) :
    (a.union b).union c = a.union (b.union c) := by
  cases a with
  | mk x =>
    cases b with
    | mk y =>
      cases c with
      | mk z =>
        simp only [Bitset.union, Bitset.mk.injEq]
        exact Nat.or_assoc x y z

private theorem bitset_union_comm (a b : Bitset) :
    a.union b = b.union a := by
  cases a with
  | mk x =>
    cases b with
    | mk y =>
      simp only [Bitset.union, Bitset.mk.injEq]
      exact Nat.or_comm x y

private theorem bitset_union_empty (a : Bitset) :
    a.union Bitset.empty = a := by
  cases a
  simp [Bitset.union, Bitset.empty]

private theorem needs_unionAll_assoc (a b c : Needs) :
    (a.unionAll b).unionAll c = a.unionAll (b.unionAll c) := by
  cases a; cases b; cases c
  simp [Needs.unionAll, bitset_union_assoc]

private theorem needs_unionAll_comm (a b : Needs) :
    a.unionAll b = b.unionAll a := by
  cases a; cases b
  simp [Needs.unionAll, bitset_union_comm]

private theorem needs_unionAll_empty (a : Needs) :
    a.unionAll {} = a := by
  cases a
  simp [Needs.unionAll, bitset_union_empty]

private theorem unionContribs_foldl (acc : Needs) (xs : List (Import × Needs)) :
    xs.foldl (fun a p => a.unionAll p.2) acc = acc.unionAll (unionContribs xs) := by
  induction xs generalizing acc with
  | nil => simp [unionContribs, needs_unionAll_empty]
  | cons p rest ih =>
    simp only [unionContribs, List.foldl_cons]
    rw [ih (acc.unionAll p.2), ih (Needs.unionAll {} p.2)]
    rw [needs_unionAll_comm {} p.2, needs_unionAll_empty, needs_unionAll_assoc]

private theorem unionContribs_cons (p : Import × Needs) (xs : List (Import × Needs)) :
    unionContribs (p :: xs) = p.2.unionAll (unionContribs xs) := by
  change (p :: xs).foldl (fun a q => a.unionAll q.2) {} = p.2.unionAll (unionContribs xs)
  rw [List.foldl_cons, unionContribs_foldl, needs_unionAll_comm {} p.2, needs_unionAll_empty]

theorem greedyRedundantSplit_covers (base needs : Needs)
    (keptRev cands : List (Import × Needs))
    (hCover : ((base.unionAll (unionContribs keptRev)).unionAll (unionContribs cands)).covers needs = true) :
    (base.unionAll (unionContribs (greedyRedundantSplit base needs keptRev cands).2)).covers needs = true := by
  induction cands generalizing keptRev with
  | nil =>
    simp only [greedyRedundantSplit]
    have hNil : unionContribs [] = {} := rfl
    rw [hNil, needs_unionAll_empty] at hCover
    exact hCover
  | cons hd rest ih =>
    rcases hd with ⟨imp, c⟩
    simp only [greedyRedundantSplit]
    split
    · rename_i hAvail
      exact ih keptRev hAvail
    · apply ih ((imp, c) :: keptRev)
      have hEq :
          (base.unionAll (unionContribs ((imp, c) :: keptRev))).unionAll (unionContribs rest) =
            (base.unionAll (unionContribs keptRev)).unionAll (unionContribs ((imp, c) :: rest)) := by
        rw [unionContribs_cons, unionContribs_cons]
        rw [needs_unionAll_comm c (unionContribs keptRev), ← needs_unionAll_assoc,
          needs_unionAll_assoc (base.unionAll (unionContribs keptRev))]
      rw [hEq]
      exact hCover

theorem judgeUnusedImports_isOk_iff (barrels reflectionPins : List Name)
    (allowlist : List AllowedUnusedImport) (observed : List ObservedUnused) :
    (judgeUnusedImports barrels reflectionPins allowlist observed).isOk = true ↔
      (∀ obs ∈ observed, isAllowlistedObserved barrels reflectionPins allowlist obs = true) ∧
      (∀ b ∈ barrels, ∃ obs ∈ observed, matchesBarrelRoot b obs = true) ∧
      (∀ p ∈ reflectionPins, ∃ obs ∈ observed, matchesReflectionPinModule p obs = true) ∧
      (∀ a ∈ allowlist, ∃ obs ∈ observed, a.matchesImport obs.module obs.imp = true) := by
  simp [UnusedImportVerdict.isOk, judgeUnusedImports, List.isEmpty_iff, List.filter_eq_nil_iff,
    and_assoc]

private def impEq (a b : Import) : Bool :=
  nameEq a.module b.module && a.isExported == b.isExported &&
    a.isMeta == b.isMeta && a.importAll == b.importAll

private theorem selfCheck_duplicate_and_allowlist :
    let pubContract : Import := { module := `Regula.Contract, isExported := true }
    let privContract : Import := { module := `Regula.Contract, isExported := false }
    let allContract : Import := { module := `Regula.Contract, isExported := false, importAll := true }
    let metaCmd : Import := { module := `Lean.Elab.Command, isExported := false, isMeta := true }
    let plainCmd : Import := { module := `Lean.Elab.Command, isExported := false }
    let privInit : Import := { module := `Init, isExported := false }
    let pubInit : Import := { module := `Init, isExported := true }
    List.isEqv (findDuplicateImports [pubContract, allContract]) [] impEq = true ∧
    List.isEqv (findDuplicateImports [privContract, privContract]) [privContract] impEq = true ∧
    List.isEqv (findDuplicateImports [pubContract, privContract]) [privContract] impEq = true ∧
    List.isEqv (findDuplicateImports [privContract, pubContract]) [privContract] impEq = true ∧
    List.isEqv (findDuplicateImports [metaCmd, plainCmd]) [] impEq = true ∧
    List.isEqv (findRedundantPrivateInits false [privInit, pubInit]) [privInit] impEq = true ∧
    List.isEqv (findRedundantPrivateInits true [privInit, pubInit]) [] impEq = true ∧
    matchesBarrelRoot `AcornVerif
      ⟨`AcornVerif, true, { module := `Acorn, isExported := true }⟩ = true ∧
    matchesBarrelRoot `AcornVerif
      ⟨`AcornVerif, false, { module := `Acorn, isExported := true }⟩ = false ∧
    matchesBarrelRoot `AcornVerif
      ⟨`AcornVerif, true, { module := `Acorn, isExported := false }⟩ = false ∧
    matchesBarrelRoot `AcornVerif
      ⟨`AcornVerif, true, { module := `Acorn, isExported := false, importAll := true }⟩ = false ∧
    matchesReflectionPinModule `AcornTools.AxiomPins.Kernel
      ⟨`AcornTools.AxiomPins.Kernel, false,
        { module := `AcornVerif.Coverage, isExported := false }⟩ = true ∧
    matchesReflectionPinModule `AcornTools.AxiomPins.Kernel
      ⟨`AcornTools.AxiomPins.Kernel, false,
        { module := `AcornVerif.Coverage, isExported := true }⟩ = false ∧
    matchesReflectionPinModule `AcornTools.AxiomPins.Kernel
      ⟨`AcornTools.AxiomPins.Kernel, false,
        { module := `AcornVerif.Coverage, isExported := false, importAll := true }⟩ = false ∧
    (judgeUnusedImports [`AcornVerif] [`AcornTools.AxiomPins.Kernel] []
      [⟨`AcornVerif, true, { module := `Acorn, isExported := true }⟩,
       ⟨`AcornTools.AxiomPins.Kernel, false,
        { module := `AcornVerif.Coverage, isExported := false }⟩]).isOk = true ∧
    (judgeUnusedImports [`AcornVerif] [`AcornTools.AxiomPins.Kernel] []
      [⟨`AcornVerif, true, { module := `Acorn, isExported := true }⟩]).isOk = false ∧
    (judgeUnusedImports [`AcornVerif] [] []
      [⟨`AcornVerif.Kernel, false,
        { module := `Mathlib.Tactic.Ring, isExported := true }⟩]).isOk = false := by
  decide

end AcornUnusedImports
