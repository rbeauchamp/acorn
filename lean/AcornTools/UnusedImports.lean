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

private structure FastBitset where
  words : Array UInt64
  deriving Inhabited

private def FastBitset.empty (numWords : Nat) : FastBitset :=
  ⟨Array.replicate numWords 0⟩

private def FastBitset.has (s : FastBitset) (i : Nat) : Bool :=
  let w := i >>> 6
  if h : w < s.words.size then
    ((s.words[w] >>> (i &&& 63).toUInt64) &&& 1) != 0
  else
    false

private def FastBitset.setBit (s : FastBitset) (i : Nat) : FastBitset :=
  let w := i >>> 6
  let mask : UInt64 := (1 : UInt64) <<< (i &&& 63).toUInt64
  if h : w < s.words.size then
    let cur := s.words[w]
    if (cur &&& mask) != 0 then s
    else ⟨s.words.set w (cur ||| mask) h⟩
  else
    let grown := s.words ++ Array.replicate (w + 1 - s.words.size) 0
    ⟨grown.setIfInBounds w mask⟩

private def FastBitset.unionIntoLoop (src : Array UInt64) (n : Nat) :
    Nat → Array UInt64 → Array UInt64
  | 0, words => words
  | rem + 1, words =>
    let w := n - (rem + 1)
    if hw : w < words.size then
      if hs : w < src.size then
        let sv := src[w]
        if sv != 0 then
          let dv := words[w]
          let nv := dv ||| sv
          if nv != dv then
            unionIntoLoop src n rem (words.set w nv hw)
          else
            unionIntoLoop src n rem words
        else
          unionIntoLoop src n rem words
      else
        unionIntoLoop src n rem words
    else
      unionIntoLoop src n rem words

private def FastBitset.unionInto (dst src : FastBitset) : FastBitset :=
  let base :=
    if dst.words.size < src.words.size then
      dst.words ++ Array.replicate (src.words.size - dst.words.size) 0
    else
      dst.words
  let n := src.words.size
  ⟨unionIntoLoop src.words n n base⟩

private structure FastNeeds where
  pub : FastBitset
  priv : FastBitset
  metaPub : FastBitset
  metaPriv : FastBitset
  deriving Inhabited

private def FastNeeds.empty (numWords : Nat) : FastNeeds :=
  let z := FastBitset.empty numWords
  ⟨z, z, z, z⟩

private def FastNeeds.has (n : FastNeeds) (k : NeedsKind) (i : Nat) : Bool :=
  match k.isExported, k.isMeta with
  | true, false => n.pub.has i
  | false, false => n.priv.has i
  | true, true => n.metaPub.has i
  | false, true => n.metaPriv.has i

private def FastNeeds.setBit (n : FastNeeds) (k : NeedsKind) (i : Nat) : FastNeeds :=
  match k.isExported, k.isMeta with
  | true, false => { n with pub := n.pub.setBit i }
  | false, false => { n with priv := n.priv.setBit i }
  | true, true => { n with metaPub := n.metaPub.setBit i }
  | false, true => { n with metaPriv := n.metaPriv.setBit i }

private def FastNeeds.unionAll (a b : FastNeeds) : FastNeeds :=
  ⟨a.pub.unionInto b.pub, a.priv.unionInto b.priv,
    a.metaPub.unionInto b.metaPub, a.metaPriv.unionInto b.metaPriv⟩

private def FastNeeds.coversPairLoop (a b req : FastNeeds) (n : Nat) : Nat → Bool
  | 0 => true
  | rem + 1 =>
    let w := n - (rem + 1)
    let aPub := a.pub.words.getD w 0 ||| b.pub.words.getD w 0
    let rPub := req.pub.words.getD w 0
    if (rPub &&& aPub) != rPub then false
    else
      let aPriv := a.priv.words.getD w 0 ||| b.priv.words.getD w 0 ||| aPub
      let rPriv := req.priv.words.getD w 0
      if (rPriv &&& aPriv) != rPriv then false
      else
        let aMetaPub := a.metaPub.words.getD w 0 ||| b.metaPub.words.getD w 0
        let rMetaPub := req.metaPub.words.getD w 0
        if (rMetaPub &&& aMetaPub) != rMetaPub then false
        else
          let aMetaPriv := a.metaPriv.words.getD w 0 ||| b.metaPriv.words.getD w 0 ||| aMetaPub
          let rMetaPriv := req.metaPriv.words.getD w 0
          if (rMetaPriv &&& aMetaPriv) != rMetaPriv then false
          else
            coversPairLoop a b req n rem

private def FastNeeds.coversPair (a b req : FastNeeds) : Bool :=
  let n := max (max req.pub.words.size req.priv.words.size)
    (max req.metaPub.words.size req.metaPriv.words.size)
  coversPairLoop a b req n n

private def addTransitiveImpsFast (transImps : FastNeeds) (imp : Import) (j : Nat)
    (impTransImps : FastNeeds) : FastNeeds :=
  let pub :=
    if imp.isExported && !imp.isMeta then
      (transImps.pub.setBit j).unionInto impTransImps.pub
    else transImps.pub
  let priv :=
    if !imp.isExported && !imp.isMeta then
      let p := (transImps.priv.setBit j).unionInto impTransImps.pub
      if imp.importAll then p.unionInto impTransImps.priv else p
    else transImps.priv
  let metaPub :=
    if imp.isExported then
      let mp := transImps.metaPub.unionInto impTransImps.metaPub
      if imp.isMeta then (mp.setBit j).unionInto impTransImps.pub else mp
    else transImps.metaPub
  let metaPriv :=
    if !imp.isExported then
      let mp := transImps.metaPriv.unionInto impTransImps.metaPub
      let mp := if imp.isMeta then (mp.setBit j).unionInto impTransImps.pub else mp
      if imp.importAll then mp.unionInto impTransImps.metaPriv else mp
    else transImps.metaPriv
  ⟨pub, priv, metaPub, metaPriv⟩

private def buildSuffixLoop (cands : Array (Import × FastNeeds)) :
    Nat → Array FastNeeds → Array FastNeeds
  | 0, suffix => suffix
  | idx + 1, suffix =>
    let c := (cands.getD idx (default, FastNeeds.empty 0)).2
    let next := suffix.getD (idx + 1) (FastNeeds.empty 0)
    buildSuffixLoop cands idx (suffix.setIfInBounds idx (next.unionAll c))

private def buildSuffix (numWords : Nat) (cands : Array (Import × FastNeeds)) : Array FastNeeds :=
  buildSuffixLoop cands cands.size (Array.replicate (cands.size + 1) (FastNeeds.empty numWords))

private def greedyPassLoop (needs : FastNeeds) (cands : Array (Import × FastNeeds))
    (suffix : Array FastNeeds) : Nat → Nat → FastNeeds → Array Import → List Import
  | 0, _, _, dropped => dropped.toList
  | rem + 1, i, baseKept, dropped =>
    if hi : i < cands.size then
      let (imp, c) := cands[i]
      let suf := suffix.getD (i + 1) (FastNeeds.empty 0)
      if FastNeeds.coversPair baseKept suf needs then
        greedyPassLoop needs cands suffix rem (i + 1) baseKept (dropped.push imp)
      else
        greedyPassLoop needs cands suffix rem (i + 1) (baseKept.unionAll c) dropped
    else
      dropped.toList

private def greedyRedundantFast (numWords : Nat) (base needs : FastNeeds)
    (cands : Array (Import × FastNeeds)) : Option (List Import) :=
  let suffix := buildSuffix numWords cands
  let totalSuf := suffix.getD 0 (FastNeeds.empty numWords)
  if FastNeeds.coversPair base totalSuf needs then
    some (greedyPassLoop needs cands suffix cands.size 0 base #[])
  else
    none

private def isDeclMeta' (env : Environment) (declName : Name) : Bool :=
  let inferFor :=
    match declName with
    | .str p s => if s.startsWith "match_" || s == "_unsafe_rec" then p else declName
    | _ => declName
  isMarkedMeta env inferFor || isDeclMeta env inferFor

private def needsHasCoveringFast (avail : FastNeeds) (k : NeedsKind) (j : Nat) : Bool :=
  avail.has k j || (!k.isExported && avail.has { k with isExported := true } j)

private def addCoveredNeedFast (selfTrans : FastNeeds) (deps : FastNeeds) (k : NeedsKind)
    (j : Nat) : FastNeeds :=
  let kEff :=
    if needsHasCoveringFast selfTrans k j then
      k
    else if !k.isMeta && needsHasCoveringFast selfTrans { k with isMeta := true } j then
      { k with isMeta := true }
    else if k.isExported && needsHasCoveringFast selfTrans { k with isExported := false } j then
      { k with isExported := false }
    else if k.isExported && !k.isMeta && needsHasCoveringFast selfTrans .metaPriv j then
      .metaPriv
    else
      k
  deps.setBit kEff j

private def kindBit (k : NeedsKind) : UInt8 :=
  match k.isExported, k.isMeta with
  | false, false => 1
  | true, false => 2
  | false, true => 4
  | true, true => 8

private abbrev ConstMetaCache := Std.HashMap Name (Option (Nat × Bool × Array ModuleIdx))

private def lookupConstMeta (env : Environment)
    (indirectUses : Std.HashMap Name (Array ModuleIdx)) (cache : ConstMetaCache) (ref : Name) :
    Option (Nat × Bool × Array ModuleIdx) × ConstMetaCache :=
  match cache[ref]? with
  | some v => (v, cache)
  | none =>
    let res : Option (Nat × Bool × Array ModuleIdx) :=
      if isReservedName env ref || AcornCollisionAudit.isRealizedTheoremName ref then
        none
      else
        let c := match ref with
          | .str p s => if s.startsWith "_simp_" then p else ref
          | _ => ref
        match env.getModuleIdxFor? c with
        | none => none
        | some j => some (j.toNat, isDeclMeta' env c, indirectUses.getD c #[])
    (res, cache.insert ref res)

private structure VisitState where
  needs : FastNeeds
  seenMask : Std.HashMap Name UInt8
  constCache : ConstMetaCache

private def visitExprNeedsFast (env : Environment) (selfConsts : Std.HashSet Name)
    (indirectUses : Std.HashMap Name (Array ModuleIdx)) (selfTrans : FastNeeds)
    (selfIdx : Nat) (k : NeedsKind) (e : Expr) (st : VisitState) : VisitState :=
  let kBit := kindBit k
  Expr.foldConsts e st fun ref st =>
    let prevMask := st.seenMask.getD ref 0
    if (prevMask &&& kBit) != 0 then
      st
    else
      let seenMask := st.seenMask.insert ref (prevMask ||| kBit)
      if selfConsts.contains ref then
        { st with seenMask }
      else
        let (meta?, constCache) := lookupConstMeta env indirectUses st.constCache ref
        match meta? with
        | none => { st with seenMask, constCache }
        | some (jNat, cMeta, indMods) =>
          if jNat != selfIdx then
            let k' := { k with isMeta := k.isMeta && !cMeta }
            let deps := addCoveredNeedFast selfTrans st.needs k' jNat
            let deps := indMods.foldl (init := deps) fun deps indMod =>
              if needsHasCoveringFast selfTrans k' indMod.toNat ||
                  (!k'.isMeta &&
                    needsHasCoveringFast selfTrans { k' with isMeta := true } indMod.toNat) then
                addCoveredNeedFast selfTrans deps k' indMod.toNat
              else deps
            { needs := deps, seenMask, constCache }
          else
            { st with seenMask, constCache }

private def calcModuleNeedsFast (env : Environment) (numWords : Nat)
    (indirectUses : Std.HashMap Name (Array ModuleIdx)) (selfTrans : FastNeeds)
    (revPreserve : Array Nat) (i : Nat) (constCache : ConstMetaCache) :
    Except String (FastNeeds × ConstMetaCache) := do
  let some modData := env.header.moduleData[i]?
    | throw s!"unused-imports: missing module data at index {i}"
  let mut selfConsts : Std.HashSet Name := Std.HashSet.emptyWithCapacity modData.constNames.size
  for cname in modData.constNames do
    selfConsts := selfConsts.insert cname
  let pubEnv := env.setExporting true
  let mut vst : VisitState := {
    needs := FastNeeds.empty numWords
    seenMask := Std.HashMap.emptyWithCapacity 256
    constCache
  }
  for ci in modData.constants do
    let pubCI? := if isPrivateName ci.name then none else pubEnv.find? ci.name
    let k : NeedsKind := ⟨pubCI?.isSome, isDeclMeta' env ci.name⟩
    vst := visitExprNeedsFast env selfConsts indirectUses selfTrans i k ci.type vst
    if let some e := ci.value? (allowOpaque := true) then
      let kv : NeedsKind :=
        if k.isMeta then k
        else ⟨pubCI?.any (·.hasValue (allowOpaque := true)), false⟩
      vst := visitExprNeedsFast env selfConsts indirectUses selfTrans i kv e vst
  let mut needs := vst.needs
  for use in getExtraModUses env i do
    let some j := env.getModuleIdx? use.module
      | throw s!"unused-imports: loaded environment missing extra-use module {use.module}"
    needs := addCoveredNeedFast selfTrans needs ⟨use.isExported, use.isMeta⟩ j.toNat
  for j in revPreserve do
    for k in NeedsKind.all do
      if selfTrans.has k j then
        needs := needs.setBit { k with isExported := false } j
  return (needs, vst.constCache)

private def collectTransDepsRange (env : Environment) (numWords start stop : Nat)
    (indirectUses : Std.HashMap Name (Array ModuleIdx)) (transDeps : Array FastNeeds)
    (revPreserve : Array Nat) :
    Except String (Std.HashMap Name (Array ModuleIdx) × Array FastNeeds × Array Nat) := do
  let modData := env.header.moduleData
  let mut indirectUses := indirectUses
  let mut transDeps := transDeps
  let mut revPreserve := revPreserve
  for i in [start:stop] do
    for e in getIndirectModUses env i do
      indirectUses := indirectUses.alter e.declName fun prev => some ((prev.getD #[]).push i)
    if isExtraRevModUse env i then
      revPreserve := revPreserve.push i
    let some mod := modData[i]?
      | throw s!"unused-imports: missing module data at index {i}"
    let mut t := FastNeeds.empty numWords
    for imp in mod.imports do
      let some j := env.getModuleIdx? imp.module
        | throw s!"unused-imports: loaded environment missing imported module {imp.module}"
      let some depTrans := transDeps[j.toNat]?
        | throw s!"unused-imports: non-topological module index {j.toNat} for import {imp.module}"
      t := addTransitiveImpsFast t imp j.toNat depTrans
    transDeps := transDeps.push t
  return (indirectUses, transDeps, revPreserve)

private def collectTransDepsFast (env : Environment) (numWords : Nat) :
    Except String (Std.HashMap Name (Array ModuleIdx) × Array FastNeeds × Array Nat) :=
  let n := env.header.moduleData.size
  collectTransDepsRange env numWords 0 n {} (Array.mkEmpty n) #[]

private def extendTransDepsFast (env : Environment) (numWords baseLen : Nat)
    (baseIndirect : Std.HashMap Name (Array ModuleIdx)) (baseTrans : Array FastNeeds)
    (baseRev : Array Nat) :
    Except String (Std.HashMap Name (Array ModuleIdx) × Array FastNeeds × Array Nat) := do
  let modData := env.header.moduleData
  let mut indirectUses := baseIndirect
  let mut extraTrans : Array FastNeeds := Array.mkEmpty (modData.size - baseLen)
  let mut revPreserve := baseRev
  let getDep (j : Nat) : Option FastNeeds :=
    if j < baseLen then baseTrans[j]? else extraTrans[j - baseLen]?
  for i in [baseLen:modData.size] do
    for e in getIndirectModUses env i do
      indirectUses := indirectUses.alter e.declName fun prev => some ((prev.getD #[]).push i)
    if isExtraRevModUse env i then
      revPreserve := revPreserve.push i
    let some mod := modData[i]?
      | throw s!"unused-imports: missing module data at index {i}"
    let mut t := FastNeeds.empty numWords
    for imp in mod.imports do
      let some j := env.getModuleIdx? imp.module
        | throw s!"unused-imports: loaded environment missing imported module {imp.module}"
      let some depTrans := getDep j.toNat
        | throw s!"unused-imports: non-topological module index {j.toNat} for import {imp.module}"
      t := addTransitiveImpsFast t imp j.toNat depTrans
    extraTrans := extraTrans.push t
  return (indirectUses, extraTrans, revPreserve)

private def isDirectlyNeededFast (imp : Import) (needs : FastNeeds) (jn : Nat) : Bool :=
  if imp.isMeta then
    needs.has .metaPriv jn || (imp.isExported && needs.has .metaPub jn)
  else
    needs.has .priv jn || (imp.isExported && needs.has .pub jn)

private def impArrayEq (a b : Array Import) : Bool :=
  a.size == b.size &&
    List.isEqv a.toList b.toList fun x y =>
      nameEq x.module y.module && x.isExported == y.isExported &&
        x.isMeta == y.isMeta && x.importAll == y.importAll

private def analyzeOneTargetFast (env : Environment) (numWords : Nat)
    (indirectUses : Std.HashMap Name (Array ModuleIdx))
    (getTrans : Nat → Option FastNeeds) (revPreserve : Array Nat)
    (expectedImports? : Option (Std.HashMap Name (Array Import)))
    (modName : Name) (constCache : ConstMetaCache) :
    Except String (Array ObservedUnused × ConstMetaCache) := do
  let some targetIdx := env.getModuleIdx? modName
    | throw s!"unused-imports: target module {modName} absent from loaded environment"
  let i := targetIdx.toNat
  let some modData := env.header.moduleData[i]?
    | throw s!"unused-imports: missing module data for {modName}"
  if let some expectedMap := expectedImports? then
    if let some expected := expectedMap[modName]? then
      unless impArrayEq modData.imports expected do
        let msg :=
          s!"unused-imports: module {modName} compiled .olean imports " ++
            "disagree with source header (stale artifact)"
        throw msg
  let some selfTrans := getTrans i
    | throw s!"unused-imports: missing transitive dependency map for {modName}"
  let (needs, nextCache) ← calcModuleNeedsFast env numWords indirectUses selfTrans revPreserve
    i constCache
  let mut baseAvail := FastNeeds.empty numWords
  let mut cands : Array (Nat × Import × FastNeeds) := #[]
  for imp in modData.imports do
    let some j := env.getModuleIdx? imp.module
      | throw s!"unused-imports: missing imported module {imp.module} in {modName}"
    let jn := j.toNat
    let some depTrans := getTrans jn
      | throw s!"unused-imports: missing transitive map for {imp.module} in {modName}"
    let contrib := addTransitiveImpsFast (FastNeeds.empty numWords) imp jn depTrans
    if nameEq imp.module `Init || imp.importAll || isDirectlyNeededFast imp needs jn then
      baseAvail := baseAvail.unionAll contrib
    else
      cands := cands.push (jn, imp, contrib)
  let sortedCands := (cands.qsort fun a b => a.1 > b.1).map fun p => (p.2.1, p.2.2)
  let some redundant := greedyRedundantFast numWords baseAvail needs sortedCands
    | throw (s!"unused-imports: module {modName} has import needs " ++
        "not covered by its declared imports")
  let isEmpty := modData.constants.isEmpty
  let mut observed : Array ObservedUnused := Array.mkEmpty redundant.length
  for imp in redundant do
    observed := observed.push { module := modName, isEmptyModule := isEmpty, imp }
  return (observed, nextCache)

private def analyzeEnvWithTrans (env : Environment) (numWords : Nat)
    (indirectUses : Std.HashMap Name (Array ModuleIdx)) (transDeps : Array FastNeeds)
    (revPreserve : Array Nat) (targets : Array Name)
    (expectedImports? : Option (Std.HashMap Name (Array Import)) := none) :
    IO (Array ObservedUnused × Nat) := do
  let getTrans := fun j => transDeps[j]?
  if targets.size < 16 then
    let mut observed : Array ObservedUnused := #[]
    let mut cache : ConstMetaCache := {}
    for modName in targets do
      let (obs, nextCache) ← IO.ofExcept (analyzeOneTargetFast env numWords indirectUses
        getTrans revPreserve expectedImports? modName cache)
      observed := observed ++ obs
      cache := nextCache
    return (observed, targets.size)
  else
    let numWorkers := min 12 targets.size
    let mut tasks : Array (Task (Except String (Array (Nat × Array ObservedUnused) × Nat))) := #[]
    for w in [:numWorkers] do
      tasks := tasks.push (Task.spawn fun _ => Id.run do
        let mut loc : Array (Nat × Array ObservedUnused) := #[]
        let mut cnt := 0
        let mut cache : ConstMetaCache := Std.HashMap.emptyWithCapacity 1024
        let mut idx := w
        while idx < targets.size do
          let modName := targets[idx]!
          match analyzeOneTargetFast env numWords indirectUses getTrans revPreserve
              expectedImports? modName cache with
          | .error e => return .error e
          | .ok (obs, nextCache) =>
            cache := nextCache
            if !obs.isEmpty then loc := loc.push (idx, obs)
            cnt := cnt + 1
          idx := idx + numWorkers
        return .ok (loc, cnt))
    let results := tasks.map Task.get
    let mut indexed : Array (Nat × Array ObservedUnused) := #[]
    let mut checkedCount := 0
    for r in results do
      let (loc, cnt) ← IO.ofExcept r
      indexed := indexed ++ loc
      checkedCount := checkedCount + cnt
    let sorted := indexed.qsort fun a b => a.1 < b.1
    let mut observed : Array ObservedUnused := #[]
    for (_, obs) in sorted do
      observed := observed ++ obs
    return (observed, checkedCount)

private def analyzeEnvTargets (env : Environment) (targets : Array Name)
    (expectedImports? : Option (Std.HashMap Name (Array Import)) := none) :
    IO (Array ObservedUnused × Nat) := do
  let numWords := (env.header.moduleData.size + 63) / 64
  let (indirectUses, transDeps, revPreserve) ← IO.ofExcept (collectTransDepsFast env numWords)
  analyzeEnvWithTrans env numWords indirectUses transDeps revPreserve targets expectedImports?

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

private def loadEntryStates (admitted : AcornArtifacts.AdmittedClosure)
    (arts : NameMap ImportArtifacts) (allEntries group : Array Name)
    (initBase : ImportState) : IO (ImportState × Array Import × Array (Name × ImportState)) := do
  if group.isEmpty then return (initBase, #[], #[])
  let baseImps ← collectGroupDeps admitted allEntries group
  let (_, baseStateRaw) ← (importModulesCore baseImps (arts := arts) (isExported := true)).run
    initBase
  let baseState := baseStateRaw.markAllExported
  let mut states : Array (Name × ImportState) := Array.mkEmpty group.size
  for em in group do
    let imps := #[({ module := em, isExported := true } : Import)]
    let (_, state) ← (importModulesCore imps (arts := arts) (isExported := true)).run baseState
    states := states.push (em, state.markAllExported)
  return (baseStateRaw, baseImps, states)

private def maxImportEndIdx (env : Environment) (imps : Array Import) (floor : Nat) : Nat :=
  imps.foldl (init := floor) fun acc imp =>
    match env.getModuleIdx? imp.module with
    | some idx => max acc (idx.toNat + 1)
    | none => acc

private def analyzeEntryStatesParallel (common : Environment) (numWords baseLen : Nat)
    (baseIndirect : Std.HashMap Name (Array ModuleIdx)) (commonTrans : Array FastNeeds)
    (baseRev : Array Nat) (entryStates : Array (Name × ImportState))
    (expectedImports : Std.HashMap Name (Array Import)) :
    IO (Array ObservedUnused × Nat) := do
  if entryStates.isEmpty then return (#[], 0)
  let workers := min 6 entryStates.size
  let mut tasks : Array (Task (Except IO.Error (Array (Nat × Array ObservedUnused) × Nat))) := #[]
  for w in [:workers] do
    tasks := tasks.push <| ← IO.asTask do
      let mut loc : Array (Nat × Array ObservedUnused) := #[]
      let mut cnt := 0
      let mut idx := w
      while idx < entryStates.size do
        let (em, state) := entryStates[idx]!
        let imps := #[({ module := em, isExported := true } : Import)]
        let env ← finalizeImport state (isModule := true) imps {}
          (leakEnv := false) (loadExts := false)
        let prefixOk := baseLen ≤ env.header.modules.size &&
          env.header.modules.size ≤ numWords * 64 &&
          env.header.moduleData.size ≤ numWords * 64 &&
          (Id.run do
            for k in [:baseLen] do
              if env.header.modules[k]!.module != common.header.modules[k]!.module then
                return false
            return true)
        let obs ← if prefixOk then do
          let (ind, extraTrans, rev) ← IO.ofExcept (extendTransDepsFast env numWords baseLen
            baseIndirect commonTrans baseRev)
          let getTrans (j : Nat) : Option FastNeeds :=
            if j < baseLen then commonTrans[j]? else extraTrans[j - baseLen]?
          let (obs, _) ← IO.ofExcept (analyzeOneTargetFast env numWords ind getTrans rev
            (some expectedImports) em {})
          pure obs
        else
          let (obs, _) ← analyzeEnvTargets env #[em] (some expectedImports)
          pure obs
        if !obs.isEmpty then loc := loc.push (idx, obs)
        cnt := cnt + 1
        idx := idx + workers
      return (loc, cnt)
  let results := tasks.map Task.get
  let mut indexed : Array (Nat × Array ObservedUnused) := #[]
  let mut totalChecked := 0
  for r in results do
    let (loc, cnt) ← match r with
      | .ok v => pure v
      | .error err => throw err
    indexed := indexed ++ loc
    totalChecked := totalChecked + cnt
  let sorted := indexed.qsort fun a b => a.1 < b.1
  let mut observed : Array ObservedUnused := #[]
  for (_, obs) in sorted do
    observed := observed ++ obs
  return (observed, totalChecked)

private def awaitTask {α : Type} (t : Task (Except IO.Error α)) : IO α :=
  match t.get with
  | .ok v => pure v
  | .error e => throw e

private def checkHeadersParallel (tagged : Array (Name × Option Name × System.FilePath)) :
    IO (List String × List (Name × Import) × List (Name × Import) ×
      Std.HashMap Name (Array Import)) := do
  let workers := min 8 (max 1 tagged.size)
  let mut tasks : Array (Task (Except IO.Error (Array (Nat × Name × HeaderCheckResult)))) := #[]
  for w in [:workers] do
    tasks := tasks.push <| ← IO.asTask do
      let mut loc : Array (Nat × Name × HeaderCheckResult) := #[]
      let mut idx := w
      while idx < tagged.size do
        let (mod, _, pkgDir) := tagged[idx]!
        let srcPath ← moduleSourcePath pkgDir mod
        let res ← checkSourceHeader mod srcPath
        loc := loc.push (idx, mod, res)
        idx := idx + workers
      return loc
  let results := tasks.map Task.get
  let mut allRes : Array (Nat × Name × HeaderCheckResult) := Array.mkEmpty tagged.size
  for r in results do
    let loc ← match r with
      | .ok v => pure v
      | .error err => throw err
    allRes := allRes ++ loc
  let sorted := allRes.qsort fun a b => a.1 < b.1
  let mut headerErrs : Array String := #[]
  let mut dupImports : Array (Name × Import) := #[]
  let mut redundantInits : Array (Name × Import) := #[]
  let mut expectedImports : Std.HashMap Name (Array Import) :=
    Std.HashMap.emptyWithCapacity tagged.size
  for (_, mod, res) in sorted do
    for e in res.errs do headerErrs := headerErrs.push e
    for d in res.dups do dupImports := dupImports.push d
    for r in res.redundantInits do redundantInits := redundantInits.push r
    if res.errs.isEmpty then
      expectedImports := expectedImports.insert mod res.compiledImports
  return (headerErrs.toList, dupImports.toList, redundantInits.toList, expectedImports)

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
  let headerTask ← IO.asTask (prio := .dedicated) (checkHeadersParallel tagged)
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
    let (execBaseImps, toolBaseImps, execStates, toolStates, common) ← try
      searchPathRef.set []
      let (execBaseRaw, execBaseImps, execStates) ←
        loadEntryStates admitted arts entries execEntries default
      let (toolsBaseRaw, toolBaseImps, toolStates) ←
        loadEntryStates admitted arts entries toolEntries execBaseRaw
      let common ← loadAdmittedModules arts shared true toolsBaseRaw
      pure (execBaseImps, toolBaseImps, execStates, toolStates, common)
    finally
      searchPathRef.set origSearchPath
    let commonMods := common.header.moduleData.size
    let execBaseLen := min commonMods (maxImportEndIdx common execBaseImps 0)
    let toolsBaseLen := min commonMods (maxImportEndIdx common toolBaseImps execBaseLen)
    let numWords := (commonMods + 64) / 64 + 1
    let (execInd, trans1, execRev) ← IO.ofExcept (collectTransDepsRange common numWords
      0 execBaseLen {} (Array.mkEmpty commonMods) #[])
    let (toolsInd, trans2, toolsRev) ← IO.ofExcept (collectTransDepsRange common numWords
      execBaseLen toolsBaseLen execInd trans1 execRev)
    let (commonInd, commonTrans, commonRev) ← IO.ofExcept (collectTransDepsRange common numWords
      toolsBaseLen commonMods toolsInd trans2 toolsRev)
    let execTask ← IO.asTask (prio := .dedicated) (analyzeEntryStatesParallel common numWords
      execBaseLen execInd commonTrans execRev execStates expectedImports)
    let toolTask ← IO.asTask (prio := .dedicated) (analyzeEntryStatesParallel common numWords
      toolsBaseLen toolsInd commonTrans toolsRev toolStates expectedImports)
    let sharedRes ← try
      if !shared.isEmpty then
        analyzeEnvWithTrans common numWords commonInd commonTrans commonRev shared
          (some expectedImports)
      else
        pure (#[], 0)
    catch err =>
      let execRes := execTask.get
      let toolRes := toolTask.get
      match execRes with
      | .error execErr => throw execErr
      | .ok _ =>
        match toolRes with
        | .error toolErr => throw toolErr
        | .ok _ => throw err
    let execRes := execTask.get
    let toolRes := toolTask.get
    let (execObs, execCnt) ← match execRes with
      | .ok v => pure v
      | .error err => throw err
    let (toolObs, toolCnt) ← match toolRes with
      | .ok v => pure v
      | .error err => throw err
    let (sharedObs, sharedCnt) := sharedRes
    return (execObs ++ toolObs ++ sharedObs, execCnt + toolCnt + sharedCnt)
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

theorem nameEq_eq_true_iff (a b : Name) : nameEq a b = true ↔ a = b := by
  induction a generalizing b with
  | anonymous =>
    cases b <;> simp [nameEq, AcornModuleInventory.nameEq]
  | str p1 s1 ih =>
    cases b with
    | str p2 s2 =>
      have ih' := ih p2
      simp only [nameEq] at ih'
      simp [nameEq, AcornModuleInventory.nameEq, ih', and_comm]
    | _ => simp [nameEq, AcornModuleInventory.nameEq]
  | num p1 n1 ih =>
    cases b with
    | num p2 n2 =>
      have ih' := ih p2
      simp only [nameEq] at ih'
      simp [nameEq, AcornModuleInventory.nameEq, ih', and_comm]
    | _ => simp [nameEq, AcornModuleInventory.nameEq]

theorem importSubsumes_iff (a b : Import) :
    importSubsumes a b = true ↔
      a.module = b.module ∧
      a.isMeta = b.isMeta ∧
      (b.isExported = true → a.isExported = true) ∧
      (b.importAll = true → a.importAll = true) := by
  cases haE : a.isExported <;> cases hbE : b.isExported <;>
    cases haA : a.importAll <;> cases hbA : b.importAll <;>
    simp [importSubsumes, haE, hbE, haA, hbA, nameEq_eq_true_iff]

theorem importSubsumes_refl (a : Import) : importSubsumes a a = true := by
  rw [importSubsumes_iff]
  exact ⟨rfl, rfl, id, id⟩

theorem importSubsumes_trans {a b c : Import}
    (hab : importSubsumes a b = true) (hbc : importSubsumes b c = true) :
    importSubsumes a c = true := by
  rw [importSubsumes_iff] at hab hbc ⊢
  exact ⟨hab.1.trans hbc.1, hab.2.1.trans hbc.2.1,
    fun h => hab.2.2.1 (hbc.2.2.1 h), fun h => hab.2.2.2 (hbc.2.2.2 h)⟩

theorem importSubsumes_antisymm_iff (a b : Import) :
    (importSubsumes a b = true ∧ importSubsumes b a = true) ↔
      a.module = b.module ∧ a.isMeta = b.isMeta ∧
      a.isExported = b.isExported ∧ a.importAll = b.importAll := by
  rw [importSubsumes_iff, importSubsumes_iff]
  constructor
  · rintro ⟨⟨hMod, hMeta, hE1, hA1⟩, ⟨_, _, hE2, hA2⟩⟩
    refine ⟨hMod, hMeta, ?_, ?_⟩
    · cases ha : a.isExported <;> cases hb : b.isExported
      · rfl
      · exact False.elim (Bool.false_ne_true (ha.symm.trans (hE1 hb)))
      · exact False.elim (Bool.false_ne_true (hb.symm.trans (hE2 ha)))
      · rfl
    · cases ha : a.importAll <;> cases hb : b.importAll
      · rfl
      · exact False.elim (Bool.false_ne_true (ha.symm.trans (hA1 hb)))
      · exact False.elim (Bool.false_ne_true (hb.symm.trans (hA2 ha)))
      · rfl
  · rintro ⟨hMod, hMeta, hE, hA⟩
    exact ⟨⟨hMod, hMeta, fun h => hE.trans h, fun h => hA.trans h⟩,
      ⟨hMod.symm, hMeta.symm, fun h => hE.symm.trans h, fun h => hA.symm.trans h⟩⟩

theorem importIsSubsumedBy_iff (imp : Import) (prev next : List Import) :
    importIsSubsumedBy imp prev next = true ↔
      (∃ other ∈ prev, importSubsumes other imp = true) ∨
      (∃ other ∈ next, importSubsumes other imp = true ∧ importSubsumes imp other = false) := by
  simp [importIsSubsumedBy]

theorem findDuplicateImportsAux_eq_nil_iff (prev rest : List Import) :
    findDuplicateImportsAux prev rest = [] ↔
      (∀ x ∈ prev, ∀ y ∈ rest, importSubsumes x y = false) ∧
      rest.Pairwise (fun a b => importSubsumes a b = false ∧ importSubsumes b a = false) := by
  induction rest generalizing prev with
  | nil =>
    simp [findDuplicateImportsAux]
  | cons imp tail ih =>
    simp only [findDuplicateImportsAux]
    cases hSub : importIsSubsumedBy imp prev tail with
    | true =>
      simp only [↓reduceIte, List.cons_ne_nil, false_iff, not_and]
      intro hPrev hPair
      have hTail := (List.pairwise_cons.mp hPair).1
      have hSub' := (importIsSubsumedBy_iff imp prev tail).mp hSub
      rcases hSub' with ⟨other, hMem, hOrd⟩ | ⟨other, hMem, hOrd, _⟩
      · exact Bool.false_ne_true ((hPrev other hMem imp (List.Mem.head tail)).symm.trans hOrd)
      · exact Bool.false_ne_true ((hTail other hMem).2.symm.trans hOrd)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, ih (imp :: prev), List.pairwise_cons]
      have hNotSub :
          (∀ other ∈ prev, importSubsumes other imp = false) ∧
          (∀ other ∈ tail, importSubsumes other imp = true → importSubsumes imp other = true) := by
        constructor
        · intro other hMem
          cases hOrd : importSubsumes other imp with
          | false => rfl
          | true =>
            exact False.elim (Bool.false_ne_true
              (hSub.symm.trans ((importIsSubsumedBy_iff imp prev tail).mpr
                (Or.inl ⟨other, hMem, hOrd⟩))))
        · intro other hMem hOrd
          cases hRev : importSubsumes imp other with
          | true => rfl
          | false =>
            exact False.elim (Bool.false_ne_true
              (hSub.symm.trans ((importIsSubsumedBy_iff imp prev tail).mpr
                (Or.inr ⟨other, hMem, hOrd, hRev⟩))))
      constructor
      · rintro ⟨hPrevImp, hPairTail⟩
        refine ⟨?_, ?_, hPairTail⟩
        · intro x hx y hy
          cases hy with
          | head => exact hNotSub.1 x hx
          | tail _ hy' => exact hPrevImp x (List.Mem.tail imp hx) y hy'
        · intro y hy
          have hImpY := hPrevImp imp (List.Mem.head prev) y hy
          refine ⟨hImpY, ?_⟩
          cases hYImp : importSubsumes y imp with
          | false => rfl
          | true => exact False.elim (Bool.false_ne_true (hImpY.symm.trans (hNotSub.2 y hy hYImp)))
      · rintro ⟨hPrevAll, hImpTail, hPairTail⟩
        refine ⟨?_, hPairTail⟩
        intro x hx y hy
        cases hx with
        | head => exact (hImpTail y hy).1
        | tail _ hx' => exact hPrevAll x hx' y (List.Mem.tail imp hy)

theorem findDuplicateImports_eq_nil_iff (imps : List Import) :
    findDuplicateImports imps = [] ↔
      imps.Pairwise (fun a b => importSubsumes a b = false ∧ importSubsumes b a = false) := by
  simp [findDuplicateImports, findDuplicateImportsAux_eq_nil_iff]

theorem mem_findDuplicateImportsAux_iff (prev rest : List Import) (imp : Import) :
    imp ∈ findDuplicateImportsAux prev rest ↔
      ∃ mid tail, rest = mid ++ imp :: tail ∧
        ((∃ other ∈ prev ++ mid, importSubsumes other imp = true) ∨
         (∃ other ∈ tail, importSubsumes other imp = true ∧ importSubsumes imp other = false)) := by
  induction rest generalizing prev with
  | nil =>
    simp [findDuplicateImportsAux]
  | cons hd tl ih =>
    simp only [findDuplicateImportsAux]
    constructor
    · intro hMem
      cases hSub : importIsSubsumedBy hd prev tl with
      | true =>
        simp only [hSub, ↓reduceIte] at hMem
        cases hMem with
        | head =>
          exact ⟨[], tl, rfl, by simpa using (importIsSubsumedBy_iff imp prev tl).mp hSub⟩
        | tail _ hTl =>
          rcases (ih (hd :: prev)).mp hTl with ⟨mid, tail, hEq, hDisj⟩
          refine ⟨hd :: mid, tail, congrArg (hd :: ·) hEq, ?_⟩
          rcases hDisj with ⟨other, hOther, hOrd⟩ | hRight
          · refine Or.inl ⟨other, ?_, hOrd⟩
            simp only [List.mem_append, List.mem_cons] at hOther ⊢
            rcases hOther with (rfl | hP) | hM
            · exact Or.inr (Or.inl rfl)
            · exact Or.inl hP
            · exact Or.inr (Or.inr hM)
          · exact Or.inr hRight
      | false =>
        simp only [hSub, Bool.false_eq_true, ↓reduceIte] at hMem
        rcases (ih (hd :: prev)).mp hMem with ⟨mid, tail, hEq, hDisj⟩
        refine ⟨hd :: mid, tail, congrArg (hd :: ·) hEq, ?_⟩
        rcases hDisj with ⟨other, hOther, hOrd⟩ | hRight
        · refine Or.inl ⟨other, ?_, hOrd⟩
          simp only [List.mem_append, List.mem_cons] at hOther ⊢
          rcases hOther with (rfl | hP) | hM
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl hP
          · exact Or.inr (Or.inr hM)
        · exact Or.inr hRight
    · rintro ⟨mid, tail, hEq, hDisj⟩
      cases mid with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at hEq
        rcases hEq with ⟨rfl, rfl⟩
        have hSub : importIsSubsumedBy hd prev tl = true :=
          (importIsSubsumedBy_iff hd prev tl).mpr (by simpa using hDisj)
        simp only [hSub, ↓reduceIte]
        exact List.Mem.head _
      | cons m mid' =>
        simp only [List.cons_append, List.cons.injEq] at hEq
        rcases hEq with ⟨rfl, rfl⟩
        have hTl : imp ∈ findDuplicateImportsAux (hd :: prev) (mid' ++ imp :: tail) := by
          apply (ih (hd :: prev)).mpr
          refine ⟨mid', tail, rfl, ?_⟩
          rcases hDisj with ⟨other, hOther, hOrd⟩ | hRight
          · refine Or.inl ⟨other, ?_, hOrd⟩
            simp only [List.mem_append, List.mem_cons] at hOther ⊢
            rcases hOther with hP | (rfl | hM)
            · exact Or.inl (Or.inr hP)
            · exact Or.inl (Or.inl rfl)
            · exact Or.inr hM
          · exact Or.inr hRight
        split
        · exact List.Mem.tail _ hTl
        · exact hTl

theorem mem_findDuplicateImports_iff (imps : List Import) (imp : Import) :
    imp ∈ findDuplicateImports imps ↔
      ∃ pre post, imps = pre ++ imp :: post ∧
        ((∃ other ∈ pre, importSubsumes other imp = true) ∨
         (∃ other ∈ post, importSubsumes other imp = true ∧ importSubsumes imp other = false)) := by
  simpa [findDuplicateImports] using mem_findDuplicateImportsAux_iff [] imps imp

theorem findDuplicateImports_pair_subsumed_left (a b : Import)
    (h : importSubsumes a b = true) :
    findDuplicateImports [a, b] = [b] := by
  simp [findDuplicateImports, findDuplicateImportsAux, importIsSubsumedBy, h]

theorem findDuplicateImports_pair_strict_right (a b : Import)
    (hab : importSubsumes a b = false) (hba : importSubsumes b a = true) :
    findDuplicateImports [a, b] = [a] := by
  simp [findDuplicateImports, findDuplicateImportsAux, importIsSubsumedBy, hab, hba]

theorem findDuplicateImports_pair_incomparable (a b : Import)
    (hab : importSubsumes a b = false) (hba : importSubsumes b a = false) :
    findDuplicateImports [a, b] = [] := by
  simp [findDuplicateImports, findDuplicateImportsAux, importIsSubsumedBy, hab, hba]

theorem isRedundantPrivateInit_iff (hasPrelude : Bool) (imp : Import) :
    isRedundantPrivateInit hasPrelude imp = true ↔
      hasPrelude = false ∧ imp.module = `Init ∧
      imp.isExported = false ∧ imp.isMeta = false ∧ imp.importAll = false := by
  simp [isRedundantPrivateInit, nameEq_eq_true_iff, and_assoc]

theorem findRedundantPrivateInits_prelude (imps : List Import) :
    findRedundantPrivateInits true imps = [] := by
  simp [findRedundantPrivateInits, isRedundantPrivateInit]

theorem mem_findRedundantPrivateInits_iff (hasPrelude : Bool) (imps : List Import) (imp : Import) :
    imp ∈ findRedundantPrivateInits hasPrelude imps ↔
      imp ∈ imps ∧ hasPrelude = false ∧ imp.module = `Init ∧
      imp.isExported = false ∧ imp.isMeta = false ∧ imp.importAll = false := by
  simp [findRedundantPrivateInits, isRedundantPrivateInit_iff]

theorem findRedundantPrivateInits_eq_nil_iff (hasPrelude : Bool) (imps : List Import) :
    findRedundantPrivateInits hasPrelude imps = [] ↔
      hasPrelude = true ∨
      ∀ imp ∈ imps,
        imp.module ≠ `Init ∨ imp.isExported = true ∨ imp.isMeta = true ∨ imp.importAll = true := by
  cases hasPrelude with
  | true =>
    simp [findRedundantPrivateInits_prelude]
  | false =>
    simp only [Bool.false_eq_true, false_or, findRedundantPrivateInits, List.filter_eq_nil_iff]
    constructor
    · intro h imp hMem
      have hF := h imp hMem
      by_cases hMod : imp.module = `Init
      · cases hExp : imp.isExported with
        | true => exact Or.inr (Or.inl rfl)
        | false =>
          cases hMeta : imp.isMeta with
          | true => exact Or.inr (Or.inr (Or.inl rfl))
          | false =>
            cases hAll : imp.importAll with
            | true => exact Or.inr (Or.inr (Or.inr rfl))
            | false =>
              exact False.elim (hF ((isRedundantPrivateInit_iff false imp).mpr
                ⟨rfl, hMod, hExp, hMeta, hAll⟩))
      · exact Or.inl hMod
    · intro h imp hMem hTrue
      have hSpec := (isRedundantPrivateInit_iff false imp).mp hTrue
      rcases h imp hMem with hMod | hExp | hMeta | hAll
      · exact hMod hSpec.2.1
      · exact Bool.false_ne_true (hSpec.2.2.1.symm.trans hExp)
      · exact Bool.false_ne_true (hSpec.2.2.2.1.symm.trans hMeta)
      · exact Bool.false_ne_true (hSpec.2.2.2.2.symm.trans hAll)

theorem matchesBarrelRoot_iff (root : Name) (obs : ObservedUnused) :
    matchesBarrelRoot root obs = true ↔
      obs.module = root ∧ obs.isEmptyModule = true ∧
      obs.imp.isExported = true ∧ obs.imp.isMeta = false ∧ obs.imp.importAll = false := by
  simp [matchesBarrelRoot, nameEq_eq_true_iff, and_assoc]

theorem matchesReflectionPinModule_iff (pinMod : Name) (obs : ObservedUnused) :
    matchesReflectionPinModule pinMod obs = true ↔
      obs.module = pinMod ∧
      obs.imp.isExported = false ∧ obs.imp.isMeta = false ∧ obs.imp.importAll = false := by
  simp [matchesReflectionPinModule, nameEq_eq_true_iff, and_assoc]

theorem AllowedUnusedImport.matchesImport_iff (a : AllowedUnusedImport) (mod : Name)
    (imp : Import) :
    a.matchesImport mod imp = true ↔
      a.module = mod ∧ a.imported = imp.module ∧
      a.isExported = imp.isExported ∧ a.isMeta = imp.isMeta ∧ imp.importAll = false := by
  simp [AllowedUnusedImport.matchesImport, nameEq_eq_true_iff, and_assoc]

theorem isAllowlistedObserved_iff (barrels reflectionPins : List Name)
    (allowlist : List AllowedUnusedImport) (obs : ObservedUnused) :
    isAllowlistedObserved barrels reflectionPins allowlist obs = true ↔
      (∃ b ∈ barrels, matchesBarrelRoot b obs = true) ∨
      (∃ p ∈ reflectionPins, matchesReflectionPinModule p obs = true) ∨
      (∃ a ∈ allowlist, a.matchesImport obs.module obs.imp = true) := by
  simp [isAllowlistedObserved, or_assoc]

private theorem numWords_bit_in_range (n j : Nat) (h : j < n) :
    j >>> 6 < (n + 63) / 64 := by
  rw [Nat.shiftRight_eq_div_pow]
  omega

private theorem numWords_audit_bit_in_range (n j : Nat) (h : j < n) :
    j >>> 6 < (n + 64) / 64 + 1 := by
  rw [Nat.shiftRight_eq_div_pow]
  omega

private def wordsToNatAux (words : Array UInt64) : Nat → Nat
  | 0 => 0
  | n + 1 => wordsToNatAux words n ||| ((words.getD n 0).toNat <<< (64 * n))

private def FastBitset.toBitset (s : FastBitset) : Bitset :=
  ⟨wordsToNatAux s.words s.words.size⟩

private def FastNeeds.toNeeds (n : FastNeeds) : Needs :=
  ⟨n.pub.toBitset, n.priv.toBitset, n.metaPub.toBitset, n.metaPriv.toBitset⟩

private theorem array_getD_eq_getElem? {α : Type} (xs : Array α) (i : Nat) (d : α) :
    xs.getD i d = (xs[i]?).getD d := by
  by_cases h : i < xs.size
  · rw [Array.getElem?_eq_getElem h]
    unfold Array.getD
    simp only [h, ↓reduceDIte, Option.getD_some]
    rfl
  · rw [Array.getElem?_eq_none (by omega)]
    unfold Array.getD
    simp only [h, ↓reduceDIte, Option.getD_none]

private theorem array_getD_append_zero (xs : Array UInt64) (m k : Nat) :
    (xs ++ Array.replicate m 0).getD k 0 = xs.getD k 0 := by
  rw [array_getD_eq_getElem? (xs ++ Array.replicate m 0), array_getD_eq_getElem? xs]
  by_cases hk : k < xs.size
  · rw [Array.getElem?_append_left hk]
  · have hNone : xs[k]? = none := Array.getElem?_eq_none (by omega)
    rw [Array.getElem?_append_right (by omega), Array.getElem?_replicate, hNone]
    split <;> rfl

private theorem uint64_toNat_lt_two_pow (x : UInt64) (k : Nat) (hk : 64 ≤ k) :
    x.toNat < 2 ^ k := by
  have h1 : x.toNat < 2 ^ 64 := UInt64.toNat_lt_size x
  exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) hk)

private theorem wordsToNatAux_testBit (words : Array UInt64) (n i : Nat) :
    (wordsToNatAux words n).testBit i =
      (decide (i / 64 < n) && (words.getD (i / 64) 0).toNat.testBit (i % 64)) := by
  induction n with
  | zero =>
    simp [wordsToNatAux]
  | succ n ih =>
    simp only [wordsToNatAux, Nat.testBit_or, ih, Nat.testBit_shiftLeft]
    by_cases hLt : i / 64 < n
    · have hLt1 : i / 64 < n + 1 := by omega
      have hNotGe : ¬ (64 * n ≤ i) := by omega
      simp only [hLt, hLt1, hNotGe, decide_true, decide_false, Bool.true_and, Bool.false_and,
        Bool.or_false]
    · by_cases hEq : i / 64 = n
      · have hLt1 : i / 64 < n + 1 := by omega
        have hGe : 64 * n ≤ i := by omega
        have hSub : i - 64 * n = i % 64 := by omega
        rw [decide_eq_false hLt, decide_eq_true hLt1, decide_eq_true hGe, hEq, hSub]
        simp only [Bool.false_and, Bool.true_and, Bool.false_or]
      · have hNotLt1 : ¬ (i / 64 < n + 1) := by omega
        have hZero : (words.getD n 0).toNat.testBit (i - 64 * n) = false :=
          Nat.testBit_lt_two_pow (uint64_toNat_lt_two_pow _ _ (by omega))
        rw [decide_eq_false hLt, decide_eq_false hNotLt1, hZero]
        simp only [Bool.false_and, Bool.and_false, Bool.or_false]

private theorem FastBitset.toBitset_testBit (s : FastBitset) (i : Nat) :
    s.toBitset.toNat.testBit i = (s.words.getD (i / 64) 0).toNat.testBit (i % 64) := by
  unfold FastBitset.toBitset
  rw [wordsToNatAux_testBit]
  by_cases h : i / 64 < s.words.size
  · simp [h]
  · simp only [h, decide_false, Bool.false_and]
    rw [array_getD_eq_getElem?, Array.getElem?_eq_none (by omega)]
    simp

private theorem uint64_bit_eq (x : UInt64) (k : Nat) (hk : k < 64) :
    (((x >>> k.toUInt64) &&& 1) != 0) = x.toNat.testBit k := by
  have hkMod : k.toUInt64.toNat % 64 = k := by
    change (k % 2 ^ 64) % 64 = k
    omega
  have hVal : ((x >>> k.toUInt64) &&& 1).toNat = (x.toNat >>> k) &&& 1 := by
    rw [UInt64.toNat_and, UInt64.toNat_shiftRight, hkMod]
    rfl
  have hLt2 : (x.toNat >>> k) &&& 1 < 2 := by
    rw [Nat.and_one_is_mod]
    omega
  rw [Bool.eq_iff_iff]
  simp only [bne_iff_ne, ne_eq]
  constructor
  · intro hNe
    have hNatNe : ((x >>> k.toUInt64) &&& 1).toNat ≠ 0 := by
      intro h0
      exact hNe (UInt64.toNat_inj.mp h0)
    rw [hVal] at hNatNe
    have hEq1 : (x.toNat >>> k) &&& 1 = 1 := by omega
    have hBit : ((x.toNat >>> k) &&& 1).testBit 0 = true := by
      rw [hEq1]; exact Nat.testBit_one_zero
    rw [Nat.testBit_and, Nat.testBit_one_zero, Bool.and_true, Nat.testBit_shiftRight,
      Nat.add_zero] at hBit
    exact hBit
  · intro hBit hZero
    have hNat0 : ((x >>> k.toUInt64) &&& 1).toNat = 0 := by rw [hZero]; rfl
    rw [hVal] at hNat0
    have hB0 : ((x.toNat >>> k) &&& 1).testBit 0 = false := by rw [hNat0]; simp
    rw [Nat.testBit_and, Nat.testBit_one_zero, Bool.and_true, Nat.testBit_shiftRight,
      Nat.add_zero] at hB0
    exact Bool.false_ne_true (hB0.symm.trans hBit)

private theorem uint64_mask_testBit (k j : Nat) (hk : k < 64) (hj : j < 64) :
    (((1 : UInt64) <<< k.toUInt64).toNat).testBit j = decide (j = k) := by
  have hkMod : k.toUInt64.toNat % 64 = k := by
    change (k % 2 ^ 64) % 64 = k
    omega
  rw [UInt64.toNat_shiftLeft, hkMod]
  change ((1 <<< k) % 2 ^ 64).testBit j = decide (j = k)
  rw [Nat.testBit_mod_two_pow, decide_eq_true hj, Bool.true_and, Nat.testBit_shiftLeft]
  by_cases hEq : j = k
  · subst hEq; simp
  · by_cases hGe : k ≤ j
    · have hLt : 1 < 2 ^ (j - k) := by
        have h2 : 2 ^ 1 ≤ 2 ^ (j - k) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      rw [decide_eq_false hEq, decide_eq_true hGe, Nat.testBit_lt_two_pow hLt]
      rfl
    · rw [decide_eq_false hEq, decide_eq_false hGe]
      rfl

private theorem FastBitset.toBitset_empty (numWords : Nat) :
    (FastBitset.empty numWords).toBitset = Bitset.empty := by
  cases hB : (FastBitset.empty numWords).toBitset with
  | mk x =>
    simp only [Bitset.empty, Bitset.mk.injEq]
    apply Nat.eq_of_testBit_eq
    intro i
    have hT := FastBitset.toBitset_testBit (FastBitset.empty numWords) i
    rw [hB] at hT
    rw [hT, array_getD_eq_getElem?]
    unfold FastBitset.empty
    rw [Array.getElem?_replicate]
    split <;> simp

private theorem FastBitset.has_eq (s : FastBitset) (i : Nat) :
    s.has i = s.toBitset.has i := by
  unfold FastBitset.has Bitset.has
  rw [FastBitset.toBitset_testBit]
  have hDiv : i >>> 6 = i / 64 := Nat.shiftRight_eq_div_pow i 6
  have hMod : i &&& 63 = i % 64 := Nat.and_two_pow_sub_one_eq_mod i 6
  rw [hDiv, hMod, array_getD_eq_getElem?]
  by_cases hw : i / 64 < s.words.size
  · simp only [hw, ↓reduceDIte, Array.getElem?_eq_getElem hw, Option.getD_some]
    exact uint64_bit_eq s.words[i / 64] (i % 64) (Nat.mod_lt i (by omega))
  · have hNone : s.words[i / 64]? = none := Array.getElem?_eq_none (by omega)
    simp only [hw, ↓reduceDIte, hNone, Option.getD_none]
    simp

private theorem FastBitset.toBitset_setBit (s : FastBitset) (i : Nat) :
    (s.setBit i).toBitset = s.toBitset.union (Bitset.singleton i) := by
  cases hL : (s.setBit i).toBitset with
  | mk lx =>
    cases hR : s.toBitset with
    | mk rx =>
      simp only [Bitset.union, Bitset.singleton, Bitset.mk.injEq]
      apply Nat.eq_of_testBit_eq
      intro b
      have hLt := FastBitset.toBitset_testBit (s.setBit i) b
      rw [hL] at hLt
      have hRt := FastBitset.toBitset_testBit s b
      rw [hR] at hRt
      rw [hLt, Nat.testBit_or, hRt]
      have hSing : (1 <<< i).testBit b = decide (b = i) := by
        rw [Nat.testBit_shiftLeft]
        by_cases hbi : b = i
        · subst hbi; simp
        · by_cases hGe : i ≤ b
          · have hLt1 : 1 < 2 ^ (b - i) := by
              have h2 : 2 ^ 1 ≤ 2 ^ (b - i) := Nat.pow_le_pow_right (by omega) (by omega)
              omega
            rw [decide_eq_false hbi, decide_eq_true hGe, Nat.testBit_lt_two_pow hLt1]
            rfl
          · rw [decide_eq_false hbi, decide_eq_false hGe]
            rfl
      rw [hSing]
      have hDiv : i >>> 6 = i / 64 := Nat.shiftRight_eq_div_pow i 6
      have hMod : i &&& 63 = i % 64 := Nat.and_two_pow_sub_one_eq_mod i 6
      unfold FastBitset.setBit
      dsimp only
      rw [hDiv, hMod]
      let mask : UInt64 := (1 : UInt64) <<< (i % 64).toUInt64
      have hMaskBit : ∀ j, j < 64 → mask.toNat.testBit j = decide (j = i % 64) :=
        fun j hj => uint64_mask_testBit (i % 64) j (Nat.mod_lt i (by omega)) hj
      by_cases hw : i / 64 < s.words.size
      · simp only [hw, ↓reduceDIte]
        by_cases hSet : ((s.words[i / 64] &&& ((1 : UInt64) <<< (i % 64).toUInt64)) != 0) = true
        · simp only [hSet, ↓reduceIte]
          by_cases hbi : b = i
          · subst hbi
            simp only [decide_true, Bool.or_true]
            have hNZ : (s.words[b / 64] &&& mask).toNat ≠ 0 := by
              intro h0
              have hEq0 : s.words[b / 64] &&& mask = 0 := UInt64.toNat_inj.mp h0
              change ((s.words[b / 64] &&& mask) != 0) = true at hSet
              rw [hEq0] at hSet
              cases hSet
            have hT : (s.words[b / 64]).toNat.testBit (b % 64) = true := by
              cases hF : (s.words[b / 64]).toNat.testBit (b % 64) with
              | true => rfl
              | false =>
                exfalso
                apply hNZ
                apply Nat.eq_of_testBit_eq
                intro j
                rw [UInt64.toNat_and, Nat.testBit_and, Nat.zero_testBit]
                by_cases hj : j < 64
                · rw [hMaskBit j hj]
                  by_cases hjm : j = b % 64
                  · subst hjm; simp [hF]
                  · simp [hjm]
                · rw [Nat.testBit_lt_two_pow (uint64_toNat_lt_two_pow mask j (by omega)),
                    Bool.and_false]
            rw [array_getD_eq_getElem?, Array.getElem?_eq_getElem hw, Option.getD_some, hT]
          · simp [hbi]
        · simp only [hSet, Bool.false_eq_true, ↓reduceIte]
          by_cases hSameW : b / 64 = i / 64
          · have hGet : (s.words.set (i / 64) (s.words[i / 64] ||| mask) hw).getD (b / 64) 0 =
                s.words[i / 64] ||| mask := by
              rw [array_getD_eq_getElem?, Array.getElem?_set]
              simp [hSameW.symm]
            have hOld : s.words.getD (b / 64) 0 = s.words[i / 64] := by
              rw [array_getD_eq_getElem?, hSameW, Array.getElem?_eq_getElem hw, Option.getD_some]
            rw [hGet, hOld, UInt64.toNat_or, Nat.testBit_or,
              hMaskBit (b % 64) (Nat.mod_lt b (by omega))]
            have hEqIff : (b % 64 = i % 64) ↔ b = i := by omega
            simp [hEqIff]
          · have hGet : (s.words.set (i / 64) (s.words[i / 64] ||| mask) hw).getD (b / 64) 0 =
                s.words.getD (b / 64) 0 := by
              have hNe : i / 64 ≠ b / 64 := Ne.symm hSameW
              rw [array_getD_eq_getElem?, array_getD_eq_getElem?, Array.getElem?_set]
              simp [hNe]
            have hbi : b ≠ i := by omega
            change ((s.words.set (i / 64) (s.words[i / 64] ||| mask) hw).getD
                (b / 64) 0).toNat.testBit (b % 64) = _
            rw [hGet, decide_eq_false hbi, Bool.or_false]
      · simp only [hw, ↓reduceDIte]
        let grown := s.words ++ Array.replicate (i / 64 + 1 - s.words.size) 0
        have hGrownSz : grown.size = i / 64 + 1 := by
          simp [grown, Array.size_append, Array.size_replicate]; omega
        by_cases hSameW : b / 64 = i / 64
        · have hGet : (grown.setIfInBounds (i / 64) mask).getD (b / 64) 0 = mask := by
            have hLt : b / 64 < grown.size := by omega
            rw [array_getD_eq_getElem?, Array.getElem?_setIfInBounds]
            simp only [hSameW.symm, ↓reduceIte, hLt, Option.getD_some]
          have hOld : s.words.getD (b / 64) 0 = 0 := by
            rw [array_getD_eq_getElem?, Array.getElem?_eq_none (by omega), Option.getD_none]
          rw [hGet, hOld, hMaskBit (b % 64) (Nat.mod_lt b (by omega))]
          have hEqIff : (b % 64 = i % 64) ↔ b = i := by omega
          simp [hEqIff]
        · have hbi : b ≠ i := by omega
          have hGet : (grown.setIfInBounds (i / 64) mask).getD (b / 64) 0 =
              s.words.getD (b / 64) 0 := by
            have hNe : i / 64 ≠ b / 64 := Ne.symm hSameW
            rw [array_getD_eq_getElem?, Array.getElem?_setIfInBounds]
            simp only [hNe, ↓reduceIte]
            rw [← array_getD_eq_getElem?]
            exact array_getD_append_zero s.words _ _
          rw [hGet, decide_eq_false hbi, Bool.or_false]

private theorem FastBitset.unionIntoLoop_getD (src : Array UInt64) (n : Nat)
    (hn : n ≤ src.size) :
    ∀ rem words, rem ≤ n → n ≤ words.size →
      ∀ k, (FastBitset.unionIntoLoop src n rem words).getD k 0 =
        if n - rem ≤ k ∧ k < n then words.getD k 0 ||| src.getD k 0 else words.getD k 0
  | 0, words, _, _, k => by
    have hF : ¬ (n - 0 ≤ k ∧ k < n) := by omega
    simp only [FastBitset.unionIntoLoop, hF, ↓reduceIte]
  | rem + 1, words, hRem, hwSz, k => by
    unfold FastBitset.unionIntoLoop
    dsimp only
    generalize hwDef : n - (rem + 1) = w
    have hw : w < words.size := by omega
    have hs : w < src.size := by omega
    simp only [hw, hs, ↓reduceDIte]
    have hStep (words' : Array UInt64) (hSz' : words'.size = words.size)
        (hGet' : ∀ j, words'.getD j 0 =
          if j = w then words.getD w 0 ||| src.getD w 0 else words.getD j 0) :
        (FastBitset.unionIntoLoop src n rem words').getD k 0 =
          if w ≤ k ∧ k < n then words.getD k 0 ||| src.getD k 0
          else words.getD k 0 := by
      rw [FastBitset.unionIntoLoop_getD src n hn rem words' (by omega) (by omega) k]
      by_cases hkw : k = w
      · subst hkw
        have hNotRest : ¬ (n - rem ≤ k) := by omega
        have hKlt : k < n := by omega
        rw [hGet' k]
        simp only [hNotRest, hKlt, Nat.le_refl, false_and, true_and, ↓reduceIte]
      · have hIff : (n - rem ≤ k ∧ k < n) ↔ (w ≤ k ∧ k < n) := by omega
        rw [hGet' k]
        simp only [hkw, ↓reduceIte, hIff]
    by_cases hSv : (src[w] != 0) = true
    · simp only [hSv, ↓reduceIte]
      by_cases hNv : ((words[w] ||| src[w]) != words[w]) = true
      · simp only [hNv, ↓reduceIte]
        apply hStep _ (Array.size_set hw)
        intro j
        rw [array_getD_eq_getElem?, Array.getElem?_set]
        by_cases hj : j = w
        · subst hj
          simp only [↓reduceIte, Option.getD_some]
          rw [array_getD_eq_getElem?, array_getD_eq_getElem?,
            Array.getElem?_eq_getElem hw, Array.getElem?_eq_getElem hs]
          rfl
        · have hNe : w ≠ j := Ne.symm hj
          simp only [hNe, hj, ↓reduceIte]
          rw [← array_getD_eq_getElem?]
      · simp only [hNv, Bool.false_eq_true, ↓reduceIte]
        have hEqOr : words[w] ||| src[w] = words[w] := by
          cases hE : ((words[w] ||| src[w]) == words[w]) with
          | true => exact beq_iff_eq.mp hE
          | false =>
            have hT : ((words[w] ||| src[w]) != words[w]) = true := by simp [bne, hE]
            exact False.elim (hNv hT)
        apply hStep words rfl
        intro j
        by_cases hj : j = w
        · subst hj
          simp only [↓reduceIte]
          rw [array_getD_eq_getElem?, array_getD_eq_getElem?,
            Array.getElem?_eq_getElem hw, Array.getElem?_eq_getElem hs]
          exact hEqOr.symm
        · simp [hj]
    · simp only [hSv, Bool.false_eq_true, ↓reduceIte]
      have hSrc0 : src[w] = 0 := by
        cases hE : (src[w] == 0) with
        | true => exact beq_iff_eq.mp hE
        | false =>
          have hT : (src[w] != 0) = true := by simp [bne, hE]
          exact False.elim (hSv hT)
      apply hStep words rfl
      intro j
      by_cases hj : j = w
      · subst hj
        simp only [↓reduceIte]
        rw [array_getD_eq_getElem?, array_getD_eq_getElem?,
          Array.getElem?_eq_getElem hw, Array.getElem?_eq_getElem hs, hSrc0]
        simp
      · simp [hj]

private theorem FastBitset.toBitset_unionInto (dst src : FastBitset) :
    (dst.unionInto src).toBitset = dst.toBitset.union src.toBitset := by
  cases hL : (dst.unionInto src).toBitset with
  | mk lx =>
    cases hD : dst.toBitset with
    | mk dx =>
      cases hS : src.toBitset with
      | mk sx =>
        simp only [Bitset.union, Bitset.mk.injEq]
        apply Nat.eq_of_testBit_eq
        intro i
        have hLt := FastBitset.toBitset_testBit (dst.unionInto src) i
        rw [hL] at hLt
        have hDt := FastBitset.toBitset_testBit dst i
        rw [hD] at hDt
        have hSt := FastBitset.toBitset_testBit src i
        rw [hS] at hSt
        rw [hLt, Nat.testBit_or, hDt, hSt]
        unfold FastBitset.unionInto
        let base :=
          if dst.words.size < src.words.size then
            dst.words ++ Array.replicate (src.words.size - dst.words.size) 0
          else
            dst.words
        have hBaseSz : src.words.size ≤ base.size := by
          dsimp [base]
          split
          · simp [Array.size_append, Array.size_replicate]; omega
          · omega
        have hBaseGet : ∀ k, base.getD k 0 = dst.words.getD k 0 := by
          intro k
          dsimp [base]
          split
          · exact array_getD_append_zero dst.words _ k
          · rfl
        have hGet := FastBitset.unionIntoLoop_getD src.words src.words.size (Nat.le_refl _)
          src.words.size base (Nat.le_refl _) hBaseSz (i / 64)
        simp only [Nat.sub_self, Nat.zero_le, true_and] at hGet
        change ((FastBitset.unionIntoLoop src.words src.words.size src.words.size base).getD
            (i / 64) 0).toNat.testBit (i % 64) = _
        rw [hGet, hBaseGet]
        by_cases hk : i / 64 < src.words.size
        · simp [hk, UInt64.toNat_or, Nat.testBit_or]
        · have hS0 : src.words.getD (i / 64) 0 = 0 := by
            rw [array_getD_eq_getElem?, Array.getElem?_eq_none (by omega), Option.getD_none]
          simp [hk, hS0]

private theorem FastNeeds.toNeeds_empty (numWords : Nat) :
    (FastNeeds.empty numWords).toNeeds = {} := by
  simp [FastNeeds.toNeeds, FastNeeds.empty, FastBitset.toBitset_empty]

private theorem FastNeeds.has_eq (n : FastNeeds) (k : NeedsKind) (i : Nat) :
    n.has k i = n.toNeeds.has k i := by
  cases k with
  | mk e m =>
    cases e <;> cases m <;>
      simp [FastNeeds.has, FastNeeds.toNeeds, Needs.has, Needs.get, FastBitset.has_eq]

private theorem FastNeeds.toNeeds_setBit (n : FastNeeds) (k : NeedsKind) (i : Nat) :
    (n.setBit k i).toNeeds = n.toNeeds.union k (Bitset.singleton i) := by
  cases k with
  | mk e m =>
    cases e <;> cases m <;>
      simp [FastNeeds.setBit, FastNeeds.toNeeds, Needs.union, Needs.set, Needs.get,
        FastBitset.toBitset_setBit]

private theorem FastNeeds.toNeeds_unionAll (a b : FastNeeds) :
    (a.unionAll b).toNeeds = a.toNeeds.unionAll b.toNeeds := by
  simp [FastNeeds.unionAll, FastNeeds.toNeeds, Needs.unionAll, FastBitset.toBitset_unionInto]

private theorem bool_or_identities (a b c d e : Bool) :
    ((((a || b) || c) || (c || d)) = (((a || b) || c) || d)) ∧
    ((((a || b) || c) || (d || b)) = (((a || b) || c) || d)) ∧
    ((((a || b) || (c || d)) || d) = (((a || d) || b) || c)) ∧
    ((((a || b) || (c || d)) || (d || e)) = ((((a || d) || b) || c) || e)) ∧
    ((a || (b || c)) = ((a || b) || c)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

private theorem bitset_eq_of_testBit {a b : Bitset}
    (h : ∀ k, a.toNat.testBit k = b.toNat.testBit k) : a = b := by
  cases a; cases b; congr 1; exact Nat.eq_of_testBit_eq h

private theorem addTransitiveImpsFast_toNeeds (t : FastNeeds) (imp : Import) (j : Nat)
    (dep : FastNeeds) :
    (addTransitiveImpsFast t imp j dep).toNeeds =
      addTransitiveImps t.toNeeds imp j dep.toNeeds := by
  unfold addTransitiveImpsFast addTransitiveImps
  cases hE : imp.isExported <;> cases hM : imp.isMeta <;> cases hA : imp.importAll <;>
    simp only [Bool.not_true, Bool.not_false, Bool.and_true, Bool.and_false,
      ↓reduceIte, Bool.false_eq_true, FastNeeds.toNeeds,
      Needs.union, Needs.set, Needs.get, NeedsKind.pub, NeedsKind.priv, NeedsKind.metaPub,
      NeedsKind.metaPriv, FastBitset.toBitset_setBit, FastBitset.toBitset_unionInto,
      Needs.mk.injEq] <;>
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    first
    | trivial
    | rfl
    | (apply bitset_eq_of_testBit; intro k;
        simp only [Bitset.union, Bitset.singleton, Nat.testBit_or];
        first
        | exact (bool_or_identities _ _ _ _ false).1.symm
        | exact (bool_or_identities _ _ _ _ false).2.1.symm
        | exact (bool_or_identities _ _ _ _ false).2.2.1.symm
        | exact (bool_or_identities _ _ _ _ _).2.2.2.1.symm
        | exact (bool_or_identities _ _ _ false false).2.2.2.2.symm)

private theorem word_covered_iff (r a : UInt64) :
    ((r &&& a) == r) = true ↔
      ∀ k < 64, r.toNat.testBit k = true → a.toNat.testBit k = true := by
  rw [beq_iff_eq]
  constructor
  · intro hEq k _ hR
    have hNat : (r &&& a).toNat = r.toNat := congrArg UInt64.toNat hEq
    rw [UInt64.toNat_and] at hNat
    have hBit : (r.toNat &&& a.toNat).testBit k = r.toNat.testBit k := by rw [hNat]
    rw [Nat.testBit_and, hR, Bool.true_and] at hBit
    exact hBit
  · intro hBits
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_and]
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_and]
    by_cases hk : k < 64
    · cases hR : r.toNat.testBit k with
      | false => simp
      | true => simp [hBits k hk hR]
    · rw [Nat.testBit_lt_two_pow (uint64_toNat_lt_two_pow r k (by omega)), Bool.false_and]

private theorem bitset_covers_iff (r a : Nat) :
    ((r ^^^ (r &&& a)) == 0) = true ↔
      ∀ i, r.testBit i = true → a.testBit i = true := by
  rw [beq_iff_eq]
  constructor
  · intro h0 i hR
    have hBit : (r ^^^ (r &&& a)).testBit i = false := by rw [h0]; simp
    rw [Nat.testBit_xor, Nat.testBit_and, hR, Bool.true_and] at hBit
    cases hA : a.testBit i <;> simp [hA] at hBit ⊢
  · intro hBits
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_xor, Nat.testBit_and, Nat.zero_testBit]
    cases hR : r.testBit i with
    | false => simp
    | true => simp [hBits i hR]

private theorem FastNeeds.coversPairLoop_iff (a b req : FastNeeds) (n : Nat) :
    ∀ rem, rem ≤ n →
      (FastNeeds.coversPairLoop a b req n rem = true ↔
        ∀ w, n - rem ≤ w → w < n →
          let aPub := a.pub.words.getD w 0 ||| b.pub.words.getD w 0
          let aPriv := a.priv.words.getD w 0 ||| b.priv.words.getD w 0 ||| aPub
          let aMetaPub := a.metaPub.words.getD w 0 ||| b.metaPub.words.getD w 0
          let aMetaPriv := a.metaPriv.words.getD w 0 ||| b.metaPriv.words.getD w 0 ||| aMetaPub
          ((req.pub.words.getD w 0 &&& aPub) == req.pub.words.getD w 0) = true ∧
          ((req.priv.words.getD w 0 &&& aPriv) == req.priv.words.getD w 0) = true ∧
          ((req.metaPub.words.getD w 0 &&& aMetaPub) == req.metaPub.words.getD w 0) = true ∧
          ((req.metaPriv.words.getD w 0 &&& aMetaPriv) == req.metaPriv.words.getD w 0) = true)
  | 0, _ => by
    simp only [FastNeeds.coversPairLoop, true_iff]
    intro w h1 h2; omega
  | rem + 1, hLe => by
    unfold FastNeeds.coversPairLoop
    dsimp only
    generalize hwDef : n - (rem + 1) = w0
    have hFail (hNot : ¬ (
        ((req.pub.words.getD w0 0 &&&
          (a.pub.words.getD w0 0 ||| b.pub.words.getD w0 0)) == req.pub.words.getD w0 0) = true ∧
        ((req.priv.words.getD w0 0 &&&
          (a.priv.words.getD w0 0 ||| b.priv.words.getD w0 0 |||
            (a.pub.words.getD w0 0 ||| b.pub.words.getD w0 0))) ==
          req.priv.words.getD w0 0) = true ∧
        ((req.metaPub.words.getD w0 0 &&&
          (a.metaPub.words.getD w0 0 ||| b.metaPub.words.getD w0 0)) ==
          req.metaPub.words.getD w0 0) = true ∧
        ((req.metaPriv.words.getD w0 0 &&&
          (a.metaPriv.words.getD w0 0 ||| b.metaPriv.words.getD w0 0 |||
            (a.metaPub.words.getD w0 0 ||| b.metaPub.words.getD w0 0))) ==
          req.metaPriv.words.getD w0 0) = true)) :
        false = true ↔ ∀ w, w0 ≤ w → w < n →
          let ap := a.pub.words.getD w 0 ||| b.pub.words.getD w 0
          let apr := a.priv.words.getD w 0 ||| b.priv.words.getD w 0 ||| ap
          let amp := a.metaPub.words.getD w 0 ||| b.metaPub.words.getD w 0
          let ampr := a.metaPriv.words.getD w 0 ||| b.metaPriv.words.getD w 0 ||| amp
          ((req.pub.words.getD w 0 &&& ap) == req.pub.words.getD w 0) = true ∧
          ((req.priv.words.getD w 0 &&& apr) == req.priv.words.getD w 0) = true ∧
          ((req.metaPub.words.getD w 0 &&& amp) == req.metaPub.words.getD w 0) = true ∧
          ((req.metaPriv.words.getD w 0 &&& ampr) == req.metaPriv.words.getD w 0) = true := by
      simp only [Bool.false_eq_true, false_iff]
      intro hAll
      exact hNot (hAll w0 (Nat.le_refl w0) (by omega))
    simp only [bne]
    by_cases h1 : ((req.pub.words.getD w0 0 &&&
        (a.pub.words.getD w0 0 ||| b.pub.words.getD w0 0)) == req.pub.words.getD w0 0) = true
    · simp only [h1, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : ((req.priv.words.getD w0 0 &&&
          (a.priv.words.getD w0 0 ||| b.priv.words.getD w0 0 |||
            (a.pub.words.getD w0 0 ||| b.pub.words.getD w0 0))) ==
          req.priv.words.getD w0 0) = true
      · simp only [h2, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        by_cases h3 : ((req.metaPub.words.getD w0 0 &&&
            (a.metaPub.words.getD w0 0 ||| b.metaPub.words.getD w0 0)) ==
            req.metaPub.words.getD w0 0) = true
        · simp only [h3, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          by_cases h4 : ((req.metaPriv.words.getD w0 0 &&&
              (a.metaPriv.words.getD w0 0 ||| b.metaPriv.words.getD w0 0 |||
                (a.metaPub.words.getD w0 0 ||| b.metaPub.words.getD w0 0))) ==
              req.metaPriv.words.getD w0 0) = true
          · simp only [h4, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            rw [FastNeeds.coversPairLoop_iff a b req n rem (by omega)]
            constructor
            · intro hRest w hLo hHi
              by_cases hEq : w = w0
              · subst hEq; exact ⟨h1, h2, h3, h4⟩
              · exact hRest w (by omega) hHi
            · intro hAll w hLo hHi
              exact hAll w (by omega) hHi
          · simp only [Bool.eq_false_iff.mpr h4, Bool.not_false, ↓reduceIte]
            exact hFail (by intro h; exact h4 h.2.2.2)
        · simp only [Bool.eq_false_iff.mpr h3, Bool.not_false, ↓reduceIte]
          exact hFail (by intro h; exact h3 h.2.2.1)
      · simp only [Bool.eq_false_iff.mpr h2, Bool.not_false, ↓reduceIte]
        exact hFail (by intro h; exact h2 h.2.1)
    · simp only [Bool.eq_false_iff.mpr h1, Bool.not_false, ↓reduceIte]
      exact hFail (by intro h; exact h1 h.1)

private theorem FastNeeds.coversPair_eq (a b req : FastNeeds) :
    FastNeeds.coversPair a b req = (a.toNeeds.unionAll b.toNeeds).covers req.toNeeds := by
  rw [Bool.eq_iff_iff]
  unfold FastNeeds.coversPair Needs.covers NeedsKind.all Needs.coversKind
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, Needs.unionAll,
    Needs.get, NeedsKind.pub, NeedsKind.priv, NeedsKind.metaPub, NeedsKind.metaPriv,
    FastNeeds.toNeeds, Bitset.union, Bool.not_true, Bool.not_false, ↓reduceIte, Bool.false_eq_true]
  rw [FastNeeds.coversPairLoop_iff a b req _ _ (Nat.le_refl _),
    bitset_covers_iff, bitset_covers_iff, bitset_covers_iff, bitset_covers_iff]
  have hTest : ∀ (s : FastBitset) (i : Nat),
      s.toBitset.toNat.testBit i = (s.words.getD (i / 64) 0).toNat.testBit (i % 64) :=
    FastBitset.toBitset_testBit
  constructor
  · intro hW
    have hWord (w : Nat) :
        let aPub := a.pub.words.getD w 0 ||| b.pub.words.getD w 0
        let aPriv := a.priv.words.getD w 0 ||| b.priv.words.getD w 0 ||| aPub
        let aMetaPub := a.metaPub.words.getD w 0 ||| b.metaPub.words.getD w 0
        let aMetaPriv := a.metaPriv.words.getD w 0 ||| b.metaPriv.words.getD w 0 ||| aMetaPub
        ((req.pub.words.getD w 0 &&& aPub) == req.pub.words.getD w 0) = true ∧
        ((req.priv.words.getD w 0 &&& aPriv) == req.priv.words.getD w 0) = true ∧
        ((req.metaPub.words.getD w 0 &&& aMetaPub) == req.metaPub.words.getD w 0) = true ∧
        ((req.metaPriv.words.getD w 0 &&& aMetaPriv) == req.metaPriv.words.getD w 0) = true := by
      by_cases hLt : w < max (max req.pub.words.size req.priv.words.size)
          (max req.metaPub.words.size req.metaPriv.words.size)
      · exact hW w (by omega) hLt
      · have h1 : req.pub.words.getD w 0 = 0 := by
          rw [array_getD_eq_getElem?, Array.getElem?_eq_none (by omega)]; rfl
        have h2 : req.priv.words.getD w 0 = 0 := by
          rw [array_getD_eq_getElem?, Array.getElem?_eq_none (by omega)]; rfl
        have h3 : req.metaPub.words.getD w 0 = 0 := by
          rw [array_getD_eq_getElem?, Array.getElem?_eq_none (by omega)]; rfl
        have h4 : req.metaPriv.words.getD w 0 = 0 := by
          rw [array_getD_eq_getElem?, Array.getElem?_eq_none (by omega)]; rfl
        simp [h1, h2, h3, h4]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i hR
      have h1 := (word_covered_iff _ _).mp (hWord (i / 64)).1 (i % 64) (Nat.mod_lt i (by omega))
      rw [hTest] at hR
      simpa [Nat.testBit_or, hTest, UInt64.toNat_or] using h1 hR
    · intro i hR
      have h2 := (word_covered_iff _ _).mp (hWord (i / 64)).2.1 (i % 64) (Nat.mod_lt i (by omega))
      rw [hTest] at hR
      simpa [Nat.testBit_or, hTest, UInt64.toNat_or, Bool.or_assoc] using h2 hR
    · intro i hR
      have h3 := (word_covered_iff _ _).mp (hWord (i / 64)).2.2.1 (i % 64) (Nat.mod_lt i (by omega))
      rw [hTest] at hR
      simpa [Nat.testBit_or, hTest, UInt64.toNat_or] using h3 hR
    · intro i hR
      have h4 := (word_covered_iff _ _).mp (hWord (i / 64)).2.2.2 (i % 64) (Nat.mod_lt i (by omega))
      rw [hTest] at hR
      simpa [Nat.testBit_or, hTest, UInt64.toNat_or, Bool.or_assoc] using h4 hR
  · rintro ⟨hPub, hPriv, hMetaPub, hMetaPriv⟩ w _ _
    refine ⟨(word_covered_iff _ _).mpr ?_, (word_covered_iff _ _).mpr ?_,
      (word_covered_iff _ _).mpr ?_, (word_covered_iff _ _).mpr ?_⟩
    · intro k hk hR
      have hI := hPub (64 * w + k)
      have hDiv : (64 * w + k) / 64 = w := by omega
      have hMod : (64 * w + k) % 64 = k := by omega
      simp only [hTest, Nat.testBit_or, hDiv, hMod] at hI
      simpa [UInt64.toNat_or, Nat.testBit_or] using hI hR
    · intro k hk hR
      have hI := hPriv (64 * w + k)
      have hDiv : (64 * w + k) / 64 = w := by omega
      have hMod : (64 * w + k) % 64 = k := by omega
      simp only [hTest, Nat.testBit_or, hDiv, hMod] at hI
      simpa [UInt64.toNat_or, Nat.testBit_or, Bool.or_assoc] using hI hR
    · intro k hk hR
      have hI := hMetaPub (64 * w + k)
      have hDiv : (64 * w + k) / 64 = w := by omega
      have hMod : (64 * w + k) % 64 = k := by omega
      simp only [hTest, Nat.testBit_or, hDiv, hMod] at hI
      simpa [UInt64.toNat_or, Nat.testBit_or] using hI hR
    · intro k hk hR
      have hI := hMetaPriv (64 * w + k)
      have hDiv : (64 * w + k) / 64 = w := by omega
      have hMod : (64 * w + k) % 64 = k := by omega
      simp only [hTest, Nat.testBit_or, hDiv, hMod] at hI
      simpa [UInt64.toNat_or, Nat.testBit_or, Bool.or_assoc] using hI hR

private theorem buildSuffixLoop_spec (cands : Array (Import × FastNeeds)) :
    ∀ idx suffix, idx ≤ cands.size → suffix.size = cands.size + 1 →
      (∀ j, idx ≤ j → j ≤ cands.size →
        (suffix.getD j (FastNeeds.empty 0)).toNeeds =
          unionContribs ((cands.toList.drop j).map fun p => (p.1, p.2.toNeeds))) →
      ∀ j, j ≤ cands.size →
        ((buildSuffixLoop cands idx suffix).getD j (FastNeeds.empty 0)).toNeeds =
          unionContribs ((cands.toList.drop j).map fun p => (p.1, p.2.toNeeds))
  | 0, suffix, _, _, hInv, j, hj => hInv j (Nat.zero_le j) hj
  | idx + 1, suffix, hIdx, hSz, hInv, j, hj => by
    unfold buildSuffixLoop
    apply buildSuffixLoop_spec cands idx _ (by omega) (by rw [Array.size_setIfInBounds]; exact hSz)
    · intro k hkLo hkHi
      by_cases hEq : k = idx
      · subst hEq
        have hLtSuf : k < suffix.size := by omega
        have hLtCand : k < cands.size := by omega
        have hSet :
            (suffix.setIfInBounds k
              ((suffix.getD (k + 1) (FastNeeds.empty 0)).unionAll
                (cands.getD k (default, FastNeeds.empty 0)).2)).getD k (FastNeeds.empty 0) =
              (suffix.getD (k + 1) (FastNeeds.empty 0)).unionAll cands[k].2 := by
          rw [array_getD_eq_getElem?, Array.getElem?_setIfInBounds]
          simp only [↓reduceIte, hLtSuf, Option.getD_some]
          congr 1
          rw [array_getD_eq_getElem?, Array.getElem?_eq_getElem hLtCand, Option.getD_some]
        rw [hSet, FastNeeds.toNeeds_unionAll, hInv (k + 1) (Nat.le_refl _) (by omega),
          needs_unionAll_comm]
        have hDrop : cands.toList.drop k = cands[k] :: cands.toList.drop (k + 1) := by
          have hkList : k < cands.toList.length := by simpa using hLtCand
          simpa using List.drop_eq_getElem_cons hkList
        rw [hDrop, List.map_cons, unionContribs_cons]
      · have hNe : idx ≠ k := Ne.symm hEq
        have hKeep :
            (suffix.setIfInBounds idx
              ((suffix.getD (idx + 1) (FastNeeds.empty 0)).unionAll
                (cands.getD idx (default, FastNeeds.empty 0)).2)).getD k (FastNeeds.empty 0) =
              suffix.getD k (FastNeeds.empty 0) := by
          rw [array_getD_eq_getElem? (suffix.setIfInBounds _ _),
            array_getD_eq_getElem? suffix k, Array.getElem?_setIfInBounds]
          simp only [hNe, ↓reduceIte]
        rw [hKeep]
        exact hInv k (by omega) hkHi
    · exact hj

private theorem buildSuffix_toNeeds (numWords : Nat) (cands : Array (Import × FastNeeds))
    (j : Nat) (hj : j ≤ cands.size) :
    ((buildSuffix numWords cands).getD j (FastNeeds.empty 0)).toNeeds =
      unionContribs ((cands.toList.drop j).map fun p => (p.1, p.2.toNeeds)) := by
  unfold buildSuffix
  apply buildSuffixLoop_spec cands cands.size _ (Nat.le_refl _) (Array.size_replicate)
  · intro k hkLo hkHi
    have hEq : k = cands.size := by omega
    subst hEq
    have hDrop : cands.toList.drop cands.size = [] := by
      simp [List.drop_eq_nil_iff]
    rw [hDrop, array_getD_eq_getElem?, Array.getElem?_replicate]
    simp only [Nat.lt_add_one, ↓reduceIte, Option.getD_some, FastNeeds.toNeeds_empty,
      List.map_nil, unionContribs, List.foldl_nil]
  · exact hj

private theorem greedyPassLoop_eq (base : Needs) (needs : FastNeeds)
    (cands : Array (Import × FastNeeds)) (suffix : Array FastNeeds)
    (hSuf : ∀ j, j ≤ cands.size →
      (suffix.getD j (FastNeeds.empty 0)).toNeeds =
        unionContribs ((cands.toList.drop j).map fun p => (p.1, p.2.toNeeds))) :
    ∀ rem i baseKept keptRev dropped,
      rem + i = cands.size →
      baseKept.toNeeds = base.unionAll (unionContribs keptRev) →
      greedyPassLoop needs cands suffix rem i baseKept dropped =
        dropped.toList ++
          (greedyRedundantSplit base needs.toNeeds keptRev
            ((cands.toList.drop i).map fun p => (p.1, p.2.toNeeds))).1
  | 0, i, _, keptRev, dropped, hSum, _ => by
    have hDrop : cands.toList.drop i = [] := by
      rw [List.drop_eq_nil_iff]; simp; omega
    simp [greedyPassLoop, hDrop, greedyRedundantSplit]
  | rem + 1, i, baseKept, keptRev, dropped, hSum, hBase => by
    have hi : i < cands.size := by omega
    have hDrop : cands.toList.drop i = cands[i] :: cands.toList.drop (i + 1) := by
      have hiList : i < cands.toList.length := by simpa using hi
      simpa using List.drop_eq_getElem_cons hiList
    unfold greedyPassLoop
    simp only [hi, ↓reduceDIte]
    rw [hDrop, List.map_cons, greedyRedundantSplit]
    have hCov : FastNeeds.coversPair baseKept (suffix.getD (i + 1) (FastNeeds.empty 0)) needs =
        ((base.unionAll (unionContribs keptRev)).unionAll
          (unionContribs ((cands.toList.drop (i + 1)).map fun p => (p.1, p.2.toNeeds)))).covers
            needs.toNeeds := by
      rw [FastNeeds.coversPair_eq, hBase, hSuf (i + 1) (by omega)]
    rw [hCov]
    split
    · rw [greedyPassLoop_eq base needs cands suffix hSuf rem (i + 1) baseKept keptRev
        (dropped.push cands[i].1) (by omega) hBase]
      simp [Array.toList_push, List.append_assoc]
    · have hBase' :
          (baseKept.unionAll cands[i].2).toNeeds =
            base.unionAll (unionContribs ((cands[i].1, cands[i].2.toNeeds) :: keptRev)) := by
        rw [FastNeeds.toNeeds_unionAll, hBase, unionContribs_cons,
          needs_unionAll_comm cands[i].2.toNeeds (unionContribs keptRev),
          needs_unionAll_assoc]
      exact greedyPassLoop_eq base needs cands suffix hSuf rem (i + 1)
        (baseKept.unionAll cands[i].2) ((cands[i].1, cands[i].2.toNeeds) :: keptRev) dropped
        (by omega) hBase'

private theorem greedyRedundantFast_eq (numWords : Nat) (base needs : FastNeeds)
    (cands : Array (Import × FastNeeds)) :
    greedyRedundantFast numWords base needs cands =
      let specCands := cands.toList.map fun p => (p.1, p.2.toNeeds)
      if (base.toNeeds.unionAll (unionContribs specCands)).covers needs.toNeeds then
        some (greedyRedundant base.toNeeds needs.toNeeds specCands)
      else
        none := by
  unfold greedyRedundantFast greedyRedundant
  have hSuf0 :
      ((buildSuffix numWords cands).getD 0 (FastNeeds.empty numWords)).toNeeds =
        unionContribs (cands.toList.map fun p => (p.1, p.2.toNeeds)) := by
    have hSz : 0 < (buildSuffix numWords cands).size := by
      unfold buildSuffix
      have hL : ∀ idx s, (buildSuffixLoop cands idx s).size = s.size := by
        intro idx
        induction idx with
        | zero => intro s; rfl
        | succ idx ih =>
          intro s; unfold buildSuffixLoop; rw [ih, Array.size_setIfInBounds]
      rw [hL, Array.size_replicate]; omega
    have hD : (buildSuffix numWords cands).getD 0 (FastNeeds.empty numWords) =
        (buildSuffix numWords cands).getD 0 (FastNeeds.empty 0) := by
      rw [array_getD_eq_getElem?, array_getD_eq_getElem?, Array.getElem?_eq_getElem hSz]
      rfl
    rw [hD]
    simpa using buildSuffix_toNeeds numWords cands 0 (Nat.zero_le _)
  dsimp only
  rw [FastNeeds.coversPair_eq, hSuf0]
  split
  · congr 1
    have hBase : base.toNeeds = base.toNeeds.unionAll (unionContribs []) := by
      change base.toNeeds = base.toNeeds.unionAll {}
      rw [needs_unionAll_empty]
    have hPass := greedyPassLoop_eq base.toNeeds needs cands (buildSuffix numWords cands)
      (buildSuffix_toNeeds numWords cands) cands.size 0 base [] #[] (by omega) hBase
    simpa using hPass
  · rfl

private theorem greedyRedundantFast_sound (numWords : Nat) (base needs : FastNeeds)
    (cands : Array (Import × FastNeeds)) (dropped : List Import)
    (h : greedyRedundantFast numWords base needs cands = some dropped) :
    let specCands := cands.toList.map fun p => (p.1, p.2.toNeeds)
    dropped = (greedyRedundantSplit base.toNeeds needs.toNeeds [] specCands).1 ∧
      (base.toNeeds.unionAll
        (unionContribs (greedyRedundantSplit base.toNeeds needs.toNeeds [] specCands).2)).covers
          needs.toNeeds = true := by
  rw [greedyRedundantFast_eq] at h
  dsimp only at h ⊢
  split at h
  · rename_i hCov
    injection h with hEq
    refine ⟨hEq.symm, ?_⟩
    apply greedyRedundantSplit_covers base.toNeeds needs.toNeeds []
      (cands.toList.map fun p => (p.1, p.2.toNeeds))
    have hNil : unionContribs [] = {} := rfl
    rw [hNil, needs_unionAll_empty]
    exact hCov
  · cases h

end AcornUnusedImports
