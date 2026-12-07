module

public import Lean.Environment
public import AcornTools.ModuleInventory
import Lean.Message
import Lean.Util.Path
import Regula.ReplayPartition

public section

namespace AcornReplayPreflight

open Lean

inductive FailureKind where
  | deterministicTimeout
  | deepRecursion
  | excessiveMemory
  | interrupted
  | kernel
  | internal
  deriving DecidableEq, Repr

@[expose] def FailureKind.tag : FailureKind → String
  | .deterministicTimeout => "deterministicTimeout"
  | .deepRecursion => "deepRecursion"
  | .excessiveMemory => "excessiveMemory"
  | .interrupted => "interrupted"
  | .kernel => "kernel"
  | .internal => "internal"

@[expose] def FailureKind.statusTag : FailureKind → String
  | .deterministicTimeout => "TIMEOUT"
  | .deepRecursion => "DEEP_RECURSION"
  | .excessiveMemory => "OOM"
  | .interrupted => "INTERRUPTED"
  | .kernel => "KERNEL_ERR"
  | .internal => "ERROR"

@[expose] def FailureKind.isBoundedLimit : FailureKind → Bool
  | .deterministicTimeout | .deepRecursion | .excessiveMemory => true
  | .interrupted | .kernel | .internal => false

@[expose] def FailureKind.priority : FailureKind → Nat
  | .deterministicTimeout => 5
  | .deepRecursion => 5
  | .excessiveMemory => 5
  | .kernel => 4
  | .internal => 3
  | .interrupted => 1

structure ReplayFailureInfo where
  kind : FailureKind
  declName : Name
  detail : String
  deriving DecidableEq, Repr

@[expose] def pickPrimaryFailure (failures : List ReplayFailureInfo) :
    Option ReplayFailureInfo :=
  failures.foldl (init := none) fun best? cur =>
    match best? with
    | none => some cur
    | some best =>
      if cur.kind.priority > best.kind.priority then some cur else some best

structure ReplayTarget where
  module : Name
  modStr : String
  olean? : Option System.FilePath := none
  deriving DecidableEq, Repr

structure ArtifactOverride where
  module : Name
  olean : System.FilePath
  deriving DecidableEq, Repr

structure ReplayConfig where
  topCount : Nat := 5
  slowMs : Nat := 1000
  targets : List ReplayTarget := []
  overrides : List ArtifactOverride := []
  deriving DecidableEq, Repr

@[expose] def parseNatDecimal (raw : String) : Option Nat :=
  if raw.isEmpty then none
  else
    raw.toList.foldlM (init := 0) fun acc c =>
      if '0' ≤ c && c ≤ '9' then
        some (acc * 10 + (c.toNat - '0'.toNat))
      else
        none

@[expose] def splitDotChars : List Char → List Char → List String
  | [], cur => [String.ofList cur.reverse]
  | '.' :: rest, cur => String.ofList cur.reverse :: splitDotChars rest []
  | c :: rest, cur => splitDotChars rest (c :: cur)

@[expose] def parseModuleName (raw : String) : Option Name :=
  match raw.toList with
  | [] | '-' :: _ => none
  | cs =>
    let segs := splitDotChars cs []
    if segs.any (fun s => s.toList.isEmpty || s.toList.any (fun c =>
        c == ' ' || c == '\t' || c == '\n' || c == '\r' ||
        c == '/' || c == '\\' || c == Char.ofNat 0)) then
      none
    else
      some (segs.foldl Name.str .anonymous)

@[expose] def parseConfig (args : List String) : Except String ReplayConfig := do
  let rec go (cfg : ReplayConfig) (cur? : Option ReplayTarget) :
      List String → Except String ReplayConfig
    | [] =>
      let targets := match cur? with
        | none => cfg.targets
        | some t => cfg.targets ++ [t]
      if targets.isEmpty then
        throw "replay-preflight requires at least one --module argument"
      else
        pure { cfg with targets }
    | "--top" :: raw :: rest =>
      match parseNatDecimal raw with
      | some n => go { cfg with topCount := n } cur? rest
      | none => throw s!"invalid --top value: {raw}"
    | ["--top"] =>
      throw "--top requires a non-negative integer"
    | "--slow-ms" :: raw :: rest =>
      match parseNatDecimal raw with
      | some n => go { cfg with slowMs := n } cur? rest
      | none => throw s!"invalid --slow-ms value: {raw}"
    | ["--slow-ms"] =>
      throw "--slow-ms requires a non-negative integer"
    | "--module" :: modStr :: rest =>
      match parseModuleName modStr with
      | none => throw s!"invalid --module value: {modStr}"
      | some mod =>
        let targets := match cur? with
          | none => cfg.targets
          | some t => cfg.targets ++ [t]
        if targets.any (fun t => AcornModuleInventory.nameEq t.module mod) then
          throw s!"duplicate --module argument: {modStr}"
        else
          go { cfg with targets } (some { module := mod, modStr }) rest
    | ["--module"] =>
      throw "--module requires a module name"
    | "--olean" :: path :: rest =>
      match cur? with
      | none => throw "--olean requires a preceding --module"
      | some t =>
        if t.olean?.isSome then
          throw s!"duplicate --olean for {t.modStr}"
        else if path.isEmpty then
          throw s!"empty --olean path for {t.modStr}"
        else
          go cfg (some { t with olean? := some path }) rest
    | ["--olean"] =>
      throw "--olean requires a path argument"
    | "--art" :: modStr :: path :: rest =>
      match parseModuleName modStr with
      | none => throw s!"invalid --art module value: {modStr}"
      | some mod =>
        if path.isEmpty then
          throw s!"empty --art path for {modStr}"
        else
          go { cfg with overrides := cfg.overrides ++ [{ module := mod, olean := path }] } cur? rest
    | "--art" :: _ =>
      throw "--art requires <module> <olean-path>"
    | bad :: _ =>
      throw s!"unexpected replay-preflight argument: {bad}"
  go {} none args

@[expose] def sanitizeSingleLine (text : String) : String :=
  let mapped := text.toList.map fun c =>
    if c == '\n' || c == '\r' || c == '\t' then ' ' else c
  let trimmed := ((mapped.dropWhile (· == ' ')).reverse.dropWhile (· == ' ')).reverse
  String.ofList trimmed

structure DeclTiming where
  name : Name
  ms : Nat
  deriving DecidableEq, Repr

@[expose] def nameLexLt : Name → Name → Bool
  | .anonymous, .anonymous => false
  | .anonymous, _ => true
  | _, .anonymous => false
  | .str p1 s1, .str p2 s2 =>
    if AcornModuleInventory.nameEq p1 p2 then s1 < s2 else nameLexLt p1 p2
  | .num p1 n1, .num p2 n2 =>
    if AcornModuleInventory.nameEq p1 p2 then n1 < n2 else nameLexLt p1 p2
  | .str _ _, .num _ _ => true
  | .num _ _, .str _ _ => false

@[expose] def declTimingGt (a b : DeclTiming) : Bool :=
  if a.ms != b.ms then a.ms > b.ms
  else nameLexLt a.name b.name

@[expose] def takeReportedDeclsAux (topCount slowMs : Nat) :
    Nat → List DeclTiming → List DeclTiming
  | _, [] => []
  | idx, item :: rest =>
    if idx < topCount || (slowMs > 0 && item.ms ≥ slowMs) then
      item :: takeReportedDeclsAux topCount slowMs (idx + 1) rest
    else
      []

@[expose] def selectReportedDecls (topCount slowMs : Nat) (timings : List DeclTiming) :
    List DeclTiming :=
  takeReportedDeclsAux topCount slowMs 0 (timings.mergeSort declTimingGt)

def classifyKernelException (ex : Kernel.Exception) : FailureKind :=
  match ex with
  | .deterministicTimeout => .deterministicTimeout
  | .deepRecursion => .deepRecursion
  | .excessiveMemory => .excessiveMemory
  | .interrupted => .interrupted
  | _ => .kernel

private def formatDisplayName (displayNames : Std.HashMap Name Name) (n : Name) : Name :=
  let orig := displayNames.getD n n
  (privateToUserName? orig).getD orig

private def formatFailureInfo (displayNames : Std.HashMap Name Name)
    (failure : Regula.ReplayPartition.ReplayFailure) : IO ReplayFailureInfo :=
  match failure with
  | .message msg =>
    pure { kind := .internal, declName := .anonymous, detail := sanitizeSingleLine msg }
  | .kernel name ex => do
    let kind := classifyKernelException ex
    let msg ← (ex.toMessageData {}).toString
    pure {
      kind
      declName := formatDisplayName displayNames name
      detail := sanitizeSingleLine msg
    }

private def buildImportArtifactsFor (olean : System.FilePath) : IO ImportArtifacts := do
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

private def readModulePrivateData (olean : System.FilePath) :
    IO (ModuleData × Array (ModuleData × CompactedRegion)) := do
  let server := OLeanLevel.server.adjustFileName olean
  let priv := OLeanLevel.private.adjustFileName olean
  let mut partPaths := #[olean]
  if ← server.pathExists then partPaths := partPaths.push server
  if ← priv.pathExists then partPaths := partPaths.push priv
  let parts ← readModuleDataParts partPaths
  let some (modData, _) := parts.back?
    | throw (IO.userError s!"empty module data for {olean}")
  return (modData, parts)

private def isReplayableModuleConst (ci : ConstantInfo) : Bool :=
  Regula.ReplayPartition.isSafeReplayable ci &&
    match ci with
    | .quotInfo v =>
      match v.kind with
      | .type => true
      | _ => false
    | _ => true

private def freshCopyName (baseEnv : Kernel.Environment)
    (modConstants : Std.HashMap Name ConstantInfo)
    (copyRoot : Name) (startIdx : Nat) : Nat → Name × Nat
  | 0 => (Name.num copyRoot startIdx, startIdx + 1)
  | fuel + 1 =>
    let cand := Name.num copyRoot startIdx
    if (baseEnv.find? cand).isNone && !modConstants.contains cand then
      (cand, startIdx + 1)
    else
      freshCopyName baseEnv modConstants copyRoot (startIdx + 1) fuel

private def verifyBatchTimed (env0 : Kernel.Environment)
    (units : Array Regula.ReplayPartition.ReplayUnit)
    (batch : Regula.ReplayPartition.Batch)
    (cancelTk : IO.CancelToken)
    (displayNames : Std.HashMap Name Name) :
    IO (Except ReplayFailureInfo (Array DeclTiming)) := do
  let mut env := env0
  let mut timings : Array DeclTiming := #[]
  for u in batch.unitIndices do
    match units[u]? with
    | some (.decl name d _) =>
      let t0 ← IO.monoMsNow
      match env.addDeclCore Regula.ReplayPartition.replayMaxHeartbeats
          Regula.ReplayPartition.replayMaxRecDepth d (some cancelTk) with
      | .ok env' =>
        let dt := (← IO.monoMsNow) - t0
        env := env'
        timings := timings.push { name := formatDisplayName displayNames name, ms := dt }
      | .error ex =>
        cancelTk.set
        let info ← formatFailureInfo displayNames (.kernel name ex)
        return .error info
    | _ =>
      cancelTk.set
      return .error {
        kind := .internal
        declName := .anonymous
        detail := s!"non-decl unit index {u} in replay batch"
      }
  return .ok timings

private structure ModuleReplayResult where
  modStr : String
  wallMs : Nat
  declCount : Nat
  skippedUnsafe : Nat
  timings : Array DeclTiming
  failure? : Option ReplayFailureInfo

private def replaySingleModule (arts : NameMap ImportArtifacts) (target : ReplayTarget) :
    IO ModuleReplayResult := do
  let totalStart ← IO.monoMsNow
  let oleanPath ← match target.olean? with
    | some p => pure p
    | none => findOLean target.module
  let (modData, _partsKeepAlive) ← readModulePrivateData oleanPath
  let depEnv? ←
    if modData.imports.isEmpty then
      pure none
    else
      some <$> importModules modData.imports {} (loadExts := false) (level := .private)
        (arts := arts)
  let baseKernelEnv : Kernel.Environment ← match depEnv? with
    | none => pure (← mkEmptyEnvironment).toKernelEnv
    | some depEnv => pure depEnv.toKernelEnv
  let copyRoot : Name := Name.str .anonymous "_acorn_replay_copy"
  let mut copyIdx : Nat := 0
  let mut modConstants : Std.HashMap Name ConstantInfo := {}
  let mut displayNames : Std.HashMap Name Name := {}
  let mut skippedUnsafe : Nat := 0
  let count := min modData.constNames.size modData.constants.size
  for i in [:count] do
    let k := modData.constNames[i]!
    let ci := modData.constants[i]!
    if !isReplayableModuleConst ci then
      if ci.isUnsafe || ci.isPartial then
        skippedUnsafe := skippedUnsafe + 1
    else
      match baseKernelEnv.find? k with
      | none =>
        modConstants := modConstants.insert k ci
      | some existing =>
        match ci with
        | .thmInfo v =>
          let (fresh, nextIdx) :=
            freshCopyName baseKernelEnv modConstants copyRoot copyIdx (count + 16)
          copyIdx := nextIdx
          modConstants := modConstants.insert fresh
            (.thmInfo { v with name := fresh, all := [fresh] })
          displayNames := displayNames.insert fresh k
        | _ =>
          if existing != ci then
            return {
              modStr := target.modStr
              wallMs := (← IO.monoMsNow) - totalStart
              declCount := 0
              skippedUnsafe
              timings := #[]
              failure? := some {
                kind := .internal
                declName := (privateToUserName? k).getD k
                detail := s!"constant {k} disagrees with imported environment"
              }
            }
  if modConstants.isEmpty then
    return {
      modStr := target.modStr
      wallMs := (← IO.monoMsNow) - totalStart
      declCount := 0
      skippedUnsafe
      timings := #[]
      failure? := none
    }
  let plan ← match Regula.ReplayPartition.buildPlan modConstants with
    | .ok p => pure p
    | .error msg =>
      return {
        modStr := target.modStr
        wallMs := (← IO.monoMsNow) - totalStart
        declCount := 0
        skippedUnsafe
        timings := #[]
        failure? := some {
          kind := .internal
          declName := .anonymous
          detail := sanitizeSingleLine msg
        }
      }
  let cancelTk ← IO.CancelToken.new
  let mut spine : Regula.ReplayPartition.SpineState := {
    env := baseKernelEnv
    selected := #[]
    batchCursor := 0
    inBatch := false
    batchStartEnv := baseKernelEnv
    curCount := 0
  }
  let mut spineTimings : Array DeclTiming := #[]
  for u in plan.order do
    let isCheckedSpine := match plan.units[u]? with
      | some (.induct ..) | some (.quot ..) => true
      | _ => false
    let t0 ← if isCheckedSpine then IO.monoMsNow else pure 0
    match Regula.ReplayPartition.stepSpine plan (some cancelTk) spine u with
    | .ok nextSpine =>
      if isCheckedSpine then
        let dt := (← IO.monoMsNow) - t0
        let uName := match plan.units[u]? with
          | some unit => formatDisplayName displayNames unit.key
          | none => .anonymous
        spineTimings := spineTimings.push { name := uName, ms := dt }
      spine := nextSpine
    | .error fail =>
      cancelTk.set
      let info ← formatFailureInfo displayNames fail
      return {
        modStr := target.modStr
        wallMs := (← IO.monoMsNow) - totalStart
        declCount := spineTimings.size
        skippedUnsafe
        timings := spineTimings
        failure? := some info
      }
  if spine.inBatch || spine.batchCursor != plan.batches.size then
    return {
      modStr := target.modStr
      wallMs := (← IO.monoMsNow) - totalStart
      declCount := spineTimings.size
      skippedUnsafe
      timings := spineTimings
      failure? := some {
        kind := .internal
        declName := .anonymous
        detail := "replay spine did not cover every planned batch"
      }
    }
  let tasks ← spine.selected.mapM fun (batchEnv, batch) =>
    IO.asTask (prio := .default)
      (verifyBatchTimed batchEnv plan.units batch cancelTk displayNames)
  let mut allTimings := spineTimings
  let mut failures : List ReplayFailureInfo := []
  for task in tasks do
    match task.get with
    | .ok (.ok batchTimings) =>
      allTimings := allTimings ++ batchTimings
    | .ok (.error failInfo) =>
      failures := failInfo :: failures
    | .error ioErr =>
      cancelTk.set
      failures := {
        kind := .internal
        declName := .anonymous
        detail := sanitizeSingleLine ioErr.toString
      } :: failures
  let wallMs := (← IO.monoMsNow) - totalStart
  let primaryFailure? := pickPrimaryFailure failures.reverse
  return {
    modStr := target.modStr
    wallMs
    declCount := allTimings.size
    skippedUnsafe
    timings := allTimings
    failure? := primaryFailure?
  }

def run (args : List String) : IO UInt32 := do
  let cfg ← IO.ofExcept (parseConfig args)
  initSearchPath (← findSysroot)
  let mut arts : NameMap ImportArtifacts := {}
  for ov in cfg.overrides do
    let ia ← buildImportArtifactsFor ov.olean
    arts := arts.insert ov.module ia
  for target in cfg.targets do
    if let some oleanPath := target.olean? then
      let ia ← buildImportArtifactsFor oleanPath
      arts := arts.insert target.module ia
  let mut exitCode : UInt32 := 0
  for target in cfg.targets do
    let res ← replaySingleModule arts target
    let reported := selectReportedDecls cfg.topCount cfg.slowMs res.timings.toList
    let (maxMs, maxNameStr) := match reported.head? with
      | some top => (top.ms, top.name.toString)
      | none =>
        match (res.timings.toList.mergeSort declTimingGt).head? with
        | some top => (top.ms, top.name.toString)
        | none => (0, "-")
    match res.failure? with
    | none =>
      IO.println (s!"MODULE\t{res.modStr}\tOK\t{res.wallMs}\t{res.declCount}\t" ++
        s!"{res.skippedUnsafe}\t{maxMs}\t{maxNameStr}")
      for item in reported do
        IO.println s!"DECL\t{res.modStr}\t{item.name}\t{item.ms}"
    | some fail =>
      IO.println (s!"MODULE\t{res.modStr}\t{fail.kind.statusTag}\t{res.wallMs}\t" ++
        s!"{res.declCount}\t{res.skippedUnsafe}\t{maxMs}\t{maxNameStr}")
      for item in reported do
        IO.println s!"DECL\t{res.modStr}\t{item.name}\t{item.ms}"
      IO.println (s!"FAIL\t{res.modStr}\t{fail.kind.tag}\t{fail.declName}\t{fail.detail}")
      if fail.kind.isBoundedLimit then
        if exitCode == 0 then exitCode := 2
      else
        exitCode := 1
  return exitCode

private theorem priority_gt_interrupted (k : FailureKind) (h : k ≠ .interrupted) :
    k.priority > FailureKind.interrupted.priority := by
  cases k <;> simp_all [FailureKind.priority]

private theorem foldl_pickPrimary_preserves (xs : List ReplayFailureInfo)
    (init : Option ReplayFailureInfo) :
    ∀ (b : ReplayFailureInfo),
      init = some b →
      ∃ out,
        xs.foldl (init := init) (fun best? cur =>
          match best? with
          | none => some cur
          | some best => if cur.kind.priority > best.kind.priority then some cur else some best) =
          some out ∧
        b.kind.priority ≤ out.kind.priority := by
  induction xs generalizing init with
  | nil =>
    intro b hInit
    exact ⟨b, hInit, Nat.le_refl _⟩
  | cons x rest ih =>
    intro b hInit
    subst hInit
    simp only [List.foldl_cons]
    by_cases hgt : x.kind.priority > b.kind.priority
    · simp only [hgt, ↓reduceIte]
      obtain ⟨out, hOut, hLe⟩ := ih (some x) x rfl
      exact ⟨out, hOut, Nat.le_trans (Nat.le_of_lt hgt) hLe⟩
    · simp only [hgt, ↓reduceIte]
      exact ih (some b) b rfl

theorem pickPrimaryFailure_prefers_non_interrupted (failures : List ReplayFailureInfo)
    (f : ReplayFailureInfo) (hMem : f ∈ failures) (hNonInt : f.kind ≠ .interrupted) :
    ∃ best, pickPrimaryFailure failures = some best ∧ best.kind ≠ .interrupted := by
  unfold pickPrimaryFailure
  suffices ∀ (init : Option ReplayFailureInfo),
      ∃ best,
        failures.foldl (init := init) (fun best? cur =>
          match best? with
          | none => some cur
          | some b => if cur.kind.priority > b.kind.priority then some cur else some b) =
          some best ∧
        FailureKind.interrupted.priority < best.kind.priority by
    obtain ⟨best, hEq, hGt⟩ := this none
    refine ⟨best, hEq, ?_⟩
    intro hBad
    rw [hBad] at hGt
    exact Nat.lt_irrefl _ hGt
  induction failures with
  | nil => cases hMem
  | cons x rest ih =>
    intro init
    simp only [List.foldl_cons]
    cases hMem with
    | head =>
      have hfGt := priority_gt_interrupted f.kind hNonInt
      cases init with
      | none =>
        obtain ⟨out, hOut, hLe⟩ := foldl_pickPrimary_preserves rest (some f) f rfl
        exact ⟨out, hOut, Nat.lt_of_lt_of_le hfGt hLe⟩
      | some b =>
        by_cases hgt : f.kind.priority > b.kind.priority
        · simp only [hgt, ↓reduceIte]
          obtain ⟨out, hOut, hLe⟩ := foldl_pickPrimary_preserves rest (some f) f rfl
          exact ⟨out, hOut, Nat.lt_of_lt_of_le hfGt hLe⟩
        · simp only [hgt, ↓reduceIte]
          have hbGt : FailureKind.interrupted.priority < b.kind.priority :=
            Nat.lt_of_lt_of_le hfGt (Nat.le_of_not_lt hgt)
          obtain ⟨out, hOut, hLe⟩ := foldl_pickPrimary_preserves rest (some b) b rfl
          exact ⟨out, hOut, Nat.lt_of_lt_of_le hbGt hLe⟩
    | tail _ hTail =>
      exact ih hTail _

private theorem selfCheck_replayPreflight :
    (parseConfig ["--module", "AcornVerif.Kernel"]).isOk = true ∧
    (parseConfig ["--top", "3", "--slow-ms", "500", "--module", "AcornVerif.Kernel",
      "--olean", "/tmp/a.olean"]).isOk = true ∧
    (parseConfig ["--art", "Acorn.State", "/tmp/s.olean",
      "--module", "AcornVerif.Kernel"]).isOk = true ∧
    (parseConfig []).isOk = false ∧
    (parseConfig ["--olean", "/tmp/a.olean"]).isOk = false ∧
    (parseConfig ["--module", "A", "--module", "A"]).isOk = false ∧
    (parseConfig ["--module", "A..B"]).isOk = false ∧
    (parseConfig ["--top", "abc", "--module", "A"]).isOk = false ∧
    (parseConfig ["--slow-ms", "-1", "--module", "A"]).isOk = false ∧
    ((pickPrimaryFailure [
      { kind := .interrupted, declName := `A.b, detail := "cancelled" },
      { kind := .deterministicTimeout, declName := `A.a, detail := "timeout" }
    ]).map fun f => (f.kind, AcornModuleInventory.nameEq f.declName `A.a, f.detail)) =
      some (.deterministicTimeout, true, "timeout") ∧
    ((takeReportedDeclsAux 2 500 0 [
      { name := `A.slow, ms := 1200 },
      { name := `A.mid, ms := 600 },
      { name := `A.med2, ms := 500 },
      { name := `A.fast, ms := 10 }
    ]).map (·.ms)) = [1200, 600, 500] ∧
    ((takeReportedDeclsAux 2 1000 0 [
      { name := `A.slow, ms := 1200 },
      { name := `A.mid, ms := 600 },
      { name := `A.fast, ms := 10 }
    ]).map (·.ms)) = [1200, 600] ∧
    FailureKind.deterministicTimeout.isBoundedLimit = true ∧
    FailureKind.deepRecursion.isBoundedLimit = true ∧
    FailureKind.interrupted.isBoundedLimit = false ∧
    sanitizeSingleLine "a\nb\tc\r\n" = "a b c" := by
  decide

end AcornReplayPreflight
