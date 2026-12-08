module

public import Lean
import AcornDocument
import AcornContracts.Digits
import Acorn.Host.Telemetry.CoreTelemetry
import AcornTools.Artifacts
import AcornTools.ModuleInventory
import AcornTools.Ownership
import AcornTools.TrackedFiles

public section

namespace AcornDocument
open Lean

private def proseTokens : List String := [
  "assumed",
  "unproven",
  "UNKNOWN",
  "OPEN",
  "no",
  "NaN",
  "paused",
  "COMPACT",
  "LICENSE"]

private def leanLiterals : List String := [
  "true",
  "false"]

private def keywords : List String := [
  "crate",
  "self",
  "Self",
  "super",
  "pub",
  "use",
  "as",
  "const",
  "let",
  "unsafe",
  "theorem",
  "axiom",
  "forbid",
  "fn",
  "mod",
  "struct",
  "enum",
  "type",
  "static",
  "trait",
  "impl",
  "match",
  "macro_rules",
  "include",
  "include_str",
  "include_bytes",
  "concat_idents",
  "path",
  "extern",
  "std",
  "core",
  "alloc",
  "def",
  "abbrev",
  "opaque",
  "inductive",
  "structure",
  "class",
  "instance",
  "where",
  "extends",
  "deriving",
  "private",
  "protected",
  "noncomputable",
  "partial",
  "partial_fixpoint",
  "termination_by",
  "decreasing_by",
  "namespace",
  "section",
  "open",
  "import",
  "expose",
  "meta",
  "module",
  "prelude"]

private def standardMacros : List String := [
  "assert",
  "assert_eq",
  "assert_ne",
  "cfg",
  "column",
  "compile_error",
  "concat",
  "dbg",
  "debug_assert",
  "debug_assert_eq",
  "debug_assert_ne",
  "env",
  "eprint",
  "eprintln",
  "file",
  "format",
  "format_args",
  "line",
  "matches",
  "module_path",
  "option_env",
  "panic",
  "print",
  "println",
  "stringify",
  "todo",
  "unimplemented",
  "unreachable",
  "vec",
  "write",
  "writeln"]

private def fileExtensions : List String := [
  ".md",
  ".rs",
  ".lean",
  ".toml",
  ".json",
  ".txt",
  ".html",
  ".py",
  ".cpp",
  ".ckpt",
  ".log",
  ".yml",
  ".yaml",
  ".lock",
  ".sh",
  ".csv",
  ".ndjson",
  ".olean",
  ".map",
  ".tmp"]

def spans (text : String) : List String := Id.run do
  let mut fenced := false
  let mut result := []
  for line in text.splitOn "\n" do
    if line.trimAscii.toString.startsWith "```" then fenced := !fenced
    else if !fenced then
      let mut inside := false
      for part in line.splitOn "`" do
        if inside && !part.isEmpty then result := part :: result
        inside := !inside
  return result.reverse

private def pathPrefixes : List String := ["src/", "scripts/", "viewer/src/", "viewer/static/",
  "lean/", "packages/", "site/", "gates/", "studies/", "evidence/"]

private def braceExpand (path : String) : Except String (List String) := do
  match path.splitOn "{" with
  | [single] =>
    if single.contains '}' then throw "unbalanced path brace"
    return [single]
  | [head, rest] =>
    let [choices, tail] := rest.splitOn "}" | throw "unbalanced path brace"
    unless !head.contains '}' && !tail.contains '}' do throw "extra path brace"
    return (choices.splitOn ",").map (fun c => head ++ c.trimAscii.toString ++ tail)
  | _ => throw "more than one path brace group"

private structure TrackedIndex where
  files : Std.HashSet String
  dirs : Std.HashSet String

private def trackedIndex (tracked : Array String) : TrackedIndex := Id.run do
  let mut files : Std.HashSet String := {}
  let mut dirs : Std.HashSet String := {}
  for path in tracked do
    files := files.insert path
    let parts := path.splitOn "/"
    let mut cur := ""
    for part in parts.dropLast do
      cur := if cur.isEmpty then part else cur ++ "/" ++ part
      dirs := dirs.insert cur
  return { files, dirs }

private def allowedBuildDir (path : String) : Bool :=
  ["lean/.lake", "lean/.lake/packages"].contains path

private def pathClaim (repoRoot : System.FilePath) (tracked : TrackedIndex) (span : String) :
    IO Unit := do
  let (path, revision, lines) ← match span.splitOn "@" with
    | [plain] => match plain.splitOn ":" with
      | [path] => pure (path, none, none)
      | [path, range] => do
        let bounds := range.splitOn "-"
        let (first, last) ← match bounds with
          | [single] => pure (single, single)
          | [first, last] => pure (first, last)
          | _ => throw (IO.userError "invalid line range")
        let some first := Acorn.Digits.read first | throw (IO.userError "invalid first line")
        let some last := Acorn.Digits.read last | throw (IO.userError "invalid last line")
        unless 0 < first && first ≤ last do throw (IO.userError "invalid line interval")
        pure (path, none, some last)
      | _ => throw (IO.userError "invalid path anchor")
    | [path, revision] => do
      unless !revision.isEmpty && revision.toList.all
          (fun c => c.isAlphanum || "_-./".contains c) do throw (IO.userError "invalid revision")
      pure (path, some revision, none)
    | _ => throw (IO.userError "ambiguous path revision")
  unless path.toList.all (fun c => c.isAlphanum || "_./-*{},".contains c) do
    throw (IO.userError "unreadable path claim")
  for path in ← IO.ofExcept (braceExpand path) do
    if revision.isSome then
      throw (IO.userError "archived path references are not part of the maintained source")
    else if path.contains '*' then
      unless lines.isNone do throw (IO.userError "line anchor on directory wildcard")
      let dir := String.intercalate "/" (((path.splitOn "*").headD "").splitOn "/").dropLast
      unless tracked.dirs.contains dir || allowedBuildDir dir do
        throw (IO.userError s!"path is not tracked: {dir}")
      AcornTrackedFiles.ensureRegularDir repoRoot dir
    else
      let hasTrailingSlash := path.endsWith "/"
      let normalized := if hasTrailingSlash then (path.dropEndWhile (· == '/')).toString else path
      discard (AcornTrackedFiles.checkComponents normalized)
      if hasTrailingSlash then
        unless lines.isNone do throw (IO.userError "line anchor on directory")
        unless tracked.dirs.contains normalized || allowedBuildDir normalized do
          throw (IO.userError s!"directory is not tracked: {normalized}")
        AcornTrackedFiles.ensureRegularDir repoRoot normalized
      else if let some count := lines then
        unless tracked.files.contains normalized do
          throw (IO.userError s!"file is not tracked: {normalized}")
        AcornTrackedFiles.ensureRegular repoRoot normalized
        unless count ≤ ((← IO.FS.readFile (repoRoot / normalized)).splitOn "\n").length do
          throw (IO.userError "line anchor exceeds file")
      else if tracked.files.contains normalized then
        AcornTrackedFiles.ensureRegular repoRoot normalized
      else if tracked.dirs.contains normalized || allowedBuildDir normalized then
        AcornTrackedFiles.ensureRegularDir repoRoot normalized
      else
        throw (IO.userError s!"path is not tracked: {normalized}")

private def symbol (span : String) : Option String := do
  guard (span.toList.all (fun c => c.toNat < 128))
  guard (!span.toList.any Char.isWhitespace && !span.contains '/' && !span.contains '-')
  guard (span.toList.head?.any (fun c => c.isAlpha || c == '_'))
  guard (!fileExtensions.any (fun ext => span.endsWith ext))
  guard (!(span.replace "::" "").contains ':')
  guard (!span.toList.all (fun c => c.isDigit || ('a' ≤ c && c ≤ 'f')))
  let mut depth := 0
  let mut chars := []
  for c in span.toList do
    if c == '<' then depth := depth + 1
    else if c == '>' then depth := depth - 1
    else if depth == 0 then chars := c :: chars
  let name := String.ofList chars.reverse
  let name := ((name.splitOn "(").headD name).replace "::" "."
  let name := (name.dropEndWhile (fun c => c == '!')).toString
  guard (name.length > 1 && name.toList.all (fun c => c.isAlphanum || "_.*".contains c))
  guard (!(name.splitOn ".").any (fun part => part.toList.head?.any Char.isDigit))
  return name

private def libraryRoots : List String := ["Init", "Std", "Lean"]

private def openLibraryRoots : List String := ["Std", "Lean"]

private def isLeanLibraryModule (owner : Name) : Bool :=
  #[`Init, `Std, `Lean].any (·.isPrefixOf owner)

private def isLeanInitModule (owner : Name) : Bool :=
  (`Init).isPrefixOf owner

private def isLowerIdent (s : String) : Bool :=
  match s.toList with
  | c :: _ => 'a' ≤ c && c ≤ 'z'
  | [] => false

private def isUpperIdent (s : String) : Bool :=
  match s.toList with
  | c :: _ => 'A' ≤ c && c ≤ 'Z'
  | [] => false

private def pushNameComponents : Name → Array String → Array String
  | .anonymous, acc => acc
  | .str parent part, acc => (pushNameComponents parent acc).push part
  | .num parent n, acc => (pushNameComponents parent acc).push (toString n)

private def insertQualifiedParts (names : Std.HashSet String) (name : Name) :
    Std.HashSet String := Id.run do
  let parts := pushNameComponents name #[]
  let mut names := names
  for start in [:parts.size] do
    if let some head := parts[start]? then
      let mut current := head
      names := names.insert current
      for stop in [start + 1 : parts.size] do
        if let some part := parts[stop]? then
          current := current ++ "." ++ part
          names := names.insert current
  return names

private def insertRootPrefixes (names : Std.HashSet String) (name : Name) :
    Std.HashSet String := Id.run do
  let parts := pushNameComponents name #[]
  let mut names := names
  let mut current := ""
  for part in parts do
    current := if current.isEmpty then part else current ++ "." ++ part
    names := names.insert current
  return names

private def insertLibraryConstant (library : Std.HashSet String) (name : Name) :
    Std.HashSet String :=
  let parts := pushNameComponents name #[]
  match parts.toList with
  | [] => library
  | [single] => library.insert ("_root_." ++ single)
  | _ => library.insert (String.intercalate "." parts.toList)

private def insertLibraryShorthand (shorthand : Std.HashSet String) (parts : List String) :
    Std.HashSet String :=
  match parts with
  | root :: head :: next :: rest =>
    if openLibraryRoots.contains root then
      shorthand.insert (String.intercalate "." (head :: next :: rest))
    else
      shorthand
  | _ => shorthand

private def insertQualifiedField (fields : Std.HashSet String) (ownerStruct fieldName : Name) :
    Std.HashSet String := Id.run do
  let structParts := pushNameComponents ownerStruct #[]
  let fieldParts := pushNameComponents fieldName #[]
  if structParts.isEmpty || fieldParts.isEmpty then
    return fields
  let fieldSuffix := String.intercalate "." fieldParts.toList
  let mut fields := fields
  for start in [:structParts.size] do
    let ownerSuffix :=
      String.intercalate "." (structParts.extract start structParts.size).toList
    fields := fields.insert (ownerSuffix ++ "." ++ fieldSuffix)
  return fields

private def insertLibraryField (fields : Std.HashSet String) (ownerStruct fieldName : Name) :
    Std.HashSet String :=
  let structParts := pushNameComponents ownerStruct #[]
  let fieldParts := pushNameComponents fieldName #[]
  if structParts.isEmpty || fieldParts.isEmpty then
    fields
  else
    let fullStruct := String.intercalate "." structParts.toList
    let fieldSuffix := String.intercalate "." fieldParts.toList
    let qualified := fullStruct ++ "." ++ fieldSuffix
    if structParts.size == 1 then
      (fields.insert qualified).insert ("_root_." ++ qualified)
    else
      fields.insert qualified

private def insertLibraryFieldShorthand (shorthand : Std.HashSet String)
    (ownerStruct fieldName : Name) : Std.HashSet String :=
  let structParts := pushNameComponents ownerStruct #[]
  let fieldParts := pushNameComponents fieldName #[]
  if structParts.size < 2 || fieldParts.isEmpty then
    shorthand
  else
    insertLibraryShorthand shorthand (structParts.toList ++ fieldParts.toList)

private def insertStructureFields (env : Environment) (structName : Name)
    (includePrivate : Bool) (insertField : Name → Std.HashSet String → Std.HashSet String)
    (fields : Std.HashSet String) : Std.HashSet String := Id.run do
  let mut fields := fields
  for fieldName in getStructureFieldsFlattened env structName do
    if !fieldName.isInternalDetail then
      if let some fieldOwner := findField? env structName fieldName then
        if let some fieldInfo := getFieldInfo? env fieldOwner fieldName then
          if includePrivate || !isPrivateName fieldInfo.projFn then
            fields := insertField fieldName fields
  return fields

structure SymbolInventory where
  acorn : Std.HashSet String := {}
  acornFields : Std.HashSet String := {}
  library : Std.HashSet String := {}
  libraryFields : Std.HashSet String := {}
  libraryShorthand : Std.HashSet String := {}
  preludeRootTypes : Std.HashSet String := {}
  preludeOps : Std.HashSet String := {}

private def fullDeclName (scopes : Array (Bool × List String)) (raw : Name) : Name :=
  let rawParts := (pushNameComponents raw #[]).toList
  let fullParts := match rawParts with
    | "_root_" :: rest => rest
    | _ =>
      let nsParts := scopes.foldl (init := []) fun acc (entry : Bool × List String) =>
        if entry.1 then acc ++ entry.2 else acc
      nsParts ++ rawParts
  fullParts.foldl Name.str .anonymous

private def popScopeRev : List (Bool × List String) → List String → List (Bool × List String)
  | [], _ => []
  | rest, [] => rest
  | top :: rest, rem =>
    if top.2.isEmpty then popScopeRev rest rem
    else if top.2.isSuffixOf rem then
      popScopeRev rest (rem.take (rem.length - top.2.length))
    else rest

private def popScope (scopes : Array (Bool × List String)) (target : Name) :
    Array (Bool × List String) :=
  if target.isAnonymous then
    scopes.pop
  else
    let want := (pushNameComponents target #[]).toList
    (popScopeRev scopes.toList.reverse want).reverse.toArray

private partial def collectInductiveCtors (indName : Name) (stx : Syntax)
    (acorn : Std.HashSet String) : Std.HashSet String :=
  match stx with
  | .node _ kind args =>
    if kind == ``Parser.Command.ctor then
      match args.toList[3]? with
      | some (Syntax.ident _ _ ctorId _) => insertQualifiedParts acorn (indName ++ ctorId)
      | _ => acorn
    else
      args.foldl (fun acc child => collectInductiveCtors indName child acc) acorn
  | _ => acorn

private partial def collectStructMembers (structName : Name) (stx : Syntax)
    (acc : Std.HashSet String × Std.HashSet String) :
    Std.HashSet String × Std.HashSet String :=
  match stx with
  | .node _ kind args =>
    if kind == ``Parser.Command.structCtor then
      match args.toList[1]? with
      | some (Syntax.ident _ _ ctorId _) =>
        (insertQualifiedParts acc.1 (structName ++ ctorId), acc.2)
      | _ => acc
    else if kind == ``Parser.Command.structSimpleBinder then
      match args.toList[1]? with
      | some (Syntax.ident _ _ fieldId _) =>
        (insertQualifiedParts acc.1 (structName ++ fieldId),
          insertQualifiedField acc.2 structName fieldId)
      | _ => acc
    else if kind == ``Parser.Command.structExplicitBinder ||
        kind == ``Parser.Command.structImplicitBinder then
      match args.toList[2]? with
      | some (Syntax.node _ _ idents) =>
        idents.foldl (init := acc) fun cur identStx =>
          match identStx with
          | Syntax.ident _ _ fieldId _ =>
            (insertQualifiedParts cur.1 (structName ++ fieldId),
              insertQualifiedField cur.2 structName fieldId)
          | _ => cur
      | _ => acc
    else
      args.foldl (fun cur child => collectStructMembers structName child cur) acc
  | _ => acc

private partial def findDeclId? : Syntax → Option Name
  | .node _ kind args =>
    if kind == ``Parser.Command.declId then
      match args.toList[0]? with
      | some (Syntax.ident _ _ id _) => some id
      | _ => none
    else
      args.findSome? findDeclId?
  | _ => none

private partial def collectDeclSyntax (cmd : Syntax)
    (acc : Array (Bool × List String) × Std.HashSet String × Std.HashSet String) :
    Array (Bool × List String) × Std.HashSet String × Std.HashSet String :=
  let (curScopes, acorn, acornFields) := acc
  let kind := cmd.getKind
  let args := cmd.getArgs.toList
  if kind == ``Parser.Command.namespace then
    let nsId := match args[1]? with | some (Syntax.ident _ _ id _) => id | _ => .anonymous
    let parts := (pushNameComponents nsId #[]).toList
    (curScopes.push (true, parts), acorn, acornFields)
  else if kind == ``Parser.Command.section then
    let secId := match args[2]? with
      | some (Syntax.node _ _ sub) =>
        match sub.toList[0]? with | some (Syntax.ident _ _ id _) => id | _ => .anonymous
      | _ => .anonymous
    let parts := if secId.isAnonymous then [] else (pushNameComponents secId #[]).toList
    (curScopes.push (false, parts), acorn, acornFields)
  else if kind == ``Parser.Command.end then
    let endId := match args[1]? with
      | some (Syntax.node _ _ sub) =>
        match sub.toList[0]? with | some (Syntax.ident _ _ id _) => id | _ => .anonymous
      | _ => .anonymous
    (popScope curScopes endId, acorn, acornFields)
  else if kind == ``Parser.Command.in then
    match args[2]? with
    | some inner => collectDeclSyntax inner (curScopes, acorn, acornFields)
    | none => (curScopes, acorn, acornFields)
  else if kind == ``Parser.Command.mutual then
    match args[1]? with
    | some (Syntax.node _ _ decls) =>
      decls.foldl (fun st d => collectDeclSyntax d st) (curScopes, acorn, acornFields)
    | _ => (curScopes, acorn, acornFields)
  else if kind == ``Parser.Command.declaration then
    match args[1]? with
    | none => (curScopes, acorn, acornFields)
    | some body =>
      match findDeclId? body with
      | none => (curScopes, acorn, acornFields)
      | some rawId =>
        let full := fullDeclName curScopes rawId
        let acorn := insertQualifiedParts acorn full
        let bodyKind := body.getKind
        if bodyKind == ``Parser.Command.inductive ||
            bodyKind == ``Parser.Command.classInductive then
          (curScopes, collectInductiveCtors full body acorn, acornFields)
        else if bodyKind == ``Parser.Command.structure then
          let acorn := insertQualifiedParts acorn (full.str "mk")
          let (acorn, acornFields) := collectStructMembers full body (acorn, acornFields)
          (curScopes, acorn, acornFields)
        else
          (curScopes, acorn, acornFields)
  else
    (curScopes, acorn, acornFields)

private def collectDeferredSourceSymbols (parserEnv : Environment)
    (packageRoot : System.FilePath) (owner : Name)
    (acorn acornFields : Std.HashSet String) :
    IO (Std.HashSet String × Std.HashSet String) := do
  let rel : System.FilePath := owner.toString.replace "." "/" ++ ".lean"
  let path := packageRoot / rel
  let source ← IO.FS.readFile path
  let context := Parser.mkInputContext source path.toString
  let (_, initial, initialMessages) ← Parser.parseHeader context
  if initialMessages.hasErrors then
    throw (IO.userError s!"document symbols: deferred host-app header parse failed for {owner}")
  let mut state := initial
  let mut messages := initialMessages
  let mut scopes : Array (Bool × List String) := #[]
  let mut acorn := acorn
  let mut acornFields := acornFields
  repeat
    let (cmd, next, log) :=
      Parser.parseCommand context { env := parserEnv, options := {} } state messages
    if log.hasErrors then
      throw (IO.userError s!"document symbols: deferred host-app parse failed for {owner}")
    let (nextScopes, nextAcorn, nextFields) := collectDeclSyntax cmd (scopes, acorn, acornFields)
    scopes := nextScopes
    acorn := nextAcorn
    acornFields := nextFields
    if cmd.isOfKind ``Parser.Command.eoi then break
    unless state.pos < next.pos do
      throw (IO.userError s!"document symbols: parser made no progress for {owner}")
    state := next
    messages := log
  return (acorn, acornFields)

private def sampleTelemetryContext : Acorn.Host.Viewer.TelemetryContext :=
  let hex64 : Acorn.Host.Viewer.HexText 64 := ⟨String.ofList (List.replicate 64 '0'), by decide⟩
  let hex16 : Acorn.Host.Viewer.HexText 16 := ⟨String.ofList (List.replicate 16 '0'), by decide⟩
  { build := ⟨hex64, hex64, hex16⟩
    identity := ⟨0, 0, 0⟩
    origin := .fresh
    timestampMs := 0
    updateUs := 0
    environmentUs := 0
    processUptimeMs := 0
    processStartedMs := 0
    coreRssBytes := none
    checkpointBytes := none
    checkpointWriteUs := none
    checkpointFailures := 0
    telemetryRefusals := 0
    goalCount := 0
    attemptCap := 0
    stepCap := 0
    cycleCap := 0
    curriculumNames := #v[]
    goalProgress := .empty 0 0 }

private def coreContextKeys : List String :=
  (Acorn.Host.Viewer.contextTelemetry sampleTelemetryContext).map (·.name)

private def mergeStringSet (dst src : Std.HashSet String) : Std.HashSet String :=
  src.fold (init := dst) fun acc s => acc.insert s

private def mergeNameHashSet (dst src : Std.HashSet Name) : Std.HashSet Name :=
  src.fold (init := dst) fun acc n => acc.insert n

private def mergeInitOpCandidates (dst src : Std.HashMap String (Option Name)) :
    Std.HashMap String (Option Name) :=
  src.fold (init := dst) fun acc leaf cand =>
    match acc.get? leaf, cand with
    | none, _ => acc.insert leaf cand
    | some none, _ => acc
    | some (some prev), some next =>
      if prev == next then acc else acc.insert leaf none
    | some (some _), none => acc.insert leaf none

private def foldExprUsedConsts (e : Expr) (acc : Std.HashSet Name) : Std.HashSet Name :=
  Expr.foldConsts e acc fun c s => s.insert c

def symbolsFrom (env : Environment) (selection : Array Name)
    (extraTokens : List String := []) (allowDeferredHostApps : Bool := false)
    (packageRoot : System.FilePath := "lean") : IO SymbolInventory := do
  let exeSet : NameSet := AcornOwnership.executables.foldl (fun acc e => acc.insert e.2) {}
  let owners := selection.filter (!exeSet.contains ·)
  let mut compiledOwners : Array (Name × Nat) := #[]
  let mut deferredOwners : Array Name := #[]
  for owner in owners do
    if let some modIdx := env.getModuleIdx? owner then
      compiledOwners := compiledOwners.push (owner, modIdx.toNat)
    else if allowDeferredHostApps && AcornModuleInventory.isDeferredHostAppModule owner then
      deferredOwners := deferredOwners.push owner
    else
      throw (IO.userError s!"document symbols: missing compiled owner {owner}")
  let selectionSet : NameSet := selection.foldl (fun acc m => acc.insert m) {}
  let mut acorn : Std.HashSet String := {}
  let mut acornFields : Std.HashSet String := {}
  let mut library : Std.HashSet String := {}
  let mut libraryFields : Std.HashSet String := {}
  let mut libraryShorthand : Std.HashSet String := {}
  let mut preludeRootTypes : Std.HashSet String := {}
  let mut preludeOps : Std.HashSet String := {}
  for (command, owner) in AcornOwnership.executables do
    if selectionSet.contains owner then acorn := acorn.insert command
  for owner in selection do
    let parts := owner.toString.splitOn "."
    for start in [:parts.length] do
      acorn := acorn.insert (String.intercalate "." (parts.drop start))
  let mut libModIdxs : Array (Nat × Bool) := #[]
  for h : idx in [:env.header.modules.size] do
    let mod := env.header.modules[idx].module
    if isLeanLibraryModule mod then
      library := insertRootPrefixes library mod
      libModIdxs := libModIdxs.push (idx, isLeanInitModule mod)
  for token in coreContextKeys ++ extraTokens do
    acorn := acorn.insert token
  acorn := acorn.insert "main"
  let selected : NameSet := compiledOwners.foldl (fun set (owner, _) => set.insert owner) {}
  let defTasks ← deferredOwners.mapM fun owner =>
    IO.asTask (prio := .dedicated)
      (collectDeferredSourceSymbols env packageRoot owner {} {})
  let p1Workers := min 8 (max 1 compiledOwners.size)
  let mut p1Tasks :
      Array (Task (Std.HashSet String × Std.HashSet String × Std.HashSet Name)) := #[]
  for w in [:p1Workers] do
    p1Tasks := p1Tasks.push <| Task.spawn fun _ => Id.run do
      let mut locAcorn : Std.HashSet String := {}
      let mut locFields : Std.HashSet String := {}
      let mut locUsed : Std.HashSet Name := {}
      let mut i := w
      while i < compiledOwners.size do
        if h : i < compiledOwners.size then
          let (_, modIdx) := compiledOwners[i]
          if let some mdata := env.header.moduleData[modIdx]? then
            for name in mdata.constNames do
              if env.getModuleIdxFor? name == some modIdx then
                if let some info := env.find? name then
                  let userName := (privateToUserName? name).getD name
                  locAcorn := insertQualifiedParts locAcorn userName
                  if isStructure env name then
                    locFields := insertStructureFields env name true
                      (fun fieldName acc => insertQualifiedField acc userName fieldName) locFields
                  locUsed := foldExprUsedConsts info.type locUsed
                  if let some value := info.value? then
                    locUsed := foldExprUsedConsts value locUsed
        i := i + p1Workers
      return (locAcorn, locFields, locUsed)
  let mut usedByAcorn : Std.HashSet Name := {}
  for task in p1Tasks do
    let (locAcorn, locFields, locUsed) := task.get
    acorn := mergeStringSet acorn locAcorn
    acornFields := mergeStringSet acornFields locFields
    usedByAcorn := mergeNameHashSet usedByAcorn locUsed
  let mut defErr? : Option IO.Error := none
  for task in defTasks do
    match task.get with
    | .ok (locAcorn, locFields) =>
      acorn := mergeStringSet acorn locAcorn
      acornFields := mergeStringSet acornFields locFields
    | .error err => if defErr?.isNone then defErr? := some err
  if let some err := defErr? then throw err
  let libFiltered := libModIdxs.filter fun (idx, _) =>
    !selected.contains env.header.modules[idx]!.module
  let p2Workers := min 8 (max 1 libFiltered.size)
  let mut p2Tasks :
      Array (Task (Std.HashSet String × Std.HashSet String × Std.HashSet String ×
        Std.HashSet String × Std.HashMap String (Option Name))) := #[]
  for w in [:p2Workers] do
    p2Tasks := p2Tasks.push <| Task.spawn fun _ => Id.run do
      let mut locLib : Std.HashSet String := {}
      let mut locLibFields : Std.HashSet String := {}
      let mut locShort : Std.HashSet String := {}
      let mut locPreludeTypes : Std.HashSet String := {}
      let mut locInitOps : Std.HashMap String (Option Name) := {}
      let mut i := w
      while i < libFiltered.size do
        if h : i < libFiltered.size then
          let (modIdx, isInitMod) := libFiltered[i]
          if let some mdata := env.header.moduleData[modIdx]? then
            for name in mdata.constNames do
              if !isPrivateName name && !name.isInternalDetail &&
                  env.getModuleIdxFor? name == some modIdx &&
                  !isNoConfusion env name then
                locLib := insertLibraryConstant locLib name
                let isStruct := isStructure env name
                if isStruct then
                  locLibFields := insertStructureFields env name false
                    (fun fieldName acc => insertLibraryField acc name fieldName) locLibFields
                let isUsed := usedByAcorn.contains name
                if isUsed then
                  locShort := insertLibraryShorthand locShort
                    (pushNameComponents name #[]).toList
                  if isStruct then
                    locShort := insertStructureFields env name false
                      (fun fieldName acc => insertLibraryFieldShorthand acc name fieldName)
                      locShort
                if isInitMod then
                  let parts := pushNameComponents name #[]
                  if parts.size == 1 then
                    if let some leaf := parts[0]? then
                      if isUpperIdent leaf && isUsed then
                        locPreludeTypes := locPreludeTypes.insert leaf
                  if parts.size == 1 || parts.size == 2 then
                    if let some leaf := parts.back? then
                      if isLowerIdent leaf then
                        locInitOps := match locInitOps.get? leaf with
                          | none => locInitOps.insert leaf (some name)
                          | some _ => locInitOps.insert leaf none
        i := i + p2Workers
      return (locLib, locLibFields, locShort, locPreludeTypes, locInitOps)
  let mut initOpCandidates : Std.HashMap String (Option Name) := {}
  for task in p2Tasks do
    let (locLib, locLibFields, locShort, locPreludeTypes, locInitOps) := task.get
    library := mergeStringSet library locLib
    libraryFields := mergeStringSet libraryFields locLibFields
    libraryShorthand := mergeStringSet libraryShorthand locShort
    preludeRootTypes := mergeStringSet preludeRootTypes locPreludeTypes
    initOpCandidates := mergeInitOpCandidates initOpCandidates locInitOps
  for (leaf, candidate) in initOpCandidates do
    if let some name := candidate then
      if usedByAcorn.contains name then
        preludeOps := preludeOps.insert leaf
  return {
    acorn, acornFields, library, libraryFields, libraryShorthand,
    preludeRootTypes, preludeOps
  }

private def manifestLibSearchPathStr (spec : AcornArtifacts.LockedPackageSpec) : String :=
  match spec.source with
  | .git _ => s!"lean/.lake/packages/{spec.dirName}/.lake/build/lib/lean"
  | .localPath _ => s!"packages/{spec.dirName}/.lake/build/lib/lean"

unsafe def symbols (selection : Array Name) (extraTokens : List String := [])
    (allowDeferredHostApps : Bool := false) : IO SymbolInventory := do
  let package : System.FilePath := "lean"
  AcornTrackedFiles.ensureTrackedRegular "." "" "scripts/lean.sh"
  let setup ← IO.Process.output {
    cmd := "./scripts/lean.sh", args := #["env", "lean", "--print-prefix"] }
  unless setup.exitCode == 0 do throw (IO.userError setup.stderr)
  let sysroot : System.FilePath := setup.stdout.trimAscii.toString
  AcornTrackedFiles.ensureTrackedRegular "." "" "lean/lake-manifest.json"
  if (← AcornArtifacts.symlinkMetadata? (package / ".lake/package-overrides.json")).isSome then
    throw (IO.userError "unbound lean/.lake/package-overrides.json; remove the ambient override")
  let lock ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile (package / "lake-manifest.json")))
  let version ← IO.ofExcept (lock.getObjValAs? String "version")
  let rawPkgName ← IO.ofExcept (lock.getObjValAs? String "name")
  let packagesDir ← IO.ofExcept (lock.getObjValAs? String "packagesDir")
  let lakeDir ← IO.ofExcept (lock.getObjValAs? String "lakeDir")
  let dependencies ← IO.ofExcept (lock.getObjValAs? (Array Lean.Json) "packages")
  let mut rawEntries : List AcornArtifacts.RawManifestEntry := []
  for dependency in dependencies do
    let parsed ← IO.ofExcept (AcornArtifacts.parseRawManifestEntry dependency)
    rawEntries := parsed :: rawEntries
  let specs ← IO.ofExcept
    (AcornArtifacts.validateManifestLayout version rawPkgName packagesDir lakeDir rawEntries.reverse)
  let mut paths := [package / ".lake/build/lib/lean"]
  for spec in specs do
    match spec.source with
    | .git _ => pure ()
    | .localPath _ =>
      let pkgRel := s!"packages/{spec.dirName}"
      AcornTrackedFiles.ensureRegularDir "." pkgRel
      if (← AcornArtifacts.symlinkMetadata? (System.FilePath.mk pkgRel / ".lake/package-overrides.json")).isSome then
        throw (IO.userError
          s!"unbound {pkgRel}/.lake/package-overrides.json; remove the ambient override")
    paths := paths ++ [System.FilePath.mk (manifestLibSearchPathStr spec)]
  searchPathRef.set (paths ++ [← getLibDir sysroot])
  enableInitializersExecution
  let owners := selection.filter fun owner =>
    !AcornOwnership.executables.any (fun entry => entry.2 == owner) &&
      (!allowDeferredHostApps || !AcornModuleInventory.isDeferredHostAppModule owner)
  let env ← importModules (owners.map fun owner => { module := owner, importAll := true }) {}
    (leakEnv := true) (loadExts := true)
  symbolsFrom env selection extraTokens allowDeferredHostApps package

private def resolves (inventory : SymbolInventory) (name : String) : Bool :=
  let name := name.replace "::" "."
  if name.endsWith "_*" then
    inventory.acorn.toArray.any (fun candidate =>
      candidate.startsWith (name.dropEnd 1).toString)
  else if name.contains '.' then
    external name ||
      inventory.acorn.contains name ||
      inventory.acornFields.contains name ||
      inventory.library.contains name ||
      inventory.libraryFields.contains name ||
      inventory.libraryShorthand.contains name
  else
    external name || leanLiterals.contains name ||
      (proseTokens ++ keywords ++ standardMacros).contains name ||
      inventory.acorn.contains name ||
      inventory.preludeRootTypes.contains name ||
      inventory.preludeOps.contains name ||
      (libraryRoots.contains name && inventory.library.contains name)

private def splitChar (sep : Char) (chars : List Char) : List (List Char) :=
  let rec go : List Char → List Char → List (List Char) → List (List Char)
    | [], cur, acc => (cur.reverse :: acc).reverse
    | c :: rest, cur, acc =>
      if c == sep then go rest [] (cur.reverse :: acc)
      else go rest (c :: cur) acc
  go chars [] []

private def trimSpaceChars (chars : List Char) : List Char :=
  ((chars.dropWhile (· == ' ')).reverse.dropWhile (fun c => c == ' ' || c == '\r')).reverse

private def isArchiveIdentStart (c : Char) : Bool :=
  ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z') || c == '_'

private def isArchiveIdentChar (c : Char) : Bool :=
  isArchiveIdentStart c || ('0' ≤ c && c ≤ '9') || c == '\'' || c == '.'

private def takeArchiveIdent (chars : List Char) : Option (List Char × List Char) :=
  let rest := chars.dropWhile (· == ' ')
  match rest with
  | c :: _ =>
    if isArchiveIdentStart c then
      let ident := rest.takeWhile isArchiveIdentChar
      let tail := rest.dropWhile isArchiveIdentChar
      some (ident, tail)
    else none
  | [] => none

private def stripArchivePrefixAux : Nat → List Char → List Char
  | 0, chars => chars.dropWhile (· == ' ')
  | fuel + 1, chars =>
    let cur := chars.dropWhile (· == ' ')
    if "@[".toList.isPrefixOf cur then
      match cur.dropWhile (· != ']') with
      | ']' :: rest => stripArchivePrefixAux fuel rest
      | _ => cur
    else
      let mods : List (List Char) :=
        ["public ".toList, "private ".toList, "protected ".toList,
          "noncomputable ".toList, "scoped ".toList, "local ".toList]
      match mods.find? (fun m => m.isPrefixOf cur) with
      | some m => stripArchivePrefixAux fuel (cur.drop m.length)
      | none => cur

private def stripArchivePrefix (chars : List Char) : List Char :=
  stripArchivePrefixAux 8 chars

private def appendDottedParts (base : List String) (ident : List Char) : List String :=
  base ++ (splitChar '.' ident).filterMap fun seg =>
    if seg.isEmpty then none else some (String.ofList seg)

private def namespacePartsOfFrames (frames : List (Bool × List String)) : List String :=
  frames.reverse.foldl (fun acc (isNs, segs) => if isNs then acc ++ segs else acc) []

private def archiveSourceDeclsLines (lines : List (List Char)) :
    List (List String × Option String) := Id.run do
  let mut decls : List (List String × Option String) := []
  let mut frames : List (Bool × List String) := []
  let mut activeStruct : Option (List String) := none
  let mut activeInductive : Option (List String) := none
  for chars in lines do
    let trimmed := trimSpaceChars chars
    if trimmed.isEmpty then continue
    if chars.head? == some ' ' then
      let indent := (chars.takeWhile (· == ' ')).length
      let rest := chars.drop indent
      if let some structParts := activeStruct then
        if indent == 2 then
          if let some (fld, after) := takeArchiveIdent rest then
            let afterTrim := after.dropWhile (· == ' ')
            if !fld.contains '.' && afterTrim.head? == some ':' then
              decls := (structParts, some (String.ofList fld)) :: decls
      else if let some indParts := activeInductive then
        if "| ".toList.isPrefixOf rest then
          if let some (ctor, _) := takeArchiveIdent (rest.drop 2) then
            if !ctor.contains '.' then
              decls := (indParts ++ [String.ofList ctor], none) :: decls
    else
      activeStruct := none
      activeInductive := none
      if "namespace ".toList.isPrefixOf chars then
        if let some (ns, _) := takeArchiveIdent (chars.drop 10) then
          let segs := (splitChar '.' ns).filterMap fun s =>
            if s.isEmpty then none else some (String.ofList s)
          frames := (true, segs) :: frames
          decls := (namespacePartsOfFrames frames, none) :: decls
      else if trimmed == "section".toList || "section ".toList.isPrefixOf chars then
        frames := (false, []) :: frames
      else if trimmed == "end".toList || "end ".toList.isPrefixOf chars then
        frames := frames.tailD []
      else
        let body := stripArchivePrefix chars
        let ns := namespacePartsOfFrames frames
        let declKinds : List (List Char × Nat) :=
          [("theorem ".toList, 0), ("lemma ".toList, 0), ("def ".toList, 0),
            ("abbrev ".toList, 0), ("structure ".toList, 1), ("class ".toList, 1),
            ("inductive ".toList, 2)]
        if let some (kw, kind) := declKinds.find? (fun p => p.1.isPrefixOf body) then
          if let some (ident, _) := takeArchiveIdent (body.drop kw.length) then
            let full := appendDottedParts ns ident
            decls := (full, none) :: decls
            if kind == 1 then activeStruct := some full
            else if kind == 2 then activeInductive := some full
  return decls.reverse

private def archiveSourceDecls (source : String) : List (List String × Option String) :=
  archiveSourceDeclsLines (splitChar '\n' source.toList)

private def archiveSourceSymbols (source : String) (acorn acornFields : Std.HashSet String) :
    Std.HashSet String × Std.HashSet String := Id.run do
  let mut acorn := acorn
  let mut acornFields := acornFields
  for (ownerParts, field?) in archiveSourceDecls source do
    let owner := ownerParts.foldl Name.str .anonymous
    match field? with
    | none => acorn := insertQualifiedParts acorn owner
    | some fieldName =>
      acornFields := insertQualifiedField acornFields owner (Name.mkSimple fieldName)
      acorn := insertQualifiedParts acorn (owner.str fieldName)
  return (acorn, acornFields)

private def addArchiveInventory (tracked : Array String) (inventory : SymbolInventory)
    (repoRoot : System.FilePath := ".") :
    IO SymbolInventory := do
  let archivePaths := tracked.filter fun path =>
    path.startsWith "lean/AcornRung1Archive/" && path.endsWith ".lean"
  if archivePaths.isEmpty then return inventory
  let tasks ← archivePaths.mapM fun path =>
    IO.asTask do
      AcornTrackedFiles.ensureRegular repoRoot path
      let mut locAcorn : Std.HashSet String := ({} : Std.HashSet String).insert "AcornRung1Archive"
      let rel := ((path.drop 5).dropEnd 5).toString
      let parts := rel.splitOn "/"
      for start in [:parts.length] do
        locAcorn := locAcorn.insert (String.intercalate "." (parts.drop start))
      let source ← IO.FS.readFile (repoRoot / path)
      return archiveSourceSymbols source locAcorn {}
  let mut acorn := inventory.acorn
  let mut acornFields := inventory.acornFields
  let mut firstErr? : Option IO.Error := none
  for task in tasks do
    match task.get with
    | .ok (locAcorn, locFields) =>
      acorn := mergeStringSet acorn locAcorn
      acornFields := mergeStringSet acornFields locFields
    | .error err => if firstErr?.isNone then firstErr? := some err
  if let some err := firstErr? then throw err
  return { inventory with acorn, acornFields }

private theorem selfCheck_archiveSourceDecls :
    let lines := [
      "namespace A.B",
      "section S",
      "@[inline] def f := 1",
      "end S",
      "structure Box where",
      "  v : Nat",
      "inductive T where",
      "  | c",
      "theorem ok : True",
      "end A.B"].map String.toList
    let decls := archiveSourceDeclsLines lines
    decls.contains (["A", "B", "f"], none) = true ∧
    decls.contains (["A", "B", "Box"], none) = true ∧
    decls.contains (["A", "B", "Box"], some "v") = true ∧
    decls.contains (["A", "B", "T", "c"], none) = true ∧
    decls.contains (["A", "B", "ok"], none) = true ∧
    decls.contains (["A", "B", "no"], none) = false := by
  decide

unsafe def check (documents : Array (String × String)) (selection : Array Name)
    (tracked : Array String) (env? : Option Environment := none)
    (extraTokens : List String := []) (allowDeferredHostApps : Bool := false)
    (skipDocs : List String := []) (repoRoot : System.FilePath := ".") : IO Unit := do
  let index := trackedIndex tracked
  let baseInventory ← match env? with
    | some env => symbolsFrom env selection extraTokens allowDeferredHostApps (repoRoot / "lean")
    | none => symbols selection extraTokens allowDeferredHostApps
  let inventory ← addArchiveInventory tracked baseInventory repoRoot
  let activeDocs := documents.filter fun (path, _) => !skipDocs.contains path
  let docTasks ← activeDocs.mapM fun (path, text) =>
    IO.asTask do
      let mut errs : Array String := #[]
      for span in (spans text).eraseDups do
        try
          if pathPrefixes.any (fun lead => span.startsWith lead) && !pathPrefixes.contains span then
            pathClaim repoRoot index span
          else if span.startsWith "study:" then
            throw (IO.userError "unresolved study citation")
          else if let some name := symbol span then
            unless resolves inventory name do
              throw (IO.userError "unresolved maintained declaration")
        catch error =>
          errs := errs.push s!"{path}: `{span}`: {error}"
      return errs
  let mut failures := 0
  let mut firstTaskErr? : Option IO.Error := none
  for task in docTasks do
    match task.get with
    | .ok errs =>
      for line in errs do
        IO.eprintln line
        failures := failures + 1
    | .error err => if firstTaskErr?.isNone then firstTaskErr? := some err
  if let some err := firstTaskErr? then throw err
  unless failures == 0 do throw (IO.userError s!"{failures} document reference failures")

private theorem selfCheck_manifestLibSearchPath :
    pathPrefixes.contains "packages/" = true ∧
    manifestLibSearchPathStr {
      rawName := "mathlib", dirName := "mathlib",
      source := .git "0123456789abcdef0123456789abcdef01234567",
      configFile := "lakefile.lean", manifestFile := "lake-manifest.json"
    } = "lean/.lake/packages/mathlib/.lake/build/lib/lean" ∧
    manifestLibSearchPathStr {
      rawName := "«acorn-contracts-exec»", dirName := "acorn-contracts-exec",
      source := .localPath "../packages/acorn-contracts-exec",
      configFile := "lakefile.toml", manifestFile := "lake-manifest.json"
    } = "packages/acorn-contracts-exec/.lake/build/lib/lean" ∧
    manifestLibSearchPathStr {
      rawName := "«acorn-contracts-verif»", dirName := "acorn-contracts-verif",
      source := .localPath "../packages/acorn-contracts-verif",
      configFile := "lakefile.toml", manifestFile := "lake-manifest.json"
    } = "packages/acorn-contracts-verif/.lake/build/lib/lean" := by
  decide

end AcornDocument
