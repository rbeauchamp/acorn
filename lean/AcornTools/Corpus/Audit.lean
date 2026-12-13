module

import Acorn.Host.ZeroJs
import AcornTools.Artifacts
import AcornTools.ModuleInventory
import AcornTools.TrackedFiles
public import AcornTools.Corpus.Documents
import AcornTools.Corpus.Hygiene
import AcornTools.Corpus.Pins
import AcornTools.Corpus.Studies

public section

namespace AcornCorpus

private def require (legal : Bool) (message : String) : IO Unit :=
  unless legal do throw (IO.userError message)

private def excluded : List String := [".git", "target", "viewer/target", "gates/target",
  "lean/.lake", "lean/lake-packages", "session"]

private def splitSlashChars : List Char → List Char → List String
  | [], cur => [String.ofList cur.reverse]
  | '/' :: rest, cur => String.ofList cur.reverse :: splitSlashChars rest []
  | c :: rest, cur => splitSlashChars rest (c :: cur)

private def hasPrefixChars (s pfx : String) : Bool :=
  pfx.toList.isPrefixOf s.toList

private def isPackageBuildArtifact (path : String) : Bool :=
  match splitSlashChars path.toList [] with
  | "packages" :: pkg :: ".lake" :: _ =>
    (AcornModuleInventory.localWorkspacePackageByDir? pkg).isSome
  | _ => false

private def isExcludedPrefix (path : String) : Bool :=
  excluded.any (fun prefixPath => path == prefixPath || hasPrefixChars path (prefixPath ++ "/")) ||
    isPackageBuildArtifact path

private def isExcluded (path : String) : Bool :=
  (System.FilePath.mk path).fileName == some ".DS_Store" || isExcludedPrefix path

private def corpusFilesFrom (tracked : Array String) : IO (Array String) := do
  let result := tracked.filter (!isExcluded ·)
  if result.isEmpty then
    throw (IO.userError "tracked corpus is empty")
  return result

private def pythonToken (text : String) : Bool :=
  (text.splitOn " ").any fun word =>
    ["python", "python2", "python3", "pypy", "pypy3"].contains word || word.startsWith "python3."

private def zeroJs (repoRoot : System.FilePath) (path : String) : IO String := do
  let bytes ← IO.FS.readBinFile (repoRoot / path)
  match Acorn.Host.Viewer.Html.admitZeroJsFile path bytes with
  | .ok text => return text
  | .error .forbiddenExtension =>
    throw (IO.userError s!"{path}: JavaScript/TypeScript source is forbidden")
  | .error .nulByte =>
    throw (IO.userError s!"{path}: NUL byte outside admitted UTF-8 text boundary is forbidden")
  | .error .invalidUtf8 =>
    throw (IO.userError s!"{path}: non-UTF-8 encoding outside admitted UTF-8 text boundary is forbidden")
  | .error .scriptTag =>
    throw (IO.userError s!"{path}: script tag is forbidden")

private def language (repoRoot : System.FilePath) (path : String) : IO Unit := do
  let text ← zeroJs repoRoot path
  let ext := ((System.FilePath.mk path).extension.getD "").toLower
  require (!["rs", "py", "pyw", "pyi", "pyc", "pyo", "ipynb", "pyz", "tar", "zip", "gz", "tgz", "xz", "bz2", "7z",
    "rb", "pl", "pm", "lua", "go", "java", "cpp", "cc", "cxx", "h", "hpp", "swift", "jl", "r", "php", "bash", "zsh", "fish"].contains ext)
    s!"{path}: source/archive outside maintained Lean boundary"
  if ext == "c" then
    require (path == "lean/os/checkpoint-sync.c")
      s!"{path}: C source outside reviewed file-sync primitive"
  let first := (text.splitOn "\n").headD ""
  let shell := ext == "sh" || first.startsWith "#!/bin/sh" || first.startsWith "#!/bin/bash"
  let infrastructure := ["scripts/", ".github/", ".cursor/"].any (fun p => path.startsWith p)
  require (!shell || infrastructure) s!"{path}: shell outside infrastructure"
  require (!first.startsWith "#!" || (shell && infrastructure)) s!"{path}: unreviewed interpreter entry"
  if shell || ["yml", "yaml", "toml"].contains ext then
    for line in text.splitOn "\n" do
      unless line.trimAscii.toString.startsWith "#" do
        let tokens := String.ofList (line.toList.map fun c => if c.isAlphanum || c == '_' || c == '.' then c else ' ')
        require (!pythonToken tokens) s!"{path}: Python interpreter in maintained infrastructure"

def prose (path : String) : Bool :=
  (["README.md", "MISSION.md", "AGENTS.md", "CONTRIBUTING.md", "SECURITY.md"].contains path) ||
  (path.startsWith "docs/" && path.endsWith ".md" &&
    !((System.FilePath.mk path).fileName.getD "").startsWith "_")

private def numberAfter (lead : String) (text : String) : List String :=
  (text.splitOn lead).drop 1 |>.filterMap fun part =>
    let digits := (part.takeWhile Char.isDigit).toString
    if digits.isEmpty then none else some (lead ++ digits)

private def visible (text : String) : IO (List String) := do
  let mut comments := false
  let mut plain := []
  let mut rest := text.toList
  for _ in [:rest.length] do
    if rest.isEmpty then break
    if !comments && "<!--".toList.isPrefixOf rest then
      comments := true; rest := rest.drop 4
    else if comments && "-->".toList.isPrefixOf rest then
      comments := false; rest := rest.drop 3
    else
      if !comments then
        if let some c := rest.head? then plain := c :: plain
      rest := rest.drop 1
  require (!comments) "unterminated HTML comment"
  let mut fence : Option (Char × Nat) := none
  let mut lines := []
  for line in (String.ofList plain.reverse).splitOn "\n" do
    let trimmed := (line.dropWhile (· == ' ')).toString
    if line.length - trimmed.length > 3 || trimmed.startsWith "\t" then continue
    let first := trimmed.toList.head?
    let width := (trimmed.toList.takeWhile (fun c => some c == first)).length
    match fence with
    | some (kind, minimum) =>
      if first == some kind && minimum ≤ width && (trimmed.drop width).toString.trimAscii.isEmpty then fence := none
    | none =>
      if (first == some '`' || first == some '~') && width ≥ 3 then
        if let some c := first then fence := some (c, width)
      else lines := trimmed :: lines
  return lines.reverse

private def refutations (lines : List String) (heading : String → Bool) : IO Unit := do
  let mut pending : Option String := none
  let mut found := false
  for line in lines ++ ["# end"] do
    if line.startsWith "#" then
      if let some key := pending then require found s!"{key}: missing Refutation attempt field"
      pending := if heading line then some line else none
      found := false
    else if line.contains "*Refutation attempt.*" then found := true

def priorArtTexts (reviewText design frontier : String) : IO Unit := do
  let review ← visible reviewText
  let entries := review.filterMap fun line =>
    if line.startsWith "### PAR-" then (numberAfter "PAR-" line).head? else none
  let anchors := (numberAfter "[PAR-" design).map (fun s => (s.drop 1).toString)
  require (!entries.isEmpty && entries.all anchors.contains && anchors.all entries.contains)
    "DESIGN prior-art anchors differ from admitted entries"
  let mut active := false
  let mut sections := 0
  let mut keys := []
  for line in review do
    if line == "### Current default qualification" then
      sections := sections + 1; active := true
    else if line.startsWith "#" then active := false
    else if active && line.startsWith "| PAR-" then
      let fields := (line.splitOn "|").drop 1 |>.dropLast |>.map (·.trimAscii.toString)
      require (fields.length == 5 && fields.all (!·.isEmpty)) "incomplete default qualification row"
      let key := fields.headD ""
      require (!keys.contains key) s!"duplicate qualification {key}"
      require (["provisional-reference", "research-only", "qualified", "demoted", "retired"].contains
          (fields[1]?.getD ""))
        s!"{key}: unknown default qualification"
      keys := key :: keys
  require (sections == 1 && keys.all entries.contains && entries.all keys.contains)
    "default qualification inventory differs from admitted prior art"
  refutations review (fun line => line.startsWith "### PAR-" || line.startsWith "### REJ-")
  refutations (← visible frontier)
    (fun line => line.startsWith "## RQ" && (line.drop 5).toString.toList.head?.any Char.isDigit)

def selectionModules : IO (Array Lean.Name) := do
  AcornTrackedFiles.ensureRegularDir "." "lean"
  let cwd ← IO.Process.getCurrentDir
  try
    IO.Process.setCurrentDir "lean"
    let allTracked ← AcornModuleInventory.allTrackedModules
    let rootMods := allTracked.filter (!AcornModuleInventory.isArchiveModule ·)
    let manifest ← AcornArtifacts.admitManifest true (some "acorn")
    let declaredLocalDirs := (manifest.deps.filter (·.isLocalWorkspace)).toList.map (·.dirName)
    if let some pkgsMeta ← AcornArtifacts.symlinkMetadata? "../packages" then
      unless pkgsMeta.type == .dir do
        throw (IO.userError "corpus: non-directory local workspace root ../packages")
      let realRoot ← IO.FS.realPath ".."
      let realPackages ← IO.FS.realPath "../packages"
      unless realPackages == realRoot / "packages" do
        throw (IO.userError "corpus: ../packages resolves outside repository")
      for wp in AcornModuleInventory.localWorkspacePackages do
        let wpDir : System.FilePath := wp.relFromLean
        if let some wpMeta ← AcornArtifacts.symlinkMetadata? wpDir then
          unless wpMeta.type == .dir do
            throw (IO.userError s!"corpus: non-directory local package {wpDir}")
          let realWp ← IO.FS.realPath wpDir
          unless realWp == realPackages / wp.dirName do
            throw (IO.userError s!"corpus: local package {wpDir} resolves outside {realPackages}")
          if (← AcornArtifacts.symlinkMetadata? (wpDir / ".git")).isSome then
            throw (IO.userError s!"corpus: local package {wpDir} must not contain nested .git")
          unless declaredLocalDirs.contains wp.dirName do
            throw (IO.userError
              s!"corpus: local package packages/{wp.dirName} is absent from lake-manifest.json")
    let mut localMods : Array Lean.Name := #[]
    let mut seen : Lean.NameSet := {}
    for dep in manifest.deps do
      if dep.isLocalWorkspace then
        let some wp := AcornModuleInventory.localWorkspacePackageByDir? dep.dirName
          | throw (IO.userError s!"corpus: unlisted local workspace package {dep.dirName}")
        let pkgMods ← AcornModuleInventory.localPackageModules wp true
        for mod in pkgMods do
          if allTracked.contains mod || seen.contains mod then
            throw (IO.userError s!"corpus: local workspace module {mod} collides across packages ({dep.dirName})")
          if AcornModuleInventory.isToolingModule mod || AcornModuleInventory.isArchiveModule mod then
            throw (IO.userError s!"corpus: unsupported tooling or archive module {mod} in {dep.dirName}")
          seen := seen.insert mod
          localMods := localMods.push mod
    pure (rootMods ++ localMods)
  finally
    IO.Process.setCurrentDir cwd

structure PreparedCorpus where
  tracked : Array String
  documents : Array (String × String)

private def runTrackedParallel {α : Type} (items : Array α) (maxWorkers : Nat)
    (f : α → IO Unit) : IO Unit := do
  if items.size ≤ 1 || maxWorkers ≤ 1 then
    for item in items do f item
    return
  let workers := min maxWorkers items.size
  let mut tasks : Array (Task (Except IO.Error (Option (Nat × IO.Error)))) := #[]
  for w in [:workers] do
    tasks := tasks.push <| ← IO.asTask do
      let mut i := w
      while i < items.size do
        if h : i < items.size then
          try
            f items[i]
          catch err =>
            return some (i, err)
        i := i + workers
      return none
  let mut bestErr? : Option (Nat × IO.Error) := none
  for task in tasks do
    match task.get with
    | .error taskErr =>
      if bestErr?.isNone then bestErr? := some (items.size, taskErr)
    | .ok (some (idx, err)) =>
      match bestErr? with
      | none => bestErr? := some (idx, err)
      | some (bestIdx, _) =>
        if idx < bestIdx then bestErr? := some (idx, err)
    | .ok none => pure ()
  if let some (_, err) := bestErr? then throw err

def prepare (documentsOnly : Bool := false) (repoRoot : System.FilePath := ".") :
    IO PreparedCorpus := do
  let tracked ← AcornTrackedFiles.listTracked repoRoot ""
  let paths ← corpusFilesFrom tracked
  let langTask? ← if !documentsOnly then
    some <$> IO.asTask (prio := .dedicated) do
      runTrackedParallel tracked 8 fun path =>
        if isExcluded path then
          discard (zeroJs repoRoot path)
        else
          language repoRoot path
  else
    pure none
  let documents ← try
    for fixed in #["docs/prior-art-review.md", "docs/design.md", "docs/frontier.md", ".github/CODEOWNERS"] do
      unless tracked.contains fixed do
        throw (IO.userError s!"missing tracked corpus file: {fixed}")
    priorArtTexts (← IO.FS.readFile (repoRoot / "docs/prior-art-review.md"))
      (← IO.FS.readFile (repoRoot / "docs/design.md"))
      (← IO.FS.readFile (repoRoot / "docs/frontier.md"))
    let prosePaths := paths.filter prose
    let readTasks ← prosePaths.mapM fun (path : String) =>
      IO.asTask do
        pure (path, ← IO.FS.readFile (repoRoot / path))
    let mut documents : Array (String × String) := Array.mkEmpty prosePaths.size
    let mut firstReadErr? : Option IO.Error := none
    for t in readTasks do
      match t.get with
      | .ok pair => documents := documents.push pair
      | .error err => if firstReadErr?.isNone then firstReadErr? := some err
    if let some err := firstReadErr? then throw err
    AcornPinAudit.check documents repoRoot
    let codeowners ← IO.FS.readFile (repoRoot / ".github/CODEOWNERS")
    AcornDocHygiene.check tracked documents codeowners
    AcornStudyAudit.check tracked repoRoot
    pure documents
  catch err =>
    if let some t := langTask? then
      match t.get with
      | .error langErr => throw langErr
      | .ok () => pure ()
    throw err
  if let some t := langTask? then
    match t.get with
    | .ok () => pure ()
    | .error err => throw err
  return { tracked, documents }

def isPinnedHistoricalStudyDoc (path : String) : Bool :=
  match splitSlashChars path.toList [] with
  | ["docs", "studies", slug, file] =>
    (file == "protocol.md" || file == "results.md") &&
      AcornStudyAudit.immutableCompletedBand2Pins.any (fun pin => pin.studyId == slug)
  | _ => false

unsafe def verifyPrepared (prepared : PreparedCorpus) (selection : Array Lean.Name)
    (env? : Option Lean.Environment := none)
    (repoRoot : System.FilePath := ".") : IO Unit := do
  AcornTrackedFiles.ensureRegularDir repoRoot "lean"
  AcornDocument.check prepared.documents selection prepared.tracked
    (env? := env?) (allowDeferredHostApps := true) (skipDocs := ["docs/viewer-ux.md"])
    (repoRoot := repoRoot) (skipSymbolResolution := isPinnedHistoricalStudyDoc)

unsafe def finish (prepared : PreparedCorpus) (selection : Array Lean.Name)
    (documentsOnly : Bool := false) (env? : Option Lean.Environment := none)
    (repoRoot : System.FilePath := ".") : IO Unit := do
  verifyPrepared prepared selection env? repoRoot
  IO.println (if documentsOnly then "corpus: document references and prior-art qualifications admitted"
    else "corpus: language, document references and prior-art qualifications admitted")

unsafe def check (documentsOnly : Bool := false)
    (env? : Option Lean.Environment := none) : IO Unit := do
  let prepared ← prepare documentsOnly "."
  let selection ← selectionModules
  finish prepared selection documentsOnly env? "."

private theorem selfCheck_isExcludedPrefix :
    isExcludedPrefix ".git/config" = true ∧
    isExcludedPrefix "lean/.lake/build/lib/lean/Acorn.olean" = true ∧
    isExcludedPrefix "lean/lake-packages/foo" = true ∧
    isExcludedPrefix "packages/acorn-contracts-exec/.lake" = true ∧
    isExcludedPrefix "packages/acorn-contracts-exec/.lake/build/lib/lean/Acorn/Interface.olean" = true ∧
    isExcludedPrefix "packages/acorn-contracts-verif/.lake/build/lib/lean/AcornVerif/Kernel.olean" = true ∧
    isExcludedPrefix "packages/acorn-worlds/.lake/build/lib/lean/Acorn/Host/WorldState.olean" = true ∧
    isExcludedPrefix "packages/acorn-primitives/.lake/build/ir/Acorn/SwiftTd.c" = true ∧
    isExcludedPrefix "packages/evil/.lake/foo" = false ∧
    isExcludedPrefix "packages/mathlib/.lake/foo" = false ∧
    isExcludedPrefix "packages/acorn-contracts-exec/lakefile.toml" = false ∧
    isExcludedPrefix "packages/acorn-contracts-exec/Acorn/Interface.lean" = false ∧
    isExcludedPrefix "packages/.lake/foo" = false ∧
    isExcludedPrefix "packages/a/b/.lake/foo" = false ∧
    isExcludedPrefix "packages/acorn-contracts-exec/.lake-extra/foo" = false ∧
    isExcludedPrefix "packages/../.lake/foo" = false ∧
    isExcludedPrefix "packages/./.lake/foo" = false ∧
    isExcludedPrefix "packages//.lake/foo" = false := by
  decide

private theorem selfCheck_isPinnedHistoricalStudyDoc :
    isPinnedHistoricalStudyDoc "docs/studies/v2-baseline-diagnostic/protocol.md" = true ∧
    isPinnedHistoricalStudyDoc "docs/studies/v2-baseline-diagnostic/results.md" = true ∧
    isPinnedHistoricalStudyDoc "docs/studies/r2a2cap-v2-band2-diagnostic/protocol.md" = true ∧
    isPinnedHistoricalStudyDoc "docs/studies/r2a2cap-or4-band2-diagnostic/protocol.md" = true ∧
    isPinnedHistoricalStudyDoc "docs/studies/new-study/protocol.md" = false ∧
    isPinnedHistoricalStudyDoc "docs/studies/first-pass-vs-chance/protocol.md" = false ∧
    isPinnedHistoricalStudyDoc "docs/studies/v2-baseline-diagnostic/sub/protocol.md" = false ∧
    isPinnedHistoricalStudyDoc "docs/studies/v2-baseline-diagnostic/extra.md" = false ∧
    isPinnedHistoricalStudyDoc "docs/studies/v2-baseline-diagnostic/raw-manifest.json" = false ∧
    isPinnedHistoricalStudyDoc "docs/prior-art-review.md" = false ∧
    isPinnedHistoricalStudyDoc "docs/design.md" = false := by
  decide

end AcornCorpus
