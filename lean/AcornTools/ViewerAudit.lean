module

import Acorn.Host.Viewer.BrowserSchema
import Acorn.Host.Viewer.BrowserStore
import AcornTools.Corpus.Audit
import AcornTools.Corpus.Browser
import AcornTools.Corpus.Documents
import AcornTools.TrackedFiles

public section

namespace AcornViewerAudit

private def viewerExtraTokens : List String := Id.run do
  let mut tokens : List String := []
  for (key, _) in Acorn.Host.Viewer.browserSchema do
    tokens := key :: tokens
  for constant in Acorn.Host.Viewer.BrowserConstant.all do
    tokens := constant.name :: tokens
  for (key, rule) in Acorn.Host.Viewer.browserRules ++ Acorn.Host.Viewer.browserControlRules do
    tokens := key :: tokens
    if let .tags tags := rule then
      for tag in tags do
        tokens := tag :: tokens
  return tokens

private unsafe def checkInRepoRoot : IO Unit := do
  let tracked ← AcornTrackedFiles.listTracked "." ""
  let documents ← (tracked.filter AcornCorpus.prose).mapM fun (path : String) => do
    pure (path, ← IO.FS.readFile path)
  AcornBrowserAudit.check
  AcornDocument.check documents (← AcornCorpus.selectionModules) tracked
    (extraTokens := viewerExtraTokens) (allowDeferredHostApps := false)
    (skipSymbolResolution := AcornCorpus.isPinnedHistoricalStudyDoc)
  IO.println ("viewer-audit: browser constants and all document references " ++
    "admitted against compiled host apps")

unsafe def run : IO Unit := do
  let cwd ← IO.Process.getCurrentDir
  let needParent := !(← System.FilePath.pathExists "docs/viewer-ux.md")
  if needParent then
    IO.Process.setCurrentDir ".."
  try
    checkInRepoRoot
  finally
    if needParent then
      IO.Process.setCurrentDir cwd

end AcornViewerAudit

unsafe def main (args : List String) : IO UInt32 := do
  unless args.isEmpty do
    IO.eprintln "usage: viewer-audit"
    return 1
  try
    AcornViewerAudit.run
    return 0
  catch error =>
    IO.eprintln s!"viewer-audit: {error}"
    return 1
