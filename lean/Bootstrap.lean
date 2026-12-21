module

public import Lean.Data.Json.Parser
public import Lean.Data.Json.FromToJson.Basic

public section

namespace AcornBootstrap
open Lean

def checked {α : Type} (value : Except String α) : IO α :=
  match value with
  | .ok result => pure result
  | .error error => throw (IO.userError error)

def component (value : String) : IO String := do
  unless !value.isEmpty && value != "." && value != ".." &&
      value.toList.all (fun c => c.isAlphanum || c == '-' || c == '_' || c == '.') do
    throw (IO.userError s!"unsupported package component: {value}")
  return value

def packageDir (name : String) : IO String :=
  component (name.toName.toString (escape := false))

def regularFileAvailable (path : System.FilePath) : IO Bool := do
  let mut current : System.FilePath := "."
  let parts := path.components.toArray
  for h : i in [:parts.size] do
    current := current / parts[i]
    let expected := if i + 1 == parts.size then IO.FS.FileType.file else .dir
    let metadata ← try some <$> current.symlinkMetadata catch error =>
      if error matches .noFileOrDirectory .. then pure none else throw error
    let some metadata := metadata | return false
    unless metadata.type == expected do
      throw (IO.userError s!"non-regular provisioned path: {current}")
  return true

def regularFile (path : System.FilePath) : IO Unit := do
  unless ← regularFileAvailable path do
    throw (IO.userError s!"missing provisioned file: {path}")

private def stripNewline (text : String) : String :=
  (text.dropEndWhile fun c => c == '\n' || c == '\r').toString

def oleanHeaderMinBytes : Nat := 88

structure OleanHeader where
  formatVersion : UInt8
  flags : UInt8
  leanVersion : String
  githash : String
  deriving DecidableEq, Repr

private def isAsciiDigit (c : Char) : Bool :=
  '0' ≤ c && c ≤ '9'

private def isLowerHexChar (c : Char) : Bool :=
  ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f')

def isLowerHex40 (s : String) : Bool :=
  s.length == 40 && s.toList.all isLowerHexChar

private def isNonEmptyDigits (cs : List Char) : Bool :=
  !cs.isEmpty && cs.all isAsciiDigit

private def isPinnedVersionString (ver : String) : Bool :=
  match ver.splitOn "-" with
  | [core] =>
    match core.splitOn "." with
    | [maj, min, pat] =>
      isNonEmptyDigits maj.toList &&
        isNonEmptyDigits min.toList &&
        isNonEmptyDigits pat.toList
    | _ => false
  | [core, suffix] =>
    match core.splitOn "." with
    | [maj, min, pat] =>
      isNonEmptyDigits maj.toList &&
        isNonEmptyDigits min.toList &&
        isNonEmptyDigits pat.toList &&
        suffix.startsWith "rc" &&
        isNonEmptyDigits (suffix.toList.drop 2)
    | _ => false
  | _ => false

def parsePinnedToolchainVersion (raw : String) : Option String :=
  let trimmed := stripNewline raw
  let pfx := "leanprover/lean4:v"
  if trimmed.startsWith pfx then
    let ver := (trimmed.drop pfx.length).toString
    if ver.length ≤ 33 && isPinnedVersionString ver then
      some ver
    else
      none
  else
    none

private def isPrintableNonSpaceAscii (b : UInt8) : Bool :=
  0x21 ≤ b && b ≤ 0x7e

private def decodeNullPaddedAux (bytes : ByteArray) (offset len : Nat) :
    Nat → Bool → List Char → Option String
  | 0, _, acc =>
    if acc.isEmpty then none else some (String.ofList acc.reverse)
  | rem + 1, seenNull, acc =>
    let idx := offset + (len - (rem + 1))
    if h : idx < bytes.size then
      let b := bytes[idx]
      if b == 0 then
        decodeNullPaddedAux bytes offset len rem true acc
      else if seenNull || !isPrintableNonSpaceAscii b then
        none
      else
        decodeNullPaddedAux bytes offset len rem false (Char.ofNat b.toNat :: acc)
    else
      none

def decodeNullPaddedAscii (bytes : ByteArray) (offset len : Nat) : Option String :=
  if offset + len ≤ bytes.size then
    decodeNullPaddedAux bytes offset len len false []
  else
    none

def hasOleanMagic (bytes : ByteArray) : Bool :=
  if h : 5 ≤ bytes.size then
    bytes[0]'(Nat.lt_of_lt_of_le (by decide) h) == 0x6f &&
      bytes[1]'(Nat.lt_of_lt_of_le (by decide) h) == 0x6c &&
      bytes[2]'(Nat.lt_of_lt_of_le (by decide) h) == 0x65 &&
      bytes[3]'(Nat.lt_of_lt_of_le (by decide) h) == 0x61 &&
      bytes[4]'(Nat.lt_of_lt_of_le (by decide) h) == 0x6e
  else
    false

def parseOleanHeader (bytes : ByteArray) : Option OleanHeader :=
  if h : oleanHeaderMinBytes ≤ bytes.size then
    if hasOleanMagic bytes then
      let formatVersion := bytes[5]'(Nat.lt_of_lt_of_le (by decide) h)
      let flags := bytes[6]'(Nat.lt_of_lt_of_le (by decide) h)
      if formatVersion != 0 && (flags &&& 0xfe) == 0 then
        match decodeNullPaddedAscii bytes 7 33, decodeNullPaddedAscii bytes 40 40 with
        | some leanVersion, some githash =>
          if isLowerHex40 githash then
            some { formatVersion, flags, leanVersion, githash }
          else
            none
        | _, _ => none
      else
        none
    else
      none
  else
    none

def runningShortVersion : String :=
  if !Lean.version.specialDesc.isEmpty then
    s!"{Lean.versionStringCore}-{Lean.version.specialDesc}"
  else if !Lean.version.isRelease then
    s!"{Lean.versionStringCore}-pre"
  else
    Lean.versionStringCore

def checkOleanHeaderForToolchain (bytes : ByteArray)
    (rawToolchain runningVersion runningGithash : String) : Except String OleanHeader :=
  match parsePinnedToolchainVersion rawToolchain with
  | none => .error s!"unsupported lean-toolchain pin: {stripNewline rawToolchain}"
  | some expectedVersion =>
    if runningVersion != expectedVersion then
      .error s!"running Lean version {runningVersion} does not match lean-toolchain {expectedVersion}"
    else if !isLowerHex40 runningGithash then
      .error s!"unexpected running Lean githash: {runningGithash}"
    else
      match parseOleanHeader bytes with
      | none => .error "invalid or truncated .olean header"
      | some hdr =>
        if hdr.leanVersion != expectedVersion then
          .error s!"stale .olean compiler version {hdr.leanVersion} (expected {expectedVersion})"
        else if hdr.githash != runningGithash then
          .error s!"stale .olean compiler githash {hdr.githash} (expected {runningGithash})"
        else
          .ok hdr

private def readHandlePrefixAux (h : IO.FS.Handle) (remaining : Nat) (acc : ByteArray) :
    Nat → IO ByteArray
  | 0 => pure acc
  | fuel + 1 => do
    if remaining == 0 then
      return acc
    let chunk ← h.read remaining.toUSize
    if chunk.isEmpty then
      return acc
    let taken := if chunk.size ≤ remaining then chunk else chunk.extract 0 remaining
    readHandlePrefixAux h (remaining - taken.size) (acc ++ taken) fuel

private def readFilePrefix (path : System.FilePath) (maxBytes : Nat) : IO ByteArray := do
  let h ← IO.FS.Handle.mk path .read
  readHandlePrefixAux h maxBytes ByteArray.empty (maxBytes + 1)

theorem decodeNullPaddedAscii_rejects_short (bytes : ByteArray) (offset len : Nat)
    (h : bytes.size < offset + len) :
    decodeNullPaddedAscii bytes offset len = none := by
  unfold decodeNullPaddedAscii
  simp [Nat.not_le_of_gt h]

private theorem decodeNullPaddedAux_none_of_seenNull_nonZero
    (bytes : ByteArray) (offset len : Nat) :
    ∀ (rem : Nat) (_hRem : rem ≤ len) (acc : List Char) (j : Nat) (_hJ : j < rem)
      (hIdx : offset + (len - rem) + j < bytes.size),
      bytes[offset + (len - rem) + j] ≠ 0 →
      decodeNullPaddedAux bytes offset len rem true acc = none
  | 0, _, _, _, hJ, _, _ => absurd hJ (Nat.not_lt_zero _)
  | rem + 1, hRem, acc, j, hJ, hIdx, hNz => by
    unfold decodeNullPaddedAux
    cases j with
    | zero =>
      have hIdx0 : offset + (len - (rem + 1)) < bytes.size := by
        simpa [Nat.add_zero] using hIdx
      simp only [hIdx0, ↓reduceDIte]
      have hNz0 : bytes[offset + (len - (rem + 1))]'hIdx0 ≠ 0 := by
        simpa [Nat.add_zero] using hNz
      have hEqFalse : (bytes[offset + (len - (rem + 1))]'hIdx0 == 0) = false :=
        beq_false_of_ne hNz0
      simp [hEqFalse]
    | succ j' =>
      by_cases hCur : offset + (len - (rem + 1)) < bytes.size
      · simp only [hCur, ↓reduceDIte]
        by_cases hZero : bytes[offset + (len - (rem + 1))]'hCur = 0
        · simp only [hZero, beq_self_eq_true, ↓reduceIte]
          have hShift : offset + (len - rem) + j' = offset + (len - (rem + 1)) + (j' + 1) := by
            omega
          have hIdx' : offset + (len - rem) + j' < bytes.size := by
            simpa [hShift] using hIdx
          have hNz' : bytes[offset + (len - rem) + j']'hIdx' ≠ 0 := by
            intro hEq
            apply hNz
            have hGet :
                bytes[offset + (len - rem) + j']'hIdx' =
                  bytes[offset + (len - (rem + 1)) + (j' + 1)]'hIdx := by
              congr 1
            exact hGet.symm.trans hEq
          exact decodeNullPaddedAux_none_of_seenNull_nonZero bytes offset len rem
            (Nat.le_of_succ_le hRem) acc j' (Nat.lt_of_succ_lt_succ hJ) hIdx' hNz'
        · have hEqFalse : (bytes[offset + (len - (rem + 1))]'hCur == 0) = false :=
            beq_false_of_ne hZero
          simp [hEqFalse]
      · simp only [hCur, ↓reduceDIte]

theorem parseOleanHeader_rejects_short (bytes : ByteArray)
    (h : bytes.size < oleanHeaderMinBytes) :
    parseOleanHeader bytes = none := by
  unfold parseOleanHeader
  simp [Nat.not_le_of_gt h]

theorem parseOleanHeader_rejects_badMagic (bytes : ByteArray)
    (h : hasOleanMagic bytes = false) :
    parseOleanHeader bytes = none := by
  unfold parseOleanHeader
  by_cases hSz : oleanHeaderMinBytes ≤ bytes.size
  · simp [hSz, h]
  · simp [hSz]

theorem parseOleanHeader_eq_some_iff (bytes : ByteArray) (hdr : OleanHeader) :
    parseOleanHeader bytes = some hdr ↔
      oleanHeaderMinBytes ≤ bytes.size ∧
      hasOleanMagic bytes = true ∧
      (∃ h : 5 < bytes.size, bytes[5] = hdr.formatVersion ∧ hdr.formatVersion ≠ 0) ∧
      (∃ h : 6 < bytes.size, bytes[6] = hdr.flags ∧ (hdr.flags &&& 0xfe) = 0) ∧
      decodeNullPaddedAscii bytes 7 33 = some hdr.leanVersion ∧
      decodeNullPaddedAscii bytes 40 40 = some hdr.githash ∧
      isLowerHex40 hdr.githash = true := by
  constructor
  · intro hParse
    unfold parseOleanHeader at hParse
    by_cases hSz : oleanHeaderMinBytes ≤ bytes.size
    · simp only [hSz, ↓reduceDIte] at hParse
      by_cases hMagic : hasOleanMagic bytes = true
      · simp only [hMagic, ↓reduceIte] at hParse
        have h5 : 5 < bytes.size := Nat.lt_of_lt_of_le (by decide) hSz
        have h6 : 6 < bytes.size := Nat.lt_of_lt_of_le (by decide) hSz
        by_cases hVerFlags :
            ((bytes[5]'h5 != 0) && ((bytes[6]'h6 &&& 0xfe) == 0)) = true
        · simp only [hVerFlags, ↓reduceIte] at hParse
          have hFmtNz : bytes[5]'h5 ≠ 0 := by
            have h1 := ((Bool.and_eq_true _ _).mp hVerFlags).1
            simpa [bne_iff_ne] using h1
          have hFlagsZ : (bytes[6]'h6 &&& 0xfe) = 0 := by
            have h2 := ((Bool.and_eq_true _ _).mp hVerFlags).2
            simpa [beq_iff_eq] using h2
          cases hV : decodeNullPaddedAscii bytes 7 33 with
          | none => simp [hV] at hParse
          | some lv =>
            cases hG : decodeNullPaddedAscii bytes 40 40 with
            | none => simp [hV, hG] at hParse
            | some gh =>
              simp only [hV, hG] at hParse
              by_cases hHex : isLowerHex40 gh = true
              · simp only [hHex, ↓reduceIte] at hParse
                cases hParse
                exact ⟨hSz, hMagic, ⟨h5, rfl, hFmtNz⟩, ⟨h6, rfl, hFlagsZ⟩, rfl, rfl, hHex⟩
              · simp [hHex] at hParse
        · simp [hVerFlags] at hParse
      · simp [hMagic] at hParse
    · simp [hSz] at hParse
  · rintro ⟨hSz, hMagic, ⟨h5, hFmtEq, hFmtNz⟩, ⟨h6, hFlagsEq, hFlagsZ⟩, hV, hG, hHex⟩
    unfold parseOleanHeader
    have hVerFlags :
        ((bytes[5]'h5 != 0) && ((bytes[6]'h6 &&& 0xfe) == 0)) = true := by
      simp [hFmtEq, hFlagsEq, hFmtNz, hFlagsZ]
    simp only [hSz, ↓reduceDIte, hMagic, ↓reduceIte, hVerFlags, hV, hG, hHex]
    cases hdr
    simp only at hFmtEq hFlagsEq
    simp [hFmtEq, hFlagsEq]

theorem checkOleanHeaderForToolchain_ok_iff
    (bytes : ByteArray) (rawToolchain runningVersion runningGithash : String)
    (hdr : OleanHeader) :
    checkOleanHeaderForToolchain bytes rawToolchain runningVersion runningGithash = .ok hdr ↔
      parsePinnedToolchainVersion rawToolchain = some hdr.leanVersion ∧
      runningVersion = hdr.leanVersion ∧
      isLowerHex40 runningGithash = true ∧
      runningGithash = hdr.githash ∧
      parseOleanHeader bytes = some hdr := by
  unfold checkOleanHeaderForToolchain
  constructor
  · intro hOk
    cases hTc : parsePinnedToolchainVersion rawToolchain with
    | none => simp [hTc] at hOk
    | some expected =>
      simp only [hTc] at hOk
      by_cases hRun : runningVersion = expected
      · have hRunBne : (runningVersion != expected) = false := by simp [hRun]
        simp only [hRunBne, Bool.false_eq_true, ↓reduceIte] at hOk
        by_cases hHex : isLowerHex40 runningGithash = true
        · simp only [hHex, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hOk
          cases hHdr : parseOleanHeader bytes with
          | none => simp [hHdr] at hOk
          | some parsed =>
            simp only [hHdr] at hOk
            by_cases hVer : parsed.leanVersion = expected
            · have hVerBne : (parsed.leanVersion != expected) = false := by simp [hVer]
              simp only [hVerBne, Bool.false_eq_true, ↓reduceIte] at hOk
              by_cases hGh : parsed.githash = runningGithash
              · have hGhBne : (parsed.githash != runningGithash) = false := by simp [hGh]
                simp only [hGhBne, Bool.false_eq_true, ↓reduceIte] at hOk
                cases hOk
                exact ⟨by simp [hVer], by simpa [hVer] using hRun, hHex, hGh.symm, rfl⟩
              · have hGhBne : (parsed.githash != runningGithash) = true := bne_iff_ne.mpr hGh
                simp [hGhBne] at hOk
            · have hVerBne : (parsed.leanVersion != expected) = true := bne_iff_ne.mpr hVer
              simp [hVerBne] at hOk
        · have hHexF : isLowerHex40 runningGithash = false := Bool.eq_false_iff.mpr hHex
          simp [hHexF] at hOk
      · have hRunBne : (runningVersion != expected) = true := bne_iff_ne.mpr hRun
        simp [hRunBne] at hOk
  · rintro ⟨hTc, hRun, hHex, hGh, hHdr⟩
    simp [hTc, hRun, hHdr, ← hGh, hHex]

theorem checkOleanHeaderForToolchain_rejects_versionMismatch
    (bytes : ByteArray) (rawToolchain runningVersion runningGithash : String)
    (hdr : OleanHeader) (expected : String)
    (hTc : parsePinnedToolchainVersion rawToolchain = some expected)
    (hHdr : parseOleanHeader bytes = some hdr)
    (hNe : hdr.leanVersion ≠ expected) :
    (checkOleanHeaderForToolchain bytes rawToolchain runningVersion runningGithash).isOk = false := by
  cases hRes : checkOleanHeaderForToolchain bytes rawToolchain runningVersion runningGithash with
  | error _ => rfl
  | ok parsed =>
    have hCond := (checkOleanHeaderForToolchain_ok_iff
      bytes rawToolchain runningVersion runningGithash parsed).mp hRes
    have hEqHdr : parsed = hdr := Option.some.inj (hCond.2.2.2.2.symm.trans hHdr)
    have hEqVer : parsed.leanVersion = expected := Option.some.inj (hCond.1.symm.trans hTc)
    exact False.elim (hNe (hEqHdr ▸ hEqVer))

theorem checkOleanHeaderForToolchain_rejects_githashMismatch
    (bytes : ByteArray) (rawToolchain runningVersion runningGithash : String)
    (hdr : OleanHeader)
    (hHdr : parseOleanHeader bytes = some hdr)
    (hNe : hdr.githash ≠ runningGithash) :
    (checkOleanHeaderForToolchain bytes rawToolchain runningVersion runningGithash).isOk = false := by
  cases hRes : checkOleanHeaderForToolchain bytes rawToolchain runningVersion runningGithash with
  | error _ => rfl
  | ok parsed =>
    have hCond := (checkOleanHeaderForToolchain_ok_iff
      bytes rawToolchain runningVersion runningGithash parsed).mp hRes
    have hEqHdr : parsed = hdr := Option.some.inj (hCond.2.2.2.2.symm.trans hHdr)
    exact False.elim (hNe (hEqHdr ▸ hCond.2.2.2.1.symm))

theorem checkOleanHeaderForToolchain_rejects_invalidHeader
    (bytes : ByteArray) (rawToolchain runningVersion runningGithash : String)
    (hNone : parseOleanHeader bytes = none) :
    (checkOleanHeaderForToolchain bytes rawToolchain runningVersion runningGithash).isOk = false := by
  cases hRes : checkOleanHeaderForToolchain bytes rawToolchain runningVersion runningGithash with
  | error _ => rfl
  | ok parsed =>
    have hCond := (checkOleanHeaderForToolchain_ok_iff
      bytes rawToolchain runningVersion runningGithash parsed).mp hRes
    nomatch (hCond.2.2.2.2.symm.trans hNone)

def allowedLocalWorkspacePackages : List String :=
  ["acorn-contracts-exec", "acorn-contracts-verif", "acorn-worlds", "acorn-primitives",
    "acorn-agent-v2"]

def validateLocalWorkspacePath (directory dir configFile manifestFile : String)
    (copy? : Option Bool) (subDirIsNull : Bool) : Except String String := do
  unless allowedLocalWorkspacePackages.contains directory do
    throw s!"unlisted local workspace dependency: {directory}"
  unless configFile == "lakefile.toml" do
    throw s!"local workspace dependency {directory} configFile {configFile} must be lakefile.toml"
  unless manifestFile == "lake-manifest.json" do
    throw s!"local workspace dependency {directory} manifestFile {manifestFile} must be lake-manifest.json"
  unless subDirIsNull do
    throw s!"unsupported subDir for local workspace dependency {directory}"
  if copy? == some true then
    throw s!"copy=true is forbidden for local workspace dependency {directory}"
  let expected := s!"../packages/{directory}"
  unless dir == expected do
    throw s!"local workspace dependency {directory} path {dir} differs from expected {expected}"
  return expected

private def verifiedRepoRoot : IO System.FilePath := do
  let topOut ← IO.Process.output {
    cmd := "git", args := #["--no-optional-locks", "-C", ".", "rev-parse", "--show-toplevel"],
    stdin := .null }
  unless topOut.exitCode == 0 do
    throw (IO.userError s!"git rev-parse --show-toplevel failed: {topOut.stderr}")
  let prefixOut ← IO.Process.output {
    cmd := "git", args := #["--no-optional-locks", "-C", ".", "rev-parse", "--show-prefix"],
    stdin := .null }
  unless prefixOut.exitCode == 0 && stripNewline prefixOut.stdout == "lean/" do
    throw (IO.userError "unexpected git prefix in lean directory")
  let realRoot ← IO.FS.realPath (stripNewline topOut.stdout)
  unless (← IO.FS.realPath (realRoot / "lean")) == (← IO.FS.realPath ".") do
    throw (IO.userError "git root mismatch in lean directory")
  return realRoot

private def regularFileInDirAvailable (dir realDir : System.FilePath) (file : String) : IO Bool := do
  let target := dir / file
  let metadata ← try some <$> target.symlinkMetadata catch error =>
    if error matches .noFileOrDirectory .. then pure none else throw error
  let some metadata := metadata | return false
  unless metadata.type == .file do
    throw (IO.userError s!"non-regular provisioned path: {target}")
  unless (← IO.FS.realPath target) == realDir / file do
    throw (IO.userError s!"provisioned file resolves outside package: {target}")
  return true

def overrides : IO (Json × Bool) := do
  regularFile "lean-toolchain"
  let rawToolchain ← IO.FS.readFile "lean-toolchain"
  let some expectedVersion := parsePinnedToolchainVersion rawToolchain
    | throw (IO.userError s!"unsupported lean-toolchain pin: {stripNewline rawToolchain}")
  unless runningShortVersion == expectedVersion do
    throw (IO.userError
      s!"running Lean version {runningShortVersion} does not match lean-toolchain {expectedVersion}")
  unless isLowerHex40 Lean.githash do
    throw (IO.userError s!"unexpected running Lean githash: {Lean.githash}")
  regularFile "lake-manifest.json"
  let lock ← checked (Json.parse (← IO.FS.readFile "lake-manifest.json"))
  unless (← checked (lock.getObjValAs? String "version")) == "1.3.0" &&
      (← checked (lock.getObjValAs? String "name")) == "acorn" &&
      (← checked (lock.getObjValAs? String "packagesDir")) == ".lake/packages" &&
      (← checked (lock.getObjValAs? String "lakeDir")) == ".lake" do
    throw (IO.userError "unsupported Lake lock layout; provision separately")
  let packages ← checked (lock.getObjValAs? (Array Json) "packages")
  unless !packages.isEmpty do throw (IO.userError "empty locked dependency inventory")
  let mut seenNames : Array Name := #[]
  let mut names : Array String := #[]
  let mut entries : Array Json := #[]
  let mut available := true
  let mut repoRoot? : Option System.FilePath := none
  for entry in packages do
    let obj ← checked entry.getObj?
    let name ← checked (entry.getObjValAs? String "name")
    let decoded := name.toName
    let directory ← packageDir name
    let entryType ← checked (entry.getObjValAs? String "type")
    unless !seenNames.contains decoded && !names.contains directory do
      throw (IO.userError "duplicate or unsupported locked dependency")
    seenNames := seenNames.push decoded
    names := names.push directory
    let config ← component (← checked (entry.getObjValAs? String "configFile"))
    let manifest ← component (← checked (entry.getObjValAs? String "manifestFile"))
    let scope ← checked (entry.getObjValAs? String "scope")
    let inherited ← checked (entry.getObjValAs? Bool "inherited")
    match entryType with
    | "git" =>
      unless (obj.get? "dir").isNone && (obj.get? "copy").isNone do
        throw (IO.userError s!"unexpected path field for git dependency {name}")
      let url ← checked (entry.getObjValAs? String "url")
      unless !url.isEmpty do
        throw (IO.userError s!"empty locked URL for {name}")
      let revision ← checked (entry.getObjValAs? String "rev")
      unless revision.length == 40 && revision.toList.all (fun c => c.isDigit || ('a' ≤ c && c ≤ 'f')) do
        throw (IO.userError s!"invalid locked revision for {name}")
      unless (← checked (entry.getObjVal? "subDir")) == Json.null do
        throw (IO.userError "subdirectory dependencies need explicit provisioning support")
      let dir := s!".lake/packages/{directory}"
      let configAvailable ← regularFileAvailable (dir / config)
      let manifestAvailable ← regularFileAvailable (dir / manifest)
      let gitMeta? ← try some <$> (System.FilePath.mk dir / ".git").symlinkMetadata catch error =>
        if error matches .noFileOrDirectory .. then pure none else throw error
      if let some gm := gitMeta? then
        unless gm.type == .dir || gm.type == .file do
          throw (IO.userError s!"non-regular provisioned path: {dir}/.git")
      available := available && configAvailable && manifestAvailable
      entries := entries.push (Json.mkObj [
        ("name", toJson name), ("scope", toJson scope), ("inherited", toJson inherited),
        ("configFile", toJson config), ("manifestFile", toJson manifest),
        ("type", toJson "path"), ("dir", toJson dir)])
    | "path" =>
      unless (obj.get? "rev").isNone && (obj.get? "url").isNone do
        throw (IO.userError s!"unexpected git field for local workspace dependency {name}")
      let copy? ← match obj.get? "copy" with
        | none => pure none
        | some j => some <$> checked (fromJson? j : Except String Bool)
      let subDirIsNull := match obj.get? "subDir" with
        | none => true
        | some j => j == Json.null
      let dir ← checked (entry.getObjValAs? String "dir")
      let checkedRel ← checked (validateLocalWorkspacePath directory dir config manifest copy? subDirIsNull)
      let realRoot ← match repoRoot? with
        | some r => pure r
        | none => do
          let r ← verifiedRepoRoot
          repoRoot? := some r
          pure r
      let packagesRoot : System.FilePath := "../packages"
      let pkgRootMeta ← packagesRoot.symlinkMetadata
      unless pkgRootMeta.type == .dir do
        throw (IO.userError s!"non-regular local workspace root: {packagesRoot}")
      let realPackagesRoot ← IO.FS.realPath packagesRoot
      unless realPackagesRoot == realRoot / "packages" do
        throw (IO.userError s!"local workspace root resolves outside repository: {packagesRoot}")
      let depDir : System.FilePath := checkedRel
      let depMeta ← depDir.symlinkMetadata
      unless depMeta.type == .dir do
        throw (IO.userError s!"non-regular local workspace package: {depDir}")
      let realDep ← IO.FS.realPath depDir
      unless realDep == realPackagesRoot / directory do
        throw (IO.userError s!"local workspace package resolves outside repository: {depDir}")
      let nestedGit? ← try some <$> (depDir / ".git").symlinkMetadata catch error =>
        if error matches .noFileOrDirectory .. then pure none else throw error
      if nestedGit?.isSome then
        throw (IO.userError s!"local workspace package must not contain nested .git: {depDir}")
      let depAmbient? ← try some <$> (depDir / ".lake" / "package-overrides.json").symlinkMetadata catch error =>
        if error matches .noFileOrDirectory .. then pure none else throw error
      if depAmbient?.isSome then
        throw (IO.userError s!"unbound {depDir}/.lake/package-overrides.json; remove the ambient override")
      let configAvailable ← regularFileInDirAvailable depDir realDep config
      let manifestAvailable ← regularFileInDirAvailable depDir realDep manifest
      available := available && configAvailable && manifestAvailable
      entries := entries.push (Json.mkObj [
        ("name", toJson name), ("scope", toJson scope), ("inherited", toJson inherited),
        ("configFile", toJson config), ("manifestFile", toJson manifest),
        ("type", toJson "path"), ("dir", toJson checkedRel), ("copy", toJson false)])
    | _ =>
      throw (IO.userError "duplicate or unsupported locked dependency")
  let mathlibPath : System.FilePath :=
    ".lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean"
  let mathlibPresent ← regularFileAvailable mathlibPath
  let mathlibAvailable ←
    if mathlibPresent then
      let headerBytes ← readFilePrefix mathlibPath oleanHeaderMinBytes
      match checkOleanHeaderForToolchain headerBytes rawToolchain runningShortVersion Lean.githash with
      | .ok _ => pure true
      | .error reason =>
        IO.eprintln s!"offline Lake: {mathlibPath} header check failed ({reason})"
        pure false
    else
      pure false
  let ambient ← try
    let _ ← System.FilePath.symlinkMetadata ".lake/package-overrides.json"
    pure true
  catch error =>
    if error matches .noFileOrDirectory .. then pure false else throw error
  if ambient then
    throw (IO.userError "unbound .lake/package-overrides.json; remove the ambient override")
  return (Json.mkObj [("version", toJson "1.2.0"), ("packages", toJson entries)],
    available && mathlibAvailable)

private theorem selfCheck_validateLocalWorkspacePath :
    (validateLocalWorkspacePath "acorn-contracts-exec" "../packages/acorn-contracts-exec"
      "lakefile.toml" "lake-manifest.json" (some false) true).isOk = true ∧
    (validateLocalWorkspacePath "acorn-contracts-verif" "../packages/acorn-contracts-verif"
      "lakefile.toml" "lake-manifest.json" none true).isOk = true ∧
    (validateLocalWorkspacePath "acorn-worlds" "../packages/acorn-worlds"
      "lakefile.toml" "lake-manifest.json" (some false) true).isOk = true ∧
    (validateLocalWorkspacePath "acorn-primitives" "../packages/acorn-primitives"
      "lakefile.toml" "lake-manifest.json" (some false) true).isOk = true ∧
    (validateLocalWorkspacePath "acorn-contracts-exec" "../packages/acorn-contracts-exec"
      "lakefile.lean" "lake-manifest.json" (some false) true).isOk = false ∧
    (validateLocalWorkspacePath "acorn-contracts-exec" "../packages/acorn-contracts-exec"
      "other.lean" "lake-manifest.json" (some false) true).isOk = false ∧
    (validateLocalWorkspacePath "acorn-contracts-exec" "../packages/acorn-contracts-exec"
      "lakefile.toml" "other-manifest.json" (some false) true).isOk = false ∧
    (validateLocalWorkspacePath "acorn-contracts-exec" "../packages/acorn-contracts-exec"
      "lakefile.toml" "lake-manifest.json" (some true) true).isOk = false ∧
    (validateLocalWorkspacePath "acorn-contracts-exec" "../packages/acorn-contracts-exec"
      "lakefile.toml" "lake-manifest.json" (some false) false).isOk = false ∧
    (validateLocalWorkspacePath "acorn-contracts-exec" "../outside/acorn-contracts-exec"
      "lakefile.toml" "lake-manifest.json" (some false) true).isOk = false ∧
    (validateLocalWorkspacePath "acorn-contracts-exec" "../../packages/acorn-contracts-exec"
      "lakefile.toml" "lake-manifest.json" (some false) true).isOk = false ∧
    (validateLocalWorkspacePath "acorn-contracts-exec" "/tmp/packages/acorn-contracts-exec"
      "lakefile.toml" "lake-manifest.json" (some false) true).isOk = false ∧
    (validateLocalWorkspacePath "acorn-contracts-exec" "../packages/acorn-contracts-exec/"
      "lakefile.toml" "lake-manifest.json" (some false) true).isOk = false ∧
    (validateLocalWorkspacePath "acorn-contracts-exec" "../packages/acorn-worlds"
      "lakefile.toml" "lake-manifest.json" (some false) true).isOk = false ∧
    (validateLocalWorkspacePath "evil" "../packages/evil"
      "lakefile.toml" "lake-manifest.json" (some false) true).isOk = false ∧
    (validateLocalWorkspacePath "mathlib" "../packages/mathlib"
      "lakefile.toml" "lake-manifest.json" (some false) true).isOk = false := by
  decide

def silentElaboration : IO Unit := do
  let output ← IO.Process.output {
    cmd := (← IO.appPath).toString, stdin := .null,
    args := #["-DwarningAsError=true", "-DautoImplicit=false", "Bootstrap.lean"] }
  unless output.exitCode == 0 && output.stdout.isEmpty && output.stderr.isEmpty do
    throw (IO.userError s!"Bootstrap.lean elaboration reported messages:\n{output.stdout}{output.stderr}")

def lake (overrides : System.FilePath) (args : Array String) : IO.Process.SpawnArgs := {
  cmd := "lake",
  args := #["-f", "lakefile.lean", "--no-cache", "--wfail", s!"--packages={overrides}"] ++ args,
  stdin := .null, env := #[("LAKE_ARTIFACT_CACHE", some "false")] }

def dependencyImportsBuilt (overrides : System.FilePath) : IO Bool := do
  let output ← IO.Process.output
    (lake overrides #["build", "--no-build", "regulaInterface",
      "leanIntentBridge", "leanIntentNative"])
  if output.exitCode == 0 then return true
  if output.exitCode == 3 then return false
  throw (IO.userError
    s!"Lake could not decide dependency provisioning:\n{output.stdout}{output.stderr}")

private def isHexOid (value : String) : Bool :=
  (value.length == 40 || value.length == 64) &&
    value.toList.all (fun c => c.isDigit || ('a' ≤ c && c ≤ 'f'))

private def splitFirstChar (s : String) (sep : Char) : String × Option String :=
  match s.splitOn (String.singleton sep) with
  | [] => ("", none)
  | [only] => (only, none)
  | head :: rest => (head, some (String.intercalate (String.singleton sep) rest))

private def longLakeOptsWithArg : Array String := #[
  "--package", "--service", "--scope", "--repo", "--platform", "--toolchain", "--rev",
  "--max-revs", "--log-level", "--fail-level",
  "--linters", "--lint-only", "--checks", "--only", "--add-downstream",
  "--add-public-downstream", "--config", "--from-export", "--challenge-from-export",
  "--solution-from-export"
]

private def optionFuel (xs : List String) : Nat :=
  3 * (xs.foldl (fun acc s => acc + s.length + 1) 1) + 1

private inductive OptionStep where
  | stop
  | positional (arg : String) (rest : List String)
  | disallowed (opt : String)
  | next (rest : List String)

private def stepLakeOption (arg : String) (rest : List String) : OptionStep :=
  if arg.isEmpty then
    .next rest
  else if arg.length > 1 && arg.startsWith "-" then
    if arg.startsWith "--" then
      let (lhs, eqVal?) := splitFirstChar arg '='
      let afterEq := match eqVal? with | some v => v :: rest | none => rest
      let (optName, spVal?) := splitFirstChar lhs ' '
      let nextArgs := match spVal? with | some v => v :: afterEq | none => afterEq
      if optName == "--" then
        .stop
      else if optName == "--file" || optName == "--dir" || optName == "--packages" then
        .disallowed optName
      else if longLakeOptsWithArg.contains optName then
        .next (nextArgs.drop 1)
      else
        .next nextArgs
    else
      let chars := arg.toList
      match chars[1]? with
      | none => .stop
      | some c =>
        let nextArgs :=
          if chars.length == 2 then rest
          else match chars[2]? with
            | some '=' => (arg.drop 3).toString :: rest
            | some ' ' => (arg.drop 2).trimAsciiStart.toString :: rest
            | _ => (arg.drop 2).toString :: rest
        if c == 'f' || c == 'd' then
          .disallowed s!"-{c}"
        else if c == 'K' || c == 'o' then
          .next (nextArgs.drop 1)
        else
          .next nextArgs
  else
    .positional arg rest

private def scanLakeOptions : Nat → List String → Bool → IO Unit
  | 0, _, _ => throw (IO.userError "Lake option validation exceeded step bound")
  | _ + 1, [], _ => pure ()
  | fuel + 1, arg :: rest, stopAtPositional =>
    match stepLakeOption arg rest with
    | .stop => pure ()
    | .disallowed opt =>
      throw (IO.userError s!"disallowed Lake override option in bootstrap invocation: {opt}")
    | .next remaining => scanLakeOptions fuel remaining stopAtPositional
    | .positional _ remaining =>
      if stopAtPositional then pure () else scanLakeOptions fuel remaining stopAtPositional

private def validateCallerArgs (args : List String) : IO Unit := do
  if args == ["provision-status"] ||
      args == ["script", "run", "acornTargets"] ||
      args == ["script", "run", "intentLibraries"] then
    return
  match args with
  | "build" :: rest | "query" :: rest =>
    scanLakeOptions (optionFuel rest) rest false
  | "exe" :: rest | "env" :: rest =>
    scanLakeOptions (optionFuel rest) rest true
  | _ =>
    throw (IO.userError "usage: scripts/lean.sh (build|exe|env|query|provision-status) ...")

private def toLakeName (s : String) : Name :=
  if s.toName.isAnonymous then Name.mkSimple s else s.toName

private def normalizeExeTarget (spec : String) : Option String :=
  match spec.splitOn "/" with
  | [target] => some ((toLakeName target).toString (escape := false))
  | [pkg, target] =>
    let pkg := if pkg.startsWith "@" then (pkg.drop 1).toString else pkg
    if pkg.isEmpty || toLakeName pkg == `acorn then
      some ((toLakeName target).toString (escape := false))
    else
      none
  | _ => none

private def findExeTargetAux : Nat → List String → Option (String × List String)
  | 0, _ => none
  | _ + 1, [] => none
  | fuel + 1, arg :: rest =>
    match stepLakeOption arg rest with
    | .stop | .disallowed _ => none
    | .next remaining => findExeTargetAux fuel remaining
    | .positional target remaining =>
      (normalizeExeTarget target).map (·, remaining)

private def findExeTarget (args : List String) : Option (String × List String) :=
  findExeTargetAux (optionFuel args) args

private def findEnvCommandAux : Nat → List String → Option (String × List String)
  | 0, _ => none
  | _ + 1, [] => none
  | fuel + 1, arg :: rest =>
    if arg == "--" then
      match rest with
      | cmd :: remaining => some (cmd, remaining)
      | [] => none
    else
      match stepLakeOption arg rest with
      | .stop | .disallowed _ => none
      | .next remaining => findEnvCommandAux fuel remaining
      | .positional cmd remaining => some (cmd, remaining)

private def requiresCleanTool (tool : String) (toolArgs : List String) : Bool :=
  match tool, toolArgs with
  | "acorn-gates", ["diagnostics"] => false
  | "acorn-gates", _ => true
  | "frame-check", "print" :: _ => false
  | "frame-check", _ => true
  | "lean-boundary-audit", _ | "native-audit", _
  | "ownership-audit", _ | "corpus-audit", _
  | "viewer-audit", _ | "regula-host-apps", _
  | "theorem-count", _ | "intent-check", _ => true
  | _, _ => false

private def requiresCleanHead (args : List String) : Bool :=
  match args with
  | "exe" :: rest =>
    match findExeTarget rest with
    | some (tool, toolArgs) => requiresCleanTool tool toolArgs
    | none => false
  | "env" :: rest =>
    match findEnvCommandAux (optionFuel rest) rest with
    | some (cmd, toolArgs) =>
      match (System.FilePath.mk cmd).fileName with
      | some tool => requiresCleanTool tool toolArgs
      | none => false
    | none => false
  | _ => false

private def admitTrackedHelper (requireClean : Bool) : IO System.FilePath := do
  let topOut ← IO.Process.output {
    cmd := "git", args := #["--no-optional-locks", "-C", ".", "rev-parse", "--show-toplevel"],
    stdin := .null }
  unless topOut.exitCode == 0 do
    throw (IO.userError s!"git rev-parse --show-toplevel failed: {topOut.stderr}")
  let prefixOut ← IO.Process.output {
    cmd := "git", args := #["--no-optional-locks", "-C", ".", "rev-parse", "--show-prefix"],
    stdin := .null }
  unless prefixOut.exitCode == 0 do
    throw (IO.userError s!"git rev-parse --show-prefix failed: {prefixOut.stderr}")
  unless stripNewline prefixOut.stdout == "lean/" do
    throw (IO.userError "unexpected git prefix in lean directory")
  let repoRoot := System.FilePath.mk (stripNewline topOut.stdout)
  unless (← IO.FS.realPath (repoRoot / "lean")) == (← IO.FS.realPath ".") do
    throw (IO.userError "git root mismatch in lean directory")
  let scriptsMeta ← (repoRoot / "scripts").symlinkMetadata
  unless scriptsMeta.type == .dir do
    throw (IO.userError "scripts is not a real directory")
  let helper := repoRoot / "scripts/tracked-files.sh"
  let helperMeta ← helper.symlinkMetadata
  unless helperMeta.type == .file do
    throw (IO.userError "scripts/tracked-files.sh is not a regular file")
  let stageOut ← IO.Process.output {
    cmd := "git",
    args := #["--no-optional-locks", "--literal-pathspecs", "-C", repoRoot.toString,
      "-c", "core.quotePath=false", "ls-files", "--stage", "-z", "--", "scripts/tracked-files.sh"],
    stdin := .null }
  unless stageOut.exitCode == 0 do
    throw (IO.userError s!"git ls-files failed for scripts/tracked-files.sh: {stageOut.stderr}")
  let records := (stageOut.stdout.splitOn (String.singleton (Char.ofNat 0))).filter (!·.isEmpty)
  let [record] := records | throw (IO.userError "scripts/tracked-files.sh is not tracked")
  let [metaPart, path] := record.splitOn "\t"
    | throw (IO.userError s!"malformed git ls-files record: {record}")
  let [mode, oid, stage] := metaPart.splitOn " "
    | throw (IO.userError s!"malformed git ls-files metadata: {metaPart}")
  unless (mode == "100644" || mode == "100755") && stage == "0" &&
      path == "scripts/tracked-files.sh" && isHexOid oid do
    throw (IO.userError "scripts/tracked-files.sh is not a stage-0 tracked regular file")
  if requireClean then
    let headOut ← IO.Process.output {
      cmd := "git", args := #["--no-optional-locks", "-C", repoRoot.toString,
        "rev-parse", "--verify", "-q", "HEAD"], stdin := .null }
    unless headOut.exitCode == 0 do
      throw (IO.userError "HEAD commit is unavailable")
    let cachedOut ← IO.Process.output {
      cmd := "git", args := #["--no-optional-locks", "-C", repoRoot.toString,
        "diff-index", "--cached", "--quiet", "--ignore-submodules=none", "HEAD", "--",
        "scripts/tracked-files.sh"], stdin := .null }
    unless cachedOut.exitCode == 0 do
      throw (IO.userError "scripts/tracked-files.sh has staged changes differing from HEAD")
    let wtOut ← IO.Process.output {
      cmd := "git", args := #["--no-optional-locks", "-C", repoRoot.toString,
        "-c", "core.symlinks=true", "-c", "core.fsmonitor=false",
        "diff", "--no-ext-diff", "--no-textconv", "--quiet", "--ignore-submodules=none",
        "HEAD", "--", "scripts/tracked-files.sh"], stdin := .null }
    unless wtOut.exitCode == 0 do
      throw (IO.userError "scripts/tracked-files.sh has working-copy changes differing from HEAD")
    let flagOut ← IO.Process.output {
      cmd := "git", args := #["--no-optional-locks", "--literal-pathspecs", "-C", repoRoot.toString,
        "-c", "core.quotePath=false", "ls-files", "-v", "-z", "--", "scripts/tracked-files.sh"],
      stdin := .null }
    let vrecords := (flagOut.stdout.splitOn (String.singleton (Char.ofNat 0))).filter (!·.isEmpty)
    unless flagOut.exitCode == 0 && vrecords == ["H scripts/tracked-files.sh"] do
      throw (IO.userError "scripts/tracked-files.sh has non-clean Git index flags")
  return repoRoot

private def syncTrackedConfigTrace (requireClean : Bool) : IO Unit := do
  let repoRoot ← admitTrackedHelper requireClean
  let helper := repoRoot / "scripts/tracked-files.sh"
  let helperArgs := if requireClean then
    #["sync-config", "--clean", repoRoot.toString]
  else
    #["sync-config", repoRoot.toString]
  let out ← IO.Process.output { cmd := helper.toString, args := helperArgs, stdin := .null }
  unless out.exitCode == 0 do
    throw (IO.userError (out.stderr ++ out.stdout).trimAscii.toString)

private def byteHex (b : UInt8) : String :=
  let digits := "0123456789abcdef".toList
  let hi := digits[(b >>> 4).toNat]?.getD '0'
  let lo := digits[(b &&& 0x0f).toNat]?.getD '0'
  String.ofList [hi, lo]

private def randomHex8 : IO String := do
  let bytes ← IO.getRandomBytes 8
  let mut out := ""
  for b in bytes.data do
    out := out ++ byteHex b
  return out

private def writeFileAtomicExclusive (path : System.FilePath) (text : String) : IO Unit := do
  let pid ← IO.Process.getPID
  for _ in [:16] do
    let suffix ← randomHex8
    let tmp : System.FilePath := s!"{path}.{pid}.{suffix}.tmp"
    let handle? ← try some <$> IO.FS.Handle.mk tmp .writeNew catch error =>
      if error matches .alreadyExists .. then pure none else throw error
    if let some h := handle? then
      try
        h.putStr text
        h.flush
        IO.FS.rename tmp path
      catch error =>
        try IO.FS.removeFile tmp catch _ => pure ()
        throw error
      return
  throw (IO.userError s!"unable to allocate exclusive temporary file for {path}")

def run (args : List String) : IO UInt32 := do
  validateCallerArgs args
  let cleanHead := requiresCleanHead args
  let elabTask ← IO.asTask (prio := .dedicated) silentElaboration
  let (contents, available) ← try
    syncTrackedConfigTrace cleanHead
    overrides
  catch error =>
    let _ := elabTask.get
    throw error
  IO.ofExcept elabTask.get
  let path : System.FilePath := ".lake/acorn-path-packages.json"
  if available then
    let text := contents.compress ++ "\n"
    let current ← try some <$> IO.FS.readFile path catch _ => pure none
    unless current == some text do
      writeFileAtomicExclusive path text
  let ready ← if available then dependencyImportsBuilt path else pure false
  if args == ["provision-status"] then return if ready then 0 else 2
  unless ready do
    throw (IO.userError "missing pinned dependencies; scripts/start.sh --prepare-only provisions them, and in work on a change to Acorn, CONTRIBUTING.md (\"Running a program\") states the conditions for running it")
  let child ← IO.Process.spawn (lake path args.toArray)
  child.wait

end AcornBootstrap

def main (args : List String) : IO UInt32 := do
  try AcornBootstrap.run args catch error =>
    IO.eprintln s!"offline Lake: {error}"
    return 1
