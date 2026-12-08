module

public import Acorn.Host.Viewer.Line
public import Std.Sync.Mutex

public section

namespace Acorn.Host.Viewer

inductive RunFile where
  | weights
  | state
  | stateTemporary
  | log
  | previousLog
  | explored
  | exploredTemporary
  deriving DecidableEq, BEq

def RunFile.name : RunFile → String
  | .weights => "weights.ckpt"
  | .state => "state.json"
  | .stateTemporary => "state.json.tmp"
  | .log => "core.log"
  | .previousLog => "core.log.1"
  | .explored => "explored.map"
  | .exploredTemporary => "explored.map.tmp"

@[expose] def ownerDirRights : IO.FileRight :=
  { user := { read := true, write := true, execution := true } }

@[expose] def ownerFileRights : IO.FileRight :=
  { user := { read := true, write := true } }

@[expose] def admitRegularFileType : IO.FS.FileType → Bool
  | .file => true
  | _ => false

@[expose] def admitRealDirType : IO.FS.FileType → Bool
  | .dir => true
  | _ => false

@[expose] def stripTrailingSlashesChars (chars : List Char) : List Char :=
  (chars.reverse.dropWhile (· == '/')).reverse

@[expose] def hasDotLeaf (chars : List Char) : Bool :=
  match chars.reverse with
  | '.' :: [] => true
  | '.' :: '/' :: _ => true
  | '.' :: '.' :: [] => true
  | '.' :: '.' :: '/' :: _ => true
  | _ => false

@[expose] def normalizeRunDirPath (raw : String) : Except String System.FilePath :=
  let chars := raw.toList
  if chars.isEmpty then .error "run directory path is empty"
  else if chars.any (· == Char.ofNat 0) then .error "run directory path contains NUL byte"
  else
    let stripped := stripTrailingSlashesChars chars
    if stripped.isEmpty then .error "filesystem root cannot be a run directory"
    else if hasDotLeaf stripped then .error "run directory path must not end with . or .."
    else .ok ⟨String.ofList stripped⟩

@[expose] def strayCheckpointEligible (cwd runRoot : System.FilePath) : Bool :=
  runRoot.toString == (cwd / "acorn-run").toString

private def symlinkMetadata? (path : System.FilePath) : IO (Option IO.FS.Metadata) :=
  try pure (some (← path.symlinkMetadata))
  catch error =>
    match error with
    | .noFileOrDirectory _ _ _ => pure none
    | _ => throw error

private def ensureParentDirRestricted : Nat → System.FilePath → IO Unit
  | 0, _ => throw (IO.userError "run directory path depth exceeds limit")
  | fuel + 1, dir => do
    match ← symlinkMetadata? dir with
    | some _ =>
      let resolved ← dir.metadata
      unless admitRealDirType resolved.type do
        throw (IO.userError s!"run directory parent is not a directory: {dir}")
    | none =>
      if let some parent := dir.parent then
        if parent != dir then
          ensureParentDirRestricted fuel parent
      IO.FS.createDir dir
      try
        IO.setAccessRights dir ownerDirRights
      catch error =>
        try IO.FS.removeDir dir catch _ => pure ()
        throw error

structure RunDirectory where
  private mk ::
  private root : System.FilePath
  private archiveRoot : System.FilePath
  private process : UInt32
  private sequence : Std.Mutex UInt64
  private operations : Std.Mutex (Option System.FilePath)

def RunDirectory.open (path : System.FilePath) : IO RunDirectory := do
  let normPath ← match normalizeRunDirPath path.toString with
    | .ok p => pure p
    | .error reason => throw (IO.userError reason)
  match ← symlinkMetadata? normPath with
  | some metadata =>
    unless admitRealDirType metadata.type do
      throw (IO.userError "run directory must be a real directory")
    IO.setAccessRights normPath ownerDirRights
  | none =>
    if let some parent := normPath.parent then
      if parent != normPath then
        ensureParentDirRestricted 256 parent
    IO.FS.createDir normPath
    try
      IO.setAccessRights normPath ownerDirRights
    catch error =>
      try IO.FS.removeDir normPath catch _ => pure ()
      throw error
  let afterMeta ← normPath.symlinkMetadata
  unless admitRealDirType afterMeta.type do
    throw (IO.userError "run directory must be a real directory")
  let root ← IO.FS.realPath normPath
  let rootMeta ← root.symlinkMetadata
  unless admitRealDirType rootMeta.type do
    throw (IO.userError "resolved run directory is not a real directory")
  let some parent := root.parent | throw (IO.userError "run directory needs a parent")
  let some name := root.fileName | throw (IO.userError "filesystem root cannot be a run directory")
  return ⟨root, parent / (name ++ ".archive"), ← IO.Process.getPID,
    ← Std.Mutex.new 0, ← Std.Mutex.new none⟩

def RunDirectory.rootPath (directory : RunDirectory) : System.FilePath := directory.root

def RunDirectory.path (directory : RunDirectory) (file : RunFile) : System.FilePath :=
  directory.root / file.name

def RunDirectory.openRead (directory : RunDirectory) (file : RunFile) : IO IO.FS.Handle := do
  let target := directory.path file
  let metadata ← target.symlinkMetadata
  unless admitRegularFileType metadata.type do
    throw (IO.userError s!"{file.name} is not a regular file")
  IO.FS.Handle.mk target .read

def RunDirectory.adoptStrayCheckpoint (directory : RunDirectory) : IO Bool :=
  directory.operations.atomically do
    if (← get).isSome then throw (IO.userError "retired run cannot adopt a checkpoint")
    let cwd ← IO.FS.realPath "."
    unless strayCheckpointEligible cwd directory.root do return false
    let destination := directory.path .weights
    let destinationExists ← (symlinkMetadata? destination).map Option.isSome
    if destinationExists then return false
    let stray := cwd / "acorn-weights.ckpt"
    let some metadata ← symlinkMetadata? stray | return false
    unless admitRegularFileType metadata.type do
      throw (IO.userError "legacy checkpoint is not a regular file")
    IO.FS.rename stray destination
    let adoptedMeta ← destination.symlinkMetadata
    unless admitRegularFileType adoptedMeta.type do
      throw (IO.userError "adopted checkpoint is not a regular file")
    IO.setAccessRights destination ownerFileRights
    return true

private def RunDirectory.next (directory : RunDirectory) : BaseIO UInt64 :=
  directory.sequence.atomically do
    let sequence ← get
    set (sequence + 1)
    return sequence

private def RunDirectory.reserveTemporary (directory : RunDirectory) (file : RunFile) :
    Nat → IO (System.FilePath × IO.FS.Handle)
  | 0 => throw (IO.userError "viewer temporary names exhausted")
  | remaining + 1 => do
    let sequence ← directory.next
    let path := directory.root / s!"{file.name}.{directory.process}-{sequence}.tmp"
    try
      return (path, ← IO.FS.Handle.mk path .writeNew)
    catch error =>
      match error with
      | .alreadyExists _ _ _ => directory.reserveTemporary file remaining
      | _ => throw error

def RunDirectory.publishBytes (directory : RunDirectory) (file : RunFile) (bytes : ByteArray) : IO Unit :=
  directory.operations.atomically do
    if let some archive := ← get then
      throw (IO.userError s!"run-directory owner retired into {archive}")
    let (temporary, handle) ← directory.reserveTemporary file 64
    try
      IO.setAccessRights temporary ownerFileRights
      handle.write bytes
      handle.flush
      IO.FS.rename temporary (directory.path file)
    catch error =>
      try IO.FS.removeFile temporary catch _ => pure ()
      throw error

def logCapacity : Nat := 4 * 1024 * 1024

def RunDirectory.appendLog (directory : RunDirectory) (line : LineBytes) : IO Unit :=
  directory.operations.atomically do
    if let some archive := ← get then
      throw (IO.userError s!"run-directory owner retired into {archive}")
    let logPath := directory.path .log
    let existing? ← symlinkMetadata? logPath
    let mut rotated := false
    let mut size := 0
    if let some metadata := existing? then
      unless admitRegularFileType metadata.type do
        throw (IO.userError "core.log is not a regular file")
      size := metadata.byteSize.toNat
    if size ≥ logCapacity then
      let prevPath := directory.path .previousLog
      if let some prevMeta ← symlinkMetadata? prevPath then
        unless admitRegularFileType prevMeta.type do
          throw (IO.userError "core.log.1 is not a regular file")
      IO.setAccessRights logPath ownerFileRights
      IO.FS.rename logPath prevPath
      rotated := true
    if existing?.isNone || rotated then
      let handle ← IO.FS.Handle.mk logPath .writeNew
      try
        IO.setAccessRights logPath ownerFileRights
      catch error =>
        try IO.FS.removeFile logPath catch _ => pure ()
        throw error
      handle.write line.bytes
      handle.write ⟨#[10]⟩
      handle.flush
    else
      let metadata ← logPath.symlinkMetadata
      unless admitRegularFileType metadata.type do
        throw (IO.userError "core.log is not a regular file")
      IO.setAccessRights logPath ownerFileRights
      let handle ← IO.FS.Handle.mk logPath .append
      handle.write line.bytes
      handle.write ⟨#[10]⟩
      handle.flush

theorem log_append_bound (prior : Nat) (line : LineBytes) (room : prior < logCapacity) :
    prior + line.bytes.size + 1 ≤ logCapacity + lineCapacity := by
  have := line.bounded
  omega

inductive ArchiveResult where
  | unchanged (reason : String)
  | moved (archive : System.FilePath) (reason : String)
  | ready (archive : System.FilePath)

private def RunDirectory.reserveArchive (directory : RunDirectory) (stamp : UInt64) :
    Nat → IO System.FilePath
  | 0 => throw (IO.userError "archive names exhausted")
  | attempts + 1 => do
    let destination := directory.archiveRoot / s!"{stamp}-{attempts}"
    let created ← try
        IO.FS.createDir destination
        pure true
      catch error =>
        match error with
        | .alreadyExists _ _ _ => pure false
        | _ => throw error
    if created then
      try
        IO.setAccessRights destination ownerDirRights
      catch error =>
        try IO.FS.removeDir destination catch _ => pure ()
        throw error
      return destination
    else
      directory.reserveArchive stamp attempts

private def RunDirectory.archiveLocked (directory : RunDirectory) (stamp : UInt64) : IO ArchiveResult := do
  let destination ← try
      let rootMeta ← directory.root.symlinkMetadata
      unless admitRealDirType rootMeta.type do
        throw (IO.userError "run directory is not a real directory")
      match ← symlinkMetadata? directory.archiveRoot with
      | some archiveMeta =>
        unless admitRealDirType archiveMeta.type do
          throw (IO.userError "archive root is not a real directory")
        IO.setAccessRights directory.archiveRoot ownerDirRights
      | none =>
        IO.FS.createDir directory.archiveRoot
        try
          IO.setAccessRights directory.archiveRoot ownerDirRights
        catch error =>
          try IO.FS.removeDir directory.archiveRoot catch _ => pure ()
          throw error
      directory.reserveArchive stamp 64
    catch error => return .unchanged error.toString
  try
    IO.FS.rename directory.root destination
  catch error =>
    let cleanup ← try
        IO.FS.removeDir destination
        pure ""
      catch cleanup => pure s!"; empty reservation remains at {destination}: {cleanup}"
    return .unchanged (error.toString ++ cleanup)
  try
    IO.FS.createDir directory.root
    IO.setAccessRights directory.root ownerDirRights
    return .ready destination
  catch error =>
    return .moved destination error.toString

def RunDirectory.archive (directory : RunDirectory) (stamp : UInt64) : IO ArchiveResult :=
  directory.operations.atomically do
    if let some archive := ← get then
      return .moved archive "run-directory owner already retired"
    let result ← directory.archiveLocked stamp
    match result with
    | .unchanged _ => pure ()
    | .moved archive _ | .ready archive => set (some archive)
    return result

private def entropyBytes (handle : IO.FS.Handle) (remaining : Nat) (bytes : ByteArray) : IO ByteArray := do
  if remaining = 0 then return bytes
  let chunk ← handle.read remaining.toUSize
  if _empty : chunk.size = 0 then throw (IO.userError "OS entropy source ended")
  else if _fits : chunk.size ≤ remaining then
    entropyBytes handle (remaining - chunk.size) (bytes ++ chunk)
  else throw (IO.userError "OS entropy read exceeded its request")
termination_by remaining

def mintControlToken : IO String := do
  let handle ← IO.FS.Handle.mk "/dev/urandom" .read
  let bytes ← entropyBytes handle 16 ByteArray.empty
  let digit := fun (n : Nat) => Char.ofNat (if n < 10 then 48 + n else 87 + n)
  return String.ofList (bytes.data.toList.flatMap fun byte =>
    [digit (byte.toNat / 16), digit (byte.toNat % 16)])

theorem ownerDirRights_spec :
    ownerDirRights.user = { read := true, write := true, execution := true } ∧
    ownerDirRights.group = { read := false, write := false, execution := false } ∧
    ownerDirRights.other = { read := false, write := false, execution := false } :=
  ⟨rfl, rfl, rfl⟩

theorem ownerFileRights_spec :
    ownerFileRights.user = { read := true, write := true, execution := false } ∧
    ownerFileRights.group = { read := false, write := false, execution := false } ∧
    ownerFileRights.other = { read := false, write := false, execution := false } :=
  ⟨rfl, rfl, rfl⟩

theorem admitRegularFileType_iff (kind : IO.FS.FileType) :
    admitRegularFileType kind = true ↔ kind = .file := by
  cases kind <;> simp [admitRegularFileType]

theorem admitRealDirType_iff (kind : IO.FS.FileType) :
    admitRealDirType kind = true ↔ kind = .dir := by
  cases kind <;> simp [admitRealDirType]

theorem admitViewerFileTypes_refuses_symlinks_and_special :
    admitRegularFileType .symlink = false ∧
    admitRegularFileType .dir = false ∧
    admitRegularFileType .other = false ∧
    admitRealDirType .symlink = false ∧
    admitRealDirType .file = false ∧
    admitRealDirType .other = false :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem dropWhile_head?_false (p : Char → Bool) :
    ∀ (xs : List Char) {c : Char}, (xs.dropWhile p).head? = some c → p c = false
  | [], _, h => nomatch h
  | x :: xs, c, h => by
    unfold List.dropWhile at h
    cases hpx : p x with
    | true =>
      rw [hpx] at h
      exact dropWhile_head?_false p xs h
    | false =>
      rw [hpx] at h
      simp only [List.head?_cons, Option.some.injEq] at h
      subst h
      exact hpx

private theorem mem_replicate_eq {k : Nat} {a c : Char} (h : c ∈ List.replicate k a) : c = a := by
  induction k with
  | zero => exact nomatch h
  | succ k ih =>
    cases List.mem_cons.mp h with
    | inl hEq => exact hEq
    | inr hTail => exact ih hTail

private theorem dropWhile_decompose_slashes :
    ∀ (xs : List Char), ∃ k : Nat, xs = List.replicate k '/' ++ xs.dropWhile (· == '/')
  | [] => ⟨0, rfl⟩
  | x :: xs => by
    unfold List.dropWhile
    cases hx : (x == '/') with
    | true =>
      have hxEq : x = '/' := beq_iff_eq.mp hx
      subst hxEq
      obtain ⟨k, hk⟩ := dropWhile_decompose_slashes xs
      refine ⟨k + 1, ?_⟩
      rw [List.replicate_succ, List.cons_append]
      exact congrArg ('/' :: ·) hk
    | false =>
      exact ⟨0, rfl⟩

private theorem dropWhile_replicate_slashes_append (k : Nat) (ys : List Char) :
    (List.replicate k '/' ++ ys).dropWhile (· == '/') = ys.dropWhile (· == '/') := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [List.replicate_succ, List.cons_append, List.dropWhile_cons, beq_self_eq_true,
      ↓reduceIte]
    exact ih

private theorem dropWhile_slashes_eq_self {ys : List Char} (hHead : ys.head? ≠ some '/') :
    ys.dropWhile (· == '/') = ys := by
  cases ys with
  | nil => rfl
  | cons c cs =>
    have hNe : c ≠ '/' := fun h => hHead (by simp [h])
    cases hEq : (c == '/') with
    | false =>
      unfold List.dropWhile
      rw [hEq]
    | true =>
      exact absurd (beq_iff_eq.mp hEq) hNe

theorem stripTrailingSlashesChars_no_trailing_slash (cs : List Char) :
    (stripTrailingSlashesChars cs).getLast? ≠ some '/' := by
  unfold stripTrailingSlashesChars
  rw [List.getLast?_reverse]
  intro h
  have hf := dropWhile_head?_false (· == '/') cs.reverse h
  exact absurd hf (by decide)

theorem stripTrailingSlashesChars_decompose (cs : List Char) :
    ∃ k : Nat, cs = stripTrailingSlashesChars cs ++ List.replicate k '/' := by
  obtain ⟨k, hk⟩ := dropWhile_decompose_slashes cs.reverse
  refine ⟨k, ?_⟩
  have hRev := congrArg List.reverse hk
  rw [List.reverse_reverse, List.reverse_append, List.reverse_replicate] at hRev
  exact hRev

theorem stripTrailingSlashesChars_append_slashes (base : List Char) (k : Nat)
    (hLast : base.getLast? ≠ some '/') :
    stripTrailingSlashesChars (base ++ List.replicate k '/') = base := by
  unfold stripTrailingSlashesChars
  rw [List.reverse_append, List.reverse_replicate, dropWhile_replicate_slashes_append]
  have hHead : base.reverse.head? ≠ some '/' := by
    rw [← List.getLast?_reverse, List.reverse_reverse]
    exact hLast
  rw [dropWhile_slashes_eq_self hHead, List.reverse_reverse]

theorem stripTrailingSlashesChars_eq_nil_iff (cs : List Char) :
    stripTrailingSlashesChars cs = [] ↔ ∀ c ∈ cs, c = '/' := by
  constructor
  · intro hNil c hMem
    obtain ⟨k, hk⟩ := stripTrailingSlashesChars_decompose cs
    rw [hNil, List.nil_append] at hk
    rw [hk] at hMem
    exact mem_replicate_eq hMem
  · intro hAll
    have hRev : ∀ c ∈ cs.reverse, c = '/' := fun c hc => hAll c (List.mem_reverse.mp hc)
    have hDrop : ∀ xs : List Char, (∀ c ∈ xs, c = '/') → xs.dropWhile (· == '/') = [] := by
      intro xs
      induction xs with
      | nil => intro _; rfl
      | cons x xs ih =>
        intro h
        have hx : x = '/' := h x List.mem_cons_self
        subst hx
        unfold List.dropWhile
        exact ih (fun c hc => h c (List.mem_cons_of_mem '/' hc))
    unfold stripTrailingSlashesChars
    rw [hDrop cs.reverse hRev]
    rfl

theorem hasDotLeaf_iff (cs : List Char) :
    hasDotLeaf cs = true ↔
      cs = ['.'] ∨ cs = ['.', '.'] ∨
        ∃ pre, cs = pre ++ ['/', '.'] ∨ cs = pre ++ ['/', '.', '.'] := by
  constructor
  · intro h
    unfold hasDotLeaf at h
    split at h
    · rename_i hr
      left
      have := congrArg List.reverse hr
      simpa using this
    · rename_i rest hr
      right; right
      refine ⟨rest.reverse, Or.inl ?_⟩
      have := congrArg List.reverse hr
      simpa using this
    · rename_i hr
      right; left
      have := congrArg List.reverse hr
      simpa using this
    · rename_i rest hr
      right; right
      refine ⟨rest.reverse, Or.inr ?_⟩
      have := congrArg List.reverse hr
      simpa using this
    · exact nomatch h
  · rintro (rfl | rfl | ⟨pre, rfl | rfl⟩)
    · rfl
    · rfl
    · unfold hasDotLeaf
      rw [List.reverse_append]
      rfl
    · unfold hasDotLeaf
      rw [List.reverse_append]
      rfl

theorem normalizeRunDirPath_ok_iff (raw : String) (p : System.FilePath) :
    normalizeRunDirPath raw = .ok p ↔
      (∃ k : Nat, raw.toList = p.toString.toList ++ List.replicate k '/') ∧
      p.toString.toList ≠ [] ∧
      p.toString.toList.getLast? ≠ some '/' ∧
      Char.ofNat 0 ∉ p.toString.toList ∧
      p.toString.toList ≠ ['.'] ∧
      p.toString.toList ≠ ['.', '.'] ∧
      (∀ pre, p.toString.toList ≠ pre ++ ['/', '.'] ∧
        p.toString.toList ≠ pre ++ ['/', '.', '.']) := by
  constructor
  · intro h
    unfold normalizeRunDirPath at h
    dsimp only at h
    split at h
    · exact nomatch h
    · split at h
      · exact nomatch h
      · rename_i _ hNoNul
        split at h
        · exact nomatch h
        · rename_i hStrippedNonEmpty
          split at h
          · exact nomatch h
          · rename_i hNoDot
            have hp := Except.ok.inj h
            subst hp
            have hList :
                (System.FilePath.mk (String.ofList (stripTrailingSlashesChars raw.toList))).toString.toList =
                  stripTrailingSlashesChars raw.toList := String.toList_ofList
            rw [hList]
            refine ⟨stripTrailingSlashesChars_decompose raw.toList, ?_,
              stripTrailingSlashesChars_no_trailing_slash raw.toList, ?_, ?_, ?_, ?_⟩
            · intro hNil
              rw [hNil] at hStrippedNonEmpty
              exact hStrippedNonEmpty rfl
            · intro hMem
              obtain ⟨k, hk⟩ := stripTrailingSlashesChars_decompose raw.toList
              have hMemOrig : Char.ofNat 0 ∈ raw.toList := by
                rw [hk]
                exact List.mem_append_left _ hMem
              have hAny : raw.toList.any (· == Char.ofNat 0) = true :=
                List.any_eq_true.mpr ⟨Char.ofNat 0, hMemOrig, by decide⟩
              exact hNoNul hAny
            · intro hEq
              exact hNoDot ((hasDotLeaf_iff _).mpr (Or.inl hEq))
            · intro hEq
              exact hNoDot ((hasDotLeaf_iff _).mpr (Or.inr (Or.inl hEq)))
            · intro pre
              exact ⟨fun hEq => hNoDot ((hasDotLeaf_iff _).mpr (Or.inr (Or.inr ⟨pre, Or.inl hEq⟩))),
                fun hEq => hNoDot ((hasDotLeaf_iff _).mpr (Or.inr (Or.inr ⟨pre, Or.inr hEq⟩)))⟩
  · rintro ⟨⟨k, hk⟩, hNonEmpty, hNoSlash, hNoNul, hNotDot, hNotDotDot, hNotSlashDot⟩
    have hRawNonEmpty : raw.toList.isEmpty = false := by
      cases hRaw : raw.toList with
      | nil =>
        rw [hRaw] at hk
        cases hP : p.toString.toList with
        | nil => exact absurd hP hNonEmpty
        | cons _ _ =>
          rw [hP] at hk
          exact nomatch hk
      | cons _ _ => rfl
    have hRawNoNul : raw.toList.any (· == Char.ofNat 0) = false := by
      cases hAny : raw.toList.any (· == Char.ofNat 0) with
      | false => rfl
      | true =>
        obtain ⟨c, hMem, hEq⟩ := List.any_eq_true.mp hAny
        have hc : c = Char.ofNat 0 := beq_iff_eq.mp hEq
        subst hc
        rw [hk] at hMem
        cases List.mem_append.mp hMem with
        | inl hInP => exact absurd hInP hNoNul
        | inr hInRep => exact absurd (mem_replicate_eq hInRep) (by decide)
    have hStripped : stripTrailingSlashesChars raw.toList = p.toString.toList := by
      rw [hk]
      exact stripTrailingSlashesChars_append_slashes p.toString.toList k hNoSlash
    have hStrippedNonEmpty : (stripTrailingSlashesChars raw.toList).isEmpty = false := by
      rw [hStripped]
      cases hP : p.toString.toList with
      | nil => exact absurd hP hNonEmpty
      | cons _ _ => rfl
    have hNoDot : hasDotLeaf (stripTrailingSlashesChars raw.toList) = false := by
      rw [hStripped]
      cases hDot : hasDotLeaf p.toString.toList with
      | false => rfl
      | true =>
        rcases (hasDotLeaf_iff p.toString.toList).mp hDot with h1 | h2 | ⟨pre, h3 | h4⟩
        · exact absurd h1 hNotDot
        · exact absurd h2 hNotDotDot
        · exact absurd h3 (hNotSlashDot pre).1
        · exact absurd h4 (hNotSlashDot pre).2
    unfold normalizeRunDirPath
    dsimp only
    rw [hRawNonEmpty, hRawNoNul, hStrippedNonEmpty, hNoDot]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hStripped, String.ofList_toList]

theorem normalizeRunDirPath_error_iff (raw : String) :
    (∃ reason, normalizeRunDirPath raw = .error reason) ↔
      (∀ c ∈ raw.toList, c = '/') ∨
      Char.ofNat 0 ∈ raw.toList ∨
      ∃ k : Nat,
        raw.toList = ['.'] ++ List.replicate k '/' ∨
        raw.toList = ['.', '.'] ++ List.replicate k '/' ∨
        ∃ pre,
          raw.toList = pre ++ ['/', '.'] ++ List.replicate k '/' ∨
          raw.toList = pre ++ ['/', '.', '.'] ++ List.replicate k '/' := by
  constructor
  · rintro ⟨reason, hErr⟩
    unfold normalizeRunDirPath at hErr
    dsimp only at hErr
    split at hErr
    · rename_i hEmpty
      left
      intro c hMem
      cases hRaw : raw.toList with
      | nil =>
        rw [hRaw] at hMem
        exact nomatch hMem
      | cons _ _ =>
        rw [hRaw] at hEmpty
        exact nomatch hEmpty
    · split at hErr
      · rename_i _ hAny
        obtain ⟨c, hMem, hEq⟩ := List.any_eq_true.mp hAny
        have hc : c = Char.ofNat 0 := beq_iff_eq.mp hEq
        subst hc
        exact Or.inr (Or.inl hMem)
      · split at hErr
        · rename_i _ _ hStrippedEmpty
          have hNil : stripTrailingSlashesChars raw.toList = [] := by
            cases hS : stripTrailingSlashesChars raw.toList with
            | nil => rfl
            | cons _ _ =>
              rw [hS] at hStrippedEmpty
              exact nomatch hStrippedEmpty
          exact Or.inl ((stripTrailingSlashesChars_eq_nil_iff raw.toList).mp hNil)
        · split at hErr
          · rename_i _ _ _ hDot
            obtain ⟨k, hk⟩ := stripTrailingSlashesChars_decompose raw.toList
            right; right
            refine ⟨k, ?_⟩
            rcases (hasDotLeaf_iff _).mp hDot with h1 | h2 | ⟨pre, h3 | h4⟩
            · left
              rw [← h1]
              exact hk
            · right; left
              rw [← h2]
              exact hk
            · right; right
              exact ⟨pre, Or.inl (by rw [← h3]; exact hk)⟩
            · right; right
              exact ⟨pre, Or.inr (by rw [← h4]; exact hk)⟩
          · exact nomatch hErr
  · intro hBad
    cases hRes : normalizeRunDirPath raw with
    | error reason => exact ⟨reason, rfl⟩
    | ok p =>
      exfalso
      obtain ⟨⟨k, hk⟩, hNonEmpty, hNoSlash, hNoNul, hNotDot, hNotDotDot, hNotSlashDot⟩ :=
        (normalizeRunDirPath_ok_iff raw p).mp hRes
      have hStrippedP : stripTrailingSlashesChars raw.toList = p.toString.toList := by
        rw [hk]
        exact stripTrailingSlashesChars_append_slashes p.toString.toList k hNoSlash
      rcases hBad with hAllSlash | hNul | ⟨m, hDot⟩
      · have hNil := (stripTrailingSlashesChars_eq_nil_iff raw.toList).mpr hAllSlash
        rw [hStrippedP] at hNil
        exact hNonEmpty hNil
      · rw [hk] at hNul
        cases List.mem_append.mp hNul with
        | inl hInP => exact hNoNul hInP
        | inr hInRep => exact absurd (mem_replicate_eq hInRep) (by decide)
      · rcases hDot with h1 | h2 | ⟨pre, h3 | h4⟩
        · have hEq : stripTrailingSlashesChars raw.toList = ['.'] := by
            rw [h1]
            exact stripTrailingSlashesChars_append_slashes ['.'] m (by decide)
          rw [hStrippedP] at hEq
          exact hNotDot hEq
        · have hEq : stripTrailingSlashesChars raw.toList = ['.', '.'] := by
            rw [h2]
            exact stripTrailingSlashesChars_append_slashes ['.', '.'] m (by decide)
          rw [hStrippedP] at hEq
          exact hNotDotDot hEq
        · have hLast : (pre ++ ['/', '.']).getLast? ≠ some '/' := by
            rw [← List.reverse_reverse (pre ++ ['/', '.']), List.getLast?_reverse,
              List.reverse_append]
            change some '.' ≠ some '/'
            decide
          have hEq : stripTrailingSlashesChars raw.toList = pre ++ ['/', '.'] := by
            rw [h3]
            exact stripTrailingSlashesChars_append_slashes (pre ++ ['/', '.']) m hLast
          rw [hStrippedP] at hEq
          exact (hNotSlashDot pre).1 hEq
        · have hLast : (pre ++ ['/', '.', '.']).getLast? ≠ some '/' := by
            rw [← List.reverse_reverse (pre ++ ['/', '.', '.']), List.getLast?_reverse,
              List.reverse_append]
            change some '.' ≠ some '/'
            decide
          have hEq : stripTrailingSlashesChars raw.toList = pre ++ ['/', '.', '.'] := by
            rw [h4]
            exact stripTrailingSlashesChars_append_slashes (pre ++ ['/', '.', '.']) m hLast
          rw [hStrippedP] at hEq
          exact (hNotSlashDot pre).2 hEq

theorem normalizeRunDirPath_invariants (raw : String) (p : System.FilePath)
    (h : normalizeRunDirPath raw = .ok p) :
    p.toString.toList ≠ [] ∧
    p.toString.toList.getLast? ≠ some '/' ∧
    Char.ofNat 0 ∉ p.toString.toList ∧
    hasDotLeaf p.toString.toList = false := by
  obtain ⟨_, hNonEmpty, hNoSlash, hNoNul, hNotDot, hNotDotDot, hNotSlashDot⟩ :=
    (normalizeRunDirPath_ok_iff raw p).mp h
  refine ⟨hNonEmpty, hNoSlash, hNoNul, ?_⟩
  cases hDot : hasDotLeaf p.toString.toList with
  | false => rfl
  | true =>
    rcases (hasDotLeaf_iff p.toString.toList).mp hDot with h1 | h2 | ⟨pre, h3 | h4⟩
    · exact absurd h1 hNotDot
    · exact absurd h2 hNotDotDot
    · exact absurd h3 (hNotSlashDot pre).1
    · exact absurd h4 (hNotSlashDot pre).2

theorem strayCheckpointEligible_iff (cwd runRoot : System.FilePath) :
    strayCheckpointEligible cwd runRoot = true ↔ runRoot = cwd / "acorn-run" := by
  unfold strayCheckpointEligible
  cases runRoot with
  | mk r =>
    cases hTarget : cwd / "acorn-run" with
    | mk t =>
      simp only [System.FilePath.mk.injEq, beq_iff_eq]

theorem strayCheckpointEligible_other_false (cwd runRoot : System.FilePath)
    (h : runRoot ≠ cwd / "acorn-run") :
    strayCheckpointEligible cwd runRoot = false := by
  cases hElig : strayCheckpointEligible cwd runRoot with
  | false => rfl
  | true => exact absurd ((strayCheckpointEligible_iff cwd runRoot).mp hElig) h

end Acorn.Host.Viewer
