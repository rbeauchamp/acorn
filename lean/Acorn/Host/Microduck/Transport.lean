module

public import Std.Sync.Mutex
public import Acorn.Host.Microduck.Loop
public import Acorn.Host.Forever
public import Acorn.Host.Telemetry.Line

public section

namespace Acorn.Host.Microduck

@[expose] def heardCapacity : Nat := 1024

structure HeardQueue where
  lines : Array String
  bounded : lines.size ≤ heardCapacity
  dropped : Nat
  oversized : Nat

@[expose] def HeardQueue.empty : HeardQueue := ⟨#[], by decide, 0, 0⟩

@[expose] def HeardQueue.push (queue : HeardQueue) (text : String) : HeardQueue :=
  if h : queue.lines.size < heardCapacity then
    ⟨queue.lines.push text, by simp only [Array.size_push]; omega,
      queue.dropped, queue.oversized⟩
  else
    ⟨queue.lines, queue.bounded, queue.dropped + 1, queue.oversized⟩

@[expose] def HeardQueue.recordOversized (queue : HeardQueue) : HeardQueue :=
  ⟨queue.lines, queue.bounded, queue.dropped + 1, queue.oversized + 1⟩

@[expose] def HeardQueue.recordInvalid (queue : HeardQueue) : HeardQueue :=
  ⟨queue.lines, queue.bounded, queue.dropped + 1, queue.oversized⟩

@[expose] def HeardQueue.take (queue : HeardQueue) : Array String × HeardQueue :=
  (queue.lines, ⟨#[], by decide, queue.dropped, queue.oversized⟩)

theorem HeardQueue.push_full_drops (queue : HeardQueue) (text : String)
    (full : queue.lines.size = heardCapacity) :
    let next := queue.push text
    next.lines = queue.lines ∧ next.dropped = queue.dropped + 1 ∧
      next.oversized = queue.oversized := by
  have notLt : ¬queue.lines.size < heardCapacity := by omega
  simp [HeardQueue.push, notLt]

theorem HeardQueue.push_room_accepts (queue : HeardQueue) (text : String)
    (room : queue.lines.size < heardCapacity) :
    let next := queue.push text
    next.lines = queue.lines.push text ∧ next.dropped = queue.dropped ∧
      next.oversized = queue.oversized := by
  simp [HeardQueue.push, room]

theorem HeardQueue.take_clears (queue : HeardQueue) :
    let drained := queue.take
    drained.1 = queue.lines ∧ drained.2.lines = #[] ∧
      drained.2.dropped = queue.dropped ∧ drained.2.oversized = queue.oversized :=
  ⟨rfl, rfl, rfl, rfl⟩

@[expose] def SocketPathValid (raw : String) : Prop :=
  raw ≠ "" ∧ ¬ raw.startsWith "-" ∧
    ∀ c ∈ raw.toList, c ≠ '\x00' ∧ c ≠ '\n' ∧ c ≠ '\r'

@[expose] def socketPathAllowed (raw : String) : Bool :=
  !raw.isEmpty && !raw.startsWith "-" &&
    raw.toList.all fun c => c != '\x00' && c != '\n' && c != '\r'

theorem socketPathAllowed_iff (raw : String) :
    socketPathAllowed raw = true ↔ SocketPathValid raw := by
  unfold socketPathAllowed SocketPathValid
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, bne_iff_ne]
  constructor
  · rintro ⟨⟨notEmpty, notDash⟩, chars⟩
    refine ⟨?_, ?_, fun c inside => ?_⟩
    · intro empty
      subst empty
      simp at notEmpty
    · intro starts
      rw [starts] at notDash
      cases notDash
    · have ok := chars c inside
      exact ⟨ok.1.1, ok.1.2, ok.2⟩
  · rintro ⟨notEmpty, notDash, chars⟩
    refine ⟨⟨?_, ?_⟩, fun c inside => ?_⟩
    · cases h : raw.isEmpty with
      | false => rfl
      | true => exact absurd (String.isEmpty_iff.mp h) notEmpty
    · cases h : raw.startsWith "-" with
      | false => rfl
      | true => exact absurd h notDash
    · have ok := chars c inside
      exact ⟨⟨ok.1, ok.2.1⟩, ok.2.2⟩

@[expose] def admitSocketPath (raw : String) : Except String System.FilePath :=
  if socketPathAllowed raw then .ok ⟨raw⟩
  else .error s!"refusing invalid socket path: {repr raw}"

theorem admitSocketPath_ok_iff (raw : String) (path : System.FilePath) :
    admitSocketPath raw = .ok path ↔ SocketPathValid raw ∧ path = ⟨raw⟩ := by
  unfold admitSocketPath
  by_cases ok : socketPathAllowed raw = true
  · simp [ok, (socketPathAllowed_iff raw).mp ok, eq_comm]
  · have notValid : ¬SocketPathValid raw :=
      fun valid => ok ((socketPathAllowed_iff raw).mpr valid)
    simp [ok, notValid]

theorem admitSocketPath_rejects_dash (raw : String) (dash : raw.startsWith "-" = true) :
    (admitSocketPath raw).isOk = false := by
  unfold admitSocketPath
  have refused : socketPathAllowed raw = false := by
    unfold socketPathAllowed
    simp [dash]
  rw [refused]
  rfl

@[expose] def socketFileTypeAllowed : IO.FS.FileType → Bool
  | .other => true
  | .dir | .file | .symlink => false

theorem socketFileTypeAllowed_iff (kind : IO.FS.FileType) :
    socketFileTypeAllowed kind = true ↔ kind = .other := by
  cases kind <;> simp [socketFileTypeAllowed]

@[expose] def ncArgs (socket : System.FilePath) : Array String :=
  #["-U", "--", socket.toString]

theorem ncArgs_delimited (socket : System.FilePath) :
    ncArgs socket = #["-U", "--", socket.toString] ∧
      (ncArgs socket)[0]? = some "-U" ∧
      (ncArgs socket)[1]? = some "--" ∧
      (ncArgs socket)[2]? = some socket.toString :=
  ⟨rfl, rfl, rfl, rfl⟩

inductive HeardOp where
  | push (text : String)
  | recordOversized
  | recordInvalid
  | take

@[expose] def HeardOp.apply (queue : HeardQueue) : HeardOp → HeardQueue
  | .push text => queue.push text
  | .recordOversized => queue.recordOversized
  | .recordInvalid => queue.recordInvalid
  | .take => queue.take.2

theorem heardQueue_fold_invariant (ops : List HeardOp) (init : HeardQueue)
    (inv : init.oversized ≤ init.dropped) :
    let final := ops.foldl HeardOp.apply init
    final.lines.size ≤ heardCapacity ∧ final.oversized ≤ final.dropped := by
  induction ops generalizing init with
  | nil => exact ⟨init.bounded, inv⟩
  | cons op rest ih =>
    apply ih (HeardOp.apply init op)
    cases op with
    | push text =>
      by_cases h : init.lines.size < heardCapacity <;>
        simp [HeardOp.apply, HeardQueue.push, h] <;> omega
    | recordOversized =>
      unfold HeardOp.apply HeardQueue.recordOversized
      dsimp only
      omega
    | recordInvalid =>
      unfold HeardOp.apply HeardQueue.recordInvalid
      dsimp only
      omega
    | take =>
      exact inv

theorem heardQueue_push_list_accounting (texts : List String) :
    let final := texts.foldl HeardQueue.push HeardQueue.empty
    final.lines.size = min texts.length heardCapacity ∧
      final.dropped = texts.length - heardCapacity ∧
      final.oversized = 0 := by
  have step : ∀ (xs : List String) (q : HeardQueue) (total : Nat),
      q.lines.size = min total heardCapacity →
      q.dropped = total - heardCapacity →
      q.oversized = 0 →
      let final := xs.foldl HeardQueue.push q
      final.lines.size = min (total + xs.length) heardCapacity ∧
        final.dropped = (total + xs.length) - heardCapacity ∧
        final.oversized = 0 := by
    intro xs
    induction xs with
    | nil =>
      intro q total hlen hdrop hover
      simpa using ⟨hlen, hdrop, hover⟩
    | cons x rest ih =>
      intro q total hlen hdrop hover
      have next := ih (q.push x) (total + 1) ?_ ?_ ?_
      · simpa only [List.foldl_cons, List.length_cons, Nat.add_assoc, Nat.add_comm 1] using next
      · unfold HeardQueue.push
        split
        · simp only [Array.size_push]
          omega
        · have hb := q.bounded
          dsimp only
          omega
      · unfold HeardQueue.push
        split
        · dsimp only
          omega
        · have hb := q.bounded
          dsimp only
          omega
      · unfold HeardQueue.push
        split <;> exact hover
  simpa using step texts HeardQueue.empty 0 (by decide) (by decide) rfl

theorem nc_args_option_delimited (socket : System.FilePath) :
    ncArgs socket = #["-U", "--", socket.toString] :=
  (ncArgs_delimited socket).1

theorem socket_path_rejects_flag_injection (raw : String) (dash : raw.startsWith "-" = true) :
    (admitSocketPath raw).isOk = false :=
  admitSocketPath_rejects_dash raw dash

theorem socket_path_rejects_control_chars (raw : String)
    (bad : ∃ c ∈ raw.toList, c = '\x00' ∨ c = '\n' ∨ c = '\r') :
    (admitSocketPath raw).isOk = false := by
  cases h : admitSocketPath raw with
  | error _ => rfl
  | ok p =>
    obtain ⟨valid, _⟩ := (admitSocketPath_ok_iff raw p).mp h
    obtain ⟨c, inside, control⟩ := bad
    have allowed := valid.2.2 c inside
    rcases control with rfl | rfl | rfl
    · exact absurd rfl allowed.1
    · exact absurd rfl allowed.2.1
    · exact absurd rfl allowed.2.2

theorem socket_file_type_only_socket (kind : IO.FS.FileType) :
    socketFileTypeAllowed kind = true ↔ kind = .other :=
  socketFileTypeAllowed_iff kind

theorem socket_file_type_rejects_non_sockets :
    socketFileTypeAllowed .symlink = false ∧
      socketFileTypeAllowed .file = false ∧
      socketFileTypeAllowed .dir = false := by
  decide

private def validateSocket (socket : System.FilePath) : IO System.FilePath := do
  let admitted ← match admitSocketPath socket.toString with
    | .ok path => pure path
    | .error reason => throw (IO.userError reason)
  let info ← admitted.symlinkMetadata
  if info.type == .symlink then
    throw (IO.userError s!"refusing symlink socket path: {admitted}")
  if !socketFileTypeAllowed info.type then
    throw (IO.userError s!"socket path is not a Unix socket endpoint: {admitted}")
  return admitted

private def connectionPipes : IO.Process.StdioConfig := ⟨.piped, .piped, .null⟩

private structure Connection where
  child : IO.Process.Child connectionPipes
  reader : Task (Except IO.Error Unit)

structure Transport where
  private mk ::
  private control : Connection
  private state : Connection
  private depth : Connection
  private heard : Std.Mutex HeardQueue
  private ended : Std.Mutex (Option Nat)

private def unbroken (line : String) : String :=
  String.ofList (line.toList.filter fun c => c != '\n' && c != '\r')

private def deliverLineResult (heard : Std.Mutex HeardQueue) : Viewer.LineResult → BaseIO Unit
  | .oversized => heard.atomically (modify HeardQueue.recordOversized)
  | .line bytes =>
    match String.fromUTF8? bytes.bytes with
    | none => heard.atomically (modify HeardQueue.recordInvalid)
    | some raw =>
      let text := unbroken raw
      if text.isEmpty then pure ()
      else heard.atomically (modify (·.push text))

private def readLines (loop : Forever) (input : IO.FS.Stream) (heard : Std.Mutex HeardQueue)
    (ended : Std.Mutex (Option Nat)) : IO Unit := do
  try
    let mut decoder := Viewer.LineDecoder.reading .empty
    for _ in loop do
      if ← IO.checkCanceled then return
      let chunk ← input.read 1
      if ← IO.checkCanceled then return
      if chunk.isEmpty then
        if let some result := decoder.finish then
          deliverLineResult heard result
        return
      for byte in chunk do
        let (next, result) := decoder.step byte
        decoder := next
        if let some result := result then
          deliverLineResult heard result
  finally
    let stopped ← IO.monoNanosNow
    ended.atomically (modify fun earliest => some (match earliest with
      | some earlier => min earlier stopped
      | none => stopped))

private def Connection.start (loop : Forever) (socket : System.FilePath)
    (heard : Std.Mutex HeardQueue) (ended : Std.Mutex (Option Nat)) : IO Connection := do
  let validated ← validateSocket socket
  let child ← IO.Process.spawn
    { connectionPipes with cmd := "/usr/bin/nc", args := ncArgs validated }
  let reader ← IO.asTask (readLines loop (IO.FS.Stream.ofHandle child.stdout) heard ended)
    (prio := .dedicated)
  return ⟨child, reader⟩

private def Connection.stop (connection : Connection) : IO Unit := do
  IO.cancel connection.reader
  try connection.child.kill catch _ => pure ()
  try
    discard connection.child.wait
  finally
    discard (IO.wait connection.reader)

private def Connection.stopAll (connections : List Connection) : IO Unit := do
  let mut failure : Option IO.Error := none
  for connection in connections do
    try connection.stop
    catch error =>
      if failure.isNone then failure := some error
  match failure with
  | some error => throw error
  | none => pure ()

def Transport.send (transport : Transport) (send : Send) : IO Unit := do
  let input := match send.link with
    | .control => transport.control.child.stdin
    | .state => transport.state.child.stdin
    | .depth => transport.depth.child.stdin
  input.putStr (send.text ++ "\n")
  input.flush

def Transport.take (transport : Transport) : BaseIO (Array String) :=
  transport.heard.atomically (modifyGet HeardQueue.take)

def Transport.dropped (transport : Transport) : BaseIO Nat :=
  transport.heard.atomically do return (← get).dropped

def Transport.oversized (transport : Transport) : BaseIO Nat :=
  transport.heard.atomically do return (← get).oversized

def Transport.firstEnd (transport : Transport) : BaseIO (Option Nat) :=
  transport.ended.atomically get

def Transport.within {α : Type} (loop : Forever) (control depth : System.FilePath)
    (body : Transport → IO α) : IO (α × Option Nat) := do
  let control ← validateSocket control
  let depth ← validateSocket depth
  let heard ← Std.Mutex.new HeardQueue.empty
  let ended ← Std.Mutex.new none
  let first ← Connection.start loop control heard ended
  let second ← (Connection.start loop control heard ended).tryCatch fun error => do
    Connection.stopAll [first]
    throw error
  let third ← (Connection.start loop depth heard ended).tryCatch fun error => do
    Connection.stopAll [first, second]
    throw error
  let result ← tryFinally (body ⟨first, second, third, heard, ended⟩)
    (Connection.stopAll [first, second, third])
  return (result, ← ended.atomically get)

end Acorn.Host.Microduck
