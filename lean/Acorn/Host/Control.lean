module

public import Std.Sync.Mutex
public import Acorn.Host.Forever

public section

namespace Acorn.Host

@[expose] def controlLineCapacity : Nat := 4096

structure ControlLineBytes where
  bytes : ByteArray
  bounded : bytes.size ≤ controlLineCapacity

@[expose] def ControlLineBytes.empty : ControlLineBytes := ⟨ByteArray.empty, by decide⟩

inductive ControlLineDecoder where
  | reading (line : ControlLineBytes)
  | discarding

inductive ControlLineResult where
  | line (value : ControlLineBytes)
  | oversized

@[expose] def ControlLineBytes.append (line : ControlLineBytes) (byte : UInt8) :
    Option ControlLineBytes :=
  if h : line.bytes.size < controlLineCapacity then
    some ⟨line.bytes.push byte, by simp only [ByteArray.size_push]; omega⟩
  else none

@[expose] def ControlLineDecoder.step (decoder : ControlLineDecoder) (byte : UInt8) :
    ControlLineDecoder × Option ControlLineResult :=
  match decoder with
  | .discarding =>
    if byte == 10 then (.reading .empty, some .oversized) else (.discarding, none)
  | .reading line =>
    if byte == 10 then (.reading .empty, some (.line line))
    else match line.append byte with
      | some next => (.reading next, none)
      | none => (.discarding, none)

@[expose] def ControlLineDecoder.finish : ControlLineDecoder → Option ControlLineResult
  | .discarding => some .oversized
  | .reading line => if line.bytes.isEmpty then none else some (.line line)

theorem ControlLineDecoder.discard_suffix (byte : UInt8) (notDelimiter : byte ≠ 10) :
    ControlLineDecoder.discarding.step byte = (.discarding, none) := by
  simp [step, notDelimiter]

theorem ControlLineDecoder.delimiter_resets (decoder : ControlLineDecoder) :
    (decoder.step 10).1 = .reading .empty := by
  cases decoder <;> rfl

theorem ControlLineBytes.append_exact (line next : ControlLineBytes) (byte : UInt8)
    (accepted : line.append byte = some next) : next.bytes = line.bytes.push byte := by
  unfold append at accepted
  split at accepted
  · cases accepted; rfl
  · contradiction

inductive StopState where
  | running
  | requested
  deriving DecidableEq, BEq

def controlWhitespace (character : Char) : Bool :=
  let code := character.toNat
  (9 ≤ code && code ≤ 13) || code == 32 || code == 133 || code == 160 || code == 5760 ||
    (8192 ≤ code && code ≤ 8202) || code == 8232 || code == 8233 || code == 8239 ||
    code == 8287 || code == 12288

def trimControlLine (line : String) : String :=
  String.ofList
    ((line.toList.dropWhile controlWhitespace).reverse.dropWhile controlWhitespace).reverse

inductive ControlCommand where
  | stop
  | blank
  | unknown (text : String)
  deriving DecidableEq

def parseControl (line : String) : ControlCommand :=
  let command := trimControlLine line
  if command == "stop" then .stop else if command.isEmpty then .blank else .unknown command

theorem parseControl_stop : parseControl "stop" = .stop := by decide

def StopState.receive (state : StopState) : ControlCommand → StopState
  | .stop => .requested
  | .blank | .unknown _ => state

theorem StopState.receive_stop (state : StopState) : state.receive .stop = .requested := by rfl

theorem StopState.monotone (command : ControlCommand) : receive .requested command = .requested := by
  cases command <;> rfl

def StopState.receiveLine (state : StopState) (line : Option String) : StopState :=
  match line with | none => state | some line => state.receive (parseControl line)

theorem StopState.eof (state : StopState) : state.receiveLine none = state := by rfl

structure StopFlag where
  private mk ::
  private mutex : Std.Mutex StopState

def StopFlag.new : BaseIO StopFlag := do
  return ⟨← Std.Mutex.new .running⟩

def StopFlag.request (flag : StopFlag) : BaseIO Unit :=
  flag.mutex.atomically (modify (fun state => state.receive .stop))

def StopFlag.requested (flag : StopFlag) : BaseIO Bool :=
  flag.mutex.atomically do return (← get) == .requested

private def StopFlag.handleLineResult (flag : StopFlag) : ControlLineResult → IO Unit
  | .oversized =>
    try IO.eprintln "control: ignoring oversized command line" catch _ => pure ()
  | .line bytes =>
    match String.fromUTF8? bytes.bytes with
    | none =>
      try IO.eprintln "control: ignoring non-UTF-8 command line" catch _ => pure ()
    | some line =>
      match parseControl line with
      | .stop => do
        flag.request
        try IO.eprintln "control: stop requested; finishing this attempt" catch _ => pure ()
      | .blank => pure ()
      | .unknown command =>
        try IO.eprintln s!"control: ignoring unknown command {repr command}" catch _ => pure ()

private def StopFlag.readCommands (flag : StopFlag) (loop : Forever) (input : IO.FS.Stream) :
    IO Unit := do
  let mut decoder := ControlLineDecoder.reading .empty
  for _ in loop do
    if ← IO.checkCanceled then return
    let chunk ← try input.read 1 catch _ => return
    if ← IO.checkCanceled then return
    if chunk.isEmpty then
      if let some result := decoder.finish then
        flag.handleLineResult result
      return
    for byte in chunk do
      let (next, result) := decoder.step byte
      decoder := next
      if let some result := result then
        flag.handleLineResult result

private def commandPipes : IO.Process.StdioConfig := ⟨.inherit, .piped, .null⟩

private structure ClosedCommandSource where
  reader : Task (Except IO.Error Unit)

private def closeCommandSource (child : IO.Process.Child commandPipes)
    (reader : Task (Except IO.Error Unit)) : IO ClosedCommandSource := do
  IO.cancel reader
  if (← child.tryWait).isNone then
    child.kill
    let _ ← child.wait
  return ⟨reader⟩

private def ClosedCommandSource.join (source : ClosedCommandSource) : IO Unit := do
  match ← IO.ofExcept source.reader.get with
  | () => pure ()

def StopFlag.withCommands {α : Type} (flag : StopFlag) (loop : Forever) (enabled : Bool)
    (body : IO α) : IO α := do
  if !enabled then return ← body
  let child ← IO.Process.spawn { commandPipes with cmd := "/bin/cat", args := #[] }
  let reader ← IO.asTask (flag.readCommands loop (IO.FS.Stream.ofHandle child.stdout))
    (prio := .dedicated)
  try body
  finally
    let closed ← closeCommandSource child reader
    closed.join

end Acorn.Host
