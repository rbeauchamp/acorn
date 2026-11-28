module

public import Acorn.Host.Viewer.Supervision
public import Acorn.Host.Viewer.SupervisedProcess
public import Acorn.Host.Viewer.MapCodec
public import Acorn.Host.Viewer.HttpServer
public import Acorn.Host.Forever

public section

namespace Acorn.Host.Viewer

inductive ChildProgram where
  | fixed
  | ranked (atStart : Option ProgramReading) (read : IO (Option ProgramReading))

structure SupervisorConfig where
  executable : System.FilePath
  arguments : CoreLaunch → System.FilePath → Array String
  child : Option (List String)
  program : ChildProgram
  clearDisabled : Option String
  freshSeed : IO UInt64

def commandCapacity : Nat := 4

def admitCommand (clearDisabled : Option String) (queue : Buffer Command commandCapacity)
    (command : Command) : ControlResult × Buffer Command commandCapacity :=
  if command == .clear && clearDisabled.isSome then (.clearUnavailable, queue)
  else match queue.offer command with
    | none => (.busy, queue)
    | some queue => (.accepted, queue)

theorem admitCommand_clearDisabled (reason : String) (queue : Buffer Command commandCapacity) :
    admitCommand (some reason) queue .clear = (.clearUnavailable, queue) := by rfl

private abbrev StopWaiter := IO.Promise ControlResult

private structure Mailbox where
  commands : Buffer Command commandCapacity
  waiters : Array StopWaiter
  closing : Bool

private def Mailbox.empty : Mailbox :=
  ⟨.empty, #[], false⟩

private structure Actor (clearDisabled : Option String) where
  supervision : Supervision clearDisabled
  directory : RunDirectory
  activeStop : Option StopWaiter

structure Supervisor where
  private mk ::
  private config : SupervisorConfig
  private broadcast : Broadcast
  private process : SupervisedProcess
  private queue : Std.Mutex Mailbox
  private actor : Std.Mutex (Actor config.clearDisabled)

private def Supervisor.perform (supervisor : Supervisor) (loop : Forever) (directory : RunDirectory) :
    Effect → IO Unit
  | .settle lifecycle changes detail => do
    if let .error reason := ← supervisor.broadcast.settle lifecycle changes detail then
      throw (IO.userError reason)
  | .follow (.announceExit reason) => do
    if let .error refusal := ← supervisor.broadcast.announceExit reason then
      throw (IO.userError refusal)
  | .follow .announceCleared => do
    if let .error refusal := ← supervisor.broadcast.announceCleared then
      throw (IO.userError refusal)
  | .follow .ackStop => pure ()
  | .follow (.refuseStop reason) =>
    try
      IO.eprintln s!"viewer stop: persistence unconfirmed: {reason}"
      (← IO.getStderr).flush
    catch _ => pure ()
  | .follow (.attach generation) => supervisor.process.attach loop generation directory
  | .follow (.say text) => try IO.println text catch _ => pure ()
  | .follow (.complain text) => try IO.eprintln s!"viewer shutdown: {text}" catch _ => pure ()

private def Supervisor.settleStop (supervisor : Supervisor) (result : ControlResult) :
    Std.AtomicT (Actor supervisor.config.clearDisabled) IO Unit := do
  let actor ← get
  if let some waiter := actor.activeStop then
    waiter.resolve result
    set { actor with activeStop := none }

private def Supervisor.performInActor (supervisor : Supervisor) (loop : Forever) (effect : Effect) :
    Std.AtomicT (Actor supervisor.config.clearDisabled) IO Unit := do
  match effect with
  | .follow .ackStop => supervisor.settleStop .accepted
  | .follow (.refuseStop reason) =>
    let actor ← get
    supervisor.perform loop actor.directory (.follow (.refuseStop reason))
    supervisor.settleStop (.unconfirmed "stop persistence could not be confirmed")
  | other =>
    let actor ← get
    supervisor.perform loop actor.directory other

def childDiffers : String :=
  "the core's program differs from what this viewer read when it started (the file at its " ++
    "path changed in length or content), so nothing was started; starting the viewer again " ++
    "records the program as it is now and clears this refusal"

def childUnreadable : String :=
  "the core's program cannot be read now, so nothing was started; the refusal clears in " ++
    "this viewer when the file can be read again with the content it had when this viewer " ++
    "started, and starting the viewer again does not help while the file stays unreadable"

def childUnread : String :=
  "the core's program could not be read when this viewer started, so nothing was started; " ++
    "starting the viewer again when the file can be read clears this refusal"

private def Supervisor.refusal (supervisor : Supervisor) : IO (Option String) :=
  match supervisor.config.program with
  | .fixed => pure none
  | .ranked none _ => pure (some childUnread)
  | .ranked (some atStart) read => do
    match ← (try read catch _ => pure none) with
    | none => pure (some childUnreadable)
    | some found => pure (if found == atStart then none else some childDiffers)

private def Supervisor.call (supervisor : Supervisor) (directory : RunDirectory)
    (launching : Bool) : (call : Call) → IO (call.Result × RunDirectory)
  | .writeState state => do
    if launching then
      if let some reason ← supervisor.refusal then
        try IO.eprintln reason catch _ => pure ()
        return (Except.error reason, directory)
    let result : Except String Unit ← try
        directory.writeState supervisor.config.child state
        pure (.ok ())
      catch error => pure (.error error.toString)
    return (result, directory)
  | .writeMap skip => do
    let (revision, world) ← supervisor.broadcast.worldForWrite
    if skip == some revision then return (Except.ok none, directory)
    let some ⟨_, memory⟩ := world | return (Except.ok none, directory)
    let result : Except String (Option Nat) ← try
        directory.writeMap memory
        pure (.ok (some revision))
      catch error => pure (.error error.toString)
    return (result, directory)
  | .spawn generation plan => do
    let arguments := supervisor.config.arguments plan (directory.path .weights)
    return (← supervisor.process.spawn generation supervisor.config.executable arguments,
      directory)
  | .windUp generation => return (← supervisor.process.windUp generation, directory)
  | .commit generation actual lifecycle detail =>
    return (← supervisor.broadcast.commitIdentity generation actual lifecycle detail, directory)
  | .seed => do
    let result : Except String UInt64 ← try pure (.ok (← supervisor.config.freshSeed))
      catch error => pure (.error error.toString)
    return (result, directory)
  | .archive stamp => return (← supervisor.process.archive directory stamp, directory)
  | .reopen => do
    try return (Except.ok (), ← RunDirectory.open directory.rootPath)
    catch error => return (Except.error error.toString, directory)

def callChainBound : Nat := 8

private def Supervisor.drive (supervisor : Supervisor) (loop : Forever) (effects : List Effect) :
    Std.AtomicT (Actor supervisor.config.clearDisabled) IO Unit := do
  let mut effects := effects
  for _ in [0:callChainBound] do
    for effect in effects do supervisor.performInActor loop effect
    effects := []
    let actor ← get
    match waiting : actor.supervision.core.pending with
    | none => return
    | some pending =>
      let launching := match pending with
        | .launch _ _ => true
        | _ => false
      let (result, directory) ← supervisor.call actor.directory launching
        (pending.call actor.supervision.core.lifecycle)
      let (supervision, next) := actor.supervision.resume waiting (← IO.monoMsNow) result
      let current ← get
      set ({ current with supervision, directory } : Actor supervisor.config.clearDisabled)
      effects := next
  for effect in effects do supervisor.performInActor loop effect

private def Supervisor.handle (supervisor : Supervisor) (loop : Forever) (event : Event) :
    Std.AtomicT (Actor supervisor.config.clearDisabled) IO Unit := do
  let actor ← get
  let (supervision, effects) := actor.supervision.step (← IO.monoMsNow) event
  set { actor with supervision }
  supervisor.drive loop effects

private def Supervisor.ready (supervisor : Supervisor) :
    Std.AtomicT (Actor supervisor.config.clearDisabled) IO Bool :=
  return (← get).supervision.core.pending.isNone

private def Supervisor.attribute (supervisor : Supervisor) (loop : Forever) :
    Std.AtomicT (Actor supervisor.config.clearDisabled) IO Unit := do
  if !(← supervisor.ready) then return
  if let some (generation, actual) := ← supervisor.broadcast.pendingIdentity then
    supervisor.handle loop (.candidate generation actual)

private def Supervisor.observe (supervisor : Supervisor) (loop : Forever) :
    Std.AtomicT (Actor supervisor.config.clearDisabled) IO Unit := do
  if !(← supervisor.ready) then return
  match ← supervisor.process.poll loop (← get).directory with
  | .quiet => pure ()
  | .exited code uptime => supervisor.handle loop (.exited code uptime)
  | .finished stdout stderr log => supervisor.handle loop (.finished stdout stderr log)
  | .refused reason => supervisor.handle loop (.refused reason)

def Supervisor.new (loop : Forever) (config : SupervisorConfig) (directory : RunDirectory)
    (persisted : PersistedState) (source : StartSource) : IO Supervisor := do
  unless persisted.identity.browserSafe do
    throw (IO.userError "viewer identity exceeds browser integer precision; retained state is unchanged")
  unless source.kept do directory.writeState config.child persisted
  let account := startAccount source persisted.desired
  let mapRead ← directory.readMap persisted.identity
  let mapRefused := match mapRead with | .refused _ => true | _ => false
  let broadcast ← Broadcast.new persisted.identity persisted.desired
    (persisted.processStarted || mapRefused)
  let initialized := "viewer initialized" ++ (account.map fun line => s!"; {line}").getD ""
  let reason ← match mapRead with
    | .missing => pure initialized
    | .refused reason => pure s!"{initialized}; retained map refused: {reason}"
    | .restored _ memory =>
      let _ ← broadcast.restoreWorld memory
      pure s!"{initialized}; retained map restored as partial"
  let (supervision, effects) :=
    Supervision.start config.clearDisabled persisted reason (← IO.monoMsNow)
  let supervisor : Supervisor := ⟨config, broadcast, ← SupervisedProcess.new broadcast,
    ← Std.Mutex.new .empty, ← Std.Mutex.new ⟨supervision, directory, none⟩⟩
  for effect in effects do supervisor.perform loop directory effect
  return supervisor

def Supervisor.submit (supervisor : Supervisor) (command : Command) : BaseIO ControlResult :=
  match command with
  | .stop => return .refused "stop requires durable control dispatch"
  | .start | .clear =>
    supervisor.queue.atomically do
      let mailbox ← get
      if mailbox.closing then
        return .unavailable
      let (result, commands) := admitCommand supervisor.config.clearDisabled mailbox.commands command
      set { mailbox with commands }
      return result

def Supervisor.submitControl (supervisor : Supervisor) (command : Command) :
    BaseIO ControlDispatch :=
  supervisor.queue.atomically do
    let mailbox ← get
    if mailbox.closing then
      return .immediate (.refused "viewer is closing")
    let (result, commands) := admitCommand supervisor.config.clearDisabled mailbox.commands command
    match command, result with
    | .stop, .accepted =>
      let promise ← IO.Promise.new
      set { mailbox with commands, waiters := mailbox.waiters.push promise }
      return .pending promise.result?
    | _, _ =>
      set { mailbox with commands }
      return .immediate result

private def Supervisor.popCommand (supervisor : Supervisor) :
    BaseIO (Option (Command × Option StopWaiter)) :=
  supervisor.queue.atomically do
    let mailbox ← get
    match mailbox.commands.pop with
    | none => return none
    | some (command, commands) =>
      if command == .stop then
        let waiter := mailbox.waiters[0]?
        let waiters :=
          if mailbox.waiters.isEmpty then #[]
          else mailbox.waiters.extract 1 mailbox.waiters.size
        set { mailbox with commands, waiters }
        return some (command, waiter)
      else
        set { mailbox with commands }
        return some (command, none)

private def Supervisor.closeMailbox (supervisor : Supervisor) (reason : String) : BaseIO Unit := do
  let waiters ← supervisor.queue.atomically do
    let mailbox ← get
    set { mailbox with commands := .empty, waiters := #[], closing := true }
    return mailbox.waiters
  for waiter in waiters do
    waiter.resolve (.unconfirmed reason)

def Supervisor.http (supervisor : Supervisor) (assets : ViewerAssets) : IO HttpViewer :=
  HttpViewer.new supervisor.broadcast assets supervisor.submitControl

def Supervisor.step (supervisor : Supervisor) (loop : Forever) : IO Unit :=
  supervisor.actor.atomically do
    try
      supervisor.drive loop []
      supervisor.attribute loop
      if ← supervisor.ready then
        if let some (command, waiter) ← supervisor.popCommand then
          if let some promise := waiter then
            modify fun actor => { actor with activeStop := some promise }
          supervisor.handle loop (.command command)
      supervisor.observe loop
      supervisor.attribute loop
      if ← supervisor.ready then supervisor.handle loop .tick
    finally
      supervisor.settleStop (.unconfirmed "stop confirmation did not complete before step ended")

private def Supervisor.closeTurn (supervisor : Supervisor) (loop : Forever) : IO (Option Bool) :=
  supervisor.actor.atomically do
    try
      supervisor.drive loop []
      if (← supervisor.ready) && (← get).supervision.core.closing == .open then
        supervisor.handle loop .close
      supervisor.attribute loop
      supervisor.observe loop
      supervisor.attribute loop
      if ← supervisor.ready then supervisor.handle loop .tick
      match (← get).supervision.core.closing with
      | .closed failed => return some failed
      | .open | .closing _ => return none
    finally
      supervisor.closeMailbox "viewer is closing"

def Supervisor.shutdown (supervisor : Supervisor) (loop : Forever) : IO Unit := do
  let failed ← IO.mkRef false
  try
    for _ in loop do
      let closed ← try supervisor.closeTurn loop catch error => do
        failed.set true
        try IO.eprintln s!"viewer shutdown: {error}" catch _ => pure ()
        pure none
      if let some closeFailed := closed then
        if closeFailed || (← failed.get) then
          throw (IO.userError "viewer closed with failures; see the diagnostics above")
        return
      IO.sleep 50
  finally
    supervisor.closeMailbox "viewer is closing"

end Acorn.Host.Viewer
