module

public import Acorn.Host.Viewer.ServerView
public import Acorn.Host.Viewer.StageBmp
public import Std.Http.Server

public section

namespace Acorn.Host.Viewer
open Std Async Http

inductive ControlResult where
  | accepted
  | unavailable
  | busy
  | clearUnavailable
  | refused (reason : String)
  | unconfirmed (reason : String)
  deriving Nonempty

inductive ControlDispatch where
  | immediate (result : ControlResult)
  | pending (task : Task (Option ControlResult))

structure ViewerAssets where
  stylesheet : String

structure HttpViewer where
  private mk ::
  private broadcast : Broadcast
  private token : String
  private assets : ViewerAssets
  private submit : Command → BaseIO ControlDispatch

def HttpViewer.new (broadcast : Broadcast) (assets : ViewerAssets)
    (submit : Command → BaseIO ControlDispatch) : IO HttpViewer := do
  return ⟨broadcast, ← mintControlToken, assets, submit⟩

private def singleHeader (head : Request.Head) (name : Header.Name) : Option String := do
  let values ← head.headers.getAll? name
  if size : values.size = 1 then return (values[0]'(by omega)).value else none

private def headerPresence (head : Request.Head) (name : Header.Name) : HeaderPresence :=
  match head.headers.getAll? name with
  | none => .absent
  | some values =>
    if h : values.size = 1 then .single (values[0]'(by omega)).value
    else if values.size = 0 then .absent
    else .duplicate

private def requestTargetKind : RequestTarget → RequestTargetKind
  | .originForm _ _ => .originForm
  | .absoluteForm uri =>
    if uri.scheme.val == "http" then
      match uri.authority with
      | some auth => .absoluteHttp (toString auth)
      | none => .disallowed
    else .disallowed
  | .authorityForm _ | .asteriskForm => .disallowed

private def controlHeaders (head : Request.Head) : ControlHeaders :=
  let contentType := (singleHeader head (.mk "content-type")).getD ""
  let mediaType := ((contentType.splitOn ";").headD "").trimAscii.toString.toLower
  let length := (singleHeader head (.mk "content-length")).bind Digits.read
  ⟨toString head.method, mediaType, (singleHeader head (.mk "x-oak-token")).getD "", length⟩

private def formControlHeaders (head : Request.Head) : FormControlHeaders :=
  let contentType := (singleHeader head (.mk "content-type")).getD ""
  let mediaType := ((contentType.splitOn ";").headD "").trimAscii.toString.toLower
  let length := (singleHeader head (.mk "content-length")).bind Digits.read
  ⟨toString head.method, mediaType, length⟩

private def msOffset (ms : Nat) : Std.Time.Millisecond.Offset :=
  Std.Time.Millisecond.Offset.ofInt (Int.ofNat ms)

set_option maxRecDepth 4096 in
@[expose] def cspHeaderValue : Header.Value :=
  .mk Html.contentSecurityPolicy (by decide)

@[expose] def securityResponseHeaders : List (Header.Name × Header.Value) :=
  [ (.mk "x-content-type-options", .mk "nosniff"),
    (.mk "referrer-policy", .mk "same-origin"),
    (.mk "cache-control", .mk "no-store"),
    (.mk "cross-origin-resource-policy", .mk "same-origin"),
    (.mk "x-frame-options", .mk "DENY") ]

@[expose] def applySecurityHeaders (builder : Response.Builder) : Response.Builder :=
  securityResponseHeaders.foldl (fun b pair => b.header pair.1 pair.2) builder

@[expose] def htmlSecurityResponseHeaders : List (Header.Name × Header.Value) :=
  securityResponseHeaders ++ [(.mk "content-security-policy", cspHeaderValue)]

@[expose] def applyHtmlSecurityHeaders (builder : Response.Builder) : Response.Builder :=
  htmlSecurityResponseHeaders.foldl (fun b pair => b.header pair.1 pair.2) builder

private def response (status : Status) (contentType : Header.Value) (bytes : ByteArray) :
    Async (Response Body.Any) := do
  let body ← Body.Full.ofByteArray bytes
  return (applySecurityHeaders (Response.new.status status)
    |>.header (.mk "content-type") contentType).body (Body.Any.ofBody body)

private def forbidden : Async (Response Body.Any) :=
  response .forbidden (.mk "text/plain; charset=utf-8") "forbidden\n".toUTF8

private def methodNotAllowed : Async (Response Body.Any) := do
  let body ← Body.Full.ofByteArray "method not allowed\n".toUTF8
  return (applySecurityHeaders (Response.new.status .methodNotAllowed)
    |>.header (.mk "allow") (.mk "GET, HEAD")
    |>.header (.mk "content-type") (.mk "text/plain; charset=utf-8")).body (Body.Any.ofBody body)

private theorem mem_of_getLast?_some : ∀ {l : List Char} {c : Char}, l.getLast? = some c → c ∈ l
  | [], _, h => by cases h
  | [x], c, h => by
    simp only [List.getLast?_singleton, Option.some.injEq] at h
    subst h
    exact List.mem_cons_self ..
  | _ :: y :: rest, c, h =>
    List.mem_cons_of_mem _ (mem_of_getLast?_some (l := y :: rest) (by simpa using h))

private theorem visibleAscii_validHeaderValue (s : String)
    (hVis : ∀ c ∈ s.toList, '!' ≤ c ∧ c ≤ '~') :
    Header.IsValidHeaderValue s := by
  have hVchar : ∀ c ∈ s.toList, Std.Http.Internal.Char.fieldVchar c = true := by
    intro c hc
    obtain ⟨hLo, hHi⟩ := hVis c hc
    simp [Std.Http.Internal.Char.fieldVchar, Std.Http.Internal.Char.vchar, hLo, hHi]
  refine ⟨?_, ?_, ?_⟩
  · rw [List.all_eq_true]
    intro c hc
    simp [Std.Http.Internal.Char.fieldContent, hVchar c hc]
  · cases hList : s.toList with
    | nil => rfl
    | cons c cs =>
      simp only [List.head?_cons, Option.map_some, Option.getD_some]
      exact hVchar c (hList ▸ List.mem_cons_self ..)
  · cases hLast : s.toList.getLast? with
    | none => rfl
    | some c =>
      simp only [Option.map_some, Option.getD_some]
      exact hVchar c (mem_of_getLast?_some hLast)

private def locationHeaderValue (query : ViewQuery) : Header.Value :=
  .mk query.href (visibleAscii_validHeaderValue query.href (ViewQuery.href_visibleAscii query))

private def htmlResponse (status : Status) (doc : Html.Document) :
    Async (Response Body.Any) := do
  let body ← Body.Full.ofByteArray doc.render.toUTF8
  return (applyHtmlSecurityHeaders (Response.new.status status)
    |>.header (.mk "content-type") (.mk "text/html; charset=utf-8")).body (Body.Any.ofBody body)

private def redirectResponse (query : ViewQuery) : Async (Response Body.Any) := do
  let body ← Body.Full.ofByteArray ByteArray.empty
  return (applySecurityHeaders (Response.new.status .seeOther)
    |>.header (.mk "location") (locationHeaderValue query)).body (Body.Any.ofBody body)

private def refused : Async (Response Body.Any) :=
  response .forbidden (.mk "application/json") "{\"ok\":false,\"reason\":\"control request refused\"}".toUTF8

private def controlTimeout : Std.Time.Millisecond.Offset := 10000

private def stopDiagnostic (reason : String) : String :=
  if reason.isEmpty then "stop persistence was not confirmed" else reason

private def controlResponse : ControlResult → ContextAsync (Response Body.Any)
  | .accepted => response .accepted (.mk "application/json") "{\"ok\":true}".toUTF8
  | .clearUnavailable => refused
  | .unavailable | .busy =>
    response .serviceUnavailable (.mk "application/json")
      "{\"ok\":false,\"reason\":\"supervisor unavailable or busy\"}".toUTF8
  | .refused reason =>
    response .serviceUnavailable (.mk "application/json")
      ("{\"ok\":false,\"reason\":" ++ telemetryString (stopDiagnostic reason) ++ "}").toUTF8
  | .unconfirmed reason =>
    response .serviceUnavailable (.mk "application/json")
      ("{\"ok\":false,\"unconfirmed\":true,\"reason\":" ++ telemetryString (stopDiagnostic reason) ++ "}").toUTF8

private def promiseSelector {α : Type} (task : Task (Option α)) : Selector (Option α) where
  tryFn := do
    if ← IO.hasFinished task then
      let value ← (show BaseIO (Option α) from IO.wait task)
      return some value
    else return none
  registerFn waiter := do
    BaseIO.chainTask task fun value =>
      waiter.race (pure ()) (fun promise => promise.resolve (.ok value))
  unregisterFn := pure ()

private def taskSelector {α : Type} (task : Task α) : Selector α where
  tryFn := do
    if ← IO.hasFinished task then
      let value ← (show BaseIO α from IO.wait task)
      return some value
    else return none
  registerFn waiter := do
    BaseIO.chainTask task fun value =>
      waiter.race (pure ()) (fun promise => promise.resolve (.ok value))
  unregisterFn := pure ()

private inductive BodyReadOutcome where
  | ok (bytes : ByteArray)
  | error
  | timedOut
  | cancelled

private def readControlBodyBounded (body : Body.Stream) : ContextAsync BodyReadOutcome := do
  let readAction : Async ByteArray := body.readAll (some controlBodyCapacity.toUInt64)
  let readTask ← readAction.asTask
  let outcome : BodyReadOutcome ←
    if ← IO.hasFinished readTask then
      let res ← (show BaseIO (Except IO.Error ByteArray) from IO.wait readTask)
      match res with
      | .ok bytes => pure (.ok bytes)
      | .error _ => pure .error
    else
      Selectable.one #[
        .case (← ContextAsync.doneSelector) (fun _ => pure .cancelled),
        .case (← Selector.sleep (msOffset controlBodyTimeoutMs)) (fun _ => pure .timedOut),
        .case (taskSelector readTask) (fun res =>
          match res with
          | .ok bytes => pure (.ok bytes)
          | .error _ => pure .error)
      ]
  match outcome with
  | .ok _ => return outcome
  | .error | .timedOut | .cancelled =>
    try body.close catch _ => pure ()
    return outcome

private def awaitControl (task : Task (Option ControlResult)) : ContextAsync ControlResult := do
  Selectable.one #[
    .case (promiseSelector task) fun outcome =>
      pure (outcome.getD (.unconfirmed "supervisor stopped before confirming stop")),
    .case (← ContextAsync.doneSelector) fun _ =>
      pure (.unconfirmed "viewer shutdown interrupted stop request"),
    .case (← Selector.sleep controlTimeout) fun _ =>
      pure (.unconfirmed "timed out waiting for stop confirmation")
  ]

private def HttpViewer.renderPage (viewer : HttpViewer) (status : Status)
    (query : ViewQuery) (notice : Option ControlNotice) : ContextAsync (Response Body.Any) := do
  let snapshot ← viewer.broadcast.snapshot
  let nowMonoMs ← IO.monoMsNow
  htmlResponse status (renderViewerPage snapshot query viewer.token notice nowMonoMs)

private def HttpViewer.control (viewer : HttpViewer) (request : Request Body.Stream) :
    ContextAsync (Response Body.Any) := do
  let headers := controlHeaders request.line
  if headers.method != "POST" || headers.mediaType != "application/json" ||
      !tokenMatches headers.token viewer.token ||
      headers.length.isNone || headers.length.getD 0 > controlBodyCapacity then
    return ← refused
  let bytes ← match ← readControlBodyBounded request.body with
    | .ok bytes => pure bytes
    | .timedOut =>
      return ← response .requestTimeout (.mk "application/json")
        "{\"ok\":false,\"reason\":\"control body timed out\"}".toUTF8
    | .error | .cancelled => return ← refused
  let some body := controlBody bytes | return ← refused
  let .ok command := authorizeCommand headers viewer.token body | return ← refused
  match ← viewer.submit command.command with
  | .immediate result => return ← controlResponse result
  | .pending task => return ← controlResponse (← awaitControl task)

private def HttpViewer.controlForm (viewer : HttpViewer) (request : Request Body.Stream) :
    ContextAsync (Response Body.Any) := do
  let headers := formControlHeaders request.line
  if headers.method != "POST" || headers.mediaType != "application/x-www-form-urlencoded" ||
      headers.length.isNone || headers.length.getD 0 > controlBodyCapacity then
    return ← viewer.renderPage .forbidden {} (some .forbidden)
  let bytes ← match ← readControlBodyBounded request.body with
    | .ok bytes => pure bytes
    | .timedOut =>
      return ← response .requestTimeout (.mk "text/plain; charset=utf-8")
        "request body timed out\n".toUTF8
    | .error | .cancelled => return ← forbidden
  let some body := controlBody bytes | return ← viewer.renderPage .forbidden {} (some .forbidden)
  let .ok authorized := authorizeFormCommand headers viewer.token body
    | return ← viewer.renderPage .forbidden {} (some .forbidden)
  let payload := authorized.payload
  let query := { ViewQuery.ofPairs payload.pairs with watch := true }
  let outcome ← match ← viewer.submit payload.command with
    | .immediate result => pure result
    | .pending task => awaitControl task
  match outcome with
  | .accepted =>
    let redirectQuery :=
      if payload.command == .clear then
        { query with mode := .live, frame := none, run := none, epoch := none }
      else query
    redirectResponse redirectQuery
  | .clearUnavailable => viewer.renderPage .forbidden { query with watch := false } (some .forbidden)
  | .unavailable | .busy =>
    viewer.renderPage .serviceUnavailable { query with watch := false }
      (some (.refused payload.command "supervisor unavailable or busy"))
  | .refused reason =>
    viewer.renderPage .serviceUnavailable { query with watch := false }
      (some (.refused payload.command (stopDiagnostic reason)))
  | .unconfirmed reason =>
    viewer.renderPage .serviceUnavailable { query with watch := false }
      (some (.unconfirmed (stopDiagnostic reason)))

private def bmpMultipartChunk (bytes : ByteArray) : ByteArray :=
  ("--acornframe\r\nContent-Type: image/bmp\r\nContent-Length: " ++
    toString bytes.size ++ "\r\n\r\n").toUTF8 ++ bytes ++ "\r\n".toUTF8

def paceRemainingMs (lastSent : Option Nat) (nowMs : Nat) (paceMs : Nat) : Nat :=
  match lastSent with
  | none => 0
  | some prev => paceMs - (nowMs - prev)

theorem paceRemainingMs_initial (nowMs paceMs : Nat) :
    paceRemainingMs none nowMs paceMs = 0 := by rfl

theorem paceRemainingMs_bounded (lastSent : Option Nat) (nowMs paceMs : Nat) :
    paceRemainingMs lastSent nowMs paceMs ≤ paceMs := by
  cases lastSent with
  | none => exact Nat.zero_le _
  | some prev => exact Nat.sub_le _ _

theorem paceRemainingMs_spacing (prev nowMs paceMs : Nat)
    (hPos : 0 < paceMs) (hZero : paceRemainingMs (some prev) nowMs paceMs = 0) :
    prev + paceMs ≤ nowMs := by
  simp only [paceRemainingMs] at hZero
  omega

private def waitForPace (lastSent : IO.Ref (Option Nat)) (cancel : Std.CancellationToken)
    (paceMs : Nat) : Async Bool :=
  EAsync.forIn false fun _ _ => do
    if ← cancel.isCancelled then return .done false
    let waitMs := paceRemainingMs (← lastSent.get) (← IO.monoMsNow) paceMs
    if waitMs == 0 then return .done true
    let delay := msOffset waitMs
    let proceed ← Selectable.one #[
      .case cancel.selector (fun _ => pure false),
      .case (← Selector.sleep delay) (fun _ => pure true)]
    if proceed then return .yield false else return .done false

private inductive StreamSendOutcome where
  | sent
  | closed
  | cancelled
  | timedOut

private def sendStreamChunk (stream : Body.Stream) (cancel : Std.CancellationToken)
    (chunk : Chunk) (timeoutMs : Nat) : Async Bool := do
  if ← cancel.isCancelled then
    try stream.close catch _ => pure ()
    return false
  let sendAction : Async Unit := stream.send chunk
  let sendTask ← sendAction.asTask
  let outcome : StreamSendOutcome ←
    if ← IO.hasFinished sendTask then
      let res ← (show BaseIO (Except IO.Error Unit) from IO.wait sendTask)
      match res with
      | .ok () => pure StreamSendOutcome.sent
      | .error _ => pure StreamSendOutcome.closed
    else
      Selectable.one #[
        .case cancel.selector (fun _ => pure .cancelled),
        .case (← Selector.sleep (msOffset timeoutMs)) (fun _ => pure .timedOut),
        .case (taskSelector sendTask) (fun res =>
          match res with
          | .ok () => pure .sent
          | .error _ => pure .closed)
      ]
  match outcome with
  | .sent => return true
  | .closed | .cancelled | .timedOut =>
    try stream.close catch _ => pure ()
    return false

private def liveStageFrames (subscription : Subscription) (cancel : Std.CancellationToken)
    (stream : Body.Stream) : Async Unit := do
  let startMonoMs ← IO.monoMsNow
  let lastSent ← IO.mkRef (none : Option Nat)
  let lastProgress ← IO.mkRef startMonoMs
  let sendCurrent : Async Bool := do
    if streamIdleExpired (← lastProgress.get) (← IO.monoMsNow) streamIdleTimeoutMs then
      try stream.close catch _ => pure ()
      return false
    if !(← waitForPace lastSent cancel BrowserConstant.readPace.value) then
      return false
    let some snapshot ← subscription.snapshot | return false
    let nowMonoMs ← IO.monoMsNow
    let bmp := StageBmp.render (StageBmp.fromSnapshot snapshot nowMonoMs)
    if !(← sendStreamChunk stream cancel (.ofByteArray (bmpMultipartChunk bmp)) streamSendTimeoutMs) then
      return false
    let completedMonoMs ← IO.monoMsNow
    lastSent.set (some completedMonoMs)
    lastProgress.set completedMonoMs
    return true
  unless ← sendCurrent do return ()
  EAsync.forIn () fun _ _ => do
    if ← cancel.isCancelled then return .done ()
    if streamIdleExpired (← lastProgress.get) (← IO.monoMsNow) streamIdleTimeoutMs then
      try stream.close catch _ => pure ()
      return .done ()
    match ← subscription.poll with
    | .closed => return .done ()
    | .updated =>
      if ← sendCurrent then return .yield () else return .done ()
    | .wait task =>
      let result ← Selectable.one #[
        .case cancel.selector (fun _ => pure (some none)),
        .case (promiseSelector task) (fun wake => pure (some wake)),
        .case (← Selector.sleep (msOffset streamHeartbeatMs)) (fun _ => pure none)]
      match result with
      | some none => return .done ()
      | some (some ()) =>
        if ← sendCurrent then return .yield () else return .done ()
      | none =>
        if ← sendCurrent then return .yield () else return .done ()

private def stageStreamHead : Async (Response Body.Any) := do
  let body ← Body.Full.ofByteArray ByteArray.empty
  return (applySecurityHeaders (Response.new.status .ok)
    |>.header (.mk "content-type") (.mk "multipart/x-mixed-replace; boundary=acornframe")
    |>.header (.mk "x-accel-buffering") (.mk "no")).body (Body.Any.ofBody body)

private def HttpViewer.stageStream (viewer : HttpViewer) : ContextAsync (Response Body.Any) := do
  let context ← ContextAsync.getContext
  let some subscription ← viewer.broadcast.subscribe |
    return ← response .serviceUnavailable (.mk "text/plain") "subscriber capacity reached\n".toUTF8
  let cancel ← Std.CancellationToken.new
  let finished ← Std.CancellationToken.new
  let stream ← Body.stream fun stream => do
    try
      liveStageFrames subscription cancel stream
    finally
      subscription.close
      finished.cancel
  Async.background do
    let cancelled ← Selectable.one #[
      .case context.doneSelector (fun _ => pure true),
      .case finished.selector (fun _ => pure false)]
    if cancelled then
      cancel.cancel
      subscription.close
      stream.close
  let erased := Body.Any.ofBody stream
  let body := { erased with close := do cancel.cancel; subscription.close; stream.close; finished.cancel }
  return (applySecurityHeaders (Response.new.status .ok)
    |>.header (.mk "content-type") (.mk "multipart/x-mixed-replace; boundary=acornframe")
    |>.header (.mk "x-accel-buffering") (.mk "no")).body body

private def extractRawQuery (uriText : String) : String :=
  match uriText.splitOn "?" with
  | _ :: rest :: _ => (rest.splitOn "#").headD ""
  | _ => ""

private def HttpViewer.request (viewer : HttpViewer) (boundPort : UInt16)
    (request : Request Body.Stream) : ContextAsync (Response Body.Any) := do
  let route := ViewerRoute.ofPath (toString request.line.uri.path)
  let method := toString request.line.method
  let target := requestTargetKind request.line.uri
  let host := headerPresence request.line (.mk "host")
  let secFetchSite := headerPresence request.line (.mk "sec-fetch-site")
  let origin := headerPresence request.line (.mk "origin")
  match admitViewerRequest boundPort route method target host secFetchSite origin with
  | .forbiddenHost => forbidden
  | .forbiddenCrossOrigin =>
    match route with
    | .controlJson => refused
    | _ => forbidden
  | .methodNotAllowed => methodNotAllowed
  | .allow =>
    match route with
    | .controlJson => viewer.control request
    | .controlForm => viewer.controlForm request
    | .stylesheet =>
      response .ok (.mk "text/css; charset=utf-8") viewer.assets.stylesheet.toUTF8
    | .stageSnapshot =>
      let snapshot ← viewer.broadcast.snapshot
      let nowMonoMs ← IO.monoMsNow
      response .ok (.mk "image/bmp") (StageBmp.render (StageBmp.fromSnapshot snapshot nowMonoMs))
    | .stageStream =>
      if request.line.method == .head then
        stageStreamHead
      else
        viewer.stageStream
    | .index =>
      let query := ViewQuery.parseRaw (extractRawQuery (toString request.line.uri))
      viewer.renderPage .ok query none
    | .favicon => response .noContent (.mk "image/x-icon") ByteArray.empty
    | .notFound => response .notFound (.mk "text/plain; charset=utf-8") "not found\n".toUTF8

@[expose] def viewerHttpConfig : Http.Config where
  maxConnections := 32
  maxRequests := 1
  maxHeaderBytes := 65536
  lingeringTimeout := 10000
  headerTimeout := 10000
  enableKeepAlive := false
  maximumRecvSize := 2048
  maxBodySize := controlBodyCapacity
  maxChunkSize := controlBodyCapacity
  generateDate := false
  serverName := none

private inductive SendWaitOutcome where
  | finished (result : Option (Except IO.Error Unit))
  | cancelled
  | timedOut

private structure CancellableTransport where
  client : TCP.Socket.Client
  context : Std.CancellationContext
  closed : IO.Ref Bool
  shutdownStarted : IO.Ref Bool
  pendingWrite : IO.Ref (Option (Task (Option (Except IO.Error Unit))))

private def CancellableTransport.abort (t : CancellableTransport) : IO Unit := do
  t.closed.set true
  try t.client.native.cancelRecv catch _ => pure ()
  let alreadyShutdown ← t.shutdownStarted.modifyGet fun started => (started, true)
  if !alreadyShutdown then
    try discard <| t.client.native.shutdown catch _ => pure ()

private def CancellableTransport.sendAll (t : CancellableTransport) (data : Array ByteArray) :
    Async Unit := do
  if (← t.closed.get) || (← t.context.isCancelled) || (← t.pendingWrite.get).isSome then
    t.abort
    throw (IO.userError "connection closed")
  let sendPromise ← t.client.native.send data
  let sendTask := sendPromise.result?
  t.pendingWrite.set (some sendTask)
  let outcome ←
    if ← IO.hasFinished sendTask then
      let res ← (show BaseIO (Option (Except IO.Error Unit)) from IO.wait sendTask)
      pure (SendWaitOutcome.finished res)
    else
      Selectable.one #[
        .case t.context.doneSelector (fun _ => pure .cancelled),
        .case (← Selector.sleep (msOffset httpWriteTimeoutMs)) (fun _ => pure .timedOut),
        .case (promiseSelector sendTask) (fun res => pure (SendWaitOutcome.finished res))
      ]
  match outcome with
  | .finished (some (.ok ())) =>
    t.pendingWrite.set none
    pure ()
  | .finished (some (.error err)) =>
    t.pendingWrite.set none
    t.abort
    throw err
  | .finished none =>
    t.pendingWrite.set none
    t.abort
    throw (IO.userError "connection write interrupted")
  | .cancelled =>
    t.abort
    throw (IO.userError "connection write cancelled")
  | .timedOut =>
    t.abort
    throw (IO.userError "connection write timed out")

private instance : Http.Transport CancellableTransport where
  recv t expect := do
    if (← t.closed.get) || (← t.context.isCancelled) then
      return none
    t.client.recv? expect
  sendAll := CancellableTransport.sendAll
  recvSelector t expect := t.client.recvSelector expect
  close := CancellableTransport.abort

private def releasePermitWhenIdle (server : Http.Server) (releasePermit : Bool)
    (pendingWrite : Option (Task (Option (Except IO.Error Unit)))) : Async Unit := do
  if releasePermit then
    if let some limit := server.connectionLimit then
      match pendingWrite with
      | none => limit.release
      | some writeTask =>
        if ← IO.hasFinished writeTask then
          limit.release
        else
          Async.background do
            try
              let _ ← Selectable.one #[
                .case server.context.doneSelector (fun _ => pure ()),
                .case (promiseSelector writeTask) (fun _ => pure ()),
                .case (← Selector.sleep (msOffset permitReleaseTimeoutMs)) (fun _ => pure ())
              ]
              pure ()
            finally
              limit.release

structure ViewerServer where
  private mk ::
  private server : Http.Server
  private shutdownDone : Std.CancellationToken

def ViewerServer.localAddr (s : ViewerServer) : Option Net.SocketAddress :=
  s.server.localAddr

def ViewerServer.waitShutdown (s : ViewerServer) : Async Unit := do
  await (← s.shutdownDone.wait)

def ViewerServer.shutdown (s : ViewerServer) : Async Unit := do
  s.server.shutdown
  s.server.activeConnections.atomically do
    if (← get) = 0 then
      s.shutdownDone.cancel .shutdown

private def finishTracked (server : Http.Server) (shutdownDone : Std.CancellationToken)
    (releasePermit : Bool)
    (pendingWrite : Option (Task (Option (Except IO.Error Unit))) := none) : ContextAsync Unit := do
  releasePermitWhenIdle server releasePermit pendingWrite
  server.activeConnections.atomically do
    modify (· - 1)
    if (← get) = 0 ∧ (← server.context.isCancelled) then
      shutdownDone.cancel .shutdown

private def acquirePermit (server : Http.Server) : ContextAsync (Option Bool) := do
  if ← server.context.isCancelled then
    return none
  if let some limit := server.connectionLimit then
    let permit ← limit.acquire
    let acquired ← Selectable.one #[
      .case (← ContextAsync.doneSelector) (fun _ => pure false),
      .case (promiseSelector permit.result?) (fun res => pure res.isSome)
    ]
    if acquired then
      return some true
    else
      discard <| BaseIO.chainTask permit.result? fun
        | some () => limit.release
        | none => pure ()
      return none
  else
    return some false

private def serveCancellable {σ : Type} [Http.Server.Handler σ]
    (addr : Net.SocketAddress) (mkHandler : UInt16 → σ) (config : Http.Config)
    (backlog : UInt32 := 1024) : Async ViewerServer := do
  let listener ← TCP.Socket.Server.mk
  listener.bind addr
  listener.listen backlog
  listener.noDelay
  let localAddr ← listener.getSockName
  let handler := mkHandler localAddr.port
  let httpServer ← Http.Server.new config (some localAddr)
  let shutdownDone ← Std.CancellationToken.new
  httpServer.activeConnections.atomically (modify (· + 1))
  let runServer : ContextAsync Unit := do
    try
      ContextAsync.forIn () fun _ _ => do
        if ← httpServer.context.isCancelled then
          return .done ()
        let some releasePermit ← acquirePermit httpServer | return .done ()
        let accepted : Except IO.Error (Option TCP.Socket.Client) ←
          try
            pure (.ok (← Selectable.one #[
              .case (← ContextAsync.doneSelector) (fun _ => pure none),
              .case listener.acceptSelector (fun client => pure (some client))
            ]))
          catch e =>
            pure (.error e)
        match accepted with
        | .error _ =>
          if releasePermit then
            if let some limit := httpServer.connectionLimit then
              limit.release
          if ← httpServer.context.isCancelled then
            return .done ()
          let stillRunning ← Selectable.one #[
            .case (← ContextAsync.doneSelector) (fun _ => pure false),
            .case (← Selector.sleep 10) (fun _ => pure true)
          ]
          if stillRunning then return .yield () else return .done ()
        | .ok none =>
          if releasePermit then
            if let some limit := httpServer.connectionLimit then
              limit.release
          return .done ()
        | .ok (some client) =>
          let extensions ← do
            match (← EIO.toBaseIO client.getPeerName) with
            | .ok peerAddr => pure (Extensions.empty.insert (Http.Server.RemoteAddr.mk peerAddr))
            | .error _ => pure Extensions.empty
          let closed ← IO.mkRef false
          let shutdownStarted ← IO.mkRef false
          let pendingWrite ← IO.mkRef (none : Option (Task (Option (Except IO.Error Unit))))
          let transport : CancellableTransport := {
            client := client
            context := httpServer.context
            closed := closed
            shutdownStarted := shutdownStarted
            pendingWrite := pendingWrite
          }
          httpServer.activeConnections.atomically (modify (· + 1))
          ContextAsync.background do
            try
              Http.Server.serveConnection transport handler config extensions
            finally
              finishTracked httpServer shutdownDone releasePermit (← pendingWrite.get)
          return .yield ()
    finally
      finishTracked httpServer shutdownDone false
  Async.background (runServer httpServer.context)
  return ⟨httpServer, shutdownDone⟩

def HttpViewer.serve (viewer : HttpViewer) (port : UInt16) : Async ViewerServer :=
  serveCancellable (.v4 ⟨Net.IPv4Addr.ofParts 127 0 0 1, port⟩)
    (fun boundPort =>
      Http.Server.Handler.ofFns (viewer.request boundPort) (fun _ => pure ()) (fun _ => pure false))
    viewerHttpConfig

end Acorn.Host.Viewer
