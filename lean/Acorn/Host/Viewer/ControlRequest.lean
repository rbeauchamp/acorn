module

public import Acorn.Host.Viewer.Wire

@[expose] public section

namespace Acorn.Host.Viewer

def controlBodyCapacity : Nat := 1024

abbrev ControlBody := {bytes : ByteArray // bytes.size ≤ controlBodyCapacity}

def controlBody (bytes : ByteArray) : Option ControlBody :=
  if h : bytes.size ≤ controlBodyCapacity then some ⟨bytes, h⟩ else none

def controlCommand (body : ControlBody) : Except String Command := do
  let some text := String.fromUTF8? body.val | throw "invalid control UTF-8"
  let value ← Json.parse text
  Json.decode value do
    let word ← Json.text "cmd"
    let some command := Command.parse word | throw "unknown lifecycle command"
    return command

def ControlSpelled (bytes : ByteArray) (command : Command) : Prop :=
  ∃ (text word : String), bytes = text.toUTF8 ∧
    Json.Grammar.Text text.toList (.object [("cmd", .string word)]) ∧
    Command.Spelled word command

structure ControlHeaders where
  method : String
  mediaType : String
  token : String
  length : Option Nat

def tokenMatches (received expected : String) : Bool :=
  if received.utf8ByteSize != expected.utf8ByteSize then false
  else
    let pairs := received.toUTF8.data.toList.zip expected.toUTF8.data.toList
    let difference := pairs.foldl (fun (difference : UInt8) pair =>
      difference ||| (pair.1 ^^^ pair.2)) 0
    difference == 0 && received == expected

def ControlHeaders.authorizes (headers : ControlHeaders) (token : String) (body : ControlBody) : Bool :=
  headers.method == "POST" && headers.mediaType == "application/json" &&
    !token.isEmpty && tokenMatches headers.token token && headers.length == some body.val.size

structure AuthorizedCommand (headers : ControlHeaders) (token : String) where
  body : ControlBody
  command : Command
  authorized : headers.authorizes token body = true
  decoded : controlCommand body = .ok command

def authorizeCommand (headers : ControlHeaders) (token : String) (body : ControlBody) :
    Except String (AuthorizedCommand headers token) :=
  if authorized : headers.authorizes token body = true then
    match decoded : controlCommand body with
    | .error reason => .error reason
    | .ok command => .ok ⟨body, command, authorized, decoded⟩
  else .error "control request refused"

theorem AuthorizedCommand.post {headers : ControlHeaders} {token : String}
    (command : AuthorizedCommand headers token) : headers.method = "POST" := by
  have := command.authorized
  simp [ControlHeaders.authorizes] at this
  exact this.1.1.1.1

private def hexDigitVal (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - 48)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 87)
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 55)
  else none

private def percentDecodeLoop (cs : List Char) (acc : ByteArray) : Option ByteArray :=
  match cs with
  | [] => some acc
  | '+' :: rest => percentDecodeLoop rest (acc.push 0x20)
  | '%' :: h1 :: h2 :: rest =>
    match hexDigitVal h1, hexDigitVal h2 with
    | some v1, some v2 => percentDecodeLoop rest (acc.push (v1 * 16 + v2).toUInt8)
    | _, _ => none
  | '%' :: _ => none
  | c :: rest =>
    let bytes := (String.singleton c).toUTF8
    percentDecodeLoop rest (acc ++ bytes)
termination_by cs.length

@[no_expose] def percentDecode (s : String) : Option String := do
  let bytes ← percentDecodeLoop s.toList ByteArray.empty
  String.fromUTF8? bytes

def parseFormPairs (text : String) : Option (List (String × String)) := do
  if text.isEmpty then return []
  let mut pairs := []
  for part in text.splitOn "&" do
    if part.isEmpty then continue
    let segments := part.splitOn "="
    match segments with
    | [rawKey] =>
      let key ← percentDecode rawKey
      pairs := (key, "") :: pairs
    | rawKey :: rest =>
      let key ← percentDecode rawKey
      let val ← percentDecode (String.intercalate "=" rest)
      pairs := (key, val) :: pairs
    | [] => none
  return pairs.reverse

structure FormPayload where
  token : String
  command : Command
  pairs : List (String × String)
  deriving DecidableEq, BEq

def formLookup (pairs : List (String × String)) (key : String) : Option String :=
  (pairs.find? fun p => p.1 == key).map Prod.snd

def formControlPayload (body : ControlBody) : Except String FormPayload := do
  let some text := String.fromUTF8? body.val | throw "invalid control UTF-8"
  let some pairs := parseFormPairs text | throw "malformed form body"
  let some token := formLookup pairs "token" | throw "missing control token"
  let some word := formLookup pairs "cmd" | throw "missing lifecycle command"
  let some command := Command.parse word | throw "unknown lifecycle command"
  return { token, command, pairs }

structure FormControlHeaders where
  method : String
  mediaType : String
  length : Option Nat

def FormControlHeaders.authorizes (headers : FormControlHeaders) (token : String)
    (body : ControlBody) : Bool :=
  headers.method == "POST" &&
    headers.mediaType == "application/x-www-form-urlencoded" &&
    !token.isEmpty &&
    headers.length == some body.val.size

structure AuthorizedFormCommand (headers : FormControlHeaders) (token : String) where
  body : ControlBody
  payload : FormPayload
  authorized : headers.authorizes token body = true
  decoded : formControlPayload body = .ok payload
  tokenValid : tokenMatches payload.token token = true

def authorizeFormCommand (headers : FormControlHeaders) (token : String) (body : ControlBody) :
    Except String (AuthorizedFormCommand headers token) :=
  if authorized : headers.authorizes token body = true then
    match decoded : formControlPayload body with
    | .error reason => .error reason
    | .ok payload =>
      if valid : tokenMatches payload.token token = true then
        .ok ⟨body, payload, authorized, decoded, valid⟩
      else .error "control token refused"
  else .error "control request refused"

theorem AuthorizedFormCommand.post {headers : FormControlHeaders} {token : String}
    (command : AuthorizedFormCommand headers token) : headers.method = "POST" := by
  have := command.authorized
  simp [FormControlHeaders.authorizes] at this
  exact this.1.1.1

theorem AuthorizedFormCommand.token_eq {headers : FormControlHeaders} {token : String}
    (command : AuthorizedFormCommand headers token) : command.payload.token = token := by
  have h := command.tokenValid
  unfold tokenMatches at h
  split at h
  · cases h
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact h.2

theorem authorizeFormCommand_spec {headers : FormControlHeaders} {token : String}
    {body : ControlBody} {authorized : AuthorizedFormCommand headers token}
    (_admitted : authorizeFormCommand headers token body = .ok authorized) :
    headers.method = "POST" ∧ authorized.payload.token = token :=
  ⟨authorized.post, authorized.token_eq⟩

inductive HeaderPresence where
  | absent
  | single (value : String)
  | duplicate
  deriving DecidableEq, BEq

def allowedLoopbackHosts (port : UInt16) : List String :=
  if port == 0 then []
  else
    let portText := toString port
    ["127.0.0.1:" ++ portText, "localhost:" ++ portText, "[::1]:" ++ portText]

def allowedLoopbackOrigins (port : UInt16) : List String :=
  (allowedLoopbackHosts port).map ("http://" ++ ·)

def hostAllowed (port : UInt16) : HeaderPresence → Bool
  | .absent => false
  | .duplicate => false
  | .single raw => (allowedLoopbackHosts port).contains raw.toLower

def secFetchSiteAllowed : HeaderPresence → Bool
  | .absent => true
  | .duplicate => false
  | .single raw =>
    let lower := raw.toLower
    lower == "same-origin" || lower == "none"

def originAllowed (port : UInt16) : HeaderPresence → Bool
  | .absent => true
  | .duplicate => false
  | .single raw => (allowedLoopbackOrigins port).contains raw.toLower

def originMatchesHost (host origin : HeaderPresence) : Bool :=
  match host, origin with
  | _, .absent => true
  | .single hostRaw, .single originRaw => originRaw.toLower == "http://" ++ hostRaw.toLower
  | _, _ => false

def sameOriginBrowserAllowed (port : UInt16) (host secFetchSite origin : HeaderPresence) : Bool :=
  secFetchSiteAllowed secFetchSite && originAllowed port origin && originMatchesHost host origin

inductive RequestTargetKind where
  | originForm
  | absoluteHttp (authority : String)
  | disallowed
  deriving DecidableEq, BEq

def requestTargetAllowed (port : UInt16) (host : HeaderPresence) : RequestTargetKind → Bool
  | .originForm => true
  | .absoluteHttp authority =>
    match host with
    | .single hostRaw =>
      (allowedLoopbackHosts port).contains authority.toLower &&
        authority.toLower == hostRaw.toLower
    | _ => false
  | .disallowed => false

inductive ViewerRoute where
  | index
  | stylesheet
  | stageSnapshot
  | stageStream
  | favicon
  | controlJson
  | controlForm
  | notFound
  deriving DecidableEq, BEq

def ViewerRoute.ofPath : String → ViewerRoute
  | "/" | "/index.html" => .index
  | "/style.css" => .stylesheet
  | "/stage.bmp" => .stageSnapshot
  | "/stream/stage.bmp" => .stageStream
  | "/favicon.ico" => .favicon
  | "/control" => .controlJson
  | "/control/form" => .controlForm
  | _ => .notFound

def ViewerRoute.isReadRoute : ViewerRoute → Bool
  | .index | .stylesheet | .stageSnapshot | .stageStream | .favicon => true
  | .controlJson | .controlForm | .notFound => false

def ViewerRoute.requiresSameOrigin : ViewerRoute → Bool
  | .controlJson | .controlForm | .stageSnapshot | .stageStream => true
  | .index | .stylesheet | .favicon | .notFound => false

def readMethodAllowed (method : String) : Bool :=
  method == "GET" || method == "HEAD"

inductive RequestAdmission where
  | allow
  | forbiddenHost
  | forbiddenCrossOrigin
  | methodNotAllowed
  deriving DecidableEq, BEq

def admitViewerRequest (port : UInt16) (route : ViewerRoute) (method : String)
    (target : RequestTargetKind) (host secFetchSite origin : HeaderPresence) :
    RequestAdmission :=
  if !hostAllowed port host || !requestTargetAllowed port host target then
    .forbiddenHost
  else if route.requiresSameOrigin && !sameOriginBrowserAllowed port host secFetchSite origin then
    .forbiddenCrossOrigin
  else if route.isReadRoute && !readMethodAllowed method then
    .methodNotAllowed
  else
    .allow

def httpWriteTimeoutMs : Nat := 5000

def controlBodyTimeoutMs : Nat := 5000

def streamHeartbeatMs : Nat := 2500

def streamSendTimeoutMs : Nat := 5000

def streamIdleTimeoutMs : Nat := 15000

def permitReleaseTimeoutMs : Nat := 1000

def streamIdleExpired (lastProgressMs nowMs idleTimeoutMs : Nat) : Bool :=
  decide (idleTimeoutMs ≤ nowMs - lastProgressMs)

end Acorn.Host.Viewer
