module

public import Acorn.Host.Viewer.Html
public import Acorn.Host.Viewer.Broadcast
public import Acorn.Host.Viewer.BrowserKernel
public import Acorn.Host.Viewer.BrowserNat
public import Acorn.Host.Viewer.ControlRequest
public import Acorn.Host.Viewer.DecimalText
import Acorn.Host.Viewer.StageBmp
import all Init.Data.Repr

@[expose] public section

namespace Acorn.Host.Viewer

open Html DecimalText

inductive ViewMode where
  | live
  | paused
  deriving DecidableEq, BEq

inductive RefreshMode where
  | auto
  | sec1
  | sec2
  | sec5
  | off
  deriving DecidableEq, BEq

def RefreshMode.tag : RefreshMode → String
  | .auto => "auto"
  | .sec1 => "1"
  | .sec2 => "2"
  | .sec5 => "5"
  | .off => "off"

def RefreshMode.parse : String → RefreshMode
  | "1" => .sec1
  | "2" => .sec2
  | "5" => .sec5
  | "off" => .off
  | _ => .auto

inductive OpenDisclosure where
  | guide
  | scoring
  | interruptions
  | skills
  | reward
  | world
  deriving DecidableEq, BEq

def OpenDisclosure.tag : OpenDisclosure → String
  | .guide => "guide"
  | .scoring => "scoring"
  | .interruptions => "interruptions"
  | .skills => "skills"
  | .reward => "reward"
  | .world => "world"

def OpenDisclosure.parse : String → Option OpenDisclosure
  | "guide" => some .guide
  | "scoring" => some .scoring
  | "interruptions" => some .interruptions
  | "skills" => some .skills
  | "reward" => some .reward
  | "world" => some .world
  | _ => none

structure ViewQuery where
  mode : ViewMode := .live
  frame : Option Nat := none
  run : Option UInt64 := none
  epoch : Option Nat := none
  refresh : RefreshMode := .auto
  inside : Bool := false
  openSection : Option OpenDisclosure := none
  stream : Bool := false
  watch : Bool := false
  deriving DecidableEq, BEq

def ViewQuery.ofPairs (pairs : List (String × String)) : ViewQuery :=
  let stream := formLookup pairs "stream" == some "1"
  let mode :=
    if stream then ViewMode.live
    else match formLookup pairs "view" with
      | some "paused" => ViewMode.paused
      | _ => ViewMode.live
  let frame := if mode == .paused then (formLookup pairs "frame").bind Digits.read else none
  let run := if mode == .paused then
      (formLookup pairs "run").bind fun s => (runWord (.string s)).toOption
    else none
  let epoch := if mode == .paused then (formLookup pairs "epoch").bind Digits.read else none
  let refresh := match formLookup pairs "refresh" with
    | some raw => RefreshMode.parse raw
    | none => .auto
  let inside := formLookup pairs "inside" == some "1"
  let openSection := (formLookup pairs "open").bind OpenDisclosure.parse
  let watch := formLookup pairs "watch" == some "1"
  { mode, frame, run, epoch, refresh, inside, openSection, stream, watch }

def ViewQuery.parseRaw (rawQuery : String) : ViewQuery :=
  let trimmed := if rawQuery.startsWith "?" then (rawQuery.drop 1).toString else rawQuery
  match parseFormPairs trimmed with
  | some pairs => ViewQuery.ofPairs pairs
  | none => {}

private def joinQueryParts : List String → String
  | [] => ""
  | [x] => x
  | x :: rest => x ++ "&" ++ joinQueryParts rest

private def ViewQuery.queryParts (q : ViewQuery) : List String :=
  (if q.mode == .paused then ["view=paused"] else []) ++
  (match q.frame with | some n => ["frame=" ++ toString n] | none => []) ++
  (match q.run with | some r => ["run=" ++ runHex r] | none => []) ++
  (match q.epoch with | some e => ["epoch=" ++ toString e] | none => []) ++
  (if q.refresh != .auto then ["refresh=" ++ q.refresh.tag] else []) ++
  (if q.inside then ["inside=1"] else []) ++
  (match q.openSection with | some s => ["open=" ++ s.tag] | none => []) ++
  (if q.stream then ["stream=1"] else []) ++
  (if q.watch then ["watch=1"] else [])

@[no_expose] def ViewQuery.href (q : ViewQuery) : String :=
  match q.queryParts with
  | [] => "/"
  | parts => "/?" ++ joinQueryParts parts

private theorem visibleAscii_append (a b : String)
    (ha : ∀ c ∈ a.toList, '!' ≤ c ∧ c ≤ '~')
    (hb : ∀ c ∈ b.toList, '!' ≤ c ∧ c ≤ '~') :
    ∀ c ∈ (a ++ b).toList, '!' ≤ c ∧ c ≤ '~' := by
  intro c hc
  rw [String.toList_append, List.mem_append] at hc
  rcases hc with h | h
  · exact ha c h
  · exact hb c h

private theorem digitChar_visibleAscii (d : Nat) (h : d < 10) :
    '!' ≤ Nat.digitChar d ∧ Nat.digitChar d ≤ '~' := by
  have hd : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by
    omega
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem toDigitsCore_visibleAscii (fuel n : Nat) (acc : List Char)
    (hAcc : ∀ c ∈ acc, '!' ≤ c ∧ c ≤ '~') :
    ∀ c ∈ Nat.toDigitsCore 10 fuel n acc, '!' ≤ c ∧ c ≤ '~' := by
  induction fuel generalizing n acc with
  | zero => exact hAcc
  | succ fuel ih =>
    unfold Nat.toDigitsCore
    dsimp only
    have hd := digitChar_visibleAscii (n % 10) (Nat.mod_lt n (by decide))
    split
    · intro c hc
      rcases List.mem_cons.mp hc with rfl | hIn
      · exact hd
      · exact hAcc c hIn
    · exact ih (n / 10) (Nat.digitChar (n % 10) :: acc) fun c hc => by
        rcases List.mem_cons.mp hc with rfl | hIn
        · exact hd
        · exact hAcc c hIn

private theorem nat_toString_visibleAscii (n : Nat) :
    ∀ c ∈ (toString n).toList, '!' ≤ c ∧ c ≤ '~' := by
  have hEq : (toString n).toList = Nat.toDigitsCore 10 (n + 1) n [] := by
    simp [toString, Nat.repr, Nat.toDigits]
  rw [hEq]
  exact toDigitsCore_visibleAscii (n + 1) n [] (fun _ h => nomatch h)

private theorem hexDigit_visibleAscii (d : Nat) (h : d < 16) :
    '!' ≤ Char.ofNat (if d < 10 then 48 + d else 87 + d) ∧
      Char.ofNat (if d < 10 then 48 + d else 87 + d) ≤ '~' := by
  have hd : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨
      d = 8 ∨ d = 9 ∨ d = 10 ∨ d = 11 ∨ d = 12 ∨ d = 13 ∨ d = 14 ∨ d = 15 := by omega
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem runHex_visibleAscii (word : UInt64) :
    ∀ c ∈ (runHex word).toList, '!' ≤ c ∧ c ≤ '~' := by
  intro c hc
  simp only [runHex, String.toList_ofList, List.mem_map] at hc
  obtain ⟨index, _, rfl⟩ := hc
  exact hexDigit_visibleAscii (word.toNat / 16 ^ index % 16) (Nat.mod_lt _ (by decide))

private theorem refreshTag_visibleAscii (r : RefreshMode) :
    ∀ c ∈ r.tag.toList, '!' ≤ c ∧ c ≤ '~' := by
  cases r <;> decide

private theorem openDisclosureTag_visibleAscii (d : OpenDisclosure) :
    ∀ c ∈ d.tag.toList, '!' ≤ c ∧ c ≤ '~' := by
  cases d <;> decide

private theorem joinQueryParts_visibleAscii (parts : List String)
    (hAll : ∀ p ∈ parts, ∀ c ∈ p.toList, '!' ≤ c ∧ c ≤ '~') :
    ∀ c ∈ (joinQueryParts parts).toList, '!' ≤ c ∧ c ≤ '~' := by
  induction parts with
  | nil => intro c hc; simp [joinQueryParts] at hc
  | cons x rest ih =>
    cases rest with
    | nil =>
      exact hAll x (List.mem_cons_self ..)
    | cons y ys =>
      simp only [joinQueryParts]
      refine visibleAscii_append _ _ (visibleAscii_append _ _ (hAll x (List.mem_cons_self ..)) (by decide)) ?_
      exact ih fun p hp => hAll p (List.mem_cons_of_mem x hp)

private theorem queryParts_visibleAscii (q : ViewQuery) :
    ∀ p ∈ q.queryParts, ∀ c ∈ p.toList, '!' ≤ c ∧ c ≤ '~' := by
  intro p hp
  unfold ViewQuery.queryParts at hp
  simp only [List.mem_append] at hp
  rcases hp with (((((((hMode | hFrame) | hRun) | hEpoch) | hRef) | hIn) | hOpen) | hStr) | hWatch
  · split at hMode
    · simp only [List.mem_singleton] at hMode; subst hMode; decide
    · cases hMode
  · cases hF : q.frame with
    | none => simp [hF] at hFrame
    | some n =>
      simp only [hF, List.mem_singleton] at hFrame; subst hFrame
      exact visibleAscii_append _ _ (by decide) (nat_toString_visibleAscii n)
  · cases hR : q.run with
    | none => simp [hR] at hRun
    | some r =>
      simp only [hR, List.mem_singleton] at hRun; subst hRun
      exact visibleAscii_append _ _ (by decide) (runHex_visibleAscii r)
  · cases hE : q.epoch with
    | none => simp [hE] at hEpoch
    | some e =>
      simp only [hE, List.mem_singleton] at hEpoch; subst hEpoch
      exact visibleAscii_append _ _ (by decide) (nat_toString_visibleAscii e)
  · split at hRef
    · simp only [List.mem_singleton] at hRef; subst hRef
      exact visibleAscii_append _ _ (by decide) (refreshTag_visibleAscii q.refresh)
    · cases hRef
  · split at hIn
    · simp only [List.mem_singleton] at hIn; subst hIn; decide
    · cases hIn
  · cases hO : q.openSection with
    | none => simp [hO] at hOpen
    | some s =>
      simp only [hO, List.mem_singleton] at hOpen; subst hOpen
      exact visibleAscii_append _ _ (by decide) (openDisclosureTag_visibleAscii s)
  · split at hStr
    · simp only [List.mem_singleton] at hStr; subst hStr; decide
    · cases hStr
  · split at hWatch
    · simp only [List.mem_singleton] at hWatch; subst hWatch; decide
    · cases hWatch

theorem ViewQuery.href_visibleAscii (q : ViewQuery) :
    ∀ c ∈ q.href.toList, '!' ≤ c ∧ c ≤ '~' := by
  unfold ViewQuery.href
  cases hParts : q.queryParts with
  | nil =>
    dsimp only
    decide
  | cons p rest =>
    dsimp only
    refine visibleAscii_append _ _ (by decide) (joinQueryParts_visibleAscii (p :: rest) ?_)
    intro s hs
    exact queryParts_visibleAscii q s (hParts ▸ hs)

inductive SelectionStatus where
  | live
  | matched (admittedId : Nat)
  | identityReset (requestedRun : Option UInt64) (requestedEpoch : Option Nat)
  | evicted (requestedId : Nat) (oldestId : Nat) (newestId : Nat)
  | outOfRange (requestedId : Nat) (oldestId : Nat) (newestId : Nat)
  | emptyBuffer (requestedId : Option Nat)
  deriving DecidableEq, BEq

structure DisplayProjection where
  clampedIdx : Option Nat
  displaySummary : Option FrameSummary
  selectedFull : Option ServerFrame
  trailSummaries : List FrameSummary
  selectedIsEarlier : Bool
  selectionStatus : SelectionStatus

def projectDisplay (identity : Identity) (summaries : List FrameSummary)
    (latest : Option ServerFrame) (query : ViewQuery) : DisplayProjection :=
  let bufferedCount := summaries.length
  let buildAt (idx : Nat) (status : SelectionStatus) (isEarlier : Bool) : DisplayProjection :=
    let sel := summaries[idx]?
    let displaySummary := sel.or (latest.map (·.summary))
    let selectedFull :=
      if isEarlier then none
      else match latest, sel with
        | some f, some s =>
          if f.summary.admittedId == s.admittedId &&
              f.summary.lifetimeStep == s.lifetimeStep &&
              f.summary.worldStep == s.worldStep &&
              f.summary.terminal == s.terminal then some f
          else none
        | _, _ => none
    { clampedIdx := some idx
      displaySummary
      selectedFull
      trailSummaries := summaries.take (idx + 1)
      selectedIsEarlier := isEarlier
      selectionStatus := status }
  let emptyWith (status : SelectionStatus) : DisplayProjection :=
    { clampedIdx := none
      displaySummary := latest.map (·.summary)
      selectedFull := latest
      trailSummaries := []
      selectedIsEarlier := false
      selectionStatus := status }
  match query.mode with
  | .live =>
    if bufferedCount == 0 then emptyWith .live
    else buildAt (bufferedCount - 1) .live false
  | .paused =>
    let runMismatch := query.run.any (· != identity.run)
    let epochMismatch := query.epoch.any (· != identity.agentEpoch.toNat)
    if runMismatch || epochMismatch then
      if bufferedCount == 0 then emptyWith (.identityReset query.run query.epoch)
      else buildAt (bufferedCount - 1) (.identityReset query.run query.epoch) false
    else if bufferedCount == 0 then
      emptyWith (.emptyBuffer query.frame)
    else
      let oldestId := (summaries[0]?.map (·.admittedId)).getD 0
      let newestId := (summaries[bufferedCount - 1]?.map (·.admittedId)).getD 0
      match query.frame with
      | none =>
        buildAt (bufferedCount - 1) (.matched newestId) false
      | some reqId =>
        match summaries.findIdx? (·.admittedId == reqId) with
        | some idx =>
          buildAt idx (.matched reqId) (idx + 1 < bufferedCount)
        | none =>
          if reqId < oldestId then
            buildAt 0 (.evicted reqId oldestId newestId) (1 < bufferedCount)
          else
            buildAt (bufferedCount - 1) (.outOfRange reqId oldestId newestId) false

theorem projectDisplay_stable_selection (identity : Identity) (summaries : List FrameSummary)
    (latest : Option ServerFrame) (query : ViewQuery) (reqId idx : Nat) (target : FrameSummary)
    (hMode : query.mode = .paused) (hFrame : query.frame = some reqId)
    (hRun : query.run = some identity.run)
    (hEpoch : query.epoch = some identity.agentEpoch.toNat)
    (hNonEmpty : 0 < summaries.length)
    (hFind : summaries.findIdx? (·.admittedId == reqId) = some idx)
    (hAt : summaries[idx]? = some target) :
    let proj := projectDisplay identity summaries latest query
    proj.selectionStatus = .matched reqId ∧
      proj.clampedIdx = some idx ∧
      proj.displaySummary = some target := by
  have hNeZero : (summaries.length == 0) = false := beq_false_of_ne (Nat.ne_of_gt hNonEmpty)
  simp [projectDisplay, hMode, hFrame, hRun, hEpoch, hNeZero, hFind, hAt]

theorem projectDisplay_paused_earlier (identity : Identity) (summaries : List FrameSummary)
    (latest : Option ServerFrame) (query : ViewQuery) (reqId idx : Nat)
    (hMode : query.mode = .paused) (hFrame : query.frame = some reqId)
    (hRun : query.run = some identity.run)
    (hEpoch : query.epoch = some identity.agentEpoch.toNat)
    (hNonEmpty : 0 < summaries.length)
    (hFind : summaries.findIdx? (·.admittedId == reqId) = some idx)
    (hEarlier : idx + 1 < summaries.length) :
    let proj := projectDisplay identity summaries latest query
    proj.selectedFull = none ∧ proj.selectedIsEarlier = true ∧
      proj.trailSummaries = summaries.take (idx + 1) := by
  have hNeZero : (summaries.length == 0) = false := beq_false_of_ne (Nat.ne_of_gt hNonEmpty)
  simp [projectDisplay, hMode, hFrame, hRun, hEpoch, hNeZero, hFind, hEarlier]

theorem projectDisplay_identity_reset (identity : Identity) (summaries : List FrameSummary)
    (latest : Option ServerFrame) (query : ViewQuery) (otherRun : UInt64)
    (hMode : query.mode = .paused) (hRun : query.run = some otherRun)
    (hNe : otherRun ≠ identity.run) :
    (projectDisplay identity summaries latest query).selectionStatus =
      .identityReset (some otherRun) query.epoch := by
  have hBne : (otherRun != identity.run) = true := bne_iff_ne.mpr hNe
  unfold projectDisplay
  simp [hMode, hRun, hBne]
  split <;> rfl

theorem projectDisplay_evicted (identity : Identity) (summaries : List FrameSummary)
    (latest : Option ServerFrame) (query : ViewQuery) (reqId oldestId newestId : Nat)
    (hMode : query.mode = .paused) (hFrame : query.frame = some reqId)
    (hRun : query.run = some identity.run)
    (hEpoch : query.epoch = some identity.agentEpoch.toNat)
    (hNonEmpty : 0 < summaries.length)
    (hOldest : (summaries[0]?.map (·.admittedId)).getD 0 = oldestId)
    (hNewest : (summaries[summaries.length - 1]?.map (·.admittedId)).getD 0 = newestId)
    (hMissing : summaries.findIdx? (·.admittedId == reqId) = none)
    (hBefore : reqId < oldestId) :
    (projectDisplay identity summaries latest query).selectionStatus =
      .evicted reqId oldestId newestId := by
  have hNeZero : (summaries.length == 0) = false := beq_false_of_ne (Nat.ne_of_gt hNonEmpty)
  simp [projectDisplay, hMode, hFrame, hRun, hEpoch, hNeZero, hOldest, hNewest, hMissing, hBefore]

def formatCount (n : Nat) (singular plural : String) : String :=
  formatNatCommas n ++ " " ++ (if n == 1 then singular else plural)

theorem formatCount_one (singular plural : String) :
    formatCount 1 singular plural = "1 " ++ singular := by
  have h : formatNatCommas 1 = "1" := by decide
  simp [formatCount, h]

theorem formatCount_ne_one (n : Nat) (h : n ≠ 1) (singular plural : String) :
    formatCount n singular plural = formatNatCommas n ++ " " ++ plural := by
  have hbeq : (n == 1) = false := beq_false_of_ne h
  simp [formatCount, hbeq]

def shortRunHex (word : UInt64) : String :=
  ((runHex word).drop 8).toString

inductive ControlNotice where
  | forbidden
  | refused (command : Command) (reason : String)
  | unconfirmed (reason : String)

def viewerStylesheet : String := r##"
:root {
  color-scheme:light;
  --ink:#0f172a; --soft:#334155; --dim:#526174; --line:#d6e0dc; --fine:#e4ebe7;
  --ctl-line:#6b7f76; --guide-line:#4b7e60;
  --paper:#fff; --wash:#f4f8f6; --leaf:#166534; --forest:#105333; --green:#168045;
  --mint:#e6f7ed; --teal:#066b65; --amber:#884407; --ochre:#fff4dd;
  --violet:#7640b1; --negative:#c04950; --blue:#174ea6; --fault:#a32029; --rose:#fff2f0;
  --mono:ui-monospace,"SFMono-Regular",Menlo,Consolas,monospace;
  --margin:clamp(16px,3.6vw,72px);
}
* { box-sizing:border-box; }
html { scroll-padding:16px; }
body {
  margin:0; font:15px/1.5 -apple-system,BlinkMacSystemFont,"Segoe UI",Arial,sans-serif;
  color:var(--ink); font-variant-numeric:tabular-nums; overflow-wrap:anywhere;
  background:radial-gradient(#e2ebe7 .75px,transparent 1px) 0 0 / 24px 24px,#f6f9f8;
  border-top:5px solid var(--leaf);
}
h1,h2,h3,p,form,pre { margin:0; }
h1,h2,h3,strong,b { font-weight:650; }
h2 { font-size:21px; line-height:1.2; letter-spacing:-.032em; }
h3 { font-size:16px; line-height:1.35; letter-spacing:-.015em; }
h3:not(:first-child) { margin-top:20px; }
a,summary { color:var(--leaf); cursor:pointer; font-weight:600; text-underline-offset:3px; }
a:hover,summary:hover { color:var(--forest); text-decoration:underline; }
summary { width:fit-content; max-width:100%; padding-block:5px; }
summary::marker { font-size:.82em; }
.disclosure-link { display:inline-block; padding-block:5px; text-decoration:none; }
.disclosure-link::before { content:"▸"; font-size:.85em; margin-right:.45em; }
.disclosure-link:hover { text-decoration:underline; }
details>:target { scroll-margin-top:70px; }
#run-instructions:target { scroll-margin-top:280px; }
#goal-scoring:target { scroll-margin-top:135px; }
:focus-visible { outline:3px solid #2059be; outline-offset:3px; }
button,input { font:inherit; color:inherit; }
button { cursor:pointer; }
button:disabled { cursor:default; color:#647168; background:#f0f3f1; border:1px dashed #829189; }
svg { display:block; max-width:100%; }
.glyph { width:1.25em; height:1.25em; flex:none; fill:none; stroke:currentColor;
  stroke-width:1.8; stroke-linejoin:round; stroke-linecap:round; }
.wrap,#welcome,#main,#world-panels,#research,#colophon,.notice-banner,.diag-banner {
  width:min(calc(100% - 2 * var(--margin)),1600px); margin-inline:auto;
}
#top { background:var(--paper); border-bottom:1px solid var(--line); }
#top .wrap,#topright,#streamhealth,#runctl,#stats,#runinfo,.legend-row,.row,.guide-links,.mast {
  display:flex; flex-wrap:wrap; align-items:center; gap:10px; min-width:0;
}
#top .wrap { min-height:74px; padding:13px 0; gap:12px 20px; }
#top h1 { display:flex; align-items:center; gap:7px; font-size:28px; letter-spacing:-.035em; line-height:1; }
.acorn { width:32px; height:34px; }
#runinfo,.stat { display:grid; gap:3px; font-size:12px; color:var(--dim); line-height:1.35; }
#stats { gap:15px; border-left:1px solid var(--line); padding-left:20px; }
.k,.lbl,.eyebrow,#evidence-mode,.node .t,.plot-label {
  font:600 11px/1.4 var(--mono); letter-spacing:.075em; text-transform:uppercase; color:var(--dim);
}
#evidence-mode,.eyebrow { color:var(--leaf); }
.stat .v { font-weight:600; color:var(--ink); font-size:14px; }
#topright { margin-left:auto; justify-content:flex-end; gap:8px 14px; }
#streamhealth:empty { display:none; }
#streamhealth { flex:1 1 245px; gap:6px; max-width:min(100%,510px); }
#runctl { gap:8px; }
.pill,#conn,.runstate { font-size:12px; line-height:1.4; color:var(--soft); font-weight:550; }
.pill,#conn { background:var(--wash); padding:5px 9px; border-radius:7px; }
.pill.resumed { background:#edf4ff; color:var(--blue); }
#conn.wait,.pill.cleared { color:var(--amber); background:var(--ochre); }
#conn.live { background:var(--mint); color:var(--leaf); }
#conn.dead,.pill.reset,.notice-banner,.diag-banner.fault { color:var(--fault); background:var(--rose); border:1px solid #efc0bd; }
#conn.dead { flex-basis:100%; font-size:14px; padding:10px 14px; }
.exit-detail { font-size:13px; font-weight:500; margin-top:4px; line-height:1.45; }
#topright:has(#conn.dead) { justify-content:space-between; }
#topright:has(#conn.dead) #streamhealth { max-width:none; }
#conn::before,.legend .swatch,.goal .st::before { display:inline-block; vertical-align:middle; }
#conn::before { content:""; width:7px; height:7px; border-radius:50%; background:currentColor; margin:0 6px 2px 0; }
#runstate { color:var(--amber); margin-left:3px; }
#runstate.on { color:var(--leaf); }
#conn #runstate { margin:0; color:inherit; }
#top:has(#conn.wait,#conn.dead) #evidence-mode { color:var(--dim); }
#runctl #conn { margin-inline-start:auto; }
.ctl,.btn,.guide-link {
  display:inline-flex; align-items:center; justify-content:center; gap:8px; min-height:36px;
  padding:7px 13px; border-radius:8px; border:1px solid var(--ctl-line); background:var(--paper);
  font-size:14px; font-weight:600; line-height:1.35; color:var(--ink); text-decoration:none;
}
.ctl:not(:disabled):hover,.btn:hover,.guide-link:hover { background:#eef6f0; border-color:var(--green); color:var(--forest); text-decoration:none; }
#b_run:enabled { background:var(--leaf); border-color:var(--leaf); color:white; }
#b_run:enabled:hover { background:#0b4825; }
#b_run .glyph { width:14px; fill:currentColor; stroke:none; }
#b_clear:enabled:hover { color:var(--amber); border-color:var(--amber); background:var(--ochre); }
.notice-banner,.diag-banner { border-radius:10px; margin-top:12px; padding:12px 16px; font-size:14px; }
.diag-banner { color:var(--amber); border:1px solid #e4cc9c; background:var(--ochre); }
.notice-banner { display:flex; align-items:center; justify-content:space-between; gap:14px; }
.diag-head { font-weight:600; }
pre { font:12px/1.65 var(--mono); white-space:pre-wrap; overflow-wrap:anywhere; }
.tail { padding:9px; background:white; margin-top:8px; border-radius:6px; }
#welcome { padding:26px 0 18px; }
.mast { justify-content:space-between; gap:16px 28px; }
.mast>div:first-child { flex:1 1 480px; }
.portrait { width:70px; height:70px; }
.introduction:has(.portrait) { display:grid; grid-template-columns:auto minmax(0,1fr); align-items:center; column-gap:14px; }
.introduction .portrait { grid-row:1 / span 2; }
@media (min-width:561px) {
  #welcome:has(.portrait) #guide:not([open]) { margin-left:84px; }
}
@media (max-width:560px) {
  .portrait { width:46px; height:46px; }
  .introduction:has(.portrait) { column-gap:8px; }
}
#welcome h2 { font-size:clamp(28px,2.75vw,46px); line-height:1.1; font-weight:700; letter-spacing:-.03em; }
#welcome p { color:var(--soft); max-width:78ch; margin-top:7px; }
.guide-links { gap:20px; }
.guide-links a { font-size:14px; }
.guide-link { min-height:44px; color:var(--leaf); border-color:var(--guide-line); padding:10px 16px; }
.guide-link .glyph { width:21px; height:21px; }
#guide { font-size:14px; }
#guide summary,#guide>.disclosure-link { margin-top:8px; }
#guide[open] { padding:12px 18px 18px; border:1px solid var(--line); margin:16px 0 0; border-radius:12px; background:white; }
#guide[open] summary { margin-top:0; }
.run-guide { display:grid; grid-template-columns:repeat(3,minmax(0,1fr)); gap:12px 24px; }
.run-guide .detail { grid-column:1/-1; padding-top:12px; border-top:1px solid var(--fine); color:var(--dim); }
#main { display:grid; grid-template-columns:minmax(0,2.25fr) minmax(350px,1fr);
  grid-template-areas:"stage outcomes" "controls controls"; gap:18px; }
#stage,.panel,#research,.surface {
  border:1px solid var(--line); border-radius:16px; background:var(--paper);
  min-width:0; box-shadow:0 2px 3px #162b2110;
}
#stage { grid-area:stage; align-self:start; }
#main:not(:has(.goal-summary details[open],#goals)) #stage:has(.empty-stage) {
  align-self:stretch; display:grid; grid-template-rows:auto 1fr auto;
}
#map-surface:has(.empty-stage) { display:grid; }
.panel { padding:22px; }
.hudrow { display:flex; justify-content:space-between; flex-wrap:wrap; align-items:center; gap:10px 18px; padding:15px 22px; }
.hudbox { min-width:0; }
#hud-goal,#hud-vitals { flex:1 1 220px; }
#hud-time,#hud-skill { text-align:right; max-width:46%; }
#hud-goal .txt { font-size:clamp(20px,1.6vw,27px); line-height:1.25; font-weight:650; letter-spacing:-.017em; }
#hud-goal .txt:has(.held) { display:flex; flex-wrap:wrap; align-items:center; gap:3px 13px; }
.held { display:inline-flex; gap:5px; align-items:center; font-size:14px; font-weight:600;
  color:var(--soft); letter-spacing:0; white-space:normal; }
#hud-goal .lbl,.eyebrow { display:flex; align-items:center; gap:7px; }
#hud-goal .lbl { color:var(--leaf); margin-bottom:3px; }
#hud-goal .meta,.hint,.sub2,.scope-note,.fine,.legend,.stage-caption,.lag { font-size:13px; color:var(--dim); }
#hud-time .t,#hud-skill .v { font-weight:600; font-size:16px; }
#hud-time .t .glyph { display:inline-block; width:17px; height:17px; color:var(--amber); vertical-align:-3px; margin-right:6px; }
#hud-vitals,.inv { display:flex; align-items:center; flex-wrap:wrap; gap:6px 13px; font-size:14px; }
.low { color:var(--amber); }
#hud-skill .opt1 { color:var(--leaf); }
#hud-skill .opt2 { color:var(--amber); }
#hud-skill .opt3 { color:#96451e; }
.quick-score { display:none; background:var(--wash); padding:9px 14px; font-size:13px; text-decoration:none; border-top:1px solid var(--fine); }
@media (max-width:1040px) {
  #main:not(:has(.goal-summary details[open],#goals)) #stage:has(.empty-stage) { display:block; }
  #stage:has(.stage-svg,.stage-img,.interrupted) .quick-score { display:block; }
}
@media (max-width:800px), (max-width:1040px) and (max-height:840px) {
  .quick-score { display:block; }
}
#map-surface { background:#0a0e14; }
.stage-img,.stage-svg { display:block; margin:auto; width:100%; max-height:55vh; object-fit:contain; }
.stage-img { image-rendering:pixelated; height:auto; position:relative; grid-area:1/1; }
.stream-frame { display:grid; place-items:center; position:relative; background:#0a121d; min-height:180px; }
.stream-wait { grid-area:1/1; color:#daeee5; padding:12px; font-size:15px; line-height:1.4; text-align:center; }
.stage-caption strong { color:white; }
#world-panels .world-blank {
  display:flex; flex-direction:column; justify-content:center; align-items:center; padding:16px; gap:12px;
  aspect-ratio:1; border-radius:10px; text-align:center; color:var(--dim);
  background:var(--wash); border:1px dashed var(--line); font-size:14px;
}
.world-blank .glyph { width:40px; height:40px; color:var(--teal); stroke-width:1.25; }

.stage-caption { display:grid; color:#daeee5; padding:8px 18px; }
.empty-stage {
  position:relative; isolation:isolate; display:flex; align-items:center; min-height:clamp(238px,21vw,345px);
  padding:32px 5%; color:white; background:radial-gradient(ellipse at 69% 110%,#3b7961,transparent 56%),
    linear-gradient(110deg,#092b29 10%,#123e38 55%,#285b52);
}
.empty-stage::before { content:""; position:absolute; inset:0; z-index:-1; background:radial-gradient(#b8f9d420 1px,transparent 1px) center / 20px 20px; }
.oak { position:absolute; z-index:-1; right:0; bottom:0; width:min(65%,clamp(428px,37.8vw,621px));
  mask-image:linear-gradient(to right,transparent,#000 31%); }
.empty-stage.interrupted { min-height:205px; }
.interrupted .oak { width:min(57%,369px); }
.interrupted .empty-copy h3 { font-size:25px; }
@media (min-width:701px) and (max-width:1040px) {
  .empty-stage.interrupted { min-height:158px; padding:16px 4%; }
  .interrupted .oak { width:284px; }
  .interrupted .empty-copy { max-width:62%; }
}
.empty-copy { max-width:49%; }
.empty-copy .eyebrow { color:#bff3ce; }
.empty-copy h3 { font-size:clamp(25px,2.25vw,38px); max-width:21ch; margin:11px 0 9px; font-weight:640; letter-spacing:-.018em; line-height:1.1; text-wrap:balance; }
.empty-copy p { color:#def0e9; max-width:40ch; font-size:15px; }
#hud-foot { min-height:62px; }
#hud-vitals .lbl { gap:9px; display:inline-flex; align-items:center; }
#hud-vitals .lbl b { font-size:16px; color:var(--ink); }
#hud-foot .off { color:var(--dim); }
#hud-skill:has(.sub2:empty) { display:flex; align-items:center; gap:9px; }
.sub2:empty { display:none; }
.goal-summary { grid-area:outcomes; padding:clamp(20px,1.9vw,32px); display:flex; flex-direction:column; gap:18px; }
.goal-summary h2 { font-size:clamp(24px,2vw,30px); letter-spacing:-.022em; line-height:1.14; text-wrap:balance; }
.goal-summary .eyebrow { margin-bottom:10px; }
.goal-primary { border-block:1px solid var(--line); padding-block:18px; }
.goal-primary .k { display:flex; justify-content:space-between; align-items:center; gap:5px; color:var(--leaf); }
.goal-primary .k span { text-transform:none; letter-spacing:0; font:500 13px/1.4 -apple-system,BlinkMacSystemFont,"Segoe UI",Arial,sans-serif; color:var(--dim); }
.goal-primary strong,.agreement-primary strong { display:flex; align-items:center; gap:12px; font-size:34px; line-height:1.15; letter-spacing:-.025em; margin:8px 0; }
.goal-primary strong.has-score { font-size:clamp(40px,3.8vw,60px); }
.goal-primary strong .glyph { color:var(--amber); width:30px; height:30px; }
.has-score { color:var(--leaf); }
.goal-summary p { color:var(--soft); font-size:15px; }
.goal-summary .scope-note { padding-left:12px; border-left:3px solid var(--line); margin-top:12px; }
progress { appearance:none; display:block; width:100%; height:9px; border:0; border-radius:6px; background:var(--line); color:var(--green); margin:10px 0; }
progress::-webkit-progress-bar { border-radius:6px; background:var(--line); }
progress::-webkit-progress-value { border-radius:6px; background:var(--green); }
progress::-moz-progress-bar { border-radius:6px; background:var(--green); }
progress.energy-bar { width:96px; }
.read-score b { display:block; margin-bottom:4px; }
.read-score details { margin-top:10px; }
.cite,.learner-detail { font-size:14px; }
.cite .body,.learner-detail pre { color:var(--soft); padding:14px; border-radius:8px; background:var(--wash); margin:6px 0; }
.cite p { font-size:14px; }
.cite p+p { margin-top:8px; }
#goals { max-height:300px; overflow:auto; scrollbar-gutter:stable; }
.goal { display:grid; grid-template-columns:auto minmax(0,1fr); column-gap:8px; align-items:start; padding:8px; border-top:1px solid var(--fine); }
.goal .nm { font-size:14px; font-weight:600; }
.goal .at { grid-column:2; font-size:13px; color:var(--dim); }
.goal .st::before { content:""; width:8px; height:8px; background:var(--dim); border-radius:2px; }
.goal .ok::before { background:var(--green); }
.goal .no::before { background:var(--fault); }
.goal .run::before { background:var(--amber); }
.goal .invalid::before { background:transparent; border:1px solid var(--dim); }
.goal.cur { background:var(--ochre); }
#controls { grid-area:controls; }
#transport,.playback,.jump-form,.view-options,.choice { display:flex; flex-wrap:wrap; align-items:center; gap:8px; }
#transport { padding:15px 20px; justify-content:space-between; gap:12px 20px; }
.playback,.view-options { gap:10px 16px; }
#controls .btn:disabled { color:var(--dim); border-style:dashed; }
#controls .btn:not(:disabled):hover { border-color:var(--green); }
.choice { gap:4px; }
.choice .lbl { margin-right:4px; }
#controls .btn,.jump-input { font-size:13px; padding:6px 10px; min-height:34px; border-radius:7px; }
#controls .btn { background:var(--wash); border-color:var(--ctl-line); }
#controls .active { color:var(--forest); background:var(--mint); border-color:var(--green); box-shadow:inset 0 -3px var(--green); }
.jump-input { font-family:var(--mono); width:86px; max-width:100%; background:var(--paper); border:1px solid var(--ctl-line); }
.legend-row { gap:5px 16px; }
#transport>.legend-row { flex-basis:100%; justify-content:space-between; }
#ribbon { margin:0 20px; padding:16px 0 20px; border-top:1px solid var(--line); }
#ribbon .row { justify-content:space-between; }
#ribbon .row h2 { font-size:18px; }
#ribbon .lede { font-size:14px; }
#ribbon .block,.no-band { margin-block:12px; }
#ribbon .block { min-height:38px; }
.cursor-readout .fine { display:block; font-weight:400; margin-top:3px; }
.cycle-mean { color:var(--dim); margin-top:4px; }
.cursor-readout { text-align:center; margin-block:12px; font-weight:600; }
.no-band { background:var(--wash); border:1px dashed #aebeb7; border-radius:8px; text-align:center; font-size:14px; color:var(--dim); padding:12px; }
.lede { margin-top:7px; color:var(--soft); }
.legend { display:inline-flex; align-items:center; gap:7px; }
.swatch { width:10px; height:10px; border-radius:3px; flex:none; background:var(--color); box-shadow:inset 0 0 0 1px #12292640; }
.sw-opt1,.sw-ctl { --color:#7ee787; }
.sw-opt2 { --color:#e3b341; }
.sw-opt3 { --color:#c75d2c; }
.sw-goal { --color:#bc8cff; }
.sw-primitive { --color:#98abba; }
.sw-dem { --color:#79c0ff; }
.sw-met { --color:#ffd24a; }
.sw-opt { --color:#f0883e; }
#world-panels,#bottom,#col3,.tiles,#loop,.agreement-channels { display:grid; gap:18px; align-items:start; }
#world-panels { margin-block:18px; grid-template-columns:repeat(2,minmax(0,1fr)); align-items:stretch; }
#world-panels>.panel { display:grid; grid-template-columns:minmax(0,1fr) minmax(180px,32%); align-items:center; gap:18px; }
#world-panels>.panel>div:first-child { align-self:start; }
#world-panels:has(.panel details[open]) { align-items:start; }
#world-panels>.world-guide { grid-column:1/-1; padding:10px 21px; }
.world-guide summary,.world-guide>.disclosure-link { font-size:16px; }
.world-guide #world-rules {
  display:grid; grid-template-columns:repeat(3,minmax(0,1fr)); gap:18px 30px;
  margin-block:8px; padding:18px 0 0; background:none; border-top:1px solid var(--line); border-radius:0;
}
#world-rules b { display:flex; align-items:center; gap:7px; color:var(--ink); margin-bottom:5px; font-size:15px; }
#world-rules .glyph { color:var(--leaf); }
#world-rules .key-target { border:1px solid #80540e; margin-inline:4px; }
#world-rules p { margin:0; }
#world-rules .fine { grid-column:1/-1; border-top:1px solid var(--fine); padding-top:12px; font-size:13px; }
@media (max-width:1040px) {
  .world-guide #world-rules { grid-template-columns:repeat(2,minmax(0,1fr)); }
}
@media (max-width:650px) {
  #world-panels>.world-guide { padding:8px 15px; }
  .world-guide #world-rules { grid-template-columns:1fr; gap:14px; }
}
#world-panels .lede { font-size:14px; margin-block:8px 12px; }
#world-panels .legend-row { margin-top:12px; }
.world-svg { width:100%; max-width:248px; margin:auto; border-radius:10px; background:#0a111c; }
.surveys { display:grid; justify-items:center; gap:14px; align-items:center; }
.survey { width:min(100%,152px); }
.restore-link { display:inline-block; margin-top:9px; font-size:14px; }
.survey-title { font-size:12px; color:var(--dim); text-align:center; margin-bottom:4px; font-weight:600; }
.kv { display:grid; grid-template-columns:minmax(0,1fr) minmax(0,1.2fr); gap:12px; font-size:13px; padding:5px 0; border-bottom:1px solid var(--fine); color:var(--dim); }
.kv b { text-align:right; font-weight:550; color:var(--ink); }
.kv b.broken,.broken { color:var(--fault); }
.trend-up { color:var(--leaf); }
.trend-down { color:var(--fault); }
#research>.research-toggle { display:flex; align-items:center; gap:14px; width:100%; padding:24px; text-decoration:none; color:var(--leaf); }
#research>.research-toggle:hover { color:var(--forest); text-decoration:none; }
#research>.research-toggle:hover b { text-decoration:underline; }
#research>.research-toggle:focus-visible,.quick-score:focus-visible { outline-offset:-4px; }
#goals:focus-visible { outline-offset:-3px; }
#research>.research-toggle .glyph { width:28px; height:28px; color:var(--leaf); }
#research>.research-toggle::after { content:"+"; font-size:28px; line-height:1; margin-left:auto; }
#research.is-open>.research-toggle::after { content:"−"; }
#research>.research-toggle b { font-size:22px; line-height:1.3; letter-spacing:-.03em; }
#research>.research-toggle .sub { display:block; color:var(--soft); font-size:14px; font-weight:400; margin-top:3px; }
#research.is-open { padding-bottom:18px; }
#mission { margin:0 18px; }
.reading { display:flex; align-items:center; flex-wrap:wrap; gap:6px 14px; padding:8px 6px 14px; font-size:14px; }
.thesis { display:grid; grid-template-columns:1fr 1fr; gap:16px 32px; padding:10px 6px 24px; color:var(--soft); }
.thesis h2 { color:var(--ink); font-size:27px; margin:8px 0; }
.thesis p+p { margin-top:8px; }
#progression { padding:22px; border:2px solid var(--leaf); border-radius:14px; background:var(--wash); }
#progression .row { justify-content:space-between; }
#progression .pill { color:var(--blue); border:1px solid currentColor; }
#loop { grid-template-columns:repeat(5,minmax(0,1fr)); margin-block:18px; gap:26px; align-items:stretch; }
.node { position:relative; display:flex; flex-direction:column; min-width:0; padding:15px; background:var(--paper); border:1.5px solid #758698; border-radius:12px; }
.node:not(:last-child)::after { content:"→"; position:absolute; top:calc(50% - 18px); right:-25px; color:var(--soft); font-size:23px; }
.node .t { color:var(--leaf); font-size:12px; }
.node .v { font-weight:650; font-size:17px; margin-top:12px; letter-spacing:-.02em; }
.node .c { font-size:13px; color:var(--dim); }
.node p { flex:1; font-size:14px; margin-top:8px; }
@supports (grid-template-rows:subgrid) {
  #loop { row-gap:10px; }
  .node { display:grid; grid-row:span 4; grid-template-rows:subgrid; row-gap:6px; }
  .node .v,.node p { margin-top:0; }
}
.node.on { background:var(--mint); border-color:var(--green); box-shadow:inset 0 0 0 1px var(--green); }
.frontier { color:var(--teal); border-top:2px dashed var(--teal); padding-top:14px; }
#progression .cite { margin-top:9px; }
.source-path { border-top:1px solid var(--line); margin:22px 18px 0; padding:18px 6px 0; }
.source-path p { color:var(--soft); font-size:14px; margin-top:6px; }
.source-path b { font-family:var(--mono); font-size:13px; }
.source-path a { display:inline-block; margin-top:8px; font-size:14px; }
.construction>span { display:block; margin-block:8px; }
.construction .swatch { margin-right:8px; }
.tiles { grid-template-columns:repeat(4,minmax(0,1fr)); margin:18px 0; gap:12px; align-items:stretch; }
.tile { border:1px solid var(--line); border-radius:12px; padding:14px 16px; }
.tile .v { font-size:23px; font-weight:650; letter-spacing:-.03em; }
.tile .d { font-size:13px; color:var(--dim); }
#bottom { margin-inline:18px; grid-template-columns:minmax(0,1.12fr) minmax(0,1.12fr) minmax(0,1fr); }
#bottom .panel { padding:16px; box-shadow:none; }
#bottom h2 { font-size:19px; }
#bottom .lede { font-size:14px; margin-bottom:10px; }
#bottom .block { margin:10px 0; }
#bottom .plot { display:block; margin:4px auto; max-width:370px; background:var(--wash); }
#bottom .fine + .fine,.legend-row + .fine,#bottom .plot-label { margin-top:6px; }
#bottom .scope-note { margin:9px 0; }
#col3 { grid-template-columns:minmax(0,1fr); }
.block { width:100%; border-radius:8px; }
.block text { font-family:-apple-system,BlinkMacSystemFont,"Segoe UI",Arial,sans-serif; font-weight:500; }
.model,.option-totals { margin-top:12px; padding:12px; border:1px solid var(--line); border-radius:10px; }
.model>.legend,.option-totals>.legend { font-size:15px; color:var(--ink); }
.model>.fine { margin-bottom:7px; }
.option-grid { display:grid; grid-template-columns:repeat(auto-fit,minmax(min(100%,270px),1fr)); gap:12px; }
.values { margin:10px 0 14px; }
.value-line {
  display:grid; grid-template-columns:1.15fr 1fr 1fr 1.1fr; align-items:center;
  gap:5px; font-size:13px; padding:6px 2px; border-bottom:1px solid var(--line);
  text-align:right;
}
.value-line>* { min-width:0; }
.value-line>span:first-child { text-align:left; }
.values:not(.numeric) .value-line.fine>span:nth-child(2) { text-align:center; }
.value-line.chosen { color:var(--leaf); font-weight:650; background:var(--mint); }
.value-line .bar { display:block; width:100%; color:var(--dim); }
.values.numeric .value-line { grid-template-columns:1.5fr 1fr 1fr; }
.agreement-primary { margin-top:14px; padding:14px; background:var(--wash); border-radius:10px; }
.agreement-channels { gap:10px; margin-top:10px; grid-template-columns:repeat(auto-fit,minmax(min(100%,260px),1fr)); }
.agreement-card { color:var(--soft); font-size:13px; padding:14px; border:1px solid var(--line); border-radius:10px; }
.agreement-card summary { width:100%; color:var(--ink); padding:0; }
.agreement-card summary span { display:block; margin:4px 0 0 1em; font-size:14px; }
.agreement-card[open] summary { margin-bottom:8px; }
.agreement-primary strong { display:block; font-size:24px; margin:4px 0; }
#bottom .eyebrow + h2 { margin-top:7px; }
#bottom .cite { margin-top:8px; }

.agreement-card p+p { margin-top:5px; }
table.data { font-size:12px; border-collapse:collapse; table-layout:fixed; width:100%; margin:10px 0; }
.data th,.data td { padding:6px 3px; text-align:right; border-bottom:1px solid var(--line); }
.data th { background:var(--wash); color:var(--soft); }
.data th:first-child,.data td:first-child { text-align:left; width:24%; }
#colophon { padding:20px 0 30px; display:flex; justify-content:space-between; gap:12px; color:var(--dim); font-size:13px; }
@media (max-width:1300px) {
  :root { --margin:22px; }
  #top .wrap { gap:10px 14px; }
  #topright { gap:7px 10px; }
  #stats { padding-left:14px; gap:12px; }
  #bottom { gap:12px; }
  #bottom .panel { padding:13px; }
  #loop { gap:22px; }
  .node { padding:12px; }
  .node:not(:last-child)::after { right:-22px; font-size:20px; }
}
@media (max-width:1120px) {
  #world-panels { grid-template-columns:minmax(0,1fr); }
  #world-panels>.panel { grid-template-columns:minmax(0,1fr) 220px; }
  .guide-links { gap:12px; }
  #welcome { padding:16px 0; }
  .panel { padding:17px; }
  .goal-summary { gap:12px; }
  .goal-primary { padding-block:12px; }
  .hudrow { padding:13px 16px; }
}
@media (max-width:1040px) {
  #evidence-mode::after { content:" · compact"; }
  #top .wrap { justify-content:space-between; }
  #topright { flex-basis:100%; }
  #agentstate { margin-right:auto; }
  #topright:has(#conn.dead) #agentstate { margin-right:0; }
  #top .wrap { padding-block:10px; }
  #main { grid-template-columns:minmax(0,1fr); grid-template-areas:"stage" "outcomes" "controls"; gap:14px; }
  .goal-summary { display:grid; grid-template-columns:1fr 1.15fr; gap:12px 24px; align-items:start; }
  .goal-primary { padding:0 0 0 22px; border:0; border-left:1px solid var(--line); grid-row:span 2; }
  .goal-primary strong { margin:5px 0; font-size:28px; }
  .goal-summary p { font-size:14px; }
  #goals { grid-column:1/-1; }
  .read-score details { margin-top:3px; }
  .stage-img,.stage-svg { max-height:35vh; }
  #loop { gap:20px; }
  .node { padding:10px; }
  .node .t { font-size:11px; }
  .node p { font-size:13px; }
  .node:not(:last-child)::after { right:-20px; font-size:18px; }
  .thesis,#bottom { grid-template-columns:minmax(0,1fr); }
  #bottom .panel { padding:18px; }
  #bottom .block { max-width:600px; margin-inline:auto; }
}
@media (max-width:800px) {
  :root { --margin:16px; }
  #stats { border-left:0; padding-left:0; }
  #top .wrap { gap:9px 12px; }
  .mast { gap:10px; }
  .mast>div:first-child { flex-basis:100%; }
  .guide-link { min-height:36px; padding:7px 12px; }
  .run-guide { grid-template-columns:1fr; }
  .goal-summary { gap:10px 15px; }
  .empty-stage { padding:22px 4%; }
  .empty-copy p { font-size:14px; }
  #transport { padding:14px; }
  #ribbon { margin-inline:14px; }
}
@media (max-width:700px) {
  #loop,.tiles { grid-template-columns:repeat(2,minmax(0,1fr)); gap:10px; }
  .node:not(:last-child)::after { content:none; }
  .node:last-child { grid-column:1/-1; }
  .node .t { font-size:12px; }
  #research>.research-toggle { padding:17px; }
  #mission,#bottom { margin-inline:10px; }
  #progression { padding:14px; }
  #stats { flex:1 1 100%; justify-content:space-between; }
  #runinfo { text-align:right; }
  .stat .v { font-size:13px; }
  #topright { justify-content:flex-start; }
  .hudrow { align-items:start; gap:8px; }
  #hud-time,#hud-skill { max-width:43%; }
  #hud-goal,#hud-vitals { flex-basis:48%; }
  #world-panels>.panel { grid-template-columns:minmax(0,1fr) 180px; }
  .goal-summary { display:flex; align-items:stretch; }
  .goal-primary { border:0; border-block:1px solid var(--line); padding:12px 0; }
  .goal-summary h2 { font-size:22px; }
  .goal-summary .eyebrow { margin-bottom:6px; }
}
@media (max-width:560px) {
  :root { --margin:12px; }
  #top h1 { font-size:24px; }
  #agentstate { flex-basis:100%; }
  #runctl { flex:1 1 auto; }
  #runstate { margin-left:auto; }
  #runinfo { flex:1 1 55%; }
  #top .wrap { padding-block:8px; gap:7px; }
  #topright { gap:6px; }
  #evidence-mode,.k,.lbl { font-size:10px; }
  #stats { display:grid; grid-template-columns:minmax(0,1.45fr) minmax(0,1fr) minmax(0,1fr); gap:6px; }
  .hudrow { padding:12px; }
  #hud-goal .txt { font-size:18px; }
  .held { font-size:12px; }
  #hud-time .t,#hud-skill .v { font-size:14px; }
  .hint,.sub2,#hud-goal .meta { font-size:12px; }
  .empty-copy { max-width:none; }
  .empty-stage { display:block; padding:20px 18px 115px; }
  .empty-copy h3 { max-width:none; font-size:23px; margin-block:6px; }
  .oak,.interrupted .oak { width:206px; }
  #hud-skill:has(.sub2:empty) { flex-wrap:wrap; gap:4px; }
  #hud-vitals { gap:2px 14px; }
  #world-panels>.panel { grid-template-columns:1fr; }
  #world-panels .world-svg { max-width:220px; justify-self:center; }
  .surveys { grid-template-columns:repeat(auto-fit,minmax(118px,1fr)); gap:8px; }
  #world-panels .world-blank { aspect-ratio:auto; max-width:none; width:100%; flex-direction:row; padding:14px; }
  .world-blank .glyph { width:30px; height:30px; }
  .jump-form { max-width:100%; }
  #research>.research-toggle { padding:14px; gap:8px; }
  #research>.research-toggle b { font-size:19px; }
  #bottom .panel,.tile { padding:11px; }
  #progression { padding:10px; }
  #progression h2 { font-size:18px; }
  .tile .v { font-size:19px; }
  #colophon { flex-wrap:wrap; }
}
.diag-banner.clean-stop { background:var(--wash); color:var(--soft); border-color:var(--line); padding:5px 15px; }
.clean-stop summary { font-size:13px; color:var(--soft); }
#selection-notice .legend-row { margin-top:9px; gap:8px; }
#main:has(.stage-svg,.stage-img) .goal-summary { gap:13px; padding:clamp(17px,1.5vw,24px); }
#main:has(.stage-svg,.stage-img) .goal-primary { padding-block:13px; }
#main:has(.stage-svg,.stage-img) .goal-summary h2 { font-size:clamp(23px,1.85vw,29px); }
#top:has(.stat) #stats .stat { min-width:76px; }
.ground { shape-rendering:crispEdges; }
.stage-svg .trail { stroke-linecap:round; }
.stage-svg { background:#0a121d; }
#map-surface:has(.action-strip) { background:#0a121d; }
#map-surface:has(.action-strip) .stage-img,.stage-svg {
  max-height:clamp(280px,calc(100vh - 530px),540px);
}
.scene { display:grid; align-items:center; grid-template-columns:minmax(0,1fr) clamp(174px,14vw,208px); }
.scene .stream-frame,.scene .stage-svg { min-width:0; }
.scene .stream-frame { align-self:center; }
.map-symbols .key-item { color:#dbe5ef; gap:10px; }
.map-symbols .object-icon { width:23px; height:23px; }
.map-symbol-list { display:grid; gap:5px; }
.no-sensor { font-size:12px; color:#b2c8da; }
.field-guide,.map-symbols {
  display:flex; flex-direction:column; justify-content:center; gap:14px; align-self:stretch;
  background:#122433; border-left:1px solid #253e51; color:#e1edf7; padding:14px 19px;
  font-size:14px; line-height:1.3;
}
.map-symbols { gap:9px; padding:11px 19px; }
.footing,.field-list { display:grid; gap:7px; }
.field-list { border-top:1px solid #355065; padding-top:13px; }
.field-item,.local-tile { display:flex; align-items:center; gap:10px; }
.field-guide .object-icon,.unreported { border-radius:6px; width:26px; height:26px; }
.unreported { display:grid; place-items:center; border:1px dashed #577285; }
.footing .object-icon,.unreported { width:34px; height:34px; }
.tile-label,.field-heading { font:650 10px/1.35 ui-monospace,SFMono-Regular,Consolas,monospace;
  text-transform:uppercase; letter-spacing:.055em; color:#a8c4d6; }
.field-heading { color:#91e2fa; font-size:11px; margin-bottom:1px; }
.tile-label { display:block; }
.local-tile b { font-size:15px; }
.field-item { color:#b4c7d4; }
.field-item:not(.found) .object-icon { opacity:.87; }
.field-item b { color:#b4c7d4; margin-left:auto; font-variant-numeric:tabular-nums; }
.field-item.found { color:white; }
.field-item.found b { color:#8bffcf; }
.goal-rule { font-size:13px; line-height:1.38; color:#d1e2ec; text-wrap:pretty; }
@media (min-width:701px) {
  .goal-rule { min-height:4.14em; }
}
.watch-links,.watch-mode { display:flex; align-items:center; gap:14px; }
.watch-mode { color:#c6e2f3; font-size:13px; min-height:34px; }
.watch-mode:hover { color:white; }
.watch-mode:focus-visible { outline-color:#96dffd; }
.action-strip,.present-action,.watch-toggle,.map-key,.map-key>span,.key-item,.item {
  display:flex; align-items:center;
}
.action-strip { display:grid; grid-template-columns:minmax(165px,1fr) minmax(135px,1.9fr) auto;
  padding:10px 18px; gap:12px; background:#101f2c; color:#f7fbff; border-block:1px solid #25394a; }
.present-action { gap:9px; }
.present-action .lbl { display:block; color:#82eac2; font-size:11px; line-height:1.3; }
.present-action b { display:block; font-size:18px; line-height:1.3; }
.action-badge {
  display:grid; place-items:center; color:#96efc9; border-radius:11px; width:42px; height:42px;
  background:#193f40; border:1px solid #37726e; flex:none;
}
.action-badge .glyph,.action-badge .object-icon { width:25px; height:25px; stroke-width:2; }
.action-hint { color:#d5e2ec; font-size:14px; line-height:1.4; text-wrap:pretty; }
.watch-toggle { color:#e2f4ed; background:#1e3343; gap:6px; border-radius:7px; border:1px solid #668293;
  min-height:36px; font-size:13px; padding:5px 12px; text-decoration:none; }
.watch-toggle .glyph { width:14px; fill:currentColor; }
.watch-toggle:hover { background:#2b4657; color:white; text-decoration:none; }
.watch-toggle:focus-visible { outline-color:#96dffd; }
.action-strip~div .stage-caption { color:#d6e2ee; background:#101f2c; border-top:1px solid #25394a; padding:10px 18px; gap:6px; }
.map-key { flex-wrap:wrap; gap:7px 19px; }
.map-key>span { gap:7px; }
.key-agent,.key-sight,.key-dark,.key-memory,.key-trail,.key-target { width:12px; height:12px; }
.key-agent { border-radius:50%; background:white; box-shadow:0 0 0 1px #0e1a2a,0 0 0 2px #68e2b9; }
.key-sight { border:2px dashed #7bdcff; }
.key-memory { border:1px solid #b8c9c0; background:#547454; }
.key-dark { background:#0a121d; border:1px solid #8293a4; }
.key-trail { width:17px; height:4px; border-top:4px dotted #bdf4ff; }
.key-target { background:#ffda54; transform:rotate(45deg); width:10px; height:10px; }
#stage:has(.action-strip) #hud-foot { min-height:99px; gap:10px; }
#hud-foot:has(.item) #hud-vitals { gap:3px 10px; }
#hud-vitals .step-event {
  border-left:1px solid var(--line); padding-left:10px; font-size:13px; color:var(--dim);
}
#hud-vitals .step-event b { color:var(--soft); }
#hud-vitals .step-event .pill.cleared { padding:2px 5px; }
@media (max-width:1250px) {
  #hud-foot #hud-vitals .step-event { order:3; flex-basis:100%; padding-left:0; border:none; margin-top:3px; }
}
#hud-foot #hud-vitals .inv { order:2; }
.inv:has(.item) { flex-basis:100%; gap:6px 12px; }
.item { gap:4px; font-size:13px; }
.item b { font-size:14px; min-width:1ch; }
.item.off .object-icon { filter:saturate(.65); }
.object-icon { height:22px; width:22px; flex:none; }
.terrain-key { display:grid; grid-template-columns:repeat(auto-fit,minmax(95px,1fr)); gap:8px 6px; margin:13px 0 10px; }
.key-item { gap:6px; font-size:13px; color:var(--soft); }
.sensor-dot,.sensor-diamond { display:inline-block; width:10px; height:10px; border:2px solid #0a111c; }
.sensor-dot { background:#ffa444; border-radius:50%; }
.sensor-diamond { background:#d8a16a; transform:rotate(45deg); }
.key-item .object-icon { width:25px; height:25px; border-radius:5px; }
#world-panels .world-svg { image-rendering:pixelated; }
#goals { border-top:1px solid var(--fine); }
#goals .goal:first-child { border-top:none; }
.goals-label { position:sticky; top:0; z-index:1; display:flex; justify-content:space-between;
  align-items:center; flex-wrap:wrap; gap:4px; font-size:13px; padding:6px 3px; color:var(--dim);
  background:var(--paper); }
.goals-label a { padding-block:2px; line-height:20px; }
#goals:focus-visible { outline-offset:2px; }
@media (min-width:1041px) {
  body:has(.action-strip) #welcome { padding:16px 0 12px; }
  body:has(.action-strip) #welcome h2 { font-size:clamp(29px,2.25vw,37px); }
  body:has(.action-strip) #welcome p { max-width:none; margin-top:4px; }
  body:has(.action-strip) #guide summary,body:has(.action-strip) #guide>.disclosure-link { margin-top:3px; }
  #stage:has(.action-strip) .hudrow { padding:12px 19px; }
  #stage:has(.action-strip) #hud-skill { width:32%; }
  #stage:has(.action-strip) #hud-head { min-height:94px; }
  #goals { max-height:154px; flex:none; }
  .goals-label { min-height:36px; }
  .goal { grid-template-columns:9px minmax(0,1fr) auto; align-items:baseline; min-height:39px; }
  .goal .at { grid-column:3; max-width:16ch; }
  #top .stat:first-child { min-width:108px; }
  #top .stat:nth-child(2) { min-width:97px; }
  #main:has(.stage-svg,.stage-img) .goal-summary:not(:has(details[open])) {
    align-self:stretch; justify-content:space-between;
  }
}
@media (min-width:1041px) and (min-height:980px) {
  #goals { max-height:193px; }
}
@media (min-width:1600px) and (min-height:1060px) {
  #goals { max-height:232px; }
}
@media (max-width:1250px), (max-height:870px) {
  .field-guide { gap:8px; padding:9px 14px; }
  .map-symbols { gap:7px; padding:9px 14px; }
  .map-symbol-list { gap:4px; }
  .map-symbols .object-icon { width:21px; height:21px; }
  .field-list { padding-top:8px; gap:4px; }
  .field-list .object-icon { width:23px; height:23px; }
  .footing { gap:5px; }
  .goal-rule { font-size:12px; }
  .watch-links { gap:10px; }
}
@media (min-width:1041px) and (max-width:1250px) {
  .action-strip { gap:6px; padding:9px 13px; }
  .action-hint { font-size:13px; }
  .watch-toggle { padding:4px 9px; }
  #stage:has(.action-strip) #hud-foot { min-height:121px; }
}
@media (max-width:1040px) {
  #map-surface:has(.action-strip) .stage-img,.stage-svg { max-height:clamp(230px,calc(100vh - 590px),435px); }
  #main:has(.stage-svg,.stage-img) .goal-primary { padding-block:0; }
  #stage:has(.action-strip) #hud-skill { width:34%; }
  #stage:has(.action-strip) #hud-foot { min-height:106px; }
  #stage:has(.action-strip) #hud-head { min-height:92px; }
  #stage:has(.action-strip) .hudrow { padding-block:11px; }
  .action-strip { padding-block:8px; }
  .map-key { gap:6px 16px; }
}
@media (max-width:700px) {
  #stage:has(.action-strip) #hud-skill { width:auto; }
  #stage:has(.action-strip) #hud-foot { display:grid; grid-template-columns:minmax(0,1fr); gap:9px; }
  #stage:has(.action-strip) #hud-foot #hud-skill { text-align:left; max-width:100%; display:flex; gap:4px 8px;
    flex-wrap:wrap; align-items:baseline; padding-top:8px; border-top:1px solid var(--fine); }
  .scene { grid-template-columns:minmax(0,1fr); }
  .map-symbol-list { grid-template-columns:repeat(auto-fit,minmax(91px,1fr)); gap:6px; }
  .field-guide,.map-symbols { border-left:none; border-top:1px solid #253e51; padding:10px 13px; gap:8px; }
  .footing { grid-template-columns:repeat(2,minmax(0,1fr)); gap:6px 18px; }
  .field-list { grid-template-columns:repeat(5,minmax(0,1fr)); gap:6px 10px; }
  .field-heading { grid-column:1/-1; }
  .field-item { display:grid; grid-template-columns:auto 1fr; justify-items:center; gap:2px; font-size:12px; }
  .field-item b { grid-area:1/2; margin:0; }
  .field-item span { grid-column:1/-1; }
  .field-item .object-icon { justify-self:end; }
  .action-strip { grid-template-columns:minmax(0,1fr) auto; gap:5px 8px; padding:9px 12px; }
  .watch-links { gap:8px; }
  .watch-mode { font-size:12px; }
  .present-action .lbl { font-size:10px; }
  .action-hint { grid-area:2/1/3/-1; font-size:13px; }
  .present-action { gap:7px; }
  .present-action b { font-size:15px; }
  .action-badge { width:34px; height:34px; border-radius:8px; }
  .action-hint { min-height:36px; }
  .watch-toggle { padding:5px 9px; }
  .action-strip~div .stage-caption { padding:9px 12px; }
  .map-key { font-size:12px; gap:6px 14px; }
  body:has(.action-strip) #welcome { padding:11px 0; }
  body:has(.action-strip) #welcome h2 { font-size:24px; }
  body:has(.action-strip) #welcome p { margin-top:4px; line-height:1.38; font-size:14px; }
  body:has(.action-strip) #guide summary,body:has(.action-strip) #guide>.disclosure-link { margin-top:3px; }
  .inv:has(.item) { display:grid; grid-template-columns:repeat(3,1fr); }
  .item { gap:4px; }
  #main:has(.stage-svg,.stage-img) .goal-primary { padding-block:12px; }
}
@media (max-width:439px) {
  .watch-links { gap:7px; }
  .watch-toggle { font-size:12px; padding:5px 7px; }
  .watch-toggle .glyph { display:none; }
  .watch-mode { min-height:25px; }
  .local-tile { gap:7px; }
  .footing .object-icon,.unreported { width:30px; height:30px; }
}
@media (max-width:560px) {
  body:has(.action-strip) #welcome { display:flex; align-items:center; justify-content:space-between;
    flex-wrap:wrap; gap:6px 5px; padding:10px 0; }
  body:has(.action-strip) .mast,body:has(.action-strip) .guide-links { display:contents; }
  body:has(.action-strip) .mast>div:first-child { flex-basis:100%; }
  body:has(.action-strip) #welcome h2 { font-size:21px; }
  body:has(.action-strip) .guide-link { min-height:34px; gap:6px; padding:6px 9px; }
  body:has(.action-strip) .guide-link .glyph { display:none; }
  body:has(.action-strip) .guide-links a,body:has(.action-strip) #guide { font-size:13px; }
  body:has(.action-strip) #guide[open] { margin-top:4px; flex-basis:100%; }
  #stage:has(.action-strip) #hud-head { min-height:0; gap:8px; padding:10px 12px; }
  #stage:has(.action-strip) #hud-goal { flex:1 0 100%; }
  #stage:has(.action-strip) #hud-goal .meta { margin-top:3px; line-height:1.28; }
  #stage:has(.action-strip) #hud-time { flex:1 0 100%; max-width:none; text-align:left;
    display:grid; grid-template-columns:1fr auto; align-items:center; gap:1px 5px; }
  #stage:has(.action-strip) #hud-time .lbl { font-size:10px; }
  #stage:has(.action-strip) #hud-time .hint { grid-column:1/-1; font-size:11px; }
  #stage:has(.action-strip) #hud-time .t { font-size:13px; }
  #stage:has(.action-strip) #hud-time .glyph { width:15px; height:15px; }
  .quick-score { font-size:12px; padding:6px 12px; }
}
@media (max-width:374px) {
  :root { --margin:8px; }
  #top h1 { gap:4px; font-size:21px; }
  #top .acorn { width:26px; }
  #runinfo { font-size:11px; gap:1px; }
  #runinfo #evidence-mode { font-size:10px; letter-spacing:.02em; }
  #stats { grid-template-columns:minmax(0,1.2fr) minmax(0,1.08fr) minmax(0,.75fr); gap:3px; }
  .stat .v { font-size:12px; }
  #top:has(.stat) #stats .stat { min-width:0; }
}
@media (max-width:355px) {
  .watch-links { flex-direction:column-reverse; gap:1px; }
  .introduction:has(.portrait) { display:block; }
  .introduction .portrait { display:none; }
}
@media (max-width:560px) and (max-height:760px) {
  body:has(.action-strip) #top .wrap { padding-block:5px; row-gap:4px; }
  body:has(.action-strip) .stat { gap:1px; }
  body:has(.action-strip) #agentstate { padding:1px 4px; font-size:11px; }
  body:has(.action-strip) #topright { row-gap:3px; }
  body:has(.action-strip) #welcome { gap:3px; padding:6px 0; }
  body:has(.action-strip) #welcome h2 { font-size:19px; line-height:1.15; }
  body:has(.action-strip) #welcome p { margin:0; font-size:13px; }
  body:has(.action-strip) .introduction:has(.portrait) { display:block; }
  body:has(.action-strip) .portrait { display:none; }
  body:has(.action-strip) .guide-link { padding:4px 6px; min-height:28px; }
  body:has(.action-strip) .guide-links a,body:has(.action-strip) #guide { font-size:12px; }
  #stage:has(.action-strip) #hud-head { gap:4px; padding:7px 11px; }
  #stage:has(.action-strip) #hud-goal .meta { margin-top:2px; }
  .quick-score { padding:4px 11px; line-height:1.35; }
  #map-surface:has(.action-strip) {
    display:grid; grid-template-columns:minmax(0,1fr) auto; align-items:center; background:#101f2c;
  }
  .action-strip,.action-strip+div,.scene { display:contents; }
  .present-action { grid-area:1/1; color:white; padding:6px 0 6px 10px; }
  .watch-links { grid-area:1/2; padding-right:10px; }
  .scene>.stage-svg,.scene>.stream-frame { grid-row:2; grid-column:1/-1; width:100%; }
  .action-hint,.field-guide,.map-symbols,.stage-caption { grid-column:1/-1; }
  .action-hint { grid-row:3; min-height:0; padding:9px 12px; font-size:13px; }
}
@media (max-width:355px) and (max-height:760px) {
  .watch-links { flex-direction:row; gap:6px; padding-right:7px; }
  .watch-toggle { padding:4px 6px; }
  .present-action { padding-left:7px; gap:4px; }
  .present-action .lbl { letter-spacing:.02em; }
  .present-action b { font-size:14px; }
  .action-badge { width:28px; height:28px; border-radius:6px; }
  .action-badge .glyph,.action-badge .object-icon { width:20px; height:20px; }
}
@media (prefers-color-scheme:dark) {
  :root {
    color-scheme:dark; --ink:#f1f5f9; --soft:#cbd5e1; --dim:#a5b4c6; --line:#374655; --fine:#2b3744;
    --ctl-line:#71879b; --guide-line:#58b489;
    --paper:#131d26; --wash:#1c2a33; --leaf:#6ee7b7; --forest:#affada; --green:#34d399;
    --mint:#0d3c30; --teal:#67e8f9; --amber:#ffd08a; --ochre:#412e18; --violet:#d7acff; --negative:#fb8b90; --blue:#bfdbfe;
    --fault:#ffaba7; --rose:#401e23;
  }
  .acorn path:nth-child(-n+2) { fill:#6ee7b7; }
  .acorn path:nth-child(3) { fill:#34b979; }
  body { background:radial-gradient(#182532 .75px,transparent 1px) 0 0 / 24px 24px,#0d1117; }
  :focus-visible { outline-color:#93c5fd; }
  .pill.resumed { background:#172554; }
  #b_run:enabled { color:#062d1c; }
  #b_run:enabled:hover { background:var(--forest); }
  #b_clear:enabled:hover { color:var(--amber); }
  .ctl:not(:disabled):hover,.btn:hover,.guide-link:hover { background:var(--mint); }
  button:disabled { background:var(--wash); color:var(--dim); border-color:var(--line); }
  .tail,#guide[open] { background:var(--paper); }
  #hud-skill .opt3 { color:#ff986b; }
}
"##

private def glyph (outline : String) : Node :=
  el .svg [kv .cls "glyph", kv .viewBox "0 0 24 24", kv .role "presentation"] [
    el .path [kv .d outline]
  ]

private def acornMark : Node :=
  el .svg [kv .cls "acorn", kv .viewBox "0 0 40 42", kv .role "presentation"] [
    el .path [kv .fill "#166534", kv .d "M18 12C18 5 15 4 13 3L15 0Q21 3 21 10C22 2 30 1 37 2Q33 12 22 12Z"],
    el .path [kv .fill "#166534", kv .d "M3 23Q3 10 20 10Q37 10 37 23Q20 18 3 23Z"],
    el .path [kv .fill "#16a34a", kv .d "M6 25Q20 21 34 25C33 35 24 37 20 42C16 37 7 35 6 25Z"],
    el .path [kv .fill "#bbf7d0", kv .d "M10 26L14 25Q14 31 17 35Q11 32 10 26Z"]
  ]

private def acornBot (x y : Int) : List Node :=
  let ink (color shape : String) := el .path [kv .fill color, kv .d shape]
  let eye (left : Int) := ink "#87ffce"
    s!"M{left + 2*x} {24+y}m-.1 -.1a1.6 1.6 0 0 1 3.2 0v1.8a1.6 1.6 0 0 1 -3.2 0Z"
  [ink "#342122" "M17.7 10Q19.3 5.2 15.2 2.9Q14 1.7 17 .4Q18 .1 18.9 1Q22.7 4.8 21.5 9.4Z",
   ink "#b05b2e" "M19 8Q19.9 5.2 16.4 2.4L17.8 1.5Q20.6 3.9 20.4 8.2Z",
   ink "#0b392c" "M19.3 9.1Q21.1 -.2 34.8 1Q34 4.5 32.3 5.8L33 6.1Q30 9 27.3 8.8L27.9 9.7Q23 10.8 19.3 9.1Z",
   ink "#24b96d" "M20.7 8.6Q23.6 1.9 33.2 2Q32.7 3.9 30.1 5.9L31.2 6Q28.5 7.8 25.1 7.9L25.9 9Q23.2 9.3 20.7 8.6Z",
   ink "#80ee9a" "M20.7 8.6Q23.6 1.9 33.2 2Q24.4 5.2 20.7 8.6Z",
   ink "#12513a" "M20.9 9.2Q24.4 5 30.8 3.4Q26.2 5.4 23.3 9Z",
   ink "#fdc17f" "M15.7 2.1L17.5 .9Q18.1 1 18.1 1.6L16.3 2.7Z",
   ink "#301e21" "M5.6 16.2Q20 10 34.4 16.2L34 22.6C33.5 31.4 28.7 34.8 23.4 37.1Q21.9 37.7 20.9 39.2Q20 40.4 19.1 39.2Q18.1 37.7 16.6 37.1C11.3 34.8 6.5 31.4 6 22.6Z",
   ink "#a34c21" "M7 17.3Q20 12 33 17.3C33 32.2 26.5 33.9 22.7 35.8Q21 36.6 20 38Q19 36.6 17.3 35.8C13.5 33.9 7 32.2 7 17.3Z",
   ink "#ea832f" "M7 17Q20 12 32 17Q31.7 26.5 29 30.5Q25 33.9 20 35.6Q19 35.9 19 36.5L16.2 35.1Q6.7 31.3 7 17Z",
   ink "#ffb747" "M7.5 17.5Q19 13 30 17Q29 30 23 33.5Q15 36.4 9.4 28Q7.4 24.3 7.5 17.5Z",
   ink "#ffdc7d" "M8 20Q8.1 30.3 16 32.6Q11 29 10.2 19Z",
   ink "#ffe79a" "M16 32.2L17.4 32.5Q18.1 34.3 19.6 35.4Q17.3 34.5 16 32.2Z",
   ink "#7d391e" "M6.4 19.2L7 22Q19 18.8 33 21.6L34 18.6Q23 13 6.4 19.2Z",
   ink "#ffd976" "M8.1 23.6C8.1 20 11.4 18.7 20 18.7S31.9 20 31.9 23.6Q31.9 32 20 32Q8.1 32 8.1 23.6Z",
   ink "#5d321e" "M7.8 23.3C7.8 19.7 11.4 18.1 20 18.1S32.2 19.7 32.2 23.3Q32.2 31.5 20 31.5Q7.8 31.5 7.8 23.3Z",
   ink "#0b2530" "M8.6 23.6Q8.6 19.1 20 19.1T31.4 23.6Q31.4 30.6 20 30.6Q8.6 30.6 8.6 23.6Z",
   ink "#051821" "M9 23.8Q9 19.1 20 19.1T31 23.8Q31 26.6 29.3 27.6Q17.8 25 10.5 27.4Q9 26 9 23.8Z",
   ink "#32545a" "M9.6 24.9Q8.8 20.4 17.1 20.5L15.3 21.6Q11.4 21.5 9.6 24.9ZM27 21Q30 21.1 30.2 23.4Q29 21.8 27 21Z",
   ink "#447778" "M15.7 28.8Q19.6 29.7 24.3 28.8Q21 31.1 15.7 28.8Z",
   ink "#ffeaa4" "M7.1 21.2L8.7 21.1L8.6 25L7.5 24.8ZM31.3 21.1L32.9 21.2L32.5 24.8L31.4 25Z",
   ink "#2e1c20" "M2.5 17.5C3.5 10.5 10.2 6.2 20 6.2S36.5 10.5 37.5 17.5Q38.1 21.4 34.5 20.7Q20 17.2 5.5 20.7Q1.9 21.4 2.5 17.5Z",
   ink "#5e3125" "M3.7 17.8Q5.7 7.5 20 7.5Q34.3 7.5 36.3 17.8Q36.8 20 34.7 19.3Q20 16 5.3 19.3Q3.2 20 3.7 17.8Z",
   ink "#8e4727" "M4.3 16.5C7.1 6.9 23.5 4.4 31.4 10.9L33.2 15.3Q17 12.6 4.3 16.5Z",
   ink "#b56333" "M5.5 14Q11.1 4.6 26.3 8.2Q13.3 8.4 5.5 14Z",
   ink "#693123" "M5.1 15.4Q6.9 11.1 10.7 10.9Q12.9 12.2 14.7 11.9Q16 9.7 19.1 9.5Q22.2 11.7 24.5 11.4Q25.6 10.3 28.5 10.1Q30.3 12.7 32.2 12.6L34.9 16.7Q20 13 5.1 16.8Z",
   ink "#a4532c" "M5.4 15.7Q7.8 11.7 10.6 11.6Q12.4 14.5 14.8 14Q17.3 10.5 19.2 10.3Q21.9 13.7 24.5 13.5Q26 10.9 28.3 10.8Q30.7 14 32.9 13.8L34.7 16.5Q20 13.4 5.4 16Z",
   ink "#e08c46" "M5.4 15.6Q7 11.3 10.8 11.4L11.8 12.2Q8.8 12.5 7.6 15.2ZM13.3 13.9Q15.3 10.2 19.1 10.2L20 11Q16.8 11.4 15.4 13.8ZM23.3 13.4Q25.4 10.5 28.3 10.7L29 11.5Q26.1 11.8 25.2 13.7Z",
   ink "#f6b35a" "M8.3 11.4Q11.4 8.4 18.3 7.9L16 9Q12 9.5 8.3 11.4ZM6 14.4Q7.7 11.3 10.8 11.6L9.9 12.4Q8.7 12.3 6 14.4ZM13.9 13Q15.7 10.1 19 10.4L18.1 11.2Q16.7 11.2 13.9 13Z",
   ink "#582924" "M4.2 16.8Q20 11.8 35.6 16.8L36.1 18.5Q20 14.3 3.9 19Z",
   ink "#b96532" "M3.8 17Q18.8 12.4 35.8 16.9L36.2 18Q21 14 3.8 18.4Z",
   ink "#ffbb61" "M4.3 16.9Q9.9 14.8 20.7 14.9L14.5 15.8Q8.8 16.1 4 18Z",
   eye 14, eye 23]

private def oakIllustration : Node :=
  let ink (color shape : String) := el .path [kv .fill color, kv .d shape]
  let leaves (color shape : String) := el .path [
    kv .fill color, kv .stroke color, kv .strokeWidth "6", kv .d shape]
  el .svg [kv .cls "oak", kv .viewBox "0 0 540 300", kv .role "presentation"] [
    el .circle [kv .cx "283", kv .cy "161", kv .r "142", kv .fill "#74b8a1", kv .fillOpacity ".11"],
    el .circle [kv .cx "283", kv .cy "161", kv .r "124", kv .fill "#7cd9b2", kv .fillOpacity ".14"],
    el .circle [kv .cx "283", kv .cy "161", kv .r "107", kv .fill "#90dfb3", kv .fillOpacity ".17"],
    el .circle [kv .cx "283", kv .cy "161", kv .r "78", kv .fill "#ffdfa0"],
    ink "#386c64" "M0 300Q65 263 140 217T279 198L343 188Q403 178 455 184T540 166V300H0Z",
    ink "#528b72" "M68 281Q173 215 228 230Q347 251 425 205Q482 179 540 192V300H68Z",
    ink "#83b58a" "M110 296Q221 238 314 231Q364 227 402 247Q493 216 540 214V300H110Z",
    ink "#254e45" "M126 272Q198 250 269 253Q361 226 487 255L540 241V300H126Z",
    ink "#122f2b" "M0 300Q128 254 251 258Q309 244 350 244Q385 240 418 251T540 254V300Z",
    ink "#0d2927" "M323 249C348 238 351 226 350 201L340 190L311 176L282 176L264 167L281 172L310 170L293 145L318 171L344 181L326 151L329 126L333 149L352 173L363 155L363 128L367 111L369 142L385 127L371 149L365 172L358 195L375 186L394 164L395 137L401 161L425 146L413 162L400 170L392 182L417 176L447 164L429 178L392 187L366 202Q360 237 384 246L356 244L346 249Z",
    leaves "#0e332e" "M237 153Q221 146 236 135Q224 118 251 114Q244 94 272 94Q272 72 304 78Q316 48 349 67Q370 47 391 71Q418 59 425 85Q456 78 454 100Q478 97 476 119Q503 117 494 143Q509 161 480 162Q470 176 447 165Q423 177 419 155Q400 163 392 145Q375 157 363 141Q354 160 337 150Q312 165 299 151Q286 169 272 157Q250 168 237 153Z",
    leaves "#1c513d" "M225 141Q222 125 237 121Q230 105 257 108Q260 86 284 95Q278 77 303 74Q315 53 333 68Q342 46 360 56Q387 40 394 64Q416 61 424 80Q440 73 457 93L466 111Q447 106 445 125Q420 116 409 138Q382 126 375 142Q354 122 339 141Q326 131 314 147Q301 135 285 144Q278 136 261 148Q243 134 225 141Z",
    leaves "#367859" "M235 115Q241 104 258 109Q257 96 277 97Q274 78 300 81Q306 60 326 64Q334 50 350 53Q382 35 389 61Q412 56 413 76Q443 70 445 94Q433 88 413 100Q394 92 389 110Q373 93 357 111Q338 101 324 115Q316 107 294 123Q283 113 262 129Q258 113 235 115Z",
    ink "#67a96e" "M265 100Q272 91 281 93Q277 72 304 77Q306 53 325 61Q335 42 355 50Q372 33 387 53Q414 47 418 70Q445 66 450 90Q436 81 430 87Q425 74 409 81Q403 63 380 71Q378 58 359 66Q346 53 332 71Q317 66 309 89Q288 83 282 100Z",
    ink "#9ac77c" "M291 79Q291 69 305 72Q307 53 325 59Q335 43 351 50Q365 34 383 48Q366 43 358 56Q346 49 332 62Q310 59 307 76Z",
    ink "#518d54" "M296 105Q307 85 326 91Q340 72 355 86Q368 77 381 90Q363 85 354 97Q338 85 323 104Q312 97 296 105M387 126Q400 108 414 114Q423 98 439 104Q424 105 418 123Q404 114 387 126",
    ink "#163f31" "M389 170Q406 159 421 165Q427 151 443 156Q458 136 484 146Q494 141 506 155Q498 168 472 164Q460 179 445 170Q425 185 415 173Z",
    ink "#347759" "M415 162Q424 140 441 145Q452 130 463 139Q481 126 490 143Q504 138 508 156Q495 145 480 153Q464 141 446 155Q432 149 415 162Z",
    ink "#143c30" "M210 169Q208 158 217 156Q216 144 237 147Q245 131 262 144Q279 134 284 149Q310 145 313 170Q294 168 285 174Q265 165 253 175Q242 165 227 177Z",
    ink "#438960" "M213 157Q213 146 227 148Q237 129 252 137Q270 127 276 143Q292 136 303 153Q285 148 274 155Q256 145 245 158Q234 149 213 157Z",
    ink "#132f2b" "M280 251L285 230L290 245L296 239L293 250L310 250L314 243L319 248L323 233L325 248L333 242L330 254L382 253L392 238L390 248L399 237L394 251L404 243L407 251L422 249L427 240L429 251L447 242L442 256Z",
    ink "#2c6658" "M228 276Q262 263 299 267Q257 266 228 276M284 259Q314 252 331 254Q302 255 284 259M385 256Q420 258 442 271Q406 258 385 256M442 278Q488 284 534 267Q494 288 442 278Z",
    ink "#a5c687" "M234 147Q243 130 253 137Q244 135 234 147M302 101Q315 88 326 92Q317 92 302 101M364 79Q376 62 388 74Q378 68 364 79M408 91Q425 76 437 94Q422 81 408 91M321 118Q337 104 350 115Q340 108 321 118",
    ink "#0d221f" "M191 270Q234 257 277 270Q234 281 191 270",
    el .svg [kv .x "192", kv .y "185", kv .width "84", kv .height "84", kv .viewBox "0 0 40 40",
      kv .role "presentation"] (acornBot 1 0)
  ]

private def terrainHex : Nat → String
  | 0 => "#3a6ea5"
  | 1 => "#d9c58b"
  | 2 => "#7da05e"
  | 3 => "#5c8a3f"
  | 4 => "#2e6b2f"
  | 5 => "#8a8a8a"
  | 6 => "#b0b0b0"
  | 7 => "#d4a017"
  | _ => "#0a0e14"

private def optionColor : Nat → String
  | 0 => "#7ee787"
  | 1 => "#e3b341"
  | 2 => "#c75d2c"
  | _ => "#484f58"

private def optionClass : Nat → String
  | 0 => "v opt1"
  | 1 => "v opt2"
  | 2 => "v opt3"
  | _ => "v none"

private def dayPhaseLabel : Nat → String
  | 0 => "dawn"
  | 1 => "morning"
  | 2 => "noon"
  | 3 => "afternoon"
  | 4 => "dusk"
  | 5 => "evening"
  | 6 => "midnight"
  | _ => "pre-dawn"

private def facingArrowPoints (cx cy : Int) (facing : Nat) (reach : Int := 5) : String :=
  match facing with
  | 0 => s!"{cx},{cy - reach} {cx - 4},{cy + 4} {cx + 4},{cy + 4}"
  | 1 => s!"{cx},{cy + reach} {cx - 4},{cy - 4} {cx + 4},{cy - 4}"
  | 2 => s!"{cx + reach},{cy} {cx - 4},{cy - 4} {cx - 4},{cy + 4}"
  | _ => s!"{cx - reach},{cy} {cx + 4},{cy - 4} {cx + 4},{cy + 4}"

private def hiddenViewInputs (q : ViewQuery) : List Node :=
  (if q.mode == .paused then [vd .input [kv .type "hidden", kv .name "view", kv .value "paused"]] else []) ++
  (match q.frame with
    | some n => [vd .input [kv .type "hidden", kv .name "frame", kv .value (toString n)]]
    | none => []) ++
  (match q.run with
    | some r => [vd .input [kv .type "hidden", kv .name "run", kv .value (runHex r)]]
    | none => []) ++
  (match q.epoch with
    | some e => [vd .input [kv .type "hidden", kv .name "epoch", kv .value (toString e)]]
    | none => []) ++
  (if q.refresh != .auto then [vd .input [kv .type "hidden", kv .name "refresh", kv .value q.refresh.tag]] else []) ++
  (if q.inside then [vd .input [kv .type "hidden", kv .name "inside", kv .value "1"]] else []) ++
  (match q.openSection with
    | some s => [vd .input [kv .type "hidden", kv .name "open", kv .value s.tag]]
    | none => []) ++
  (if q.stream then [vd .input [kv .type "hidden", kv .name "stream", kv .value "1"]] else [])

def effectiveRefreshSeconds (phase : Phase) (q : ViewQuery) : Option Nat :=
  match q.refresh with
  | .off => none
  | .sec1 => some 1
  | .sec2 => some 2
  | .sec5 => some 5
  | .auto =>
    if q.watch then some 1
    else
      match phase with
      | .starting _ | .stopping _ | .archiving => some 1
      | .running _ =>
        if q.stream then some 5
        else if q.mode == .live then some 2
        else none
      | .idle => none

theorem effectiveRefreshSeconds_stream_running (gen : UInt64) (q : ViewQuery)
    (hRefresh : q.refresh = .auto) (hStream : q.stream = true) (hWatch : q.watch = false) :
    effectiveRefreshSeconds (.running gen) q = some 5 := by
  simp [effectiveRefreshSeconds, hRefresh, hStream, hWatch]

private def formatPermilleScore (score : Option Nat) (scale : Nat) : String :=
  match score with
  | none => "—"
  | some s =>
    if scale == 1000 then formatDecimal1 s ++ "%"
    else if scale == 0 then toString s
    else formatDecimal1 (s * 1000 / scale) ++ "%"

private def kvRow (label value : String) (broken : Bool := false) : Node :=
  el .div [kv .cls "kv"] [
    el .span [] [txt label],
    el .b (if broken then [kv .cls "broken"] else []) [txt value]
  ]

private def stageColumns := StageBmp.columns

private def stageRows := StageBmp.rows

private def mapTileSize : Nat := 24

private def facingDelta : Nat → Int × Int
  | 0 => (0, -1)
  | 1 => (0, 1)
  | 2 => (1, 0)
  | _ => (-1, 0)

private def facingName : Nat → String
  | 0 => "north"
  | 1 => "south"
  | 2 => "east"
  | _ => "west"

private def paintedPath (ink shape : String) : Node :=
  el .path [kv .fill ink, kv .d shape]

private def terrainArt (kind variant : Nat) : List Node :=
  let layer := paintedPath
  match kind with
  | 0 => [
    layer "#306599" (if variant == 0 then "M0 7Q6 2 12 7T24 7V18Q19 21 12 18T0 18Z" else "M0 7Q6 12 12 7T24 7V18Q19 15 12 18T0 18Z"),
    layer "#62aac5" (if variant == 0 then "M0 7Q6 2 12 7T24 7Q18 14 12 9T0 7Z" else "M3 18Q9 13 15 18Q10 16 3 20Z"),
    layer "#a1d8dc" "M2 5H8L6 6H0ZM15 15H20L18 16H13Z"]
  | 1 => [
    layer "#c6ac74" "M2 14L5 13L8 15H3ZM15 4H18V6H15ZM20 17H22V18H20Z",
    layer "#f4de9d" (if variant == 0 then "M3 11H9L8 12H2ZM12 20L19 19L18 21H12Z" else "M11 7L17 5L16 8H11ZM2 19H5L4 21H2Z")]
  | 2 => [
    layer "#749756" (if variant == 0 then "M0 14L8 12L20 16L24 15V19L13 20L6 17L0 19Z" else "M1 3L12 2L20 6L13 8L5 6Z"),
    layer "#548147" (if variant == 0 then "M5 16L3 12L7 15L8 10L9 15L12 13L10 17ZM17 5H20V6H17Z" else "M14 8L11 4L15 7L17 3L17 7L20 6L18 9ZM3 18H6V19H3Z"),
    layer "#b1ce79" (if variant == 0 then "M5 13L3 10L7 13L8 8L9 13L12 11L10 15Z" else "M14 6L12 3L15 5L17 1L17 5L20 4L18 7Z")]
  | 3 => [
    layer "#356338" "M1 14Q1 9 7 7Q11 3 19 8L22 14Q25 20 18 21L12 20Q6 25 2 20Z",
    layer "#42753b" (if variant == 0 then
      "M1 13Q1 8 6 8Q6 2 13 2Q18 2 18 7Q24 6 23 14L20 18Q13 22 11 18Q4 21 1 16Z"
      else "M2 10Q4 3 11 6Q14 2 19 5Q23 7 21 12Q25 17 17 19L11 17Q5 22 2 16Z"),
    layer "#689b40" (if variant == 0 then
      "M2 14Q-1 7 7 6Q6 1 13 2Q20 2 18 8Q24 8 22 14L19 12L16 15L12 12Q12 18 7 17L6 14Z"
      else "M1 12Q3 4 8 5L12 8Q12 3 17 4Q23 4 21 11L17 10L17 13L14 12L10 17L7 14L5 15Z"),
    layer "#97c653" (if variant == 0 then
      "M1 11Q2 7 7 7Q7 10 5 11L5 9ZM8 6Q11 1 16 4L13 6L11 5L9 8ZM13 11Q16 7 20 10L16 12Z"
      else "M2 10Q3 5 9 7L7 10L5 9L4 12ZM13 8Q15 3 20 7L16 8L15 10ZM7 13L10 10L13 11L10 14Z"),
    layer "#bdd966" "M3 8L5 7L4 9ZM11 4L13 3L12 5Z",
    layer "#37673a" "M3 17L6 18L7 20ZM16 16L20 14L18 17ZM12 20L15 17L14 20Z"]
  | 4 => [
    layer "#174b35" "M3 19L8 13L18 12L24 18L20 21L13 23L5 22Z",
    layer "#a16a39" "M10 14H14V23H10Z",
    layer "#c38945" "M10 16H11V23H10Z",
    layer "#103f34" (if variant == 0 then "M12 1L19 10L17 9L22 15H19L24 19L16 20L13 22L8 20L0 19L5 14L2 15L7 9L5 10Z"
      else "M12 2L20 11L17 11L21 16L18 15L23 19L15 21H8L1 18L6 15H4L7 10L4 11Z"),
    layer "#338155" (if variant == 0 then
      "M12 1L19 9L15 8L21 14L17 13L22 18L15 17L13 20L9 17L2 18L7 13L3 14L9 8L5 9Z"
      else "M12 2L20 10L16 9L20 14L16 13L21 18L14 17L11 19L3 17L8 13L5 14L9 9L5 10Z"),
    layer "#1a5d47" "M12 2L19 9L15 8L20 14L16 13L21 18L14 17L12 19L14 15L12 13L14 11L11 10L13 8Z",
    layer "#82ba57" (if variant == 0 then
      "M12 1L5 9L11 7ZM8 10L4 14L10 12L11 9ZM7 15L3 18L9 16L10 14Z"
      else "M12 2L5 10L10 8ZM9 10L6 14L11 11ZM8 14L4 17L10 16L11 13Z"),
    layer "#c6db68" "M12 1L8 6L11 5ZM8 10L6 12L9 10Z"]
  | 5 => [
    layer "#555e6e" "M0 20L6 9L15 5L24 18L21 22H3Z",
    layer "#717b85" "M1 18L9 3L14 10L17 6L23 19L12 17Z",
    layer "#afb5af" "M1 18L9 3L10 10L7 12L6 16ZM12 15L17 6L17 12Z",
    layer "#e4e5da" "M5 10L9 3L13 10L9 8L8 11L7 9ZM15 10L17 6L20 11L17 9Z"]
  | 6 => [
    layer "#838990" "M2 16L6 8L14 5L22 12L20 19L9 21L2 19Z",
    layer "#666e7a" "M3 13L6 7L15 4L21 10L18 16L11 19L4 16Z",
    layer "#959ea4" "M4 11L6 7L15 4L21 10L13 15L6 14Z",
    layer "#dae0da" (if variant == 0 then "M4 11L6 7L15 4L16 8L10 11Z" else "M6 8L15 4L18 7L13 10L8 11Z")]
  | 7 => [
    layer "#986222" "M2 13L8 6L18 6L23 14L17 21L7 19Z",
    layer "#ffdb51" "M2 10L12 2L21 9L14 18L6 16Z",
    layer "#ffe994" "M2 10L12 2L10 10Z",
    layer "#eaa12a" "M10 10L21 9L14 18Z",
    layer "#fffbca" "M6 6L12 2L10 6ZM17 17H21V20H17Z"]
  | _ => []

private def foliage (v : Nat) : List Node :=
  let crown (x y size shape : Nat) := el .svg [
    kv .x (toString x), kv .y (toString y), kv .width (toString size), kv .height (toString size),
    kv .viewBox "0 0 24 24", kv .role "presentation"] (terrainArt 3 shape)
  let fern (x y size : Nat) := el .svg [
    kv .x (toString x), kv .y (toString y), kv .width (toString size), kv .height (toString size),
    kv .viewBox "0 0 20 20", kv .role "presentation"] [
      paintedPath "#396939" "M2 10L7 11L6 4L11 9L14 7L13 12L19 10L13 16L9 18L5 15Z",
      paintedPath "#508139" "M1 7Q6 5 9 11L7 1Q14 6 12 11L16 7L18 8L16 11L20 10L12 16L6 12Z",
      paintedPath "#85b54e" "M1 6Q7 6 8 12Q4 11 1 6M8 1Q13 4 11 12L9 7ZM12 10Q12 6 18 4Q16 10 12 10M14 13L19 9L17 13Z",
      paintedPath "#b5d66b" "M1 6Q4 5 6 9L2 8ZM8 1L11 5L9 5ZM14 7L18 4L16 7Z"]
  match v with
  | 0 => terrainArt 3 0
  | 1 => [crown 2 4 20 1, fern 1 0 10]
  | 2 => [crown 10 0 14 1, crown 0 7 17 0]
  | 3 => [crown 1 0 19 1, fern 12 10 12]
  | 4 => [fern 5 1 18, fern 0 12 12]
  | _ => [fern 0 3 13, fern 8 8 16]

private def tileArt (k v : Nat) : List Node :=
  [el .rect [kv .width (toString mapTileSize), kv .height (toString mapTileSize),
    kv .cls "ground", kv .fill (terrainHex k)]] ++
  if k == 3 then foliage v
  else if v ≥ 2 && k ≤ 2 then []
  else terrainArt k v

private def terrainLibrary : Node :=
  el .defs [] ((List.range 8).flatMap fun k =>
    (List.range (StageBmp.variantCount k)).map fun v =>
      el .g [kv .id s!"tile-{k}-{v}"] (tileArt k v))

private def terrainName : Nat → String
  | 0 => "water"
  | 1 => "sand"
  | 2 => "grass"
  | 3 => "forest"
  | 4 => "tree"
  | 5 => "mountain"
  | 6 => "stone"
  | 7 => "ore"
  | _ => "unknown"

private def waterEdge (coast x y : Nat) : Node :=
  let sides := (if coast &&& 1 != 0 then "M0 0H24V2Q19 4 12 2T0 2Z" else "") ++
    (if coast &&& 2 != 0 then "M0 24H24V22Q19 20 12 22T0 22Z" else "") ++
    (if coast &&& 4 != 0 then "M24 0V24H22Q20 19 22 12T22 0Z" else "") ++
    (if coast &&& 8 != 0 then "M0 0V24H2Q4 19 2 12T2 0Z" else "")
  el .svg [kv .x (toString x), kv .y (toString y), kv .width "24", kv .height "24",
    kv .viewBox "0 0 24 24", kv .role "presentation"] [paintedPath "#93dbe1" sides]

private def stageTrail (trail : List FrameSummary) (left top : Int) : Node := Id.run do
  let mut points := #[]
  let mut last : Option (Int × Int) := none
  for s in StageBmp.recentTrail trail do
    let x := s.x - left
    let y := s.y - top
    if 0 ≤ x && x < stageColumns && 0 ≤ y && y < stageRows && last != some (x,y) then
      points := points.push s!"M{x.toNat * mapTileSize + mapTileSize / 2} {y.toNat * mapTileSize + mapTileSize / 2}h0.1"
    last := some (x,y)
  let d := String.join points.toList
  return el .g [kv .cls "trail"] [
    el .path [kv .d d, kv .stroke "#14374a", kv .strokeWidth "5.5"],
    el .path [kv .d d, kv .stroke "#bdf4ff", kv .strokeWidth "3"]
  ]

private def stageTarget (f : ServerFrame) (left top : Int) : Node :=
  if f.gkind != 1 then .empty
  else
    let tx := f.gx - left
    let ty := f.gy - top
    let inside := 0 ≤ tx && tx < stageColumns && 0 ≤ ty && ty < stageRows
    let px : Int := tx * mapTileSize + mapTileSize / 2
    let py : Int := ty * mapTileSize + mapTileSize / 2
    let x := if inside then px else max 20 (min ((stageColumns * mapTileSize : Nat) - 20 : Int) px)
    let y := if inside then py else max 20 (min ((stageRows * mapTileSize : Nat) - 20 : Int) py)
    let radius := if f.gx == f.summary.x && f.gy == f.summary.y then "20" else "17"
    el .svg [kv .x (toString (x - 24)), kv .y (toString (y - 24)),
        kv .width "48", kv .height "48", kv .viewBox "-4 -4 48 48", kv .role "presentation"] (
      if inside then
        [el .circle [kv .cx "20", kv .cy "20", kv .r radius, kv .fill "none",
           kv .stroke "#342516", kv .strokeWidth "5"],
         el .circle [kv .cx "20", kv .cy "20", kv .r radius, kv .fill "none",
           kv .stroke "#ffe260", kv .strokeWidth "3"],
         el .circle [kv .cx "20", kv .cy "20", kv .r "6", kv .fill "#ffe260",
           kv .stroke "#342516", kv .strokeWidth "2"]]
      else
        [el .path [kv .d "M20 1L39 20L20 39L1 20Z", kv .fill "#ffda54", kv .stroke "#271f0e", kv .strokeWidth "2"],
         paintedPath "#332618" "M14 10V30H17V23L27 20L24 16L27 12L17 14V10Z"])

private def botMarker (cx cy : Int) (facing : Nat) (sight : List Node := []) : List Node :=
  let (x, y) := facingDelta facing
  let tip := facingArrowPoints (cx + 20 * x) (cy + 20 * y) facing 4
  [el .circle [kv .cx (toString cx), kv .cy (toString cy), kv .r "17.2", kv .fill "#fff",
      kv .stroke "#082535", kv .strokeWidth "1.4"],
   el .svg [kv .x (toString (cx - 16)), kv .y (toString (cy - 16)), kv .width "32", kv .height "32",
      kv .viewBox "0 0 40 40", kv .role "presentation"] (acornBot x y)] ++ sight ++ [
    el .polygon [kv .points tip, kv .stroke "#082535", kv .strokeWidth "1.5", kv .fill "#fff"]]

private def foodSprite : List Node :=
  [el .circle [kv .cx "12", kv .cy "14", kv .r "8.5", kv .fill "#ff9839",
      kv .stroke "#4b2919", kv .strokeWidth "2"],
   paintedPath "#fff2ac" "M6 14Q6 8 12 8L10 11L8 15Z",
   paintedPath "#c35225" "M7 20L15 18L20 12Q20 22 11 22Z",
   paintedPath "#16432c" "M11 9L8 2L11 1L12 6Q15 0 22 2L20 7L14 9Z",
   paintedPath "#96d767" "M13 7Q16 2 20 3L18 6Z"]

private def deerSprite : List Node :=
  let limbs := "M6 22L7 15M10 22L11 15M16 22L15 15M4 12L2 10M16 7L12 1M17 6L18 1M13 4L10 4M18 4L21 2"
  [el .path [kv .d limbs, kv .fill "none", kv .stroke "#ffdda1", kv .strokeWidth "3.4"],
   el .path [kv .d limbs, kv .fill "none", kv .stroke "#462b19", kv .strokeWidth "2"],
   el .path [kv .d "M4 11Q5 9 13 10L15 7L12 5L17 5L21 7L23 10L21 12L19 11L17 17H6Q2 16 4 11Z",
      kv .fill "#d88a43", kv .stroke "#40251b", kv .strokeWidth "1.5"],
   paintedPath "#ffdd9b" "M4 12L9 10L13 11L8 12L6 15ZM13 15L16 12L16 16L9 16Z",
   paintedPath "#321c12" "M18 7H20V9H18ZM21 9H24V11H21Z"]

private def spriteAt (cx cy : Int) (size : Nat) (art : List Node) : Node :=
  el .svg [kv .x (toString (cx - (size / 2 : Nat))), kv .y (toString (cy - (size / 2 : Nat))),
    kv .width (toString size), kv .height (toString size), kv .viewBox "0 0 24 24",
    kv .role "presentation"] art

private def stageSight (f : ServerFrame) (ax ay : Int) : List Node := Id.run do
  let span := 11 * mapTileSize
  let r : Int := span / 2
  let outline := [kv .x (toString (ax - r)), kv .y (toString (ay - r)),
    kv .width (toString span), kv .height (toString span), kv .fill "none"]
  let mut nodes := #[
    el .rect (outline ++ [kv .stroke "#0a243d", kv .strokeWidth "4"]) [],
    el .rect (outline ++ [kv .stroke "#7bdcff", kv .strokeWidth "2", kv .strokeDasharray "7 5"]) [],
    el .path [kv .fill "none", kv .stroke "#b2f2ff", kv .strokeWidth "4",
      kv .d s!"M{ax-r} {ay-r+16}v-16h16M{ax+r-16} {ay-r}h16v16M{ax+r} {ay+r-16}v16h-16M{ax-r+16} {ay+r}h-16v-16"]]
  for idx in [:121] do
    let extra := f.tileExtra[idx]?.getD 0
    if extra > 0 then
      let dx := (idx % 11 : Nat) - (5 : Int)
      let dy := (idx / 11 : Nat) - (5 : Int)
      let px := ax + dx * mapTileSize
      let py := ay + dy * mapTileSize
      let food := extra % 2 == 1
      let deer := (extra / 2) % 2 == 1
      let shared := food && deer || idx == 60
      let shift : Int := if idx == 60 then 10 else if shared then 5 else 0
      if food then
        nodes := nodes.push (spriteAt (px - shift) (py + shift) (if shared then 14 else 21) foodSprite)
      if deer then
        nodes := nodes.push (spriteAt (px + shift) (py - shift) (if shared then 16 else 24) deerSprite)
  return nodes.toList

private def itemArt (name : String) : List Node :=
  match name with
  | "wood" => [
      paintedPath "#613d2a" "M2 11L14 3Q20 1 23 8V12L10 21L4 20L1 16Z",
      paintedPath "#b66c3c" "M3 11L14 4Q19 2 21 8L9 17Z",
      paintedPath "#edbe78" "M2 13L5 11L9 13L11 17L8 20H5L2 17Z",
      paintedPath "#815030" "M4 14L7 13L9 16L7 18L5 17ZM8 10L15 5L17 6L10 11Z"]
  | "stone" => terrainArt 6 0
  | "food" => foodSprite
  | "gold" => [
      paintedPath "#8a541c" "M1 15L5 9L17 5L22 10L23 16L10 21L1 19Z",
      paintedPath "#ebb12b" "M2 15L6 9L17 6L21 11L22 15L9 19L2 18Z",
      paintedPath "#fff19f" "M6 9L17 6L20 9L9 13Z",
      paintedPath "#be7617" "M2 15L9 13L10 19L2 18Z"]
  | "axe" => [
      paintedPath "#8e512e" "M4 21L15 1L19 3L8 23Z",
      paintedPath "#38535c" "M5 4L13 6L18 5L23 8L19 17L12 11L4 9Z",
      paintedPath "#8bafb9" "M6 5L13 7L18 6L22 9L18 15L12 10L5 8Z",
      paintedPath "#e5f2ec" "M20 8L22 9L18 15L16 13Z"]
  | "boat" => [
      paintedPath "#693d24" "M1 11L14 6L23 9L21 17L11 21L4 18Z",
      paintedPath "#d48644" "M1 10L14 5L23 9L13 15Z",
      paintedPath "#935730" "M5 10L14 7L20 9L13 12Z",
      paintedPath "#f5bc70" "M3 13L12 16L22 11L20 15L12 19L5 16Z"]
  | _ => []

private def icon24 (art : List Node) : Node :=
  el .svg [kv .viewBox "0 0 24 24", kv .cls "object-icon", kv .role "presentation"] art

private def inventoryItem (name amount : String) (held : Bool) : Node :=
  el .span [kv .cls (if held then "item" else "item off")] [
    icon24 (itemArt name), el .span [] [txt name], el .b [] [txt amount]
  ]

private def actionBadge (name : String) : Node :=
  let icon := match name with
    | "north" => glyph "M12 21V3M4 11L12 3L20 11"
    | "south" => glyph "M12 3V21M4 13L12 21L20 13"
    | "east" => glyph "M3 12H21M13 4L21 12L13 20"
    | "west" => glyph "M21 12H3M11 4L3 12L11 20"
    | "wait" => glyph "M20 12A8 8 0 1 1 4 12A8 8 0 1 1 20 12M12 7V12L15 14"
    | "harvest" => glyph "M4 21L16 6M7 4Q14 1 21 15M7 5L3 9L10 8"
    | "craft axe" => icon24 (itemArt "axe")
    | "craft boat" => icon24 (itemArt "boat")
    | "eat" => icon24 foodSprite
    | _ => glyph "M12 5V12M12 17V18"
  el .span [kv .cls "action-badge"] [icon]

private def goalHolding (f : ServerFrame) : Node :=
  let held (name label : String) :=
    el .span [kv .cls "held"] [icon24 (itemArt name), txt label]
  let amount (name : String) (count : Nat) := held name s!"{formatNatCommas count} held"
  let tool (name : String) (owned : Bool) := held name (if owned then "Owned" else "Not owned")
  match decodeGoalKind f.gkind, decodeGoalItem f.gitem with
  | some (some .collect), some (some (.inl .wood)) => amount "wood" f.wood
  | some (some .collect), some (some (.inl .stone)) => amount "stone" f.stone
  | some (some .collect), some (some (.inl .gold)) => amount "gold" f.gold
  | some (some .collect), some (some (.inl .food)) => amount "food" f.food
  | some (some .craft), some (some (.inr .axe)) => tool "axe" f.axe
  | some (some .craft), some (some (.inr .boat)) => tool "boat" f.boat
  | _, _ => .empty

private def terrainKey : Node :=
  let terrain := (List.range 8).map fun idx =>
    el .span [kv .cls "key-item"] [
      icon24 (tileArt idx 0), txt (terrainName idx)]
  el .div [kv .cls "terrain-key"] (terrain ++ [
    el .span [kv .cls "key-item"] [icon24 foodSprite, el .span [kv .cls "sensor-dot"] [], txt "food"],
    el .span [kv .cls "key-item"] [icon24 deerSprite, el .span [kv .cls "sensor-diamond"] [], txt "deer"]
  ])

private def adjacentIndex (direction : Nat) : Nat :=
  let (dx, dy) := facingDelta direction
  (dy + 5).toNat * 11 + (dx + 5).toNat

private def mapSymbols (stream : Bool) : Node :=
  el .section [kv .cls "map-symbols", kv .ariaLabel "Terrain key"] [
    el .div [kv .cls "field-heading"] [txt (if stream then "Map key" else "Terrain key")],
    el .div [kv .cls "map-symbol-list"] (
      (List.range 8).map (fun idx => el .span [kv .cls "key-item"] [
        icon24 (tileArt idx 0), txt (terrainName idx).capitalize]) ++
      if stream then [
        el .span [kv .cls "key-item"] [icon24 foodSprite, txt "Food"],
        el .span [kv .cls "key-item"] [icon24 deerSprite, txt "Deer"]]
      else []),
    whenNode (!stream) (el .span [kv .cls "no-sensor"] [txt "No sight data for this earlier frame."])
  ]

private def craftCost (wood stone : Nat) : String :=
  s!"{wood} wood" ++ (if stone == 0 then "" else s!" and {stone} stone")

private def axeCost := craftCost Acorn.FeatureConstants.axeWood Acorn.FeatureConstants.axeStone

private def boatCost := craftCost Acorn.FeatureConstants.boatWood Acorn.FeatureConstants.boatStone

private def goalRule (f : ServerFrame) : String :=
  match decodeGoalKind f.gkind, decodeGoalItem f.gitem with
  | some (some .reach), _ => "Gold marks the destination, even on unmapped terrain."
  | some (some .survive), _ => "Every step counts, including waits."
  | some (some .collect), some (some (.inl .wood)) => "Only tree tiles yield wood. Forest is ground cover."
  | some (some .collect), some (some (.inl .stone)) => "Harvesting stone yields stone."
  | some (some .collect), some (some (.inl .gold)) => "Harvesting ore yields gold."
  | some (some .collect), some (some (.inl .food)) => "Moving onto food adds it to the pack."
  | some (some .craft), some (some (.inr .axe)) => s!"An axe takes {axeCost}."
  | some (some .craft), some (some (.inr .boat)) => s!"A boat takes {boatCost}."
  | _, _ => ""

private def fieldGuide (f : ServerFrame) : Node :=
  let terrainAt (label : String) (idx : Nat) (hint : Option String := none) :=
    el .div ([kv .cls "local-tile"] ++ match hint with | some t => [kv .title t] | none => []) [
      match f.tiles[idx]? with
      | some k => icon24 (tileArt k 0)
      | none => el .span [kv .cls "unreported"] [txt "—"],
      el .div [] [
        el .span [kv .cls "tile-label"] [txt label],
        el .b [] [txt (match f.tiles[idx]? with | some k => (terrainName k).capitalize | none => "Unknown")]
      ]
    ]
  let entry (art : List Node) (name : String) (count : Nat) :=
    el .div [kv .cls (if count > 0 then "field-item found" else "field-item")] [
      icon24 art, el .span [] [txt name], el .b [] [txt (toString count)]
    ]
  let tiles := f.tiles.toList
  let extras := f.tileExtra.toList
  el .section [kv .cls "field-guide", kv .ariaLabel "Local tiles and viewer pose"] [
    el .div [kv .cls "footing"] [
      terrainAt "Current tile" 60,
      terrainAt s!"Viewer · facing {facingName f.summary.facing}" (adjacentIndex f.summary.facing)
        (some "Facing is viewer-only pose context, not in Acorn’s observation. Harvest acts on this adjacent tile.")
    ],
    el .div [kv .cls "field-list"] [
      el .div [kv .cls "field-heading", kv .title "Tiles containing each resource or animal. Several deer on one tile give a single signal."] [txt "Tiles in sight"],
      entry (terrainArt 4 0) "Tree" (tiles.countP (· == 4)),
      entry (terrainArt 6 0) "Stone" (tiles.countP (· == 6)),
      entry (terrainArt 7 0) "Ore" (tiles.countP (· == 7)),
      entry foodSprite "Food" (extras.countP (fun v => v % 2 == 1)),
      entry deerSprite "Deer" (extras.countP (fun v => (v / 2) % 2 == 1))
    ],
    el .div [kv .cls "goal-rule"] [txt (goalRule f)]
  ]

private def readingDisclosure (query : ViewQuery) (autoRefresh : Bool) (target : OpenDisclosure)
    (anchorId : String) (detailsAttrs : List Attr) (label : String) (body : List Node) : Node :=
  let isOpen := query.openSection == some target
  if autoRefresh && !isOpen then
    let openHref := { query with refresh := .off, openSection := some target }.href ++ "#" ++ anchorId
    el .div detailsAttrs [
      el .a [kv .cls "disclosure-link", kv .href openHref,
        kv .title "Open this explanation with page refresh off. The run continues."] [txt label]
    ]
  else
    let attrs := if isOpen then detailsAttrs ++ [flg .openAttr] else detailsAttrs
    el .details attrs (el .summary [] [txt label] :: body)

private def worldGuide (query : ViewQuery) (autoRefresh : Bool) : Node :=
  let rule (art : List Node) (label description : String) :=
    el .p [] [el .b [] (art ++ [txt label]), txt description]
  readingDisclosure query autoRefresh .world "world-rules" [kv .cls "cite world-guide surface"]
    "How does this world work?" [
      el .div [kv .id "world-rules", kv .cls "body"] [
        rule [el .svg [kv .viewBox "-6 -6 52 52", kv .cls "object-icon", kv .role "presentation"] (botMarker 20 20 2)]
          "Moving" "The white arrow shows where Acorn faces (viewer pose overlay, not in Acorn’s observation). The chosen move can point elsewhere. Acorn turns when it moves. Mountains block movement. Crossing water requires a boat.",
        rule [el .span [kv .cls "key-target"] []]
          "Travel" "A gold ring marks the destination. A gold diamond marks a target beyond the camera. On Reach goals Acorn senses the relative offset and distance to the target, never absolute coordinates.",
        rule [icon24 (terrainArt 4 0), icon24 (terrainArt 6 0), icon24 (terrainArt 7 0)]
          "Gathering" "Harvest acts on the tile ahead. Only tree tiles yield wood. Forest tiles provide ground cover. Stone tiles yield stone and ore tiles yield gold.",
        rule [icon24 (itemArt "axe"), icon24 (itemArt "boat")]
          "Crafting" s!"An axe takes {axeCost} and increases the wood gathered. A boat takes {boatCost}.",
        rule [icon24 foodSprite, icon24 deerSprite]
          "Food and deer" "Acorn picks up food by moving onto its tile and can eat food from its pack. Deer wander on their own. Counts show occupied tiles, so two deer on one tile count once.",
        rule [glyph "M14 2L4 14H11L10 22L20 10H13Z"]
          "Energy" "With too little energy for the chosen action, Acorn rests instead. The previous step reports what just happened. The final capture pairs the last action with its result.",
        el .p [kv .cls "fine"] [txt "The Acorn Bot marks the agent’s position on the viewer map. Neither absolute map coordinates nor facing direction are in Acorn’s observation (viewer pose only). World rules · AcornWorlds.WorldDynamics, WorldState, Task, Observation and Terrain."]
      ]
    ]

private def selectedAction (name : String) : String :=
  match name with
  | "north" | "south" | "east" | "west" => s!"Move {name}"
  | _ => name.capitalize

private def stepEvent (f : ServerFrame) : Node :=
  let events := [
    if (f.ev &&& 32) != 0 then "moved" else "",
    if (f.ev &&& 8) != 0 then "picked up food" else "",
    if (f.ev &&& 1) != 0 then "harvested" else "",
    if (f.ev &&& 2) != 0 then "ate" else "",
    if (f.ev &&& 4) != 0 then "crafted" else ""].filter (· != "")
  let exhausted := (f.ev &&& 16) != 0
  el .span [kv .cls "step-event", kv .title "The recorded result arrives with the observation. On the final capture it belongs to the last action shown."] [
    txt (if f.summary.terminal then "Final step · " else "Previous step · "),
    if events.isEmpty then
      if exhausted then .empty else txt (if f.summary.worldStep == 0 then "—" else "no event reported")
    else el .b [] [txt (String.intercalate ", " events)],
    whenNode exhausted (el .span [kv .cls "pill cleared", kv .title "Exhausted — resting to recover energy"] [txt "💤 resting"])
  ]

private def actionMeaning (name : String) (full : Option ServerFrame) (phase : Option Nat) : String := Id.run do
  if let some f := full then
    if let some time := phase then
      if f.summary.action < Acorn.FeatureConstants.primitiveCount then
        let cost := (Action.fromIndex f.summary.action).energyCost (time ≥ 4)
        if f.energy < cost then
          return s!"Needs {cost} energy. With {f.energy}, Acorn rests instead."
  let moving := match name with
    | "north" => some 0 | "south" => some 1 | "east" => some 2 | "west" => some 3 | _ => none
  return if let some direction := moving then
    match full with
    | none => "Acorn’s view wasn’t saved for this step."
    | some f =>
      let (dx, dy) := facingDelta direction
      let x := f.summary.x + dx
      let y := f.summary.y + dy
      let idx := adjacentIndex direction
      if x < 0 || y < 0 || x ≥ f.summary.side || y ≥ f.summary.side then
        "The world ends in that direction."
      else match f.tiles[idx]? with
        | some 5 => "A mountain blocks this move."
        | some 0 => if f.boat then "A boat lets Acorn cross water." else "Water blocks the way without a boat."
        | some k => if (f.tileExtra[idx]?.getD 0) % 2 == 1 then "Entering this tile picks up food."
          else if direction == f.summary.facing then s!"{(terrainName k).capitalize} is straight ahead."
          else s!"Facing {facingName f.summary.facing} now. {(terrainName k).capitalize} lies to the {name}."
        | none => "A blocked move leaves Acorn in place."
  else match name with
  | "harvest" =>
    match full.bind (fun f => f.tiles[adjacentIndex f.summary.facing]?) with
    | some 4 => "The tree ahead can yield wood."
    | some 6 => "The stone ahead can yield stone."
    | some 7 => "The ore ahead can yield gold."
    | some _ => "There’s nothing to harvest on the tile ahead."
    | none => "Harvest acts on the tile Acorn faces."
  | "craft axe" => if full.any (·.axe) then "Acorn already has an axe." else s!"An axe needs {axeCost}."
  | "craft boat" => if full.any (·.boat) then "Acorn already has a boat." else s!"A boat needs {boatCost}."
  | "eat" => if full.any (·.food == 0) then "The pack has no food to eat." else "Eating uses food to restore energy."
  | "wait" => "Acorn stays on the same tile."
  | _ => "The choice recorded at this step."

private def decisionText (s : FrameSummary) : String :=
  match s.decisionSource with
  | "primitive" => if s.explored then "Single action · exploration" else "Single action"
  | "exploration_start" => "Exploration starts"
  | "exploration_continuation" => "Exploration continues"
  | _ => s.decisionSource.replace "_" " "

private def coveragePercent (seen total : Nat) : String :=
  if seen > 0 && seen * 1000 < total then "<0.1%" else formatPercent1 seen total

private def renderStageSvg (world : Option ((key : MapKey) × WorldMemory key))
    (selectedFull : Option ServerFrame) (summary : FrameSummary)
    (trailSummaries : List FrameSummary) : Node := Id.run do
  let svgW := stageColumns * mapTileSize
  let svgH := stageRows * mapTileSize
  let left := summary.x - (stageColumns / 2 : Nat)
  let top := summary.y - (stageRows / 2 : Nat)
  let ax : Int := svgW / 2
  let ay : Int := svgH / 2
  let side : Int := summary.side
  let mut terrain := #[]
  for ry in [:stageRows] do
    let wy := top + (ry : Int)
    for rx in [:stageColumns] do
      let wx := left + (rx : Int)
      let cellKind := if 0 ≤ wx && wx < side && 0 ≤ wy && wy < side then
        StageBmp.terrainAt world selectedFull wx wy else none
      if let some k := cellKind then
        terrain := terrain.push (el .use [kv .href s!"#tile-{k}-{StageBmp.tileVariant k wx wy}",
          kv .x (toString (rx * mapTileSize)), kv .y (toString (ry * mapTileSize))])
        if k == 0 then
          let coast := StageBmp.shoreline world selectedFull side wx wy
          if coast != 0 then terrain := terrain.push (waterEdge coast (rx * mapTileSize) (ry * mapTileSize))
  let half := mapTileSize / 2
  let dots := String.join ((List.range stageRows).map fun y =>
    s!"M{half} {y * mapTileSize + half}h{svgW - half}")
  let patchSide := 11 * mapTileSize
  let reach := patchSide / 2
  let patch := if selectedFull.isSome then
    s!"M{ax-reach} {ay-reach}v{patchSide}h{patchSide}v-{patchSide}Z" else ""
  let phase := if summary.dayLength > 0 then
    BrowserNat.dayPhase.eval (BrowserNat.dayArguments summary.worldStep summary.dayLength)
    else 0
  let nightOp := if phase == 4 || phase == 7 then "0.22" else "0.38"
  let full := [kv .width (toString svgW), kv .height (toString svgH)]
  let label := s!"Acorn at ({summary.x}, {summary.y}), facing {facingName summary.facing}. " ++
    if selectedFull.isSome then "Blue corners mark the 11 by 11 view. Dots trace recent positions."
    else "Earlier position on the run’s retained terrain map. No sensor overlay for this capture."
  return el .svg [kv .cls "stage-svg", kv .viewBox s!"0 0 {svgW} {svgH}",
    kv .role "img", kv .ariaLabel label] (
    [terrainLibrary,
     el .rect (full ++ [kv .fill "#243847"]) [],
     el .rect [kv .x (toString (-left * mapTileSize)), kv .y (toString (-top * mapTileSize)),
       kv .width (toString (side * mapTileSize)), kv .height (toString (side * mapTileSize)),
       kv .fill "#0a121d"],
     el .path [kv .d dots, kv .stroke "#35414c", kv .strokeWidth "2", kv .strokeDasharray "2 22"],
     el .g [kv .cls "terrain"] terrain.toList,
     whenNode (phase ≥ 4) (el .rect (full ++ [kv .fill "#081230", kv .fillOpacity nightOp])),
     el .path [kv .d s!"M0 0H{svgW}V{svgH}H0Z{patch}", kv .fill "#081422", kv .fillOpacity "0.24"],
     stageTrail trailSummaries left top,
     match selectedFull with | some f => stageTarget f left top | none => .empty] ++
    botMarker ax ay summary.facing (match selectedFull with | some f => stageSight f ax ay | none => []))

private def mapPlaceholder (icon caption : String) : Node :=
  el .div [kv .cls "world-blank"] [glyph icon, el .span [] [txt caption]]

private def renderSensorSvg (frame : Option ServerFrame) (emptyCaption : String) : Node := Id.run do
  let tilePx : Nat := 18
  let sidePx := 11 * tilePx
  let mut nodes : Array Node := #[
    el .rect [kv .x "0", kv .y "0", kv .width (toString sidePx), kv .height (toString sidePx),
      kv .fill "#080b10"] []
  ]
  match frame with
  | none => return mapPlaceholder "M3 8V3H8M16 3H21V8M21 16V21H16M8 21H3V16M6 12Q12 4 18 12Q12 20 6 12ZM11 12A1 1 0 1 1 13 12A1 1 0 1 1 11 12" emptyCaption
  | some f =>
    for idx in [:121] do
      let rx := idx % 11
      let ry := idx / 11
      let kind := f.tiles[idx]?.getD 255
      let extra := f.tileExtra[idx]?.getD 0
      nodes := nodes.push (el .rect [
        kv .x (toString (rx * tilePx)), kv .y (toString (ry * tilePx)),
        kv .width (toString (tilePx - 1)), kv .height (toString (tilePx - 1)),
        kv .fill (terrainHex kind)
      ] [])
      let x := rx * tilePx
      let y := ry * tilePx
      let terrainMark := match kind with
        | 4 => "M9 1L4 8H8V10H10V8H14Z"
        | 5 => "M3 9L8 2L11 6L13 4L16 9Z"
        | 6 => "M5 9L4 6L7 3H12L14 6L13 9Z"
        | 7 => "M9 1L14 5L9 10L4 5Z"
        | _ => ""
      if !terrainMark.isEmpty then
        nodes := nodes.push (el .svg [kv .x (toString x), kv .y (toString y), kv .width "18", kv .height "18",
            kv .viewBox "0 0 18 18", kv .role "presentation"] [
          el .path [kv .d terrainMark, kv .fill "#0f172a", kv .stroke "#f8fafc", kv .strokeWidth ".7"]])
      if extra % 2 == 1 then
        nodes := nodes.push (el .circle [
          kv .cx (toString (x + 4)), kv .cy (toString (y + 13)),
          kv .r "3", kv .fill "#ffa444", kv .stroke "#0a111c", kv .strokeWidth "1.5"
        ] [])
      if (extra / 2) % 2 == 1 then
        nodes := nodes.push (el .polygon [
          kv .points s!"{x+13},{y+9} {x+17},{y+13} {x+13},{y+17} {x+9},{y+13}",
          kv .fill "#d8a16a", kv .stroke "#0a111c", kv .strokeWidth "1.5"
        ] [])
    let center : Int := 5 * tilePx + 9
    nodes := nodes.push (el .circle [
      kv .cx (toString center), kv .cy (toString center), kv .r "6",
      kv .fill "#ffffff", kv .stroke "#080b10", kv .strokeWidth "1.5"
    ] [])
  return el .svg [
    kv .cls "block world-svg",
    kv .viewBox s!"0 0 {sidePx} {sidePx}",
    kv .role "img",
    kv .ariaLabel "11 by 11 agent sensor window, centered on Acorn"
  ] nodes.toList

private def surveyTerrain {key : MapKey} (mem : WorldMemory key)
    (left top span grid : Nat) : List Node := Id.run do
  let mut paths := Array.replicate 8 ([] : List String)
  for row in [:grid] do
    let y := top + row * span / grid
    let mut start := 0
    let mut kind : UInt8 := 255
    for col in [:grid + 1] do
      let x := left + col * span / grid
      let next := if col == grid then 255 else
        match mapIndex key.side x y with
        | some idx => mem.observations.bytes[idx.val]'(by
          rw [mem.observations.size]; exact idx.isLt)
        | none => 255
      if next != kind then
        if let some strokes := paths[kind.toNat]? then
          let d := s!"M{start * 2} {row * 2 + 1}h{(col - start) * 2}"
          paths := paths.setIfInBounds kind.toNat (d :: strokes)
        start := col
        kind := next
  return (paths.toList.zipIdx.filterMap fun (strokes, k) =>
    if strokes.isEmpty then none else some <| el .path [
      kv .d (String.join strokes), kv .stroke (terrainHex k), kv .strokeWidth "2", kv .fill "none",
      kv .cls "ground"])

private def surveyedArea {key : MapKey} (mem : WorldMemory key)
    (summary : Option FrameSummary) (selectedFull : Option ServerFrame)
    (left top span : Nat) (caption : String) : Node := Id.run do
  let grid := min span 128
  let size := grid * 2
  let scale (n : Int) := min size (n.toNat * size / span)
  let center (n : Int) := (2 * n.toNat + 1) * size / (2 * span)
  let guides := String.join ((List.range 7).map fun i =>
    let v := (i + 1) * size / 8
    s!"M0 {v}H{size}M{v} 0V{size}")
  let mut marks : Array Node := #[]
  if let some s := summary then
    let sx := s.x - left
    let sy := s.y - top
    let x := sx - (stageColumns / 2 : Nat)
    let y := sy - (stageRows / 2 : Nat)
    let w := scale (x + stageColumns) - scale x
    let h := scale (y + stageRows) - scale y
    marks := marks.push (el .rect [
      kv .x (toString (scale x)), kv .y (toString (scale y)),
      kv .width (toString w), kv .height (toString h),
      kv .fill "none", kv .stroke "#73d7ff", kv .strokeWidth "2"
    ])
    marks := marks.push (el .circle [
      kv .cx (toString (center sx)), kv .cy (toString (center sy)), kv .r "3.6",
      kv .fill "#ffffff", kv .stroke "#080b10", kv .strokeWidth "1.5"
    ])
  if let some f := selectedFull then
    let tx := f.gx - left
    let ty := f.gy - top
    if f.gkind == 1 && 0 ≤ tx && tx < span && 0 ≤ ty && ty < span then
      marks := marks.push (el .circle [
        kv .cx (toString (center tx)), kv .cy (toString (center ty)), kv .r "5",
        kv .fill "none", kv .stroke "#ffdb54", kv .strokeWidth "2"
      ])
  return el .div [kv .cls "survey"] [
    el .div [kv .cls "survey-title"] [txt caption],
    el .svg [kv .cls "block world-svg", kv .viewBox s!"0 0 {size} {size}",
      kv .role "img", kv .ariaLabel s!"{caption}. Viewer’s map of terrain sensed during this run."] (
      [el .path [kv .d guides, kv .stroke "#233345", kv .strokeWidth "1"]] ++
      surveyTerrain mem left top span grid ++ marks.toList)
  ]

private def renderWorldOverviewSvg (world : Option ((key : MapKey) × WorldMemory key))
    (summary : Option FrameSummary) (selectedFull : Option ServerFrame) (emptyCaption : String) : Node :=
  match world with
  | none => mapPlaceholder "M2 6L9 3L15 6L22 3V18L15 21L9 18L2 21ZM9 3V18M15 6V21" emptyCaption
  | some ⟨key, mem⟩ =>
    let side := key.side.val
    let regional := match summary with
      | some s =>
        let span := 97
        if side ≤ span then .empty else
          let start (p : Int) := min (side - span) (p.toNat - span / 2)
          surveyedArea mem summary selectedFull (start s.x) (start s.y) span s!"Nearby · {span} × {span}"
      | none => .empty
    el .div [kv .cls "surveys"] [
      regional,
      surveyedArea mem summary selectedFull 0 0 side (if side > 128 then "World · sampled" else "Whole world")
    ]

private def renderRibbonSvg (summaries : List FrameSummary) (cursorIdx : Option Nat) : Node := Id.run do
  if summaries.isEmpty then return el .div [kv .cls "no-band"] [txt "No buffered frames yet. Choices will appear here from left to right."]
  let width : Nat := 1120
  let height : Nat := 64
  let mut nodes : Array Node := #[
    el .rect [kv .x "0", kv .y "0", kv .width (toString width), kv .height (toString height),
      kv .fill "#080b10"] []
  ]
  let n := summaries.length
  let arr := summaries.toArray
  let mut prevGoal : Option Nat := none
  for idx in [:arr.size] do
    if h : idx < arr.size then
      let s := arr[idx]
      let x0 := idx * width / n
      let x1 := max (x0 + 1) ((idx + 1) * width / n)
      let w := x1 - x0
      if s.skill < 3 then
        let rowY := 23 + s.skill * 11
        nodes := nodes.push (el .rect [
          kv .x (toString x0), kv .y (toString rowY),
          kv .width (toString w), kv .height "9",
          kv .fill (optionColor s.skill)
        ] [])
      else
        nodes := nodes.push (el .rect [
          kv .x (toString x0), kv .y "12",
          kv .width (toString w), kv .height "9",
          kv .fill "#98abba"
        ] [])
      if s.optionStart < 3 then
        nodes := nodes.push (el .line [
          kv .x1 (toString x0), kv .y1 "2", kv .x2 (toString x0), kv .y2 "10",
          kv .stroke "#f1f5f9", kv .strokeWidth "1.5"
        ] [])
      if s.optionEndSkill < 3 then
        nodes := nodes.push (el .line [
          kv .x1 (toString x0), kv .y1 "55", kv .x2 (toString x0), kv .y2 "63",
          kv .stroke "#f1f5f9", kv .strokeWidth "1.5"
        ] [])
      if let some g := prevGoal then
        if g != s.goal then
          nodes := nodes.push (el .line [
            kv .x1 (toString x0), kv .y1 "0", kv .x2 (toString x0), kv .y2 (toString height),
            kv .stroke "#bc8cff", kv .strokeWidth "1.2", kv .strokeOpacity "0.8"
          ] [])
      prevGoal := some s.goal
  if let some idx := cursorIdx then
    let cx := idx * width / n
    nodes := nodes.push (el .line [
      kv .x1 (toString cx), kv .y1 "0", kv .x2 (toString cx), kv .y2 (toString height),
      kv .stroke "#ffffff", kv .strokeWidth "2"
    ] [])
  return el .svg [
    kv .cls "block", kv .viewBox s!"0 0 {width} {height}",
    kv .role "img", kv .ariaLabel "Options execution ribbon across buffered frames"
  ] nodes.toList

private def valueMark (v : Scalar) : Node :=
  el .b (if v.isFinite then [] else [kv .cls "broken"]) [txt (v.formatCompact 3)]

private def probabilityText (value : Scalar) : String :=
  match value with
  | .nonFinite => "⚠ non-finite"
  | .finite p => ({p with exp10 := p.exp10 + 2} : Decimal).formatCompact 3 ++ "%"

private def actionValues (names : Array String) (values probs : Array Scalar)
    (selected : Nat) (probabilitiesReported : Bool) : Node :=
  let broken := values.toList.countP (fun v => !v.isFinite)
  let zero := !values.isEmpty && values.all fun
    | .finite d => d.mantissa == 0
    | .nonFinite => false
  let orders : List Int := values.toList.filterMap fun v => match v with
    | .finite d => if d.mantissa == 0 then none else some (d.exp10 + (natDecimalLen d.mantissa : Int))
    | .nonFinite => none
  let order := orders.foldl max (orders.headD 0)
  let magnitude := fun (v : Scalar) => match v with
    | .nonFinite => none
    | .finite d => ({ d with exp10 := d.exp10 - order } : Decimal).scaled? 8
  let bars := !zero && broken == 0
  let extent := (values.toList.filterMap magnitude).foldl (fun m v => max m v.natAbs) 1
  let bar (v : Scalar) : Node :=
    match magnitude v with
    | none => txt ""
    | some n =>
      let len := min 980 (n.natAbs * 980 / extent)
      let x := if n < 0 then 1000 - len else 1000
      el .svg [kv .viewBox "0 0 2000 200", kv .cls "bar", kv .role "presentation"] [
        el .line [kv .x1 "1000", kv .y1 "0", kv .x2 "1000", kv .y2 "200",
          kv .stroke "currentColor", kv .strokeWidth "20"] [],
        whenNode (len > 0) (el .rect [kv .x (toString x), kv .y "30", kv .height "140",
          kv .width (toString len), kv .fill (if n < 0 then "var(--negative)" else "var(--green)")] [])
      ]
  let rows := (List.range names.size).map fun idx =>
    let name := (names[idx]?.getD s!"#{idx}").replace "_" " "
    let v := values[idx]?.getD .nonFinite
    let p := probs[idx]?.getD .nonFinite
    el .div [kv .cls (if idx == selected then "value-line chosen" else "value-line")] [
      el .span [] [txt (if idx == selected then "✓ " ++ name else name)],
      if bars then bar v else txt "",
      valueMark v,
      el .span (if !probabilitiesReported || p.isFinite then [] else [kv .cls "broken"])
        [txt (if probabilitiesReported then probabilityText p else "—")]
    ]
  el .div [kv .cls (if bars then "values" else "values numeric")] ([
    whenNode (broken > 0) (el .p [kv .cls "broken"] [
      txt s!"{broken} of {values.size} action values are non-finite. The value scale is unavailable."]),
    whenNode zero (el .p [kv .cls "scope-note"] [
      txt "Every action value is exactly 0. With zero reward and zero predictions, Swift-Sarsa’s update has no error signal to change the values."]),
    whenNode (!probabilitiesReported) (el .p [kv .cls "scope-note"] [
      txt "No new choice at this layer. The core reported no selection probabilities."]),
    el .div [kv .cls "value-line fine"] [
      el .span [] [txt "Choice"], if bars then el .span [] [txt "0"] else txt "",
      el .span [] [txt "Value"], el .span [] [txt "Chance"]
    ]] ++ rows)

private def log10Clock100 (clk : Nat) : Nat :=
  ((Decimal.log10Scaled100 ⟨false, max 1 clk, 0⟩).getD 0).toNat

private def axisLine (x₁ y₁ x₂ y₂ : Nat) (ink : String := "var(--line)") : Node :=
  el .line [kv .x1 (toString x₁), kv .y1 (toString y₁), kv .x2 (toString x₂),
    kv .y2 (toString y₂), kv .stroke ink, kv .strokeWidth "1"] []

private def historyTrace (samples : List (Option (Nat × Nat))) (ink dash : String)
    (markBins : Bool := false) : List Node := Id.run do
  let mut nodes : Array Node := #[]
  let mut segment : List (Nat × Nat) := []
  let newest := samples.reverse.findSome? id
  for p in samples ++ [none] do
    match p with
    | some point => segment := point :: segment
    | none =>
      if segment.length > 1 then
        let pts := String.intercalate " " (segment.reverse.map fun (x, y) => s!"{x},{y}")
        nodes := nodes.push (el .polyline ([kv .points pts, kv .fill "none", kv .stroke ink,
          kv .strokeWidth "1.8"] ++ if dash.isEmpty then [] else [kv .strokeDasharray dash]) [])
      if markBins || segment.length == 1 then
        for (x, y) in segment do
          let hollow := markBins && newest == some (x, y)
          nodes := nodes.push (el .circle [kv .cx (toString x), kv .cy (toString y),
            kv .r (if hollow then "3.5" else "2"), kv .stroke ink, kv .strokeWidth "1.5",
            kv .fill (if hollow then "var(--paper)" else ink)] [])
      segment := []
  return nodes.toList

private def plot (name : String) (nodes : List Node) : Node :=
  el .svg [kv .cls "block plot", kv .viewBox "0 0 280 120", kv .role "img",
    kv .ariaLabel name] nodes

private def renderAgreementHistorySvg (ag : AgreementSnapshot) : Node := Id.run do
  let samples := (List.range ag.historyClock.size).map fun i => do
    let clock ← ag.historyClock[i]?.join
    let score ← ag.historyScore[i]?.join
    return (clock, score)
  let points := samples.filterMap id
  let some (first, _) := points.head?
    | return el .p [kv .cls "scope-note"] [txt "No settled agreement history in this process yet."]
  let minClk := points.foldl (fun a p => min a p.1) first
  let maxClk := points.foldl (fun a p => max a p.1) first
  let minLog := log10Clock100 minClk
  let maxLog := log10Clock100 maxClk
  let span := maxLog - minLog
  let markers := (List.range (maxLog / 100 + 1)).filterMap fun i =>
    let k := i * 100
    if k > minLog && k < maxLog then
      let x := 10 + (k - minLog) * 260 / span
      some (axisLine x 10 x 110)
    else none
  let coords := samples.map fun p => p.map fun (clk, score) =>
    let x := if span == 0 then 140 else 10 + (log10Clock100 clk - minLog) * 260 / span
    (x, 110 - min 100 (score * 100 / max 1 ag.scale))
  let clocks := if minClk == maxClk then s!"Lifetime step {formatNatCommas minClk}"
    else s!"Lifetime steps {formatNatCommas minClk}–{formatNatCommas maxClk} · log scale"
  return el .div [] [
    el .h3 [] [txt "Agreement since evaluator start"],
    el .p [kv .cls "scope-note"] [txt "Each point includes all settled forecasts so far. Changing questions, overlapping futures and missing outcomes limit comparisons."],
    el .div [kv .cls "plot-label"] [txt "100 points"],
    plot s!"Cumulative agreement on a 0–100 point scale. {clocks}." (
      [axisLine 10 10 270 10, axisLine 10 60 270 60, axisLine 10 110 270 110 "var(--dim)"] ++
      markers ++ historyTrace coords "var(--green)" ""),
    el .div [kv .cls "plot-label"] [txt "0 points"],
    el .p [kv .cls "fine"] [txt clocks]
  ]

private def historyCaption (n : Nat) : Node :=
  el .p [kv .cls "fine"] [
    txt s!"{n} of up to {historySampleCapacity} samples · one every {verifyStride} accepted frames. Newest at right, independent of replay."
  ]

private def renderPlasticitySvg (samples : List HistorySample) : Node := Id.run do
  let n := samples.length
  if n == 0 then
    return el .p [kv .cls "scope-note"] [txt "Waiting for a step-size sample."]
  let mut nodes : Array Node := #[]
  for exp in [0, 2, 4, 6, 7] do
    let y := 10 + exp * 100 / 7
    nodes := nodes.push (axisLine 40 y 273 y)
    nodes := nodes.push (el .text [
      kv .x "36", kv .y (toString (y + 4)), kv .fill "var(--dim)", kv .fontSize "13",
      kv .textAnchor "end"
    ] [txt (if exp == 0 then "1" else s!"1e−{exp}")])
  let series : List (String × String × String × (HistorySample → Option Decimal)) := [
    ("Demons", "var(--blue)", "", fun s => s.aDem),
    ("Primitive controller", "var(--leaf)", "6 3", fun s => s.aCtl),
    ("Meta-controller", "var(--violet)", "2 3", fun s => s.aMeta),
    ("Options", "var(--amber)", "7 3 2 3", fun s => s.aOpt)
  ]
  let mut legend : Array Node := #[]
  for (name, color, dash, proj) in series do
    let coords := samples.zipIdx.map fun (sample, i) => do
      let logVal ← (proj sample).bind Decimal.log10Scaled100
      let clamped := max (-700 : Int) (min 0 logVal)
      let px := if n ≤ 1 then 156 else 41 + i * 230 / (n - 1)
      let py := 110 - (clamped + 700).toNat * 100 / 700
      return (px, py)
    nodes := nodes ++ (historyTrace coords color dash).toArray
    legend := legend.push (el .span [kv .cls "legend"] [
      el .svg [kv .viewBox "0 0 36 8", kv .width "36", kv .height "8", kv .role "presentation"]
        (historyTrace [some (0, 4), some (36, 4)] color dash),
      txt name
    ])
  return el .div [] [
    plot "Mean active step sizes on a log scale from 1e−7 to 1" nodes.toList,
    el .div [kv .cls "legend-row"] legend.toList,
    historyCaption n,
    el .p [kv .cls "fine"] [txt "Log scale, limited to the labelled range. Demons (a_dem) and Primitive controller (a_ctl) average across all heads in the family (including idle zero heads); Meta-controller and Options average across positive active heads only. Gaps mean a zero or non-finite sample."]
  ]

private def renderSurpriseSvg (samples : List HistorySample) : Node := Id.run do
  let slots := samples.map fun s => s.surprise.bind (·.scaled? 6)
  let vals := slots.filterMap id
  let n := slots.length
  if vals.isEmpty then
    return el .div [] [
      el .p [kv .cls "scope-note"] [txt "No adjacent world steps with complete, finite predictions in these samples."],
      historyCaption n
    ]
  let rawMax := vals.foldl (fun acc v => max acc v.natAbs) 0
  let maxV := if rawMax == 0 then 10000 else rawMax
  let high := (⟨false, maxV, -6⟩ : Decimal).formatCompact 3
  let bars := slots.zipIdx.filterMap fun (v, i) => v.map fun magnitude =>
    let x := 100 + (2 * i + 1) * 2600 / (2 * n)
    let h := min 1000 (magnitude.natAbs * 1000 / maxV)
    el .line [kv .x1 (toString x), kv .x2 (toString x), kv .y1 "1100", kv .y2 (toString (1100 - h)),
      kv .stroke "var(--violet)", kv .strokeWidth (toString (min 80 (2100 / n)))] []
  return el .div [] [
    el .div [kv .cls "plot-label"] [txt s!"Top · {high}"],
    el .svg [kv .cls "block plot", kv .viewBox "0 0 2800 1200", kv .role "img",
      kv .ariaLabel s!"Mean absolute prediction residual. {vals.length} available samples. Scale 0 to {high}."]
      ([el .line [kv .x1 "100", kv .x2 "2700", kv .y1 "1100", kv .y2 "1100",
        kv .stroke "var(--dim)", kv .strokeWidth "10"] []] ++ bars),
    whenNode (vals.all (· == 0)) (el .p [kv .cls "fine"] [txt "Every measured residual is zero at the viewer’s precision."]),
    el .div [kv .cls "plot-label"] [txt "0"],
    el .p [kv .cls "fine"] [txt s!"{vals.length} measured · {n - vals.length} missing. Only adjacent world steps with finite data qualify."],
    historyCaption n
  ]

private def scalarMeanDecimal (sum : Scalar) (count : Nat) : Option Decimal :=
  if count == 0 then none
  else match sum with
    | .nonFinite => none
    | .finite d =>
      let extra := natDecimalLen count + 6
      some { d with mantissa := d.mantissa * 10 ^ extra / count, exp10 := d.exp10 - extra }

private def lifetimeMean (sum : Scalar) (count : Nat) : String :=
  if count == 0 then "—"
  else match sum with
    | .nonFinite => "⚠ non-finite"
    | .finite _ =>
      match scalarMeanDecimal sum count with
      | some mean => mean.formatCompact 3
      | none => "—"

private def lifetimeRange (idx count : Nat) : String :=
  let start := 2 ^ idx
  let clock := if idx == 0 then "1" else s!"{formatNatCommas start}–{formatNatCommas (start * 2 - 1)}"
  s!"Bin {clock} · {formatCount count "step" "steps"}"

private inductive RewardTrend where
  | noAdjacent
  | tooFew
  | unavailable
  | within5
  | roseFromZero
  | fellFromZero
  | roseOver5
  | fellOver5

private def RewardTrend.label : RewardTrend → String
  | .noAdjacent => "No adjacent comparison"
  | .tooFew => "Too few to compare"
  | .unavailable => "Comparison unavailable"
  | .within5 => "→ Within 5%"
  | .roseFromZero => "↑ Rose from zero"
  | .fellFromZero => "↓ Fell from zero"
  | .roseOver5 => "↑ Rose over 5%"
  | .fellOver5 => "↓ Fell over 5%"

private def RewardTrend.title : RewardTrend → String
  | .noAdjacent => "No adjacent occupied bin to compare."
  | .tooFew => "Too few steps in the newest bin to compare against the previous bin."
  | .unavailable => "Comparison unavailable because a bin total is non-finite or unscalable."
  | .within5 => "Within 5% of the previous lifetime bin."
  | .roseFromZero => "Rose from zero compared to the previous lifetime bin (favourable direction for reward)."
  | .fellFromZero => "Fell from zero compared to the previous lifetime bin (unfavourable direction for reward)."
  | .roseOver5 => "Rose over 5% compared to the previous lifetime bin (favourable direction for reward)."
  | .fellOver5 => "Fell over 5% compared to the previous lifetime bin (unfavourable direction for reward)."

private def RewardTrend.cls : RewardTrend → String
  | .roseFromZero | .roseOver5 => "trend-up"
  | .fellFromZero | .fellOver5 => "trend-down"
  | _ => ""

private def rewardComparison (current previous : Scalar) (n m : Nat) : RewardTrend :=
  if n == 0 || m == 0 then .noAdjacent
  else if n * 8 < m then .tooFew
  else match current, previous with
    | .finite a, .finite b =>
      let offset := min a.exp10 b.exp10
      match ({ a with exp10 := a.exp10 - offset } : Decimal).scaled? 0,
            ({ b with exp10 := b.exp10 - offset } : Decimal).scaled? 0 with
      | some x, some y =>
        let diff := x * m - y * n
        if diff.natAbs * 20 ≤ y.natAbs * n then .within5
        else if y == 0 then (if diff > 0 then .roseFromZero else .fellFromZero)
        else if diff > 0 then .roseOver5 else .fellOver5
      | _, _ => .unavailable
    | _, _ => .unavailable

private def rewardTile (latest : Option ServerFrame) : Node := Id.run do
  let label := el .div [kv .cls "k"] [txt "Reward per step"]
  let waiting := el .div [kv .cls "tile"] [label, el .div [kv .cls "v"] [txt "—"],
    el .div [kv .cls "d"] [txt "Waiting for lifetime reward data."]]
  let some f := latest | return waiting
  let count := fun i => f.lifetimeRewardHistoryCount[i]?.getD 0
  let total := fun i => f.lifetimeRewardHistorySum[i]?.getD .nonFinite
  let some k := (List.range f.lifetimeRewardHistoryCount.size).reverse.find? (fun i => count i > 0)
    | return waiting
  let n := count k
  let m := if k == 0 then 0 else count (k - 1)
  let prior := total (k - 1)
  let current := total k
  let trend := rewardComparison current prior n m
  let trendCls := if !prior.isFinite then "broken" else trend.cls
  let trendTitle :=
    if !prior.isFinite then "Previous bin total is non-finite; comparison unavailable."
    else trend.title
  return el .div [kv .cls "tile", kv .title "Mean task reward over the latest occupied lifetime bin. An increase is favourable. Comparison starts at one eighth of the previous count."] [
    label,
    el .div [kv .cls (if current.isFinite then "v" else "v broken")] [txt (lifetimeMean current n)],
    el .div [kv .cls "d"] [txt s!"{lifetimeRange k n} through lifetime step {formatNatCommas f.summary.lifetimeStep}."],
    whenNode (m > 0) (el .div [kv .cls "d"] [
      el .b ([kv .title trendTitle] ++ if trendCls.isEmpty then [] else [kv .cls trendCls])
        [txt s!"{trend.label} · previous {lifetimeMean prior m}"],
      txt s!" · {lifetimeRange (k - 1) m}"
    ])
  ]

private def lifetimePlot (label : String) (counts : Array Nat) (sums : Array Scalar)
    (signed : Bool) : Node := Id.run do
  let indices := List.range counts.size
  let populated := indices.filter fun i => counts[i]?.getD 0 > 0
  let some last := populated.getLast? | return el .p [kv .cls "scope-note"] [txt s!"{label} · no occupied bins yet."]
  let means : List (Option Decimal) := (List.range (last + 1)).map fun i => do
    let n ← counts[i]?
    guard (n > 0)
    let total ← sums[i]?
    scalarMeanDecimal total n
  let finite := means.filterMap id
  let orders : List Int := finite.filterMap fun d =>
    if d.mantissa == 0 then none else some (d.exp10 + (natDecimalLen d.mantissa : Int))
  let allZero := orders.isEmpty
  let order := orders.foldl max (orders.headD 0)
  let scaledPoints : List (Option Int) := means.map fun m =>
    m.bind fun d =>
      if allZero || d.mantissa == 0 then some 0
      else ({ d with exp10 := d.exp10 - order } : Decimal).scaled? 8
  let plottable := scaledPoints.filterMap id
  let extent := plottable.foldl (fun acc v => max acc v.natAbs) 1
  let scale := if allZero then "0" else (⟨false, extent, order - 8⟩ : Decimal).formatCompact 3
  let coords := scaledPoints.zipIdx.map fun (p, i) => p.map fun v =>
    let x := if last == 0 then 140 else 10 + i * 260 / last
    let y :=
      if allZero then (if signed then 60 else 110)
      else if signed then (60 - v * 50 / (extent : Int)).toNat
      else 110 - min 100 (v.natAbs * 100 / extent)
    (x, y)
  let ink := if signed then "var(--green)" else "var(--blue)"
  let lo := if allZero then "0" else if signed then "−" ++ scale else "0"
  let latest := sums[last]?.getD .nonFinite
  let n := counts[last]?.getD 0
  return el .div [] [
    el .h3 [] [txt label],
    kvRow s!"Newest bin · {formatNatCommas n} observations" (lifetimeMean latest n) (!latest.isFinite),
    whenNode (plottable.length < populated.length) (el .p [kv .cls "broken"] [
      txt s!"{populated.length - plottable.length} occupied bins have a non-finite or unplottable total."]),
    whenNode (!plottable.isEmpty) (el .div [] [
      el .div [kv .cls "plot-label"] [txt s!"{scale}"],
      plot s!"{label}, from {lo} to {scale}, across lifetime bins." (
        [axisLine 10 10 270 10, axisLine 10 110 270 110, axisLine 10 (if signed then 60 else 110) 270 (if signed then 60 else 110) "var(--dim)"] ++
        historyTrace coords ink "" true),
      whenNode allZero (el .p [kv .cls "fine"] [txt "Every plotted bin mean is 0."]),
      el .div [kv .cls "plot-label"] [txt lo],
      el .p [kv .cls "fine"] [txt s!"Bin starts · lifetime step 1 to {formatNatCommas (2 ^ last)}"]
    ])
  ]

private def renderLifetimeHistorySvg (f : ServerFrame) : Node :=
  el .details [kv .cls "cite"] [
    el .summary [] [txt "Lifetime prediction error & reward"],
    el .p [kv .cls "scope-note"] [txt s!"Through lifetime step {formatNatCommas f.summary.lifetimeStep}, including restored history. Each bin spans twice as many steps as the last. A hollow point marks the newest plotted bin."],
    lifetimePlot "Mean squared return error" f.lifetimeErrorHistoryCount f.lifetimeErrorHistorySum false,
    lifetimePlot "Reward per step" f.lifetimeRewardHistoryCount f.lifetimeRewardHistorySum true,
    el .p [kv .cls "fine"] [txt "Independent scales in native units. The reward midpoint is zero. Blank bins have no usable observation."]
  ]

structure OptionLabel where
  shortName : String
  target : String
  fullLabel : String

def optionSlotLabel (policy : SubtaskPolicy) (skillNames : Array String)
    (subtaskUnit : Array (Option Nat)) (subtaskBonus : Array Scalar)
    (idx : Nat) : OptionLabel :=
  match policy with
  | .handAuthored =>
    let raw := skillNames[idx]?.getD s!"option {idx + 1}"
    let target := "hand-authored potential"
    { shortName := raw, target, fullLabel := s!"{raw} ({target})" }
  | .learned =>
    let shortName := s!"option {idx + 1}"
    let target := match subtaskUnit[idx]?.join with
      | some unit =>
        let bonus := (subtaskBonus[idx]?.getD .nonFinite).formatFixed 3
        s!"→ unit {formatNatCommas unit} · bonus {bonus}"
      | none => "neutral · no ranked feature yet"
    { shortName, target, fullLabel := s!"{shortName} · {target}" }

theorem optionSlotLabel_learned_ignores_skillNames (skillNames1 skillNames2 : Array String)
    (subtaskUnit : Array (Option Nat)) (subtaskBonus : Array Scalar) (idx : Nat) :
    optionSlotLabel .learned skillNames1 subtaskUnit subtaskBonus idx =
      optionSlotLabel .learned skillNames2 subtaskUnit subtaskBonus idx := rfl

private def metaActionLabels (f : ServerFrame) : Array String :=
  #["primitive",
    (optionSlotLabel f.subtaskPolicy f.skillNames f.subtaskUnit f.subtaskBonus 0).shortName,
    (optionSlotLabel f.subtaskPolicy f.skillNames f.subtaskUnit f.subtaskBonus 1).shortName,
    (optionSlotLabel f.subtaskPolicy f.skillNames f.subtaskUnit f.subtaskBonus 2).shortName]

private def optionSwatch (idx : Nat) : Node :=
  el .span [kv .cls (match idx with
    | 0 => "swatch sw-opt1"
    | 1 => "swatch sw-opt2"
    | _ => "swatch sw-opt3")] []

private def slotLabel (f : ServerFrame) (i : Nat) : OptionLabel :=
  optionSlotLabel f.subtaskPolicy f.skillNames f.subtaskUnit f.subtaskBonus i

private def optionBoundary (f : ServerFrame) : Node :=
  let s := f.summary
  let boundary := match s.optionEndReason with
    | 0 => "goal reached · β = 1"
    | 1 => "duration cap · β = 1"
    | 2 => if s.decisionSource == "exploration_continuation" then
        "exploratory run took over · no terminal credit"
      else "interrupted · β = 1"
    | _ => "end reason unavailable"
  let active := if s.skill < 3 then
      s!"{(slotLabel f s.skill).shortName} · {formatCount f.optionElapsed "step" "steps"} elapsed"
    else "No active option"
  el .div [] [
    whenNode (s.optionEndSkill < 3) (kvRow s!"Ended · {(slotLabel f s.optionEndSkill).shortName}"
      s!"{formatCount f.optionEndDuration "step" "steps"} · {boundary}"),
    whenNode (s.optionStart < 3) (kvRow "Started" (slotLabel f s.optionStart).fullLabel),
    kvRow (if s.skill < 3 && s.optionStart ≥ 3 then "Continuing · β = 0" else "Current skill") active
  ]

private def optionTotals (f : ServerFrame) (i : Nat) : Node :=
  let starts := f.lifetimeOptionStarted[i]?.getD 0
  let ends := f.lifetimeOptionCompleted[i]?.getD 0
  let duration := f.lifetimeOptionDuration[i]?.getD 0
  let mean := if ends == 0 then "—" else formatDecimal1 (duration * 10 / ends) ++ " steps"
  let reason := fun (j : Nat) => formatNatCommas (f.lifetimeOptionEndReasons[i * 3 + j]?.getD 0)
  el .div [kv .cls "option-totals"] [
    el .div [kv .cls "legend"] [optionSwatch i, el .b [] [txt (slotLabel f i).shortName]],
    kvRow "Starts / ends" s!"{formatNatCommas starts} / {formatNatCommas ends}",
    kvRow "Mean completed duration" mean,
    kvRow "Goal / cap / interruption" s!"{reason 0} / {reason 1} / {reason 2}"
  ]

private def optionModel (f : ServerFrame) (idx : Nat) : Node :=
  let row := fun (label : String) (values : Array Scalar) =>
    let v := values[idx]?.getD .nonFinite
    kvRow label (v.formatCompact 3) (!v.isFinite)
  let lbl := slotLabel f idx
  el .div [kv .cls "model"] [
    el .div [kv .cls "legend"] [
      optionSwatch idx, el .b [] [txt lbl.shortName],
      whenNode (f.summary.skill == idx) (el .b [] [txt "· active"])
    ],
    el .p [kv .cls "fine"] [txt lbl.target],
    row "Expected task reward r̂" f.optionModelRewards,
    row "Continuation value ĉ" f.optionModelContinuations,
    match f.controlCriterion with
    | .discounted => kvRow "Start duration" "N/A (unused)"
    | .differential => row "Start duration · steps" f.optionModelDurations,
    row "Bellman error" f.planningErrors,
    el .details [kv .cls "cite"] [
      el .summary [] [txt "Lifetime use & endings"],
      optionTotals f idx
    ]
  ]

private def agreementPointsText (score : Option Nat) (scale : Nat) : String :=
  match score with
  | none => "—"
  | some s =>
    let hundredths := if scale == 0 then 0 else s * 10000 / scale
    toString (hundredths / 100) ++ "." ++ padLeftZero 2 (toString (hundredths % 100))

private def agreementHeadlineText (ag : AgreementSnapshot) : String :=
  match ag.score with
  | some _ => ag.text.getD (agreementPointsText ag.score ag.scale)
  | none =>
    let settledChannels := (List.range 11).countP fun i => (ag.channelScore[i]?.join).isSome
    if ag.status.any (· == "invalid") then "invalid"
    else if ag.status.any (· == "saturated") then "saturated"
    else if ag.stopped then s!"incomplete {settledChannels}/11"
    else s!"waiting {settledChannels}/11"

private def formatMillionths (u : Nat) : String :=
  toString (u / 1000000) ++ "." ++ padLeftZero 6 (toString (u % 1000000))

private def formatStepRange (first last : Option Nat) : String :=
  match first, last with
  | some a, some b =>
    if a == b then formatNatCommas a else s!"{formatNatCommas a}–{formatNatCommas b}"
  | some a, none => formatNatCommas a
  | none, some b => formatNatCommas b
  | none, none => "—"

private def formatEnvelope (horizon : Scalar) : String :=
  match horizon with
  | .nonFinite => "⚠ non-finite"
  | .finite d => (Scalar.finite { d with mantissa := 2 * d.mantissa }).formatCompact 3

private def namedLearnerDetailNode (title : String) (names : Array String)
    (alphas : Array Scalar) (credits : Array Nat) : Node :=
  let lines := (List.range alphas.size).map fun idx =>
    let nm := (names[idx]?.getD s!"#{idx + 1}").replace "_" " "
    let a := (alphas[idx]?.getD .nonFinite).formatCompact 4
    let c := formatNatCommas (credits[idx]?.getD 0)
    s!"{nm}: α={a} · credit={c}"
  el .details [kv .cls "learner-detail"] [
    el .summary [] [txt s!"{title} ({formatCount alphas.size "head" "heads"})"],
    el .pre [] [txt (String.intercalate "\n" lines)]
  ]

private def modelLearnerDetailNode (title : String) (f : ServerFrame) : Node :=
  let slotKind (s : Nat) : String :=
    match s with
    | 0 => "reward"
    | 1 => "continuation"
    | _ => "duration"
  let lines := (List.range f.alphaModels.size).map fun idx =>
    let optIdx := idx / 3
    let slot := idx % 3
    let optName := (optionSlotLabel f.subtaskPolicy f.skillNames f.subtaskUnit f.subtaskBonus optIdx).shortName
    let kind := slotKind slot
    if f.controlCriterion == .discounted && slot == 2 then
      s!"{optName} {kind}: unused (discounted)"
    else
      let a := (f.alphaModels[idx]?.getD .nonFinite).formatCompact 4
      let c := formatNatCommas (f.creditModels[idx]?.getD 0)
      s!"{optName} {kind}: α={a} · credit={c}"
  let countLabel := match f.controlCriterion with
    | .discounted => "6 active, 3 unused discounted"
    | .differential => formatCount f.alphaModels.size "head" "heads"
  el .details [kv .cls "learner-detail"] [
    el .summary [] [txt s!"{title} ({countLabel})"],
    el .pre [] [txt (String.intercalate "\n" lines)]
  ]

inductive GoalHeadlineState where
  | invalid
  | waiting (cycle : Nat) (goalCount : Nat) (stopped : Bool)
  | firstIncomplete (score : Nat) (cycle achieved resolved goalCount : Nat) (stopped : Bool)
  | completed (score : Nat) (completedCycle completedAchieved goalCount : Nat)
      (currentCycle currentResolved currentAchieved : Nat) (stopped : Bool)
  | unavailable
  deriving DecidableEq, BEq

def classifyGoalHeadline (gp : GoalProgressSnapshot) (stopped : Bool) : GoalHeadlineState :=
  if gp.invalid then .invalid
  else if gp.goalCount == 0 then .unavailable
  else
    match gp.completedCycle, gp.completedAchieved, gp.score with
    | some compCycle, some compAch, some sc =>
      .completed sc compCycle compAch gp.goalCount gp.cycle gp.resolved gp.achieved stopped
    | none, none, _ =>
      if gp.resolved == 0 then .waiting gp.cycle gp.goalCount stopped
      else match gp.score with
        | some sc => .firstIncomplete sc gp.cycle gp.achieved gp.resolved gp.goalCount stopped
        | none => .unavailable
    | _, _, _ => .unavailable

theorem classifyGoalHeadline_first_incomplete (gp : GoalProgressSnapshot) (stopped : Bool) (sc : Nat)
    (hValid : gp.invalid = false) (hGoals : 0 < gp.goalCount)
    (hNoCompCycle : gp.completedCycle = none) (hNoCompAch : gp.completedAchieved = none)
    (hResolved : 0 < gp.resolved) (hScore : gp.score = some sc) :
    classifyGoalHeadline gp stopped =
      .firstIncomplete sc gp.cycle gp.achieved gp.resolved gp.goalCount stopped := by
  have hGoalsNe : (gp.goalCount == 0) = false := beq_false_of_ne (Nat.ne_of_gt hGoals)
  have hResNe : (gp.resolved == 0) = false := beq_false_of_ne (Nat.ne_of_gt hResolved)
  simp [classifyGoalHeadline, hValid, hGoalsNe, hNoCompCycle, hNoCompAch, hResNe, hScore]

theorem classifyGoalHeadline_waiting (gp : GoalProgressSnapshot) (stopped : Bool)
    (hValid : gp.invalid = false) (hGoals : 0 < gp.goalCount)
    (hNoCompCycle : gp.completedCycle = none) (hNoCompAch : gp.completedAchieved = none)
    (hResolved : gp.resolved = 0) :
    classifyGoalHeadline gp stopped = .waiting gp.cycle gp.goalCount stopped := by
  have hGoalsNe : (gp.goalCount == 0) = false := beq_false_of_ne (Nat.ne_of_gt hGoals)
  simp [classifyGoalHeadline, hValid, hGoalsNe, hNoCompCycle, hNoCompAch, hResolved]

theorem classifyGoalHeadline_completed (gp : GoalProgressSnapshot) (stopped : Bool)
    (compCycle compAch sc : Nat)
    (hValid : gp.invalid = false) (hGoals : 0 < gp.goalCount)
    (hCompCycle : gp.completedCycle = some compCycle)
    (hCompAch : gp.completedAchieved = some compAch)
    (hScore : gp.score = some sc) :
    classifyGoalHeadline gp stopped =
      .completed sc compCycle compAch gp.goalCount gp.cycle gp.resolved gp.achieved stopped := by
  have hGoalsNe : (gp.goalCount == 0) = false := beq_false_of_ne (Nat.ne_of_gt hGoals)
  simp [classifyGoalHeadline, hValid, hGoalsNe, hCompCycle, hCompAch, hScore]

private structure GoalHeadlineDisplay where
  value : String
  scoreBar : Option Nat
  population : String
  tileCaption : String
  currentProgress : String

def passCompletionPermille (resolved assigned : Nat) : Nat :=
  if assigned == 0 then 0 else resolved * 1000 / assigned

theorem passCompletionPermille_lt_1000_of_lt (resolved assigned : Nat)
    (hLt : resolved < assigned) :
    passCompletionPermille resolved assigned < 1000 := by
  have hPos : 0 < assigned := Nat.lt_of_le_of_lt (Nat.zero_le _) hLt
  have hNe : (assigned == 0) = false := beq_false_of_ne (Nat.ne_of_gt hPos)
  simp only [passCompletionPermille, hNe, Bool.false_eq_true, ↓reduceIte]
  exact (Nat.div_lt_iff_lt_mul hPos).mpr (by omega)

private def passCompletion (resolved assigned : Nat) : String :=
  if assigned == 0 then "—"
  else formatDecimal1 (passCompletionPermille resolved assigned) ++ "%"

private def goalHeadlineDisplay (gp : GoalProgressSnapshot) (stopped : Bool) : GoalHeadlineDisplay :=
  let stopTag := if stopped then " · stopped" else ""
  match classifyGoalHeadline gp stopped with
  | .invalid =>
    { value := "invalid"
      scoreBar := none
      population := "Invalid outcome order — score suppressed"
      tileCaption := "Outcome order invalid"
      currentProgress := s!"Current pass {gp.cycle + 1}{stopTag}: accounting suppressed" }
  | .waiting cycle goalCount _ =>
    { value := "Waiting"
      scoreBar := none
      population := "The first score appears when a goal succeeds or runs out of attempts."
      tileCaption := s!"Waiting · Pass {cycle + 1}, no goals resolved{stopTag}"
      currentProgress := s!"Pass {cycle + 1}{stopTag} · 0/{goalCount} resolved · 0.0% complete" }
  | .firstIncomplete sc cycle achieved resolved goalCount _ =>
    let pct := passCompletion resolved goalCount
    { value := formatPermilleScore (some sc) 1000
      scoreBar := some sc
      population := s!"{achieved} of {goalCount} goals achieved so far · first pass incomplete. Unresolved goals are unknown."
      tileCaption := s!"so far · first pass incomplete ({achieved}/{goalCount})"
      currentProgress := s!"Pass {cycle + 1}{stopTag} · {resolved}/{goalCount} resolved · {pct} complete" }
  | .completed sc compCycle compAch goalCount curCycle curResolved curAchieved _ =>
    let pct := passCompletion curResolved goalCount
    let completedCount := compCycle + 1
    let progressLine :=
      if curCycle > compCycle then
        s!"Pass {curCycle + 1}{stopTag} · {curResolved}/{goalCount} resolved · {pct} complete · {curAchieved} achieved so far · {completedCount} completed"
      else
        s!"Pass {curCycle + 1}{stopTag} · {curResolved}/{goalCount} resolved · {pct} complete · {completedCount} completed"
    { value := formatPermilleScore (some sc) 1000
      scoreBar := some sc
      population := s!"Pass {compCycle + 1} complete · {compAch} of {goalCount} goals achieved"
      tileCaption := s!"Pass {compCycle + 1} complete · {compAch}/{goalCount}"
      currentProgress := progressLine }
  | .unavailable =>
    { value := "—"
      scoreBar := none
      population := "Goal progress unavailable"
      tileCaption := "Unavailable"
      currentProgress := "Current pass progress unavailable" }

inductive CurriculumRowState where
  | invalid
  | achieved (steps : Nat) (failed : Nat)
  | failed (attempts : Nat)
  | active (attempt : Nat) (attemptCap : Nat) (failed : Nat)
  | stoppedUnresolved (failed : Nat)
  | queued
  deriving DecidableEq, BEq

def classifyCurriculumRow (invalid stopped : Bool) (idx resolved attempt attemptCap failed : Nat)
    (succ : Option Nat) : CurriculumRowState :=
  if invalid then .invalid
  else if idx < resolved then
    match succ with
    | some steps => .achieved steps failed
    | none => .failed failed
  else if stopped then
    .stoppedUnresolved failed
  else if idx == resolved then
    .active attempt attemptCap failed
  else
    .queued

theorem classifyCurriculumRow_invalid (stopped : Bool) (idx resolved attempt attemptCap failed : Nat)
    (succ : Option Nat) :
    classifyCurriculumRow true stopped idx resolved attempt attemptCap failed succ = .invalid := rfl

theorem classifyCurriculumRow_resolved_failed (stopped : Bool)
    (idx resolved attempt attemptCap failed : Nat) (hRes : idx < resolved) :
    classifyCurriculumRow false stopped idx resolved attempt attemptCap failed none = .failed failed := by
  simp [classifyCurriculumRow, hRes]

theorem classifyCurriculumRow_resolved_achieved (stopped : Bool)
    (idx resolved attempt attemptCap failed steps : Nat) (hRes : idx < resolved) :
    classifyCurriculumRow false stopped idx resolved attempt attemptCap failed (some steps) =
      .achieved steps failed := by
  simp [classifyCurriculumRow, hRes]

theorem classifyCurriculumRow_stopped_not_active (invalid : Bool)
    (idx resolved attempt attemptCap failed : Nat) (succ : Option Nat)
    (a cap f : Nat) :
    classifyCurriculumRow invalid true idx resolved attempt attemptCap failed succ ≠
      .active a cap f := by
  cases invalid with
  | true => simp [classifyCurriculumRow]
  | false =>
    by_cases hRes : idx < resolved
    · cases succ <;> simp [classifyCurriculumRow, hRes]
    · simp [classifyCurriculumRow, hRes]

private def renderGoalSidebar (agOpt : Option AgreementSnapshot) (selectedIsEarlier : Bool)
    (noReportNote : String) (reportEnded : Bool) (query : ViewQuery) (autoRefresh : Bool) : Node :=
  let heading := el .div [] [
    el .div [kv .cls "eyebrow"] [
      glyph "M21 12A9 9 0 1 1 12 3M17 12A5 5 0 1 1 12 7M12 12L19 5M17 7V3L20 1V4H23L21 7Z",
      txt "Outcomes"
    ],
    el .h2 [] [txt "How well is this agent achieving its goals?"]
  ]
  let scoreLabel := el .div [kv .cls "k"] [
    txt "Goal achievement", el .span [] [txt "Higher is better"]
  ]
  let scoring := el .div [kv .cls "read-score"] [
    el .b [] [txt "What counts as success?"],
    el .p [] [txt "The score is the share of assigned goals achieved within the allowed attempts. Each goal counts once."],
    readingDisclosure query autoRefresh .scoring "goal-scoring" [kv .cls "cite"]
      "Passes, limits & sources" [
        el .div [kv .id "goal-scoring", kv .cls "body"] [
          match agOpt with
          | some ag =>
            let gp := ag.goalProgress
            el .p [] [txt s!"A pass covers {formatCount gp.goalCount "assigned goal" "assigned goals"}. Each allows up to {formatCount gp.attemptCap "attempt" "attempts"} of at most {formatCount gp.stepCap "step" "steps"} each."]
          | none => el .p [] [txt "A pass covers all assigned goals. The first goal report supplies the goals and attempt limits."],
          el .p [] [txt "A goal is resolved when the agent succeeds or uses its last attempt. A pass can finish with no successes. During the first pass, unresolved goals remain unknown. After that, the score keeps the latest completed pass."],
          el .p [] [txt "Both goal achievement and pass completion round down to one decimal percent, so an unfinished pass never reads 100.0%. A process restart begins new pass accounting, even when saved learning resumes. Pausing the view keeps the latest goal report."],
          el .p [] [txt "Acorn defines this measure for this world and its attempt limits. A single score cannot tell us whether learning helped."],
          el .p [] [txt "Research context · Oak Lab’s mission and Javed & Sutton, The Big World Hypothesis and its Ramifications for Artificial Intelligence (2024), §§1 and 4.3. Score source · Acorn.Host.Viewer.GoalAchievement."]
        ]
      ]
  ]
  match agOpt with
  | none =>
    el .section [kv .cls "panel goal-summary", kv .id "outcomes"] [
      heading,
      el .div [kv .cls "goal-primary"] [
        scoreLabel,
        if reportEnded then el .strong [] [txt "No score"]
        else el .strong [] [
          glyph "M21 12A9 9 0 1 1 3 12A9 9 0 1 1 21 12M12 6V12L16 14",
          txt "Waiting"
        ],
        el .p [] [txt noReportNote]
      ],
      scoring
    ]
  | some ag =>
    let gp := ag.goalProgress
    let disp := goalHeadlineDisplay gp ag.stopped
    let scoreCls := if disp.scoreBar.isSome then "has-score" else ""
    let goalRows := (List.range gp.goalCount).map fun idx =>
      let nm := gp.curriculumNames[idx]?.getD s!"Goal {idx + 1}"
      let failed := gp.curriculumFailed[idx]?.getD 0
      let succ := gp.curriculumSuccessSteps[idx]?.join
      let rowState := classifyCurriculumRow gp.invalid ag.stopped idx gp.resolved
        gp.attempt gp.attemptCap failed succ
      let (isCur, stCls, statusText) := match rowState with
        | .invalid => (false, "st invalid", "unavailable (invalid)")
        | .achieved steps f =>
          let failSuffix := if f > 0 then s!" ({f} failed)" else ""
          (false, "st ok", s!"solved in {formatCount steps "step" "steps"}{failSuffix}")
        | .failed f => (false, "st no", s!"failed ({f}/{gp.attemptCap})")
        | .active att cap f =>
          let failSuffix := if f > 0 then s!" · {f} failed" else ""
          (true, "st run", s!"attempt {att + 1}/{cap}{failSuffix}")
        | .stoppedUnresolved f =>
          (false, "st wait", if f > 0 then s!"{f} failed · stopped" else "not reached · stopped")
        | .queued => (false, "st wait", "queued")
      el .div [kv .cls (if isCur then "goal cur" else "goal")] [
        el .span [kv .cls stCls] [],
        el .span [kv .cls "nm"] [txt s!"{idx + 1}. {nm}"],
        el .span [kv .cls "at"] [txt statusText]
      ]
    el .section [kv .cls "panel goal-summary", kv .id "outcomes"] [
      heading,
      el .div [kv .cls "goal-primary"] [
        scoreLabel,
        el .strong (if gp.invalid then [kv .cls "broken"] else if scoreCls.isEmpty then [] else [kv .cls scoreCls]) [txt disp.value],
        match disp.scoreBar with
        | some sc => el .progress [kv .value (toString sc), kv .max "1000", kv .ariaLabel "Goal achievement"] []
        | none => .empty,
        el .p [] [txt disp.population],
        el .div [kv .cls "scope-note"] [
          txt disp.currentProgress,
          whenNode selectedIsEarlier (el .div [] [txt "Latest goal report, independent of the paused frame."])
        ]
      ],
      scoring,
      el .div [kv .id "goals", kv .tabIndex "0", kv .ariaLabel "Latest pass by goal", kv .role "region"] (
        [whenNode (gp.goalCount > 2) (el .div [kv .cls "goals-label"] [
          el .b [] [txt s!"Latest pass · {gp.goalCount} goals"],
          if autoRefresh then
            el .a [kv .href ({ query with refresh := .off }.href ++ "#goals"), kv .title "Browse the latest pass with page refresh off."] [txt "Browse all ↓"]
          else el .span [] [txt "Scroll ↕"]
        ])] ++ goalRows)
    ]

private def renderCycleBucketTable (frame : ServerFrame) : Node :=
  let famNames := frame.goalFamilyNames
  let bins := BrowserConstant.cycleBins.value
  let activeBins := (List.range bins).filter fun b =>
    (List.range 4).any fun f => (frame.lifetimeCycleAttempts[f * bins + b]?.getD 0) > 0
  if activeBins.isEmpty then
    el .div [kv .cls "lede"] [txt "No curriculum cycle attempts recorded yet."]
  else
    let rows := activeBins.map fun b =>
      let first := BrowserNat.cycleFirst.eval (fun _ => b)
      let last := BrowserNat.cycleLast.eval (fun _ => b)
      let label := if b + 1 == bins then s!"{first}+" else if first == last then toString first else s!"{first}–{last}"
      let cells := (List.range 4).map fun f =>
        let att := frame.lifetimeCycleAttempts[f * bins + b]?.getD 0
        let suc := frame.lifetimeCycleSuccesses[f * bins + b]?.getD 0
        let steps := frame.lifetimeCycleSteps[f * bins + b]?.getD 0
        el .td [] (if att == 0 then [txt "—"] else [
          txt s!"{formatNatCommas suc}/{formatNatCommas att}",
          el .div [kv .cls "cycle-mean"] [txt (formatDecimal1 (steps * 10 / att))]
        ])
      el .tr [] (el .td [] [txt label] :: cells)
    let headers := el .th [] [txt "Cycle"] :: (List.range 4).map fun f =>
      el .th [] [txt ((famNames[f]?.getD s!"F{f}").replace "_" " ")]
    el .table [kv .cls "data"] [
      el .thead [] [el .tr [] headers],
      el .tbody [] rows
    ]

private def dayIcon : Option Nat → Node
  | none => .empty
  | some p =>
    if p ≥ 4 then glyph "M19 15A8 8 0 0 1 9 4A9 9 0 1 0 19 15ZM17 3V9M14 6H20"
    else glyph "M17 12A5 5 0 1 1 7 12A5 5 0 1 1 17 12M12 1V4M12 20V23M1 12H4M20 12H23M4 4L6 6M18 18L20 20M4 20L6 18M18 6L20 4"

private def controlNoticeBanner (pinnedQuery : ViewQuery) : Option ControlNotice → Node
  | none => .empty
  | some n =>
    let msg := match n with
      | .forbidden => "Control request refused (invalid or expired session token, or Clear is disabled)."
      | .refused _ reason => s!"Control request could not be applied: {reason}"
      | .unconfirmed reason => s!"Stop durability unconfirmed: {reason}"
    el .div [kv .cls "notice-banner", kv .role "alert"] [
      el .span [] [txt msg],
      el .a [kv .cls "btn", kv .href pinnedQuery.href] [txt "Dismiss"]
    ]

@[no_expose] def renderViewerPage (snapshot : BroadcastSnapshot) (query : ViewQuery)
    (token : String) (notice : Option ControlNotice) (nowMonoMs : Nat) : Document :=
  let lifecycle := snapshot.lifecycle
  let phase : Phase := lifecycle.phaseValue
  let label := phase.runLabel
  let observer := snapshot.observer
  let summaries : List FrameSummary := observer.summaries.values
  let bufferedCount := summaries.length
  let latestFrame : Option ServerFrame := observer.latest
  let proj : DisplayProjection := projectDisplay lifecycle.identityValue summaries latestFrame query
  let clampedIdx := proj.clampedIdx
  let displaySummary := proj.displaySummary
  let curIdx := clampedIdx.getD 0
  let curPosOneBased := (clampedIdx.map (· + 1)).getD 1
  let oldestId := (summaries[0]?.map (·.admittedId)).getD 0
  let newestId := (summaries[bufferedCount - 1]?.map (·.admittedId)).getD 0
  let curAdmittedId := (displaySummary.map (·.admittedId)).getD 0
  let curIdLabel := if curAdmittedId > 0 then s!"#{formatNatCommas curAdmittedId}" else s!"#{curPosOneBased}"
  let newestIdLabel := if newestId > 0 then s!"#{formatNatCommas newestId}" else s!"#{bufferedCount}"
  let pinnedQuery : ViewQuery :=
    match query.mode, proj.selectionStatus with
    | .paused, .matched id =>
      { query with
        frame := some id
        run := some lifecycle.identityValue.run
        epoch := some lifecycle.identityValue.agentEpoch.toNat }
    | _, _ => query
  let isRunning := match phase with | .running _ => true | _ => false
  let detailReason := match snapshot.detail with
    | some d => controlReason lifecycle d
    | none => ""
  let termWarning := snapshot.detail.bind (controlWarning lifecycle)
  let tailLines := match snapshot.detail with
    | some d => controlTail lifecycle d
    | none => []
  let clearDisabled := snapshot.detail.bind (·.clearDisabled)
  let unaskedStop := match snapshot.detail with
    | some d => unaskedStops.contains d.transition
    | none => false
  let retryScheduled := phase == .idle && lifecycle.desiredValue == .running &&
    snapshot.detail.any (·.transition == .restartScheduled)
  let liveness : StreamLiveness := observer.streamLiveness lifecycle unaskedStop snapshot.runningSinceMonoMs nowMonoMs
  let refreshSecs := effectiveRefreshSeconds phase query
  let refreshTarget := { pinnedQuery with
    watch := match phase with | .starting _ | .stopping _ | .archiving => query.watch | _ => false
  }
  let headNodes : List Node :=
    [vd .metaTag [kv .charset "UTF-8"],
     vd .metaTag [kv .name "viewport", kv .content "width=device-width, initial-scale=1.0"],
     el .title [] [txt "Acorn · Continual learning in a big world"],
     vd .link [kv .rel "stylesheet", kv .href "/style.css"]] ++
    (match refreshSecs with
      | some secs =>
        [vd .metaTag [kv .httpEquiv "refresh", kv .content s!"{secs};url={refreshTarget.href}"]]
      | none => [])
  let worldStat := match displaySummary with
    | some s => formatNatCommas s.worldStep
    | none => "—"
  let worldSideOpt : Option Nat := match snapshot.world with
    | some ⟨key, _⟩ => some key.side.val
    | none => latestFrame.map (·.summary.side)
  let worldMetaText : String := match worldSideOpt with
    | some side => s!"world {side}² · seed {lifecycle.identityValue.seed}"
    | none => s!"world — · seed {lifecycle.identityValue.seed}"
  let lifeStat := match displaySummary with
    | some s => formatCount s.lifetimeStep "step" "steps"
    | none => "—"
  let lifeStatLabel := if proj.selectedIsEarlier then s!"lifetime · {curIdLabel}" else "agent lifetime"
  let rateStat :=
    if !isRunning then "—"
    else match observer.framesPerSecondTenths nowMonoMs with
      | some tenths => formatNatCommas (tenths / 10) ++ "." ++ toString (tenths % 10) ++ " frames/s"
      | none => "—"
  let seenStat := match snapshot.world with
    | some ⟨key, mem⟩ =>
      let seen := mem.seen
      let total := key.side.val * key.side.val
      let pct := coveragePercent seen total
      let suffix := if mem.isIncomplete || snapshot.observation.mapPartial then " (partial)" else ""
      s!"{formatNatCommas seen} / {formatNatCommas total} ({pct}){suffix}"
    | none =>
      match latestFrame with
      | some f =>
        if f.summary.side > mapSideCapacity then
          s!"unretained (side {formatNatCommas f.summary.side} > {formatNatCommas mapSideCapacity})"
        else "—"
      | none => "—"
  let seenTopStat := match snapshot.world with
    | some ⟨key, mem⟩ =>
      let pct := coveragePercent mem.seen (key.side.val * key.side.val)
      let suffix := if mem.isIncomplete || snapshot.observation.mapPartial then " (partial)" else ""
      s!"{pct}{suffix}"
    | none =>
      match latestFrame with
      | some f =>
        if f.summary.side > mapSideCapacity then "unretained"
        else "—"
      | none => "—"
  let (originWord, originCls, originTitle) := match observer.lastFreshOrigin with
    | some "fresh" => ("fresh", "pill fresh", "Authoritative origin reported by the latest fresh frame.")
    | some "resumed" => ("resumed", "pill resumed", "Authoritative origin reported by the latest fresh frame (checkpoint resumed).")
    | some "cleared" => ("cleared", "pill cleared", "Authoritative origin reported by the latest fresh frame (cleared run).")
    | some other => (other, "pill fresh", "Authoritative origin reported by the latest fresh frame.")
    | none => ("origin pending", "pill unknown", "No fresh frame has reported this process's origin yet.")
  let fullRunId := runHex lifecycle.identityValue.run
  let idText := s!"Run {shortRunHex lifecycle.identityValue.run} · epoch {lifecycle.identityValue.agentEpoch} · {originWord}"
  let lastObservation := match observer.lastFreshMonoMs with
    | some t => s!" Latest fresh signal received {formatDurationMs (nowMonoMs - t)} ago."
    | none => " No fresh signal yet."
  let idTitle := s!"{originTitle} Run {fullRunId}.{lastObservation}"
  let connBadge : String × String :=
    match liveness with
    | .fault exhausted =>
      let fallback := if exhausted then s!"core stopped — gave up after {failureLimit} failed starts in a row"
        else "core stopped — unexpected exit"
      ("dead", if detailReason.isEmpty then fallback else s!"core stopped — {detailReason}")
    | .stale true => ("dead", "stale — no fresh frames")
    | .stale false => ("dead", "stale — no capture received")
    | .live => ("live", "live")
    | .waitingForCapture => ("wait", "awaiting first frame")
    | .busy s => ("wait", s)
    | .idle =>
      if termWarning.isSome then
        ("dead", if detailReason.isEmpty then "core stopped — warning" else s!"core stopped — {detailReason}")
      else ("wait", "core stopped")
  let diagFault := unaskedStop || termWarning.isSome
  let faultHelp :=
    if lifecycle.exhausted then "Automatic retries stopped. Check the failure before choosing Start again."
    else if retryScheduled then "Automatic retry scheduled. Refresh to check the latest status."
    else if termWarning.isSome then "Check the exit details before restarting. Only a successful checkpoint preserves experience."
    else "The run ended unexpectedly. Check the exit details before restarting."
  let connection :=
    if diagFault && connBadge.1 == "dead" then
      el .div [kv .id "conn", kv .cls "dead", kv .role "alert"] [
        el .strong [kv .id "lifecycle-diagnostic"] [txt faultHelp],
        el .div [kv .cls "exit-detail"] [txt connBadge.2],
        whenNode (!tailLines.isEmpty) (el .pre [kv .cls "tail"] [txt (String.intercalate "\n" tailLines)])
      ]
    else el .span [kv .id "conn", kv .cls connBadge.1] [txt connBadge.2]
  let restartPillAttrs :=
    [kv .cls "pill reset", kv .id "s_restarted"] ++
    (if detailReason.isEmpty then [] else [kv .title detailReason])
  let restartPillText :=
    if isRunning then s!"⟲ restarted after unexpected exit ({lifecycle.failureCount}/{failureLimit})"
    else s!"failed starts: {lifecycle.failureCount}/{failureLimit}"
  let refusalText := match observer.lastRefusal with
    | some record =>
      let why := match record.reason with
        | .schema | .cardinality => "Stream shape mismatch. Rebuild the core and viewer from the same tree."
        | .missingField => "Required field missing. Check the core’s output."
        | .malformed => "Value outside the stream format. Check the core’s output."
      s!"{why} Field “{record.key}”."
    | none => "Check the stream format."
  let healthPills : List Node :=
    [whenNode (observer.nonFiniteCount > 0)
      (el .span [kv .cls "pill reset", kv .id "s_broken",
        kv .title "Keep the run and note the world time. The field was null. The exact kind of non-finite value is unknown."]
        [txt s!"⚠ Non-finite value in {observer.lastNonFiniteKey.getD "unknown field"} ({formatNatCommas observer.nonFiniteCount}). Check the run log."]),
     whenNode (observer.refusedCount > 0)
      (el .span [kv .cls "pill reset"]
        [txt s!"⚠ {formatCount observer.refusedCount "refused frame" "refused frames"}. {refusalText}"]),
     whenNode snapshot.observation.checkpointRefused
      (el .span [kv .cls "pill reset", kv .id "s_nosave"]
        [txt "Checkpoint refused. Saving is off. Where available, Clear archives this run and prepares a fresh one."]),
     match termWarning with
     | some warn => el .span [kv .cls "pill reset"] [txt warn]
     | none => .empty,
     whenNode (lifecycle.failureCount > 0)
      (el .span restartPillAttrs [txt restartPillText]),
     whenNode notice.isSome
      (el .span [kv .cls "pill reset", kv .id "s_ctlfault"]
        [txt "control fault"])]
  let primaryCmd := if phase == .idle then "start" else "stop"
  let primaryHint :=
    if label.busy then s!"Busy · {label.state}"
    else if phase == .idle then
      if clearDisabled.isSome then "Start the configured command. The viewer cannot tell whether it saves experience."
      else "Start the agent and resume from a compatible checkpoint when available."
    else if snapshot.observation.checkpointRefused then "Finish this attempt and exit. Saving is off for this run."
    else if clearDisabled.isSome then "Request a stop. The viewer cannot tell whether this command saves experience."
    else "Finish this attempt and exit. The agent attempts a checkpoint only when saving is enabled."
  let primaryBtnAttrs :=
    [kv .type "submit", kv .id "b_run", kv .cls "ctl", kv .title primaryHint] ++
    (if label.busy then [flg .disabled] else [])
  let clearBtnAttrs :=
    [kv .type "submit", kv .id "b_clear", kv .cls "ctl danger"] ++
    (if label.busy then [flg .disabled, kv .title s!"Busy: {label.state}"]
      else match clearDisabled with
        | some why => [flg .disabled, kv .title why]
        | none => [kv .title (if phase == .idle then "Archive this run and prepare a fresh agent. It stays stopped."
          else "Finish the attempt, archive this run and start a fresh agent.")])
  let runstateAttrs :=
    [kv .id "runstate", kv .cls s!"runstate {label.style}"] ++
    (if detailReason.isEmpty then [] else [kv .title detailReason])
  let sharedState := connBadge.1 == "wait" && (connBadge.2 == "core " ++ label.state || connBadge.2 == label.state)
  let runState := el .span runstateAttrs [txt label.state]
  let runStats := el .div [kv .id "stats"] [
    el .div [kv .cls "stat", kv .title "Total agent steps, restored from its saved checkpoint on resume."]
      [el .span [kv .cls "k"] [txt lifeStatLabel], el .span [kv .cls "v", kv .id "s_life"] [txt lifeStat]],
    el .div [kv .cls "stat", kv .title "Newly admitted fresh capture envelopes per second over the recent 1–2s window."]
      [el .span [kv .cls "k"] [txt "frame rate"], el .span [kv .cls "v", kv .id "s_rate"] [txt rateStat]],
    el .div [kv .cls "stat", kv .title s!"Retained terrain memory sensed across the current run: {seenStat}"]
      [el .span [kv .cls "k"] [txt "sensed"], el .span [kv .cls "v", kv .id "s_seen"] [txt seenTopStat]]
  ]
  let topBar := el .header [kv .id "top"] [el .div [kv .cls "wrap"] [
    el .h1 [] [acornMark, txt "Acorn"],
    el .div [kv .id "runinfo"] [
      el .span [kv .id "evidence-mode", kv .title "One continuous run. The connection label shows whether data is arriving."] [txt "LIVE RUN · single stream"],
      el .span [kv .cls "sub", kv .id "s_world"] [txt worldMetaText]
    ],
    runStats,
    el .div [kv .id "topright"] [
      el .span [kv .cls originCls, kv .id "agentstate", kv .title idTitle] [txt idText],
      el .div [kv .id "streamhealth"] healthPills,
      el .div [kv .id "runctl"] [
        el .form [kv .method "POST", kv .action "/control/form", kv .cls "ctl-form"]
          ([vd .input [kv .type "hidden", kv .name "token", kv .value token],
            vd .input [kv .type "hidden", kv .name "cmd", kv .value primaryCmd]] ++
            hiddenViewInputs pinnedQuery ++
            [el .button primaryBtnAttrs [
              glyph (if phase == .idle then "M5 2L22 12L5 22Z" else "M3 3H21V21H3Z"), txt label.action]]),
        el .form [kv .method "POST", kv .action "/control/form", kv .cls "ctl-form"]
          ([vd .input [kv .type "hidden", kv .name "token", kv .value token],
            vd .input [kv .type "hidden", kv .name "cmd", kv .value "clear"]] ++
            hiddenViewInputs pinnedQuery ++
            [el .button clearBtnAttrs [txt "Clear"]]),
        if sharedState then el .span [kv .id "conn", kv .cls connBadge.1] [whenNode (connBadge.2 != label.state) (txt "core "), runState]
        else runState
      ],
      whenNode (!sharedState) connection
    ]
  ]]
  let liveHref := { query with mode := .live, frame := none, run := none, epoch := none }.href
  let pauseCurrentHref :=
    { query with
      mode := .paused
      frame := if curAdmittedId > 0 then some curAdmittedId else none
      run := some lifecycle.identityValue.run
      epoch := some lifecycle.identityValue.agentEpoch.toNat
      stream := false }.href
  let noticeNode := controlNoticeBanner pinnedQuery notice
  let selectionNoticeNode : Node := match proj.selectionStatus with
    | .live | .matched _ | .emptyBuffer none => .empty
    | .identityReset reqRun reqEpoch =>
      let reqRunText := match reqRun with | some r => runHex r | none => "any"
      let reqEpText := match reqEpoch with | some e => toString e | none => "any"
      el .div [kv .id "selection-notice", kv .cls "diag-banner fault", kv .role "alert"] [
        el .div [kv .cls "diag-head"] [
          txt s!"Paused selection reset: URL targeted run {reqRunText} · ep {reqEpText}, but the active run is {runHex lifecycle.identityValue.run} · ep {lifecycle.identityValue.agentEpoch}. Displaying current run state."
        ],
        el .div [kv .cls "legend-row"] [
          el .a [kv .cls "btn", kv .href liveHref] [txt "Switch to Live"],
          whenNode (curAdmittedId > 0)
            (el .a [kv .cls "btn", kv .href pauseCurrentHref] [txt s!"Pause on {curIdLabel}"])
        ]
      ]
    | .evicted reqId oldId newId =>
      el .div [kv .id "selection-notice", kv .cls "diag-banner", kv .role "alert"] [
        el .div [kv .cls "diag-head"] [
          txt s!"Capture #{formatNatCommas reqId} was evicted from the {bufferedCount}-frame buffer (retained captures: #{formatNatCommas oldId}–#{formatNatCommas newId}); displaying oldest retained capture #{formatNatCommas oldId}."
        ],
        el .div [kv .cls "legend-row"] [
          el .a [kv .cls "btn", kv .href pauseCurrentHref] [txt s!"Pin #{formatNatCommas oldId}"],
          el .a [kv .cls "btn", kv .href liveHref] [txt "Switch to Live"]
        ]
      ]
    | .outOfRange reqId oldId newId =>
      el .div [kv .id "selection-notice", kv .cls "diag-banner", kv .role "alert"] [
        el .div [kv .cls "diag-head"] [
          txt s!"Capture #{formatNatCommas reqId} is outside the retained buffer (#{formatNatCommas oldId}–#{formatNatCommas newId}); displaying newest retained capture #{formatNatCommas newId}."
        ],
        el .div [kv .cls "legend-row"] [
          el .a [kv .cls "btn", kv .href pauseCurrentHref] [txt s!"Pin #{formatNatCommas newId}"],
          el .a [kv .cls "btn", kv .href liveHref] [txt "Switch to Live"]
        ]
      ]
    | .emptyBuffer (some reqId) =>
      el .div [kv .id "selection-notice", kv .cls "diag-banner", kv .role "alert"] [
        el .div [kv .cls "diag-head"] [
          txt s!"Capture #{formatNatCommas reqId} is unavailable because no frames are buffered for this run yet."
        ],
        el .div [kv .cls "legend-row"] [
          el .a [kv .cls "btn", kv .href liveHref] [txt "Switch to Live"]
        ]
      ]
  let showDiagnostic :=
    (phase == .idle || unaskedStop || termWarning.isSome || !tailLines.isEmpty) &&
    (!detailReason.isEmpty || termWarning.isSome || !tailLines.isEmpty)
  let lifecycleDiagnosticNode : Node :=
    if !showDiagnostic || (diagFault && connBadge.1 == "dead") || (!diagFault && tailLines.isEmpty) then .empty
    else if !diagFault && phase == .idle && snapshot.detail.any (fun d =>
          d.transition == .coreStopped && d.log.checkpoint == some .saved && d.log.dropped == 0 &&
          d.log.oversized == 0 && d.log.failures == 0 && d.log.lastFailure.isNone &&
          detailReason.contains "stdout refused oversized=0, malformed=0, stale=0;") then
      el .details [kv .id "lifecycle-diagnostic", kv .cls "diag-banner clean-stop"] [
        el .summary [] [txt "Stopped · Checkpoint saved · View exit details and process log"],
        el .div [kv .cls "diag-head"] [txt detailReason],
        el .pre [kv .cls "tail"] [txt (String.intercalate "\n" tailLines)]
      ]
    else
      el .div [kv .id "lifecycle-diagnostic",
        kv .cls (if diagFault then "diag-banner fault" else "diag-banner"),
        kv .role (if diagFault then "alert" else "status")] [
        el .div [kv .cls "diag-head"] [txt s!"{label.state} · {detailReason}"],
        whenNode (!tailLines.isEmpty)
          (el .pre [kv .cls "tail"] [txt (String.intercalate "\n" tailLines)])
      ]
  let autoRefresh := refreshSecs.isSome
  let readQuery : ViewQuery := if autoRefresh then { pinnedQuery with refresh := .off } else pinnedQuery
  let insideHref := { readQuery with inside := true }.href ++ "#research"
  let flowIcon := glyph "M3 3H10V9H3ZM14 15H21V21H14ZM6.5 9V15Q6.5 18 10 18H14M14 6H18V11M15 8L18 11L21 8"
  let welcomeSection := el .section [kv .id "welcome", kv .ariaLabel "Welcome to Acorn"] [
    el .div [kv .cls "mast"] [
      el .div [kv .cls "introduction"] [
        whenNode displaySummary.isSome (el .svg [kv .cls "portrait", kv .viewBox "0 0 40 40", kv .role "presentation"] (acornBot 0 0)),
        el .h2 [] [txt "One agent in a big world"],
        el .p [] [txt "Acorn is a Lean 4 agent built to keep learning as it explores, gathers and crafts."]
      ],
      el .div [kv .cls "guide-links"] [
        el .a [kv .href (if autoRefresh then readQuery.href ++ "#world-panels" else "#world-panels")] [txt "What can it see?"],
        el .a [kv .cls "guide-link", kv .href insideHref] [flowIcon, txt "Inside the agent ↓"]
      ]
    ],
    readingDisclosure pinnedQuery autoRefresh .guide "run-instructions" [kv .id "guide"] "Run guide" [
      el .div [kv .id "run-instructions", kv .cls "run-guide"] [
        el .p [] [el .b [] [txt "Start "], txt "begins a run. The Acorn agent can resume a compatible checkpoint. ",
          el .b [] [txt "Stop "], txt "asks it to finish this attempt and exit. Saving depends on the run and can fail."],
        el .p [] [el .b [] [txt "Run "], txt "identifies this stream. The epoch counts fresh starts created with Clear. The origin tells you whether the agent resumed saved work. ",
          el .b [] [txt "Agent lifetime "], txt "includes restored steps. ",
          el .b [] [txt "Current world "], txt "starts over when the world restarts. Closing this tab leaves the run alone."],
        el .p [] [el .b [] [txt "Clear "],
          txt (match clearDisabled with
            | some _ => "is unavailable because a custom command controls its own files and seed."
            | none => "archives this run and prepares a fresh agent. If the run is stopped, the new one stays stopped.")],
        whenNode (showDiagnostic && !diagFault && tailLines.isEmpty)
          (el .div [kv .id "lifecycle-diagnostic", kv .cls "detail"] [txt s!"{label.state} · {detailReason}"])
      ]
    ]
  ]
  let (hudGoalLbl, hudGoalText, hudGoalMeta) := match proj.selectedFull, displaySummary with
    | some f, _ =>
      ((if query.stream then "goal at page load" else if phase == Phase.idle then "last goal" else "current goal"),
       goalText f.gkind f.gitem f.gx f.gy f.gn,
       s!"Goal {f.summary.goal + 1}/{f.agreement.goalProgress.goalCount} · attempt {f.attempt + 1} of {f.agreement.goalProgress.attemptCap} · tier {f.tier} · cycle {f.summary.cycle + 1}" ++
         (if f.gkind ≥ 2 && f.gkind ≤ 4 then " · No fixed map destination" else ""))
    | none, some s =>
      let gName := (observer.agreement.bind (·.goalProgress.curriculumNames[s.goal]?)).getD s!"Goal {s.goal + 1}"
      let gCount := match observer.agreement with | some ag => toString ag.goalProgress.goalCount | none => "?"
      let termTag := (if s.terminal then " · terminal" else "") ++ (if s.done then " · done" else "")
      (s!"goal at capture {curIdLabel}",
       gName,
       s!"Goal {s.goal + 1}/{gCount} · cycle {s.cycle + 1}{termTag} · Attempt and tier unavailable")
    | none, none =>
      ("current goal", "No goal reported", "")
  let phaseOfDay := displaySummary.bind fun s =>
    if s.dayLength > 0 then some (BrowserNat.dayPhase.eval (BrowserNat.dayArguments s.worldStep s.dayLength))
    else none
  let hudTod := (phaseOfDay.map dayPhaseLabel).getD "—"
  let sunlight := dayIcon phaseOfDay
  let stateWord := match liveness with
    | .live => if bufferedCount == 0 then "Waiting for first frame" else "Live"
    | .waitingForCapture => "Waiting for first frame"
    | .stale _ => "Stream stale"
    | .fault _ => if retryScheduled then "Retry scheduled" else "Core failed"
    | .busy s => s
    | .idle => "Core stopped"
  let modeLabel :=
    if query.stream then s!"BMP stream · {stateWord}"
    else match query.mode, clampedIdx with
      | .paused, some idx =>
        let behind := bufferedCount - 1 - idx
        let lag := if behind > 0 then s!"{idx + 1}/{bufferedCount} · {behind} behind newest" else "newest"
        let status := if liveness == .live then "" else s!" · {stateWord}"
        s!"Paused {curIdLabel} ({lag}){status}"
      | _, _ =>
        if liveness == .live && refreshSecs.isNone then s!"{stateWord} · refresh off" else stateWord
  let htmlSnapshotDesc := match refreshSecs with
    | some s => s!"last page load and refresh every {s}s"
    | none =>
      if isRunning then "last page load. Refresh to check for changes"
      else "last page load"
  let actionLabel := match displaySummary with
    | some s => if s.terminal then "Last action" else "Chosen action"
    | none => "Action"
  let eventOrder := match displaySummary with
    | some s => if s.terminal then "This is the end of an attempt. The reward follows the last action."
      else "The agent receives the observation and reward before choosing the action shown here."
    | none => ""
  let actionName := match displaySummary with
    | some s => ((latestFrame.bind (·.actionNames[s.action]?)).getD (toString s.action)).replace "_" " "
    | none => "—"
  let followHref := { query with mode := .live, frame := none, run := none, epoch := none, refresh := .auto, openSection := none }.href
  let holdView : Node :=
    if phase == .idle && query.mode != .paused then
      el .a [kv .cls "watch-toggle", kv .href "#transport"] [glyph "M11 6L2 12L11 18ZM22 6L13 12L22 18Z", txt "Replay"]
    else if query.mode == .paused then
      el .a [kv .cls "watch-toggle", kv .href followHref, kv .title "Return to the latest available frame."] [
        glyph "M6 4L20 12L6 20Z", txt (if phase == .idle then "Latest frame" else "Live view")]
    else if !query.stream && query.refresh == .off && isRunning then
      el .a [kv .cls "watch-toggle", kv .href followHref, kv .title "Resume automatic page refresh without changing the run."] [
        glyph "M6 4L20 12L6 20Z", txt "Resume refresh"]
    else
      el .a [kv .cls "watch-toggle", kv .href pauseCurrentHref,
        kv .title "Hold this capture on screen. The run continues."] [
        glyph "M7 4V20H9V4ZM15 4V20H17V4Z", txt "Pause view"]
  let streamHref := { query with stream := true, mode := .live, frame := none, run := none, epoch := none }.href
  let stillHref := { pinnedQuery with stream := false }.href
  let quickTransport : Node :=
    el .div [kv .cls "watch-links"] [
      whenNode (query.mode == .live && (isRunning || query.stream)) (
        if query.stream then
          el .a [kv .cls "watch-mode", kv .href stillHref, kv .title "Align the map with the readings on this page."] [txt "Still map"]
        else
          el .a [kv .cls "watch-mode", kv .href streamHref, kv .title "Watch the map update between page loads."] [txt "Stream map"]),
      holdView
    ]
  let streamHint := match liveness with
    | .live => "The map can update between readings."
    | .idle => "The run has stopped. Replay the last captures."
    | .stale _ => "No recent signal. The last map may be out of date."
    | .fault _ => "The core failed. Check the exit details above."
    | .busy label => s!"Run status at page load · {label}"
    | .waitingForCapture => "Waiting for a new observation."
  let actionStrip (s : FrameSummary) :=
    el .div [kv .cls "action-strip"] [
      el .div [kv .cls "present-action"] [
        actionBadge actionName,
        el .div [] [
          el .span [kv .cls "lbl"] [txt (if query.stream then (if s.terminal then "Last at load" else "Choice at load") else actionLabel)],
          el .b [] [txt (selectedAction actionName)]]
      ],
      el .div [kv .cls "action-hint"] [
        txt (if query.stream then streamHint
             else if s.terminal then "End of attempt. The reward follows this action."
             else actionMeaning actionName proj.selectedFull phaseOfDay)],
      quickTransport
    ]
  let mapKey (s : FrameSummary) :=
    el .div [kv .cls "map-key"] [
      el .span [] [el .span [kv .cls "key-agent"] [],
        txt (if query.stream then "Acorn Bot · white arrow shows facing (viewer)" else s!"Acorn Bot ({s.x}, {s.y}) · facing {facingName s.facing} (viewer)")],
      whenNode proj.selectedFull.isSome (el .span [] [el .span [kv .cls "key-sight"] [], txt "11 × 11 sight"]),
      el .span [] [el .span [kv .cls "key-trail"] [], txt "Recent positions"],
      el .span [] [el .span [kv .cls "key-memory"] [], txt (if proj.selectedFull.isSome then "Dim · recorded" else "Recorded terrain")],
      el .span [] [el .span [kv .cls "key-dark"] [], txt "Unmapped"],
      whenNode (query.stream || proj.selectedFull.any (·.gkind == 1)) (el .span [] [
        el .span [kv .cls "key-target"] [], txt "Travel target"])
    ]
  let mapLegend (s : FrameSummary) :=
    el .div [kv .cls "stage-caption"] [
      mapKey s,
      whenNode proj.selectedIsEarlier (el .span [] [txt s!"Pose and daylight at {curIdLabel} on terrain recorded through {newestIdLabel}. Only the newest capture has sight data and can show a travel target."])
    ]
  let mapSurfaceChild : Node :=
    if query.stream then
      let streamFrame := el .div [kv .cls "stream-frame"] [
        el .span [kv .cls "stream-wait", kv .ariaHidden "true"] [txt "Waiting for the map stream…"],
        el .img [
          kv .cls "stage-img", kv .src "/stream/stage.bmp",
          kv .width "1152", kv .height "640",
          kv .alt (if displaySummary.isSome then "Live aerial BMP stream. Acorn stays in the center. The outlined square marks its 11 by 11 sight." else "No observations at page load. The live BMP stream shows the core status.")
        ] []
      ]
      el .div [] [
        match displaySummary with
        | some _ => el .div [kv .cls "scene"] [streamFrame, mapSymbols true]
        | none => streamFrame,
        el .div [kv .cls "stage-caption"] [
          match displaySummary with | some s => mapKey s | none => .empty,
          whenNode displaySummary.isNone (el .strong [] [txt s!"No frames from this run yet at page load · {stateWord}."]),
          el .span [] [txt (if liveness == .live then
            s!"Only the map updates between page loads, up to {formatCount (1000 / BrowserConstant.readPace.value) "update" "updates"} per second. Controls and readings show the {htmlSnapshotDesc}."
          else s!"The stream shows the core status. Controls and readings show the {htmlSnapshotDesc}.")]
        ]
      ]
    else
      match displaySummary with
      | some s =>
        el .div [] [
          el .div [kv .cls "scene"] [
            renderStageSvg snapshot.world proj.selectedFull s proj.trailSummaries,
            match proj.selectedFull with | some f => fieldGuide f | none => mapSymbols false
          ],
          mapLegend s
        ]
      | none =>
        let (heading, help) := match liveness with
          | .waitingForCapture => ("Waiting for the first observation", "The run has started. The map appears when the first observation arrives.")
          | .live => ("Waiting for a usable observation", "A signal arrived. Check the frame status above.")
          | .stale _ => ("The stream has gone quiet", "Check the running process for fresh observations.")
          | .fault _ =>
            if retryScheduled then ("Waiting for a retry", "The process stopped before it sent a frame. The viewer will try to start it again.")
            else ("The run ended early", "The process stopped before it sent a frame. Check the exit details above.")
          | .busy s => (s, "The viewer will show the next available observation.")
          | .idle =>
            if termWarning.isSome then ("The run has stopped", "Check the warning above before restarting.")
            else ("Watch the agent explore", "Choose Start to follow the Acorn Bot. The blue square marks the 11 × 11 tiles it sees. On travel goals, watch for a gold target.")
        el .div [kv .cls (if diagFault then "empty-stage interrupted" else "empty-stage")] [
          oakIllustration,
          el .div [kv .cls "empty-copy"] [
            el .div [kv .cls "eyebrow"] [txt "No frames from this run yet"],
            el .h3 [] [txt heading],
            el .p [] [txt help]
          ]
        ]
  let vitalsNodes : List Node := match proj.selectedFull with
    | some f =>
      let maxEnergy := Acorn.FeatureConstants.energyMax
      let energyLow := f.energy ≤ Acorn.FeatureConstants.energyLow
      let inv := [
        inventoryItem "wood" (formatNatCommas f.wood) (f.wood != 0),
        inventoryItem "stone" (formatNatCommas f.stone) (f.stone != 0),
        inventoryItem "food" (formatNatCommas f.food) (f.food != 0),
        inventoryItem "gold" (formatNatCommas f.gold) (f.gold != 0),
        inventoryItem "axe" (if f.axe then "✓" else "—") f.axe,
        inventoryItem "boat" (if f.boat then "✓" else "—") f.boat
      ]
      [el .span [kv .title s!"energy {formatNatCommas f.energy} / {formatNatCommas maxEnergy}"] [txt "Energy"],
       el .progress [
         kv .cls "energy-bar", kv .ariaLabel "Energy",
         kv .value (toString (min maxEnergy f.energy)),
         kv .max (toString maxEnergy),
         kv .title s!"{formatNatCommas f.energy} / {formatNatCommas maxEnergy} ({formatPercent1 f.energy maxEnergy})"
       ] [],
       el .span [kv .cls (if energyLow then "low" else "legend")]
         [txt s!"{formatNatCommas f.energy}/{formatNatCommas maxEnergy}"],
       stepEvent f,
       el .span [kv .cls "inv"] inv]
    | none =>
      if proj.selectedIsEarlier then
        [el .span [kv .cls "inv off"] [txt "Energy and inventory are available only for the newest capture."]]
      else
        [el .span [kv .cls "lbl"] [txt "Energy", el .b [] [txt "—"]],
         el .span [kv .cls "lbl"] [txt "Inventory", el .b [] [txt "—"]]]
  let (skillLabel, skillCls, skillSub) := match proj.selectedFull, displaySummary with
    | some f, _ =>
      if f.summary.skill < 3 then
        let lbl := optionSlotLabel f.subtaskPolicy f.skillNames f.subtaskUnit f.subtaskBonus f.summary.skill
        (lbl.shortName, optionClass f.summary.skill,
         s!"{lbl.target} · {formatCount f.optionElapsed "step" "steps"} elapsed")
      else
        ("—", optionClass f.summary.skill, decisionText f.summary)
    | none, some s =>
      let (skName, skSub) :=
        if s.skill < 3 then
          match latestFrame with
          | some f =>
            match f.subtaskPolicy with
            | .handAuthored =>
              let lbl := optionSlotLabel .handAuthored f.skillNames f.subtaskUnit f.subtaskBonus s.skill
              (lbl.shortName, s!"{lbl.target} · {decisionText s}")
            | .learned =>
              (s!"option {s.skill + 1}", "Target available at newest capture only")
          | none =>
            (s!"option {s.skill + 1}", "Target available at newest capture only")
        else ("—", decisionText s)
      (skName, optionClass s.skill, skSub)
    | none, none => ("—", "v none", "")
  let noReportNote :=
    if diagFault then
      let next :=
        if lifecycle.exhausted then "Automatic retries have ended."
        else if retryScheduled then "A retry is scheduled."
        else "Check the exit details above."
      s!"The run stopped before reporting a goal. {next}"
    else "No goal report yet. The first score appears when the agent succeeds or uses its last attempt."
  let quickScore := match observer.agreement with
    | none => if diagFault then "No score · No goal report before the stop"
      else "No score yet · Waiting for a goal report"
    | some ag =>
      let result := goalHeadlineDisplay ag.goalProgress ag.stopped
      let scope := if proj.selectedIsEarlier then "Latest goal report" else "Goal achievement"
      if result.scoreBar.isSome then s!"{scope} · {result.value} · {result.tileCaption}"
      else s!"{scope} · {result.tileCaption}"
  let stagePanel := el .div [kv .id "stage"] [
    el .div [kv .id "hud-head", kv .cls "hudrow"] [
      el .div [kv .cls "hudbox", kv .id "hud-goal"] [
        el .div [kv .cls "lbl"] [glyph "M5 21V3M5 4Q9 1 13 4T21 4V14Q17 17 13 14T5 14", txt hudGoalLbl],
        el .div [kv .cls "txt"] [txt hudGoalText, match proj.selectedFull with | some f => goalHolding f | none => .empty],
        el .div [kv .cls "meta"] [txt hudGoalMeta]
      ],
      el .div [kv .cls "hudbox", kv .id "hud-time"] [
        el .div [kv .cls "lbl"] [txt s!"current world · {modeLabel}"],
        el .div [kv .cls "t"] [sunlight, txt (if displaySummary.isSome then s!"{worldStat} steps · {hudTod}" else "—")],
        whenNode displaySummary.isSome (el .div [kv .cls "hint"] [txt "Resets when the world restarts"])
      ]
    ],
    el .a [kv .cls "quick-score", kv .href "#outcomes"] [txt quickScore, txt " ↓"],
    el .div [kv .id "map-surface"] [
      match displaySummary with | some s => actionStrip s | none => .empty,
      mapSurfaceChild
    ],
    el .div [kv .id "hud-foot", kv .cls "hudrow"] [
      el .div [kv .cls "hudbox", kv .id "hud-vitals"] vitalsNodes,
      el .div [kv .cls "hudbox", kv .id "hud-skill"] [
        el .div [kv .cls "lbl", kv .title "An option is a skill that can take several steps."] [txt (if proj.selectedIsEarlier then s!"option at capture {curIdLabel}" else if query.stream then "option at page load" else if phase == .idle && displaySummary.isSome then "last option" else "running option")],
        el .div [kv .cls skillCls] [txt skillLabel],
        el .div [kv .cls "sub2"] [txt (skillSub.replace "_" " ")]
      ]
    ]
  ]
  let stepHref (targetIdx : Nat) : String :=
    let boundedIdx := if bufferedCount == 0 then 0 else min (bufferedCount - 1) targetIdx
    let targetId := summaries[boundedIdx]?.map (·.admittedId)
    { query with
      mode := .paused
      frame := targetId
      run := some lifecycle.identityValue.run
      epoch := some lifecycle.identityValue.agentEpoch.toNat
      stream := false }.href
  let transportSummary :=
    if bufferedCount == 0 then "0 buffered frames"
    else if proj.selectedIsEarlier then
      s!"Showing capture {curIdLabel} (buffer {curPosOneBased}/{bufferedCount} · {bufferedCount - curPosOneBased} behind newest {newestIdLabel} · {formatNatCommas observer.admittedCount} admitted) — summary fields reflect capture {curIdLabel}; full-frame panels are labelled newest capture or lifetime"
    else
      s!"Showing capture {curIdLabel} (buffer {curPosOneBased}/{bufferedCount} · {formatNatCommas observer.admittedCount} admitted)"
  let viewChoice := fun (selected : Bool) (href text hint : String) =>
    el .a [kv .cls (if selected then "btn active" else "btn"),
      kv .href href, kv .title hint, kv .ariaCurrent (if selected then "true" else "false")] [txt text]
  let refreshChoice := fun (mode : RefreshMode) (text hint : String) =>
    viewChoice (query.refresh == mode) { pinnedQuery with refresh := mode }.href text hint
  let transportPanel := el .section [kv .id "transport", kv .ariaLabel "Review frames and change the display"] [
    el .div [kv .cls "playback"] [
      el .div [kv .cls "choice", kv .role "group", kv .ariaLabel "Frame selection"] [
        viewChoice (query.mode == .live) liveHref "Live view" "Follow the newest frame. This changes only the view.",
        if bufferedCount == 0 then el .button [kv .type "button", kv .cls "btn", flg .disabled,
          kv .title "Nothing to pause yet."] [txt "Pause view"]
        else viewChoice (query.mode == .paused) pauseCurrentHref "Pause view" "Pause the display only. The agent continues."
      ],
      if bufferedCount == 0 then el .span [kv .cls "legend"] [txt "0 buffered frames · Replay awaits the first capture."]
      else el .div [kv .cls "playback"] [
        el .div [kv .cls "choice"] [
          el .a [kv .cls "btn", kv .href (stepHref 0), kv .ariaLabel "Oldest frame"] [txt "First"],
          el .a [kv .cls "btn", kv .href (stepHref (curIdx - 10)), kv .ariaLabel "Back ten frames"] [txt "−10"],
          el .a [kv .cls "btn", kv .href (stepHref (curIdx - 1)), kv .ariaLabel "Previous frame"] [txt "−1"],
          el .a [kv .cls "btn", kv .href (stepHref (curIdx + 1)), kv .ariaLabel "Next frame"] [txt "+1"],
          el .a [kv .cls "btn", kv .href (stepHref (curIdx + 10)), kv .ariaLabel "Forward ten frames"] [txt "+10"],
          el .a [kv .cls "btn", kv .href (stepHref (bufferedCount - 1)), kv .ariaLabel "Newest frame"] [txt "Last"]
        ],
        el .form [kv .method "GET", kv .action "/", kv .cls "jump-form"] [
          vd .input [kv .type "hidden", kv .name "view", kv .value "paused"],
          vd .input [kv .type "hidden", kv .name "run", kv .value (runHex lifecycle.identityValue.run)],
          vd .input [kv .type "hidden", kv .name "epoch", kv .value (toString lifecycle.identityValue.agentEpoch)],
          whenNode (query.refresh != .auto)
            (vd .input [kv .type "hidden", kv .name "refresh", kv .value query.refresh.tag]),
          whenNode query.inside (vd .input [kv .type "hidden", kv .name "inside", kv .value "1"]),
          match query.openSection with
            | some s => vd .input [kv .type "hidden", kv .name "open", kv .value s.tag]
            | none => .empty,
          vd .input [kv .type "number", kv .name "frame", kv .cls "jump-input",
            kv .min (toString (max 1 oldestId)), kv .max (toString (max 1 newestId)),
            kv .value (toString (max 1 curAdmittedId)), kv .ariaLabel "Admitted capture ID"],
          el .button [kv .type "submit", kv .cls "btn"] [txt "Jump"]
        ]
      ]
    ],
    el .div [kv .cls "view-options"] [
      el .div [kv .cls "choice", kv .role "group", kv .ariaLabel "Page refresh"] [
        el .span [kv .cls "lbl"] [txt "Refresh"],
        refreshChoice .auto "Auto" "Adjust page updates to the run and the selected view.",
        refreshChoice .sec1 "1s" "Refresh this page every second.",
        refreshChoice .sec2 "2s" "Refresh this page every two seconds.",
        refreshChoice .sec5 "5s" "Refresh this page every five seconds.",
        refreshChoice .off "Off" "Read without page updates. The live map stream is independent."
      ],
      el .div [kv .cls "choice", kv .role "group", kv .ariaLabel "Map display"] [
        viewChoice (!query.stream) stillHref
          "SVG Stage" "Draw the map from the capture shown on this page.",
        viewChoice query.stream streamHref
          "Live Stream (BMP)" "Show the newest map between page updates. Leaves paused replay.",
        el .a [kv .cls "btn", kv .href "/stage.bmp", kv .title "Open a still image of the newest map."] [txt "BMP Snapshot"]
      ]
    ],
    el .div [kv .cls "legend-row"] [
      el .span [kv .cls "legend"] [txt (if bufferedCount == 0 then "Pause holds the view. Stop asks the agent to finish its current attempt." else transportSummary)],
      el .span [kv .cls "legend"] [
        txt (match refreshSecs with
          | some s =>
            if query.stream then s!"Live BMP stream · HTML auto-refresh: every {s}s"
            else s!"Page refreshes every {s}s."
          | none =>
            if query.stream then "Live BMP stream · HTML auto-refresh: off (as-of snapshot)"
            else if query.refresh == .auto && phase == .idle then "Automatic refresh waits while stopped."
            else if query.refresh == .auto && query.mode == .paused then "Automatic refresh waits while paused."
            else "Page refresh is off.")
      ]
    ]
  ]
  let ribbonOptionLegend : List Node :=
    (List.range 3).map fun idx =>
      let text := match latestFrame with
        | some f => (optionSlotLabel f.subtaskPolicy f.skillNames f.subtaskUnit f.subtaskBonus idx).fullLabel
        | none => s!"option {idx + 1}"
      el .span [kv .cls "legend"] [optionSwatch idx, txt text]
  let ribbonPanel := el .section [kv .id "ribbon", kv .ariaLabel "Option history"] [
    el .div [kv .cls "row"] [
      el .h2 [] [txt "When does the agent switch skills?"],
      el .span [kv .cls "eyebrow"] [txt "Option history"]
    ],
    el .div [kv .cls "lede"] [
      txt "An option is a skill that can last several steps. A tick above a band marks a start. A tick below marks an end. Two bands in the same lane can mean the agent chose that skill again."
    ],
    readingDisclosure pinnedQuery autoRefresh .interruptions "interruptions" [kv .cls "cite"]
      "Interruptions & sources" [
        el .div [kv .id "interruptions", kv .cls "body"] [
          el .p [] [txt "Frequent changes can come from interruptions and immediate re-selection. A skill can give way to a more valuable choice or to an exploratory run. The first step served by that run ends the skill without terminal credit."],
          txt "Sutton, Precup & Singh, AIJ 112 (1999) p. 17 (interruption compares Q",
          el .sup [] [txt "μ"], txt "(s", el .sub [] [txt "t"], txt ", o) to V",
          el .sup [] [txt "μ"], txt "(s)); Dabney, Ostrovski & Barreto, arXiv:2006.01782v1 §4.2 (exploratory runs)."
        ]
      ],
    renderRibbonSvg summaries (if query.mode == .paused then clampedIdx else none),
    el .div [kv .cls "legend-row"] ([el .span [kv .cls "legend"] [el .span [kv .cls "swatch sw-primitive"] [], txt "single action"]] ++ ribbonOptionLegend ++ [
      el .span [kv .cls "legend"] [el .span [kv .cls "swatch sw-goal"] [], txt "goal change"]
    ]),
    match displaySummary, latestFrame with
    | some s, some f => el .div [] [
        el .p [kv .cls "cursor-readout"] [
          txt s!"{curIdLabel} · {actionLabel.toLower} · {(f.actionNames[s.action]?.getD "—").replace "_" " "} · {s.decisionSource.replace "_" " "} · reward received ",
          valueMark s.reward,
          el .span [kv .cls "fine"] [txt eventOrder]
        ],
        readingDisclosure pinnedQuery autoRefresh .skills "skill-totals" [kv .cls "cite"]
          s!"Lifetime skill use & endings · newest capture {newestIdLabel}" [
            el .p [kv .id "skill-totals", kv .cls "fine"] [txt "Totals include restored history. The labels describe the newest targets for each slot. Targets can change over time."],
            el .div [kv .cls "option-grid"] ((List.range 3).map (optionTotals f))
          ]
      ]
    | _, _ => .empty
  ]
  let mapHistoryText := match snapshot.world with
    | some ⟨_, mem⟩ =>
      if snapshot.observation.mapPartial || mem.isIncomplete then
        "partial (observations may be missing around stops, restarts, or drops)"
      else
        "complete since start"
    | none =>
      if snapshot.observation.mapPartial then
        "unavailable (no retained map; history may be partial)"
      else match latestFrame with
        | some f =>
          if f.summary.side > mapSideCapacity then
            s!"unavailable (world side {formatNatCommas f.summary.side} exceeds {formatNatCommas mapSideCapacity} server map limit)"
          else
            "unavailable (no terrain observed yet)"
        | none => "unavailable (no terrain observed yet)"
  let worldSideText := match snapshot.world with
    | some ⟨key, _⟩ => s!"{key.side.val} × {key.side.val}"
    | none =>
      match latestFrame with
      | some f =>
        if f.summary.side > mapSideCapacity then s!"{f.summary.side} × {f.summary.side} (unretained)"
        else s!"{f.summary.side} × {f.summary.side}"
      | none => "—"
  let sensorEmptyCaption :=
    if proj.selectedIsEarlier then "Sensor view unavailable for earlier captures" else "No sensor frame yet"
  let overviewEmptyCaption := match latestFrame with
    | some f =>
      if f.summary.side > mapSideCapacity then "Exceeds 4,096 map limit"
      else "No terrain map yet"
    | none => "No terrain map yet"
  let captureScope := if proj.selectedIsEarlier then s!"Capture {curIdLabel}" else "Newest capture"
  let worldPanels := el .section [kv .id "world-panels", kv .ariaLabel "Compare the agent’s view with the viewer’s map"] [
    el .div [kv .cls "panel"] [
      el .div [] [
        el .h2 [] [txt "What the agent sees"],
        el .div [kv .cls "lede"] [txt (if proj.selectedIsEarlier then s!"Action is from {curIdLabel}. Only the newest capture {newestIdLabel} retains the 11 × 11 observation. Map position and facing are viewer-only pose context shown under The world so far." else "Acorn sees a world-aligned 11 × 11 window of tiles, plus energy, daylight, task cues, inventory and its own predictions — never its absolute map coordinates or facing direction. Everything outside this square is the viewer’s record. Orange dots show food and brown diamonds mark deer.")],
        kvRow "Sensor window" "11 × 11 tiles (world-aligned)",
        kvRow actionLabel actionName,
        terrainKey,
        whenNode (isRunning && query.refresh == .off && query.mode == .live && !query.inside)
          (el .a [kv .cls "restore-link", kv .href followHref] [txt "Resume automatic updates ↑"])
      ],
      renderSensorSvg proj.selectedFull sensorEmptyCaption
    ],
    el .div [kv .cls "panel"] [
      el .div [] [
        el .h2 [] [txt "The world so far"],
        el .div [kv .cls "lede"] [txt (if proj.selectedIsEarlier then s!"The white dot marks viewer-only pose at {curIdLabel}. Terrain includes observations through {newestIdLabel}." else "The viewer keeps a map of terrain the agent has sensed and displays viewer-only pose (map coordinates and facing). The agent only receives its local observation. Coverage measures how much terrain it has seen.")],
        kvRow "Sensed" seenStat,
        match snapshot.world with
        | some ⟨key, mem⟩ => el .progress [kv .value (toString mem.seen), kv .max (toString (key.side.val * key.side.val)),
            kv .ariaLabel "Share of world tiles sensed during this run"] []
        | none => .empty,
        whenNode (snapshot.world.isSome && displaySummary.isSome) (el .p [kv .cls "fine"] [
          txt "The blue box frames the camera. The white dot marks Acorn. ",
          whenNode (latestFrame.any (·.summary.side > 128)) (txt "Small patches can fall between samples on the world map. "),
          whenNode query.stream (txt "These maps show the last page load.")
        ]),
        kvRow "Position on map (viewer)" (match displaySummary with | some s => s!"({s.x}, {s.y})" | none => "—"),
        kvRow "Facing (viewer)" (match displaySummary with | some s => facingName s.facing | none => "—"),
        kvRow "World size" worldSideText,
        whenNode (snapshot.world.isSome || latestFrame.isSome || snapshot.observation.mapPartial) (kvRow "Map history" mapHistoryText),
        kvRow "Seed" (toString lifecycle.identityValue.seed),
        match displaySummary with
        | some s =>
          readingDisclosure pinnedQuery autoRefresh .reward "reward-exploration" [kv .cls "cite"]
            s!"{captureScope} · reward & exploration" [
              el .div [kv .id "reward-exploration"] [
                kvRow "Reward received" (s.reward.formatCompact 3) (!s.reward.isFinite),
                el .p [kv .cls "fine"] [txt eventOrder],
                el .div [kv .title "The one-step controller’s exploration rate. It excludes option and higher-level rates."] [
                  kvRow "Primitive exploration (ε)" (s.eps.formatCompact 4) (!s.eps.isFinite)
                ]
              ],
              match latestFrame with
              | none => .empty
              | some f =>
                match f.controlCriterion with
                | .discounted => kvRow s!"Newest {newestIdLabel} · discounted control" "Gain N/A"
                | .differential => el .div [] [
                  kvRow s!"Newest {newestIdLabel} · differential gain" (f.rewardRate.formatCompact 4) (!f.rewardRate.isFinite),
                  el .p [kv .cls "fine"] [txt "The learner estimates a reward rate after its update. The separate reward-per-step chart averages observations."]
                ],
              el .p [kv .cls "fine"] [txt "ε is the one-step controller’s exploration rate. Option and higher-level rates are outside the viewer. Dabney, Ostrovski & Barreto, Temporally-Extended ε-Greedy Exploration (2020), p. 5, “when/how often to explore”."]
            ]
        | none => .empty
      ],
      renderWorldOverviewSvg snapshot.world displaySummary proj.selectedFull overviewEmptyCaption
    ],
    worldGuide pinnedQuery autoRefresh
  ]
  let researchLabel : List Node := [
    flowIcon,
    el .span [] [
      el .b [] [txt "Inside the agent"],
      el .span [kv .cls "sub"] [txt "Explore how the agent turns observations into skills, predictions and plans."]
    ]
  ]
  let closeInsideHref := { pinnedQuery with inside := false }.href ++ "#research"
  let researchDetails : Node :=
    if !query.inside then
      el .section [kv .id "research", kv .cls "research-details", kv .ariaLabel "Inside the agent"] [
        el .a [kv .cls "research-toggle", kv .href insideHref, kv .ariaExpanded "false",
          kv .title (if autoRefresh then "Open detailed panels with automatic page refresh off." else "Open detailed algorithm panels.")] researchLabel
      ]
    else
      let liveLit := liveness == .live && query.mode == .live && !proj.selectedIsEarlier
      let missionStrip :=
        let (fOn, sOn, oOn, mOn, pOn, fVal, sVal, oVal, oCap, mVal, mCap, pVal) := match latestFrame with
          | some f =>
            let fLive : Bool := liveLit && observer.retireChangedAt == some observer.admittedCount
            let sLive : Bool := liveLit && observer.subtaskChangedAt == some observer.admittedCount
            let oLive : Bool := liveLit && decide (f.summary.skill < 3)
            let mLive : Bool := liveLit && decide (f.summary.optionEndSkill < 3)
            let pLive : Bool := liveLit && observer.planningChangedAt == some observer.admittedCount
            let (optName, optCap) :=
              if f.summary.skill < 3 then
                let lbl := optionSlotLabel f.subtaskPolicy f.skillNames f.subtaskUnit f.subtaskBonus f.summary.skill
                (lbl.shortName, lbl.target)
              else ("Single action", "No option active")
            let modCap := match f.controlCriterion with
              | .discounted => "Reward & continuation value"
              | .differential => "Reward, continuation & start duration"
            (fLive, sLive, oLive, mLive, pLive,
             s!"{formatCount f.imprintUnits "imprint unit" "imprint units"} · {formatNatCommas f.retireCount} retired",
             f.subtaskPolicy.tag,
             optName, optCap,
             "3 option models", modCap,
             formatCount f.planningSteps "backup" "backups")
          | none => (false, false, false, false, false, "—", "—", "—", "No option reported", "—", "Awaiting model predictions", "—")
        let agScoreStr := match observer.agreement with
          | some ag => agreementHeadlineText ag
          | none => "—"
        let passText := match observer.agreement with
          | some ag =>
            let gp := ag.goalProgress
            let stopTag := if ag.stopped then " · stopped" else ""
            match classifyGoalHeadline gp ag.stopped with
            | .invalid | .unavailable => (goalHeadlineDisplay gp ag.stopped).tileCaption ++ "."
            | .waiting cycle goalCount _ =>
              s!"Pass {cycle + 1}{stopTag} · waiting · 0/{goalCount} resolved so far (incomplete)."
            | .firstIncomplete _ cycle achieved resolved goalCount _ =>
              s!"Pass {cycle + 1}{stopTag} · {achieved} of {goalCount} goals achieved so far ({resolved}/{goalCount} resolved · incomplete)."
            | .completed _ compCycle compAch goalCount curCycle curResolved curAchieved _ =>
              if curCycle > compCycle && curResolved < goalCount then
                s!"Latest complete: Pass {compCycle + 1} · {compAch} of {goalCount} goals achieved. Pass {curCycle + 1}{stopTag} · {curAchieved}/{goalCount} achieved so far ({curResolved}/{goalCount} resolved · incomplete)."
              else
                s!"Pass {compCycle + 1}{stopTag} · complete · {compAch} of {goalCount} goals achieved."
          | none => "No pass reported."
        let (attemptRate, attemptsText) := match latestFrame with
          | some f =>
            let good := f.lifetimeGoalSuccesses.toList.sum
            let attempts := f.lifetimeGoalAttempts.toList.sum
            (formatPercent1 good attempts,
              s!"{formatNatCommas good} of {formatCount attempts "attempt" "attempts"} over the agent’s lifetime through newest capture {newestIdLabel}. ")
          | none => ("—", "Waiting for lifetime attempts. ")
        let newestScope := if latestFrame.isSome then s!"Newest capture {newestIdLabel}" else "No capture yet"
        let node (name question value caption : String) (active : Bool) : Node :=
          el .div [kv .cls (if active then "node on" else "node")] [
            el .div [kv .cls "t"] [txt (if active then name ++ " · now" else name)],
            el .p [] [txt question],
            el .div [kv .cls "v"] [txt value],
            el .div [kv .cls "c"] [txt caption]
          ]
        let featureDetail := match latestFrame with
          | some f =>
            let last := match f.retireUnit, f.retireStep with
              | some unit, some step => s!" Last retired unit {formatNatCommas unit} at lifetime step {formatNatCommas step}."
              | _, _ => ""
            s!"{formatNatCommas f.weightSpace} weights per learner.{last}"
          | none => "How many patterns are kept or replaced?"
        let targetDetail := match latestFrame with
          | some f => el .div [kv .cls "construction"] ((List.range 3).map fun i =>
              el .span [] [optionSwatch i, txt (slotLabel f i).fullLabel])
          | none => txt "Targets arrive with the first frame."
        el .div [kv .id "mission"] [
          whenNode (refreshSecs.isSome || query.refresh == .off)
            (el .div [kv .cls "reading"] [
              if refreshSecs.isSome then
                el .a [kv .href ({ pinnedQuery with inside := true, refresh := .off }.href ++ "#research")]
                  [txt "Turn off page refresh while reading"]
              else el .a [kv .href ({ pinnedQuery with inside := true, refresh := .auto }.href ++ "#research")]
                  [txt "Restore automatic page refresh"],
              el .span [kv .cls "fine"] [txt "Changing the view leaves the run alone."]
            ]),
          el .div [kv .cls "thesis"] [
            el .div [] [
              el .div [kv .cls "eyebrow"] [txt "Lean 4 · The Alberta Plan"],
              el .h2 [] [txt "One continual learner in a big world."],
              el .p [] [txt "How can one agent keep learning when the world is too big to remember in full? Acorn brings perception, action and planning together in Lean 4, with limits on memory and work per step."]
            ],
            el .div [] [
              el .p [] [txt "The Alberta Plan starts with one stream of experience. The agent acts, receives an observation and a reward, and uses them to update what it predicts and what it will do next."],
              el .p [kv .cls "fine"] [txt "Lean proofs check specific contracts in the code. The figures here describe this run. This read-only view uses core reports and labelled calculations, with no client scripts and a strict content security policy."]
            ]
          ],
          el .div [kv .id "progression"] [
            el .div [kv .cls "row"] [
              el .h2 [] [txt "OaK’s five stages — the FC-STOMP progression"],
              el .span [kv .cls "pill"] [txt s!"{modeLabel} · {newestScope}"]
            ],
            el .p [kv .cls "lede"] [txt "How can the agent plan beyond a single action? Options and Knowledge (OaK) connects a pattern in what the agent sees with a skill it can use and a prediction of what happens next."],
            el .div [kv .id "loop"] [
              node "1. Features" "Encode patterns in the local view and task." fVal featureDetail fOn,
              node "2. Subtasks" "Turn a pattern into a smaller goal." (sVal.replace "_" " ") "Task reward plus a stopping bonus" sOn,
              node "3. Options" "Learn a skill and when to stop using it." oVal oCap oOn,
              node "4. Models" "Predict what happens if the agent uses a skill." mVal mCap mOn,
              node "5. Planning" "Use predictions to update the value of a choice." pVal "Value updates over the agent’s lifetime" pOn
            ],
            el .p [kv .cls "frontier"] [
              el .b [kv .title "The return points to continuing feature re-ranking. Utility feedback through all five stages remains a research goal."] [txt "↶ Open question · "],
              txt "If a skill rarely helps with planning, should the agent replace the feature behind it? Acorn re-ranks features. Feeding usefulness back through every stage remains open (Alberta Plan, Step 11)."
            ],
            el .details [kv .cls "cite"] [
              el .summary [] [txt "Feature construction, targets & sources"],
              el .div [kv .cls "body"] [
                el .p [] [txt "The ranked agent uses eight fixed tilings over hand-designed channels. Only the random ±1 projections of the local window and task words, called imprint units here, are tested and replaced. These differ from Javed’s continual imprinting (thesis, ch. 9)."],
                el .div [] [el .b [] [txt "Option targets · "], targetDetail],
                el .p [] [txt "The ranked agent uses positive weights from a reward prediction to select features. Each subtask combines task reward with a bonus for stopping when its target is active. Other configurations can supply hand-authored targets. “Now” marks a retirement, target change, active skill, skill ending or planning update on the newest live capture."],
                el .p [] [txt "Sutton, The OaK Architecture: A Vision of SuperIntelligence from Experience (RLC 2025 keynote), FC-STOMP. Sutton, Bowling & Pilarski, The Alberta Plan for AI Research (2023), pp. 1–2, 6 and 10, Steps 1 and 11, Fig. 3."],
                el .p [] [txt "Sutton, Machado et al., Reward-Respecting Subtasks for Model-Based Reinforcement Learning (AIJ 324, 2023, arXiv:2202.03466v4), pp. 3 and 8, STOMP and eq. (4), “the stopping bonus”. Acorn uses the ranked weight to set this bonus."],
                el .p [] [txt "Feature replacement · Mahmood & Sutton, Representation Search through Generate and Test (2013), p. 3. Planning · Sutton, Machado et al., §5, p. 16, eq. (19). A backup updates a value from a model prediction."]
              ]
            ]
          ],
          el .div [kv .cls "tiles"] [
            el .div [kv .cls "tile", kv .title "Lifetime goal successes divided by attempts across all four families at the newest capture. The latest pass counts each goal once."] [
              el .div [kv .cls "k"] [txt "Successful attempts"],
              el .div [kv .cls "v"] [txt attemptRate],
              el .div [kv .cls "d"] [txt (attemptsText ++ passText)]
            ],
            rewardTile latestFrame,
            el .div [kv .cls "tile", kv .title "Predictive agreement gives equal weight to each of the eleven questions. Higher is better."] [
              el .div [kv .cls "k"] [txt "Predictive agreement"],
              el .div [kv .cls "v"] [txt agScoreStr],
              el .div [kv .cls "d"] [txt "Forecasts checked against outcomes · points out of 100 since this evaluator started."]
            ],
            el .div [kv .cls "tile", kv .title "Tiles sensed at least once, divided by the whole world. The viewer retains this map."] [
              el .div [kv .cls "k"] [txt "Terrain coverage"],
              el .div [kv .cls "v"] [txt seenTopStat],
              el .div [kv .cls "d"] [txt s!"Tiles sensed this run · {mapHistoryText}."]
            ]
          ]
        ]
      let knowledgeCol :=
        match observer.agreement with
        | some ag =>
          let agScoreText := agreementHeadlineText ag
          let agErrText := match ag.error with
            | some e => formatMillionths e
            | none => "—"
          let agStartedText := match ag.started with
            | some st => s!"step {formatNatCommas st}"
            | none => "waiting"
          let agStopTag := if ag.stopped then " · stopped" else ""
          let cards := (List.range 11).map fun idx =>
            let name := (ag.demonNames[idx]?.getD s!"GVF {idx + 1}").replace "_" " "
            let policy := (ag.demonTargetPolicy[idx]?.getD "—").replace "_" " "
            let status := (ag.status[idx]?.getD "—").replace "_" " "
            let sc := ag.channelText[idx]?.join.getD (agreementPointsText (ag.channelScore[idx]?.join) ag.scale)
            let hasSc := (ag.channelScore[idx]?.join).isSome
            let chErr := match ag.channelError[idx]?.join with
              | some e => formatMillionths e
              | none => "—"
            let gammaStr := (ag.demonGamma[idx]?.getD .nonFinite).formatCompact 4
            let horizonSteps := ag.horizon[idx]?.getD 0
            let effHorizon := ag.demonHorizon[idx]?.getD .nonFinite
            let envStr := formatEnvelope effHorizon
            let settled := ag.count[idx]?.getD "0"
            let pend := ag.pending[idx]?.getD 0
            let cens := ag.censored[idx]?.getD "0"
            let startRange := formatStepRange (ag.startFirst[idx]?.join) (ag.startLast[idx]?.join)
            let settleRange := formatStepRange (ag.settlementFirst[idx]?.join) (ag.settlementLast[idx]?.join)
            let tailStr := match ag.tail[idx]?.join with
              | some t => formatMillionths t
              | none => "—"
            let roundStr := match ag.rounding[idx]?.join with
              | some r => formatMillionths r
              | none => "—"
            let (pred, cum, ret, err) := match latestFrame with
              | some f =>
                ((f.demons[idx]?.getD .nonFinite).formatCompact 3,
                 (f.cums[idx]?.getD .nonFinite).formatCompact 3,
                 (f.settledReturn[idx]?.getD .nonFinite).formatCompact 3,
                 (f.settledError[idx]?.getD .nonFinite).formatCompact 3)
              | none => ("—", "—", "—", "—")
            let invalid := status == "invalid" || status == "saturated"
            el .details [kv .cls "agreement-card"] [
              el .summary [] [
                txt s!"{idx + 1}. {name}",
                el .span [kv .cls (if invalid then "broken" else if hasSc then "has-score" else "fine")]
                  [txt s!"{sc} · {status}"]
              ],
              kvRow "Normalized RMSE · lower is better" chErr invalid,
              kvRow "Target policy" policy,
              kvRow "Observed policy" "Evolving behaviour",
              kvRow "Discount γ" gammaStr,
              kvRow "Finite horizon" (formatCount horizonSteps "step" "steps"),
              kvRow "Effective horizon / envelope" s!"{effHorizon.formatCompact 2} / {envStr}",
              kvRow "Settled / pending / censored" s!"{settled} / {formatNatCommas pend} / {cens}",
              kvRow "Forecast start steps" startRange,
              kvRow "Settlement steps" settleRange,
              kvRow "Tail / arithmetic allowances" s!"{tailStr} / {roundStr}",
              el .p [kv .cls "scope-note"] [txt s!"Newest capture {newestIdLabel} · the latest return checks an earlier prediction."],
              kvRow "Prediction / signal" s!"{pred} / {cum}",
              match latestFrame with
              | some _ =>
                if settled != "0" then
                  kvRow "Last settled return / error" s!"{ret} / {err}"
                else el .details [kv .cls "cite"] [
                  el .summary [] [txt (if ag.stopped then "No confirmed settlement in this process" else "Waiting for the future…")],
                  el .p [] [txt "A checkpoint can restore a past result. With no settlement in this process at capture, this view cannot tell a saved zero from an initial value."],
                  kvRow "Stored return / error" s!"{ret} / {err}"
                ]
              | none => el .p [kv .cls "fine"] [txt "No capture to pair with this report."]
            ]
          let lifetimeChartNode := match latestFrame with
            | some f => renderLifetimeHistorySvg f
            | none => el .div [kv .cls "lede"] [txt "Waiting for newest full capture for lifetime history."]
          el .div [kv .cls "panel"] [
            el .div [kv .cls "eyebrow"] [txt "Knowledge"],
            el .h2 [] [txt "How accurate are its predictions?"],
            el .p [kv .cls "lede"] [txt "The agent forecasts eleven signals. Once enough steps have passed, the evaluator compares each forecast with the return it actually observed."],
            el .div [kv .cls "agreement-primary"] [
              el .div [kv .cls "k"] [txt "Prediction diagnostic"],
              el .strong [kv .cls (if ag.score.isSome then "has-score" else if agScoreText == "invalid" || agScoreText == "saturated" then "broken" else "")] [txt agScoreText],
              whenNode ag.score.isSome
                (el .progress [kv .value (toString (ag.score.getD 0)), kv .max (toString (max 1 ag.scale)),
                  kv .ariaLabel "Predictive agreement"] []),
              el .p [kv .cls "fine"] [txt "Agreement · 0–100 points, higher is better. Every question must have a settled forecast."],
              kvRow "Normalized RMSE · lower is better" agErrText,
              el .div [kv .cls "scope-note"] [txt s!"This process · from {agStartedText} through lifetime step {formatNatCommas ag.clock}{agStopTag}. Independent of replay."]
            ],
            el .details [kv .cls "cite"] [
              el .summary [] [txt "Scoring, uncertainty & provenance"],
              el .div [kv .cls "body"] [
                el .p [] [txt "Acorn normalizes each forecast error by E = 2 × the admitted binary32 horizon. It takes the mean squared error for each question, weights all eleven means equally, then takes the square root (RMSE). Agreement is 100 × (1 − RMSE)."],
                el .p [] [txt "A forecast of the true mean can still differ from a noisy outcome. This diagnostic measures finite returns under changing behaviour. It supplies no noise estimate, baseline or evidence of improved goal achievement."],
                el .p [] [txt "The finite tail bound γᴴ/(1−γ), divided by E, and the binary32 arithmetic allowance bound changes in normalized RMSE. Higher error gives lower agreement, reversing the endpoints. These are conservative bounds, not confidence intervals."],
                el .p [] [txt "The evaluator aggregates squared discrepancies exactly after return rounding. RMSE rounds down by less than 0.000001. Scores use hundredths of a point with <0.01 or >99.99 near the ends and 100 only for zero discrepancy."],
                el .p [] [txt "A new process starts a new evaluator, including on resume. Futures lost at a stop or world boundary can be censored. Without a final report the fate of pending forecasts is unknown."],
                kvRow "Settlement stride" (toString ag.settleStride),
                kvRow "Process start marker" s!"{formatNatCommas ag.processStartedMs} ms",
                kvRow "Source / build" s!"{(ag.sourceSha.take 12).toString} / {(ag.buildSha.take 12).toString}"
              ]
            ],
            renderAgreementHistorySvg ag,
            lifetimeChartNode,
            el .h3 [] [txt "The eleven prediction questions"],
            el .p [kv .cls "scope-note"] [txt s!"Each general value function forecasts a future signal. Open a question for its evaluation window and newest capture {newestIdLabel}."],
            el .div [kv .cls "agreement-channels"] cards
          ]
        | none =>
          el .div [kv .cls "panel"] [
            el .h2 [] [txt "How accurate are its predictions?"],
            el .div [kv .cls "lede"] [txt "The agent predicts future signals. Each forecast needs time to be checked against what happens next. No predictions are available yet."]
          ]
      let behaviourCol :=
        match latestFrame, displaySummary with
        | some f, some s =>
          let newestTag := s!"Newest capture {newestIdLabel}"
          let probability := f.actionProbs[f.summary.action]?.getD .nonFinite
          let chosen := (f.actionNames[f.summary.action]?.getD "—").replace "_" " "
          let (gainText, gainBroken) := match f.controlCriterion with
            | .discounted => ("N/A (discounted)", false)
            | .differential => (f.rewardRate.formatCompact 4, !f.rewardRate.isFinite)
          let criterionLabel := match f.controlCriterion with
            | .discounted => "discounted"
            | .differential => "differential (average reward)"
          el .div [kv .cls "panel"] [
            el .div [kv .cls "eyebrow"] [txt "Behaviour"],
            el .h2 [] [txt "How does it choose an action?"],
            el .p [kv .cls "lede"] [txt "The meta-controller can start a skill or hand one choice to the primitive controller. Any skill can start in any state. A skill can end early, and exploration can take over."],
            el .h3 [] [txt s!"Action · {captureScope}"],
            el .p [kv .cls "scope-note"] [txt eventOrder],
            kvRow actionLabel actionName,
            kvRow "Selecting layer" (s.decisionSource.replace "_" " "),
            kvRow "Exploration branch" (if s.explored then "Yes" else "No"),
            kvRow "Primitive exploration rate ε" (s.eps.formatCompact 4) (!s.eps.isFinite),
            kvRow "Reward received" (s.reward.formatCompact 3) (!s.reward.isFinite),
            el .h3 [] [txt s!"Decision details · {newestTag}"],
            kvRow "Control criterion" criterionLabel,
            kvRow "Estimated reward rate (gain)" gainText gainBroken,
            kvRow s!"Chance of {chosen}" (probabilityText probability) (!probability.isFinite),
            whenNode f.summary.terminal (el .p [kv .cls "scope-note"] [txt "This final capture repeats the last action and its decision details. There is no new choice."]),
            optionBoundary f,
            el .p [kv .cls "scope-note"] [txt "A check marks the reported choice. Bars extend from zero on the same scale within each chart. The largest magnitude fills one side. Read the numbers for very small values. Chances describe the selection policy."],
            el .h3 [] [txt (if f.summary.decisionSource == "option" && f.summary.skill < 3 then
              s!"Option action values · {(slotLabel f f.summary.skill).shortName}" else "Primitive action values")],
            actionValues f.actionNames f.controlValues f.actionProbs f.summary.action true,
            el .h3 [] [txt "Meta-controller"],
            actionValues (metaActionLabels f) f.metaValues f.metaProbs f.metaAction (f.metaAction < f.metaValues.size),
            el .details [kv .cls "cite"] [
              el .summary [] [txt "Learning, exploration & sources"],
              el .div [kv .cls "body"] [
                el .p [] [txt "The control learner updates the value of an executed action from reward and its next prediction. The per-update error is outside this view. Expand individual learners under step sizes for the features eligible for credit."],
                el .p [] [txt "Javed, Swift-Sarsa: Fast and Robust Linear Control (2025), arXiv:2507.19539v1, p. 2 eq. (4), “The TD error in Swift-Sarsa”, and p. 5 Algorithm 1. In the algorithm’s notation, δ′ = r + γ v[aₜ] − v_old. Both weight-update terms vanish at zero error and zero predictions."],
                el .p [] [txt "Acorn uses executed-stream Sarsa for credit within an option. Sutton, Precup & Singh, Between MDPs and Semi-MDPs (1999), pp. 24–25, eqs. (20)–(21), describe intra-option Q-learning. Acorn’s adaptation is in prior-art review PAR-9."],
                el .p [] [txt "Differential control subtracts an estimate of the reward rate before adding the next value. Sutton & Barto, Reinforcement Learning: An Introduction, 2nd ed. (2018), §10.3, pp. 251–252 and Exercise 10.8. Discounted control uses no gain."],
                el .p [] [txt "Dabney, Ostrovski & Barreto, Temporally-Extended ε-Greedy Exploration (2020), p. 5, “when/how often to explore”. Only primitive ε appears here. Persistence and higher-level exploration rates are outside this view."]
              ]
            ],
            el .h3 [] [txt s!"Option models · {newestTag}"],
            el .p [kv .cls "lede"] [txt "For each skill, the model predicts reward during the skill and value after it ends. Planning uses these predictions to update a choice without having to try it again."],
            whenNode (f.controlCriterion == .differential) (el .p [kv .cls "scope-note"] [
              txt "Each prediction assumes a fresh start, even during a skill. Duration is the predicted total length from that start."]),
            kvRow "Planning backups · agent lifetime" (formatNatCommas f.planningSteps),
            el .p [kv .cls "fine"] [txt "Backups and skill totals include restored history. Bellman error measures a planning discrepancy."],
            el .div [kv .cls "models"] ((List.range 3).map (optionModel f)),
            el .details [kv .cls "cite"] [
              el .summary [] [txt "Models, planning & sources"],
              el .div [kv .cls "body"] [
                el .p [] [txt "Sutton, Machado et al., Reward-Respecting Subtasks for Model-Based Reinforcement Learning, arXiv:2202.03466v4, p. 13 eq. (12), “expected cumulative discounted reward”, and §5, p. 16 eq. (19), the planning update."],
                el .p [] [txt "Acorn’s models combine ranked feature predictions with a learned correction. The continuation estimates the value at the end, accounting for time. See Acorn’s prior-art review PAR-13 and PAR-14 for the model and Dyna backups."]
              ]
            ],
            el .h3 [] [txt "How surprising was the next step?"],
            el .p [kv .cls "lede"] [txt "The viewer compares adjacent predictions for eleven signals. A larger bar means the next observation differed more from the prediction."],
            renderSurpriseSvg observer.samples.values,
            el .details [kv .cls "cite"] [
              el .summary [] [txt "How surprise is calculated"],
              el .p [] [txt "Mean absolute temporal-difference residual |cₜ + γ P(sₜ) − P(sₜ₋₁)| across the eleven projected predictions. The viewer computes with values scaled to millionths. The learner’s internal error is outside this display."]
            ]
          ]
        | _, _ =>
          el .div [kv .cls "panel"] [
            el .h2 [] [txt "How does it choose an action?"],
            el .div [kv .cls "lede"] [txt "The agent can take a single action or follow a skill over several steps. Compare their predicted values and chances of selection once observations arrive."]
          ]
      let col3 :=
        match latestFrame, displaySummary with
        | some f, some s =>
          let famRows := (List.range 4).map fun idx =>
            let nm := (f.goalFamilyNames[idx]?.getD s!"Family {idx + 1}").replace "_" " "
            let att := f.lifetimeGoalAttempts[idx]?.getD 0
            let suc := f.lifetimeGoalSuccesses[idx]?.getD 0
            let stp := f.lifetimeGoalSteps[idx]?.getD 0
            el .tr [] [
              el .td [] [txt nm],
              el .td [] [txt s!"{formatNatCommas suc}/{formatNatCommas att}"],
              el .td [] [txt (formatPercent1 suc att)],
              el .td [] [txt (if att > 0 then formatDecimal1 (stp * 10 / att) else "—")]
            ]
          let headScope := if proj.selectedIsEarlier then s!" · newest capture {newestIdLabel}" else ""
          let aMetaStr := match s.aMeta with | some d => d.formatCompact 4 | none => "⚠ non-finite"
          let aOptStr := match s.aOpt with | some d => d.formatCompact 4 | none => "⚠ non-finite"
          let optionHeadNames : Array String := ((List.range f.alphaOptions.size).map fun idx =>
            let optIdx := idx / FeatureConstants.primitiveCount
            let actIdx := idx % FeatureConstants.primitiveCount
            let optName := (optionSlotLabel f.subtaskPolicy f.skillNames f.subtaskUnit f.subtaskBonus optIdx).shortName
            let actName := f.actionNames[actIdx]?.getD s!"a{actIdx}"
            s!"{optName}/{actName}").toArray
          el .div [kv .id "col3"] [
            el .div [kv .cls "panel"] [
              el .h2 [] [txt "Which goals does it achieve?"],
              el .div [kv .cls "scope-note"] [txt (if proj.selectedIsEarlier then s!"Scope: checkpoint-persistent lifetime totals (as of newest capture {newestIdLabel})." else "Scope: checkpoint-persistent lifetime totals.")],
              el .table [kv .cls "data"] [
                el .thead [] [el .tr [] [
                  el .th [] [txt "Family"], el .th [] [txt "Solved"], el .th [] [txt "Rate"], el .th [] [txt "Steps per attempt"]
                ]],
                el .tbody [] famRows
              ],
              el .details [kv .cls "cite"] ([
                el .summary [] [txt "Total steps per success"],
                el .p [] [txt "All attempt steps divided by successes, rounded down. Failed attempts add steps to the total. A dash means no success yet."]
              ] ++ (List.range 4).map fun i =>
                let successes := f.lifetimeGoalSuccesses[i]?.getD 0
                let steps := f.lifetimeGoalSteps[i]?.getD 0
                kvRow ((f.goalFamilyNames[i]?.getD s!"Family {i + 1}").replace "_" " ")
                  (if successes == 0 then "—" else formatNatCommas (steps / successes))),
              el .h3 [] [txt "By cycle · successes / attempts"],
              el .p [kv .cls "scope-note"] [txt "Each cell shows successes out of attempts, then mean steps per attempt. A + includes every later cycle."],
              renderCycleBucketTable f,
              el .p [kv .cls "fine"] [txt "Reward per family is unavailable in the retained view."]
            ],
            el .div [kv .cls "panel"] [
              el .h2 [] [txt "How much can it adapt?"],
              el .p [kv .cls "lede"] [txt "The step size α sets how strongly a weight can change. SwiftTD reports means over weights being adapted. A larger step size alone tells us little about success."],
              renderPlasticitySvg observer.samples.values,
              el .h3 [] [txt s!"Mean step sizes · {captureScope}"],
              kvRow "Demons (all 11 heads · a_dem)" (s.aDem.formatCompact 4) (!s.aDem.isFinite),
              kvRow "Primitive controller (all 9 heads · a_ctl)" (s.aCtl.formatCompact 4) (!s.aCtl.isFinite),
              kvRow "Meta-controller (positive active heads)" aMetaStr s.aMeta.isNone,
              kvRow "Options (positive active heads)" aOptStr s.aOpt.isNone,
              el .p [kv .cls "fine"] [txt "Core-emitted a_dem and a_ctl average per-head active α across all heads in the family (including idle zero-credit heads); viewer-computed Meta-controller and Options average only over heads with positive active α (0 when none are positive)."],
              el .p [kv .cls "scope-note"] [txt s!"Individual learners · newest capture {newestIdLabel}. Credit counts eligible features."],
              el .details [kv .cls "cite"] [
                el .summary [] [txt "Why tune the step size?"],
                el .p [] [txt "A learner must keep adjusting as experience changes. Sutton, Bowling & Pilarski, The Alberta Plan for AI Research, Step 1, PDF p. 6, calls for a “meta-algorithm for setting the step-size parameter”. These are Acorn’s current values."]
              ],
              namedLearnerDetailNode s!"Primitive controller{headScope}" f.actionNames f.alphaControl f.creditControl,
              namedLearnerDetailNode s!"Meta-controller{headScope}" (metaActionLabels f) f.alphaMeta f.creditMeta,
              namedLearnerDetailNode s!"Options{headScope}" optionHeadNames f.alphaOptions f.creditOptions,
              namedLearnerDetailNode s!"Demons{headScope}" f.agreement.demonNames f.alphaDemons f.creditDemons,
              modelLearnerDetailNode s!"Model heads{headScope}" f
            ],
            el .div [kv .cls "panel"] [
              el .h2 [] [txt "Resources & telemetry health"],
              whenNode proj.selectedIsEarlier
                (el .div [kv .cls "scope-note"] [txt s!"Update/env latencies reflect selected capture {curIdLabel}; remaining figures are newest-capture process observations."]),
              kvRow "Frames accepted by viewer this run" (formatNatCommas observer.admittedCount),
              kvRow "Control deadline / misses" "N/A / N/A",
              kvRow "update / env" s!"{formatNatCommas s.updateUs} µs / {formatNatCommas s.environmentUs} µs",
              kvRow "process uptime" (formatDurationMs f.processUptimeMs),
              kvRow "core RSS" (match f.coreRssBytes with | some b => formatBytes b | none => "—"),
              kvRow "checkpoint size" (match f.checkpointBytes with | some b => formatBytes b | none => "—"),
              kvRow "checkpoint write" (match f.checkpointWriteUs with | some u => s!"{formatNatCommas u} µs" | none => "—"),
              kvRow "checkpoint failures" (formatNatCommas f.checkpointFailures) (f.checkpointFailures > 0),
              kvRow "core refusals / drops" s!"{formatNatCommas f.telemetryRefusals} / {formatNatCommas f.telemetryDrops}",
              kvRow "server refused / non-finite" s!"{formatNatCommas observer.refusedCount} / {formatNatCommas observer.nonFiniteCount}" (observer.refusedCount > 0 || observer.nonFiniteCount > 0),
              kvRow "weight space / tilings" s!"{formatNatCommas f.weightSpace} / {f.nTilings}",
              kvRow "audit digest" f.auditDigest
            ]
          ]
        | _, _ =>
          el .div [kv .id "col3"] [
            el .div [kv .cls "panel"] [
              el .h2 [] [txt "Resources & process health"],
              kvRow "run id" (runHex lifecycle.identityValue.run),
              kvRow "agent epoch" (toString lifecycle.identityValue.agentEpoch),
              kvRow "seed" (toString lifecycle.identityValue.seed),
              kvRow "lifecycle" label.state,
              kvRow "server refused / non-finite" s!"{formatNatCommas observer.refusedCount} / {formatNatCommas observer.nonFiniteCount}"
            ]
          ]
      let insideNodes : List Node :=
        [missionStrip, el .div [kv .id "bottom"] [knowledgeCol, behaviourCol, col3],
         el .div [kv .cls "source-path"] [
           el .h2 [] [txt "Follow a decision into the code"],
           el .p [] [
             txt "Curious about a switch in the skill history? Start with ",
             el .b [] [txt "TemporalControl.lean"],
             txt " in lean/Acorn/Handcrafted. Compare the decision with the option rules in ",
             el .b [] [txt "docs/design.md"], txt "."
           ],
           el .p [] [txt "Acorn’s goal is to build a formally verified agent that keeps learning. To contribute, start with ",
             el .b [] [txt "MISSION.md"], txt " and ", el .b [] [txt "CONTRIBUTING.md"],
             txt " in the Acorn repository."],
           el .a [kv .href "#ribbon"] [txt "Back to skill history ↑"]
         ]]
      el .section [kv .id "research", kv .cls "research-details is-open", kv .ariaLabel "Inside the agent"] (
        el .a [kv .cls "research-toggle", kv .href closeInsideHref, kv .ariaExpanded "true",
          kv .title "Collapse the detailed algorithm panels."] researchLabel :: insideNodes)
  {
    lang := "en"
    head := headNodes
    body := [
      topBar,
      el .main [] [
        noticeNode,
        lifecycleDiagnosticNode,
        selectionNoticeNode,
        welcomeSection,
        el .div [kv .id "main"] [
          stagePanel,
          renderGoalSidebar observer.agreement proj.selectedIsEarlier noReportNote
            (phase == .idle && diagFault && !retryScheduled) pinnedQuery autoRefresh,
          el .div [kv .id "controls", kv .cls "surface"] [transportPanel, ribbonPanel]
        ],
        worldPanels,
        researchDetails
      ],
      el .footer [kv .id "colophon"] [
        el .span [] [txt "Acorn · Continual learning in Lean 4"],
        el .a [kv .href "#top"] [txt "Back to run ↑"]
      ]
    ]
  }

theorem renderViewerPage_no_script (snapshot : BroadcastSnapshot) (query : ViewQuery)
    (token : String) (notice : Option ControlNotice) (nowMonoMs : Nat) :
    ¬ Html.ContainsScriptTag (renderViewerPage snapshot query token notice nowMonoMs).render.toList :=
  Html.Document.render_no_script _

end Acorn.Host.Viewer
