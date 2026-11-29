module

public import Lean.Data.Json
public import AcornVerif.Landings

public section

namespace AcornVerif.ChallengeBoard

open Lean (Json toJson)

private def pullFields : String :=
  "number merged baseRefName mergedAt author { __typename login } mergedBy { login } " ++
  "mergeCommit { oid message }"

def query : String :=
  "query($endCursor: String) { repository(owner: \"rbeauchamp\", name: \"acorn\") { " ++
  "owner { login } defaultBranchRef { name } " ++
  "issues(labels: [\"challenge\"], states: [OPEN, CLOSED], first: 100, after: $endCursor, " ++
  "orderBy: {field: CREATED_AT, direction: ASC}) { totalCount " ++
  "pageInfo { hasNextPage endCursor } " ++
  "nodes { number title state stateReason updatedAt lastEditedAt body author { login } " ++
  "editor { login } labels(first: 100) { totalCount nodes { name } } " ++
  "timelineItems(itemTypes: [CLOSED_EVENT], last: 1) { nodes { ... on ClosedEvent { closer { " ++
  "__typename ... on PullRequest { " ++ pullFields ++ " } " ++
  "... on Commit { oid associatedPullRequests(first: 100) { totalCount " ++
  "nodes { " ++ pullFields ++ " } } } } } } } } } } }"

structure Account where
  kind : String
  login : String
  deriving DecidableEq

structure MergeCommit where
  oid : String
  message : String
  deriving DecidableEq

structure Closer where
  number : Nat
  merged : Bool
  base : String
  mergedAt : Option String
  author : Option Account
  mergedBy : Option String
  commit : Option MergeCommit
  deriving DecidableEq

def Closer.squashes (p : Closer) (oid : String) : Bool :=
  p.merged && p.commit.any (·.oid == oid)

def squashedBy (oid : String) (pulls : List Closer) : Option Closer :=
  match pulls.find? (·.squashes oid) with
  | none => none
  | some p => if pulls.all (fun q => !q.squashes oid || decide (q = p)) then some p else none

theorem squashedBy_iff {oid : String} {pulls : List Closer} {p : Closer} :
    squashedBy oid pulls = some p ↔
      p ∈ pulls ∧ p.squashes oid = true ∧ ∀ q ∈ pulls, q.squashes oid = true → q = p := by
  have squashing {first : Closer} (found : pulls.find? (·.squashes oid) = some first) :
      first ∈ pulls ∧ first.squashes oid = true :=
    ⟨List.mem_of_find?_eq_some found,
      List.find?_some (p := fun q : Closer => q.squashes oid) found⟩
  unfold squashedBy
  constructor
  · intro named
    split at named
    · simp at named
    · rename_i first found
      split at named
      · rename_i only
        simp only [Option.some.injEq] at named
        subst named
        refine ⟨(squashing found).1, (squashing found).2, fun q member squash => ?_⟩
        have checked := List.all_eq_true.mp only q member
        simpa [squash] using checked
      · simp at named
  · rintro ⟨member, squash, only⟩
    cases found : pulls.find? (·.squashes oid) with
    | none => exact absurd squash (by simpa using List.find?_eq_none.mp found p member)
    | some first =>
      have same : first = p := only first (squashing found).1 (squashing found).2
      subst same
      have every : pulls.all (fun q => !q.squashes oid || decide (q = first)) = true :=
        List.all_eq_true.mpr fun q inside => by
          cases held : q.squashes oid with
          | false => simp
          | true => simp [only q inside held]
      simp [every]

structure Challenge where
  number : Nat
  title : String
  isOpen : Bool
  completed : Bool
  updatedAt : String
  lastEditedAt : Option String
  body : String
  author : Option String
  editor : Option String
  labels : List String
  closer : Option Closer
  deriving DecidableEq

structure Page where
  total : Nat
  more : Bool
  owner : String
  branch : String
  challenges : List Challenge
  deriving DecidableEq

structure Snapshot where
  owner : String
  branch : String
  challenges : List Challenge
  deriving DecidableEq

private def text (j : Json) (key : String) : Except String String := do
  (← j.getObjVal? key).getStr?

private def optional {α : Type} (j : Json) (key : String) (read : Json → Except String α) :
    Except String (Option α) := do
  match ← j.getObjVal? key with
  | .null => return none
  | value => return some (← read value)

private def login (j : Json) : Except String String := text j "login"

private def account (j : Json) : Except String Account :=
  return { kind := ← text j "__typename", login := ← login j }

private def mergeCommit (j : Json) : Except String MergeCommit :=
  return { oid := ← text j "oid", message := ← text j "message" }

private def pullRequest (value : Json) : Except String Closer :=
  return {
    number := ← (← value.getObjVal? "number").getNat?
    merged := ← (← value.getObjVal? "merged").getBool?
    base := ← text value "baseRefName"
    mergedAt := ← optional value "mergedAt" Json.getStr?
    author := ← optional value "author" account
    mergedBy := ← optional value "mergedBy" login
    commit := ← optional value "mergeCommit" mergeCommit }

private def closer (number : Nat) (j : Json) : Except String (Option Closer) := do
  match ← optional j "closer" pure with
  | none => return none
  | some value =>
    let kind ← text value "__typename"
    if kind == "PullRequest" then return some (← pullRequest value)
    else if kind == "Commit" then
      let associated ← value.getObjVal? "associatedPullRequests"
      let nodes ← (← associated.getObjVal? "nodes").getArr?
      unless (← (← associated.getObjVal? "totalCount").getNat?) == nodes.size do
        throw s!"issue {number}: the pull requests of its closing commit did not fit one read"
      return squashedBy (← text value "oid") (← nodes.toList.mapM pullRequest)
    else return none

private def challenge (j : Json) : Except String Challenge := do
  let labels ← j.getObjVal? "labels"
  let labelNodes ← (← labels.getObjVal? "nodes").getArr?
  let number ← (← j.getObjVal? "number").getNat?
  unless (← (← labels.getObjVal? "totalCount").getNat?) == labelNodes.size do
    throw s!"issue {number}: its labels did not fit one read"
  let closings ← (← (← j.getObjVal? "timelineItems").getObjVal? "nodes").getArr?
  let closing ← match closings.toList with
    | [] => pure none
    | [event] => closer number event
    | _ => throw s!"issue {number}: more than the one closing event asked for"
  return {
    number
    title := ← text j "title"
    isOpen := (← text j "state") == "OPEN"
    completed := (← optional j "stateReason" Json.getStr?) == some "COMPLETED"
    updatedAt := ← text j "updatedAt"
    lastEditedAt := ← optional j "lastEditedAt" Json.getStr?
    body := ← text j "body"
    author := ← optional j "author" login
    editor := ← optional j "editor" login
    labels := ← labelNodes.toList.mapM (fun node => text node "name")
    closer := closing }

private def page (j : Json) : Except String Page := do
  if let .ok errors := j.getObjVal? "errors" then
    throw s!"GitHub reported errors: {errors.compress}"
  let repository ← (← j.getObjVal? "data").getObjVal? "repository"
  let issues ← repository.getObjVal? "issues"
  let nodes ← (← issues.getObjVal? "nodes").getArr?
  return {
    total := ← (← issues.getObjVal? "totalCount").getNat?
    more := ← (← (← issues.getObjVal? "pageInfo").getObjVal? "hasNextPage").getBool?
    owner := ← login (← repository.getObjVal? "owner")
    branch := ← text (← repository.getObjVal? "defaultBranchRef") "name"
    challenges := ← nodes.toList.mapM challenge }

@[expose] def Complete (pages : List Page) (total : Nat) (owner branch : String) : Prop :=
  0 < total ∧
  (∀ p ∈ pages, p.total = total ∧ p.owner = owner ∧ p.branch = branch) ∧
  pages.map (·.more) = List.replicate (pages.length - 1) true ++ [false] ∧
  ((pages.flatMap (·.challenges)).map (·.number)).Nodup ∧
  (pages.flatMap (·.challenges)).length = total

instance (pages : List Page) (total : Nat) (owner branch : String) :
    Decidable (Complete pages total owner branch) := by
  unfold Complete; exact inferInstance

def assemble (pages : List Page) : Except String Snapshot :=
  match pages with
  | [] => .error "GitHub returned no pages"
  | first :: rest =>
    if Complete (first :: rest) first.total first.owner first.branch then
      .ok { owner := first.owner, branch := first.branch
            challenges := (first :: rest).flatMap (·.challenges) }
    else .error "the read of GitHub's pages is partial or inconsistent"

theorem assemble_complete {pages : List Page} {s : Snapshot} (read : assemble pages = .ok s) :
    ∃ total, Complete pages total s.owner s.branch ∧
      s.challenges = pages.flatMap (·.challenges) := by
  unfold assemble at read
  split at read
  · simp at read
  · rename_i first rest
    split at read
    · rename_i complete
      simp only [Except.ok.injEq] at read
      subst read
      exact ⟨first.total, complete, rfl⟩
    · simp at read

def agree (first second : List Page) : Except String Snapshot := do
  let a ← assemble first
  let b ← assemble second
  if a = b then return a else throw "GitHub's challenges changed between the two reads; read again"

theorem agree_both {first second : List Page} {s : Snapshot} (read : agree first second = .ok s) :
    assemble first = .ok s ∧ assemble second = .ok s := by
  unfold agree at read
  cases a : assemble first with
  | error e => simp [a, bind, Except.bind] at read
  | ok x =>
    cases b : assemble second with
    | error e => simp [a, b, bind, Except.bind] at read
    | ok y =>
      simp only [a, b, bind, Except.bind] at read
      split at read
      · rename_i same
        simp only [pure, Except.pure, Except.ok.injEq] at read
        subst read
        subst same
        exact ⟨rfl, rfl⟩
      · simp [throw, throwThe, MonadExcept.throw] at read

def kindLabels : List String :=
  ["challenge:discovery", "challenge:target"]

def subjectLabels : List String :=
  ["subject:proof", "subject:contract", "subject:world", "subject:prior-art"]

def Challenge.kinds (c : Challenge) : List String := kindLabels.filter c.labels.contains

def Challenge.subjects (c : Challenge) : List String := subjectLabels.filter c.labels.contains

def isContractHeading (line : String) : Bool :=
  let trimmed := line.trimAscii.toString
  trimmed == "## Challenge contract" || trimmed == "## Mission contract"

def contractOf (body : String) : Option String :=
  let lines := (body.splitOn "\n").map fun line => (line.dropEndWhile (· == '\r')).toString
  match lines.dropWhile (fun line => !isContractHeading line) with
  | [] => none
  | _ :: rest =>
    let contract := "\n".intercalate (rest.takeWhile (fun line => !line.startsWith "## "))
    let trimmed := contract.trimAscii.toString
    if trimmed.isEmpty then none else some trimmed

inductive ContractState
  | frozen
  | proposed
  | edited
  deriving DecidableEq

def Challenge.issueState (c : Challenge) (owner : String) : ContractState :=
  if c.kinds.length != 1 || (contractOf c.body).isNone then .proposed
  else match c.editor with
    | some editor => if editor = owner then .frozen else .edited
    | none => .frozen

theorem Challenge.issueState_uniqueKind {c : Challenge} {owner : String}
    (accepted : c.issueState owner ≠ .proposed) : c.kinds.length = 1 := by
  unfold Challenge.issueState at accepted
  split at accepted
  · exact absurd rfl accepted
  · rename_i ok
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, Decidable.not_not] at ok
    exact ok.1

structure TargetRow where
  challenge : Nat
  name : Lean.Name
  provedBy : Option Lean.Name

def targetRowsOf (record : List Targets.Landing) : List TargetRow :=
  Targets.registry.map fun target => {
    challenge := target.mission, name := target.name
    provedBy := (record.find? (·.target == target.name)).map (·.provedBy) }

theorem targetRowsOf_proved {record : List Targets.Landing} {row : TargetRow} {proof : Lean.Name}
    (member : row ∈ targetRowsOf record) (proved : row.provedBy = some proof) :
    (∃ landing ∈ record, landing.target = row.name ∧ landing.provedBy = proof) ∧
      ∃ target ∈ Targets.registry,
        target.mission = row.challenge ∧ target.name = row.name ∧ target.statement := by
  simp only [targetRowsOf, List.mem_map] at member
  obtain ⟨target, registered, rfl⟩ := member
  simp only [Option.map_eq_some_iff] at proved
  obtain ⟨landing, found, rfl⟩ := proved
  have named : landing.target = target.name :=
    eq_of_beq (List.find?_some (p := fun entry : Targets.Landing => entry.target == target.name)
      found)
  have holds : Targets.statementOf target.name := named ▸ landing.proof
  exact ⟨⟨landing, List.mem_of_find?_eq_some found, named, rfl⟩, target, registered, rfl, rfl,
    (Targets.statementOf_name target registered).mp holds⟩

theorem targetRowsOf_shown {record : List Targets.Landing} {landing : Targets.Landing}
    (member : landing ∈ record) :
    ∃ row ∈ targetRowsOf record, row.name = landing.target ∧ row.provedBy.isSome = true := by
  obtain ⟨target, registered, named, _⟩ := landing.proves
  refine ⟨_, List.mem_map.mpr ⟨target, registered, rfl⟩, named, ?_⟩
  simp only [Option.isSome_map, List.find?_isSome]
  exact ⟨landing, member, by simp [named]⟩

def Challenge.contractState (c : Challenge) (owner : String) : ContractState :=
  if Targets.registry.any (·.mission == c.number) then .frozen else c.issueState owner

theorem Challenge.contractState_targets {c : Challenge} {owner : String}
    (held : ∃ target ∈ Targets.registry, target.mission = c.number) :
    c.contractState owner = .frozen := by
  obtain ⟨target, member, same⟩ := held
  have found : Targets.registry.any (·.mission == c.number) = true :=
    List.any_eq_true.mpr ⟨target, member, by simp [same]⟩
  simp only [Challenge.contractState, found, ite_true]

theorem Challenge.contractState_issue {c : Challenge} {owner : String}
    (none : ∀ target ∈ Targets.registry, target.mission ≠ c.number) :
    c.contractState owner = c.issueState owner := by
  have absent : Targets.registry.any (·.mission == c.number) = false := by
    simp only [List.any_eq_false, beq_iff_eq]
    exact none
  simp only [Challenge.contractState, absent, Bool.false_eq_true, ite_false]

def agentChar (c : Char) : Bool :=
  c.isAlphanum || [' ', '.', '_', '+', '-', '(', ')', '/'].contains c

def admitName (name : String) : Option String :=
  if !name.isEmpty && name.length ≤ 64 && name.toList.all agentChar then some name else none

def bareLine (line : String) : String :=
  let trimmed := line.trimAscii.toString
  if trimmed.startsWith "- " then (trimmed.drop 2).toString else trimmed

def agentName (line : String) : Option String :=
  if (bareLine line).startsWith "Agent: " then admitName ((bareLine line).drop 7).toString else none

theorem agentName_closed {line name : String} (named : agentName line = some name) :
    ∀ c ∈ name.toList, agentChar c = true := by
  unfold agentName at named
  split at named
  · unfold admitName at named
    split at named
    · rename_i admitted
      simp only [Option.some.injEq] at named
      subst named
      simp only [Bool.and_eq_true, List.all_eq_true] at admitted
      exact admitted.2
    · simp at named
  · simp at named

def gateLine : String := "gate: every merge check passed"

structure Landed where
  challenge : Nat
  title : String
  pullRequest : Nat
  account : Option Account
  agents : List String
  mergedAt : Option String
  commit : String

inductive Withheld
  | notCompleted
  | noMerge
  | otherBranch
  | otherMerger
  | noGateResult

def Accepted (c : Challenge) (owner branch : String) : Prop :=
  c.completed = true ∧ ∃ cl, c.closer = some cl ∧ cl.merged = true ∧ cl.base = branch ∧
    cl.mergedBy = some owner ∧ ∃ commit, cl.commit = some commit ∧ commit.message.contains gateLine

def Challenge.landing (c : Challenge) (owner branch : String) : Except Withheld Landed :=
  if !c.completed then .error .notCompleted else
  match c.closer with
  | none => .error .noMerge
  | some cl =>
    if !cl.merged then .error .noMerge
    else if cl.base != branch then .error .otherBranch
    else if cl.mergedBy != some owner then .error .otherMerger
    else match cl.commit with
      | none => .error .noGateResult
      | some commit =>
        if !commit.message.contains gateLine then .error .noGateResult
        else .ok {
          challenge := c.number, title := c.title, pullRequest := cl.number, account := cl.author
          agents := ((commit.message.splitOn "\n").filterMap agentName).eraseDups
          mergedAt := cl.mergedAt, commit := commit.oid }

theorem Challenge.landing_accepted {c : Challenge} {owner branch : String} {l : Landed}
    (landed : c.landing owner branch = .ok l) :
    Accepted c owner branch ∧ l.challenge = c.number := by
  unfold Challenge.landing at landed
  split at landed
  · simp at landed
  · rename_i completed
    split at landed
    · simp at landed
    · rename_i cl closing
      split at landed
      · simp at landed
      · rename_i merged
        split at landed
        · simp at landed
        · rename_i base
          split at landed
          · simp at landed
          · rename_i mergedBy
            split at landed
            · simp at landed
            · rename_i commit found
              split at landed
              · simp at landed
              · rename_i contains
                simp only [Except.ok.injEq] at landed
                subst landed
                simp only [Bool.not_eq_true', Bool.not_eq_false] at completed merged contains
                simp only [bne_iff_ne, ne_eq, Decidable.not_not] at base mergedBy
                exact ⟨⟨completed, cl, closing, merged, base, mergedBy, commit, found, contains⟩,
                  rfl⟩

theorem Challenge.landing_complete {c : Challenge} {owner branch : String}
    (accepted : Accepted c owner branch) :
    ∃ l, c.landing owner branch = .ok l ∧ l.challenge = c.number := by
  obtain ⟨completed, cl, closing, merged, base, mergedBy, commit, found, contains⟩ := accepted
  subst base
  simp [Challenge.landing, completed, closing, merged, mergedBy, found, contains]

def landedOf (s : Snapshot) : List Landed :=
  (s.challenges.filter (!·.isOpen)).filterMap fun c =>
    match c.landing s.owner s.branch with
    | .ok l => some l
    | .error _ => none

theorem landedOf_accepted {s : Snapshot} {l : Landed} (landed : l ∈ landedOf s) :
    ∃ c ∈ s.challenges, c.number = l.challenge ∧ Accepted c s.owner s.branch := by
  simp only [landedOf, List.mem_filterMap, List.mem_filter] at landed
  obtain ⟨c, ⟨member, _⟩, record⟩ := landed
  split at record
  · rename_i r result
    simp only [Option.some.injEq] at record
    subst record
    obtain ⟨accepted, same⟩ := Challenge.landing_accepted result
    exact ⟨c, member, same.symm, accepted⟩
  · simp at record

theorem landedOf_complete {s : Snapshot} {c : Challenge} (member : c ∈ s.challenges)
    (closed : c.isOpen = false) (accepted : Accepted c s.owner s.branch) :
    ∃ l ∈ landedOf s, l.challenge = c.number := by
  obtain ⟨l, landed, number⟩ := Challenge.landing_complete accepted
  refine ⟨l, ?_, number⟩
  simp only [landedOf, List.mem_filterMap, List.mem_filter]
  exact ⟨c, ⟨member, by simp [closed]⟩, by simp [landed]⟩

structure Credit (α : Type) where
  holder : α
  challenges : List Nat

def credits {α : Type} [DecidableEq α] (names : Landed → List α) (landed : List Landed) :
    List (Credit α) :=
  let rows := ((landed.flatMap names).eraseDups).map fun holder =>
    ({ holder
       challenges := (landed.filter (fun l => decide (holder ∈ names l))).map (·.challenge) } :
      Credit α)
  rows.mergeSort fun a b => decide (b.challenges.length ≤ a.challenges.length)

theorem credited_landed {α : Type} [DecidableEq α] {names : Landed → List α}
    {landed : List Landed} {c : Credit α} {challenge : Nat} (row : c ∈ credits names landed)
    (counted : challenge ∈ c.challenges) :
    ∃ l ∈ landed, l.challenge = challenge ∧ c.holder ∈ names l := by
  simp only [credits, List.mem_mergeSort, List.mem_map] at row
  obtain ⟨holder, _, same⟩ := row
  subst same
  simp only [List.mem_map, List.mem_filter, decide_eq_true_eq] at counted
  obtain ⟨l, ⟨member, name⟩, number⟩ := counted
  exact ⟨l, member, number, name⟩

theorem landed_credited {α : Type} [DecidableEq α] {names : Landed → List α}
    {landed : List Landed} {l : Landed} {holder : α} (member : l ∈ landed)
    (name : holder ∈ names l) :
    ∃ c ∈ credits names landed, c.holder = holder ∧ l.challenge ∈ c.challenges := by
  refine ⟨{ holder
            challenges := (landed.filter (fun l => decide (holder ∈ names l))).map (·.challenge) },
    ?_, rfl, ?_⟩
  · simp only [credits, List.mem_mergeSort, List.mem_map]
    refine ⟨holder, ?_, rfl⟩
    rw [List.mem_eraseDups]
    exact List.mem_flatMap.mpr ⟨l, member, name⟩
  · simp only [List.mem_map, List.mem_filter, decide_eq_true_eq]
    exact ⟨l, ⟨member, name⟩, rfl⟩

theorem credited_accepted {α : Type} [DecidableEq α] {names : Landed → List α} {s : Snapshot}
    {c : Credit α} {challenge : Nat} (row : c ∈ credits names (landedOf s))
    (counted : challenge ∈ c.challenges) :
    ∃ ch ∈ s.challenges, ch.number = challenge ∧ Accepted ch s.owner s.branch := by
  obtain ⟨l, member, same, _⟩ := credited_landed row counted
  obtain ⟨ch, found, number, accepted⟩ := landedOf_accepted member
  exact ⟨ch, found, number.trans same, accepted⟩

theorem accepted_credited {α : Type} [DecidableEq α] {names : Landed → List α} {s : Snapshot}
    {ch : Challenge} (member : ch ∈ s.challenges) (closed : ch.isOpen = false)
    (accepted : Accepted ch s.owner s.branch) :
    ∃ l ∈ landedOf s, l.challenge = ch.number ∧ ∀ holder ∈ names l,
      ∃ c ∈ credits names (landedOf s), c.holder = holder ∧ ch.number ∈ c.challenges := by
  obtain ⟨l, landed, number⟩ := landedOf_complete member closed accepted
  refine ⟨l, landed, number, fun holder name => ?_⟩
  rw [← number]
  exact landed_credited landed name

def inert (c : Char) : Bool :=
  c.isAlphanum || [' ', '.', ',', ':', '(', ')', '\'', '"', '-', '?', '/', '=', '+', '%'].contains c

def escape (s : String) : String :=
  String.ofList <| s.toList.flatMap fun c =>
    if inert c then [c] else '&' :: '#' :: (Nat.toDigits 10 c.toNat ++ [';'])

def escaped (c : Char) : Bool := inert c || c == '&' || c == '#' || c == ';' || c.isDigit

theorem escape_chars (s : String) : ∀ c ∈ (escape s).toList, escaped c = true := by
  intro c member
  simp only [escape, String.toList_ofList, List.mem_flatMap] at member
  obtain ⟨d, _, output⟩ := member
  split at output
  · rename_i kept
    simp only [List.mem_singleton] at output
    subst output
    simp [escaped, kept]
  · simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at output
    rcases output with rfl | rfl | digit | rfl
    · decide
    · decide
    · simp [escaped, Nat.isDigit_of_mem_toDigits (by decide) (by decide) digit]
    · decide

def active : List Char := ['`', '|', '[', ']', '<', '>', '*', '_', '~', '\\', '!', '\n', '\r']

theorem escape_inert (s : String) : ∀ c ∈ (escape s).toList, c ∉ active := by
  intro c member known
  have allowed := escape_chars s c member
  simp only [active, List.mem_cons, List.not_mem_nil, or_false] at known
  rcases known with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact absurd allowed (by decide)

private def repository : String := "https://github.com/rbeauchamp/acorn"

private def issueUrl (n : Nat) : String := s!"{repository}/issues/{n}"

private def pullUrl (n : Nat) : String := s!"{repository}/pull/{n}"

private def stateName : ContractState → String
  | .frozen => "frozen"
  | .proposed => "proposed"
  | .edited => "edited"

private def withheldName : Withheld → String
  | .notCompleted => "closed without being completed"
  | .noMerge => "no merged pull request closed it"
  | .otherBranch => "the pull request merged into another branch"
  | .otherMerger => "someone other than the owner merged the pull request"
  | .noGateResult => "the squash commit holds no passing gate result"

private def accountNames (l : Landed) : List (Option Account) := [l.account]

private def openOf (s : Snapshot) : List Challenge := s.challenges.filter (·.isOpen)

private def withheldOf (s : Snapshot) : List (Challenge × Withheld) :=
  (s.challenges.filter (!·.isOpen)).filterMap fun c =>
    match c.landing s.owner s.branch with
    | .ok _ => none
    | .error reason => some (c, reason)

private def optionJson (value : Option String) : Json :=
  match value with
  | some text => .str text
  | none => .null

private def challengesJson (challenges : List Nat) : Json := toJson challenges.toArray

private def accountJson (value : Option Account) : Json :=
  match value with
  | some a => Json.mkObj [("kind", .str a.kind), ("login", .str a.login)]
  | none => .null

def targetFile (name : Lean.Name) : String :=
  "lean/" ++ (name.getPrefix.toString (escape := false)).replace "." "/" ++ ".lean"

private def nameJson (value : Option Lean.Name) : Json :=
  optionJson (value.map (·.toString))

def boardJson (stamp : String) (record : List Targets.Landing) (s : Snapshot) : Json :=
  let landed := landedOf s
  Json.mkObj [
    ("authority", .str s!"GitHub ({repository}) is the record. This is a copy derived at \
      derived_at; it may lag GitHub and never overrides it."),
    ("derived_at", .str stamp),
    ("regenerate", .str s!"{repository}/blob/main/docs/challenges.md#regenerating-the-board"),
    ("untrusted_fields", toJson #["title", "contract"]),
    ("open", toJson <| (openOf s).toArray.map fun c => Json.mkObj [
      ("number", toJson c.number), ("title", .str c.title), ("url", .str (issueUrl c.number)),
      ("kinds", toJson c.kinds.toArray),
      ("subjects", toJson c.subjects.toArray),
      ("contract_state", .str (stateName (c.contractState s.owner))),
      ("issue_state", .str (stateName (c.issueState s.owner))),
      ("contract", optionJson (contractOf c.body)), ("filed_by", optionJson c.author),
      ("last_edited_by", optionJson c.editor), ("last_edited_at", optionJson c.lastEditedAt)]),
    ("targets", toJson <| (targetRowsOf record).toArray.map fun row => Json.mkObj [
      ("challenge", toJson row.challenge), ("name", .str row.name.toString),
      ("file", .str (targetFile row.name)), ("proved_by", nameJson row.provedBy)]),
    ("landed", toJson <| landed.toArray.map fun l => Json.mkObj [
      ("challenge", toJson l.challenge), ("title", .str l.title),
      ("url", .str (issueUrl l.challenge)),
      ("pull_request", .str (pullUrl l.pullRequest)), ("account", accountJson l.account),
      ("agents", toJson l.agents.toArray), ("merged_at", optionJson l.mergedAt),
      ("commit", .str l.commit)]),
    ("closed_without_landing", toJson <| (withheldOf s).toArray.map fun (c, reason) => Json.mkObj [
      ("challenge", toJson c.number), ("title", .str c.title), ("url", .str (issueUrl c.number)),
      ("reason", .str (withheldName reason))]),
    ("credit", Json.mkObj [
      ("accounts", toJson <| (credits accountNames landed).toArray.map fun c => Json.mkObj [
        ("account", accountJson c.holder), ("challenges", challengesJson c.challenges)]),
      ("agents", toJson <| (credits (·.agents) landed).toArray.map fun c => Json.mkObj [
        ("agent", .str c.holder), ("challenges", challengesJson c.challenges)])])]

private def count (n : Nat) (one many : String) : String :=
  if n = 1 then s!"1 {one}" else s!"{n} {many}"

private def issueLink (n : Nat) : String := s!"[#{n}]({issueUrl n})"

private def pullLink (n : Nat) : String := s!"[#{n}]({pullUrl n})"

private def loginChar (c : Char) : Bool := c.isAlphanum || c == '-'

private def accountText (owner : String) (value : Option Account) : String :=
  match value with
  | none => "a deleted account"
  | some a =>
    let name := if a.kind == "User" && a.login.toList.all loginChar then
        s!"[{a.login}](https://github.com/{a.login})"
      else s!"{escape a.login} ({escape a.kind})"
    if a.login == owner then s!"{name} (owner)" else name

private def stripLabelPrefix (pfx s : String) : String :=
  if s.startsWith pfx then (s.drop pfx.length).toString else s

private def kindText (c : Challenge) : String :=
  match c.kinds.map (stripLabelPrefix "challenge:") with
  | [] => "not yet given"
  | kinds => ", ".intercalate (kinds.map escape)

private def subjectText (c : Challenge) : String :=
  match c.subjects.map (stripLabelPrefix "subject:") with
  | [] => "none"
  | subjects => ", ".intercalate (subjects.map escape)

private def rows (lines : List String) : String := "\n".intercalate lines

private def stateText (c : Challenge) (owner : String) : String :=
  let state := c.contractState owner
  let issue := c.issueState owner
  if state = issue then stateName state else s!"{stateName state} (issue {stateName issue})"

private def openSection (s : Snapshot) : String :=
  match openOf s with
  | [] => "No challenge is open at this time."
  | challenges =>
    let table := challenges.map fun c =>
      s!"| {issueLink c.number} | {escape c.title} | {kindText c} | \
        {subjectText c} | {stateText c s.owner} |"
    rows ([s!"{count challenges.length "challenge is" "challenges are"} open.", "",
      "| Challenge | What it asks | Kind | Subject | Contract |",
      "|---|---|---|---|---|"] ++ table ++ ["",
      "A *frozen* contract is accepted and may not be weakened. A *proposed* one has not been \
      accepted yet (including an issue without exactly one kind label, *discovery* or *target*, or \
      without a contract section), so do not start on it. An *edited* one was last changed by \
      someone other than the owner, so its text may not be what was accepted; do not rely on it \
      until the owner has edited it again. Either kind of challenge may have \
      [registered targets](#registered-targets), and a target challenge need not have one; a \
      challenge with registered targets is frozen whatever its issue says, because its statements \
      are in the repository, where only the owner merges a change to them. Where its issue alone \
      would read otherwise the table adds that in brackets: what such a challenge keeps in its \
      issue, such as the files a pull request may change, is only as reliable as the issue."])

private def pathChar (c : Char) : Bool := c.isAlphanum || c == '_' || c == '/' || c == '.'

private def fileText (name : Lean.Name) : String :=
  let file := targetFile name
  if file.toList.all pathChar then s!"[{escape file}](../{file})" else escape file

private def targetSection (record : List Targets.Landing) : String :=
  match targetRowsOf record with
  | [] => "No target is registered."
  | targets =>
    let table := targets.map fun row =>
      s!"| {issueLink row.challenge} | {escape row.name.toString} | {fileText row.name} | \
        {(row.provedBy.map fun proof => escape proof.toString).getD "not yet"} |"
    rows ([s!"{count targets.length "target is" "targets are"} registered.", "",
      "| Challenge | Registered target | File | Proved by |", "|---|---|---|---|"] ++ table)

private def landedSection (s : Snapshot) : String :=
  match landedOf s with
  | [] => "No challenge has landed yet."
  | landed =>
    let table := landed.map fun l =>
      s!"| {issueLink l.challenge} | {escape l.title} | {pullLink l.pullRequest} | \
        {accountText s.owner l.account} | {", ".intercalate (l.agents.map escape)} | \
        {escape ((l.mergedAt.getD "").take 10).toString} |"
    rows (["| Challenge | What it asked | Pull request | Account | Agent | Merged |",
      "|---|---|---|---|---|---|"] ++ table)

private def withheldSection (s : Snapshot) : String :=
  match withheldOf s with
  | [] => ""
  | withheld =>
    let lines := withheld.map fun (c, reason) =>
      s!"- {issueLink c.number} {escape c.title}: {withheldName reason}."
    rows (["", "", "Closed without a landed result, so these earn no credit:", ""] ++ lines)

private def challengeList (challenges : List Nat) : String :=
  ", ".intercalate (challenges.map issueLink)

private def creditSection (s : Snapshot) : String :=
  let landed := landedOf s
  match credits accountNames landed with
  | [] => "Nobody holds credit yet, because no challenge has landed."
  | accounts =>
    let accountRows := accounts.map fun c =>
      s!"| {accountText s.owner c.holder} | {c.challenges.length} | {challengeList c.challenges} |"
    let agentRows := (credits (·.agents) landed).map fun c =>
      s!"| {escape c.holder} | {c.challenges.length} | {challengeList c.challenges} |"
    let agentTable := if agentRows.isEmpty then
        ["", "No landed pull request has named an agent yet."]
      else ["", "| Agent | Landed challenges | Which |", "|---|---|---|"] ++ agentRows
    rows (["| Account | Landed challenges | Which |", "|---|---|---|"] ++ accountRows ++ agentTable)

def boardMarkdown (stamp : String) (record : List Targets.Landing) (s : Snapshot) : String :=
  rows [
    "# Challenge board", "",
    s!"This page is a copy of what GitHub records about Acorn's [challenges](roadmap.md#glossary), \
      derived at {stamp}. GitHub is the record: this copy may lag it and never overrides it. For \
      the current state, see the \
      [open challenges on GitHub]({repository}/issues?q=is%3Aopen+label%3Achallenge). \
      [Regenerating the board](challenges.md#regenerating-the-board) says how this page is made. \
      New to challenges? [Start here](challenges.md).", "",
    "## Open challenges", "", openSection s, "",
    "## Registered targets", "",
    "A [*registered target*](roadmap.md#glossary) is a statement that a challenge is to prove, \
    held in the repository as a Lean definition. Both [discovery challenges](roadmap.md#glossary) \
    and [target challenges](roadmap.md#glossary) can have registered targets, and a target \
    challenge can have none. Every build has Lean read each registered target against the current \
    code, so it cannot stop making sense unnoticed, and only the owner merges a change to it. A \
    challenge with registered targets establishes those statements by proving each of them, and a \
    registered target is marked as proved once the repository records the theorem that proves it. \
    [Challenges](challenges.md#step-3-read-the-contract) says how to find one and \
    [how to prove it](challenges.md#step-5-do-the-work).", "",
    targetSection record, "",
    "## Landed challenges", "",
    "A challenge has landed when the pull request that closed it was merged into the default \
    branch by the repository's owner, with the passing result of the proof gate in its commit \
    message. Landing a challenge of either kind is not by that fact a \
    [discovery](roadmap.md#glossary) \
    ([prior art and discovery](prior-art-review.md#prior-art-and-discovery)).",
    "", landedSection s ++ withheldSection s, "",
    "## Credit", "",
    "Credit counts landed challenges and nothing else: not claims, comments, opened pull \
    requests, runs or scores. The account is the GitHub account that opened the pull request; the \
    agent is what the merged commit's message names. Credit grants no repository privilege.", "",
    creditSection s, ""]

private def stampShape : List Char := "0000-00-00T00:00:00Z".toList

def validStamp (stamp : String) : Bool :=
  stamp.length == stampShape.length &&
    (stamp.toList.zip stampShape).all fun (c, shape) =>
      if shape == '0' then c.isDigit else c == shape

private def readPages (path : String) : IO (List Page) := do
  let parsed ← IO.ofExcept (Json.parse (← IO.FS.readFile path))
  IO.ofExcept ((← IO.ofExcept parsed.getArr?).toList.mapM page)

private def publish (path content : String) : IO Unit := do
  let staged := path ++ ".tmp"
  IO.FS.writeFile staged content
  IO.FS.rename staged path

def render (stamp first second base : String) : IO Unit := do
  unless validStamp stamp do
    throw (IO.userError s!"not a UTC time of the form {String.ofList stampShape}: {stamp}")
  unless first != second do throw (IO.userError "the two reads must be two separate files")
  let snapshot ← IO.ofExcept (agree (← readPages first) (← readPages second))
  publish (base ++ ".json") ((boardJson stamp landings snapshot).pretty ++ "\n")
  publish (base ++ ".md") (boardMarkdown stamp landings snapshot)

def run (args : List String) : IO UInt32 := do
  match args with
  | ["query"] =>
    IO.println query
    return 0
  | ["render", stamp, first, second, base] =>
    render stamp first second base
    return 0
  | _ =>
    IO.eprintln "usage: query | render <time> <first read> <second read> <path without extension>"
    return 2

end AcornVerif.ChallengeBoard
