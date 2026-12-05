module

public import Lean.Data.Json
public import AcornVerif.Landings
public import AcornVerif.ChallengeFindings

public section

namespace AcornVerif.ChallengeBoard

open Lean (Json toJson)
open AcornVerif.ChallengeFindings

private def pullFields : String :=
  "number merged baseRefName mergedAt author { __typename login } mergedBy { login } " ++
  "mergeCommit { oid message }"

def findingPullNumbers (findings : List Finding) : List Nat :=
  (findings.map (·.pullRequest)).eraseDups

private def findingPullAliases (findings : List Finding) : String :=
  String.join ((findingPullNumbers findings).map fun n =>
    s!"pr_{n}: pullRequest(number: {n}) \{ {pullFields} } ")

def queryOf (findings : List Finding) : String :=
  "query($endCursor: String) { repository(owner: \"rbeauchamp\", name: \"acorn\") { " ++
  "owner { login } defaultBranchRef { name } " ++
  findingPullAliases findings ++
  "issues(labels: [\"challenge\"], states: [OPEN, CLOSED], first: 100, after: $endCursor, " ++
  "orderBy: {field: CREATED_AT, direction: ASC}) { totalCount " ++
  "pageInfo { hasNextPage endCursor } " ++
  "nodes { number title state stateReason updatedAt lastEditedAt body author { login } " ++
  "editor { login } labels(first: 100) { totalCount nodes { name } } " ++
  "timelineItems(itemTypes: [CLOSED_EVENT], last: 1) { nodes { ... on ClosedEvent { closer { " ++
  "__typename ... on PullRequest { " ++ pullFields ++ " } " ++
  "... on Commit { oid associatedPullRequests(first: 100) { totalCount " ++
  "nodes { " ++ pullFields ++ " } } } } } } } } } } }"

def query : String := queryOf ChallengeFindings.findings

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
  pulls : List Closer := []
  deriving DecidableEq

structure Snapshot where
  owner : String
  branch : String
  challenges : List Challenge
  pulls : List Closer := []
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

private def readFindingPulls (findings : List Finding) (repository : Json) :
    Except String (List Closer) := do
  let mut pulls : List Closer := []
  for prNum in findingPullNumbers findings do
    if let some pr ← optional repository s!"pr_{prNum}" pullRequest then
      unless pr.number == prNum do
        throw s!"pull request alias pr_{prNum} returned pull request #{pr.number}"
      pulls := pulls ++ [pr]
  return pulls

private def page (findings : List Finding) (j : Json) : Except String Page := do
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
    challenges := ← nodes.toList.mapM challenge
    pulls := ← readFindingPulls findings repository }

@[expose] def Complete (pages : List Page) (total : Nat) (owner branch : String)
    (pulls : List Closer) : Prop :=
  0 < total ∧
  (∀ p ∈ pages, p.total = total ∧ p.owner = owner ∧ p.branch = branch ∧ p.pulls = pulls) ∧
  pages.map (·.more) = List.replicate (pages.length - 1) true ++ [false] ∧
  ((pages.flatMap (·.challenges)).map (·.number)).Nodup ∧
  (pages.flatMap (·.challenges)).length = total ∧
  (pulls.map (·.number)).Nodup

instance (pages : List Page) (total : Nat) (owner branch : String) (pulls : List Closer) :
    Decidable (Complete pages total owner branch pulls) := by
  unfold Complete; exact inferInstance

def assemble (pages : List Page) : Except String Snapshot :=
  match pages with
  | [] => .error "GitHub returned no pages"
  | first :: rest =>
    if Complete (first :: rest) first.total first.owner first.branch first.pulls then
      .ok { owner := first.owner, branch := first.branch
            challenges := (first :: rest).flatMap (·.challenges)
            pulls := first.pulls }
    else .error "the read of GitHub's pages is partial or inconsistent"

theorem assemble_complete {pages : List Page} {s : Snapshot} (read : assemble pages = .ok s) :
    ∃ total, Complete pages total s.owner s.branch s.pulls ∧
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

inductive ChallengeKind
  | discovery
  | target
  | distill
  | synthesize
  deriving DecidableEq, Repr

def ChallengeKind.all : List ChallengeKind :=
  [.discovery, .target, .distill, .synthesize]

def ChallengeKind.label : ChallengeKind → String
  | .discovery => "challenge:discovery"
  | .target => "challenge:target"
  | .distill => "challenge:distill"
  | .synthesize => "challenge:synthesize"

def ChallengeKind.ofLabel? (s : String) : Option ChallengeKind :=
  ChallengeKind.all.find? (fun k => k.label == s)

theorem ChallengeKind.mem_all (k : ChallengeKind) : k ∈ ChallengeKind.all := by
  cases k <;> decide

theorem ChallengeKind.all_nodup : ChallengeKind.all.Nodup := by
  decide

theorem ChallengeKind.ofLabel?_label (k : ChallengeKind) :
    ChallengeKind.ofLabel? k.label = some k := by
  cases k <;> decide

theorem ChallengeKind.label_ofLabel? {s : String} {k : ChallengeKind}
    (parsed : ChallengeKind.ofLabel? s = some k) : s = k.label :=
  (eq_of_beq (List.find?_some (p := fun k : ChallengeKind => k.label == s) parsed)).symm

theorem ChallengeKind.ofLabel?_eq_some_iff {s : String} {k : ChallengeKind} :
    ChallengeKind.ofLabel? s = some k ↔ s = k.label := by
  constructor
  · exact ChallengeKind.label_ofLabel?
  · rintro rfl
    exact ChallengeKind.ofLabel?_label k

theorem ChallengeKind.label_injective {k₁ k₂ : ChallengeKind} (same : k₁.label = k₂.label) :
    k₁ = k₂ := by
  have h1 := ChallengeKind.ofLabel?_label k₁
  have h2 := ChallengeKind.ofLabel?_label k₂
  rw [same] at h1
  exact Option.some.inj (h1.symm.trans h2)

def kindLabels : List String :=
  ChallengeKind.all.map ChallengeKind.label

theorem kindLabels_nodup : kindLabels.Nodup := by
  decide

theorem mem_kindLabels_iff {s : String} :
    s ∈ kindLabels ↔ ∃ k : ChallengeKind, k.label = s := by
  simp [kindLabels, ChallengeKind.mem_all]

theorem kindLabels_members :
    "challenge:discovery" ∈ kindLabels ∧
      "challenge:target" ∈ kindLabels ∧
      "challenge:distill" ∈ kindLabels ∧
      "challenge:synthesize" ∈ kindLabels := by
  decide

theorem ChallengeKind.ofLabel?_eq_none_iff {s : String} :
    ChallengeKind.ofLabel? s = none ↔ s ∉ kindLabels := by
  constructor
  · intro hNone hMem
    obtain ⟨k, rfl⟩ := mem_kindLabels_iff.mp hMem
    rw [ChallengeKind.ofLabel?_label] at hNone
    cases hNone
  · intro hNotMem
    cases h : ChallengeKind.ofLabel? s with
    | none => rfl
    | some k =>
      exact absurd (mem_kindLabels_iff.mpr ⟨k, (ChallengeKind.label_ofLabel? h).symm⟩) hNotMem

def subjectLabels : List String :=
  ["subject:proof", "subject:contract", "subject:world", "subject:prior-art"]

def Challenge.kinds (c : Challenge) : List String := kindLabels.filter c.labels.contains

def Challenge.uniqueKind? (c : Challenge) : Option ChallengeKind :=
  match c.kinds with
  | [label] => ChallengeKind.ofLabel? label
  | _ => none

theorem Challenge.kinds_nodup (c : Challenge) : c.kinds.Nodup :=
  kindLabels_nodup.filter _

theorem Challenge.mem_kinds_iff {c : Challenge} {s : String} :
    s ∈ c.kinds ↔ s ∈ kindLabels ∧ s ∈ c.labels := by
  simp [Challenge.kinds]

theorem Challenge.uniqueKind?_eq_some_iff_kinds (c : Challenge) (k : ChallengeKind) :
    c.uniqueKind? = some k ↔ c.kinds = [k.label] := by
  constructor
  · intro parsed
    unfold Challenge.uniqueKind? at parsed
    cases hk : c.kinds with
    | nil => simp [hk] at parsed
    | cons hd tl =>
      cases tl with
      | nil =>
        rw [hk] at parsed
        dsimp only at parsed
        rw [ChallengeKind.label_ofLabel? parsed]
      | cons _ _ => simp [hk] at parsed
  · intro same
    simp [Challenge.uniqueKind?, same, ChallengeKind.ofLabel?_label]

theorem Challenge.uniqueKind?_eq_some_iff_labels (c : Challenge) (k : ChallengeKind) :
    c.uniqueKind? = some k ↔
      k.label ∈ c.labels ∧ ∀ k' : ChallengeKind, k'.label ∈ c.labels → k' = k := by
  rw [Challenge.uniqueKind?_eq_some_iff_kinds]
  constructor
  · intro hKinds
    have hMem : k.label ∈ c.kinds := by simp [hKinds]
    refine ⟨(Challenge.mem_kinds_iff.mp hMem).2, fun k' hIn => ?_⟩
    have hMem' : k'.label ∈ c.kinds :=
      Challenge.mem_kinds_iff.mpr ⟨mem_kindLabels_iff.mpr ⟨k', rfl⟩, hIn⟩
    rw [hKinds, List.mem_singleton] at hMem'
    exact ChallengeKind.label_injective hMem'
  · rintro ⟨hIn, hOnly⟩
    have hNodup : c.kinds.Nodup := c.kinds_nodup
    have hMem : k.label ∈ c.kinds :=
      Challenge.mem_kinds_iff.mpr ⟨mem_kindLabels_iff.mpr ⟨k, rfl⟩, hIn⟩
    have hAllEq : ∀ s ∈ c.kinds, s = k.label := by
      intro s hs
      obtain ⟨hsKind, hsLab⟩ := Challenge.mem_kinds_iff.mp hs
      obtain ⟨k', rfl⟩ := mem_kindLabels_iff.mp hsKind
      rw [hOnly k' hsLab]
    cases hk : c.kinds with
    | nil => rw [hk] at hMem; cases hMem
    | cons hd tl =>
      have hHd : hd = k.label := hAllEq hd (by simp [hk])
      subst hHd
      cases tl with
      | nil => rfl
      | cons hd2 tl2 =>
        have hHd2 : hd2 = k.label := hAllEq hd2 (by simp [hk])
        subst hHd2
        rw [hk, List.nodup_cons] at hNodup
        exact absurd (List.mem_cons_self ..) hNodup.1

theorem Challenge.uniqueKind?_isSome_iff (c : Challenge) :
    c.uniqueKind?.isSome = true ↔ c.kinds.length = 1 := by
  constructor
  · intro hSome
    obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hSome
    rw [(Challenge.uniqueKind?_eq_some_iff_kinds c k).mp hk]
    rfl
  · intro hLen
    cases hk : c.kinds with
    | nil => simp [hk] at hLen
    | cons hd tl =>
      cases tl with
      | nil =>
        have hMem : hd ∈ c.kinds := by simp [hk]
        obtain ⟨k, rfl⟩ := mem_kindLabels_iff.mp (Challenge.mem_kinds_iff.mp hMem).1
        have hSome : c.uniqueKind? = some k :=
          (Challenge.uniqueKind?_eq_some_iff_kinds c k).mpr hk
        simp [hSome]
      | cons _ _ => simp [hk] at hLen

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

theorem Challenge.issueState_has_uniqueKind {c : Challenge} {owner : String}
    (accepted : c.issueState owner ≠ .proposed) :
    ∃ k : ChallengeKind, c.uniqueKind? = some k :=
  Option.isSome_iff_exists.mp
    ((Challenge.uniqueKind?_isSome_iff c).mpr (Challenge.issueState_uniqueKind accepted))

theorem Challenge.issueState_proposed_of_no_uniqueKind {c : Challenge} {owner : String}
    (noKind : c.uniqueKind? = none) : c.issueState owner = .proposed := by
  have hNe : c.kinds.length ≠ 1 := fun hLen => by
    have hSome := (Challenge.uniqueKind?_isSome_iff c).mpr hLen
    simp [noKind] at hSome
  simp [Challenge.issueState, hNe]

theorem Challenge.issueState_frozen_of_uniqueKind {c : Challenge} {owner : String}
    {k : ChallengeKind} (hk : c.uniqueKind? = some k)
    (hasContract : (contractOf c.body).isSome = true)
    (ownerEdited : c.editor = none ∨ c.editor = some owner) :
    c.issueState owner = .frozen := by
  have hLen : c.kinds.length = 1 := by
    rw [(Challenge.uniqueKind?_eq_some_iff_kinds c k).mp hk]
    rfl
  have hNotNone : (contractOf c.body).isNone = false := by
    cases hcb : contractOf c.body with
    | none => simp [hcb] at hasContract
    | some _ => rfl
  unfold Challenge.issueState
  simp only [hLen, bne_self_eq_false, hNotNone, Bool.or_self, Bool.false_eq_true, ite_false]
  rcases ownerEdited with hNone | hOwner
  · simp [hNone]
  · simp [hOwner]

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
  kind : FindingKind := .completed
  summary : Option String := none
  step : Option String := none
  account : Option Account
  agents : List String
  mergedAt : Option String
  commit : String
  deriving DecidableEq

inductive Withheld
  | notCompleted
  | noChallenge
  | noMerge
  | otherBranch
  | otherMerger
  | noGateResult
  deriving DecidableEq

def PullAccepted (cl : Closer) (owner branch : String) : Prop :=
  cl.merged = true ∧ cl.base = branch ∧ cl.mergedBy = some owner ∧
    ∃ commit, cl.commit = some commit ∧ commit.message.contains gateLine

def Accepted (c : Challenge) (owner branch : String) : Prop :=
  c.completed = true ∧ ∃ cl, c.closer = some cl ∧ PullAccepted cl owner branch

def FindingAccepted (s : Snapshot) (f : Finding) : Prop :=
  (∃ c ∈ s.challenges, c.number = f.challenge) ∧
    ∃ cl ∈ s.pulls, cl.number = f.pullRequest ∧ PullAccepted cl s.owner s.branch

def checkPull (cl : Closer) (owner branch : String) : Except Withheld MergeCommit :=
  if !cl.merged then .error .noMerge
  else if cl.base != branch then .error .otherBranch
  else if cl.mergedBy != some owner then .error .otherMerger
  else match cl.commit with
    | none => .error .noGateResult
    | some commit =>
      if !commit.message.contains gateLine then .error .noGateResult
      else .ok commit

theorem checkPull_accepted {cl : Closer} {owner branch : String} {commit : MergeCommit}
    (checked : checkPull cl owner branch = .ok commit) :
    PullAccepted cl owner branch ∧ cl.commit = some commit := by
  unfold checkPull at checked
  split at checked
  · simp at checked
  · rename_i merged
    split at checked
    · simp at checked
    · rename_i base
      split at checked
      · simp at checked
      · rename_i mergedBy
        split at checked
        · simp at checked
        · rename_i cm found
          split at checked
          · simp at checked
          · rename_i contains
            simp only [Except.ok.injEq] at checked
            subst checked
            simp only [Bool.not_eq_true', Bool.not_eq_false] at merged contains
            simp only [bne_iff_ne, ne_eq, Decidable.not_not] at base mergedBy
            exact ⟨⟨merged, base, mergedBy, cm, found, contains⟩, found⟩

theorem checkPull_complete {cl : Closer} {owner branch : String}
    (accepted : PullAccepted cl owner branch) :
    ∃ commit, checkPull cl owner branch = .ok commit ∧ cl.commit = some commit := by
  obtain ⟨merged, base, mergedBy, commit, found, contains⟩ := accepted
  subst base
  exact ⟨commit, by simp [checkPull, merged, mergedBy, found, contains], found⟩

private def mkLanded (challenge : Nat) (title : String) (cl : Closer) (commit : MergeCommit)
    (kind : FindingKind) (summary step : Option String) : Landed :=
  { challenge, title, pullRequest := cl.number, kind, summary, step, account := cl.author
    agents := ((commit.message.splitOn "\n").filterMap agentName).eraseDups
    mergedAt := cl.mergedAt, commit := commit.oid }

def Challenge.landing (c : Challenge) (owner branch : String) : Except Withheld Landed :=
  if !c.completed then .error .notCompleted else
  match c.closer with
  | none => .error .noMerge
  | some cl =>
    match checkPull cl owner branch with
    | .error reason => .error reason
    | .ok commit => .ok (mkLanded c.number c.title cl commit .completed none none)

theorem Challenge.landing_accepted {c : Challenge} {owner branch : String} {l : Landed}
    (landed : c.landing owner branch = .ok l) :
    Accepted c owner branch ∧ l.challenge = c.number ∧ l.kind = .completed := by
  unfold Challenge.landing at landed
  split at landed
  · simp at landed
  · rename_i completed
    split at landed
    · simp at landed
    · rename_i cl closing
      split at landed
      · simp at landed
      · rename_i commit checked
        simp only [Except.ok.injEq] at landed
        subst landed
        simp only [Bool.not_eq_true', Bool.not_eq_false] at completed
        obtain ⟨pullOk, _⟩ := checkPull_accepted checked
        exact ⟨⟨completed, cl, closing, pullOk⟩, rfl, rfl⟩

theorem Challenge.landing_complete {c : Challenge} {owner branch : String}
    (accepted : Accepted c owner branch) :
    ∃ l, c.landing owner branch = .ok l ∧ l.challenge = c.number ∧ l.kind = .completed := by
  obtain ⟨completed, cl, closing, pullOk⟩ := accepted
  obtain ⟨commit, checked, _⟩ := checkPull_complete pullOk
  exact ⟨mkLanded c.number c.title cl commit .completed none none,
    by simp [Challenge.landing, completed, closing, checked], rfl, rfl⟩

def findingLanding (s : Snapshot) (f : Finding) : Except Withheld Landed :=
  match s.challenges.find? (·.number == f.challenge) with
  | none => .error .noChallenge
  | some c =>
    match s.pulls.find? (·.number == f.pullRequest) with
    | none => .error .noMerge
    | some cl =>
      match checkPull cl s.owner s.branch with
      | .error reason => .error reason
      | .ok commit => .ok (mkLanded c.number c.title cl commit f.kind (some f.summary) f.step)

theorem findingLanding_accepted {s : Snapshot} {f : Finding} {l : Landed}
    (landed : findingLanding s f = .ok l) :
    FindingAccepted s f ∧ l.challenge = f.challenge ∧
      l.pullRequest = f.pullRequest ∧ l.kind = f.kind := by
  unfold findingLanding at landed
  cases hc : s.challenges.find? (·.number == f.challenge) with
  | none => simp [hc] at landed
  | some c =>
    rw [hc] at landed
    dsimp only at landed
    cases hp : s.pulls.find? (·.number == f.pullRequest) with
    | none => simp [hp] at landed
    | some cl =>
      rw [hp] at landed
      dsimp only at landed
      cases hck : checkPull cl s.owner s.branch with
      | error reason => simp [hck] at landed
      | ok commit =>
        rw [hck] at landed
        dsimp only at landed
        simp only [Except.ok.injEq] at landed
        subst landed
        have cMem : c ∈ s.challenges := List.mem_of_find?_eq_some hc
        have cNum : c.number = f.challenge :=
          eq_of_beq (List.find?_some (p := fun x : Challenge => x.number == f.challenge) hc)
        have clMem : cl ∈ s.pulls := List.mem_of_find?_eq_some hp
        have clNum : cl.number = f.pullRequest :=
          eq_of_beq (List.find?_some (p := fun x : Closer => x.number == f.pullRequest) hp)
        obtain ⟨pullOk, _⟩ := checkPull_accepted hck
        exact ⟨⟨⟨c, cMem, cNum⟩, ⟨cl, clMem, clNum, pullOk⟩⟩, cNum, clNum, rfl⟩

private theorem find?_unique_by_key {α β : Type} [BEq β] [LawfulBEq β] (key : α → β)
    {xs : List α} (nodup : (xs.map key).Nodup) {x : α} (member : x ∈ xs) {k : β}
    (same : key x = k) :
    xs.find? (fun y => key y == k) = some x := by
  induction xs with
  | nil => nomatch member
  | cons hd tl ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at nodup
    obtain ⟨notIn, tlNodup⟩ := nodup
    simp only [List.find?_cons]
    rcases List.mem_cons.mp member with rfl | inTl
    · simp [same]
    · cases hhd : (key hd == k) with
      | true =>
        have eqKey : key hd = k := eq_of_beq hhd
        exact absurd ⟨x, inTl, same.trans eqKey.symm⟩ notIn
      | false =>
        exact ih tlNodup inTl

theorem findingLanding_complete {s : Snapshot} {f : Finding}
    (uniquePulls : (s.pulls.map (·.number)).Nodup) (accepted : FindingAccepted s f) :
    ∃ l, findingLanding s f = .ok l ∧ l.challenge = f.challenge ∧
      l.pullRequest = f.pullRequest ∧ l.kind = f.kind := by
  obtain ⟨⟨c0, c0Mem, c0Num⟩, ⟨cl, clMem, clNum, pullOk⟩⟩ := accepted
  have hFindC : (s.challenges.find? (·.number == f.challenge)).isSome = true :=
    List.find?_isSome.mpr ⟨c0, c0Mem, by simp [c0Num]⟩
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hFindC
  have cNum : c.number = f.challenge :=
    eq_of_beq (List.find?_some (p := fun x : Challenge => x.number == f.challenge) hc)
  have hp : s.pulls.find? (·.number == f.pullRequest) = some cl :=
    find?_unique_by_key (·.number) uniquePulls clMem clNum
  obtain ⟨commit, checked, _⟩ := checkPull_complete pullOk
  refine ⟨mkLanded c.number c.title cl commit f.kind (some f.summary) f.step, ?_, cNum, clNum, rfl⟩
  simp [findingLanding, hc, hp, checked]

def landedOf (s : Snapshot) : List Landed :=
  (s.challenges.filter (!·.isOpen)).filterMap fun c =>
    match c.landing s.owner s.branch with
    | .ok l => some l
    | .error _ => none

theorem landedOf_accepted {s : Snapshot} {l : Landed} (landed : l ∈ landedOf s) :
    ∃ c ∈ s.challenges, c.number = l.challenge ∧ c.isOpen = false ∧
      Accepted c s.owner s.branch ∧ l.kind = .completed := by
  simp only [landedOf, List.mem_filterMap, List.mem_filter] at landed
  obtain ⟨c, ⟨member, closed⟩, record⟩ := landed
  split at record
  · rename_i r result
    simp only [Option.some.injEq] at record
    subst record
    obtain ⟨accepted, same, kindEq⟩ := Challenge.landing_accepted result
    simp only [Bool.not_eq_true'] at closed
    exact ⟨c, member, same.symm, closed, accepted, kindEq⟩
  · simp at record

theorem landedOf_complete {s : Snapshot} {c : Challenge} (member : c ∈ s.challenges)
    (closed : c.isOpen = false) (accepted : Accepted c s.owner s.branch) :
    ∃ l ∈ landedOf s, l.challenge = c.number ∧ l.kind = .completed := by
  obtain ⟨l, landed, number, kindEq⟩ := Challenge.landing_complete accepted
  refine ⟨l, ?_, number, kindEq⟩
  simp only [landedOf, List.mem_filterMap, List.mem_filter]
  exact ⟨c, ⟨member, by simp [closed]⟩, by simp [landed]⟩

def findingsLandedOf (findings : List Finding) (s : Snapshot) : List Landed :=
  findings.filterMap fun f =>
    match findingLanding s f with
    | .ok l => some l
    | .error _ => none

theorem findingsLandedOf_accepted {findings : List Finding} {s : Snapshot} {l : Landed}
    (landed : l ∈ findingsLandedOf findings s) :
    ∃ f ∈ findings, f.challenge = l.challenge ∧ f.pullRequest = l.pullRequest ∧
      f.kind = l.kind ∧ FindingAccepted s f := by
  simp only [findingsLandedOf, List.mem_filterMap] at landed
  obtain ⟨f, member, record⟩ := landed
  split at record
  · rename_i r result
    simp only [Option.some.injEq] at record
    subst record
    obtain ⟨accepted, cNum, prNum, kindEq⟩ := findingLanding_accepted result
    exact ⟨f, member, cNum.symm, prNum.symm, kindEq.symm, accepted⟩
  · simp at record

theorem findingsLandedOf_complete {findings : List Finding} {s : Snapshot} {f : Finding}
    (member : f ∈ findings) (uniquePulls : (s.pulls.map (·.number)).Nodup)
    (accepted : FindingAccepted s f) :
    ∃ l ∈ findingsLandedOf findings s,
      l.challenge = f.challenge ∧ l.pullRequest = f.pullRequest ∧ l.kind = f.kind := by
  obtain ⟨l, landed, cNum, prNum, kindEq⟩ := findingLanding_complete uniquePulls accepted
  refine ⟨l, ?_, cNum, prNum, kindEq⟩
  simp only [findingsLandedOf, List.mem_filterMap]
  exact ⟨f, member, by simp [landed]⟩

def allLanded (findings : List Finding) (s : Snapshot) : List Landed :=
  landedOf s ++ findingsLandedOf findings s

def countedFindingsOf (findings : List Finding) (s : Snapshot) : List Landed :=
  (findingsLandedOf findings s).filter (·.kind.isCounted)

def interimTheoryFindingsOf (findings : List Finding) (s : Snapshot) : List Landed :=
  (findingsLandedOf findings s).filter (·.kind.isInterimTheory)

def partialOrNegativeFindingsOf (findings : List Finding) (s : Snapshot) : List Landed :=
  (findingsLandedOf findings s).filter (·.kind.isPartialOrNegative)

theorem finding_buckets_partition (findings : List Finding) (s : Snapshot) (l : Landed)
    (member : l ∈ findingsLandedOf findings s) :
    (l ∈ countedFindingsOf findings s ∧
      l ∉ interimTheoryFindingsOf findings s ∧
      l ∉ partialOrNegativeFindingsOf findings s) ∨
    (l ∉ countedFindingsOf findings s ∧
      l ∈ interimTheoryFindingsOf findings s ∧
      l ∉ partialOrNegativeFindingsOf findings s) ∨
    (l ∉ countedFindingsOf findings s ∧
      l ∉ interimTheoryFindingsOf findings s ∧
      l ∈ partialOrNegativeFindingsOf findings s) := by
  simp only [countedFindingsOf, interimTheoryFindingsOf, partialOrNegativeFindingsOf,
    List.mem_filter]
  cases l.kind with
  | candidateDiscovery =>
    left
    simp [member, FindingKind.isCounted, FindingKind.countsAsCandidateDiscovery,
      FindingKind.countsAsCompleted, FindingKind.isInterimTheory, FindingKind.isPartialOrNegative]
  | completed =>
    left
    simp [member, FindingKind.isCounted, FindingKind.countsAsCandidateDiscovery,
      FindingKind.countsAsCompleted, FindingKind.isInterimTheory, FindingKind.isPartialOrNegative]
  | refutation =>
    left
    simp [member, FindingKind.isCounted, FindingKind.countsAsCandidateDiscovery,
      FindingKind.countsAsCompleted, FindingKind.isInterimTheory, FindingKind.isPartialOrNegative]
  | interimTheory =>
    right; left
    simp [member, FindingKind.isCounted, FindingKind.countsAsCandidateDiscovery,
      FindingKind.countsAsCompleted, FindingKind.isInterimTheory, FindingKind.isPartialOrNegative]
  | partialOrNegative =>
    right; right
    simp [member, FindingKind.isCounted, FindingKind.countsAsCandidateDiscovery,
      FindingKind.countsAsCompleted, FindingKind.isInterimTheory, FindingKind.isPartialOrNegative]

theorem interimTheory_disjoint_partialOrNegative (findings : List Finding) (s : Snapshot)
    (l : Landed) :
    ¬(l ∈ interimTheoryFindingsOf findings s ∧ l ∈ partialOrNegativeFindingsOf findings s) := by
  rintro ⟨hI, hP⟩
  simp only [interimTheoryFindingsOf, partialOrNegativeFindingsOf, List.mem_filter] at hI hP
  cases hk : l.kind <;>
    simp [hk, FindingKind.isInterimTheory, FindingKind.isPartialOrNegative] at hI hP

structure Credit (α : Type) where
  holder : α
  candidateDiscoveries : List Nat
  completed : List Nat
  deriving DecidableEq

private def earliestMergedAt (landed : List Landed) : Option String :=
  (landed.filterMap (·.mergedAt)).foldl
    (fun best cur => match best with
      | none => some cur
      | some prev => if cur < prev then some cur else some prev)
    none

def creditOrder {α : Type} (a b : Credit α × Option String) : Bool :=
  if a.1.candidateDiscoveries.length != b.1.candidateDiscoveries.length then
    decide (b.1.candidateDiscoveries.length ≤ a.1.candidateDiscoveries.length)
  else if a.1.completed.length != b.1.completed.length then
    decide (b.1.completed.length ≤ a.1.completed.length)
  else match a.2, b.2 with
    | some ta, some tb => !(tb < ta)
    | some _, none => true
    | none, some _ => false
    | none, none => true

def credits {α : Type} [DecidableEq α] (names : Landed → List α) (landed : List Landed) :
    List (Credit α) :=
  let counted := landed.filter (·.kind.isCounted)
  let rows := ((counted.flatMap names).eraseDups).map fun holder =>
    let owned := counted.filter (fun l => decide (holder ∈ names l))
    ({ holder
       candidateDiscoveries :=
         ((owned.filter (·.kind.countsAsCandidateDiscovery)).map (·.challenge)).eraseDups
       completed := ((owned.filter (·.kind.countsAsCompleted)).map (·.challenge)).eraseDups },
     earliestMergedAt owned)
  (rows.mergeSort creditOrder).map Prod.fst

private theorem mem_credits_iff {α : Type} [DecidableEq α] {names : Landed → List α}
    {landed : List Landed} {c : Credit α} :
    c ∈ credits names landed ↔
      let counted := landed.filter (·.kind.isCounted)
      ∃ holder ∈ (counted.flatMap names).eraseDups,
        let owned := counted.filter (fun l => decide (holder ∈ names l))
        c = { holder
              candidateDiscoveries :=
                ((owned.filter (·.kind.countsAsCandidateDiscovery)).map (·.challenge)).eraseDups
              completed :=
                ((owned.filter (·.kind.countsAsCompleted)).map (·.challenge)).eraseDups } := by
  simp only [credits, List.mem_map, List.mem_mergeSort]
  constructor
  · rintro ⟨⟨row, _⟩, ⟨holder, hMem, hPair⟩, rfl⟩
    simp only [Prod.mk.injEq] at hPair
    exact ⟨holder, hMem, hPair.1.symm⟩
  · rintro ⟨holder, hMem, rfl⟩
    exact ⟨(_, earliestMergedAt _), ⟨holder, hMem, rfl⟩, rfl⟩

private theorem eraseDups_nodup {α : Type} [BEq α] [LawfulBEq α] :
    ∀ (l : List α), l.eraseDups.Nodup
  | [] => by simp
  | a :: as => by
    rw [List.eraseDups_cons, List.nodup_cons]
    refine ⟨?_, eraseDups_nodup (as.filter fun b => !b == a)⟩
    intro hMem
    rw [List.mem_eraseDups, List.mem_filter] at hMem
    simp at hMem
termination_by l => l.length
decreasing_by
  exact Nat.lt_succ_of_le (List.length_filter_le _ as)

theorem credits_candidateDiscoveries_nodup {α : Type} [DecidableEq α] {names : Landed → List α}
    {landed : List Landed} {c : Credit α} (row : c ∈ credits names landed) :
    c.candidateDiscoveries.Nodup := by
  obtain ⟨_, _, rfl⟩ := mem_credits_iff.mp row
  exact eraseDups_nodup _

theorem credits_completed_nodup {α : Type} [DecidableEq α] {names : Landed → List α}
    {landed : List Landed} {c : Credit α} (row : c ∈ credits names landed) :
    c.completed.Nodup := by
  obtain ⟨_, _, rfl⟩ := mem_credits_iff.mp row
  exact eraseDups_nodup _

theorem credits_holders_nodup {α : Type} [DecidableEq α] {names : Landed → List α}
    {landed : List Landed} :
    ((credits names landed).map (·.holder)).Nodup := by
  unfold credits
  let counted := landed.filter (·.kind.isCounted)
  let mkRow : α → Credit α × Option String := fun holder =>
    let owned := counted.filter (fun l => decide (holder ∈ names l))
    ({ holder
       candidateDiscoveries :=
         ((owned.filter (·.kind.countsAsCandidateDiscovery)).map (·.challenge)).eraseDups
       completed := ((owned.filter (·.kind.countsAsCompleted)).map (·.challenge)).eraseDups },
     earliestMergedAt owned)
  let rows : List (Credit α × Option String) := ((counted.flatMap names).eraseDups).map mkRow
  change ((rows.mergeSort creditOrder).map Prod.fst |>.map (·.holder)).Nodup
  rw [List.map_map]
  have hPerm := (List.mergeSort_perm rows creditOrder).map (fun x => x.1.holder)
  refine hPerm.nodup_iff.mpr ?_
  dsimp only [rows]
  rw [List.map_map]
  have hMapId : List.map ((fun x : Credit α × Option String => x.1.holder) ∘ mkRow)
      ((counted.flatMap names).eraseDups) = (counted.flatMap names).eraseDups := by
    exact List.map_id _
  rw [hMapId]
  exact eraseDups_nodup (counted.flatMap names)

theorem credited_candidateDiscovery_landed {α : Type} [DecidableEq α] {names : Landed → List α}
    {landed : List Landed} {c : Credit α} {challenge : Nat} (row : c ∈ credits names landed)
    (counted : challenge ∈ c.candidateDiscoveries) :
    ∃ l ∈ landed, l.challenge = challenge ∧
      l.kind = .candidateDiscovery ∧ c.holder ∈ names l := by
  obtain ⟨holder, _, rfl⟩ := mem_credits_iff.mp row
  simp only [List.mem_eraseDups, List.mem_map, List.mem_filter, decide_eq_true_eq] at counted
  obtain ⟨l, ⟨⟨⟨lMem, _⟩, hName⟩, hDisc⟩, hNum⟩ := counted
  cases hk : l.kind with
  | candidateDiscovery => exact ⟨l, lMem, hNum, hk, hName⟩
  | completed => simp [hk, FindingKind.countsAsCandidateDiscovery] at hDisc
  | refutation => simp [hk, FindingKind.countsAsCandidateDiscovery] at hDisc
  | interimTheory => simp [hk, FindingKind.countsAsCandidateDiscovery] at hDisc
  | partialOrNegative => simp [hk, FindingKind.countsAsCandidateDiscovery] at hDisc

theorem credited_completed_landed {α : Type} [DecidableEq α] {names : Landed → List α}
    {landed : List Landed} {c : Credit α} {challenge : Nat} (row : c ∈ credits names landed)
    (counted : challenge ∈ c.completed) :
    ∃ l ∈ landed, l.challenge = challenge ∧
      (l.kind = .completed ∨ l.kind = .refutation) ∧ c.holder ∈ names l := by
  obtain ⟨holder, _, rfl⟩ := mem_credits_iff.mp row
  simp only [List.mem_eraseDups, List.mem_map, List.mem_filter, decide_eq_true_eq] at counted
  obtain ⟨l, ⟨⟨⟨lMem, _⟩, hName⟩, hComp⟩, hNum⟩ := counted
  cases hk : l.kind with
  | completed => exact ⟨l, lMem, hNum, Or.inl hk, hName⟩
  | refutation => exact ⟨l, lMem, hNum, Or.inr hk, hName⟩
  | candidateDiscovery => simp [hk, FindingKind.countsAsCompleted] at hComp
  | interimTheory => simp [hk, FindingKind.countsAsCompleted] at hComp
  | partialOrNegative => simp [hk, FindingKind.countsAsCompleted] at hComp

theorem landed_credited_candidateDiscovery {α : Type} [DecidableEq α] {names : Landed → List α}
    {landed : List Landed} {l : Landed} {holder : α} (member : l ∈ landed)
    (disc : l.kind = .candidateDiscovery) (name : holder ∈ names l) :
    ∃ c ∈ credits names landed, c.holder = holder ∧ l.challenge ∈ c.candidateDiscoveries := by
  have hCounted : l ∈ landed.filter (·.kind.isCounted) :=
    List.mem_filter.mpr ⟨member,
      by simp [disc, FindingKind.isCounted, FindingKind.countsAsCandidateDiscovery]⟩
  have hHolder : holder ∈ ((landed.filter (·.kind.isCounted)).flatMap names).eraseDups := by
    rw [List.mem_eraseDups]
    exact List.mem_flatMap.mpr ⟨l, hCounted, name⟩
  refine ⟨_, mem_credits_iff.mpr ⟨holder, hHolder, rfl⟩, rfl, ?_⟩
  simp only [List.mem_eraseDups, List.mem_map, List.mem_filter, decide_eq_true_eq]
  exact ⟨l, ⟨⟨⟨member,
    by simp [disc, FindingKind.isCounted, FindingKind.countsAsCandidateDiscovery]⟩, name⟩,
    by simp [disc, FindingKind.countsAsCandidateDiscovery]⟩, rfl⟩

theorem landed_credited_completed {α : Type} [DecidableEq α] {names : Landed → List α}
    {landed : List Landed} {l : Landed} {holder : α} (member : l ∈ landed)
    (comp : l.kind = .completed ∨ l.kind = .refutation) (name : holder ∈ names l) :
    ∃ c ∈ credits names landed, c.holder = holder ∧ l.challenge ∈ c.completed := by
  have hIsCounted : l.kind.isCounted = true := by
    rcases comp with h | h <;>
      simp [h, FindingKind.isCounted, FindingKind.countsAsCompleted]
  have hIsComp : l.kind.countsAsCompleted = true := by
    rcases comp with h | h <;> simp [h, FindingKind.countsAsCompleted]
  have hCounted : l ∈ landed.filter (·.kind.isCounted) :=
    List.mem_filter.mpr ⟨member, hIsCounted⟩
  have hHolder : holder ∈ ((landed.filter (·.kind.isCounted)).flatMap names).eraseDups := by
    rw [List.mem_eraseDups]
    exact List.mem_flatMap.mpr ⟨l, hCounted, name⟩
  refine ⟨_, mem_credits_iff.mpr ⟨holder, hHolder, rfl⟩, rfl, ?_⟩
  simp only [List.mem_eraseDups, List.mem_map, List.mem_filter, decide_eq_true_eq]
  exact ⟨l, ⟨⟨⟨member, hIsCounted⟩, name⟩, hIsComp⟩, rfl⟩

private theorem nodup_length_le_of_subset {α : Type} :
    ∀ {xs ys : List α}, xs.Nodup → (∀ x, x ∈ xs → x ∈ ys) → xs.length ≤ ys.length
  | [], _, _, _ => Nat.zero_le _
  | x :: xs, ys, hNodup, hSub => by
    let : DecidableEq α := Classical.decEq α
    simp only [List.nodup_cons] at hNodup
    obtain ⟨hxNotIn, hxsNodup⟩ := hNodup
    have hxIn : x ∈ ys := hSub x (List.mem_cons_self ..)
    have hSubErase : ∀ y, y ∈ xs → y ∈ ys.erase x := fun y hy => by
      have hne : y ≠ x := fun hEq => hxNotIn (hEq ▸ hy)
      exact (List.mem_erase_of_ne hne).mpr (hSub y (List.mem_cons_of_mem x hy))
    have hLe := nodup_length_le_of_subset hxsNodup hSubErase
    have hEraseLen : (ys.erase x).length + 1 = ys.length := by
      rw [List.length_erase_of_mem hxIn]
      have hPos : 0 < ys.length := List.length_pos_of_mem hxIn
      omega
    simp only [List.length_cons]
    omega

theorem duplicate_pr_no_extra_credit {α : Type} [DecidableEq α] {names : Landed → List α}
    {landed : List Landed} {l₁ l₂ : Landed} {c₁ c₂ : Credit α}
    (existing : l₁ ∈ landed) (sameChallenge : l₂.challenge = l₁.challenge)
    (sameKind : l₂.kind = l₁.kind) (sameHolder : c₁.holder ∈ names l₁)
    (row₁ : c₁ ∈ credits names landed) (row₂ : c₂ ∈ credits names (l₂ :: landed))
    (sameRow : c₂.holder = c₁.holder) :
    c₂.candidateDiscoveries.length = c₁.candidateDiscoveries.length ∧
      c₂.completed.length = c₁.completed.length := by
  have hDiscIff : ∀ ch, ch ∈ c₂.candidateDiscoveries ↔ ch ∈ c₁.candidateDiscoveries := fun ch => by
    constructor
    · intro hIn
      obtain ⟨l, lMem, hNum, hDisc, hName⟩ := credited_candidateDiscovery_landed row₂ hIn
      rcases List.mem_cons.mp lMem with rfl | lOld
      · have h1Disc : l₁.kind = .candidateDiscovery := sameKind.symm.trans hDisc
        obtain ⟨c, cRow, cHolder, cIn⟩ :=
          landed_credited_candidateDiscovery existing h1Disc sameHolder
        obtain ⟨hHolder, _, rfl⟩ := mem_credits_iff.mp row₁
        obtain ⟨hHolder', _, hEq⟩ := mem_credits_iff.mp cRow
        have hSameH : hHolder' = hHolder := by rw [hEq] at cHolder; exact cHolder
        subst hSameH
        rw [hEq] at cIn
        rw [← hNum, sameChallenge]
        exact cIn
      · obtain ⟨c, cRow, cHolder, cIn⟩ :=
          landed_credited_candidateDiscovery lOld hDisc (sameRow ▸ hName)
        obtain ⟨hHolder, _, rfl⟩ := mem_credits_iff.mp row₁
        obtain ⟨hHolder', _, hEq⟩ := mem_credits_iff.mp cRow
        have hSameH : hHolder' = hHolder := by rw [hEq] at cHolder; exact cHolder
        subst hSameH
        rw [hEq] at cIn
        rw [← hNum]
        exact cIn
    · intro hIn
      obtain ⟨l, lMem, hNum, hDisc, hName⟩ := credited_candidateDiscovery_landed row₁ hIn
      obtain ⟨c, cRow, cHolder, cIn⟩ :=
        landed_credited_candidateDiscovery (List.mem_cons_of_mem l₂ lMem) hDisc hName
      obtain ⟨hHolder, _, rfl⟩ := mem_credits_iff.mp row₂
      obtain ⟨hHolder', _, hEq⟩ := mem_credits_iff.mp cRow
      have hSameH : hHolder' = hHolder := by
        rw [hEq] at cHolder
        exact cHolder.trans sameRow.symm
      subst hSameH
      rw [hEq] at cIn
      rw [← hNum]
      exact cIn
  have hCompIff : ∀ ch, ch ∈ c₂.completed ↔ ch ∈ c₁.completed := fun ch => by
    constructor
    · intro hIn
      obtain ⟨l, lMem, hNum, hComp, hName⟩ := credited_completed_landed row₂ hIn
      rcases List.mem_cons.mp lMem with rfl | lOld
      · have h1Comp : l₁.kind = .completed ∨ l₁.kind = .refutation := sameKind ▸ hComp
        obtain ⟨c, cRow, cHolder, cIn⟩ := landed_credited_completed existing h1Comp sameHolder
        obtain ⟨hHolder, _, rfl⟩ := mem_credits_iff.mp row₁
        obtain ⟨hHolder', _, hEq⟩ := mem_credits_iff.mp cRow
        have hSameH : hHolder' = hHolder := by rw [hEq] at cHolder; exact cHolder
        subst hSameH
        rw [hEq] at cIn
        rw [← hNum, sameChallenge]
        exact cIn
      · obtain ⟨c, cRow, cHolder, cIn⟩ := landed_credited_completed lOld hComp (sameRow ▸ hName)
        obtain ⟨hHolder, _, rfl⟩ := mem_credits_iff.mp row₁
        obtain ⟨hHolder', _, hEq⟩ := mem_credits_iff.mp cRow
        have hSameH : hHolder' = hHolder := by rw [hEq] at cHolder; exact cHolder
        subst hSameH
        rw [hEq] at cIn
        rw [← hNum]
        exact cIn
    · intro hIn
      obtain ⟨l, lMem, hNum, hComp, hName⟩ := credited_completed_landed row₁ hIn
      obtain ⟨c, cRow, cHolder, cIn⟩ :=
        landed_credited_completed (List.mem_cons_of_mem l₂ lMem) hComp hName
      obtain ⟨hHolder, _, rfl⟩ := mem_credits_iff.mp row₂
      obtain ⟨hHolder', _, hEq⟩ := mem_credits_iff.mp cRow
      have hSameH : hHolder' = hHolder := by
        rw [hEq] at cHolder
        exact cHolder.trans sameRow.symm
      subst hSameH
      rw [hEq] at cIn
      rw [← hNum]
      exact cIn
  constructor
  · exact Nat.le_antisymm
      (nodup_length_le_of_subset (credits_candidateDiscoveries_nodup row₂)
        (fun x h => (hDiscIff x).mp h))
      (nodup_length_le_of_subset (credits_candidateDiscoveries_nodup row₁)
        (fun x h => (hDiscIff x).mpr h))
  · exact Nat.le_antisymm
      (nodup_length_le_of_subset (credits_completed_nodup row₂) (fun x h => (hCompIff x).mp h))
      (nodup_length_le_of_subset (credits_completed_nodup row₁) (fun x h => (hCompIff x).mpr h))

theorem creditOrder_candidateDiscoveries_first {α : Type} (a b : Credit α × Option String)
    (more : b.1.candidateDiscoveries.length < a.1.candidateDiscoveries.length) :
    creditOrder a b = true ∧ creditOrder b a = false := by
  have hne : a.1.candidateDiscoveries.length ≠ b.1.candidateDiscoveries.length := by omega
  have hne' : b.1.candidateDiscoveries.length ≠ a.1.candidateDiscoveries.length := by omega
  have hle : b.1.candidateDiscoveries.length ≤ a.1.candidateDiscoveries.length := by omega
  have hnotle : ¬(a.1.candidateDiscoveries.length ≤ b.1.candidateDiscoveries.length) := by omega
  simp [creditOrder, hne, hne', hle, hnotle]

theorem creditOrder_completed_second {α : Type} (a b : Credit α × Option String)
    (sameDisc : a.1.candidateDiscoveries.length = b.1.candidateDiscoveries.length)
    (more : b.1.completed.length < a.1.completed.length) :
    creditOrder a b = true ∧ creditOrder b a = false := by
  have hne : a.1.completed.length ≠ b.1.completed.length := by omega
  have hne' : b.1.completed.length ≠ a.1.completed.length := by omega
  have hle : b.1.completed.length ≤ a.1.completed.length := by omega
  have hnotle : ¬(a.1.completed.length ≤ b.1.completed.length) := by omega
  simp [creditOrder, sameDisc, hne, hne', hle, hnotle]

theorem credited_candidateDiscovery_accepted {α : Type} [DecidableEq α] {names : Landed → List α}
    {findings : List Finding} {s : Snapshot} {c : Credit α} {challenge : Nat}
    (row : c ∈ credits names (allLanded findings s))
    (counted : challenge ∈ c.candidateDiscoveries) :
    ∃ f ∈ findings,
      f.challenge = challenge ∧ f.kind = .candidateDiscovery ∧ FindingAccepted s f := by
  obtain ⟨l, lMem, same, hDisc, _⟩ := credited_candidateDiscovery_landed row counted
  rcases List.mem_append.mp lMem with fromClosed | fromFinding
  · obtain ⟨_, _, _, _, _, hComp⟩ := landedOf_accepted fromClosed
    rw [hComp] at hDisc
    exact nomatch hDisc
  · obtain ⟨f, fMem, fNum, _, fKind, fAcc⟩ := findingsLandedOf_accepted fromFinding
    exact ⟨f, fMem, fNum.trans same, fKind.trans hDisc, fAcc⟩

theorem credited_completed_accepted {α : Type} [DecidableEq α] {names : Landed → List α}
    {findings : List Finding} {s : Snapshot} {c : Credit α} {challenge : Nat}
    (row : c ∈ credits names (allLanded findings s)) (counted : challenge ∈ c.completed) :
    (∃ ch ∈ s.challenges,
        ch.number = challenge ∧ ch.isOpen = false ∧ Accepted ch s.owner s.branch) ∨
      (∃ f ∈ findings, f.challenge = challenge ∧
        (f.kind = .completed ∨ f.kind = .refutation) ∧ FindingAccepted s f) := by
  obtain ⟨l, lMem, same, hComp, _⟩ := credited_completed_landed row counted
  rcases List.mem_append.mp lMem with fromClosed | fromFinding
  · obtain ⟨ch, chMem, chNum, closed, acc, _⟩ := landedOf_accepted fromClosed
    exact Or.inl ⟨ch, chMem, chNum.trans same, closed, acc⟩
  · obtain ⟨f, fMem, fNum, _, fKind, fAcc⟩ := findingsLandedOf_accepted fromFinding
    refine Or.inr ⟨f, fMem, fNum.trans same, ?_, fAcc⟩
    rw [fKind]
    exact hComp

theorem credited_accepted {α : Type} [DecidableEq α] {names : Landed → List α}
    {findings : List Finding} {s : Snapshot} {c : Credit α} {challenge : Nat}
    (row : c ∈ credits names (allLanded findings s))
    (counted : challenge ∈ c.candidateDiscoveries ∨ challenge ∈ c.completed) :
    (∃ ch ∈ s.challenges,
        ch.number = challenge ∧ ch.isOpen = false ∧ Accepted ch s.owner s.branch) ∨
      (∃ f ∈ findings,
        f.challenge = challenge ∧ f.kind.isCounted = true ∧ FindingAccepted s f) := by
  rcases counted with inDisc | inComp
  · obtain ⟨f, fMem, fNum, fKind, fAcc⟩ := credited_candidateDiscovery_accepted row inDisc
    exact Or.inr ⟨f, fMem, fNum,
      by simp [fKind, FindingKind.isCounted, FindingKind.countsAsCandidateDiscovery], fAcc⟩
  · rcases credited_completed_accepted row inComp with closed | ⟨f, fMem, fNum, fKind, fAcc⟩
    · exact Or.inl closed
    · refine Or.inr ⟨f, fMem, fNum, ?_, fAcc⟩
      rcases fKind with h | h <;>
        simp [h, FindingKind.isCounted, FindingKind.countsAsCompleted]

theorem accepted_credited {α : Type} [DecidableEq α] {names : Landed → List α}
    {findings : List Finding} {s : Snapshot} {ch : Challenge}
    (member : ch ∈ s.challenges) (closed : ch.isOpen = false)
    (accepted : Accepted ch s.owner s.branch) :
    ∃ l ∈ allLanded findings s, l.challenge = ch.number ∧ l.kind = .completed ∧
      ∀ holder ∈ names l,
        ∃ c ∈ credits names (allLanded findings s),
          c.holder = holder ∧ ch.number ∈ c.completed := by
  obtain ⟨l, landed, number, kindEq⟩ := landedOf_complete member closed accepted
  have inAll : l ∈ allLanded findings s := List.mem_append_left _ landed
  refine ⟨l, inAll, number, kindEq, fun holder name => ?_⟩
  rw [← number]
  exact landed_credited_completed inAll (Or.inl kindEq) name

theorem accepted_finding_candidateDiscovery_credited {α : Type} [DecidableEq α]
    {names : Landed → List α} {findings : List Finding} {s : Snapshot} {f : Finding}
    (member : f ∈ findings) (disc : f.kind = .candidateDiscovery)
    (uniquePulls : (s.pulls.map (·.number)).Nodup) (accepted : FindingAccepted s f) :
    ∃ l ∈ allLanded findings s, l.challenge = f.challenge ∧ l.pullRequest = f.pullRequest ∧
      l.kind = .candidateDiscovery ∧ ∀ holder ∈ names l,
        ∃ c ∈ credits names (allLanded findings s),
          c.holder = holder ∧ f.challenge ∈ c.candidateDiscoveries := by
  obtain ⟨l, landed, cNum, prNum, kindEq⟩ := findingsLandedOf_complete member uniquePulls accepted
  have inAll : l ∈ allLanded findings s := List.mem_append_right _ landed
  have lDisc : l.kind = .candidateDiscovery := kindEq.trans disc
  refine ⟨l, inAll, cNum, prNum, lDisc, fun holder name => ?_⟩
  rw [← cNum]
  exact landed_credited_candidateDiscovery inAll lDisc name

theorem accepted_finding_completed_credited {α : Type} [DecidableEq α] {names : Landed → List α}
    {findings : List Finding} {s : Snapshot} {f : Finding}
    (member : f ∈ findings) (comp : f.kind = .completed ∨ f.kind = .refutation)
    (uniquePulls : (s.pulls.map (·.number)).Nodup) (accepted : FindingAccepted s f) :
    ∃ l ∈ allLanded findings s, l.challenge = f.challenge ∧ l.pullRequest = f.pullRequest ∧
      l.kind = f.kind ∧ ∀ holder ∈ names l,
        ∃ c ∈ credits names (allLanded findings s),
          c.holder = holder ∧ f.challenge ∈ c.completed := by
  obtain ⟨l, landed, cNum, prNum, kindEq⟩ := findingsLandedOf_complete member uniquePulls accepted
  have inAll : l ∈ allLanded findings s := List.mem_append_right _ landed
  have lComp : l.kind = .completed ∨ l.kind = .refutation := by
    rw [kindEq]
    exact comp
  refine ⟨l, inAll, cNum, prNum, kindEq, fun holder name => ?_⟩
  rw [← cNum]
  exact landed_credited_completed inAll lComp name

theorem no_candidateDiscovery_without_finding {α : Type} [DecidableEq α] {names : Landed → List α}
    {findings : List Finding} {s : Snapshot} {c : Credit α} {challenge : Nat}
    (noDisc : ∀ f ∈ findings, f.challenge = challenge → f.kind ≠ .candidateDiscovery)
    (row : c ∈ credits names (allLanded findings s)) :
    challenge ∉ c.candidateDiscoveries := by
  intro inDisc
  obtain ⟨f, fMem, fNum, fKind, _⟩ := credited_candidateDiscovery_accepted row inDisc
  exact noDisc f fMem fNum fKind

theorem empty_findings_no_candidateDiscoveries {α : Type} [DecidableEq α]
    {names : Landed → List α} {s : Snapshot} {c : Credit α}
    (row : c ∈ credits names (allLanded [] s)) :
    c.candidateDiscoveries = [] := by
  cases hd : c.candidateDiscoveries with
  | nil => rfl
  | cons ch rest =>
    have inDisc : ch ∈ c.candidateDiscoveries := by simp [hd]
    exact absurd inDisc
      (no_candidateDiscovery_without_finding (fun _ h _ => absurd h List.not_mem_nil) row)

theorem credits_ignore_interimTheory {α : Type} [DecidableEq α] (names : Landed → List α)
    (landed : List Landed) :
    credits names (landed.filter (fun l => l.kind != .interimTheory)) =
      credits names landed := by
  have hFilter :
      (landed.filter (fun l => l.kind != .interimTheory)).filter (·.kind.isCounted) =
        landed.filter (·.kind.isCounted) := by
    rw [List.filter_filter]
    congr 1
    funext l
    cases l.kind <;> rfl
  simp only [credits, hFilter]

theorem interimTheory_finding_listed_separately_uncounted {α : Type} [DecidableEq α]
    (names : Landed → List α) (findings : List Finding) (s : Snapshot) (f : Finding)
    (interim : f.kind = .interimTheory) :
    credits names (allLanded (f :: findings) s) = credits names (allLanded findings s) ∧
      ((s.pulls.map (·.number)).Nodup → FindingAccepted s f →
        ∃ l ∈ interimTheoryFindingsOf (f :: findings) s,
          l ∉ countedFindingsOf (f :: findings) s ∧
            l ∉ partialOrNegativeFindingsOf (f :: findings) s ∧
            l.challenge = f.challenge ∧ l.pullRequest = f.pullRequest ∧
            l.kind = .interimTheory) := by
  constructor
  · have hCounted :
        (allLanded (f :: findings) s).filter (·.kind.isCounted) =
          (allLanded findings s).filter (·.kind.isCounted) := by
      unfold allLanded findingsLandedOf
      simp only [List.filter_append, List.filterMap_cons]
      cases hfl : findingLanding s f with
      | error _ => simp
      | ok l =>
        obtain ⟨_, _, _, lKind⟩ := findingLanding_accepted hfl
        have hNotCounted : l.kind.isCounted = false := by
          rw [lKind, interim]
          rfl
        simp [hNotCounted]
    simp only [credits, hCounted]
  · intro uniquePulls accepted
    obtain ⟨l, lMem, cNum, prNum, lKind⟩ :=
      findingsLandedOf_complete (List.mem_cons_self ..) uniquePulls accepted
    have hK : l.kind = .interimTheory := lKind.trans interim
    refine ⟨l, List.mem_filter.mpr ⟨lMem, by simp [hK, FindingKind.isInterimTheory]⟩, ?_, ?_,
      cNum, prNum, hK⟩
    · simp [countedFindingsOf, List.mem_filter, hK, FindingKind.isCounted,
        FindingKind.countsAsCandidateDiscovery, FindingKind.countsAsCompleted]
    · simp [partialOrNegativeFindingsOf, List.mem_filter, hK, FindingKind.isPartialOrNegative]

theorem credits_ignore_partialOrNegative {α : Type} [DecidableEq α] (names : Landed → List α)
    (landed : List Landed) :
    credits names (landed.filter (fun l => l.kind != .partialOrNegative)) =
      credits names landed := by
  have hFilter :
      (landed.filter (fun l => l.kind != .partialOrNegative)).filter (·.kind.isCounted) =
        landed.filter (·.kind.isCounted) := by
    rw [List.filter_filter]
    congr 1
    funext l
    cases l.kind <;> rfl
  simp only [credits, hFilter]

theorem partialOrNegative_finding_listed_separately_uncounted {α : Type} [DecidableEq α]
    (names : Landed → List α) (findings : List Finding) (s : Snapshot) (f : Finding)
    (partialNeg : f.kind = .partialOrNegative) :
    credits names (allLanded (f :: findings) s) = credits names (allLanded findings s) ∧
      ((s.pulls.map (·.number)).Nodup → FindingAccepted s f →
        ∃ l ∈ partialOrNegativeFindingsOf (f :: findings) s,
          l ∉ countedFindingsOf (f :: findings) s ∧
            l ∉ interimTheoryFindingsOf (f :: findings) s ∧
            l.challenge = f.challenge ∧ l.pullRequest = f.pullRequest ∧
            l.kind = .partialOrNegative) := by
  constructor
  · have hCounted :
        (allLanded (f :: findings) s).filter (·.kind.isCounted) =
          (allLanded findings s).filter (·.kind.isCounted) := by
      unfold allLanded findingsLandedOf
      simp only [List.filter_append, List.filterMap_cons]
      cases hfl : findingLanding s f with
      | error _ => simp
      | ok l =>
        obtain ⟨_, _, _, lKind⟩ := findingLanding_accepted hfl
        have hNotCounted : l.kind.isCounted = false := by
          rw [lKind, partialNeg]
          rfl
        simp [hNotCounted]
    simp only [credits, hCounted]
  · intro uniquePulls accepted
    obtain ⟨l, lMem, cNum, prNum, lKind⟩ :=
      findingsLandedOf_complete (List.mem_cons_self ..) uniquePulls accepted
    have hK : l.kind = .partialOrNegative := lKind.trans partialNeg
    refine ⟨l, List.mem_filter.mpr ⟨lMem, by simp [hK, FindingKind.isPartialOrNegative]⟩, ?_, ?_,
      cNum, prNum, hK⟩
    · simp [countedFindingsOf, List.mem_filter, hK, FindingKind.isCounted,
        FindingKind.countsAsCandidateDiscovery, FindingKind.countsAsCompleted]
    · simp [interimTheoryFindingsOf, List.mem_filter, hK, FindingKind.isInterimTheory]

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

private def findingKindName : FindingKind → String
  | .candidateDiscovery => "candidate_discovery"
  | .completed => "completed"
  | .refutation => "refutation"
  | .interimTheory => "interim_theory"
  | .partialOrNegative => "partial_or_negative"

private def findingKindLabel : FindingKind → String
  | .candidateDiscovery => "candidate discovery (Stage 1)"
  | .completed => "completed"
  | .refutation => "refutation"
  | .interimTheory => "interim theory / obstruction (uncounted)"
  | .partialOrNegative => "partial / negative (uncounted)"

private def withheldName : Withheld → String
  | .notCompleted => "closed without being completed"
  | .noChallenge => "names no challenge issue in GitHub's record"
  | .noMerge => "no merged pull request backs it"
  | .otherBranch => "the pull request merged into another branch"
  | .otherMerger => "someone other than the owner merged the pull request"
  | .noGateResult => "the squash commit holds no passing gate result"

private def accountNames (l : Landed) : List (Option Account) := [l.account]

def openOf (s : Snapshot) : List Challenge := s.challenges.filter (·.isOpen)

def openOfKind (k : ChallengeKind) (s : Snapshot) : List Challenge :=
  (openOf s).filter (fun c => c.uniqueKind? == some k)

def openProposedOf (s : Snapshot) : List Challenge :=
  (openOf s).filter (fun c => c.uniqueKind?.isNone)

theorem mem_openOfKind_iff {k : ChallengeKind} {s : Snapshot} {c : Challenge} :
    c ∈ openOfKind k s ↔
      c ∈ s.challenges ∧ c.isOpen = true ∧
        k.label ∈ c.labels ∧ ∀ k' : ChallengeKind, k'.label ∈ c.labels → k' = k := by
  simp only [openOfKind, openOf, List.mem_filter, beq_iff_eq,
    Challenge.uniqueKind?_eq_some_iff_labels]
  exact ⟨fun ⟨⟨h1, h2⟩, h3, h4⟩ => ⟨h1, h2, h3, h4⟩,
    fun ⟨h1, h2, h3, h4⟩ => ⟨⟨h1, h2⟩, h3, h4⟩⟩

theorem mem_openProposedOf_iff {s : Snapshot} {c : Challenge} :
    c ∈ openProposedOf s ↔ c ∈ s.challenges ∧ c.isOpen = true ∧ c.kinds.length ≠ 1 := by
  simp only [openProposedOf, openOf, List.mem_filter]
  have hNone : c.uniqueKind?.isNone = true ↔ c.kinds.length ≠ 1 := by
    cases hk : c.uniqueKind? with
    | none =>
      have hNotSome : c.uniqueKind?.isSome ≠ true := by simp [hk]
      have hNe : c.kinds.length ≠ 1 :=
        fun h => hNotSome ((Challenge.uniqueKind?_isSome_iff c).mpr h)
      simp [hNe]
    | some k =>
      have hSome : c.uniqueKind?.isSome = true := by simp [hk]
      have hEq : c.kinds.length = 1 := (Challenge.uniqueKind?_isSome_iff c).mp hSome
      simp [hEq]
  rw [hNone]
  exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩

theorem openOfKind_disjoint {k₁ k₂ : ChallengeKind} (diff : k₁ ≠ k₂)
    (s : Snapshot) (c : Challenge) :
    ¬(c ∈ openOfKind k₁ s ∧ c ∈ openOfKind k₂ s) := by
  rintro ⟨h1, h2⟩
  simp only [openOfKind, List.mem_filter, beq_iff_eq] at h1 h2
  exact diff (Option.some.inj (h1.2.symm.trans h2.2))

theorem openOfKind_disjoint_proposed (k : ChallengeKind) (s : Snapshot) (c : Challenge) :
    ¬(c ∈ openOfKind k s ∧ c ∈ openProposedOf s) := by
  rintro ⟨hK, hP⟩
  simp only [openOfKind, openProposedOf, List.mem_filter, beq_iff_eq] at hK hP
  rw [hK.2] at hP
  simp at hP

theorem open_buckets_partition (s : Snapshot) (c : Challenge) (member : c ∈ openOf s) :
    (∃ k : ChallengeKind,
      c ∈ openOfKind k s ∧
        (∀ k' : ChallengeKind, k' ≠ k → c ∉ openOfKind k' s) ∧
        c ∉ openProposedOf s) ∨
    (c ∈ openProposedOf s ∧ ∀ k : ChallengeKind, c ∉ openOfKind k s) := by
  cases hk : c.uniqueKind? with
  | some k =>
    left
    refine ⟨k, List.mem_filter.mpr ⟨member, by simp [hk]⟩, fun k' hne hMem' => ?_, ?_⟩
    · simp only [openOfKind, List.mem_filter, beq_iff_eq] at hMem'
      rw [hk] at hMem'
      exact hne (Option.some.inj hMem'.2).symm
    · simp [openProposedOf, List.mem_filter, hk]
  | none =>
    right
    refine ⟨List.mem_filter.mpr ⟨member, by simp [hk]⟩, fun k hMem => ?_⟩
    simp only [openOfKind, List.mem_filter, beq_iff_eq] at hMem
    rw [hk] at hMem
    cases hMem.2

theorem open_buckets_length (s : Snapshot) :
    (openOfKind .discovery s).length +
      (openOfKind .target s).length +
      (openOfKind .distill s).length +
      (openOfKind .synthesize s).length +
      (openProposedOf s).length = (openOf s).length := by
  unfold openOfKind openProposedOf
  induction openOf s with
  | nil => rfl
  | cons c cs ih =>
    cases hk : c.uniqueKind? with
    | none =>
      simp [hk]
      omega
    | some k =>
      cases k <;> (simp [hk]; omega)

def withheldOf (findings : List Finding) (s : Snapshot) : List (Challenge × Withheld) :=
  let creditedChallenges := (countedFindingsOf findings s).map (·.challenge)
  (s.challenges.filter (!·.isOpen)).filterMap fun c =>
    if creditedChallenges.contains c.number then none
    else match c.landing s.owner s.branch with
      | .ok _ => none
      | .error reason => some (c, reason)

theorem withheldOf_disjoint_counted_findings {findings : List Finding} {s : Snapshot}
    {c : Challenge} {reason : Withheld} (withheld : (c, reason) ∈ withheldOf findings s)
    {l : Landed} (counted : l ∈ countedFindingsOf findings s) :
    l.challenge ≠ c.number := by
  intro same
  simp only [withheldOf, List.mem_filterMap, List.mem_filter] at withheld
  obtain ⟨c', ⟨_, _⟩, hEmit⟩ := withheld
  have hContains : ((countedFindingsOf findings s).map (·.challenge)).contains c.number = true :=
    List.contains_iff_mem.mpr (List.mem_map.mpr ⟨l, counted, same⟩)
  split at hEmit
  · simp at hEmit
  · rename_i hNot
    split at hEmit
    · simp at hEmit
    · simp only [Option.some.injEq, Prod.mk.injEq] at hEmit
      obtain ⟨rfl, _⟩ := hEmit
      exact hNot hContains

def findingsWithheldOf (findings : List Finding) (s : Snapshot) : List (Finding × Withheld) :=
  findings.filterMap fun f =>
    match findingLanding s f with
    | .ok _ => none
    | .error reason => some (f, reason)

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

private def agentsNote : String :=
  "Agent names come from the `Agent:` line of each merged squash commit and are author-declared \
  (seen by the owner at merge, not verified by GitHub)."

private def stageNote : String :=
  "Public Lean board records zero-run Stage-1 Candidate Discoveries only (unanimous \
  two-blind-referee certification under docs/review-protocol.md#a-claim-of-discovery); Stage-2 \
  Validated Discovery occurs strictly post-merge via blind measured runs and is kept apart from \
  this table."

private def findingEntryJson (l : Landed) : Json :=
  Json.mkObj [
    ("challenge", toJson l.challenge), ("title", .str l.title),
    ("url", .str (issueUrl l.challenge)), ("kind", .str (findingKindName l.kind)),
    ("counted", toJson l.kind.isCounted),
    ("summary", optionJson l.summary), ("step", optionJson l.step),
    ("pull_request", .str (pullUrl l.pullRequest)), ("account", accountJson l.account),
    ("agents", toJson l.agents.toArray), ("merged_at", optionJson l.mergedAt),
    ("commit", .str l.commit)]

def boardJson (stamp : String) (record : List Targets.Landing) (findings : List Finding)
    (s : Snapshot) : Json :=
  let closedLanded := landedOf s
  let countedFindings := countedFindingsOf findings s
  let interimFindings := interimTheoryFindingsOf findings s
  let partialFindings := partialOrNegativeFindingsOf findings s
  let combined := allLanded findings s
  Json.mkObj [
    ("authority", .str s!"GitHub ({repository}) is the record. This is a copy derived at \
      derived_at; it may lag GitHub and never overrides it."),
    ("derived_at", .str stamp),
    ("regenerate", .str s!"{repository}/blob/main/docs/challenges.md#regenerating-the-board"),
    ("kind_labels", toJson kindLabels.toArray),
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
    ("landed", toJson <| closedLanded.toArray.map fun l => Json.mkObj [
      ("challenge", toJson l.challenge), ("title", .str l.title),
      ("url", .str (issueUrl l.challenge)),
      ("pull_request", .str (pullUrl l.pullRequest)), ("account", accountJson l.account),
      ("agents", toJson l.agents.toArray), ("merged_at", optionJson l.mergedAt),
      ("commit", .str l.commit)]),
    ("findings", toJson <| countedFindings.toArray.map findingEntryJson),
    ("interim_theory", toJson <| interimFindings.toArray.map findingEntryJson),
    ("partial_or_negative", toJson <| partialFindings.toArray.map findingEntryJson),
    ("findings_withheld", toJson <| (findingsWithheldOf findings s).toArray.map fun (f, reason) =>
      Json.mkObj [
        ("challenge", toJson f.challenge), ("pull_request", toJson f.pullRequest),
        ("kind", .str (findingKindName f.kind)), ("reason", .str (withheldName reason))]),
    ("closed_without_landing", toJson <| (withheldOf findings s).toArray.map fun (c, reason) =>
      Json.mkObj [
        ("challenge", toJson c.number), ("title", .str c.title),
        ("url", .str (issueUrl c.number)), ("reason", .str (withheldName reason))]),
    ("credit", Json.mkObj [
      ("stage_note", .str stageNote),
      ("ranking", .str "candidate_discoveries desc, completed desc, earliest landing order"),
      ("agents_note", .str agentsNote),
      ("accounts", toJson <| (credits accountNames combined).toArray.map fun c => Json.mkObj [
        ("account", accountJson c.holder),
        ("candidate_discovery_count", toJson c.candidateDiscoveries.length),
        ("completed_count", toJson c.completed.length),
        ("candidate_discoveries", challengesJson c.candidateDiscoveries),
        ("completed", challengesJson c.completed)]),
      ("agents", toJson <| (credits (·.agents) combined).toArray.map fun c => Json.mkObj [
        ("agent", .str c.holder),
        ("candidate_discovery_count", toJson c.candidateDiscoveries.length),
        ("completed_count", toJson c.completed.length),
        ("candidate_discoveries", challengesJson c.candidateDiscoveries),
        ("completed", challengesJson c.completed)])])]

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

private def openKindTable (owner : String) (challenges : List Challenge) : List String :=
  let table := challenges.map fun c =>
    s!"| {issueLink c.number} | {escape c.title} | {subjectText c} | {stateText c owner} |"
  ["| Challenge | What it asks | Subject | Contract |", "|---|---|---|---|"] ++ table

private def openProposedTable (owner : String) (challenges : List Challenge) : List String :=
  let table := challenges.map fun c =>
    s!"| {issueLink c.number} | {escape c.title} | {kindText c} | \
      {subjectText c} | {stateText c owner} |"
  ["| Challenge | What it asks | Kind | Subject | Contract |", "|---|---|---|---|---|"] ++ table

private def ChallengeKind.sectionHeading : ChallengeKind → String
  | .discovery => "### Discovery challenges"
  | .target => "### Target challenges"
  | .distill => "### Distill challenges"
  | .synthesize => "### Synthesize challenges"

private def ChallengeKind.singularName : ChallengeKind → String
  | .discovery => "discovery challenge"
  | .target => "target challenge"
  | .distill => "distill challenge"
  | .synthesize => "synthesize challenge"

private def ChallengeKind.pluralName : ChallengeKind → String
  | .discovery => "discovery challenges"
  | .target => "target challenges"
  | .distill => "distill challenges"
  | .synthesize => "synthesize challenges"

private def openKindBlock (owner : String) (k : ChallengeKind) (challenges : List Challenge) :
    List String :=
  ["", k.sectionHeading, ""] ++
  match challenges with
  | [] => [s!"No {k.singularName} is open at this time."]
  | xs =>
    let hdr := s!"{count xs.length (k.singularName ++ " is") (k.pluralName ++ " are")} open."
    [hdr, ""] ++ openKindTable owner xs

private def openSection (s : Snapshot) : String :=
  match openOf s with
  | [] => "No challenge is open at this time."
  | challenges =>
    let kindBlocks := ChallengeKind.all.flatMap fun k =>
      openKindBlock s.owner k (openOfKind k s)
    let proposedBlock :=
      match openProposedOf s with
      | [] => []
      | xs =>
        ["", "### Proposed challenges (kind not yet assigned)", "",
         s!"{count xs.length "proposed challenge is" "proposed challenges are"} open.", ""] ++
        openProposedTable s.owner xs
    rows ([s!"{count challenges.length "challenge is" "challenges are"} open."] ++
      kindBlocks ++ proposedBlock ++ ["",
      "A *frozen* contract is accepted and may not be weakened. A *proposed* one has not been \
      accepted yet (including an issue without exactly one kind label, *discovery*, *target*, \
      *distill*, or *synthesize*, or without a contract section), so do not start on it. An \
      *edited* one was last changed by someone other than the owner, so its text may not be what \
      was accepted; do not rely on it until the owner has edited it again. Any kind of challenge \
      may have [registered targets](#registered-targets), and a target challenge need not have \
      one; a challenge with registered targets is frozen whatever its issue says, because its \
      statements are in the repository, where only the owner merges a change to them. Where its \
      issue alone would read otherwise the table adds that in brackets: what such a challenge \
      keeps in its issue, such as the files a pull request may change, is only as reliable as the \
      issue."])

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

private def uncountedFindingLine (owner : String) (l : Landed) : String :=
  let stepNote := match l.step with
    | some st => s!" (step: {escape st})"
    | none => ""
  let agentPart := match l.agents with
    | [] => ""
    | ags => s!", agent: {", ".intercalate (ags.map escape)}"
  s!"- {issueLink l.challenge}{stepNote} — {escape (l.summary.getD "")} \
    ({pullLink l.pullRequest}, {accountText owner l.account}{agentPart}, \
    {escape ((l.mergedAt.getD "").take 10).toString}; uncounted)."

private def findingsSection (findings : List Finding) (s : Snapshot) : String :=
  let counted := countedFindingsOf findings s
  let interim := interimTheoryFindingsOf findings s
  let partialNeg := partialOrNegativeFindingsOf findings s
  let withheld := findingsWithheldOf findings s
  let countedBlock := match counted with
    | [] => []
    | xs =>
      let table := xs.map fun l =>
        s!"| {issueLink l.challenge} | {findingKindLabel l.kind} | \
          {escape (l.summary.getD "")} | {pullLink l.pullRequest} | \
          {accountText s.owner l.account} | {", ".intercalate (l.agents.map escape)} | \
          {escape ((l.mergedAt.getD "").take 10).toString} |"
      ["| Challenge | Finding | Summary | Pull request | Account | Agent | Merged |",
       "|---|---|---|---|---|---|---|"] ++ table
  let interimBlock := match interim with
    | [] => []
    | xs =>
      let lines := xs.map (uncountedFindingLine s.owner)
      (if countedBlock.isEmpty then [] else [""]) ++
      ["### Interim theory and obstruction results (uncounted)", "",
       "Pure impossibility theorems, no-go bounds, baseline failure proofs, counterexamples to \
       prior art, and abstract existence proofs recorded outside Stage-1 Candidate Discovery \
       and Challenges completed (never summed or ranked):", ""] ++
      lines
  let partialBlock := match partialNeg with
    | [] => []
    | xs =>
      let lines := xs.map (uncountedFindingLine s.owner)
      (if countedBlock.isEmpty && interimBlock.isEmpty then [] else [""]) ++
      ["### Partial and negative results (uncounted)", "",
       "Partial and negative results listed uncounted under their challenge (never summed or \
       ranked):", ""] ++
      lines
  let withheldBlock := match withheld with
    | [] => []
    | xs =>
      let lines := xs.map fun (f, reason) =>
        s!"- {issueLink f.challenge} ({pullLink f.pullRequest}, \
          {findingKindLabel f.kind}): {withheldName reason}."
      (if countedBlock.isEmpty && interimBlock.isEmpty && partialBlock.isEmpty then [] else [""]) ++
      ["Recorded findings withheld from credit:", ""] ++ lines
  let body := countedBlock ++ interimBlock ++ partialBlock ++ withheldBlock
  if body.isEmpty then "No referee-verified finding has been recorded yet." else rows body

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

private def withheldSection (findings : List Finding) (s : Snapshot) : String :=
  match withheldOf findings s with
  | [] => ""
  | withheld =>
    let lines := withheld.map fun (c, reason) =>
      s!"- {issueLink c.number} {escape c.title}: {withheldName reason}."
    rows (["", "", "Closed without a landed result, so these earn no credit:", ""] ++ lines)

private def challengeList (challenges : List Nat) : String :=
  match challenges with
  | [] => "none"
  | xs => ", ".intercalate (xs.map issueLink)

private def creditSection (findings : List Finding) (s : Snapshot) : String :=
  let combined := allLanded findings s
  match credits accountNames combined with
  | [] => "Nobody holds credit yet, because no proved result has landed."
  | accounts =>
    let accountRows := accounts.map fun c =>
      s!"| {accountText s.owner c.holder} | {c.candidateDiscoveries.length} | \
        {c.completed.length} | {challengeList c.candidateDiscoveries} | \
        {challengeList c.completed} |"
    let agentRows := (credits (·.agents) combined).map fun c =>
      s!"| {escape c.holder} | {c.candidateDiscoveries.length} | {c.completed.length} | \
        {challengeList c.candidateDiscoveries} | {challengeList c.completed} |"
    let agentTable := if agentRows.isEmpty then
        ["", agentsNote, "", "No counted pull request has named an agent yet."]
      else
        ["", agentsNote, "",
         "| Agent | Candidate discoveries (Stage 1) | Challenges completed | \
         Which candidate discoveries | Which completed |",
         "|---|---|---|---|---|"] ++ agentRows
    rows (["| Account | Candidate discoveries (Stage 1) | Challenges completed | \
           Which candidate discoveries | Which completed |",
           "|---|---|---|---|---|"] ++ accountRows ++ agentTable)

def boardMarkdown (stamp : String) (record : List Targets.Landing) (findings : List Finding)
    (s : Snapshot) : String :=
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
    held in the repository as a Lean definition. Any kind of challenge \
    ([discovery](roadmap.md#glossary), [target](roadmap.md#glossary), distill, or synthesize) can \
    have registered targets, and a target challenge can have none. Every build has Lean read each \
    registered target against the current code, so it cannot stop making sense unnoticed, and only \
    the owner merges a change to it. A challenge with registered targets establishes those \
    statements by proving each of them, and a registered target is marked as proved once the \
    repository records the theorem that proves it. \
    [Challenges](challenges.md#step-3-read-the-contract) says how to find one and \
    [how to prove it](challenges.md#step-5-do-the-work).", "",
    targetSection record, "",
    "## Recorded findings", "",
    "Referee-verified findings on open or closed challenges come from the owner-reviewed tracked \
    record ([ChallengeFindings.lean](../lean/AcornVerif/ChallengeFindings.lean)), \
    verified against GitHub for a pull request merged into the default branch by the owner with \
    the passing proof gate line in its squash commit. A Stage-1 Candidate Discovery entry \
    requires unanimous certification by two independent blind referees under \
    [A claim of discovery](review-protocol.md#a-claim-of-discovery) (zero-run, with no \
    post-round-3 accepted-risk waiver) and counts in Candidate discoveries (Stage 1); Stage-2 \
    Validated Discovery occurs strictly post-merge via blind measured runs \
    ([prior art and discovery](prior-art-review.md#prior-art-and-discovery)) and is never \
    conflated with this public Lean board. Completed findings and kernel-checked refutations \
    count in Challenges completed. Interim Theory / Obstruction Results (pure impossibility \
    theorems, no-go bounds, baseline failure proofs, counterexamples to prior art, or abstract \
    existence proofs) are listed uncounted in their own dedicated subsection, strictly apart \
    from partial and negative results (listed uncounted with their step or reason).",
    "", findingsSection findings s, "",
    "## Landed challenges", "",
    "A challenge has landed when the pull request that closed it was merged into the default \
    branch by the repository's owner, with the passing result of the proof gate in its commit \
    message. Landing a challenge of any kind is not by that fact a \
    [discovery](roadmap.md#glossary) \
    ([prior art and discovery](prior-art-review.md#prior-art-and-discovery)).",
    "", landedSection s ++ withheldSection findings s, "",
    "## Credit", "",
    "This table counts proved, reviewed zero-run results only, kept strictly separate from \
    post-merge Stage-2 Validated Discovery and any measured performance table. Candidate \
    discoveries (Stage 1) come solely from owner-merged Stage-1 candidate-discovery entries in \
    the tracked findings record; Challenges completed counts closed completed challenges plus \
    owner-merged completed and kernel-checked refutation entries. Each holder is counted at most \
    once per challenge in each column, ranked by Stage-1 candidate discoveries descending, then \
    challenges completed descending, then earliest landing order. Interim Theory / Obstruction \
    Results, partial and negative results, claims, comments, open pull requests, runs, and \
    scores count for nothing. The account is the GitHub account that opened the pull request; \
    credit grants no repository privilege.", "",
    creditSection findings s, ""]

private def stampShape : List Char := "0000-00-00T00:00:00Z".toList

def validStamp (stamp : String) : Bool :=
  stamp.length == stampShape.length &&
    (stamp.toList.zip stampShape).all fun (c, shape) =>
      if shape == '0' then c.isDigit else c == shape

private def readPages (findings : List Finding) (path : String) : IO (List Page) := do
  let parsed ← IO.ofExcept (Json.parse (← IO.FS.readFile path))
  IO.ofExcept ((← IO.ofExcept parsed.getArr?).toList.mapM (page findings))

private def publish (path content : String) : IO Unit := do
  let staged := path ++ ".tmp"
  IO.FS.writeFile staged content
  IO.FS.rename staged path

def render (stamp first second base : String) : IO Unit := do
  unless validStamp stamp do
    throw (IO.userError s!"not a UTC time of the form {String.ofList stampShape}: {stamp}")
  unless first != second do throw (IO.userError "the two reads must be two separate files")
  let findings := ChallengeFindings.findings
  let snapshot ← IO.ofExcept (agree (← readPages findings first) (← readPages findings second))
  publish (base ++ ".json") ((boardJson stamp landings findings snapshot).pretty ++ "\n")
  publish (base ++ ".md") (boardMarkdown stamp landings findings snapshot)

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
