module

public import Lean
public import AcornTools.Artifacts
public import AcornTools.Boundary.Departures.Blessed

@[expose] public section

namespace AcornDepartureAudit.Candidates
open Lean

structure CandidateDeparture where
  key : String
  module : Name
  dataTypes : List Name
  rationale : String
  replacement : String

def manifests : List CandidateDeparture := []

def isBlank (s : String) : Bool :=
  s.toList.all fun c => c == ' ' || c == '\t' || c == '\n' || c == '\r'

def hasDupNames : List Name → Bool
  | [] => false
  | head :: tail => AcornArtifacts.nameIn tail head || hasDupNames tail

def isCandidateModuleAllowed (mod : Name) : Bool :=
  AcornArtifacts.nameIsPrefixOf `Acorn.Handcrafted mod &&
    !AcornArtifacts.nameEq mod `Acorn.Handcrafted &&
    !AcornArtifacts.nameIn (Blessed.modules.map Prod.fst) mod

def validateCandidates (candidates : List CandidateDeparture)
    (typeOwner : Name → Option Name) : Except String Unit := do
  let mut seenKeys : List String := []
  for candidate in candidates do
    if isBlank candidate.key then
      throw "candidate departure key must be non-empty"
    if seenKeys.contains candidate.key then
      throw s!"duplicate candidate departure key {candidate.key}"
    seenKeys := candidate.key :: seenKeys
    if Blessed.keys.contains candidate.key then
      throw s!"candidate departure key collides with blessed register: {candidate.key}"
    if isBlank candidate.rationale then
      throw s!"candidate departure {candidate.key} omits rationale"
    if isBlank candidate.replacement then
      throw s!"candidate departure {candidate.key} omits replacement"
    unless isCandidateModuleAllowed candidate.module do
      throw s!"candidate departure {candidate.key} targets forbidden or blessed module"
    if hasDupNames candidate.dataTypes then
      throw s!"candidate departure {candidate.key} lists duplicate data types"
    for ty in candidate.dataTypes do
      match typeOwner ty with
      | some owner =>
        unless AcornArtifacts.nameEq owner candidate.module do
          throw s!"candidate departure {candidate.key} declares unowned data type"
      | none =>
        throw s!"candidate departure {candidate.key} declares unknown data type"

def candidateModules (candidates : List CandidateDeparture) : List Name :=
  candidates.foldl (fun acc c =>
    if AcornArtifacts.nameIn acc c.module then acc else acc ++ [c.module]) []

def candidateTypesFor (candidates : List CandidateDeparture) (mod : Name) : List Name :=
  (candidates.filter fun c => AcornArtifacts.nameEq c.module mod).flatMap (·.dataTypes)

private def sampleValidCandidate : CandidateDeparture :=
  { key := "C1"
    module := `Acorn.Handcrafted.Experiment
    dataTypes := [`Acorn.Handcrafted.ExperimentState]
    rationale := "bounded experimental trial outside core learned path"
    replacement := "replace with learned state representation under prospective review" }

private def sampleTypeOwner (ty : Name) : Option Name :=
  if AcornArtifacts.nameEq ty `Acorn.Handcrafted.ExperimentState then
    some `Acorn.Handcrafted.Experiment
  else if AcornArtifacts.nameEq ty `Acorn.Arithmetic.OtherState then
    some `Acorn.Arithmetic
  else
    none

private theorem selfCheck_candidates_admitted :
    (validateCandidates manifests (fun _ => none)).isOk = true ∧
    (validateCandidates [sampleValidCandidate] sampleTypeOwner).isOk = true ∧
    isCandidateModuleAllowed `Acorn.Handcrafted.Experiment = true := by
  decide

private theorem selfCheck_candidates_refused :
    (validateCandidates [{ sampleValidCandidate with key := "D1" }]
      sampleTypeOwner).isOk = false ∧
    (validateCandidates [{ sampleValidCandidate with key := "D8" }]
      sampleTypeOwner).isOk = false ∧
    (validateCandidates [{ sampleValidCandidate with key := "" }]
      sampleTypeOwner).isOk = false ∧
    (validateCandidates [{ sampleValidCandidate with key := "   " }]
      sampleTypeOwner).isOk = false ∧
    (validateCandidates [{ sampleValidCandidate with rationale := "" }]
      sampleTypeOwner).isOk = false ∧
    (validateCandidates [{ sampleValidCandidate with replacement := "" }]
      sampleTypeOwner).isOk = false ∧
    (validateCandidates [{ sampleValidCandidate with replacement := " \t\n" }]
      sampleTypeOwner).isOk = false ∧
    (validateCandidates [sampleValidCandidate, sampleValidCandidate]
      sampleTypeOwner).isOk = false ∧
    (validateCandidates [{ sampleValidCandidate with
      module := `Acorn.Arithmetic, dataTypes := [] }] sampleTypeOwner).isOk = false ∧
    (validateCandidates [{ sampleValidCandidate with
      module := `Acorn.Host.Runner, dataTypes := [] }] sampleTypeOwner).isOk = false ∧
    (validateCandidates [{ sampleValidCandidate with
      module := `Acorn.Handcrafted, dataTypes := [] }] sampleTypeOwner).isOk = false ∧
    (validateCandidates [{ sampleValidCandidate with
      module := `Acorn.Handcrafted.Agent, dataTypes := [] }] sampleTypeOwner).isOk = false ∧
    (validateCandidates [{ sampleValidCandidate with
      dataTypes := [`Acorn.Arithmetic.OtherState] }] sampleTypeOwner).isOk = false ∧
    (validateCandidates [{ sampleValidCandidate with
      dataTypes := [`Acorn.Handcrafted.MissingState] }] sampleTypeOwner).isOk = false ∧
    (validateCandidates [{ sampleValidCandidate with
      dataTypes := [`Acorn.Handcrafted.ExperimentState, `Acorn.Handcrafted.ExperimentState] }]
      sampleTypeOwner).isOk = false := by
  decide

end AcornDepartureAudit.Candidates
