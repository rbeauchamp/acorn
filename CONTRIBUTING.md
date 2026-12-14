# Contributing

Questions, research criticism, documentation improvements and code contributions
are welcome, including from AI agents directed by contributors. Start a thread in
[GitHub Discussions](https://github.com/rbeauchamp/acorn/discussions) for
open-ended questions, conjectures, statement ideas or research criticism, or open
an [issue](https://github.com/rbeauchamp/acorn/issues) using the
[issue templates](.github/ISSUE_TEMPLATE) (or a blank issue for a question) with
the question or problem and links to the relevant text, equation or source; see
[SUPPORT](SUPPORT.md) for where to ask questions and what to include. You do
not need a proposed fix or Lean expertise to report something unclear.

For a substantial implementation or empirical study, discuss the research need
and scope before starting. For a focused code change, explain its intended
semantics, assumptions and implementation owner in the pull request. Participation
is governed by the [Code of Conduct](CODE_OF_CONDUCT.md); use
[SECURITY](SECURITY.md) for private vulnerability reports.

## Working on code and proofs

[AGENTS](AGENTS.md) is the engineering and review policy: proof-first correctness,
learned-only boundaries, prior-art admission, and delivery requirements. Follow
its [review and delivery](AGENTS.md#review-and-delivery) section for checks,
signed commits and the review an author runs; the
[review protocol](docs/review-protocol.md) says which review decides when work
is complete. The shipped skills under .agents/skills
provide the review workflow, proof-specific questions and how the
[Regula audit](docs/verification.md#regula-audit) and its sharded
[decision contracts](docs/verification.md#decision-contracts) apply to writing Lean.

Follow the single-source [documentation map](README.md#documentation-map) when
updating documentation: keep each topic in its one owning guide under `docs/`,
open every guide and decision record with a warm, jargon-free plain-English
overview connected to [MISSION.md](MISSION.md), OaK, and the Alberta Plan, and
route durable architectural or contract forks, rejected alternatives, and
retired negative-knowledge lessons to [docs/adr/](docs/adr/README.md) rather
than stuffing decision histories or date logs into `docs/design.md`,
`docs/verification.md`, or `docs/prior-art-review.md` (durable owner-level
governance decisions stay in [docs/adr/](docs/adr/README.md), immutable studies
stay under `docs/studies/`, and routine edit and confirmation history stay in
Git; retired *lean/AcornVerif/Intent/OwnersLog.lean* is preserved in Git history
per [ADR-0010](docs/adr/0010-retire-owners-log-and-keep-formal-intent-checks.md)).

For each change, explain the intended behavior, its implementation and proof
owners, and any assumptions in the PR, whose description keeps the sections of
the [pull request template](.github/pull_request_template.md). On supported
merge-gate platforms (`Darwin-arm64` and `Linux-x86_64`), provision the pinned
dependencies once with `./scripts/gate.sh provision` (or follow manual
provisioning in [platform setup](docs/verification.md#platform-setup) on other
hosts), then run `./scripts/verify.sh` from the checkout and report its actual
result and material limits. The merge gate,
`./scripts/gate.sh`, which the no-mistakes pipeline runs before a pull request
opens, also requires the [Regula audit](docs/verification.md#regula-audit),
lean-intent's three checks (implementation, required-theorems, and
strict execution) of Acorn's intent records,
the check that the declarations a pinned [registered target](docs/roadmap.md#glossary) reads are unchanged, and the
pinned `no-comments` ratchet check. When a pull
request is opened or reopened and at every push to it, from a branch of the
repository or of a fork, GitHub runs the gate on its head commit and shows the
job's result on the pull request. Neither the absence of a run of that job nor a
failed run is by itself the result of a check: the
[verification guide](docs/verification.md#build-and-source-inventory) names the
cases in which GitHub starts no run and says how to read a run's ending.

Pull requests are squash-merged: the PR title becomes the commit header on main
and the PR body its message. Title each PR as a
[Conventional Commits](https://www.conventionalcommits.org/en/v1.0.0/) header,
`type(scope)!: summary`, with the type one of feat, fix, docs, refactor, perf,
test, build, ci, chore or revert. The scope is optional text without parentheses;
the optional `!` marks a breaking change, which also carries a
`BREAKING CHANGE:` footer in the body. The no-mistakes pipeline drafts each
title in this form, and the [PR title check](.github/workflows/pr-title.yml)
runs automatically on pull requests (as well as by manual dispatch) and rejects
any other title.
Releases follow [Semantic Versioning](https://semver.org/): fix implies a patch
release, feat a minor release and a breaking change a major release, or a minor
release before 1.0.

## Review protocol

Acorn's [review protocol](docs/review-protocol.md) lives in its own file under
[CODEOWNERS](.github/CODEOWNERS). It governs every pull request and decides
when work is complete.

## Challenges for outside contributors and agents

[Challenges](docs/challenges.md) is the way in: what a challenge costs and pays,
step-by-step instructions an agent can follow, and how the
[challenge board](docs/challenge-board.md) credits what has landed. This section
states the rules those instructions rest on.

Pursuing [Acorn's mission](MISSION.md) here means formally proving that Acorn's
composed, executable agent achieves goals over a formally modelled class of big
worlds—and running that verified agent in the worlds it is meant for, where only
measured runs show how it does (the next paragraph). In Acorn, challenges are
the units of work that serve the mission, and each challenge states the theorem,
algorithm or contract to establish. Lean's kernel and the repository gate
(`./scripts/gate.sh`) decide whether a theorem is proved and whether the gate's
checks pass. A referee reads the pull request against the whole contract, the
list of files it may change included, which no check reads, and the
[review protocol](docs/review-protocol.md) decides when a challenge's pull request is
accepted. Landing a challenge of any kind is not by that fact a discovery: a
discovery is an executable algorithm or closed-loop algorithmic composition
nobody has published (pure impossibility or obstruction proofs sit outside
discovery as Interim Theory / Obstruction Results), and a challenge that
implements, repairs, or proves a published algorithm is prior-art work.
[Prior art and discovery](docs/prior-art-review.md#prior-art-and-discovery)
states these terms, the two-stage discovery lifecycle, and how work between them
is judged.

An Acorn challenge is accepted by a proof rather than a benchmark score because a
score measures a finite set of cases, while a theorem covers every world in the
class it states. A score on a fixed evaluation suite can be high without
showing that the agent learns or achieves goals in general; for example, an
audit of [ARC-AGI-3](https://docs.arcprize.org/)'s 25 public games found that
all 25 are reachable by non-intelligent strategies and 10 are solvable in a
single blind step (Liew, 2026,
[arXiv:2605.25931](https://arxiv.org/abs/2605.25931)). Running the agent in its
worlds ([ARC-AGI-3](https://docs.arcprize.org/) games or
[Microduck](https://github.com/pollen-robotics/microduck)) still
matters as a smoke test and demonstration, never acceptance evidence, and each
such run needs the owner's authorization ([running a program](#running-a-program)).
Measured runs of a verified agent in its worlds answer a second question, which
only they answer: whether it is the right agent, one that achieves goals in the
world it is meant for. Those measurements are the final indicator of whether it
is, and a running, live agent is what Acorn is for. In work on a change a run, a
smoke test or a diagnostic among them, is never evidence that the change is
right: no run or score accepts the change or chooses a bound, a goal or a
parameter, and none is taken as a proof that anything was learned. A measured
run also follows the protocol rules of [scientific evidence](#scientific-evidence).

Because [Acorn's mission](MISSION.md) requires discovering, implementing, and
coherently composing algorithms into a runnable agent, a challenge's theorem is
about an executable Acorn definition—the running algorithm or composed agent
itself. A proof that some algorithm merely exists, or an abstract theorem
unlinked to executable code in Acorn's agent, is not a challenge result, though
it may serve as a lemma. Proofs about that executable definition may use Lean's
standard classical axioms (propext, Quot.sound and Classical.choice, the
standard-logical profile enforced by the
[Regula audit](docs/verification.md#regula-audit), whose profile
`lean/lakefile.lean` states, and pinned for selected theorems by
`lean/AcornTools/AxiomPins/*.lean`), since the algorithm is explicit in the
running code (Lean's compiler refuses compiled code that reaches a noncomputable
declaration, and source admission in `lean/AcornTools/Boundary/Audit.lean` also
refuses `noncomputable` in executing modules, absorbing the check originally
proposed in [#132](https://github.com/rbeauchamp/acorn/issues/132)).

- **What a challenge is:** a GitHub issue labelled challenge
  ([glossary](docs/roadmap.md#glossary)) whose contract, the exact Lean theorem
  statement, algorithm requirement or decision contract to establish, is frozen
  and may not be weakened. All four kinds of challenge are held to one standard:
  what is claimed of the code is proved in Lean. Lean's kernel and
  `./scripts/gate.sh` decide whether a theorem is proved and whether the gate's
  checks pass, and a referee reads the pull request against the whole contract
  under the [review protocol](docs/review-protocol.md); runs of the agent in its worlds
  are demonstrations, not acceptance evidence. Measured, such runs answer the
  separate question of how a verified agent does in the world it is meant for.
- **Where a contract is frozen:** a theorem's statement may be frozen as a
  *registered target*, a Lean definition whose value is the statement, in a
  module under `lean/AcornVerif/Targets/`. Any kind of challenge can have
  registered targets, and a target challenge need not have one. Every build
  elaborates each registered target against the current definitions, so a
  statement cannot stop type-checking unnoticed.
  [CODEOWNERS](.github/CODEOWNERS) names the directory, so GitHub requests the
  owner's review on a ready-for-review pull request opened under another
  account that changes it (not on a draft pull request until marked ready, and
  not on a pull request opened under the owner's own account), and only the
  owner merges, so a change to a registered target is the owner's to make. A
  registered target fixes its own text: the definitions it names are outside
  the directory, and a challenge does not change them either. Where a pin file
  stands beside a frozen statement, the gate's frame check also refuses a
  change to the statement of a pinned theorem, or to the type or value of a
  pinned definition, among the declarations of the project's own modules that
  the frozen statement reaches, until the owner pins again
  (`lean/AcornTools/Frame.lean`). A theorem's proof is not part of the pin, so
  a change to a proof alone is not refused. Frame 2
  (`packages/acorn-contracts-verif/AcornContractsVerif/Targets/TrackBRung.frame`),
  below, is pinned in this way (as historical Frame 1 was before retirement).
  `AcornVerif.Targets.registry` ([challenges](docs/challenges.md#step-2-choose-a-challenge-whose-contract-is-frozen))
  lists the registered targets under each challenge's issue number. A part of a contract that is not a statement
  to prove, such as a change to a decision's kind or the list of files a pull
  request may change, is frozen in the issue, and so is the whole contract of
  a challenge with no registered target: there it is frozen while nobody but
  the owner has edited the issue last.
- **What a challenge's kind and subject are:** every accepted challenge carries
  exactly one kind label—`challenge:discovery`, `challenge:target`,
  `challenge:distill`, or `challenge:synthesize`—dividing work by what is
  produced rather than by who writes the statement (see
  [challenges](docs/challenges.md) for templates and Pareto consolidation):
  - A [*discovery challenge*](docs/roadmap.md#glossary) (`challenge:discovery`)
    asks for an algorithm or closed-loop algorithmic composition Acorn does not
    have, written as Lean code that runs, with its proof; its statement may be
    fixed in advance or left to the contributor. A discovery challenge asks for
    every proof a target challenge would, and for the runnable algorithm or
    composition as well. It is named for what the work looks for, not for what
    it finds: completing a challenge of any kind is not by that fact a
    discovery, implementing, repairing, or distilling a published algorithm
    remains prior-art work, and pure impossibility theorems remain Interim
    Theory / Obstruction Results
    ([prior art and discovery](docs/prior-art-review.md#prior-art-and-discovery)).
  - A [*target challenge*](docs/roadmap.md#glossary) (`challenge:target`) asks
    for the proof of a statement that is fixed before work starts and is about
    what exists. Any kind of challenge can have registered targets, and a
    target challenge can have none (for example,
    [#174](https://github.com/rbeauchamp/acorn/issues/174) is an accepted
    challenge with no registered target).
  - A [*distillation challenge*](docs/roadmap.md#glossary) (`challenge:distill`)
    asks to extract a reusable verified core from a Layer-2
    [Pareto-frontier](docs/pareto-frontier.md) agent into Layer 1
    (`packages/acorn-primitives/`) behind a Layer-0 contract, or to simplify a
    primitive or retire a declared departure without regression.
  - A [*synthesis challenge*](docs/roadmap.md#glossary) (`challenge:synthesize`)
    asks to compose orthogonal verified primitives from
    `packages/acorn-primitives/` and non-dominated
    [Pareto-frontier](docs/pareto-frontier.md) entries into one dominating
    verified agent, or to consolidate and delete overlapping baseline
    mechanisms without regression.

  Four subject labels describe the area of work: `subject:proof` for proofs
  over executing definitions or mathematical models in `lean/AcornVerif/`,
  `subject:contract` for Regula decision contracts
  (`lean/Acorn/**/Decisions.lean`, `lean/AcornVerif/**/Decisions.lean`) and bounded
  host or gate checks, `subject:world` for spatial, kinematic and world-class
  specifications and proofs, and `subject:prior-art` for prior-art design
  passes, implementations and proofs. The first three accepted challenges
  ([#163](https://github.com/rbeauchamp/acorn/issues/163),
  [#174](https://github.com/rbeauchamp/acorn/issues/174) and
  [#132](https://github.com/rbeauchamp/acorn/issues/132), the first and last
  since closed without being completed) were starter target challenges with
  proof and contract subjects (`subject:proof` and
  `subject:contract`). [#135](https://github.com/rbeauchamp/acorn/issues/135)
  and [#134](https://github.com/rbeauchamp/acorn/issues/134) were checked and
  left unlabelled, with the reason recorded on each issue, until their
  contracts are exact: #135 must fix its slow-variation threshold and #134 its
  key matrix and feature-rank assumptions. Challenges that prove learning and
  goal-achievement results come with Acorn's research agenda, with no dates
  promised.
- **How to find one:** browse
  [open challenges](https://github.com/rbeauchamp/acorn/issues?q=is%3Aopen+label%3Achallenge),
  which are always current, or the [challenge board](docs/challenge-board.md),
  a dated copy; or run
  `gh issue list -R rbeauchamp/acorn --label challenge --state open --limit 1000`
  (the command stops silently at its limit, 30 if none is given; if it returns
  as many results as the limit, run it again with a larger one until it returns
  fewer).
- **How to prove a registered target:** write a theorem whose statement is the
  registered target, in a file the challenge names, and add an entry for it to
  the list in `lean/AcornVerif/Landings.lean`: the registered target's name,
  the theorem's name and the theorem. The entry compiles only when the theorem
  proves the statement the registry holds under that name (`statementOf`), so
  Lean's kernel, not a reader, decides that the registered target is proved.
  [Challenges](docs/challenges.md#step-5-do-the-work) shows both steps.
- **How to claim it:** open a pull request that closes the issue (`Closes #<id>.`
  in the description), or comment claim on the issue; a claim comment lapses
  after seven days without a pull request that passes the gate.
- **Refutations, interim theory, statement proposals and decompositions:** a
  kernel-checked refutation of a posted challenge statement that passes
  `./scripts/gate.sh` and the [review protocol](docs/review-protocol.md) is
  admitted and credited once in Challenges completed via
  `lean/AcornVerif/ChallengeFindings.lean`. Interim Theory / Obstruction Results
  (pure impossibility theorems, no-go bounds, baseline failure proofs,
  counterexamples to prior art, or abstract existence proofs) and partial or
  negative findings on an open challenge are listed in separate uncounted
  subsections without altering counted credit. Proposals for new challenge
  statements may be opened as ordinary issues; formal decomposition
  sub-challenges are not admitted at this time.
- **Files a challenge may touch:** modify only the modules and documents the
  challenge names (such as the modules that hold its proofs in `lean/Acorn/` or
  `lean/AcornVerif/`, the decision registries (`lean/Acorn/**/Decisions.lean` and
  `lean/AcornVerif/**/Decisions.lean`), or `docs/`). A challenge with
  registered targets also adds its entries to `lean/AcornVerif/Landings.lean`,
  and changes nothing under `lean/AcornVerif/Targets/` and no definition that a
  registered target names, which together are its contract. Record citations and
  decision rationale in the documentation destinations given in
  [AGENTS](AGENTS.md#learned-only-and-research-admission) and
  [review and delivery](AGENTS.md#review-and-delivery) rather than adding Lean
  comments under `.no-comments.json`. Files that make up Acorn's trusted base
  (`scripts/`, `lean/lakefile.lean`, `lean/lean-toolchain`,
  `lean/lake-manifest.json`, `packages/acorn-contracts-exec/`,
  `packages/acorn-contracts-verif/`, `packages/acorn-worlds/`,
  `packages/acorn-primitives/lakefile.toml`,
  `packages/acorn-primitives/lean-toolchain`,
  `packages/acorn-primitives/lake-manifest.json`,
  `packages/acorn-agent-v2/lakefile.toml`,
  `packages/acorn-agent-v2/lean-toolchain`,
  `packages/acorn-agent-v2/lake-manifest.json`,
  `lean/AcornTools/`, `lean/AcornTools.lean`,
  `lean/Bootstrap.lean`, `lean/os/`,
  `.no-mistakes.yaml`, `.no-comments.json`, `comment-ratchet.json`,
  `lean/no-comments.pin`, `lean/ci-packages.pin` and `.github/`), governance and policy files
  (`SECURITY.md`, `GOVERNANCE.md`, `AGENTS.md`, `CONTRIBUTING.md`, `MISSION.md`,
  `CODE_OF_CONDUCT.md`, `LICENSE` and `.agents/`), confirmed mission,
  architectural, intent, and departure contracts (`docs/mission-contract.md`,
  `docs/architectural-intent.md`, `docs/learned-only-binding.md`,
  `lean/AcornVerif/Intent/`, and `lean/AcornTools/Boundary/Departures/`),
  target, audit, and board
  files (`lean/AcornVerif/Targets/`, `lean/AcornVerif/Landings.lean`,
  `lean/AcornVerif/Landings/`, `lean/Acorn/Host/AuditPins.lean` and
  `lean/AcornVerif/ChallengeBoard.lean`),
  and the local viewer, zero-JS admission, and core telemetry boundary
  (`lean/Acorn/Host/Viewer/`, `lean/Acorn/Host/ZeroJs.lean`,
  `lean/Acorn/Host/Telemetry/` and `lean/NativeApp/Viewer.lean`) are listed in
  [CODEOWNERS](.github/CODEOWNERS),
  so GitHub requests the owner's review on a ready-for-review pull request
  opened under another account that changes them (not on a draft pull request
  until marked ready, and not on a pull request opened under the owner's own
  account), and only the owner's account, the one with write access, merges
  outside pull requests; do not touch them unless the challenge contract
  explicitly requires it. Governance, study, and referee documents under `docs/`
  (the [review protocol](docs/review-protocol.md),
  [prior-art review](docs/prior-art-review.md),
  [canonical referee prompt](docs/referee-prompt.md), all records under
  `docs/adr/`, and all studies and `docs/studies/autonomous-budget.json` under
  `docs/studies/`) and the tracked challenge findings record
  (`lean/AcornVerif/ChallengeFindings.lean`) are also the owner's:
  [CODEOWNERS](.github/CODEOWNERS) is the list of every such path, and a
  challenge does not touch a path it names unless its contract explicitly
  requires it.
- **Gate to pass:** every challenge pull request must pass `./scripts/gate.sh`
  ([merge gate](docs/verification.md#build-and-source-inventory)), keep the sections of the
  [pull request template](.github/pull_request_template.md), name its challenge
  with `Closes #<id>.` in the description, and paste the output of
  `./scripts/gate.sh` from the exact pull request head.

### Learned-state results and changes to the agent's learners

A result on learned agent state
([#295](https://github.com/rbeauchamp/acorn/issues/295), closed as superseded)
was stated in a fixed
frame (**Frame 1**, pinned-baseline single-seam Mode B).
[ADR-0005](docs/adr/0005-rung-1-withdrawal-and-frame-1-retirement.md) records
its durable negative-knowledge lessons, why Frame 1 was retired, and the referee
criteria carried forward into Frame 2 (verbatim historical Frame-1 guides remain
in Git history). Frame 1 is retired from the active build and preserved in Git history (former
*lean/AcornRung1Archive/Targets/LearnedState.lean* and
*lean/AcornRung1Archive/Targets/LearnedStateAcorn.lean*), and its former Frame-1
pin *lean/AcornVerif/Targets/LearnedStateAcorn.frame* was retired off the hot
gate in favor of the active Frame-2 pin
`packages/acorn-contracts-verif/AcornContractsVerif/Targets/TrackBRung.frame`.

- **What a Frame-1 submission added (historical):** a state mechanism, a family of worlds and a goal,
  and the choice of a standard configuration apart from the seed and the
  research profile, which is the primitive profile. It did not change the
  agent's learners, the way the agent chooses actions or the way it explores.
  A goal is two conditions on the run without its exploratory flags, one on the
  whole run and one on each step. The frame's verdict asks the first, and from
  some time on the second at every step at which the agent did not explore.
- **How a learner change landed under Frame 1 (historical):** separately, and first. It was its own pull
  request to the agent, which stated and proved what the change was for on its
  own terms and passed the same review and the same gate as any other
  contribution. Under the former Frame-1 pin, a change to the agent altered the
  type or value of definitions the frame pinned, so the frame check failed until
  the pin file was made again; a change to a pinned theorem's proof alone did
  not. Because the pin file lived in the owner's directory, the new pin came
  under the owner's review with the change, and the pull request merged only on
  the owner's word. Only then could
  a learned-state submission build its mechanism on the changed agent.
  Theorems already proved about the earlier agent had to be proved again for
  the new one, and a later result was compared against the changed agent, not
  against the agent as it stood before. Per
  [A claim of discovery](docs/review-protocol.md#a-claim-of-discovery), staging
  a prerequisite baseline-learner pull request specifically to supply a
  co-designed coupling interface for a subsequent submission still triggers the
  compositional anti-inflation gates (**C1–C4**).
- **Frame 2 (active co-designed compositional and whole-agent discovery):** submissions
  that introduce learned state, co-design two or more coupled subsystems, or introduce a competing
  whole-agent `Kernel.Agent` architecture do not reopen retired Frame 1 (`#295`). They
  use **Frame 2** (Track B / Mode A per
  [architectural intent](docs/architectural-intent.md) and
  [architectural foundation](docs/architecture-foundation.md)), whose Track-B
  target definitions are pinned on the hot gate by
  `packages/acorn-contracts-verif/AcornContractsVerif/Targets/TrackBRung.frame`
  (under owner-guarded `packages/acorn-contracts-verif/` in `.github/CODEOWNERS`,
  checked by `frame-check`), where all world
  classes, goals, resource contracts, and ablation comparators are
  contract-owned external agents evaluated through the outer `Kernel.World` /
  `Kernel.Agent` loop with full `Acorn.Departure` rules across the entire action
  path and zero internal store-overwrite hooks in author-editable step code.
- **What a complete Frame-1 result was (historical):** a proof of
  *AcornVerif.LearnedState.Acorn.Complete* for the submitted configuration,
  mechanism and task: the seven statements (a)–(g) listed in the retired
  Frame-1 guide (preserved in Git history; lessons summarized in
  [ADR-0005](docs/adr/0005-rung-1-withdrawal-and-frame-1-retirement.md)),
  from the agent's cold start, at every seed. It was necessary and not
  sufficient for a learned-state result. It certified that the goal the
  contributor wrote held of the run of the agent with the mechanism in every
  world of the family, at every seed, and that for each agent it was compared
  with, whichever rule or schedule that agent was given, and for each seed,
  there was a world of the family in which the goal failed of that agent's
  run. It did not certify that the agent's run differed from a compared run in
  every world of the family. Nor did it certify that the goal was a task
  anyone would pose: a complete result gave, of each compared agent, a world
  in which that agent's run, exploratory flags included, was the agent's own
  run at no seed (*AcornVerif.LearnedState.Result.separated*), and the frame
  admitted the goal whose condition asked only that the run, apart from its
  flags, be the agent's own at some seed (*AcornVerif.LearnedState.recognizer*).
  It went to a referee with the eight qualitative questions (C1–C8) from the
  retired Frame-1 check, and any submission proving fewer than all seven
  statements was recorded as partial with its assumptions stated.
- **What never landed under Frame 1 (historical):** the monolithic host plug-in
  plumbing tracked under [#320](https://github.com/rbeauchamp/acorn/issues/320)
  never landed before Frame 1 was retired, leaving zero complete Frame-1
  submissions ever achieved (the grid interface itself still leaves room for
  at least 32 mechanism words in every observation frame,
  `Acorn.Handcrafted.Grid.frame_room`). [#296](https://github.com/rbeauchamp/acorn/issues/296)
  and [#297](https://github.com/rbeauchamp/acorn/issues/297) bore on Frame 1
  and came ahead of #295 in the
  [roadmap](docs/roadmap.md#learned-agent-state-frame-1-retired-superseded-by-frame-2-and-or-1),
  and all four Frame-1 issues (#295, #296, #297, #320) are now closed
  ([ADR-0005](docs/adr/0005-rung-1-withdrawal-and-frame-1-retirement.md)): #296
  settled single-feature obstruction and causal-flip theorems for frozen *v0*,
  and #297 was closed with Rung 1. New learned-state work proceeds under
  Frame 2 and `Acorn.Wire` rather than retired Frame 1.
- **That the frame is not empty** was proved of a small agent of its own, not
  of Acorn's (these Frame-1 small-agent witness and refusal proofs were
  retired off the hot verification gate): retired
  *lean/AcornVerif/LearnedStateSmall.lean* proved all seven statements of it
  with one mechanism and one task (*AcornVerif.LearnedState.Small.inhabited*),
  and *lean/AcornVerif/LearnedStateRefusals.lean* proved that the same small
  agent with the same mechanism has no complete result on two variants of that
  task: one whose goal gains an alternative that a constant answer satisfies
  (*AcornVerif.LearnedState.Small.alternative_refused*), and one over the
  worlds in which the cue the mechanism holds is itself the answer
  (*AcornVerif.LearnedState.Small.remembered_refused*). Both are statements
  about that agent with that mechanism. Two general theorems refused a kind of
  result only under their hypotheses: no mechanism has a complete result on a
  task whose goal some agent that never explores, and whose output is a
  function of the current percept, meets at some seed in every world of the
  family (*AcornVerif.LearnedState.Result.history_free_refused*), and a
  mechanism has none on a task where, with that mechanism kept, stores fixed
  in advance meet the goal at some seed in every world of the family
  (*AcornVerif.LearnedState.fixed_stores_refused*).

### AI-generated contributions

Contributions written with or by AI agents and models are welcome across
challenges, proofs, contracts, code and documentation. Pointing an agent at
[AGENTS](AGENTS.md), this guide and an open challenge issue is an intended way
to contribute.

- **Responsibility:** the person directing the agent and submitting the issue or
  pull request is responsible for the contribution: confirming they have the
  right to submit it under the [MIT License](LICENSE), verifying citations and
  external claims against primary sources rather than submitting unverified
  model output, keeping within the challenge's frozen contract and touched
  files, and running `./scripts/gate.sh` locally before opening or updating a
  pull request.
- **Credit:** squash merges keep the human contributor's Git authorship on main,
  and the pull request description credits both the human contributor and the AI
  agent or model, the agent or model on a line of the form `Agent: <name>` (an
  author-declared name seen by the owner at merge, not verified by GitHub). The
  [challenge board](docs/challenge-board.md) keeps two counted zero-run
  columns—Candidate discoveries (Stage 1) (exclusively owner-reviewed
  `FindingKind.candidateDiscovery` entries in
  `lean/AcornVerif/ChallengeFindings.lean` backed by unanimous
  two-independent-blind-referee certification under
  [A claim of discovery](docs/review-protocol.md#a-claim-of-discovery) with no
  post-round-3 accepted-risk waiver, strictly distinct from post-merge blind
  Stage-2 Validated Discovery) and Challenges completed (closed completed
  challenges, completed findings and kernel-checked refutations), deduplicated
  to at most once per challenge per holder per column—and lists Interim Theory /
  Obstruction Results separately from partial or negative findings, both
  uncounted
  ([what the board counts](docs/challenges.md#what-the-board-counts)). It stays
  strictly separate from Stage-2 Validated Discovery and any measured
  performance table, counts no activity or theorem volume, and grants no
  repository privilege.
- **Acceptance:** every contribution is judged by Lean's kernel, the frozen
  theorem or decision contract, `./scripts/gate.sh` and the
  [review protocol](docs/review-protocol.md), never by trust in the author or the
  model. That protocol, and no statement of the author or the model, says when
  it is complete.

### Triage and response

Acorn is maintained by one owner ([@rbeauchamp](https://github.com/rbeauchamp))
and the organization's autonomous review and verification agents. To make sure
every promise is one that an organization of one owner and its agents can keep:

- **Who looks at new issues and pull requests, and how soon:** the organization's
  agents and the owner triage new issues and gate-passing pull requests with a
  target initial response within seven days, without promising 24/7 coverage or
  a fixed merge date. Pull requests that do not name an issue or challenge, omit
  the sections of the [pull request template](.github/pull_request_template.md),
  omit a passing `./scripts/gate.sh` result, weaken a frozen challenge contract,
  include fabricated or unverified citations, offer unauthorized agent or
  learner runs or unit tests as correctness evidence, or arrive as mass drive-by
  or duplicate submissions may be closed on triage with a note explaining what
  is needed to reopen.
- **How a challenge claim lapses:** as stated above under claiming, a
  contributor claims a challenge by opening a pull request with `Closes #<id>.`
  or by commenting claim on the issue; a claim comment lapses after seven days
  without an open pull request that passes `./scripts/gate.sh`, freeing the
  challenge for others. Multiple contributors or agents may work on an open
  challenge concurrently; the first pull request that preserves the frozen
  contract and passes `./scripts/gate.sh` and review merges.
- **Merge authority and trusted-base review:** outside pull requests are merged
  only on the owner's word. Only the owner's account has write access to merge,
  after running `./scripts/gate.sh` on the exact pull request head (and a blind
  specification read-back when a pull request introduces or edits a
  specification), and only once the review that the
  [review protocol](docs/review-protocol.md) gives the pull request, each referee's
  report, the short review or the validation pipeline's review, is clean on
  that head and for the title and description as they stand at the merge
  (read by its referee or reviewer, or discharged by the validation pipeline's
  pull request step and appendix without material post-pipeline claim edits for
  a pipeline-passed ordinary change). A change altering what the review protocol
  requires, allows, or rules out (including Discovery Gates **U1–U8** /
  **C1–C4**, two-blind-referee certification, review-trigger routing, reviewer
  independence, or any Bucket-1 boundary) merges only once the human owner has
  confirmed it, whereas non-substantive procedural clarifications altering
  nothing of what the protocol requires, allows, or rules out follow Bucket 2
  below. Under
  [ADR-0011](docs/adr/0011-mechanism-backed-autonomy-and-provenance-budget.md)
  and
  [ADR-0012](docs/adr/0012-competence-matched-governance-and-technical-stewardship.md),
  every path listed in [CODEOWNERS](.github/CODEOWNERS) retains **no autonomous
  "strictly tightening" carve-out** (zero self-authorization; greater technical
  capability never confers unilateral authority to waive Bucket-1 invariants,
  human intent confirmation, or independent review), remains subject to the
  **prior-ratified-rules evaluation invariant** (no pull request editing a
  checker, acceptance criterion, or review procedure can validate itself under
  its own weakened rules—every pull request is validated strictly under the
  previously ratified rules on `origin/main` and must preserve every Bucket-1
  invariant, process-audited directly against `origin/main` by the Technical
  Steward and Independent Adversarial Referee on `lean/AcornTools/**` and
  governance-doc edits because `./scripts/gate.sh` and CI build and execute
  PR-head `lean/AcornTools/**` binaries), and remains
  excluded from `"no_surface_fast_path"` in `.no-mistakes.yaml` so full
  `no-mistakes` LLM Review + LLM Verify always run. Apart from the narrow Tier-2
  operations under `/docs/studies/` authorized by `ADR-0011` (tripping the
  one-way `"status": "active"` -> `"status": "frozen"` emergency freeze switch
  in `docs/studies/autonomous-budget.json` on any governance breach, or adding
  paired referee-cleared `"standing_refereed_adr0011"` Band-2 pre-registration /
  verbatim results-closure files under `docs/studies/<slug>/` without mutating
  completed studies, or 7-gate Class-B dossiers under
  `docs/studies/class-b/<slug>/`, together with atomic
  `docs/studies/autonomous-budget.json` counter increments), every
  `.github/CODEOWNERS` path or governed Bucket-1 path/decision falls either
  into Bucket 2's closed allowlist below or, by **fail-closed default**, into
  Bucket 1 (Human Owner Only):
  - **Bucket 1 — Human Owner Only:** [MISSION.md](MISSION.md), confirmed system
    and mission contracts (`docs/mission-contract.md`,
    `docs/architectural-intent.md`, `lean/AcornVerif/Intent/**`, owner-owned
    admission of new `Acorn.Departure` entries in `docs/learned-only-binding.md`
    and `lean/AcornTools/Boundary/Departures/**`, Grade-3 knowledge-loss
    transitions, Stage-2 Default Baseline Promotion, or changing/relaxing
    plain-English owner commitments in `lean-intent` deliverables), the
    constitutional floor (weakening Band-1 zero-run proofs under
    `policy: forbid`, the tests-as-evidence ban, Band-3 blind world isolation,
    mandatory independent review, non-self-authorization, `.no-mistakes.yaml`,
    `.github/CODEOWNERS`, [SECURITY.md](SECURITY.md), `ADR-0007`/`ADR-0009`
    zero-run and Phase-0/Band-2/Band-3 rules, `ADR-0011` Three-Class provenance
    / 7-gate Class-B / standing Band-2 / freeze rules, constitutional ADRs
    `ADR-0001`–`ADR-0004`, `ADR-0007`, `ADR-0009`–`ADR-0012` and future
    mission/governance ADRs, any change altering what `docs/review-protocol.md`
    or `docs/referee-prompt.md` requires, allows, or rules out including
    Discovery Gates **U1–U8** / **C1–C4**, frozen/registered challenge targets
    in `lean/AcornVerif/Targets/`, `lean/AcornVerif/ChallengeFindings.lean`, or
    Layer-0 package manifests `packages/acorn-contracts-exec/`,
    `packages/acorn-contracts-verif/`, and `packages/acorn-worlds/`),
    irreversible external or budget resets (raising caps, resetting counters, or
    unfreezing `"status": "frozen"` in `docs/studies/autonomous-budget.json`,
    Class-C promotions, mutating completed studies, Band-3 blind certification
    runs, external releases, repository visibility/protection changes, spending
    money, or destructive Git history loss), **and every `.github/CODEOWNERS`
    path outside `ADR-0011`/`ADR-0012`'s narrow Tier-2 study-lifecycle
    operations below and Bucket 2's closed allowlist below (fail-closed default
    to Bucket 1)**. All Bucket-1 governance, contract, and departure paths
    (including `docs/mission-contract.md`, `docs/architectural-intent.md`,
    `docs/learned-only-binding.md`, `lean/AcornVerif/Intent/`, and
    `lean/AcornTools/Boundary/Departures/`) are covered in `.github/CODEOWNERS`
    (verified fail-closed with Bucket-1/Bucket-2 disjointness by
    `AcornDocHygiene.checkGovernanceCodeowners`), stripped from
    `"no_surface_fast_path"` `"allow_paths"`, backed by `.no-mistakes.yaml`
    `"protected_paths"` (effective from the trusted default branch), and surfaced
    deterministically by `./scripts/gate.sh`'s
    `gate: codeowners_touched=<count> <paths>` summary. Every Bucket-1 change
    requires explicit human-owner confirmation recorded at a public GitHub URL
    (escalated in short, jargon-free plain English anchored to
    [MISSION.md](MISSION.md)), full `no-mistakes` LLM Review + LLM Verify,
    passing exact-head `./scripts/gate.sh` + hosted CI, and a fresh Independent
    Adversarial Referee `"accept"` verdict.
  - **Narrow Tier-2 Study-Lifecycle Closures (`ADR-0011`, `ADR-0012`):** Outside
    Bucket 1 and Bucket 2, emergency freeze flips (`"active"` -> `"frozen"`),
    paired referee-cleared `"standing_refereed_adr0011"` Band-2 pre-registrations
    and verbatim results closures (`docs/studies/<slug>/`), 7-gate Class-B
    dossiers (`docs/studies/class-b/<slug>/`) with atomic
    `docs/studies/autonomous-budget.json` counter increments, strictly
    append-only `docs/studies/README.md` index entries, and strictly append-only
    immutable completed-study SHA-256 pin additions
    (`AcornStudyAudit.immutableCompletedBand2Pins` /
    `AcornStudyAudit.immutableLegacySeedPins` in
    `lean/AcornTools/Corpus/Studies.lean`, matching already-merged studies on
    `main` while altering zero existing pins or executable logic) proceed
    without human rubber-stamping while remaining subject to full `no-mistakes`
    LLM Review + LLM Verify, passing exact-head `./scripts/gate.sh` (plus
    `./scripts/verify-host-apps.sh` when `lean/AcornTools/**` is touched),
    hosted CI, and a fresh Independent Adversarial Referee `"accept"` verdict.
    All executable `AcornTools`, `gate.sh`, rule, `.github/CODEOWNERS`,
    `.no-mistakes.yaml`, and mission-contract changes remain under full
    Bucket-1/Bucket-2 protection.
  - **Bucket 2 — Cross-Family Technical Stewardship:** Strictly the closed
    allowlist of technical `.github/CODEOWNERS` plumbing below Bucket 1
    (`lean/AcornTools/**`—excluding admission of new `Acorn.Departure` entries
    under `lean/AcornTools/Boundary/Departures/**`, while strictly append-only
    immutable completed-study SHA-256 pin additions in
    `lean/AcornTools/Corpus/Studies.lean` matching already-merged studies on
    `main` with zero edits to existing pins or executable logic follow the
    narrow Tier-2 study-lifecycle closure rule above—`lean/Entry/WireAgent.lean`,
    `packages/acorn-primitives/lakefile.toml` and
    `packages/acorn-agent-v2/lakefile.toml` module-glob wiring preserving
    Regula/float/warning-as-error/pinned-dependency/zero-test-driver settings,
    `lean/ci-packages.pin`, `lean/no-comments.pin`, `docs/prior-art-review.md`,
    non-substantive `docs/review-protocol.md` / `docs/referee-prompt.md`
    procedural clarifications altering nothing of what they require, allow, or
    rule out, non-constitutional `docs/adr/` engineering records excluding
    `ADR-0001`–`ADR-0004`, `ADR-0007`, `ADR-0009`–`ADR-0012` and future
    mission/governance ADRs, internal layer-certificate targets
    `lean/AcornVerif/Targets/AgentV2Certificates.lean` and
    `lean/AcornVerif/Targets/Layer1V2Certificates.lean`, routine
    `lean/AcornVerif/Landings*` wiring, and `lean/AcornVerif/ChallengeBoard.lean`
    preserving every Bucket-1 invariant); every unlisted `.github/CODEOWNERS`
    path outside the narrow Tier-2 study-lifecycle closures above defaults
    fail-closed to Bucket 1 (Human Owner Only; `/docs/studies/` stays strictly
    partitioned between `ADR-0011`/`ADR-0012` Tier 2 and Bucket 1). Every Bucket-2 change
    requires: (1) zero weakening of any Bucket-1 invariant, contract, zero-run
    rule, blind-world boundary, budget cap, or verification coverage (any
    weakening or uncertainty fails closed to the human owner in plain English);
    (2) full `no-mistakes` LLM Review + LLM Verify and passing exact-head
    `./scripts/gate.sh` + hosted CI; (3) an attributed **Technical Steward
    receipt** on GitHub from a distinct model family satisfying `ADR-0012` §2's
    six closed minimum fields (PR `#`, base/HEAD SHAs, changed
    `.github/CODEOWNERS` list + verbatim patch-id/diff digest, declared distinct
    proposer and Steward model families confirming fresh session, explicit
    Bucket-1/`origin/main` preservation attestation, and clean verdict)—or
    direct interactive human-owner confirmation **recorded at a public GitHub
    URL**; and (4) a fresh uninvolved Independent Adversarial Referee
    `"accept"` verdict via [docs/referee-prompt.md](docs/referee-prompt.md)
    (with **pairwise distinct** proposer, Technical Steward, and Independent
    Referee). A missing, stale-head, or incomplete Technical Steward receipt on
    a Bucket-2 PR with zero Bucket-1 or `ADR-0011` governance breach (and no
    attempted stewardship bypass) triggers a recoverable scope hold (`"revise"`),
    never a terminal `"reject"` or mandatory freeze; any Bucket-1 breach or
    attempted bypass of cross-family Technical Stewardship (such as a
    same-family or non-pairwise-distinct steward receipt) triggers `"reject"` and
    an immediate `"status": "frozen"` freeze. Clean conflict-free rebases
    relative to a previously accepted head (never a prior `"revise"` head) with
    verified bit-for-bit identical full diffs
    (`git diff --binary <base>..<head> | git patch-id --verbatim`, alongside
    blob SHAs where base files are untouched), unchanged PR title and
    description, passing local `./scripts/gate.sh`, and green exact-head hosted
    CI permit a focused fresh Referee re-check on patch equivalence, unchanged
    title and description, and changed base and governance inputs (and carryover
    of the existing Bucket-2 Technical Steward receipt where applicable); any
    conflict resolution, diff or whitespace mutation, PR title or description
    edit, or intervening `main` change that alters semantics or Bucket-1
    boundaries fails closed to a full fresh Referee review (and a fresh Bucket-2
    Technical Steward receipt where applicable)
    ([ADR-0012](docs/adr/0012-competence-matched-governance-and-technical-stewardship.md)).

  Any pull request from another account is read in full on the owner's side
  before merge. Because Acorn currently operates under a single owner account
  whose agents share that account's credentials, CODEOWNERS alone cannot
  cryptographically separate owner and agent writes—an explicitly disclosed
  `"RESIDUAL_IRREDUCIBLE"` boundary mitigated by full LLM Verify, attributed
  cross-family Technical Steward receipts, immutable fresh-session Referee
  verdicts posted via [docs/referee-prompt.md](docs/referee-prompt.md), public
  GitHub confirmation URLs on Bucket-1 changes, and retrospective diff auditing.
  Likewise, because `./scripts/gate.sh` and `.github/workflows/verify.yml`
  build and execute the pull request head's own `lean/AcornTools/**` binaries,
  prior-ratified-rules preservation on `lean/AcornTools/**` and governance-doc
  edits is a process-audited diff invariant against `origin/main` enforced by
  the Technical Steward and Independent Adversarial Referee, never certified by
  the pull request's own green gate pass; all `ADR-0012` Bucket-1 contract and
  departure paths and Bucket-2 allowlist entries are covered in
  `.github/CODEOWNERS`, verified fail-closed by
  `AcornDocHygiene.checkGovernanceCodeowners`, stripped from
  `"no_surface_fast_path"` `"allow_paths"`, backed by `.no-mistakes.yaml`
  `"protected_paths"` (enforced from the trusted default branch), and surfaced
  deterministically by `./scripts/gate.sh`'s `gate: codeowners_touched` summary
  ([ADR-0011](docs/adr/0011-mechanism-backed-autonomy-and-provenance-budget.md),
  [ADR-0012](docs/adr/0012-competence-matched-governance-and-technical-stewardship.md)).
- **Keeping the board current:** whoever files or merges a challenge may
  [regenerate the board](docs/challenges.md#regenerating-the-board) in a pull
  request, and the organization's agents do so when they triage, with no
  schedule promised. The board states when it was derived; GitHub stays the
  record. A pull request that changes how the board is derived regenerates it
  in that same pull request, from GitHub's own pages, and its author reads the
  result against GitHub before it merges.

## Scientific evidence

Ordinary engineering needs implementation, proofs, useful documentation and a
concise PR, not a scientific dossier. Do not run a study to replace an unresolved
proof obligation. Scientific execution requires explicitly authorized scope.
A run is the last resort, a smoke test or a diagnostic that only chooses a
direction included: [AGENTS](AGENTS.md#correct-by-construction) says what must be
shown before one is proposed.

### What counts as a run

Stepping the agent, or one of its learners, over a sequence of percepts of any
length is a run, by whatever means: the compiled binary, evaluation inside
Lean, or a re-implementation in any language. The tool does not decide it. A
learner stepped alone is a run, and so is stepping a copy of the agent's
arithmetic in another language.

Inside Lean, what makes a computation a run is that the step of the agent or
of a learner is evaluated or reduced on given percepts to see what it yields,
and no theorem of the pull request checks what it yielded. The command does
not decide it: an evaluation command, a reduction command, a tactic, and an
example stated to print or inspect a value all count.

Three things are not runs. Proof search is computing a value that a theorem in
the pull request then checks: the theorem states the value and Lean's kernel
checks it, so nothing rests on the computation having been right. Lean's
kernel checking a theorem of the pull request is never a run, whatever its
proof evaluates: the gate does that for every theorem. And trying to prove a
stated proposition and failing is proof work and not a run. Where an attempt,
failed or not, evaluated the step on given percepts to see what it yields,
the criterion above decides: it is a run unless a theorem kept in the pull
request checks what it yielded. Stating
propositions about what the step yields on given percepts and discarding them
is different. Each is an evaluation of the step, and it is a run unless a
theorem kept in the pull request checks the value.

[AGENTS](AGENTS.md#correct-by-construction) says what a run needs before it is
made. Every pull request lists, on the line the
[pull request template](.github/pull_request_template.md) gives it, every
computation made on the agent or on one of its learners in preparing the
change, every evaluation of the step on given percepts included, whether or
not anything of it was kept: what was computed, by what means and what it
showed. An entry for a computation that stepped the agent or a learner over
one or more percepts, by any means, also names the theorem of the pull
request that checks its value, or says that it was a run and under what
authorization. Additionally, per
[ADR-0009](docs/adr/0009-band-2-autopsy-and-read-only-phase-0-comparators.md)
and [ADR-0011](docs/adr/0011-mechanism-backed-autonomy-and-provenance-budget.md),
any downstream pull request informed by an off-repository Band-2 autopsy or
Phase-0 comparator run—including every Class-A ex-ante primary-source entry and
every Class-B structural default—must link the canonical per-bottleneck
tracking-issue (`#19`/`#17`/`#18`/`#15`/`#170`) batch manifest(s), verbatim
logged outcomes, and (for Class B) committed `docs/studies/class-b/<slug>/`
dossier on its `Computations on the agent:` line. Where none was made and no
such off-repository run informed the change, it says so. No check can see an
evaluation made on a contributor's machine, so this is a written
`"RESIDUAL_IRREDUCIBLE"` / process-audited rule whose trace is the PR listing
and canonical OR tracking-issue ledger
([verification](docs/verification.md#review-protocol-and-the-rule-on-runs)).

### Running a program

No one makes a run of Acorn's agent, or of one of its learners, without the
owner's authorization for that run. [What counts as a run](#what-counts-as-a-run)
defines a run, by whatever means it is made, and this section adds nothing to
that definition: it says how the rule is applied to Acorn's programs. No step of
work on a change starts a program that steps the agent or a learner over
percepts unless the owner's authorization for that run is stated in the change's
intent. What the step is for, and what the run is called, do not matter: a look
at the viewer's page, a screenshot, a smoke test and a diagnostic are all
covered.

The rule is applied through a closed list. The Test instructions of
`.no-mistakes.yaml` hold the exact invocations of Acorn's executables that work
on a change may drive without the owner's authorization, each written out token
for token. Read them before starting an Acorn program, and drive a program only
by an invocation written there. Every other invocation needs the owner's
authorization for that run, stated in the change's intent, whether or not it
would step a learner. The list is policy, and it says nothing about what an
unlisted invocation does: some invocations are left off that would step
nothing, to keep the list closed and exact. An invocation joins the list by a
reviewed change to it, once its source has been read, and no one decides an
unlisted invocation for themselves while a change is being validated. Asking a
program for help is an invocation like any other. An entry is on the list
because its source shows that it takes no step; where a change touches an
entry's program, that reading is made again on the change's head before the
entry is driven.

The viewer's supervisor starts its child, the core or the command `--cmd` names,
only on an explicit act: the `--start` flag, a Start on the viewer's control
endpoint, which the page's Start button sends, or a saved state that an earlier
Start set to running while the supervisor's child was the same one. The ranked
core is compared with what the viewer read of it before every start; under
`--cmd` nothing is compared, and a Start is for the command line as given, its
restarts by that viewer included, whatever program the command comes to
designate. With no state file and no such act the supervisor starts no child and
the page shows the run stopped. The relay of standard input that the viewer
starts under `--control-stdin`, and the browser opener under `--open-browser`,
are other processes and are not learners. That the program starts a learner only
on an explicit act authorizes no run: the rule above decides which acts work on
a change may make. `./scripts/start.sh` passes that act, so the launcher does
start the agent. The one start of the viewer on the list stays from an
explicitly stopped state with a child command that cannot be a core: a step
drives the viewer built from the change it validates, which that change can have
altered, and a Start pressed in the page starts the child.

The same instructions say, in their paragraph on files that an earlier run
left, which files that a run of the agent or a learner produced a step neither
opens nor cites; read it before opening anything in a run directory or an
evidence directory, in a validation step and in a repair round alike. They also
say when the launcher `./scripts/start.sh` may be run. Its preparation can
install on the machine, and an agent lets it do that only where the person it
works for has agreed to it.

The listed drives stay available, and they are still asked for where a change
alters what a program does: building, the merge gate, the audit tools in the
modes the list gives, and the viewer serving its page from a stopped state are
among them. Where a change's intent states the owner's authorization, exactly
what that authorization names or points to may be driven as well, and nothing
wider: an agent never extends it by likeness to a run it does not name, and no
agent's intent or instruction creates or widens one. Where it states none, a claim that only a drive outside the list could show is
reported open with that reason, and that drive is not made.

The rule is an instruction, which the people and agents who work on Acorn
follow. No program refuses the run. For the narrow off-repository standing
read-only comparator rule (unmodified `main` `wire-agent` inside Phase-0
sandboxes for unlanded candidates), prospective pre-bundled Band-2 autopsy
scopes, and bounded referee-cleared standing Band-2 authorization
(`"standing_refereed_adr0011"`), see
[Phase-0 exploratory falsification sandbox](#phase-0-exploratory-falsification-sandbox),
[ADR-0009](docs/adr/0009-band-2-autopsy-and-read-only-phase-0-comparators.md),
and [ADR-0011](docs/adr/0011-mechanism-backed-autonomy-and-provenance-budget.md);
none of these off-repository scopes ever applies to Band-1 proof authoring,
pull-request preparation, `.no-mistakes.yaml`'s closed drive list, or any
`no-mistakes` review, verification, or repair step.

### Proof-shaped specifications

AI agents trained on ordinary machine-learning practice rarely propose to skip
a proof. The habit of evaluation returns through the way a task is specified: a
definition of done written as a number of tries or a success rate, with numbers
picked from a run; generalisation tested on held-out cases; a baseline
established by running the old agent; and then the observation that such a
statement is too hard to prove, so part of it may rest on a run. Recognise this
and stop it at the specification, in this order:

1. When a specification seems to need a run to check it, treat that first as a
   defect in the specification, and restate it as what the algorithm must
   maintain.
2. A deterministic proof-shaped specification of a learning algorithm has the
   parts a verified program has: an invariant true of every state the agent can
   reach; a condition under which, having nothing left to correct, its choice is
   the right one; and a measure that every mistake strictly lowers. Each is a
   statement about one arbitrary step. None names a horizon, a rate or a
   probability. A count of tries is then a bound that a result derives, never a
   threshold someone picked.

   The measure as just described does not by itself give a bound: one that a
   step which is not a mistake may raise, or whose values can fall without
   end, allows mistakes without limit. These conditions are sufficient: the
   measure takes its values in the natural numbers, every mistake strictly
   lowers it, and no other step raises it. Each of the last two is still a
   statement about one arbitrary step. Under them the mistakes of every run
   number at most the measure's value where the run starts. Where a count of
   tries also counts steps that are not mistakes, a bound on it does not follow
   from the measure alone: it needs its own argument that the algorithm makes
   progress.

   An agent whose exploration never ends, as Acorn's does not, takes
   exploratory actions throughout its run, and an exploratory action can be
   wrong. For such an agent a mistake is a wrong action at a step at which the
   agent did not explore, and the steps at which it explored are not scored.
   The conditions above then read: every mistake strictly lowers the measure,
   and no other step raises it, exploratory steps included. Under them the
   mistakes of every run number at most the measure's value where the run
   starts. A measure that each exploratory decision may raise by a stated
   charge bounds the mistakes only by its starting value and the charges
   together, which grow with every exploratory decision, so it gives no
   statement about the run from some time on while exploration recurs. Such a
   measure is not a form of goal.

   For stochastic continual-learning algorithms where a deterministic per-step
   decrease does not hold on every sample path, use the parallel stochastic
   proof-shaped counterparts alongside or in place of deterministic mistake
   bounds: a symbolic finite-time expected regret bound, or a symbolic
   high-probability error or regret bound with an explicit failure probability
   delta (for every failure tolerance delta in (0, 1)). Both forms remain
   mathematically derived over the quantified class of stochastic worlds or
   streams—expressed symbolically in the horizon, problem scale, drift or
   non-stationarity measure, algorithm parameters and delta—and never thresholds
   picked from sample runs or empirical averages.
3. Each device of evaluation has a mathematical counterpart, listed in the
   table below.
4. Difficulty of proof is an unresolved obligation and never a reason to lower
   the bar quietly. Lowering it is a trade of quality for cost and is the
   owner's decision.
5. A computed value is labelled computed, sets no threshold and completes
   nothing.

| Device of evaluation | Its mathematical counterpart |
|---|---|
| A success rate | A derived bound on mistakes that holds in every run, or a symbolic finite-time expected regret or high-probability error bound with an explicit failure probability delta |
| A held-out case | The scope of a quantifier over a family of problems |
| A baseline run of the old agent | A theorem that the old agent fails the same statement |
| Averaging over random draws | A statement for every sequence of draws, or a symbolic finite-time expected regret or high-probability bound with an explicit failure probability delta over the stated distribution |
| Noise | The worst case over what is irrelevant, or an explicit stochastic noise model yielding a symbolic expected regret or high-probability error bound with explicit delta |
| A check that the agent took no shortcut | The family of problems excludes the shortcut; no statement about behaviour at one place can exclude it |

### Phase-0 exploratory falsification sandbox

Tests remain forbidden as correctness evidence inside Acorn, and strict zero-run
discipline continues to govern every Acorn pull request, merge gate, proof
claim, and run of Acorn's executed agent or learners. Separately from that
proof and delivery boundary, before any new discovery candidate enters
multi-round blind refereeing or more than 500 lines of Lean—and before any
discovery pull request may pass **U8** under
[A claim of discovery](docs/review-protocol.md#a-claim-of-discovery)—it must
clear a pre-registered, disposable **Phase-0 exploratory falsification sandbox**
executed strictly outside the repository and receive an **owner-recorded Phase-0
clearance** (recorded on the tracking issue referencing the external
pre-registered protocol digest; the 500-line / multi-round rule governs when work
must pause, never an exemption for smaller discovery pull requests, and
unsolicited external fork pull requests arriving without prior clearance pause at
maintainer triage to record clearance before blind referee assignment).

- **Boundary, evidentiary status, and Acorn-learner comparators:** the sandbox
  lives strictly outside `acorn/` (nothing from it is committed into the
  repository—aside from committed Class-B provenance dossiers and
  `raw-manifest.sha256` under `docs/studies/class-b/<slug>/` per
  [ADR-0011](docs/adr/0011-mechanism-backed-autonomy-and-provenance-budget.md)—or
  run in Acorn's merge gate), is disposable, and is explicitly
  labeled as an exploratory falsification diagnostic—never as correctness
  evidence, acceptance evidence, a source of theorem thresholds or bounds, or a
  substitute for formal proofs or Stage-2 blind certification. Under
  [ADR-0009](docs/adr/0009-band-2-autopsy-and-read-only-phase-0-comparators.md),
  a disposable off-repository Phase-0 sandbox evaluating a *new unlanded*
  candidate (`OR-1`–`OR-5`) has standing owner authorization to invoke
  **unmodified** `main` `wire-agent` built from an exact immutable commit SHA
  strictly as a read-only comparator alongside the unlanded candidate (closing
  mirror-drift incentives from hand-rewritten paper equations), using fresh
  seeds strictly disjoint from every tracked `docs/studies/*/seeds.txt`,
  provided the exact pre-registered batch manifest (hypotheses, immutable
  commit SHA, seed formula, stream family, and run count) is posted on the
  tracking GitHub issue before execution, every outcome—including negative,
  inconclusive, or abandoned batches—is logged verbatim on that issue, and any
  downstream pull request informed by the run links those tracking-issue
  manifests and outcomes on its `Computations on the agent:` line. Stepping
  *patched* copies or modified re-implementations of already-landed Acorn
  learners outside a prospectively declared pre-bundled Band-2 autopsy budget
  still requires explicit owner run authorization on the tracking issue
  ([What counts as a run](#what-counts-as-a-run),
  [Running a program](#running-a-program)). This standing read-only comparator
  grant never covers `acorn-viewer`, `acorn-core`, or `microduck-host`, never
  permits in-checkout builds or runs, never expands `.no-mistakes.yaml`'s
  closed drive list, and never applies during Band-1 proof authoring,
  pull-request preparation, or any `no-mistakes` review, verification, or
  repair step.
- **Closed positive stream allowlist:** off-repository Phase-0 sandboxes and
  Band-2 autopsies may draw streams strictly from this closed positive list,
  always on fresh seeds strictly disjoint from every tracked
  `docs/studies/*/seeds.txt`: (a) Band-2 Suite B generators and structurally
  perturbed out-of-family synthetic continual-RL streams, (b) cited synthetic
  continual-RL prior-art benchmarks, and (c) Suite A GridWorld when explicitly
  declared in the pre-registration. Public or private ARC-AGI-3 games,
  Microduck environments, and `#71` Stage-2 blind certification assets are
  strictly excluded.
- **Pre-registration and falsification criteria:** exact equations, seeds, equal
  comparator sweep budgets, compute cap, and blunt PASS/FALSIFIED criteria are
  fixed before viewing outcomes. The sandbox checks a candidate before spending
  formalization or multi-round referee budget for:
  - **(a) Scale plausibility:** wall-clock and sample-efficiency plausibility at
    target scale M = 4,096, where M denotes input/feature dimension or active
    state-bank width (never total parameter count disguising quadratic cost);
  - **(b) Numeric sanity:** executing numeric type (`Binary32`, exact
    fixed-width integer/fixed-point arithmetic, or explicitly owner-approved
    Binary64) paired with a Binary64 (`f64`) shadow run confirming absence of
    catastrophic precision cliffs, subnormal/overflow traps, or pathological
    constants;
  - **(c) Realistic continual non-collapse:** non-collapse across realistic
    non-stationary continual-learning streams beyond a bespoke synthetic world
    (including multi-step bootstrapping, continuing drift, and wide
    hyperparameter sensitivity);
  - **(d) Compositional ablation and seam-crossing check (mandatory whenever
    Compositional / Whole-Agent Scope triggers; recommended subtractive filter
    for all candidates):** (1) *equal-budget double-ablation dominance* giving
    each constituent alone, sound naive/published wiring, simpler public
    substitutes, and subtractive removals of each auxiliary sub-component an
    equal, pre-registered hyperparameter sweep budget on the same out-of-family
    stream(s)—matching or outperformance by any simpler comparator falsifies the
    candidate before formalization; and (2) *seam-crossing fidelity* verifying
    externally that the coupling interface respects real target-seam constraints
    (such as binary `SwiftTd.ActiveSet`, observation word-slot limits,
    step-order causality, and finite-word margins) rather than an incompatible
    continuous or privileged-access sidecar.
- **Outcome, sequencing, and Stage-2 boundary:** failure on any criterion
  falsifies the candidate before formalization; passing all criteria establishes
  zero proof of correctness and clears the candidate solely for owner Phase-0
  clearance, lean-intent Step 3 (independent blind formalization), Lean 4 proof
  development, and Stage-1 blind two-referee review. Public dev worlds and
  Phase-0 sandboxes carry zero Stage-2 certification standing; post-merge
  Stage-2 validation against unseen target worlds runs strictly under Acorn's
  public-protocol / blind-worlds certification boundary described in
  [prior art and discovery](docs/prior-art-review.md#prior-art-and-discovery).
- **Structured explanation vetting (`hard-to-vary`), pre-bundled Band-2 autopsies, and Three-Class Parameter Provenance Taxonomy:** for
  post-diagnostic Band-2 autopsies and pre-formalization discovery explanations,
  use [`rbeauchamp/hard-to-vary`](https://github.com/rbeauchamp/hard-to-vary) in
  empirical mode (via `/verify-explanation` and `hard-to-vary check`) to lock
  code premises, counterfactual minimality, local rigidity, and pre-registered
  novel predictions before committing formalization budget; exploratory reports
  carry zero formal correctness or acceptance standing (`acceptance_standing: "none"`),
  and only committed Class-B dossiers under `docs/studies/class-b/<slug>/`
  enter `acorn/` under [ADR-0011](docs/adr/0011-mechanism-backed-autonomy-and-provenance-budget.md).
  Per [ADR-0009](docs/adr/0009-band-2-autopsy-and-read-only-phase-0-comparators.md)
  and [ADR-0011](docs/adr/0011-mechanism-backed-autonomy-and-provenance-budget.md),
  prospectively every new Band-2 `protocol.md` pre-registration declaring the
  clause pre-bundles one bounded post-run `hard-to-vary` autopsy budget inside
  its authorization—either explicit owner sign-off or bounded Tier-2 standing
  referee-cleared authorization (`"standing_refereed_adr0011"`, governed by
  cumulative caps and the deterministic orphan-study lock in
  `docs/studies/autonomous-budget.json`)—at most `120` runs across at most `2`
  pre-registered batches and `4` CPU-hours, fresh SHA-256 seeds strictly
  disjoint from every tracked `docs/studies/*/seeds.txt`, strictly
  off-repository disposable clones with zero in-checkout builds or runs and
  never `acorn-viewer`, `acorn-core`, or `microduck-host`,
  `acceptance_standing: "none"`, pre-execution manifest registration and
  unconditional verbatim logging—including negative, inconclusive, or abandoned
  batches—on the canonical tracking issue; pre-`ADR-0009` completed studies
  whose immutable `protocol.md` excluded autopsy runs (including
  `docs/studies/r2a2cap-v2-band2-diagnostic/protocol.md`) still require
  separate explicit owner run authorization unless recorded separately by the
  owner. **Three-Class Parameter Provenance Taxonomy ([ADR-0011](docs/adr/0011-mechanism-backed-autonomy-and-provenance-budget.md)):**
  across all runtime, learner, and agent code (`packages/**`, `lean/Acorn/**`,
  `lean/Entry/**`, `lean/NativeApp/**`) and all non-discovery pull requests,
  every constant is classified by the fresh-session Referee as **Class A**
  (`0` budget: ex-ante closed-form/IEEE-754/identity derivation, verbatim
  same-quantity reuse in the same subsystem on `main`, or verbatim canonical
  paper constant logged ex-ante on `#19`/`#17`/`#18`/`#15`/`#170` before runs
  begin), **Class B** (strictly budgeted new structural defaults inside a
  genuinely new or repaired causal mechanism clearing all seven fail-closed
  gates—numeric parity, committed `hard-to-vary` EMPIRICAL `VERIFIED 5/5`
  dossier + `raw-manifest.sha256` under `docs/studies/class-b/<slug>/` +
  canonical OR ledger, `[c/2, 2c]` effective-quantity plateau over `main`,
  structurally distinct *O*\_novel, full Band-1 zero-run gate + **U7**,
  immutable GitHub-posted Referee verdict via
  [docs/referee-prompt.md](docs/referee-prompt.md), and atomic
  `docs/studies/autonomous-budget.json` counter increment while
  `"status": "active"`), or **Class C** (Tier-4 permanently blocked
  autonomously: any scalar/capacity/width/schedule retuning without a new causal
  mechanism, any constant failing `[c/2, 2c]` dominance over `main`, any
  Band-2-only fit without *O*\_novel, or any promotion after caps or while
  `"status": "frozen"`). Every downstream pull request informed by an
  off-repository Band-2 autopsy or Phase-0 run must link its canonical
  tracking-issue batch manifest(s) and verbatim logged outcomes on its
  `Computations on the agent:` line; any single breach immediately trips the
  one-way `"status": "active"` -> `"status": "frozen"` freeze switch.

### Deliverable placement

Shared algorithms and proofs belong in maintained modules. A study owns its
protocol, original observations, canonical results and necessary source
identity. Preserve original bytes separately from semantic presentations. Never
rewrite an original observation to improve a claim or replay archived experience
into an agent. This source release's study data is under
[docs/studies](docs/studies).

### Protocol and evidence

Before observation, specify the semantic question, estimands, accepted/refuted
claims, initialization, stream, held-out population and prior access, comparisons,
exclusions, missing/failed-run treatment, stopping rules, resource budget and
uncertainty method. Distinguish confirmatory from exploratory analysis and report
negative and inconclusive results. For continual learning, account for adaptation,
lifetime memory/latency and the actual meaning of each ablation.

Use immutable protocol revisions and distinct run identities. Record exact source,
configuration and environment with each run. A content hash establishes integrity,
not preregistration, independent timing or scientific truth. Additional independent
timestamps serve only a stated requirement. Disclose access, deviations and
historical timing/authenticity limitations explicitly.

Every empirical citation must identify study, protocol revision, run and
comparison. Canonical calculations must resolve to the retained observations and
executed calculator owner. Preserve negative/inconclusive records. Qualification
requires the separate [promotion standard](docs/prior-art-review.md#default-promotion-and-demotion).
