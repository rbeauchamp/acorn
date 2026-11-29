# Contributing

Questions, research criticism, documentation improvements and code contributions
are welcome, including from AI agents directed by contributors. Open an
[issue](https://github.com/rbeauchamp/acorn/issues) using the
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
[review protocol](#review-protocol) below says which review decides when work
is complete. The shipped skills under .agents/skills
provide the review workflow, proof-specific questions and how the
[Regula audit](docs/verification.md#regula-audit) applies to writing Lean.

For each change, explain the intended behavior, its implementation and proof
owners, and any assumptions in the PR, whose description keeps the sections of
the [pull request template](.github/pull_request_template.md). Run
`./scripts/verify.sh` from the checkout and report its actual result and
material limits. The merge gate,
`./scripts/gate.sh`, which the no-mistakes pipeline runs before a pull request
opens, also requires the [Regula audit](docs/verification.md#regula-audit),
lean-intent's four checks (confirmation, implementation, required-theorems, and
non-strict execution) of Acorn's intent records,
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
title in this form, and the [PR title check](.github/workflows/pr-title.yml),
started by hand, rejects any other title.
Releases follow [Semantic Versioning](https://semver.org/): fix implies a patch
release, feat a minor release and a breaking change a major release, or a minor
release before 1.0.

## Review protocol

One protocol governs every pull request, whoever wrote it: an outside
contributor, an agent they direct, the owner or one of the organization's
agents. It decides when work is complete. No statement by an author decides
that, and neither does a passing gate or the verdict of a reviewer the author
chose.

The maintainers are the owner and the organization's agents
([triage and response](#triage-and-response)); a human maintainer is the owner
or another person granted maintainer authority on the repository. The
maintainers' validation pipeline is the
no-mistakes pipeline that the maintainers run on a change, configured by
`.no-mistakes.yaml`. Its reviewer, a model that the maintainers configure and
never one that an author chooses for a pull request, reads the change; the
pipeline's fixers repair what the review finds, and the pipeline runs the
merge gate on the commit, pushes it and opens or updates the pull request.

### Which review a pull request gets

Every pull request requires an independent review under this protocol, and
never by a reviewer the author chose; any model reviewer must run in an
independent fresh session that took no part in writing, fixing, or advising on
the work (no same-session self-review), and the applicable assignment rule
determines when an uninvolved person is eligible. Which review
a pull request gets is decided by what it claims or changes and by whether it
passed the maintainers' validation pipeline, never by who wrote it or by how
its author describes it:

- a pull request that claims a result gets the referee's review, whatever else
  holds of it, whether it passed the validation pipeline or not;
- a pull request that claims no result and passed the validation pipeline gets
  [the validation pipeline's review](#the-validation-pipelines-review), whether
  it is a specification change or an ordinary change, and no short review or
  referee is assigned to it;
- a pull request that claims no result and did not pass the validation
  pipeline gets the referee's review if it is a specification change, and
  [the short review](#the-short-review) if it is an ordinary change.

A pull request claims a result when it claims to complete or advance a
[challenge](docs/roadmap.md#glossary), or an issue that asks for a proof or a
[discovery](docs/roadmap.md#glossary), or when it claims learning or discovery.
It is a specification change when it adds or changes the statement of a theorem
about the agent, which is a theorem that says what the executed agent or one of
its learners does, or when it adds or changes a specification, which is a
statement of what is to be established, such as a registered target, an intent
record, a decision contract, the [mission contract](docs/mission-contract.md),
an issue's contract or the [viewer specification](docs/viewer-ux.md). Every
other pull request is an ordinary change.

A pull request passed the maintainers' validation pipeline only when a run of
it that the maintainers started reached its successful final outcome for the
pull request's exact head commit, the checks GitHub registers on that head
included, the run's reviewer read the change and the run's review ended with
no finding open that blocks under
[three rounds of review](#three-rounds-of-review), and the run's reviewer
meets the rule of no same-session self-review that the single-maintainer
interim provision below states, the run's own fixers counted among the sessions
that fixed the work. A run that pushed the head but whose checks on GitHub
failed or have not finished has not passed. What the run's review covers of
the pull request's title and description is as
[the validation pipeline's review](#the-validation-pipelines-review) says. Who
wrote the pull request is no part of this condition.

The maintainers decide which review a pull request gets at triage, from the
pull request's head, title and description, and decide it again at every push
and at every edit of its title or description. In doubt whether a pull
request claims a result, or, where it did not pass the validation pipeline,
whether it is a specification change, it gets the referee's review.

An author may run a review of their own on any pull request, with a reviewer
of their choice, as [AGENTS](AGENTS.md#review-and-delivery) and the review
skills under .agents/skills describe. It helps the work and discharges nothing
of this protocol, for any pull request.

The review this protocol requires is posted as a comment on the pull request
for the exact head commit, title and description that its reviewer read,
beside a comment that records its assignment: a referee's report or a short
review from a reviewer assigned under the rule of assignment below, or the
validation pipeline's review, with any reading of the title and description
that its section below requires. A check made by a validation pipeline,
before or after the pull request opens, discharges nothing of the protocol
until that review and its assignment comment are posted on the pull request.

Private material is a private path, a private record or personal data. A
posting that this protocol requires on the pull request, whether a referee's
report, a short review, the validation pipeline's review with the findings of
every round of its run, a reading of a title and description posted with that
review, a ruling or a record of accepted risk, may withhold private material,
besides what the security-vulnerability rule below keeps off the pull request.
Each withheld part is marked in the posting as withheld, with its kind, one of
those three, and the posting still shows each finding, the verdict and what
was done about each finding.

### The gate on the exact head

GitHub runs the gate on a pull request's head commit and shows the job's result
on the pull request, where the contributor and the maintainers see the same
result. What the absence of a run or a failed run says of the checks is under
[working on code and proofs](#working-on-code-and-proofs). Before
a merge, the maintainers confirm the gate's pass on that exact head commit, by running
`./scripts/gate.sh` on it ([merge authority](#triage-and-response)). A result
on an earlier head counts for nothing.

### The referee's review

**Who the referee is.** The maintainers assign the referee (and for a short review,
the reviewer). The author never does, and an author's request for a reviewer or
against one, in the pull request or anywhere else, has no weight: the
maintainers neither take nor pass over a reviewer because of it. Outside the
cases covered by the single-maintainer interim provision below, each referee's
review and each short review (including every one once Acorn has more than one
human maintainer, any fallback review when the interim designation cannot
apply, and the second referee on a claim of discovery) receives an individual
maintainer-led assignment:

- the referee is an independent fresh model session or an uninvolved person.
  Whom this admits for work a person did with no model is the maintainers'
  call;
- the referee took no part in the work: it did not write it, fix it, advise on
  it or review it for the author;
- where the author is one of the maintainers, another of them assigns: an
  agent other than the one that did the work, or a human maintainer;
- the assignment is written on the pull request: who assigned, and whether the
  referee is an independent fresh model session or a person.

**Single-maintainer interim provision.** While
Acorn has only one human maintainer, independent human maintainer cross-checking
on every pull request is unavailable. During this single-maintainer phase,
the referee's review and the short review remain mandatory wherever
[which review a pull request gets](#which-review-a-pull-request-gets) gives
them (by an independent fresh model session that took no part in writing,
fixing or advising on the work, or an uninvolved person where the general rule
above admits one), with the same depth, exact head commit binding, findings, and
verdict of accept, revise or reject, plus exact-head `./scripts/gate.sh` and
any blind specification read-back required at merge under
[triage and response](#triage-and-response). Under this provision, the reviewer
configured for the maintainers' validation pipeline gives a referee's review or
a short review by standing owner designation when it reads the pull request in
an independent fresh session as that review requires, standalone against the
exact pull request head, title and description, and when all of the following
hold:

- an assignment comment is written on the pull request recording the owner's
  standing single-maintainer designation, that the designated reviewer ran in
  an independent fresh session, and the exact head commit;
- the reviewer's report or short review for that exact head commit, title and
  description is posted on the pull request, unedited except for any redaction
  required by the security-vulnerability rule below and any private material
  withheld under the rule on private material above (and for a claim of
  discovery, withheld and posted together with the second referee's report under
  the discovery rule below);
- **no same-session self-review:** the designated reviewer runs in an
  independent fresh session that took no part in writing, fixing or advising on
  the work (no cross-provider or cross-family mandate applies). Earlier review
  findings and reports issued strictly in its designated referee or reviewer
  role (under Findings and revision below or in validation-pipeline review
  rounds on revised commits) do not disqualify fresh review sessions from
  re-reading revised commits (and an author may relay the designated reviewer's
  unedited report), whereas reusing an authoring, fixing, author-side review
  or advice session disqualifies the review and requires another independent
  fresh session or an uninvolved person under the general rule above;
- for a claim of discovery requiring two referees, this standing designation
  supplies at most one independent referee and never substitutes for the second
  independent referee assigned under the general rule above.

A run of the validation pipeline is not such a reading: it reads a change
against the intent that the run was given, and its review is
[the validation pipeline's review](#the-validation-pipelines-review), which
never stands in for a referee's review or a short review.

A review qualifying under this provision enters
[When work is complete](#when-work-is-complete) once it is clean, alongside the
passed exact-head `./scripts/gate.sh` and merge.

**Restoration of full maintainer-led assignment.** Once Acorn has more than one
human maintainer, this single-maintainer standing designation retires and the
general per-PR maintainer-led assignment rule above governs every referee's
review and short review on its own. From then on the owner's standing
designation of the validation pipeline's configured reviewer serves only the
validation pipeline's review. As before, outside pull requests merge only on the
owner's word, and any change loosening protections or removing checks merges
only on the owner's recorded confirmation.

A review by anyone who was not assigned under the applicable rule of this
protocol, from any account, is an ordinary comment. It is welcome as
criticism and discharges nothing.

**What the referee reads, and against what.** The maintainers give the referee
the pull request at its head commit, the issue it names and Acorn's tracked
text. Manuscripts, proposals and briefs sent to a blind referee must never embed
prior-round Closure Matrices or "LOCKED" banners: the referee reads the claims,
derivations and code on their own merits without prior-round closure tables or
frozen-status framing. The author addresses the referee only on the pull request,
except on a finding that discloses a security vulnerability, where the private
route given under the report below is the only one. The review is
adversarial: for each claim the referee looks for the cheapest way it could be
false, or weaker than the pull request says, while every check passes. It reads
the claims against the issue's contract, against Acorn's
[proof standard](.agents/skills/proof-review/references/proof-standard.md),
which includes its two questions on credit to learning, and against
[AGENTS](AGENTS.md). It reads the Lean statements themselves, not their names
or the description. The referee does not repair the work.

**The report.** The referee's report is a comment on the pull request, and
stays there. It names the head commit it read, counts only for that commit
and for the pull request's title and description as it read them, and has
four parts:

- what is claimed: each claim of the pull request, with the theorem,
  definition or text that is to carry it;
- what is established: for each claim, whether it is established, established
  under hypotheses that the report names, or not established, and which
  statement was read to say so;
- what must change: the findings, each with its place, its reason and what
  would correct it;
- a verdict: accept, revise or reject.

A report that restates the gate's result is no report. The gate shows that
proofs are sound; it does not show that they are proofs of what is claimed.

A finding that discloses a security vulnerability is not written out on the
pull request. The referee reports it through the private route that
[SECURITY](SECURITY.md) names, and what is said of it afterwards goes by that
route too: the author's answer, any objection and the maintainers' ruling.
While such a finding is open, no text on the pull request says what the
vulnerability is or where it is, whoever writes it and wherever it stands:
not the title, not the description or any section of it, and so not the
commit message that the description becomes, and not a comment, a review or
a reply. The pull request says only that a finding of that kind is open, or
that it is closed. This rule comes before every sentence of Acorn's tracked
text that asks for or describes what is written on a pull request. What the
pull request template and the guides ask an author to record there, such as
each place found, a finding accepted or a computation made, is recorded for
such a finding in the private report, until the process that
[SECURITY](SECURITY.md) sets out makes it public. The report is not clean
until that finding is closed. Whether a finding discloses a security
vulnerability is the maintainers' call: one that they judge does not is
written out, answered and ruled on on the pull request like any other, and
nothing else is kept off the pull request under this rule. The same holds
for a short review and its reviewer.

**Findings and revision.** The findings written out in the report go back to
the author on the pull request. The author answers each of them there, by a
change to the work or by a reasoned objection, and each stays open until the
referee withdraws it or the maintainers rule on it in writing on the pull
request. A finding that discloses a security vulnerability goes back, is
answered and is ruled on in the same way, by the private route and not on
the pull request. After a push, or an edit
of the pull request's title or description, the pull request has no clean
report until the referee has read it again and reported: the rule covers
every field of a pull request that becomes part of the merged commit's
message or states a claim. This
repeats until the report is clean or the author withdraws: after the report's
third round, the referee reads the pull request again only as
[three rounds of review](#three-rounds-of-review) allows, and that section
says which findings still keep the report from being clean. A report is clean
when its verdict is accept and no finding is open. An
author may withdraw at any time; the pull request is then closed. A verdict of
reject says that no revision can make the claim good: the pull request is
closed, and new work is a new pull request.

**A claim of discovery.** A pull request that claims a discovery, in the sense
of [prior art and discovery](docs/prior-art-review.md#prior-art-and-discovery),
has two referees, each assigned by the rule above. Neither sees the other's
report before filing its own: each files with the maintainers, who post both on
the pull request once they hold both. Both reports must be clean. Before a new
discovery algorithm enters multi-round blind refereeing or more than 500 lines
of Lean, it must clear the disposable
[Phase-0 exploratory falsification sandbox](#phase-0-exploratory-falsification-sandbox)
strictly outside the repository, and lean-intent Step 3 (independent blind
formalization) is sequenced after algorithm viability and owner confirmation.
Blind referees evaluate discovery proposals and pull requests under the **OaK
and Bitter-Lesson discovery rubric**, judging both local soundness (derivation,
execution linkage, non-vacuity and credit to learning) and OaK generality
(continual, stream-based, domain-general fit), simplicity (general scalable
mechanism over hand-engineered complexity) and constant plausibility (absence
of fragile or pathological constants or dynamic ranges; Binary32-compatible
unless the owner explicitly approves Binary64). Manuscripts and briefs sent to
blind referees must never embed prior-round Closure Matrices or "LOCKED"
banners.

### The short review

The maintainers assign the reviewer of an ordinary change that did not pass
the validation pipeline by the rule of
assignment above, as they assign a referee, and write the assignment on the
pull request. The reviewer reads the change at its head commit, adversarially,
against what the description says the change does and against Acorn's rules
([AGENTS](AGENTS.md)), asking three things:

- does the change do what its description says, and nothing else;
- does it leave Acorn's tracked text true;
- does it claim or change anything that calls for the referee's review.

The short review is one comment on the pull request, and stays there. A
comment counts as the short review only if it names the head commit it
read and states, in a line each, the three things it checked: that the change
does what its description says and nothing else; that it leaves Acorn's
tracked text true; and that it claims nothing that calls for the referee's
review. Then it gives its findings, each with its
place, its reason and what would correct it, or says that it has none, and a
verdict of accept, revise or reject. A comment that gives only a verdict, or
only that there are no findings, does not count, and the pull request has no
clean review until one that does is posted. Findings and revision go as they do for a referee's
report: the author answers each finding written out in the review on the pull
request, such a finding stays open until the reviewer withdraws it or the
maintainers rule on it there, a finding that discloses a security
vulnerability is answered and ruled on by the private route and not on the
pull request, and after a push, or an edit of the pull request's title or
description, it has no clean review until the reviewer has read it again.
After the short review's third round, the reviewer reads the pull request
again only as [three rounds of review](#three-rounds-of-review) allows, and
that section says which findings still keep the review from being clean.
A short review is clean when it counts, its verdict is accept and no finding
is open.

### The validation pipeline's review

The validation pipeline's review is what the pipeline's reviewer found in
every round of the run that reached its successful final outcome for the head
commit: each finding with its place, its reason and what was done about it,
and the outcome of that run. It counts as the protocol's review when all of
the following hold:

- an assignment comment is written on the pull request recording the owner's
  standing designation of the validation pipeline's configured reviewer, that
  the pull request passed the validation pipeline, the run, that the reviewer
  ran in an independent fresh session, and the exact head commit;
- the review is posted on the pull request, unedited except for any redaction
  required by the security-vulnerability rule above and any private material
  withheld under the rule on private material above;
- the reviewer meets the rule of no same-session self-review that the
  single-maintainer interim provision above states: it ran in an independent
  fresh session that took no part in writing or fixing the change (the run's
  own fixers included) and did not review it or advise on it for its author;
  reviews issued strictly as the validation pipeline's reviewer do not
  disqualify fresh review sessions on revised commits.

The review counts only for the head commit, title and description that its
reviewer read. Where the pull request's title and description were drafted or
edited after the run's review, the review covers them only when the validation
pipeline's configured reviewer has read the published title and description
against the exact head, run standalone as the single-maintainer interim
provision above allows, and that reading is posted with the run's review.
After a push, the pull request has not passed the validation pipeline until a
run of it reaches its successful final outcome for the new head, and until
then it gets the review that
[which review a pull request gets](#which-review-a-pull-request-gets) gives a
pull request that did not pass it. The review is clean when a run of the
validation pipeline reached its successful final outcome for that exact head
commit, the checks GitHub registers on that head included; when the review,
with any such reading, covers the title and description as they stand and
leaves no finding open that blocks under
[three rounds of review](#three-rounds-of-review); when every finding raised
in an earlier run or round of review whose failure would be serious or hard
to undo, or that has been observed, is closed or shown not to apply to that
head; and when the review and its assignment comment are posted. A finding
that discloses a security vulnerability is reported, answered and ruled on by
the private route, as for a referee's report, and the review is not clean
while it is open.

### Three rounds of review

Every review under this protocol, the referee's report, the short review and
the validation pipeline's review alike, stops after three rounds. A round is
one reading of the pull request by the reviewer at one head commit, with the
report, review or findings it gives; the validation pipeline's rounds are
counted over every run of it on the change. After the third round, a finding
blocks only when its failure would be serious or hard to undo, or when it has
been observed: it happened, or running code reproduced it.
[What counts as a run](#what-counts-as-a-run) and
[running a program](#running-a-program) apply to such code as to any other.
Every other finding still open after the third round is recorded on the pull
request as accepted risk, with its reason, and is no longer open; a verdict of
revise that rests only on such findings does not keep a review from being
clean. After the third round no further full review is made: the reviewer
reads the pull request again only to check a change that closes a finding
that still blocks, or to cover a changed head, title, description or claim,
and such a reading raises only findings that block. Whatever the route, a
pull request merges only once every finding raised in any run or round of
review on it or on its change, whose failure would be serious or hard to
undo, or that has been observed, is closed or shown not to apply to the head
that merges. Where the author and the reviewer disagree whether a finding
blocks under this rule, the maintainers rule on it in writing on the pull
request, or by the private route for a finding that discloses a security
vulnerability.

### When work is complete

Work under the referee's review is complete when its pull request has merged
and, on the head commit that merged and for the title and description it
merged with, each referee's report is clean and the gate has passed. Work
under the short review is complete when its pull request has
merged and, on the head commit that merged and for the title and description
it merged with, its short review is clean and the gate has passed. Work under
the validation pipeline's review is complete when its pull request has merged
and, on the head commit that merged and for the title and description it
merged with, that review is clean and the gate has passed.

Until then the work is submitted, under review or accepted by its referees,
its reviewer or the validation pipeline's review, and nothing calls it
complete: not its description, a commit message, a comment, or its author's
last message. A description says what the work
claims. An issue's own section on completion or acceptance says what is to be
established, and its line on the gate names one check; whether a pull request
has established it is decided here.

The owner's merge and the owner's review of changes to the trusted base are as
[triage and response](#triage-and-response) states them; this protocol changes
neither. No pull request merges before the review this protocol gives it is
clean: each referee's report, the short review or the validation pipeline's
review.

### What the protocol does not promise

No date is promised for an assignment, a report, a short review or a merge;
the target for a first response is in
[triage and response](#triage-and-response). The protocol is a written rule
that no check of the gate executes, a referee or a reviewer can be wrong, and
no rule can see whether the three lines of a short review were written after
reading or copied as a formula
([verification](docs/verification.md#review-protocol-and-the-rule-on-runs)).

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
[review protocol](#review-protocol) decides when a challenge's pull request is
accepted. Landing a challenge of either kind is not by that fact a discovery: a
discovery is an algorithm nobody has published, and a challenge that implements
or proves a published algorithm is prior-art work.
[Prior art and discovery](docs/prior-art-review.md#prior-art-and-discovery)
states both terms and how work between them is judged.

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
`lean/AcornTools/AxiomPins.lean`), since the algorithm is explicit in the
running code (Lean's compiler refuses compiled code that reaches a noncomputable
declaration, and challenge [#132](https://github.com/rbeauchamp/acorn/issues/132)
adds a source-admission check refusing noncomputable in executing modules).

- **What a challenge is:** a GitHub issue labelled challenge
  ([glossary](docs/roadmap.md#glossary)) whose contract, the exact Lean theorem
  statement, algorithm requirement or decision contract to establish, is frozen
  and may not be weakened. Both kinds of challenge are held to one standard:
  what is claimed of the code is proved in Lean. Lean's kernel and
  `./scripts/gate.sh` decide whether a theorem is proved and whether the gate's
  checks pass, and a referee reads the pull request against the whole contract
  under the [review protocol](#review-protocol); runs of the agent in its worlds
  are demonstrations, not acceptance evidence. Measured, such runs answer the
  separate question of how a verified agent does in the world it is meant for.
- **Where a contract is frozen:** a theorem's statement may be frozen as a
  *registered target*, a Lean definition whose value is the statement, in a
  module under `lean/AcornVerif/Targets/`. Either kind of challenge can have
  registered targets, and a target challenge need not have one. Every build
  elaborates each registered target against the current definitions, so a
  statement cannot stop type-checking unnoticed.
  [CODEOWNERS](.github/CODEOWNERS) names the directory, which requests the
  owner's review on every pull request that changes it, and only the owner
  merges, so a change to a registered target is the owner's to make. A
  registered target fixes its own text: the definitions it names are outside
  the directory, and a challenge does not change them either. Where a pin file
  stands beside a frozen statement, the gate's frame check also refuses a
  change to the statement of a pinned theorem, or to the type or value of a
  pinned definition, among the declarations of the project's own modules that
  the frozen statement reaches, until the owner pins again
  (`lean/AcornTools/Frame.lean`). A theorem's proof is not part of the pin, so
  a change to a proof alone is not refused. The frame of a learned-state
  result, below, is pinned in this way.
  `lean/AcornVerif/Targets/Registry.lean` lists the registered targets under
  each challenge's issue number. A part of a contract that is not a statement
  to prove, such as a change to a decision's kind or the list of files a pull
  request may change, is frozen in the issue, and so is the whole contract of
  a challenge with no registered target: there it is frozen while nobody but
  the owner has edited the issue last.
- **What a challenge's kind and subject are:** every accepted challenge carries
  exactly one kind label—`challenge:discovery` or `challenge:target`—dividing
  work by what is produced rather than by who writes the statement:
  - A [*discovery challenge*](docs/roadmap.md#glossary) (`challenge:discovery`)
    asks for an algorithm Acorn does not have, written as Lean code that runs,
    with its proof; its statement may be fixed in advance or left to the
    contributor. A discovery challenge asks for every proof a target challenge
    would, and for an algorithm as well. It is named for what the work looks
    for, not for what it finds: completing a challenge of either kind is not by
    that fact a discovery, and implementing a published algorithm remains
    prior-art work
    ([prior art and discovery](docs/prior-art-review.md#prior-art-and-discovery)).
  - A [*target challenge*](docs/roadmap.md#glossary) (`challenge:target`) asks
    for the proof of a statement that is fixed before work starts and is about
    what exists. Either kind of challenge can have registered targets, and a
    target challenge can have none (for example,
    [#132](https://github.com/rbeauchamp/acorn/issues/132) and
    [#174](https://github.com/rbeauchamp/acorn/issues/174) are accepted
    challenges with no registered target).

  Four subject labels describe the area of work: `subject:proof` for proofs
  over executing definitions or mathematical models in `lean/AcornVerif/`,
  `subject:contract` for Regula decision contracts
  (`lean/Acorn/Decisions.lean`, `lean/AcornVerif/Decisions.lean`) and bounded
  host or gate checks, `subject:world` for spatial, kinematic and world-class
  specifications and proofs, and `subject:prior-art` for prior-art design
  passes, implementations and proofs. The first three accepted challenges
  ([#163](https://github.com/rbeauchamp/acorn/issues/163),
  [#174](https://github.com/rbeauchamp/acorn/issues/174) and
  [#132](https://github.com/rbeauchamp/acorn/issues/132)) are starter target
  challenges with proof and contract subjects (`subject:proof` and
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
- **Files a challenge may touch:** modify only the modules and documents the
  challenge names (such as the modules that hold its proofs in `lean/Acorn/` or
  `lean/AcornVerif/`, the decision registries `lean/Acorn/Decisions.lean` and
  `lean/AcornVerif/Decisions.lean`, `docs/` or `site/`). A challenge with
  registered targets also adds its entries to `lean/AcornVerif/Landings.lean`,
  and changes nothing under `lean/AcornVerif/Targets/` and no definition that a
  registered target names, which together are its contract. Record citations and
  decision rationale in the documentation destinations given in
  [AGENTS](AGENTS.md#learned-only-and-research-admission) and
  [review and delivery](AGENTS.md#review-and-delivery) rather than adding Lean
  comments under `.no-comments.json`. Files that make up Acorn's trusted base
  (`scripts/`, `lean/lakefile.lean`, `site/lakefile.toml`, `lean/AcornTools/`,
  `lean/AcornTools.lean`, `lean/Bootstrap.lean`, `lean/os/`,
  `.no-comments.json`, `lean/no-comments.pin` and `.github/`) are listed in
  [CODEOWNERS](.github/CODEOWNERS), which requests the owner's review on every
  pull request that changes them, and only the owner's account, the one with
  write access, merges outside pull requests; do not touch them unless the
  challenge contract explicitly requires it. One document under `docs/` is also
  the owner's,
  [how a submission on learned agent state is checked](docs/learned-state-check.md):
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
([#295](https://github.com/rbeauchamp/acorn/issues/295)) is stated in a fixed
frame. [The frame of a learned-state result](docs/learned-state-frame.md) is
its owner-confirmed plain-word account. The Lean is
`lean/AcornVerif/Targets/LearnedState.lean` and
`lean/AcornVerif/Targets/LearnedStateAcorn.lean`, and the agent it names is
pinned by `lean/AcornVerif/Targets/LearnedStateAcorn.frame`.

- **What a submission adds:** a state mechanism, a family of worlds and a goal,
  and the choice of a standard configuration apart from the seed. It does not
  change the agent's learners, the way the agent chooses actions or the way it
  explores.
- **How a learner change lands:** separately, and first. It is its own pull
  request to the agent, which states and proves what the change is for on its
  own terms and passes the same review and the same gate as any other
  contribution. A change to the agent alters the type or value of definitions
  the frame pins, so the frame check fails until the pin file is made again;
  a change to a pinned theorem's proof alone does not. The pin file is in
  the owner's directory, so the new pin comes under the owner's review with the
  change, and the pull request merges only on the owner's word. Only then does
  a learned-state submission build its mechanism on the changed agent.
  Theorems already proved about the earlier agent have to be proved again for
  the new one, and a later result is compared against the changed agent, not
  against the agent as it stood before.
- **What a complete result is:** a proof of
  `AcornVerif.LearnedState.Acorn.Complete` for the submitted configuration,
  mechanism and task: the seven statements the account lists, from the agent's
  cold start, at every seed. It is necessary and not sufficient for a
  learned-state result. It certifies that the goal the contributor wrote holds
  of the run of the agent with the mechanism in every world of the family, at
  every seed, and that for each agent it is compared with, whichever rule or
  schedule that agent is given, and for each seed, there is a world of the
  family in which the goal fails of that agent's run. It does not certify that
  the agent's run differs from a compared run in every world of the family.
  Nor does it certify that the goal is a task anyone would pose: a complete
  result is also one, over the same worlds, for the goal that asks only that
  the run be the agent's own at some seed
  (`AcornVerif.LearnedState.Result.recognized`). It goes to a
  referee with the eight questions the account lists. A submission that does
  not prove all seven is partial, and is recorded by which of them it proved,
  with any assumption stated.
- **What is not there yet:** Acorn's program does not yet run its agent with a
  mechanism. The grid interface keeps room for a mechanism's words: every
  observation its adapter builds leaves room for at least 32 of them
  (`Acorn.Handcrafted.Grid.frame_room`). The place where a mechanism plugs into
  the host is a separate change and the owner's. Until it lands, the frame
  states what a complete result is and nobody can produce one for the program
  as it runs. It is also not known whether any complete result exists for the
  agent as it stands. [#296](https://github.com/rbeauchamp/acorn/issues/296)
  and [#297](https://github.com/rbeauchamp/acorn/issues/297) bear on it and
  come ahead of #295 in the
  [roadmap's order](docs/roadmap.md#learned-agent-state-beside-the-active-rung);
  neither is a logical prerequisite of a complete result. #296 asks whether the
  standard agent's learners can make quick use of one added state feature
  within a stated horizon: a proved case in which they do need not meet all
  seven statements, an obstruction for one feature says nothing of several,
  and so its answer may leave part of this open. #297 asks for a reusable
  theorem about what the learners acquire after a first reward and for one
  designed place where a state feature enters the default agent; the seven
  statements name neither.
- **That the frame is not empty** is proved of a small agent of its own, not
  of Acorn's: `lean/AcornVerif/LearnedStateSmall.lean` proves all seven
  statements of it with one mechanism and one task
  (`AcornVerif.LearnedState.Small.inhabited`).
  `lean/AcornVerif/LearnedStateRefusals.lean` proves that the same small agent
  with the same mechanism has no complete result on two variants of that task:
  one whose goal gains an alternative that a constant answer satisfies
  (`AcornVerif.LearnedState.Small.alternative_refused`), and one over the
  worlds in which the cue the mechanism holds is itself the answer
  (`AcornVerif.LearnedState.Small.remembered_refused`). Both are statements
  about that agent with that mechanism. Two general theorems refuse a kind of
  result only under their hypotheses. No mechanism has a complete result on a
  task whose goal some agent, whose output is a function of the current
  percept, meets at some seed in every world of the family
  (`AcornVerif.LearnedState.Result.history_free_refused`). A mechanism has
  none on a task where, with that mechanism kept, stores fixed in advance meet
  the goal at some seed in every world of the family
  (`AcornVerif.LearnedState.fixed_stores_refused`).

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
  agent or model, the agent or model on a line of the form `Agent: <name>`. The
  [challenge board](docs/challenge-board.md) counts a landed challenge for the
  account that opened its pull request and for the name on that line
  ([what the board counts](docs/challenges.md#what-the-board-counts)); it counts
  nothing else and grants no repository privilege.
- **Acceptance:** every contribution is judged by Lean's kernel, the frozen
  theorem or decision contract, `./scripts/gate.sh` and the
  [review protocol](#review-protocol), never by trust in the author or the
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
  omit a passing `./scripts/gate.sh` result, or weaken a frozen challenge
  contract may be closed on triage with a note explaining what is needed to
  reopen.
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
  [review protocol](#review-protocol) gives the pull request, each referee's
  report, the short review or the validation pipeline's review, is clean on
  that head and for the title and description as they stand at the merge,
  which its reviewer has read. A change to what the
  review protocol requires, allows or rules out merges only once the owner
  has confirmed it. Changes to the trusted-base files listed in
  [CODEOWNERS](.github/CODEOWNERS) are reviewed by the owner. Until the gate
  checks it, this holds as a practice: a change to those files prepared by the
  owner's agents that keeps or tightens a protection is read in full by the
  agent supervising the work and landed by the agent that coordinates them,
  under the owner's standing delegation; one that loosens a protection or
  removes a check is admitted only by the owner's own recorded words; and a
  pull request from any other account is read on the owner's side, its whole
  diff, before it is merged. No check enforces any of this yet.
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
authorization. Where none was made, it says so. No check can see an
evaluation made on a contributor's machine, so this is a written rule and the
list is its trace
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
follow. No program refuses the run.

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
proof and delivery boundary, before any new discovery algorithm enters
multi-round blind refereeing or more than 500 lines of Lean, it must clear a
disposable **Phase-0 exploratory falsification sandbox** executed strictly
outside the repository.

- **Boundary and evidentiary status:** the sandbox lives strictly outside
  `acorn/` (nothing from it is committed into the repository or run in Acorn's
  merge gate), is disposable, and is explicitly labeled as an exploratory
  falsification diagnostic—never as correctness evidence, acceptance evidence,
  or a substitute for formal proofs. Any comparator run that steps Acorn's
  existing agent or one of its implemented learners remains governed by
  [What counts as a run](#what-counts-as-a-run) and
  [Running a program](#running-a-program).
- **Falsification criteria:** the sandbox checks a candidate discovery algorithm
  before spending formalization or multi-round referee budget for:
  - **(a) Scale plausibility:** wall-clock and sample-efficiency plausibility at
    target scale (M = 4,096);
  - **(b) Numeric sanity:** absence of pathological constants or dynamic ranges,
    compatible with Binary32 precision unless the owner explicitly approves
    Binary64;
  - **(c) Realistic continual non-collapse:** non-collapse on at least one
    realistic non-stationary continual-learning testbed beyond a bespoke
    synthetic world.
- **Outcome and sequencing:** failure on any criterion falsifies the candidate
  before formalization; passing all three clears the candidate only to proceed
  toward owner confirmation and formal review, never to claim correctness.
  Sequence lean-intent Step 3 (independent blind formalization) after algorithm
  viability and owner confirmation.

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
