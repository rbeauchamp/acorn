# Review protocol

One protocol governs every pull request, whoever wrote it: an outside
contributor, an agent they direct, the owner or one of the organization's
agents. It decides when work is complete. No statement by an author decides
that, and neither does a passing gate or the verdict of a reviewer the author
chose.

The maintainers are the owner and the organization's agents
([triage and response](../CONTRIBUTING.md#triage-and-response)); a human maintainer is the owner
or another person granted maintainer authority on the repository. The
maintainers' validation pipeline is the
no-mistakes pipeline that the maintainers run on a change, configured by
`.no-mistakes.yaml`. Its reviewer, a model that the maintainers configure and
never one that an author chooses for a pull request, reads the change; the
pipeline's fixers repair what the review finds, and the pipeline runs the
merge gate on the commit, pushes it and opens or updates the pull request.

## Which review a pull request gets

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
[challenge](roadmap.md#glossary), or an issue that asks for a proof or a
[discovery](roadmap.md#glossary), or when it claims learning or discovery.
It is a specification change when it adds or changes the statement of a theorem
about the agent, which is a theorem that says what the executed agent or one of
its learners does, or when it adds or changes a specification, which is a
statement of what is to be established, such as a registered target, an intent
record, a decision contract, the [mission contract](mission-contract.md),
an issue's contract or the [viewer specification](viewer-ux.md). Every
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
of their choice, as [AGENTS](../AGENTS.md#review-and-delivery) and the review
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

## The gate on the exact head

GitHub runs the gate on a pull request's head commit and shows the job's result
on the pull request, where the contributor and the maintainers see the same
result. What the absence of a run or a failed run says of the checks is under
[working on code and proofs](../CONTRIBUTING.md#working-on-code-and-proofs). Before
a merge, the maintainers confirm the gate's pass on that exact head commit, by running
`./scripts/gate.sh` on it ([merge authority](../CONTRIBUTING.md#triage-and-response)). A result
on an earlier head counts for nothing.

## The referee's review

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
[triage and response](../CONTRIBUTING.md#triage-and-response). Under this provision, the reviewer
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
[proof standard](../.agents/skills/proof-review/references/proof-standard.md),
which includes its two questions on credit to learning, and against
[AGENTS](../AGENTS.md). It reads the Lean statements themselves, not their names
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
[SECURITY](../SECURITY.md) names, and what is said of it afterwards goes by that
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
[SECURITY](../SECURITY.md) sets out makes it public. The report is not clean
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
of [prior art and discovery](prior-art-review.md#prior-art-and-discovery),
has two referees, each assigned by the rule above. Neither sees the other's
report before filing its own: each files with the maintainers, who post both on
the pull request once they hold both. Both reports must be clean. Before a new
discovery algorithm enters multi-round blind refereeing or more than 500 lines
of Lean, it must clear the disposable
[Phase-0 exploratory falsification sandbox](../CONTRIBUTING.md#phase-0-exploratory-falsification-sandbox)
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

## The short review

The maintainers assign the reviewer of an ordinary change that did not pass
the validation pipeline by the rule of
assignment above, as they assign a referee, and write the assignment on the
pull request. The reviewer reads the change at its head commit, adversarially,
against what the description says the change does and against Acorn's rules
([AGENTS](../AGENTS.md)), asking three things:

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

## The validation pipeline's review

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

## Three rounds of review

Every review under this protocol, the referee's report, the short review and
the validation pipeline's review alike, stops after three rounds. A round is
one reading of the pull request by the reviewer at one head commit, with the
report, review or findings it gives; the validation pipeline's rounds are
counted over every run of it on the change. After the third round, a finding
blocks only when its failure would be serious or hard to undo, or when it has
been observed: it happened, or running code reproduced it.
[What counts as a run](../CONTRIBUTING.md#what-counts-as-a-run) and
[running a program](../CONTRIBUTING.md#running-a-program) apply to such code as to any other.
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

## When work is complete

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
[triage and response](../CONTRIBUTING.md#triage-and-response) states them; this protocol changes
neither. No pull request merges before the review this protocol gives it is
clean: each referee's report, the short review or the validation pipeline's
review.

## What the protocol does not promise

No date is promised for an assignment, a report, a short review or a merge;
the target for a first response is in
[triage and response](../CONTRIBUTING.md#triage-and-response). The protocol is a written rule
that no check of the gate executes, a referee or a reviewer can be wrong, and
no rule can see whether the three lines of a short review were written after
reading or copied as a formula
([verification](verification.md#review-protocol-and-the-rule-on-runs)).
