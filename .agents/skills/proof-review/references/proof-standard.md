# Proof scoring standard

Apply [AGENTS: Correct by construction](../../../../AGENTS.md#correct-by-construction)
for the evidence ordering, implementation linkage and compute-frugality policy.
This document supplies the questions that turn that policy into a review.

### Match the claim to its evidence

For each changed guarantee and inherited guarantee the reviewed behavior relies
on, check the following. These are reasoning questions, not a required record:

- **Claim and domain:** the exact property, legal states and representations;
  distinguish machine arithmetic from mathematical values.
- **Hypotheses and bounds:** assumptions, admission predicates, symbolic inputs,
  loop/length limits and the domain actually quantified by the owner.
- **Enforcement and execution link:** the owning type, derivation, theorem or
  gate; every relevant construction/write/load path; how the checked statement
  reaches the actual implementation, including explicit trusted boundaries.
- **Composition and mission:** state the end-to-end property the user relies on.
  For producer/receiver boundaries, prove emitted values satisfy admission and
  preserve meaning; matching names, shapes or generated code is insufficient.
  Do not assume receiver admission in the theorem claiming compatibility. For
  lifecycle work, distinguish safety from progress: trace owned blocking work
  through completion and errors, naming any dependence on future external input.
- **Limits and closure:** what remains assumed, bounded or unresolved, and the
  simplest sound strengthening where needed, with initial and recurring cost.

A proof checks its supplied statement. Names, attributes, private fields,
non-Copy tokens, passing proof counts and documentation are not substitutes for
checking that linkage. A legal operation sequence that violates the claimed contract is a
finding even if current callers avoid it; distinguish that gap from an observed
runtime failure. A source pin detects changes to reviewed code, and an emitted
constant link checks constants; neither alone proves implementation correspondence.

Select challenges relevant to the claim; these are reasoning prompts, not a
required set of probes or a reason to expand into a whole-repository audit:

| Claimed guarantee | Discriminating check |
|---|---|
| Universal numeric behavior | Inspect quantified input representations and assumptions; one special value does not cover every encoding of its class. A ground identity is adequate for a genuinely ground claim. |
| Exhaustive domain | Trace inventory generation back to the domain declaration; check whether an added variant can escape the inventory or its required metadata. |
| Capability or encapsulation | Trace minting, owner association, reuse, interleaving, accessors and restoration; one-use or field privacy alone may not enforce the promised invariant. |
| Arbitrary traversal/history | Identify the invariant, base case, preserved transition and linkage to the actual traversal. A bounded harness establishes only its bound unless a valid induction supplies the rest. |
| Evidence or accuracy attribution | Match the precise predicate to its owner; separate diagnostics from closure, rounded identities from approximation bounds, and audit agreement from universal preservation. |
| Behaviour resting on an operating-system call | Read what that call's own manual or source says a success establishes, on each platform the code builds on, and compare it with the claim and its callers' reports. Naming the call as trusted does not state what it establishes; a report wider than the call's documentation is a finding. Re-derive an argument resting on the order of several such calls for each path those calls can take, not only once. |

Prefer a structural argument or compiler rejection. Use a disposable mutation
when it discriminates between the claimed enforcement and a plausible bypass;
the diagnostic is not permanent closure. Do not reject an honestly bounded
guarantee for lacking an unclaimed universal, or inflate proof bounds to replace
an available inductive argument.

### Credit to learning

Ask two more questions of every claim that the agent learned something, or that
a result comes from what it learned—plus a third for multi-subsystem
compositions and whole-agent architectures. A review that the author runs tends
to miss them, because each can fail while the proof is sound and the statement
reads well.

- **Does the theorem survive if the learner it credits is removed?** Keep
  everything else the change adds, and replace the outputs of the credited
  learner by outputs that do not depend on experience. If the statement still
  holds, the theorem does not establish that the result comes from learning.
  Report the claim of learning as not established by that theorem.
- **Is every hypothesis about the agent's state derived from the cold start?**
  The cold start is the agent as its construction leaves it, before its first
  percept. A hypothesis that weights, traces or other learned state already
  have some value assumes what learning was to show. Each such hypothesis
  needs a theorem that the executed agent reaches that state from the cold
  start, for every seed the claim covers (under either a deterministic all-seed
  statement or a stochastic proof-shaped finite-time expected regret /
  high-probability bound per
  [proof-shaped specifications](../../../../CONTRIBUTING.md#proof-shaped-specifications);
  for single-subsystem model or planning operator components, universal
  executing-code contraction/soundness from cold start plus universal
  capability or approximation separation against the public/zero operator class
  and experience-free/stopped-learning stubs). Where one has none, the theorem
  is a result with a premise: report it as that, and the claim of learning as
  not established.
- **Compositional non-decomposability (for multi-subsystem compositions and
  whole-agent architectures):** On one shared, non-decomposable world class and
  goal (excluding disjoint-union padding and parallel-channel product goals
  whose sub-goals factor onto independent observation/action slices), does the
  theorem survive under any single uncomposed constituent, under sound
  (repaired) naive or published wiring across any admissible non-degenerate
  parameter configuration, or under a READ public solver meeting the same
  information, setting, and resource assumptions (D6)? If so, the compositional
  advance is not established ([A claim of discovery](../../../../docs/review-protocol.md#a-claim-of-discovery)).

### Evidence and compute cost

Flag measured universals and unnecessary certified re-execution under the
[engineering policy](../../../../AGENTS.md#correct-by-construction). Flag a run,
smoke test or diagnostic that is proposed or reported where derivation or proof
answers the question. Read the pull request's list of computations against
[what counts as a run](../../../../CONTRIBUTING.md#what-counts-as-a-run): a
computation that steps the agent or one of its learners, and whose value no
theorem of the pull request checks, is a run under any name, and one missing
from the list is a finding. Check that
empirical claims follow [CONTRIBUTING](../../../../CONTRIBUTING.md#scientific-evidence),
including prospective criteria, run identity and uncertainty. Name a missing
proof obligation rather than replacing it with a measurement.

### A witness is still a test, whatever language it is in

`∃ x, f x ≠ g x` in Lean is a hand-picked instance wearing a proof assistant's
hat. Reject it as a closure exactly as you would reject a unit test. The
closure is the **universal**: quantify over the whole domain, or — better —
state the discrepancy as an identity that holds everywhere,

```text
∀ x, f x - g x = <explicit expression>
```

which characterises the difference completely instead of exhibiting one case of
it. If a reviewer proposes "add a Lean example showing the bug", translate it
the way the table below translates every other test-shaped instinct.

## Findings that are invalid here — reject on sight

Do not report, and reject if a sub-agent returns them:

- "Add a unit / integration / scenario / property test."
- "Add a regression test for this bug."
- "This code path is untested."
- "Increase coverage."
- "Add a runtime assertion to catch X" — when a type could make X
  unrepresentable. Say that instead.

Respect documented nonfatal isolation paths: telemetry delivery must not affect
the learning run, and the viewer can drop slow-browser frames, recover locks,
or absorb log-write failures where its contract permits that behavior. This is
not a blanket exemption for either directory. Check the owning contract before
flagging or accepting an absorbed error; required fault visibility, argument
validation, persistence status, and lifecycle correctness still apply.

## Translate, don't discard

A test-shaped instinct usually points at something real. Restate it:

| Test-shaped instinct | What to report instead |
|---|---|
| "untested edge case" | which type change makes the case unrepresentable |
| "no regression test" | the Lean theorem or typed admission that closes it permanently |
| "assert this at runtime" | the refinement type, or a compiler-exhaustive match or theorem over the actual closed type |
| "untested numeric behaviour" | a refinement over the relevant machine domain; a one-step proof needs the invariant and induction that justify composition |
| "no test for this algorithm" | the theorem for the claimed property and its execution link; generated constants establish only that part of the correspondence |
| "behaviour might silently change" | the owning semantic guarantee and the audit's explicitly limited mutation coverage |

A compiler check closes a finite-domain claim only when the domain is actually
closed by its type and the check covers every constructor. An exhaustive match
on `Acorn.Departure` cannot silently omit a new constructor. Hand-listing a few
values from an open domain is still sampled checking, even during compilation.
