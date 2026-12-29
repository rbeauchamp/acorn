# Performance engineering in service of the mission

## Plain-English overview

Imagine packing an expedition kit for a long solo crossing. Extra weight slows every step and burns limited energy, yet tossing away safety ropes just to shave ounces off the pack would be reckless—and spending weeks hand-polishing a tent peg nobody needs wastes time better spent plotting the route. Good field engineering keeps the pack light enough for real-time travel while leaving every safety guarantee intact.

Continual-learning agents live under the same balance. Guided by [Acorn's mission](../MISSION.md), Rich Sutton's Options and Knowledge architecture, the Big World Hypothesis, and the Alberta Plan for artificial intelligence research, Acorn aims for real-time, single-step learning and planning with modest memory and compute. This policy governs when optimization work is worth doing, how to bound its effort before writing code, how to write fast native code in Lean without weakening mathematical guarantees or floating-point precision, and how to keep contributor verification economical without skipping a single checked property.

## Policy scope

This is the durable policy for balancing execution efficiency with algorithmic
progress, correctness and scientific qualification. Apply it when selecting
work, designing shared abstractions and reviewing changes. The scoped work item
owns priorities and budgets.

## What performance is for

[Oak Lab's mission page, as archived](https://web.archive.org/web/20260909143403/https://oaklab.ai/mission), speaks of continual, batch-size-one
learning and planning in real time with low compute and energy use. Correctness,
useful learning and feasible resource consumption guide the requirements below.

Performance work is warranted when it enables an identified research or
operating requirement, prevents a material resource regression, or addresses an
explicitly prioritized performance contract. Prioritize costs that affect the
intended research or interaction.

## Select and bound the work

Set performance requirements from each research or operating milestone's
throughput, latency and memory needs. Each specified operating contract retains
its own acceptance criteria.

Before substantial optimization, state the decision in the active issue:

- **Need:** the research milestone or operating requirement affected, with the
  relevant workload, scale and host assumptions. Specify the needed experiment
  completion time or learning throughput, memory ceiling and interaction
  latency where applicable. Distinguish startup from steady execution and
  finite observations from lifetime requirements. Do not invent owner limits.
- **Evidence:** whether existing derivations and observations already answer
  the question. If adequacy is unknown, identify the smallest authorized check
  that can resolve it; do not presume either adequacy or a blocker. For an
  irreducibly empirical physical effect, name the platform-dependent `UNKNOWN`
  and why deduction cannot settle it.
- **Cost and decision:** the expected enabling benefit, competing algorithmic
  or qualification work, and a bounded budget for implementation, proofs,
  review and measurement. Include assistant compute cost and recurring
  maintenance, not only benchmark duration. Set acceptance, regression,
  uncertainty and stopping rules before collecting decision-bearing results.

When the required operating budget is met, prioritize the next authorized
algorithmic or qualification milestone. An explicit stronger performance
contract still requires its own resolution; operational adequacy does not
silently waive it. When performance blocks that milestone, prefer a reusable
numeric, storage, ownership or traversal improvement over repeated tuning of
individual algorithms. Routine implementation should follow the practices below
without requiring a new profiling campaign or separate approval for every edit.

Stop a bounded effort when its decision is resolved, its declared stopping rule
is reached or its budget expires. Reject candidates under the declared rules;
continue only within the remaining authorized scope and budget. Keep useful
results and limitations in the existing record.
Do not automatically renew the budget or replace rejected candidates with a
broader redesign. If recurring bespoke tuning makes the implementation strategy
too costly, present that architectural tradeoff to the owner before more work.
There is no fixed percentage of project effort reserved for optimization.

## Lean implementation practices

Check the pinned compiler and runtime when applying Lean's native execution
guidance. Inspect the generated behavior for the workload being optimized.

- **Ownership:** consume state so updated arrays can be uniquely owned. Avoid
  retaining an entire prior state through a closure or observer when only small
  metadata is needed. Sharing is legitimate when required by semantics; inspect
  generated reuse/copy paths before attributing a cost to source syntax.
  [Reference counting](https://lean-lang.org/doc/reference/latest/Run-Time-Code/Reference-Counting/).
  In `packages/acorn-primitives/AcornPrimitives/FeatureConsumers.lean`, `Acorn.Features.takeOut` reads element
  `index` and overwrites slot `index` with its stand-in argument, and is marked
  `@[noinline]` so both operations precede caller use of the taken element. Both
  `Acorn.Features.detachedUpdate` (called by option-table updates in
  `Acorn.Handcrafted.TemporalControl` and `Acorn.Handcrafted.DrawFirst`, with
  value equality proved in `Acorn.Features.detachedUpdate_eq`) and
  `Acorn.Features.detachedUpdateCosted` (called by `Controller.creditStepCosted`
  in `packages/acorn-primitives/AcornPrimitives/Sarsa.lean`, whereas `Controller.stopStepCosted` and
  `Controller.terminalCosted` map all rows via `Costed.mapVector`) pass the next
  slot's element `(index.val + 1) % size` as the stand-in into slot `index`—for
  example, on `[a, b]` at index `0`, `takeOut` reads `a` and produces `[b, b]`—so
  slot `index` temporarily holds a second reference to the next element while
  the update runs before overwriting slot `index` with the updated element. The
  runtime can then reuse the taken element's storage in place only under three
  unchecked conditions: the vector is uniquely referenced by that call (`RC = 1`),
  the element appears in no other slot and has no other reference, and `size > 1`;
  where any fails, the update writes to copies with the same result. Likewise,
  `Acorn.Features.Skill.stepTemporal` destructures the policy step's result
  before crediting the model under the same unproved runtime-exclusivity
  expectation. `@[noinline]` on `Acorn.SwiftTdDriver.execute`,
  `Acorn.ControlDriver.execute`, `Acorn.FeatureDriver.execute`, and
  `Acorn.TemporalDriver.execute` keeps initial learner/consumer storage
  dynamically allocated instead of hoisted into shared process-global terms,
  whereas `@[noinline]` on `Acorn.TemporalDriver.diagnosticAssignment` keeps
  that entry's route linear.
- **Arithmetic:** favor native machine scalars through hot calculations when
  their correspondence with the admitted representation is established. Avoid
  repeated word/float conversions where a shared, proved implementation can
  preserve every required rounding boundary and exceptional-value behavior.
  Native arithmetic does not authorize reassociation, fast math, altered NaN
  semantics or replacing a specified numerical recipe with another function.
  [Floating-point numbers](https://lean-lang.org/doc/reference/latest/Basic-Types/Floating-Point-Numbers/).
  In `packages/acorn-contracts-exec/AcornContracts/Encoding.lean`, raw `Binary32` and `Binary64` values stay as
  raw machine words without passing through Lean core's Float32.ofBits or
  Float.ofBits (whose logical models canonicalize NaNs), `Binary32.key` assigns
  both `±0` encodings key `0`, and `Binary32.Finite` and `Binary64.Finite`
  `Decidable` instances apply *UInt32.decLt* and *UInt64.decLt* directly rather
  than *inferInstanceAs* (which Lean v4.36.0 unfolds into `Nat` comparisons).
  In `packages/acorn-contracts-exec/AcornContracts/Arithmetic.lean` and `packages/acorn-contracts-exec/AcornContracts/Conversion.lean`, native
  hardware operations may choose NaN sign and payload unlike Lean's
  canonicalizing float model, no FMA or custom native override is used,
  `Conversion.ofInt` converts the integer's magnitude through `UInt64`
  (*natAbs.toUInt64*), so its magnitude wraps modulo `2^64` rather than at the
  signed 32-bit `Conversion.toI32` round-trip domain (`CurrentFloat.toI32_ofInt`;
  for example, `2^31` lies outside signed 32-bit range yet converts exactly, and
  `CurrentOrder.numerical64_ofInt` proves exactness for `|value| < 2^53`), while
  `Conversion.ofI64Word` avoids intermediate arbitrary-precision `Int`
  allocation, widening/narrowing aligns IEEE-754
  fields with exact bias/shift offsets (`874` subnormal bias, `896` normal
  exponent offset, `897` smallest normal biased exponent, `925`/`926` subnormal
  shifts, `1075` binary64 integer bias, and `1150` normal overflow bound), and
  `Rounding.nearestEven` / `Rounding.wordShift64` isolate nearest-even integer
  quotient rounding. In `packages/acorn-contracts-exec/AcornContracts/Portable.lean`, `Portable.exp` classifies
  saturation directly and keeps Int32 range reduction scalar by calling
  `Portable.expExponent`, `Portable.expRemainder`, and `Portable.expScaleWord`
  directly—avoiding `Int`, modulo, `Option`, and pair allocations—while the
  pair-returning `Portable.expReduceWord` (wrapped by `Portable.expReduce`) is
  part of the specification used by `Portable.exp_eq_spec`, and input NaN words
  are preserved (`Portable.exp_nan_word`),
  `Portable.ln` maps NaN and negative inputs to positive quiet NaN
  `0x7fc00000`, and `Portable.powLoop` / `Portable.powLoopWord` multiply the
  accumulator before squaring (`Portable.powLoop_zero` returns without reading
  the base). `Word.multiplyHigh` (`packages/acorn-contracts-exec/AcornContracts/Word.lean`) computes the unsigned
  128-bit high word from four 32-bit `UInt64` limb products (`Word.multiplyHigh_eq_spec`
  against `Word.multiplyHighSpec`).
- **Storage:** inspect element layout and boxing in large containers. A scalar's
  compact representation does not imply a generic array has that layout;
  boxing may use a tagged immediate rather than a separate allocation. Choose
  reusable storage with checked initialization/read/write/admission
  correspondence. Packed storage is a candidate with proof and measurement
  costs, not an automatic recommendation to redesign every array.
  [Boxing](https://lean-lang.org/doc/reference/latest/Run-Time-Code/Boxing/).
  In `packages/acorn-primitives/AcornPrimitives/State.lean`, `ValueRule.domain90`, `ValueRule.domain95`,
  `ValueRule.domain99`, and `ValueRule.domainDifferential` pre-evaluate interval
  bounds once so `Weight.project` avoids recomputing horizons on every write,
  `LogStepSize.alphaAfter` reuses a memoized step size before falling back to
  `Portable.exp`, `NumericState.stepSize` is marked `@[inline]`, and
  `StepSizeRails.ofConfig` kernel-reduces over the three roles (`maxRecDepth 8192`).
  In `packages/acorn-primitives/AcornPrimitives/RankedFeatures.lean`, `RankedFeatures.position` reads the array
  size of `slots` directly instead of re-evaluating `Acorn.Features.rankWidth`.
- **Work and observation:** preserve required order while avoiding unnecessary
  intermediate collections, repeated invariant work and diagnostics with no
  consumer. Neither immutable code nor lists are inherently defects. Reuse
  shared folds and helpers when their semantics and lowering fit the need.
- **Execution evidence:** use the optimized native route and existing admitted
  flags. Inspect generated code for the specific unresolved cost; use bounded
  measurements for physical effects. A reduction in calls or instructions
  alone does not establish elapsed-time or peak-memory improvement.

Proof terms and subtype predicates are erased; required admission checks and
computational representations can still cost work. Keep refinements and prove
correspondence at reusable implementation boundaries. Do not weaken guarantees
to improve a benchmark. [Subtypes](https://lean-lang.org/doc/reference/latest/Basic-Types/Subtypes/).
Shorter elapsed time or lower RSS is not an energy proof.

## What our evidence supports

The current implementation uses optimized native execution and consuming runner
ownership, but shared arithmetic still crosses word/float representations and
many numeric fields use generic arrays. See [Arithmetic](../packages/acorn-contracts-exec/AcornContracts/Arithmetic.lean),
[Conversion](../packages/acorn-contracts-exec/AcornContracts/Conversion.lean),
[State](../packages/acorn-primitives/AcornPrimitives/State.lean) and
[Attempt](../packages/acorn-worlds/AcornWorlds/Attempt.lean).

Use workload-specific observations to identify infrastructure worth examining.
State the measured scope, unresolved costs and relevant implementation contracts.
Keep results with their owning work item. Scientific benefit follows the
[qualification and evidence requirements](prior-art-review.md#default-promotion-and-demotion).

Other explicit commitments remain binding until the owner changes them. Changes
to execution language or trusted boundaries require an owner decision and
correspondence arguments connecting the required guarantees to the new execution.

## Evidence for performance claims

Keep contributor verification economical within its full admission contract.
Local vandv pipeline runs execute `./scripts/gate.sh` in a tracked checkout of
the exact commit, provisioning pinned dependencies (`lean/.lake/packages`,
pinned `no-comments`, and pinned ShellCheck) idempotently as Phase 1 while
building Acorn's own compiled outputs cold in every run (fresh worktrees may
also pre-seed `lean/.lake/packages` or run `./scripts/gate.sh provision`); a
changed set of Regula or lean-intent modules that the intent bridge, decision
registries or checkers import keeps the same locked dependencies and Lake
builds only the added ones. On GitHub the verification workflow stores nothing
between runs and uses no Actions cache, running a three-phase multi-job DAG
on free 4-vCPU `ubuntu-24.04` runners
that restores SHA-256-pinned or Sigstore-attested GHCR dependency builds and
Sigstore-attested `acorn-main-base` clean-module outputs read-only with
automatic cold fallback, as detailed in
[verification](verification.md#build-and-source-inventory). One run of
`./scripts/verify.sh` bounds the cold build and every check with one fixed
deadline. Local `./scripts/gate.sh` (and cold/`DIRTY=ALL` hosted runs) runs six bounded
stages, each under its own 360-second deadline:
`./scripts/verify.sh build-executing` selects every active (non-archive),
non-deferred executing module outside `AcornVerif` and `AcornTools.AxiomPins`,
Stage-1-reachable tooling (AcornGate.stage1ToolRoots in `lean/AcornTools/Gate.lean`), non-verification local
workspace packages (`packages/*` excluding `acorn-contracts-verif`), and Stage-1
core executables (AcornGate.isStage1CoreExecutable, deferring Stage-2-only audit
executables AcornGate.isStage2ToolExecutable to the verification stages; deferred
AcornViewer and AcornMicroduck host-app targets build in
`./scripts/verify-host-apps.sh`; see
[verification](verification.md#build-and-source-inventory)). It builds these
targets and their dependencies, with native objects where applicable. Next,
`./scripts/verify.sh build-verif-part 1 5`, `2 5`, `3 5`, and `4 5` (AcornGate.buildVerifPart)
build wave-by-wave layered Kahn-topological, DAG-depth-weighted dependency-closed
prefix slices (AcornGate.kahnTopoSortLayered, AcornGate.verifWeightedPrefixCount)
of all Stage-2 verification roots (`AcornVerif`, `AcornTools.AxiomPins`,
Stage-2-only audit executables and self-check tooling, and
`acorn-contracts-verif`). The complete command (`./scripts/verify.sh`)
then selects every active (non-archive), non-deferred tracked module and
executable (excluding frozen *AcornRung1Archive* and deferred host-app targets),
finishing the remaining active proof library, Stage-2-only audit executables
and self-checks, and non-deferred axiom pins while running all compiled audits
and reusing outputs only where Lake's traces match. Warm large-cone hosted runs (`> 60` excluded modules) share
the bounded six-stage path (`build-executing`, `build-verif-part 1..4 5`, and
`./scripts/verify.sh`), and small warm cones (`<= 60`) run single-stage
`./scripts/verify.sh`. So in the gate
the cold build and the checks no longer share one deadline. Reuse Lake's
source/toolchain-validated configuration trace and batch independent source
hashes while checking every result's filename and digest. Neither mechanism
reuses a previous verification result or substitutes a digest for correctness.
Import only the mathematics and tooling a module uses. Order build requests so
that none delays the scheduling of independent work, as the gate's
[build request order](verification.md#build-and-source-inventory) does;
request order must retain the selected active (non-archive) tracked module and
target inventory (all non-deferred targets in ordinary verification, and all
active targets including host apps in `./scripts/verify-host-apps.sh`).
Within one verification process, reuse imported compiler data across consumers
and isolated entry environments. Retain compiler ownership, duplicate-declaration
refusals and each entry's actual import closure. Shared memory must outlive every
consumer; never free one environment's regions while a sibling still uses them.
After ordinary verification passes in `scripts/gate.sh`, run `lean-intent` and
`frame-check` concurrently followed by the
SHA-256-verified `no-comments` check (after bounded upfront admission refusing
Lake reconfiguring flags) in a background subshell beside the Regula audit,
sizing
`no-comments` worker concurrency (`clamp(cpus - 1, 1, 6)`) to leave headroom for
Regula's parallelized kernel replay and limit concurrent worker parallelism
(note this caps worker count rather than enforcing a hard combined-memory
bound). The pinned `lean-no-comments` v0.7.1 release uses single-parse
elaboration with debug.skipKernelTC, `.olean` transparency bucketing, a
fail-closed syntax-inert fast path, deterministic modular sharding via
`--shard s/K` (used in Phase 2 of `.github/workflows/verify.yml`), and
prefix-cached persistent worker pools reusing processes across matching runtime
environments; exact inventory parity with full unmodified elaboration is
enforced by fail-closed fallback, while cross-file independence from
process-global mutable state within a batch remains an explicit upstream trust
assumption documented in
[verification](verification.md#build-and-source-inventory). Enforce explicit
hard ceilings on every check, step, and job in `scripts/gate.sh` and
`.github/workflows/verify.yml`, plus the hosted workflow's fail-closed Acorn
critical-path compute bloat budget ceiling
([verification](verification.md#build-and-source-inventory)), and emit
`$GITHUB_STEP_SUMMARY` provisioning/setup, compute, and informational total wall
timings alongside `::warning::` budget and runner-setup alerts so CI duration
and runner-provisioning regressions surface and compute bloat fails closed
immediately without skipping, narrowing, or weakening the checked properties.

Apply the [proof-first policy](../AGENTS.md#correct-by-construction) to correctness
and resource claims. Pure analysis definitions state contracts over explicit
inputs and hypotheses. Physical measurements name their workload, environment
and observations under the [scientific evidence guidance](../CONTRIBUTING.md#scientific-evidence).
