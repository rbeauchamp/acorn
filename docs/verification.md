# Verification

Before any change enters Acorn, an automated proof-and-build inspector checks
every piece of code and mathematics from scratch—like a flight-readiness
checklist that verifies both the aircraft's blueprints and every bolt before
takeoff. That strictness is what lets Acorn pursue continual learning and
planning under [MISSION.md](../MISSION.md) (building toward Rich Sutton's
Alberta Plan and Options and Knowledge, or OaK, architecture) without silently
drifting away from proved guarantees or letting build and proof times bloat.
This guide explains those compiler, proof, and execution checks in plain terms
first and then in full technical detail; each theorem states the exact property
and assumptions it checks. For installation and a first run, start with the
[README](../README.md#start-with-the-live-viewer).

Run `./scripts/verify.sh` in the actual Git checkout after provisioning the pinned
Lean, Mathlib, Regula and lean-intent dependencies, ShellCheck `0.11.0`,
a C compiler, OpenSSL 3 and GNU coreutils. On supported merge-gate platforms
(`Darwin-arm64` Apple silicon macOS and `Linux-x86_64` Ubuntu/Debian Linux),
`./scripts/gate.sh provision` provisions every pinned dependency together before
running `./scripts/gate.sh` or `./scripts/verify.sh`; see
[platform setup](#platform-setup) for manual setup on Intel macOS or arm64 Linux.
Each run of the command has a hard 360-second deadline, which includes the
project compilation the run does and every ordinary check; from cold project
outputs that is the whole build. The [merge gate](#build-and-source-inventory)
splits the cold build over two runs, each with its own deadline. The deadline
uses process-group SIGKILL with no grace period or budget override; missing,
skipped or timed-out checks fail. OS scheduling and signal delivery are the
trusted mechanisms that enforce this deadline.

Project instruction changes have no live Acorn runtime surface. The complete
verification command remains required for documentation changes.

## Platform setup

In work on a change a launch needs the owner's authorization for that run;
[running a program](../CONTRIBUTING.md#running-a-program) says where the
invocations that may be driven without it are listed.
Use `./scripts/start.sh` for setup and launch, or
`./scripts/start.sh --prepare-only` to prepare and build without learning.
It uses an existing Homebrew installation on macOS (failing closed with manual
installation instructions rather than downloading a remote installer if Homebrew
is absent) and `apt-get` plus SHA-256-verified pinned elan (`v4.2.4` on
x86-64) on Ubuntu/Debian. Whenever missing OS packages, macOS command-line
tools, or Linux elan must be installed, the launcher asks for interactive
`[y/N]` confirmation—failing closed in non-interactive shells unless
`--install-deps` is explicitly passed—and because installing prerequisites
changes the machine's package manager state, an agent runs installation only
where the person it works for has agreed to that. Before provisioning or
building, the launcher sets `umask 077`, verifies `scripts/tracked-files.sh`,
helper scripts, toolchain, and manifest files against Git, rejects any
shadowing lakefile.toml under `lean/`, and runs `sync-config --admit-manifest`; it
then provisions the pinned Lean, Mathlib, Regula and lean-intent dependencies;
repeat launches use the offline bootstrap when those dependencies are already
available. The bootstrap status that decides this admits the Lean package's
configuration, tracked sources and `.lake` containment (including
`lean/.lake/packages` and Lake's numeric package configuration cache directories
and files), writes only the launcher's own
override file and tracked-module stamp atomically through exclusive temporary
files (clearing only Acorn's confirmed cached configuration traces when tracked
Lean modules change) without building any Lean or C target, and asks Lake
whether the lean-intent modules that the intent bridge and the gate's
lean-intent checker `lean/AcornTools/Intent.lean` import, the native objects of the
lean-intent modules that checker links, and the Regula modules the decision
registries, the theorem inventory `lean/AcornTools/Theorems.lean`, and the
bounded kernel-replay preflight `lean/AcornTools/ReplayPreflight.lean` import with
the native objects those two tools link are current.
The first setup may need network access, a package-manager password prompt or
the macOS command-line tools installation dialog. It never runs Acorn as root
and does not change the global Xcode selection or Lean default toolchain.

The [verification workflow](../.github/workflows/verify.yml) runs the
[merge gate](#build-and-source-inventory) as a three-phase multi-job DAG
(Phase 1 build, Phase 2 parallel checks job plus 4-shard Regula and 4-shard
`no-comments` fan-out—9 Phase 2 runners in total—and Phase 3 gate aggregation)
when a pull request is opened or reopened and at every push to it, and at no
other time, on GitHub's standard free 4-vCPU `ubuntu-24.04` x64 image. It
installs no system package: it admits by name the packages that image provides
(including jq and zstd), overlaps pinned elan installation (verified by archive
SHA-256 with bounded retry resilience) and `elan toolchain install` (bounded by
a 90-second per-attempt stall timeout with partial-state cleanup on retry) with
anonymous read-only restoration of immutable SHA-256-pinned or Sigstore-attested
GHCR dependency packages (`acorn-mathlib-cone`, `regula-build:v0.17.4`, and
`lean-intent-build:v0.5.0`, pinned in `lean/ci-packages.pin`—with toolchain and
manifest hashes hard-pinned while `acorn-mathlib-cone` also resolves Sigstore
SLSA Provenance v1-attested cones signed by
[the CI package publisher](../.github/workflows/publish-ci-packages.yml) on
`refs/heads/main` whenever only the Mathlib import-cone hash advances beyond
the pin—and restored by `scripts/ci-packages.sh` `restore-ci-deps --role ...`
onto materialized locked Git checkouts, skipping redundant tool-binary pulls on
roles that receive Phase 1 library artifacts), read-only restoration of
Sigstore-attested
`acorn-main-base` build artifacts for the merge-base commit
(`scripts/ci-packages.sh` `restore-main-base`, excluding the pull request's
dirty cone and `NativeApp.Build`'s reverse-import closure and falling back
automatically to a cold build on any miss, attestation failure, or
`DIRTY=ALL`), and SHA-256-verified `no-comments` and ShellCheck (`0.11.0`,
`scripts/shellcheck.pin`) provisioning into `lean/.lake/packages`, then runs
`./scripts/gate.sh provision` to verify the workspace and tool targets. Every
workflow step that reaches the network, every check step, and every job each
carry an explicit time limit, so a stalled download or a duration regression
fails promptly. The workflow uses no GitHub Actions cache and writes nothing to
any registry: pull requests remain strictly read-only, run-scoped build
artifacts and shard receipts pass between phases via SHA-256-verified workflow
artifacts bound to the run and exact head commit, and every external restore
fails closed to cold provisioning and cold compilation. Automatic local setup
supports macOS and Ubuntu/Debian Linux and delegates pinned ShellCheck
(`0.11.0`, `scripts/shellcheck.pin`) provisioning to `scripts/shellcheck.sh`,
installing into `lean/.lake/packages` without modifying existing user or system
ShellCheck binaries.

For manual setup, which changes the machine's package manager state and so is
done by an agent only where the person it works for has agreed to it, install
macOS command-line tools and the packages below
([Homebrew installation](https://brew.sh/)):

```sh
brew install coreutils openssl@3 elan
```

For Ubuntu, under the same condition, install:

```sh
sudo apt-get update
sudo apt-get install -y build-essential curl git libgmp-dev openssl coreutils elan
```

Then, on supported merge-gate platforms (`Darwin-arm64` Apple silicon macOS and
`Linux-x86_64` Ubuntu/Debian Linux, matching `lean/no-comments.pin`), run one
command from the repository root to provision all pinned Lean, Mathlib,
lean-intent, Regula, `no-comments` and ShellCheck `0.11.0` dependencies
together, then run the full merge gate (`./scripts/gate.sh`) or ordinary
verification (`./scripts/verify.sh`):

```sh
./scripts/gate.sh provision
./scripts/gate.sh
```

Contributors on Intel macOS or arm64 Linux are outside the local merge-gate
platform contract: `./scripts/gate.sh` (and `./scripts/gate.sh provision`)
refuses platforms without a pinned `no-comments` release in `lean/no-comments.pin`.
On those hosts, use the manual provisioning commands below and run
`./scripts/verify.sh` locally, relying on GitHub's `ubuntu-24.04` x64 workflow
for the full merge gate.

For manual provisioning (or on Intel macOS and arm64 Linux), first provision pinned ShellCheck `0.11.0` (`scripts/shellcheck.pin`, covering Apple silicon macOS, Intel macOS, x86-64 Linux and arm64 Linux) into `lean/.lake/packages` from the repository root using the shared checked helper (refusing symlinks outside the checkout, verifying archive and extracted binary SHA-256 digests and `--version`, and leaving user or system binaries untouched):

```sh
./scripts/shellcheck.sh provision
```

Ensure Lean and Lake are available in your shell, then run
`(cd lean && lake exe cache get && lake build Mathlib regula/lint regula/verify_shards regulaInterface leanIntentBridge leanIntentNative)` from the
repository root to provision the pinned toolchain/dependencies; the build compiles
only Mathlib modules absent from the upstream cache, plus Regula's lint driver
and shard verifier.
lean-intent and Regula publish no Lake build cache (their pinned `Linux-x86_64`
GHCR build packages are restored only through `scripts/ci-packages.sh` during
`./scripts/gate.sh provision`), so the same command
compiles the lean-intent modules
that the intent bridge and the lean-intent checker import with the native objects
the checker links, and the Regula modules that the decision registries, the theorem inventory,
and the bounded kernel-replay preflight import with the native objects those
two tools link.
The offline bootstrap asks Lake whether every artifact those imports need is
current and refuses to run until it is: verification never compiles a dependency
inside its deadline. Do not use `lake update` to
resolve a missing dependency; that changes the selected versions.

Build with `./scripts/lean.sh build acorn-viewer`; Lake also builds its declared
core and checkpoint-helper dependencies. OpenSSL is required for build-time
source hashing. The launcher adds Homebrew's OpenSSL 3 to its own environment;
manual builds need a usable OpenSSL on PATH.

### Headless and advanced launch

In work on a change a launch needs the owner's authorization, with or without a
browser. `./scripts/start.sh --no-browser` prints the actual bound loopback URL.
`--run-dir DIR` selects another run directory, `--port N` selects a port (the
default port is allocated by the OS), and `--install-deps` permits
non-interactive installation of missing OS packages and pinned elan without
prompting (otherwise missing prerequisites require interactive `[y/N]` consent
or fail closed). Browser opening is optional and its
failure does not stop the agent. Use `./scripts/start.sh --help` for the launcher
options. `--help` and `--prepare-only` stop before the launch. Raw viewer options are documented in [the viewer specification](viewer-ux.md).

### Interrupted-launch recovery

The launcher keeps `.acorn-launch/` outside the run directory so that Clear
cannot remove its ownership lock. An ordinary exit removes the lock. A forced
termination or machine crash may leave it behind. A second launcher refuses
to displace an uncertain owner.

Read `.acorn-launch/pid` and inspect that process and its viewer/core descendants.
Only after confirming that no process still owns this run, remove the lock's
temporary files (control, pid, and any elan.* scratch directory) and the
empty `.acorn-launch/` directory; the launcher can then be run again with the
options it was first given. In work on a change, the conditions for running it
again are those of the first run, which
[running a program](../CONTRIBUTING.md#running-a-program) states. Preserve `acorn-run/`.
Do not manually launch another viewer against a directory already in use.

### Build and verification failures

If a tool is missing, install the named prerequisite before retrying, under the
condition on installing that [platform setup](#platform-setup) states. On macOS,
check that `xcode-select -p` points to an installed, usable developer toolchain.
If verification reaches its 360-second deadline, retain the failing command
and diagnostic for a focused report; do not raise the limit or treat a partial
run as a pass. Run the complete command to check all verification owners.

### Local shift-left proof-CPU and unused-import diagnostic

Checking Acorn's Lean modules and mathematical proofs on a fast multi-core
workstation with a warm build cache is like rehearsing a relay race on a
downhill track: everything clears the line effortlessly until a cold 4-vCPU
continuous-integration runner hits flat ground and runs into the 360-second
wall-clock cap. `scripts/profile-proof-cpu.sh` gives contributors an early,
read-only local health check before opening a pull request—flagging slow
single-file cold Lean elaboration, stray unused direct imports that
accidentally chain parallel builds into a serial bottleneck, and branch diffs
that trigger a cold `DIRTY=ALL` rebuild or push hosted CI past its warm
single-stage excluded-module threshold. Catching those
bottlenecks locally keeps formalization fast and predictable as Acorn builds
continual-learning and planning components toward [MISSION.md](../MISSION.md)
and Rich Sutton's Alberta Plan and Options and Knowledge (OaK) architecture,
without loosening a single proof requirement or CI deadline.

Run `./scripts/profile-proof-cpu.sh` from the repository root (or pass explicit
`.lean` module paths or Lean module names under `lean/` or `packages/`):

```sh
# Profile all added/modified .lean modules relative to origin/main (plus local edits)
./scripts/profile-proof-cpu.sh

# Fast cached/static import check + CI warm-cone preflight (skips cold Lean elaboration)
./scripts/profile-proof-cpu.sh --no-cpu

# Profile touched .lean modules against another base ref with custom thresholds
./scripts/profile-proof-cpu.sh --base main --threshold-s 8 --alert-threshold-s 16

# Profile specific .lean files or Lean module names directly
./scripts/profile-proof-cpu.sh lean/AcornVerif/PortableActivationError.lean AcornContractsVerif.Kernel

# Profile touched modules and run bounded per-module kernel-replay preflight
./scripts/profile-proof-cpu.sh --replay

# Enforce a strict fail-closed local per-module user CPU ceiling (exits 1 if exceeded)
./scripts/profile-proof-cpu.sh --max-module-secs 20

# Run bounded kernel-replay preflight over up-to-date compiled .olean files (skips cold elaboration)
./scripts/profile-proof-cpu.sh --no-cpu --replay lean/AcornVerif/V2/AgentV2Frame2.lean
```

- **Discovery scope:** By default, the script resolves the Git merge-base
  against `--base` (default `origin/main`, falling back to `main` when
  `origin/main` is absent) and inspects all added or modified workspace `.lean`
  modules under `lean/` and `packages/` (including uncommitted working-tree
  edits and untracked new `.lean` modules, while excluding symlinks, hidden
  paths, and Lake configuration files such as `lean/lakefile.lean`). Passing
  explicit CLI arguments skips Git diff discovery and accepts file paths or
  Lean module names across any local workspace library or package.
- **Read-only single-file cold elaboration and zero-run discipline:** The script
  never runs the agent or any learner binary
  ([running a program](../CONTRIBUTING.md#running-a-program)), never mutates
  tracked source files, and never deletes or overwrites a profiled target's
  cached Lake output. Before timing, it checks tracked local prerequisites via
  `scripts/lean.sh` and builds any missing or stale local imports in their
  owning package's Lake build cache; each single-file cold elaboration then
  invokes the pinned Lean compiler directly into a disposable temporary output
  directory with `-j2` and the owning package's compiler and linter options,
  then prints a sorted table of observed local user CPU seconds, wall-clock
  seconds, line counts, unused direct import counts, and status.
- **Unused and duplicate direct `import` detection:** Delegates directly to the
  compiled `acorn-gates unused-imports --inspect` analyzer
  (`lean/AcornTools/UnusedImports.lean`, `AcornUnusedImports.inspect`), sharing
  a single source of truth with the fail-closed merge gate in
  `scripts/verify.sh` and `scripts/verify-host-apps.sh`. Using Lean's own
  compiled module metadata (constant references, elaboration extra-module uses,
  indirect instance uses, reverse-preservation markers, and `public import` /
  `meta import` visibility) plus Lean's header parser, it reports unused direct
  imports whose simultaneous removal leaves every elaboration dependency covered
  (respecting the same closed allowlist of barrel roots and reflection pin
  modules as the gate) and duplicate or subsumed direct imports (so pairing
  `public import` with `import all` on the same module is admitted, while
  redundant `public import` + `import` or repeated imports are flagged). In CPU
  mode it ensures `acorn-gates` is built alongside prerequisite local
  dependencies before timing; under `--no-cpu`, it invokes the already-built
  `acorn-gates` binary over existing up-to-date `.olean` files when available
  and degrades honestly to static header checks (`UNUSED=static`) when a module
  lacks a current `.olean`, `acorn-gates` is not yet built, cached metadata is
  stale relative to an updated dependency, or the pinned Lean toolchain is
  unavailable.
- **CI Warm-Cone Preflight (single source of truth):** Whenever a Git
  merge-base resolves, the script runs a read-only `CI Warm-Cone Preflight`
  section (including under `--no-cpu` and when zero `.lean` files changed) by
  delegating directly to `./scripts/ci-packages.sh compute-dirty-cone`,
  `./scripts/ci-packages.sh compute-provenance-exclusions` (sharing
  `NativeApp.Build`'s provenance exclusion closure with `restore-main-base`),
  and `./scripts/ci-packages.sh warm-single-stage-max-excluded` (sharing the
  single `60`-module warm single-stage threshold with
  `.github/workflows/verify.yml`). It reports whether committed
  `merge-base..HEAD` triggers `DIRTY=ALL` or `excluded_modules=<N>`, how many
  pre-existing downstream modules are invalidated, and the aggregate profiled
  local user CPU (`total_user_s=<S>`), emitting advisory warnings
  (`[CI-CONE-WARN]`) whenever `DIRTY=ALL` triggers (hosted 900-second cold
  two-stage compute ceiling) or the excluded-module count exceeds the shared
  single-stage threshold (hosted 540-second warm two-stage compute ceiling
  versus the 360-second warm single-stage ceiling, with every 360-second
  per-stage `scripts/verify.sh` SIGKILL cap unchanged), plus
  `[CI-CONE-UNCOMMITTED]` when uncommitted or untracked working-tree paths are
  absent from the committed `merge-base..HEAD` cone so multi-layer edits can be
  split cleanly before gating.
- **Bounded kernel-replay preflight (`--replay`):** A module that elaborates
  quickly during `lake build` can still stall Regula's full-cone kernel replay
  when imported non-exposed definitions unfold inside Lean's kernel. Passing
  `--replay` appends a strictly read-only, zero-run per-module kernel-replay
  preflight backed by `acorn-gates replay-preflight`
  (`lean/AcornTools/ReplayPreflight.lean`, `AcornReplayPreflight.run`). For each
  target module in isolation, it loads the module's direct imports at private
  visibility (reproducing Regula's unfolding environment without replaying
  Mathlib), partitions the module's own declarations via Regula v0.17.4's
  replay-partition planner, and replays them in parallel under Regula v0.17.4's
  finite heartbeat (50,000,000) and recursion-depth (65,536) bounds with
  cooperative sibling cancellation—never calling unbounded kernel addition. In
  CPU mode it replays the freshly elaborated temporary `.olean` outputs (wiring
  sibling profiled modules together via temporary artifact overrides without
  mutating Lake's cache); under `--no-cpu --replay`, it replays existing
  up-to-date compiled `.olean` outputs directly. It prints each module's replay
  wall time, status, and top `--replay-top` (default 5) slowest declarations,
  emits advisory `[REPLAY-SLOW]` warnings when a declaration's replay reaches
  or exceeds `--replay-slow-ms` (default 1000 ms; `0` disables slow-declaration
  warnings), and immediately flags and fails on any
  deterministic timeout, deep recursion, excessive memory, or kernel error.
- **Advisory thresholds, optional strict budget, and exit codes:** Per-file
  local user CPU warnings fire at `--threshold-s` (default 10 seconds) and
  per-file alerts fire at `--alert-threshold-s` (default 20 seconds, required to
  be at least `--threshold-s`; use `set_option profiler true` to locate heavy
  tactics). By default, all CPU, import, CI warm-cone, and `--replay-slow-ms`
  warnings and alerts remain strictly advisory and exit `0` so variable host
  load never creates a flaky local check. Passing `--max-module-secs <num>`
  (a strictly positive number of seconds, disallowed alongside `--no-cpu` so the
  budget can never fail open without timing) turns per-module local user CPU
  enforcement fail-closed: any profiled module exceeding `<num>` seconds marks
  its row `FAIL(cpu-budget)`, prints a dedicated failure summary, and exits `1`,
  mirroring the PR-time single-module elaboration budget enforced in
  `.github/workflows/verify.yml`. Non-zero exits are reserved for invalid CLI
  flags, invalid or inverted thresholds (including non-positive or non-numeric
  `--max-module-secs`, `--max-module-secs` paired with `--no-cpu`, or negative
  or non-integer `--replay-slow-ms` or `--replay-top`), or
  missing, symlinked, or out-of-scope file/module arguments (`2`) and missing
  Git/toolchain or `scripts/ci-packages.sh` prerequisites, `scripts/ci-packages.sh`
  dirty-cone or threshold preflight failures, unresolvable
  `--base` refs or merge-bases, dependency build failures, Lean elaboration
  errors, CPU-mode unused-import inspection failures, `--replay` bounded
  kernel-replay failures, or `--max-module-secs` breaches (`1`). This diagnostic
  is strictly local and advisory: it does not replace or relax
  `scripts/verify.sh`'s hard 360-second SIGKILL cap or `acorn-gates`
  (`lean/AcornTools/Gate.lean`); `scripts/verify.sh` does not execute it, while
  admitting and ShellCheck-linting `scripts/profile-proof-cpu.sh` alongside
  Acorn's other verified shell scripts.

## Compiler and execution boundary

Every Git-tracked Lean source below `lean/` must be a regular file and a module
of the libraries Acorn, AcornVerif, NativeApp, AcornDocument, Entry, or the
non-default host-app libraries AcornViewer and AcornMicroduck — all seven
assigned only from tracked modules in [the Lake configuration](../lean/lakefile.lean) —
a tool module admitted by `AcornModuleInventory.isToolingModule` (Bootstrap or
under `AcornTools`), or a frozen archive module admitted by
`AcornModuleInventory.isArchiveModule` (*AcornRung1Archive*, non-default and
excluded from hot builds). The hot [Regula audit](#regula-audit) claims the
first four with Bootstrap, while `regula-host-apps` in
`./scripts/verify-host-apps.sh` claims AcornViewer and AcornMicroduck; Entry
holds the executables' roots and `Entry.Forever`. Every retained
native target is built and checked against Lake's evaluated targets and compiled
entry owners; each executable root must be a maintained module. Ownership
admission refuses a facet-qualified build key in the root package's Lake
configuration. In Lake of Lean v4.36.0 (Lake/Build/Target/Fetch.lean, lines 54 to 67;
leanprover/lean4#15435), PartialBuildKey.fetchInCoreAux fetches a facet-qualified key
from an asynchronous bindM continuation, which races other fetches on the unsynchronized
build store so a second job can run on the same output file; a facetless key is resolved
through its package and fetched synchronously, so it is the form admitted. Before any Lake command, `Bootstrap.lean` must elaborate with no message,
reject `-f`/`--file`/`-d`/`--dir`/`--packages` overrides on build and query
(and as leading Lake options on exe and env, while preserving `-K`
configuration settings and executable or command arguments), and run Lake explicitly against the tracked configuration (`-f lakefile.lean`) with `--wfail`, so any warning,
including a header-time warning such as a deprecated import, fails the build
(while `scripts/regula.sh` preserves Regula's default `lake build --wfail` and
`lake lint` invocation after verifying `lean/lakefile.lean` and refusing any
`lakefile.toml` shadow inside `lean/`). Source/compiled admission checks
imports, capability
owners, artifact origins and native routes. The Regula audit, not ordinary
verification, checks the axioms that each declaration of the claimed libraries
depends on. The theorem inventory counts the theorem declarations of the active,
non-deferred libraries in ordinary verification (excluding frozen
*AcornRung1Archive* and the deferred host-app libraries AcornViewer and
AcornMicroduck, which `ownership-audit host-apps` in
`./scripts/verify-host-apps.sh` includes) and refuses a native
replacement other than a verified compiler-generated constructor-index pair.
Every compiled proof passes through the kernel.

The modules that compose the agent import no world. Source and compiled admission
refuse a declared module that imports a host module, or references a declaration
owned by one, unless it is one of a world's own declared modules. The grid world's are
Acorn.Handcrafted.Observation, Acorn.Handcrafted.Cumulants and Acorn.Handcrafted.GridWorld. The [Microduck](https://github.com/pollen-robotics/microduck)
world's is Acorn.Handcrafted.Microduck,
which binds that world to the interface; the host's sensing builds its percepts, which the
executable microduck-host runs, and no theorem states what it feeds a learner. The last of the grid world's modules binds the
grid world to the agent's interface.
`Acorn.Handcrafted.Agent.grid_inputs` states what that binding feeds each
learner, in terms of the host's own channel, signal and potential definitions, for
every agent state, observation and reward word:

```lean
theorem Acorn.Handcrafted.Agent.grid_inputs {profile : Acorn.Handcrafted.FeatureProfile}
  {config : Acorn.Features.Config} {criterion : Acorn.Features.Criterion}
  {dimension : Acorn.Dimension} {planning : Acorn.Features.PlanningSelection}
  (state :
    Acorn.Handcrafted.Agent Acorn.Handcrafted.Grid.interface profile config criterion dimension
      planning)
  (obs : Acorn.Host.Observation) (reward : Acorn.Binary32) (achieved : Bool) :
  Acorn.Handcrafted.Grid.percept profile.taskMode obs reward achieved =
      { frame := Acorn.Handcrafted.Grid.frame profile.taskMode obs achieved, reward := reward } ∧
    state.words (Acorn.Handcrafted.Grid.frame profile.taskMode obs achieved) =
        Acorn.Handcrafted.observationWords obs
          (Acorn.Handcrafted.feedbackPredictions state.control.runtime.references.demonPredictions)
          profile.taskMode ∧
      (Acorn.Handcrafted.Grid.frame profile.taskMode obs achieved).symbols =
          Acorn.Handcrafted.observationPatch obs profile.taskMode ∧
        Acorn.Handcrafted.signalValues (Acorn.Handcrafted.Grid.frame profile.taskMode obs achieved)
              reward =
            Acorn.Handcrafted.evaluateCumulants Acorn.Handcrafted.cumulantOrder obs reward ∧
          (Acorn.Handcrafted.Grid.frame profile.taskMode obs achieved).declared =
              Acorn.Handcrafted.spatialPotentials obs ∧
            (Acorn.Handcrafted.Grid.frame profile.taskMode obs achieved).achieved = achieved
```

The historical frozen-v0 correspondence module (*AcornVerif.GridCorrespondence*,
retired off the hot verification gate) previously kept the agent's pre-interface
composition over host observations and proved *act_eq*, *callback_eq*, and
*initial_eq*. Restoration has no frozen reference, since restoration is exact
(`Acorn.Handcrafted.Agent.restore_exact`). The interface storage types remain
the executed ones at the grid's action count.

The executed step is two functions under a declared step order:
`Acorn.Handcrafted.Agent.choose` selects, and
`Acorn.Handcrafted.Chosen.learn` completes the step from the value the first
returned. `Acorn.Handcrafted.Agent.act_parts` states that under the default
order they compose to the executed step, for every agent state and percept, in every
world:

```lean
theorem Acorn.Handcrafted.Agent.act_parts {interface : Acorn.Features.Interface}
  {profile : Acorn.Handcrafted.FeatureProfile} {config : Acorn.Features.Config}
  {criterion : Acorn.Features.Criterion} {dimension : Acorn.Dimension}
  {planning : Acorn.Features.PlanningSelection}
  (state : Acorn.Handcrafted.Agent interface profile config criterion dimension planning)
  (percept : Acorn.Features.Percept interface) :
  state.act percept = state.actOrdered Acorn.StepOrder.learnThenAct percept
```

Under the order that plans after the action,
`Acorn.Handcrafted.TemporalControl.atBoundary_unplanned` states that the meta
draw of a free dispatch reads the meta-controller before that frame's planning,
and `Acorn.Handcrafted.Agent.actOrdered_undrawn` that a step whose decision
records no meta decision is the executed step under that order and the default one.
With no planning selected, `Acorn.Handcrafted.Agent.actOrdered_unplanned` states that
the two orders are one step: the same next agent and the same decision for every agent
state and percept (the historical closed-loop lifting *AcornVerif.StepParts.loop_unplanned*
was pruned off the hot verification gate).

Under the order that acts before it learns, the first part makes every draw and takes
no reward word. `Acorn.Handcrafted.Agent.choose_reward` states that two percepts
with one frame give the same temporal state, decision and record of owed writes,
whatever their reward words. The frame carries the achievement event, which the first
part reads, so the statement does not make the action independent of that event.
`Acorn.Handcrafted.TemporalControl.startOption` makes the writes of starting an option,
and `Acorn.Handcrafted.TemporalControl.settle_started` states that the owed writes make
them with the same function (the additional frozen-v0 step-order equivalence proofs
formerly in retired *AcornVerif.DrawFirst* — *actThenLearn_planAfterAct*,
*drawBoundary_start*, *dispatchMeta_start*, *drawBoundary_unplanned*,
*drawFirst_assigns*, *selectWithOperations_form*, *drawFirst_form*, *dispatchForm*,
and *boundaryForm_frozen* — were pruned off the hot verification gate).

Under every order `Acorn.Handcrafted.Agent.choose_keeps` states that the first
part writes neither the primitive controller nor a prediction demon, and
`Acorn.Handcrafted.Chosen.learn_rng` that the second part draws nothing from the
action generator.

A host releases the action after both parts or between them.
`Acorn.Host.DecisionInput.chooseOwned_release` states that one pass of the host
protocol gives the same result either way, on acceptance and on a refusal.
`Acorn.Host.runAttempt_complete` states that every value either native loop of
an attempt returns agrees with one pure fold of whole steps,
`Acorn.Host.Attempt.complete`, in its run state and outcome, or in its refusal
with the learned stage of a refused pass (`Acorn.Host.AttemptAgrees`,
`Acorn.Host.Attempt.complete_learned`). The terminal frame and the resource
counters are outside the agreement:

```lean
theorem Acorn.Host.runAttempt_complete {order : Acorn.StepOrder} {config : Acorn.Host.WorldConfig}
  {α β : Type} {goal : Acorn.Host.Goal} {cap : UInt64}
  (callbacks : Acorn.Host.AgentCallbacks order α β) (observer : Acorn.Host.StreamObserver β)
  (context : Acorn.Host.GoalContext) (initial : Acorn.Host.Attempt config α goal cap)
  (resources : Acorn.Host.RunnerResources) (world after : Void IO.RealWorld)
  (value :
    Except (Acorn.Host.Refusal config α goal cap)
      (Acorn.Host.RunState config α × Acorn.Host.GoalOutcome × Acorn.Host.RunnerResources))
  (returned :
    Acorn.Host.runAttempt callbacks observer context initial resources world =
      EST.Out.ok value after) :
  Acorn.Host.AttemptAgrees (Acorn.Host.Attempt.complete callbacks context cap.toNat initial) value
```

A world declares its timing in its interface: it waits for each action, or it moves on
a wall clock with a declared cycle and a latency in cycles.
`Acorn.Handcrafted.Grid.interface_timing` states that the grid world declares that
it waits. For a wall-clock declaration, `Acorn.Pace.meets_index` states the verdict
on the instant an action is released at: the deadline is met exactly when the release
falls in a cycle before the one the deadline starts. `Acorn.Pace.outcome` gives, for
what a host holds, a world's default and an instant, the action in force and whether a
fault holds. `Acorn.Pace.step_fault` states that in one step a fault holds exactly
from the deadline to the release:

```lean
theorem Acorn.Pace.step_fault {α : Type} (pace : Acorn.Pace) (origin : Acorn.Instant) (rest : Option α)
  (prior : Acorn.Force α) (index : ℕ) (released : Acorn.Instant) (chosen : Acorn.Force α)
  (now : Acorn.Instant) :
  (pace.outcome origin rest (Acorn.Standing.during prior index released chosen now) now).fault =
      true ↔
    (pace.deadline origin index).nanoseconds ≤ now.nanoseconds ∧
      now.nanoseconds ≤ released.nanoseconds
```

`Acorn.Pace.step_holds` states that the preceding action is in force at every
instant of the fault at which it has not lapsed, which is every instant in a world whose
actions do not lapse, and `Acorn.Pace.step_lapsed` that from its lapse the fault has
the world's default. `Acorn.Pace.step_faultless` states that no instant has a fault
exactly when the release meets the deadline. An instant is a natural number of
nanoseconds, so this arithmetic is exact. The statements are about these functions. The
grid world declares no wall clock; the Microduck's world declares one, and its host keeps a
standing in its pure transitions.

The Microduck world has an action table and a bridge's state, as pure definitions, which the
host's transitions call. The type of the commands a bridge can send is closed: enable, one of
four velocities, one of five skills. `Acorn.Host.Microduck.Action.commands_powered`
states that the release of an action never sends the enable command.
`Acorn.Host.Microduck.Action.next_covers` states, for every release, timely or
late, that the cycle the next percept is computed to have starts no earlier than the
release plus the action's declared duration and a transit allowance:

```lean
theorem Acorn.Host.Microduck.Action.next_covers (action : Acorn.Host.Microduck.Action) (pace : Acorn.Pace)
  (transit : ℕ) (origin : Acorn.Instant) (index : ℕ) (released : Acorn.Instant) :
  released.nanoseconds + action.duration + transit ≤
    (pace.boundary origin (action.next pace transit origin index released)).nanoseconds
```

That a sensed percept cannot precede that cycle is in the pure transitions of a host: a
percept is sensed only in a cycle that is not before that one, and from a state frame heard
since the release (`Acorn.Host.Microduck.Idle.sense_iff`); it can be sensed in a later
cycle. While the percept awaits its action, a reading of the clock sends the velocity of the
action that the deadline rule names in force, up to the end of its hold, and nothing from
then (`Acorn.Host.Microduck.Awaiting.tick_named`).
A host is in one of two phases, each a type whose values are reached from the start by the
transitions, and its verdict at every instant is the deadline rule's for its last step: a
fault holds from the deadline to the release, the instant of the release included
(`Acorn.Host.Microduck.Awaiting.release_fault`), and the latch of the goal is the fold
of the adapter's rule over the readings sensed (`Acorn.Host.Microduck.Reached.latch`).
The pure core of the host's loop calls the transitions with the agent's two step parts, and the action released for a percept is the agent's choice on it (`Acorn.Host.Microduck.Loop.step_release`). The executable `microduck-host` runs that loop over three nc child processes, the trusted transport, at readings of the monotonic clock, and hands it a finished choice or learning only after the runtime answered that its task finished, with the reading taken after that; it is effects, with no theorem of its own. A bridge's state stores the record of its release, and the
cycle of the next percept and the end of the hold are functions of that record, so
`Acorn.Host.Microduck.Bridge.next_covers` holds of every state.
`Acorn.Host.Microduck.Bridge.ticks_named` states that over any list of readings of
the clock every command sent is the velocity of the action that the standing after the
release names at that reading, and `Acorn.Host.Microduck.Bridge.tick_lapsed` that
from the end of the hold that standing names the world's default and nothing is sent. At
the instant of a release itself the deadline rule still names the preceding action, by its
convention that an action is in force after the instant of its release.
`Acorn.Host.Microduck.Bridge.fault_named`
states the action in force during a fault: the preceding action up to the end of its
hold, and the default from it. `Acorn.Host.Microduck.Bridge.tick_fresh` and
`Acorn.Host.Microduck.Bridge.Fresh.age` bound the age of the last send of a
velocity inside its hold. Five things are assumptions of those statements' use and not
theorems: the daemon's expiry of a velocity, the time from a send to the daemon's receipt,
the gap between two readings of the host's clock, that the posture a caller states is the
body's, and that a declared duration covers what the body takes.

What the Microduck senses is kept as bounded integers, also as pure definitions, which the
readers of a daemon's line call when the executable microduck-host hears a frame. The daemon reports a measured quantity as the decimal text of a JSON
number, and `Acorn.Host.Microduck.Decimal.fixed` converts such a number to an integer
of a declared scale by integer arithmetic alone. What it computes is stated over the
rational value of the decimal, `AcornVerif.Decimal.value`, and the predicate
`AcornVerif.Decimal.Nearest`, which name none of the conversion's arithmetic: the
result is the integer nearest to the value in the units of the scale, at a tie the one
farther from zero, saturated to the bounds of the scale.

```lean
theorem AcornVerif.Decimal.fixed_nearest (scale : Acorn.Host.Microduck.Scale)
  (decimal : Acorn.Host.Microduck.Decimal) (nearest : ℤ)
  (near :
    AcornVerif.Decimal.Nearest (AcornVerif.Decimal.value decimal * 10 ^ scale.places) nearest) :
  ↑(Acorn.Host.Microduck.Decimal.fixed scale decimal) = max scale.low (min scale.high nearest)
```

`AcornVerif.Decimal.Nearest.unique` states that at most one integer is nearest, and
`AcornVerif.Decimal.rounded_nearest` that the rounding of the executed arithmetic is.
The statement holds for an exponent of any size. The conversion decides by two comparisons
of integers when a decimal rounds to zero and when it saturates
(`Acorn.Host.Microduck.Decimal.fixed_clamp`), and between them it forms two powers
of ten: the exponent of the one that multiplies the digits is below the width of the
scale, and the exponent of the one that divides is at most the width of the digits
(`Acorn.Host.Microduck.Decimal.shift_between`). The bounds of the result are part of
its type.

`Acorn.Host.Microduck.Decimal.read` gives the decimal of one JSON value. It scans the
spelling that the JSON parser keeps with the parser's own scanner,
`Acorn.Json.Numeral.scan`, and reads exactly the numbers whose spelling is the whole
spelling of a numeral that has the form of a number in RFC 8259, section 6
(`Acorn.Host.Microduck.Decimal.read_iff`). The number that a numeral writes,
`AcornVerif.Decimal.written`, is stated by a table of the ten digits and the place of
each digit, with none of the reader's arithmetic. The integer kept for a value that is read
is nearest to that number in the units of the scale, at a tie the one farther from zero,
saturated to the bounds of the scale:

```lean
theorem AcornVerif.Decimal.read_nearest (scale : Acorn.Host.Microduck.Scale) (json : Acorn.Json.Value)
  (decimal : Acorn.Host.Microduck.Decimal)
  (read : Acorn.Host.Microduck.Decimal.read json = some decimal) :
  ∃ numeral,
    numeral.Formed ∧
      json = Acorn.Json.Value.number (String.ofList numeral.chars) ∧
        ∀ (nearest : ℤ),
          AcornVerif.Decimal.Nearest (AcornVerif.Decimal.written numeral * 10 ^ scale.places)
              nearest →
            ↑(Acorn.Host.Microduck.Decimal.fixed scale decimal) =
              max scale.low (min scale.high nearest)
```

Both `AcornVerif.Decimal.ofNumeral_value` and `AcornVerif.Decimal.read_nearest` apply to
formed numerals only (`Acorn.Json.Numeral.Formed`): for a character that is not a decimal digit,
`AcornVerif.Decimal.digit` returns zero while `Acorn.Host.Microduck.spelled` subtracts
48 from the character code, so no claim is made about unformed numerals.
No theorem states that every number of a parsed text is read: it follows from
`Acorn.Json.parse_sound`, whose grammar spells each number of an accepted text as an
`Acorn.Json.Grammar.Number`, with `Acorn.Json.Grammar.number_iff` and
`Acorn.Host.Microduck.Decimal.read_iff`, by an induction over the derivation that no theorem
states.
`Acorn.Host.Microduck.Reading.age_exact` states the age of the depth frame
that a reading is paired with. A parsed JSON value is read into these types by
`Acorn.Host.Microduck.State.read` and `Acorn.Host.Microduck.Depth.read`, and a
frame is read exactly when it is what the value writes, member by member
(`Acorn.Host.Microduck.State.read_iff`, `Acorn.Host.Microduck.Depth.read_iff`).
A whole parsed line is read by `Acorn.Host.Microduck.Line.read` as exactly one case
of declared criteria, which are taken from JSON-RPC 2.0 (JSON-RPC Working Group,
**JSON-RPC 2.0 Specification**, 2010, updated 2013, sections 4, 4.1, 5, and 5.1) and are not
the whole of it (for example, notification params can be any value and extra members are
not refused): a notification, as a frame of its stream or as a notice
(`Acorn.Host.Microduck.Line.read_state`, `Acorn.Host.Microduck.Line.read_depth`),
a response with a result or with an error (`Acorn.Host.Microduck.Line.read_result`,
`Acorn.Host.Microduck.Line.read_fault`), and invalid for every other value
(`Acorn.Host.Microduck.Line.read_invalid`).

A host writes each request as the text of a JSON value of two levels, and the parser of
this repository reads the text of every such value back as the value:

```lean
theorem Acorn.Json.parse_request (request : Acorn.Json.Request) (simple : request.Simple) :
  Acorn.Json.parse (String.ofList request.chars) = Except.ok request.value
```

So for every identifier and command the parser reads the line of a send as the request of
that send (`Acorn.Host.Microduck.Command.line_asked`). A second theorem states what every
text that the parser accepts is: a JSON text of the grammar of RFC 8259,
`Acorn.Json.Grammar.Text`, with a derivation that gives the value that the parser returns
(`Acorn.Json.parse_sound`), using RFC 5234 DIGIT (`%x30-39`) and case-insensitive HEXDIG
(2008, section 2.3 and appendix B.1), host UTF-8 decoding before parsing (RFC 8259 §8.1),
lone-surrogate rejection because Lean Char holds Unicode scalar values (RFC 8259 §8.2),
distinct object-member names rejecting duplicate decoded keys before object construction
(RFC 8259 §4), and a zero-based value-depth nesting limit of 128 (RFC 8259 §9: a top-level
value starts at depth 0, empty arrays and objects return at their own depth so 129 nested
arrays are accepted when the innermost array is empty at depth 128, and placing any value
inside it reaches depth 129 and is refused); `Acorn.Json.unicodeWhitespace` matches Unicode
White\_Space for manifest `Acorn.Json.Value.text` admission rather than RFC 8259's four
whitespace characters (`Acorn.Json.Grammar.Space`). So a line of a daemon that the parser accepts
is read as a value that the grammar gives its text. No theorem states that the parser accepts
every text of the grammar (and grammar-value uniqueness follows from the completeness theorem
formerly tracked in closed [issue 163](https://github.com/rbeauchamp/acorn/issues/163)), and none is about what a
daemon sends or accepts.

Acorn's executable definitions and their state invariants live under `lean/Acorn/`,
`packages/acorn-contracts-exec/AcornContracts/`,
`packages/acorn-worlds/AcornWorlds/`,
`packages/acorn-primitives/AcornPrimitives/`, and
`packages/acorn-agent-v2/AcornAgentV2/`.
AcornVerif (`lean/AcornVerif/` and
`packages/acorn-contracts-verif/AcornContractsVerif/`) contains contracts
importing those definitions and supporting mathematics with explicit
hypotheses. `Acorn.Constants` owns the shared machine
words; *AcornVerif.CurrentConstants* checks the stated correspondence with rational and
dimensional inputs used by the mathematical proofs. For example,
*AcornVerif.CurrentConstants.explore_rate_value* states that the binary32 word of the
declared exploration rate denotes the rational those proofs use:

```lean
theorem AcornVerif.CurrentConstants.explore_rate_value :
  AcornVerif.CurrentArithmetic.numerical32 Acorn.Handcrafted.declaredRate.value =
    AcornVerif.ModelConstants.exploreRate
```

Each theorem's actual type owns its domain, hypotheses and guarantee. Binary32
and Binary64 proofs concern admitted finite words or explicitly stated conversion
semantics; real/rational identities do not automatically establish machine
rounding equivalence. Across the executing floating-point proof modules,
`AcornContractsVerif.CurrentArithmetic`, `AcornContractsVerif.CurrentOrder`,
`AcornContractsVerif.CurrentFloat`, `AcornContractsVerif.CurrentOperations`,
`AcornContractsVerif.CurrentDivision`, `AcornContractsVerif.CurrentRounding`,
`AcornVerif.CurrentCoordinateRounding`, `AcornContractsVerif.CurrentPower`,
*AcornVerif.CurrentBackupBounds*, *AcornVerif.CurrentModelArithmetic*,
*AcornVerif.CurrentRetirementRounding*, and *AcornVerif.CurrentLifetimeArithmetic*
(preserving their AcornVerif namespaces across the extracted Layer-0B modules)
unfold Lean v4.36.0's logical floating-point model
(`Init/Data/Float/Model/{Float,Unpacked/Round,Unpacked/Pack/Basic}.lean` and
`Unpacked/Operations/{OfNat,Add,Sub,Mul,Div}.lean`) directly against Acorn's wrappers,
keeping `AcornVerif.CurrentArithmetic.unpackedValue` total on exceptional words (which
require separate classification), excluding 1-bit exponent formats in
`AcornVerif.CurrentArithmetic.model_unpack_format`, proving `AcornVerif.CurrentFloor.floor32_spec`
algebraically in binary64-subnormal units without native reflection, input enumeration, or a
trusted floor primitive (preserving zero signs, with exceptional words handled separately),
preserving negative normal representable upper bounds even across packing exponent overflow in
*AcornVerif.CurrentRetirementRounding.normalize_negative_bound*, establishing a finite result
and conservative `2^-35` enclosing-quotient error bound for binary64 division on finite operands
with a nonzero divisor and exact quotient magnitude `|left / right| ≤ 2^16` in
`AcornVerif.CurrentDivision.binary64_div_finite_error` (without claiming the tight half-unit
bound proved separately in `AcornVerif.CurrentRounding.binary64_div_half_unit_error`),
establishing a finite result and subtraction error `≤ 2^-37` on finite operands with
`|diff| ≤ 2^16`, truncation toward zero on finite inputs, and inactive 32-bit clamping for finite
`|x| ≤ 2^16` in `AcornContractsVerif.CurrentOperations`
(`binary64_sub_finite_error`, `numerical64_trunc_toward_zero`, `numerical64_toI32_trunc`),
quantifying unit-interval power and negative-zero parity over every natural and 32-bit unsigned exponent
in `AcornContractsVerif.CurrentPower` (`powLoop_unit`, `pow_unit`, `pow_negative_zero`), and handling full
64-bit unsigned lifetime counts beyond exact `2^53` integer conversion in
*AcornVerif.CurrentLifetimeArithmetic* (*count_model*, *count_relative*, *mul_positive_relative*,
*add_nonnegative*). For portable functions and state rails, `AcornVerif.CurrentReduction`
(`expReduce_contract` mapping `[-104, 89]` into exponents `[-151, 129]` and remainder
`|r| ≤ 0.349`, `expReduce_zero_remainder` preserving finite inputs' numerical values including
`-0.0` at exponent 0,
and `exp_admitted_reduction`), `AcornVerif.CurrentExponential`, `AcornVerif.CurrentSeries`,
`AcornVerif.CurrentIntervals`, `AcornVerif.CurrentPortable`, `AcornVerif.CurrentLogarithm`
(`ln_total_contract` returning exact exceptional words `0x7fc00000`, `0xff800000`, and `0x7f800000`),
*AcornVerif.CurrentPrediction*, and *AcornVerif.CurrentState* establish machine-domain range,
monotonicity, and exception contracts rather than ideal transcendental approximation accuracy
(ideal-function ULP error bounds for finite `Portable.exp`, positive finite `Portable.ln`,
nonnegative finite `Portable.sqrt`, and finite `Portable.sigmoid` and `Portable.tanh`, plus
ideal-function accuracy bounds for all finite `PortableTrig.sigmoidWide64` and `PortableTrig.tanhWide64`
and for bounded finite `PortableTrig.expWide64`, `PortableTrig.expm1NegWide`,
`PortableTrig.sqrtWide`, `PortableTrig.sincosWide`, `PortableTrig.cos`, and `PortableTrig.sin`, are
proved separately over Lean core's floating-point model in `AcornVerif.PortableErrorBase`,
`AcornVerif.PortableExpError`, `AcornVerif.PortableLnError`,
`AcornVerif.PortableActivationError`, and `AcornVerif.V2.DiagonalRtu`; see
[PAR-16](prior-art-review.md#par-16--floatlib-rounding-theory), with cross-platform NaN payload
equivalence and native primitive/compiler correspondence remaining outside),
and *AcornVerif.CurrentState*'s projected-state contracts give no bound on raw transient
registers. Universal program properties are limited to their checked
implementation linkage. Compiler/native runtime, filesystem stability, the
reviewed build/gate tools, cryptographic tools and OS remain trusted boundaries,
and the Regula audit's pass rests on the assumption about Acorn that the
[Regula audit](#regula-audit) states.

## Build and source inventory

The build tools enumerate Git-tracked files through `git ls-files --stage -z`
(stage `0`, mode `100644`/`100755`) and require every tracked path and ancestor
directory to be regular, ignoring untracked working-copy files and run
directories while failing closed on an empty or non-Git tree, unmerged stages,
or any tracked symbolic link or non-regular entry, and check explicit
inventories of the tool modules and of the native entries. Each shell launcher
(`scripts/gate.sh`, `scripts/verify.sh`, `scripts/lean.sh`, `scripts/regula.sh`,
`scripts/verify-host-apps.sh`, `scripts/verify-candidate.sh`,
`scripts/artifact-cache.sh`),
`lean/Bootstrap.lean`, `lean/lakefile.lean` and `lean/AcornTools/TrackedFiles.lean`
admit `scripts/tracked-files.sh` directly against Git before executing it,
`lean/AcornTools/TrackedFiles.lean` admits `lean/Bootstrap.lean` and
`lean/lean-toolchain` before compiled tools invoke them, and `scripts/gate.sh`
admits its child scripts before launching them. Before any shell or Lake consumer reads them,
`scripts/tracked-files.sh` admits `lean/lake-manifest.json`, `lean/lean-toolchain`,
`lean/lakefile.lean`, `lean/Bootstrap.lean`, the verified shell scripts (including
`scripts/ci-packages.sh`, `scripts/verify-candidate.sh`,
`scripts/artifact-cache.sh`, and `scripts/profile-proof-cpu.sh`), `lean/ci-packages.pin`,
`lean/no-comments.pin`, `.no-comments.json`, and `comment-ratchet.json`. On both cache-stamp hits and misses, it validates every tracked source under
`lean/` (and any present allowlisted local workspace package under `packages/`:
`acorn-contracts-exec`, `acorn-contracts-verif`, `acorn-worlds`,
`acorn-primitives`, and `acorn-agent-v2`, failing closed on any unadmitted entry under `packages/`,
nested `.git`, missing tracked `lakefile.toml`, `lake-manifest.json`, or
matching `lean-toolchain`, or shadowing `lakefile.lean` on `--for-regula`) on
disk as a current non-symlink regular file beneath non-symlink directories,
enforces real workspace-owned non-symlink containment across `.lake` (in `lean/`
and each present local workspace package), `lean/.lake/packages` (and each
manifest-named dependency checkout directory, its git metadata, configuration
file and manifest file when present), `.lake/config`, Lake's numeric package
configuration cache directories, and `lakefile.olean`, trace and
`lakefile.olean.lock` destinations (ignoring unrelated untracked entries such as
`.DS_Store`, refusing ambient `package-overrides.json` in any active workspace
or local workspace package, and refusing an untracked `lakefile.toml` inside
`lean/` on the `scripts/regula.sh`, `scripts/verify-candidate.sh`, and
`regula-host-apps` routes that use Lake's default resolution), and validates
`lean/lake-manifest.json` both in raw JSON and through Lake's manifest loader
(admitting locked `"git"` entries and allowlisted local workspace `"path"`
entries pinned to `lakefile.toml`, `lake-manifest.json`, `copy != true`, and
`../packages/<pkg>` with real containment) before the first Lake workspace load
in `scripts/gate.sh`, `scripts/regula.sh`, `scripts/verify-host-apps.sh`,
`scripts/verify-candidate.sh`, and `regula-host-apps`.
Repository-relative document path references, browser assets, Lake manifests
and native inputs likewise require tracked regular entries (with `lean/.lake`
and `lean/.lake/packages` admitted only as directory references in
documentation), and `native-audit` queries Lake (`Bootstrap.lean query -J --no-build`)
for `:transImports`, `:c`, and `:c.o.export` across the admitted root native
modules, all non-deferred native modules of declared local executing workspace
packages (`acorn-contracts-exec`, `acorn-worlds`, `acorn-primitives`, `acorn-agent-v2`, failing
closed if any on-disk allowlisted local executing package is absent from
`lean/lake-manifest.json`), and their transitive manifest-locked external native
dependencies (verifying containment under `.`, locked checkouts in
`lean/.lake/packages`, or allowlisted local workspace packages under `packages/`,
refusing `.bc.o` and `.bc.o.trace` artifacts and proof/tooling package leaks
through `AcornArtifacts.execPackageImportAllowed`, and requiring
`-ffp-contract=off` and `-fno-fast-math`), while also walking `.lake/build/ir`
inside manifest-locked dependency checkouts and local workspace packages to
reject bitcode, unpaired `.c`, object, and compile-trace files, or any compiled
local executing native module that bypassed strict audit (enforcing
`-fno-fast-math` on local executing package traces as well) and verify
`-ffp-contract=off`, absence of fast-math flags, and reviewed float primitives
across a non-empty upstream audit scope. When tracked Lean files change,
`scripts/tracked-files.sh` deletes only cached `lakefile.olean` and trace files
whose parsed trace confirms the owning package (`"acorn"` in `lean/`, or the
package name for a local workspace package) (leaving missing, malformed and
other packages' traces untouched) and writes each workspace's tracked-module stamp
atomically through an exclusive temporary file (while `lean/Bootstrap.lean`
writes its override file the same way) before invoking Lake
(`-f lakefile.lean` through `Bootstrap.lean`,
and default workspace resolution after shadow-config refusal and manifest admission for
`scripts/regula.sh` and `regula-host-apps`), while `scripts/verify.sh` admits `scripts/shellcheck.sh` and `scripts/shellcheck.pin`
and delegates script linting to `./scripts/shellcheck.sh check`—checking the four scripts invoked during
verification (`scripts/tracked-files.sh`, `scripts/verify.sh`, `scripts/lean.sh`, and
`scripts/shellcheck.sh`) synchronously before starting `scripts/lean.sh`, and overlapping the seven
non-executed scripts checked by `scripts/verify.sh` (`scripts/start.sh`, `scripts/gate.sh`, `scripts/regula.sh`, `scripts/ci-packages.sh`,
`scripts/verify-candidate.sh`, `scripts/artifact-cache.sh`, and `scripts/profile-proof-cpu.sh`)
concurrently with `./scripts/lean.sh exe acorn-gates` under the unchanged 360-second SIGKILL deadline with
fail-closed exit waiting and signal-trap cleanup—where `./scripts/shellcheck.sh check` resolves only the dedicated
pinned binary inside `lean/.lake/packages` (never searching the shell's executable path), verifies real-directory workspace
containment, the platform binary's SHA-256 digest and a successful `--version` match against the
pinned `0.11.0` release (failing closed on any absence, symlink, digest mismatch, or version failure),
and invokes that binary with `SHELLCHECK_OPTS=''` and `--norc` so ambient configuration cannot alter script checks. The checks take their file lists from Git's stage-0 tracked
regular-file index without materializing a separate HEAD checkout or hashing
every tracked file independently against HEAD; verdict-producing commands
(`./scripts/gate.sh`, `./scripts/verify.sh` outside
diagnostics, `./scripts/regula.sh`, `./scripts/verify-candidate.sh` on its
trusted checkout, `./scripts/artifact-cache.sh pack` and `./scripts/artifact-cache.sh pack-workspace`,
`./scripts/verify-host-apps.sh` — run in CI
by [the host-apps workflow](../.github/workflows/verify-host-apps.yml) — and the
compiled audit executables `acorn-gates` outside diagnostics, non-packing
`artifact-cache` modes, `unused-imports --inspect`, and `replay-preflight`,
`lean-boundary-audit`, `native-audit`, `ownership-audit`, `corpus-audit`,
`viewer-audit`, `regula-host-apps`, `theorem-count`, `intent-check`, and
`frame-check` outside `frame-check print`) additionally
check via Git that the index and working tree report no staged or unstaged
changes against HEAD and no assume-unchanged or skip-worktree index flags
(hosted CI and validation runs already execute on fresh checkouts of the exact
commit), while keeping `git diff --check` and `no-comments`'s internal index
lookup intact. Direct development builds, non-verdict executables (such as
`world-certificates`), `frame-check print`, `./scripts/artifact-cache.sh`
outside packing (key, verify, restore, and their workspace counterparts), and `./scripts/verify.sh diagnostics`
enforce stage-0 regular-file tracked
admission while permitting uncommitted edits to tracked files. Runtime
`--research-profile` selects agent mechanisms; it does not change verification.
Resource, route and compiler flag admission, corpus and declaration checks
always run in ordinary verification, while browser byte generation and
`docs/viewer-ux.md` admission run in `viewer-audit` via
`./scripts/verify-host-apps.sh`. Missing or untracked referenced files fail
admission. In `lean/Bootstrap.lean`, `AcornBootstrap.overrides` inspects every
locked manifest dependency entry even when an earlier dependency is absent, so
missing provisioning cannot hide a later schema or filesystem refusal, and
admits both locked `"git"` entries under `lean/.lake/packages` and allowlisted
local workspace `"path"` entries (`acorn-contracts-exec`, `acorn-contracts-verif`,
`acorn-worlds`, `acorn-primitives`, and `acorn-agent-v2`, validated by
`AcornBootstrap.validateLocalWorkspacePath` to pin configFile to `lakefile.toml`,
manifestFile to `lake-manifest.json`, `copy != true`, real repo-root containment
under `packages/`, no nested `.git`, and no ambient `.lake/package-overrides.json`).
`AcornBootstrap.packageDir`, `AcornArtifacts.admitManifest`
(`lean/AcornTools/Artifacts.lean`), and `AcornDocument.symbols`
(`lean/AcornTools/Corpus/Documents.lean`, delegating manifest validation to
`AcornArtifacts.parseRawManifestEntry` and `AcornArtifacts.validateManifestLayout`
via `AcornArtifacts.unescapePkgName` and the shared canonical entry validator
`AcornArtifacts.validateManifestEntries` / `AcornArtifacts.validateManifestEntry`,
characterized biconditionally by `AcornArtifacts.validateLocalWorkspaceDir_iff`,
`AcornArtifacts.validateManifestEntry_iff`, and
`AcornArtifacts.validateManifestEntries_iff`, with universal entry- and
output-level invariants proved in `AcornArtifacts.validateManifestLayout_ok_invariants`)
resolve each locked dependency directory
to match Lake of Lean v4.36.0's PackageEntry.dirName, so escaped manifest names
such as `«lean-intent»` and `«acorn-contracts-exec»` resolve to `lean-intent`
and `acorn-contracts-exec`. `AcornDocument.external` (`lean/AcornDocument.lean`) admits
external prose names strictly by exact equality with
`AcornDocument.externalSymbols` (after normalizing `::` to `.`), so listing a
namespace or type admits no other member of its namespace (every qualified
external name must be listed in full), and the module imports only Lean's
prelude so the Regula proof claim covers it and `AcornDocument.external_listed`.
In `lean/AcornTools/Corpus/Audit.lean`, `AcornCorpus.check` and
`AcornCorpus.language` audit the full Git-tracked regular-file inventory with
zero directory carve-outs through `Acorn.Host.Viewer.Html.admitZeroJsFile`
(owned in `lean/Acorn/Host/ZeroJs.lean`, `Acorn.Host.ZeroJs`, and re-exported by
`Acorn.Host.Viewer.Html`), whose exact admission boundary over tracked paths is
proved by `Acorn.Host.Viewer.Html.admitZeroJsFile_spec` (aliased as
`Acorn.Host.Viewer.Html.admitZeroJsFile_iff` in `Acorn.Host.Viewer.Html`):
rejecting any lowercase basename ending in a JavaScript or TypeScript suffix
(including exact dot-basenames, proved by
`Acorn.Host.Viewer.Html.hasForbiddenJsPath_dot_basename`), failing closed on any
NUL byte or non-UTF-8 encoding outside the admitted UTF-8 text boundary
(excluding UTF-16, UTF-32, and binary payloads), and rejecting any decoded UTF-8
file satisfying `Acorn.Host.Viewer.Html.ContainsScriptTag`. In hot
`corpus-audit`, document admission skips `docs/viewer-ux.md` and allows
deferred host-app symbols referenced from other tracked documents against parsed
deferred sources; in `lean/AcornTools/ViewerAudit.lean` (`viewer-audit`, run by
`./scripts/verify-host-apps.sh`), `AcornBrowserAudit.check`
(`lean/AcornTools/Corpus/Browser.lean`) verifies the specification table in
`docs/viewer-ux.md` (requiring a unique line containing the Appendix A title
with exact heading `## Appendix A · Constants this document quotes`, scanning
from that heading to the end of `docs/viewer-ux.md` without stopping at a later
heading, requiring the generated constants table to appear consecutively once,
and rejecting any other line containing `|` after that heading) and
`AcornDocument.check` admits every tracked prose document, including
`docs/viewer-ux.md`, against the compiled host-app modules.

Numerical proofs use the executing Lean definitions. Native admission checks
their compiler IR, primitive calls, resource contracts and compiler flags across
root native modules and transitive manifest-locked dependencies, sharing
`lean/AcornTools/Artifacts.lean` (`AcornTools.Artifacts`) for sysroot,
manifest-lock, 5-artifact `module` closure, and proof/tooling package isolation
(`AcornArtifacts.execPackageImportAllowed`). In `lean/AcornTools/Native/Audit.lean`,
semantic route, closure, and self tail-jump admission runs through
`lean/AcornTools/Native/IRCheck.lean` (`AcornNativeIRCheck`) over typed domain
shards in `lean/AcornTools/Native/Routes/*.lean` (including
`lean/AcornTools/Native/Routes/Codecs.lean`, adding 21 ordered IR+C codec/wire
routes and 7 bounded codec/wire self tail-jump checks, aggregated by
`lean/AcornTools/Native/Routes.lean` and verified fail-closed for shard
completeness via `AcornModuleInventory.checkShardsCoveredPure`): walking
`Lean.IR.FnBody` in emission order to enforce ordered subsequence presence and
minimum multiplicity, separate direct-call versus closure-allocation accounting, dual IR
and emitted-C self tail-jump checks, and emitted-C symbol correspondence via
`Lean.getSymbolStem` against verified `.c` artifacts (with `static` definition
matching for compiler-hoisted `_init_…` constant initializers). Compile flag admission
permits `-fPIC` supplied on Linux because it does not authorize floating-point
reassociation, while refusing forbidden fast-math and contraction flags
(`-ffast-math`, `-Ofast`, `-ffp-contract=fast`, `-ffp-contract=on`, and related
options) and `.bc.o` bitcode artifacts, requiring `-ffp-contract=off` (and
`-fno-fast-math` for root and transitive native modules), and verifying exact
`.c` input and `-o` output paths. `AcornVerif.Resource.WordKernel`
(`lean/AcornVerif/Resource/WordKernel.lean`) is a control and resource
abstraction of admitted compiler IR rather than a second implementation of
numerical functions: `lean/AcornTools/Native/Resources.lean` aggregates sharded
roots and reviewed non-numerical initializers from
`lean/AcornTools/Native/Resources/*.lean` (checked fail-closed in
`lean/AcornTools/Native/Audit.lean` via
`AcornModuleInventory.checkShardsCoveredPure`), while
`lean/AcornTools/Native/Audit.lean` loads the shared admitted IR environment
(and preloads per-entry states over their shared dependency base) via
importModulesCore with empty searchPathRef (no ambient search-path fallback),
verifies loaded environments through `AcornArtifacts.verifyLoadedEnvAll` and
`AcornArtifacts.verifyLoadedEnv` while keeping shared regions alive with
leakEnv set until exit, and calls `AcornNativeResourceAudit.auditLoadedWith`
(wrapped by `AcornNativeResourceAudit.auditLoaded`) concurrently alongside
`AcornNativeIRCheck.auditSpecsWith` (wrapped by
`AcornNativeIRCheck.auditSpecs`) and
`AcornNativeRuntimeResources.auditLoadedWith` over pre-cached verified emitted
C sources and C function indexes to extract formal
`WordTree` values from typed compiler IR (Lean.IR.FnBody) for finite scalar
operations and the checked u32 halving recurrence (`Acorn.Portable.powLoopWord`,
33 body visits via `AcornNativeResourceAudit.checkHalving` and
`AcornNativeResourceAudit.extractHalving`), plus startup and first-use once-cell
and eager-initializer closures across every IR-derived root module reachable
from `Acorn.Portable.powLoopWord` and `AcornNativeResourceAudit.roots`
(excluding only the explicit reviewed non-numerical initializer entries in
`AcornNativeResourceAudit.reviewedNonNumericalInitializers`, failing closed if
any listed exclusion becomes stale, and bounding at most 88 distinct cached
initializers and unit startup/first-use credit at most 620). Weighted costs retain primitive and callee
identities (`CostModel`); the unit interpretation is only a structural regression
budget (no unit denotes seconds, bytes, energy, or a hardware instruction, and
`WordTree.costExec_le_cost` does not assert that an assignment describes a
physical machine without a justified external platform model). Ordinary roots
exclude heap operations except explicit bounded integer egress, startup admits
reviewed constructors (`InitExec`, deduplicated by compiler identity
`InitCell.name`), unknown calls and cycles are rejected with the separately
checked halving loop (`HalvingExec`), and extraction, compiler lowering, and
reviewed native primitives remain trusted boundaries. Because Lean's closed-term
cache is not persistent across imports, `AcornNativeResourceAudit.auditLoadedWith`
(sharing the verified-C scanners exposed by
`AcornNativeResourceAudit.readOnceSymbols` and
`AcornNativeResourceAudit.eagerInitializers`) scans each module's verified
emitted C source (covering root and transitive locked external native modules)
using each module's package symbol prefix from Lean.mkPackageSymbolPrefix
(matching a `static lean_once_cell_t` initializer line with a
corresponding `static` scalar or object declaration, or an eager initializer
assignment with matching IR) and re-checks scalar types
against IR; the `4096` extraction fuel bounds the extractor only and never serves
as a claimed program execution bound. Primitive IEEE interpretation remains a native assumption.

Concurrently alongside `AcornNativeResourceAudit.auditLoadedWith` and
`AcornNativeIRCheck.auditSpecsWith`, `lean/AcornTools/Native/Audit.lean`
invokes `AcornNativeRuntimeResources.auditLoadedWith` (wrapped by
`AcornNativeRuntimeResources.auditLoaded` in
`lean/AcornTools/Native/RuntimeResources.lean`, which re-exports its six
submodules `lean/AcornTools/Native/RuntimeResources/Metrics.lean`,
`lean/AcornTools/Native/RuntimeResources/CEmit.lean`,
`lean/AcornTools/Native/RuntimeResources/StaticConsts.lean`,
`lean/AcornTools/Native/RuntimeResources/CRuntime.lean`,
`lean/AcornTools/Native/RuntimeResources/Policy.lean`, and
`lean/AcornTools/Native/RuntimeResources/Costed.lean` via `public import`) over
the admitted IR closure
and pre-cached verified emitted `.c` files across every executing package
(both default and `host-apps` modes), auditing non-entry modules plus
`Entry.Forever` in the shared admitted environment and finalizing every
remaining *Entry* executable module individually over their shared preloaded
dependency base and admitted build closure (failing closed if any executing
closure module is omitted from auditing).
`AcornTools.Native.RuntimeResources` extracts exhaustive static `IRMetrics`
across all `Lean.IR.Expr` and `Lean.IR.FnBody` constructors with memoized
join-point resolution and 64-bit *lean.h* object sizing, enforces universal
per-*fdecl* IR-vs-emitted-C correspondence (`checkCEmitCorrespondence` for
emitted C functions plus `checkMissingCFunctionEmit` failing closed on missing
parameterized definitions, duplicate C definitions, missing 0-parameter
IR reuse or indirect-call bodies, or any 0-parameter declaration with nonzero
constructor/closure/box counts lacking exact `.m_rc = 0` compile-time
`static const` object correspondence), classifies every executing module into a
closed package bucket (`ExecPackageBucket`, delegating to
`AcornModuleInventory.moduleTier?`, explicitly routing *AcornCandidate*,
*Acorn.Candidate*, *AcornAgentV2*, and *Entry.Candidate* namespaces to `.candidateExec`, and
failing closed on unknown or missing package owners) with per-package CPU and
heap ceilings (`PackageBudget`), enforces zero `.extern` in executing modules,
closed pure-C runtime (including `pureOnly = true` on all `.candidateExec`
modules and *Entry.Candidate* entries, aligned with the pure-tier capability
rule in `lean/AcornTools/Boundary/Audit.lean`) and concurrency-owner
allowlists, a global ban on panic/debug/sharecommon/ptr-addr C primitives, and
total direct-call Kosaraju mutual-recursion SCC detection (both across shared
package graphs and inside each individually loaded *Entry* module) against a
closed exact-set allowlist, audits a 51-entry Layer 0A codec, wire, checkpoint,
and transport IR+C root inventory (`codecRoots`), and runs
`auditCostedClosedSubset` across every executing declaration (including every
individually loaded *Entry* and *Entry.Candidate* module, excluding only
`AcornContracts.Cost`): globally banning `CostedWith.mk` (and the legacy *Costed.mk* name),
`Pure.mk` targeting `CostedWith`/`Costed` or any non-allowlisted functor,
escaping `Acorn.CostedWith.instPure` references outside direct `Pure.pure`,
and bare or partially applied `CostedWith.op`/`Costed.op` references;
inspecting both site and value arguments of every fully applied
`CostedWith.op`/`Costed.op` via
`AcornNativeRuntimeResources.checkCostedExprClosedSubsetWithPropMask` (with
scope-safe helper unfolding up to depth 8, head beta-reduction over lambdas,
lets, and bound variables, and erased Prop/type-former argument masking) against
the closed forbidden set `AcornNativeRuntimeResources.forbiddenCostedOpLinearNames`
(linear-time `List`/`Array`/`Vector` and `Acorn.Poly.ActionMask.firstLegal`,
`Acorn.Poly.findLegal`, and `Acorn.Poly.findLegalFrom` primitives) and banning
bare or non-allowlisted `GetElem.getElem`/`GetElem?.getElem?`/`GetElem?.getElem!`
indexing outside `AcornNativeRuntimeResources.safeCostedOpGetElemContainers`
(array, vector, byte-array, subarray, and bit-vector containers), backed by
`AcornNativeRuntimeResources.selfCheck_costed_op_closedSubset`; and
outright banning `CostedWith.pure`/`Costed.pure`/`Acorn.CostedWith.instPure`
and non-allowlisted `Pure.pure` in `.candidateExec` modules (leaving frozen
baseline `Costed.pure` uses such as `RateState.skillCosted` untouched). Paired
Layer 0A codec contracts in
`packages/acorn-contracts-exec/AcornContracts/Codec.lean`,
`packages/acorn-contracts-exec/AcornContracts/Format.lean`,
`packages/acorn-contracts-exec/AcornContracts/Wire/Codec.lean`, and
`packages/acorn-contracts-exec/AcornContracts/Envelope.lean` add
`CodecResourceBounds` (`maxBytes ≤ maxHeapBytes`, `maxBytes ≤ maxEncodeSteps`,
`maxBytes ≤ maxDecodeSteps`, with combinators sizing heap via `listByteHeapBytes`),
`Codec.BoundedCanonical`, `Format.BoundedExact`, `Format.boundedList`,
fuel-capped `Format.naturalBounded`, and wire/framed and tagged binary
checkpoint envelope `BoundedExact` proofs (`envelopeFormat_boundedExact`,
`taggedFormat_boundedExact`).
As explicit TCB boundaries, `IRMetrics` bounds static per-invocation IR
operations and 64-bit *lean.h* object/byte allocations rather than physical
hardware wall-clock or RSS; while `auditCostedClosedSubset` rejects the finite
`AcornNativeRuntimeResources.forbiddenCostedOpLinearNames` denylist and
non-allowlisted container indexing inside `CostedWith.op`/`Costed.op` up to
helper-unfolding depth 8 and lambda/let/bound-variable head reduction,
uncharged linear work via top-level wrappers, helper chains deeper than 8, or
unblocked `Init`/`Std` linear primitives outside that denylist—together with
compiled work/heap bounds for executing declarations—rests on the universal
per-package IR/C `PackageBudget`, `codecRoots`, and direct-call acyclic SCC
checks alongside independent referee review; dynamic `List`/`Array` allocations
inside `Init` helpers remain proportional to proved `Format.BoundedExact` bounds
specifically for the bounded Layer 0A codecs rather than being separately
instrumented inside the `Init` C runtime; and arbitrary `.candidateExec` or
general executing self-loops and `Init` primitive calls are governed by static
per-invocation `PackageBudget`, `selfLoops` accounting, acyclic SCC checks,
pure-C allowlisting, and independent referee review rather than dynamic
runtime `Init` allocation instrumentation.

Native build provenance embeds source, toolchain, and audit identifiers into
`NativeApp` (`lean/NativeApp/Build.lean`), which is a build/OS bootstrap
boundary outside the core algorithm library `Acorn`. In `lean/lakefile.lean`,
the `NativeApp` and AcornViewer libraries and the `acorn-core` and
`acorn-viewer` executables declare Lake's nativeProvenance target (alongside
checkpointSync) in extraDepTargets, so provenanceJob runs before `NativeApp` or
AcornViewer compiles and contributes its trace to `NativeApp.Build`. provenanceJob admits
`lean/Acorn/Host/AuditPins.lean` as a Git-tracked regular file, collects tracked
regular entries under `lean/` and under present local executing workspace
packages (`packages/acorn-contracts-exec/`, `packages/acorn-worlds/`,
`packages/acorn-primitives/`, and `packages/acorn-agent-v2/`) via nativeSources (every `.lean` and `.c` file,
including `lean/Acorn/Host/AuditPins.lean`, `lean/Acorn/Host/Viewer/Html.lean`,
`lean/Acorn/Host/Viewer/ServerView.lean`, and `lean/os/checkpoint-sync.c`, plus
`lean/lean-toolchain`, `lean/lake-manifest.json`, and each present local package's
`lakefile.toml`, `lean-toolchain`, and `lake-manifest.json`), resolves real paths, and
sorts them. nativeDigests (shared by singleton hashing in
nativeDigest) rejects paths containing newlines, hashes the list in one
`openssl dgst -sha256 -r` invocation, and requires one lowercase
64-hex-character SHA-256 digest per input in order with the matching path.
provenanceJob requires every resolved real path to lie beneath the repository
root, writes the sorted repository-relative inventory (`acorn-lean-source-v2`)
to `.lake/build/native-source-inventory.txt`, and hashes it to produce the
64-hex-character source digest. It also queries `lean --version`,
`leanc --version`, and `cc --version` (refusing any non-zero exit), writes those
outputs together with the shared strict floating-point flags nativeFloatFlags
(`-ffp-contract=off`, `-fno-fast-math`), the `checkpoint-sync` C compiler flags
checkpointFlags, and the `source=` digest line (`acorn-lean-build-v1`) to
`.lake/build/native-build-identity.txt`, and hashes that file to produce the
64-hex-character build digest. Finally, it reads
`lean/Acorn/Host/AuditPins.lean` (the single owner of
`Acorn.Host.AuditPins.declaredDigest`), requires a unique
`def declaredDigest : UInt64 := 0x` literal with 16 lowercase hexadecimal digits
followed by a newline, and writes the source, build, and audit lines to
`.lake/build/native-provenance.txt`, keying Lake's dependency trace on the
binary contents of all collected sources together with the compiler/flag
settings and sorted source paths. `lean/NativeApp/Build.lean` embeds those three
files at compile time through `include_str`: the private provenance triple,
`NativeApp.sourceInventory` (the source framing for explicitly requested
scientific execution), and `NativeApp.buildRecord` (the compiler settings
recorded beside the source identity). `NativeApp.decodeBuildIdentity` admits the
embedded provenance into `Acorn.Host.Viewer.TelemetryBuild` only when it
consists of exactly three newline-terminated lowercase hexadecimal strings of
lengths 64, 64, and 16; `NativeApp.buildIdentity` supplies that decoded record
to shared telemetry and execution, and `NativeApp.runCore`'s streaming campaign
path (`lean/NativeApp/Core.lean`) and `NativeApp.executeMutationAudit`
(`lean/NativeApp/MutationAudit.lean`) refuse to run when
`NativeApp.buildIdentity` fails admission. Compiler, native toolchain, OpenSSL
hashing, and Lake build orchestration (including trace freshness and that the
build files read by `include_str` correspond to the compiled binary) remain
trusted boundaries: Lean code does not verify that a supplied or embedded build
digest identifies the executing binary
(`lean/Acorn/Host/Telemetry/CoreTelemetry.lean`, re-exported by the shim
`lean/Acorn/Host/Viewer/CoreTelemetry.lean`). These digests establish raw byte
identity and mutation detection only; they never supply cryptographic
authenticity, tamper resistance against an untrusted build environment, or a
correctness theorem.

The merge gate is `./scripts/gate.sh`. The no-mistakes pipeline runs it
(`.no-mistakes.yaml`) before a pull request opens, on the exact commit it
validates, and every gate check enumerates only Git-tracked stage-0 regular
files so untracked working-copy entries do not enter checks or change the
verdict, apart from the deliberate fail-closed refusals of ambient
`package-overrides.json` in an active workspace or local workspace package,
non-regular or symlinked entries in checked `.lake` destinations, untracked or
non-regular entries inside scanned targets directories (`lean/AcornVerif/Targets/`
or `packages/acorn-contracts-verif/AcornContractsVerif/Targets/`) during `frame-check`,
an untracked `lakefile.toml` inside `lean/` during `scripts/regula.sh` or
`regula-host-apps`, an untracked nested `.git` directory inside `lean/` or a
local workspace package (which redirects subtree index lookup so verdict routes
fail closed), unadmitted entries under `packages/`, and on-disk allowlisted
local workspace packages absent from `lean/lake-manifest.json` or
`.no-comments.json` (or shadowed by a `lakefile.lean`). In a reused local checkout (unlike fresh hosted CI
checkouts), that untracked-file boundary also rests on two residual
local-checkout hypotheses: no direct out-of-wrapper Lake reconfiguration was
run across a stage/unstage transition (since `scripts/tracked-files.sh` clears
Acorn's cached `lakefile.olean` only when its tracked-module stamp changes,
leaving any out-of-wrapper cached module list until `.lake/config` is cleared),
and no untracked `.gitattributes` or local Git conversion filter alters
working-tree comparison bytes under the `git diff HEAD` clean check. GitHub runs
the same checks through the three-phase
[verification workflow](../.github/workflows/verify.yml) at each event that
gives a pull request its head, within the limits described after the frame check
below. The gate provisions the pinned dependencies, then—in local
`./scripts/gate.sh` and on GitHub cold builds, `DIRTY=ALL`, or dirty cones
exceeding 60 excluded modules—runs the command twice,
each run under its own 360-second deadline (building from cold project outputs
in local pipeline runs and on cold fallback, or reusing trace-valid non-dirty
outputs when GitHub Actions restores `acorn-main-base` in Phase 1 before
ordinary verification; warm GitHub Phase 1 runs with at most 60 excluded
modules run the complete command directly in one 360-second deadline, as
detailed below). The first, `./scripts/verify.sh build-executing`, admits the
tracked sources as the complete command does (including ownership, module-header
and parse-time zero-comment admission of frozen *AcornRung1Archive* and the 63
deferred host-app files), then selects every active (non-archive), non-deferred
module outside the proof libraries `AcornVerif` and *AcornContractsVerif* except
the `AcornTools.AxiomPins` modules (`lean/AcornTools/AxiomPins/*.lean`), every
non-deferred executable (excluding deferred AcornViewer and AcornMicroduck
modules and executables, which build in `./scripts/verify-host-apps.sh`), and
every executing-tier module of declared local workspace packages
(`acorn-contracts-exec`, `acorn-worlds`, `acorn-primitives`, and `acorn-agent-v2`, skipping
verification-tier packages such as `acorn-contracts-verif` and refusing module
collisions with `lean/`). It builds these targets and
their dependencies, with native objects (`:c.o.export`) where
`AcornModuleInventory.nativeModule` holds, and admits nothing
after the build. The axiom pins import the proof library, so they remain in the
second stage despite belonging to the tools. The second is the identical
complete command, which selects every active (non-archive), non-deferred tracked
module and executable (`AcornOwnershipAudit.sources` filtered to non-deferred
modules, excluding non-default *AcornRung1Archive*, which stays buildable
standalone via `./scripts/lean.sh build AcornRung1Archive --wfail`, and deferred
host-app targets) together with all modules of every declared local workspace
package across all tiers (including `acorn-contracts-verif` and decision
registries): Lake reuses an output of the first only where its trace
matches the checked-out source, toolchain and options, and builds the rest. So
in the gate the cold build and the checks no longer share one deadline: the
first bounds the build of the active non-deferred executing library, the
non-deferred tools except the axiom pins, and their dependencies; the second
bounds the remaining active proof build, the non-deferred axiom pins and every
ordinary check (while `./scripts/verify-host-apps.sh` builds and checks the
deferred host-app libraries, executables, tools and
`lean/AcornTools/AxiomPins/Viewer.lean`).
On a four-processor machine the cold build with the checks beside
it inside one deadline left too little margin. The gate then runs the
[Regula audit](#regula-audit) (600-second deadline), lean-intent's four checks
(180-second deadline), the frame check (120-second deadline) and the
append-only owners' log check (`scripts/tracked-files.sh` `check-owners-log`,
60-second deadline) on the same
commit (each also when an earlier step failed), and, only when ordinary
verification succeeded (so un-admitted sources are never elaborated), the pinned
`no-comments` check (`.no-comments.json`, `comment-ratchet.json`,
`lean/no-comments.pin`, 60-second tracked-file admission deadline and 300-second
execution deadline), passing only when both verification runs, the Regula audit,
lean-intent's four checks, the frame check, the append-only owners' log check
and the `no-comments` check all pass. Every post-verification deadline uses GNU coreutils timeout
with process-group SIGKILL and no grace period, matching `scripts/verify.sh`
(exit status `137` on deadline SIGKILL or external SIGKILL fails the check and
the gate). `scripts/gate.sh` isolates every phase's temporary directory (provisioning, both
verification stages and every post-verification check) under a parent-owned
scratch directory removed on exit or cancellation, runs provisioning functions
and external phases in dedicated process groups with interruptible waits (using
direct process replacement so `scripts/verify.sh`'s GNU timeout and its
descendants share the recorded group) so SIGINT/SIGTERM cancellation signals
and reaps active child groups (subject to POSIX Bash's normal
launch-to-PID-recording boundary), and reaps any surviving group members after
each wait returns.
When ordinary verification passed, `scripts/gate.sh` first verifies
`no-comments` cache containment, offline SHA-256 against `lean/no-comments.pin`
(for `darwin-arm64` and `linux-x86_64`) and bounded tracked-file admission
(`admit-no-comments`, timed and bounded separately under its 60-second deadline)
of `.no-comments.json` and its configured ratchet path, the `lean/` workspace
plus any allowlisted local workspace directories under `packages/`
(`acorn-contracts-exec`, `acorn-contracts-verif`, `acorn-worlds`,
`acorn-primitives`, and `acorn-agent-v2`, requiring `-f lakefile.toml`, `--offline`, and `--no-cache`
in their Lake flags, admitting their tracked `lakefile.toml`,
`lake-manifest.json`, `lean-toolchain`, and `.lake` containment, and failing
closed if an allowlisted package exists on disk under `packages/` while absent
from `.no-comments.json`),
Lake flags (refusing reconfiguring/rehashing flags such as `-R`,
`--reconfigure`, `--rehash` and `--old`), empty tool/workspace-exclude prefixes,
the admitted frozen-archive (*lean/AcornRung1Archive/*) exclude prefix, the
standalone Layer-2 candidate templates (`templates/`) exclude prefix (enforcing
zero comments fail-closed across every tracked `.lean` file under `templates/`
via Lean's `Init`-only parser), and the closed set of 14 deferred host-app
exclude prefixes under `lean/` alongside `lean/no-comments.pin`. It then runs the Regula audit in the foreground while
the background subshell runs lean-intent's four checks, the frame check, and
the append-only owners' log check concurrently (each with its own isolated
temporary directory, timeout, and process-group reap anchor) and then (when
admitted) runs the `no-comments` check, passing only when every check and the
background supervisor itself exit cleanly (recording missing timing data as
unavailable rather than zero). Because ordinary verification has
already built every active (non-archive), non-deferred module and executable
(deferred host-app modules and executables build in
`./scripts/verify-host-apps.sh`) and synchronized Lake's configuration cache,
the generated override file and the tracked-module stamp inside
`lean/.lake/`, those compiled and cached build artifacts stay unmodified across
the overlapped phase: `sync-config` writes its comparison file inside temporary
storage and creates no files under `lean/.lake/` on a stamp hit (writing an
exclusive staging file beside the stamp only on a stamp miss),
`.no-comments.json` admission forbids Lake reconfiguring flags, and each
bounded phase writes temporary/staging files inside its isolated parent-owned
scratch directory. In that overlapped phase
`no-comments` runs with `--jobs` set to one less than the host CPU count,
clamped between `1` and `6` (3 workers on a four-processor runner and 6 on
larger hosts), leaving headroom for Regula's parallelized kernel replay and
limiting concurrent worker parallelism; the worker cap is a concurrency bound
and does not enforce a hard combined-memory ceiling (measured on macOS arm64,
the overlapped post-verification phase peaked at 6.31 GiB physical footprint at
`--jobs 3` and 6.95 GiB at `--jobs 6`, while Ubuntu runner memory headroom
rests on the 16 GiB runner image). When verification failed, Regula,
lean-intent, the frame check and the append-only owners' log check run one after
another under their individual deadlines, and the `no-comments` check is refused
without executing the binary.
When executed in the hot merge gate, `no-comments` checks all active
(non-archive), non-deferred `.lean` files across `lean/` (including
`lean/lakefile.lean`, excluding frozen archive sources under
*lean/AcornRung1Archive/*, whose zero-comment invariant is enforced at parse
time by `AcornBoundaryAudit.inspectArchiveNoComments` during
`lean-boundary-audit proof-source`, standalone Layer-2 candidate templates
under `templates/`, whose zero-comment invariant is enforced at parse time by
`scripts/tracked-files.sh` `admit-no-comments` during `./scripts/gate.sh` and
by `scripts/verify-candidate.sh`, and the 63 deferred host-app `lean/` files
covered by the 14 closed exclude prefixes in `.no-comments.json`),
`packages/acorn-contracts-exec/`, `packages/acorn-contracts-verif/`,
`packages/acorn-worlds/`, `packages/acorn-primitives/`, and `packages/acorn-agent-v2/`, while hot
`lean-boundary-audit` enforces zero comments at parse time across all 63
deferred host-app files and `./scripts/verify-host-apps.sh` runs pinned
`no-comments` across all active and host-app `lean/` files (excluding only
*lean/AcornRung1Archive/* and `templates/`), `packages/acorn-contracts-exec/`,
`packages/acorn-contracts-verif/`, `packages/acorn-worlds/`,
`packages/acorn-primitives/`, and `packages/acorn-agent-v2/`, using the explicit `-f lakefile.lean` (for `lean/`)
and `-f lakefile.toml` (for each local workspace package) configuration flags in
`.no-comments.json`, against `comment-ratchet.json` for exact head sync, plus
unconditional monotonic non-growth against the merge-base ratchet alongside
rejecting newly excluded files that still hold comments at the merge base
(tracked files with zero comments carry no ratchet entry). The pinned
`lean-no-comments` v0.5.0 release uses single-parse elaboration with
debug.skipKernelTC, `.olean` transparency bucketing, a fail-closed
syntax-inert fast path (falling back to unmodified full imports and full
elaboration on any parse error, shadowed or unverified open, unknown option,
matched custom macro/elaborator hook, or non-inert command), deterministic
modular sharding via `--shard s/K` (used across 4 concurrent jobs in the
three-phase verification workflow, where Phase 3 checks exact 4/4 completeness),
and prefix-cached persistent worker processes reused across files sharing a
matching runtime environment; while governed executing/proof modules are
barred from defining unsafe or native-plugin initializers by
`lean-boundary-audit`, persistent worker reuse across matching-environment
files (including tooling modules and imported libraries) rests on
the upstream tool's documented trust assumption that elaborated commands and
imported plugins or initializers do not depend on per-file isolation of
process-global mutable state within a batch.

The lean-intent checks run from `lean/AcornTools/Intent.lean` against lean-intent
v0.5.0 (`lean/lakefile.lean`, locked in `lean/lake-manifest.json`). It reads the
modules from Lake: the libraries among the default targets, through the Lake
script intentLibraries of the [Lake configuration](../lean/lakefile.lean), and
the modules of each through the modules facet of Lake itself, merged with the
tracked modules of any declared local verification packages in
`lean/lake-manifest.json` (`acorn-contracts-verif`, failing closed if an
on-disk local verification package under `packages/` is absent from
`lean/lake-manifest.json`, contains nested `.git`, or declares archive/tooling
modules), refusing an empty list of libraries, a library or package with no
module, and any duplicate library label or module; and it reads the
package's executable targets and root modules through the Lake script
acornTargets, selecting the 18 non-deferred executables by default (or all
22 executables when
`./scripts/verify-host-apps.sh` passes `--all-executables`) and refusing an
empty or duplicated executable inventory. It imports the selected modules into
one isolated worker environment through `AcornArtifacts.admitBuildClosure` and
`AcornArtifacts.importAdmitted` (with Lake output verification enabled) for
the module-level readers of all four lean-intent checks: the confirmation check,
which decides that each deliverable's current revision is confirmed by answers
whose authority traces back to the owner; the implementation check, which under
lean-intent v0.5.0 requires each declared implementation (direct or via
projection witness) to prove that its recorded constant meets the record (both
domain hypotheses and properties, as
`AcornVerif.Intent.Implementations.dayImplementation` proves via
`AcornVerif.Intent.Implementations.dayView` and
`AcornVerif.Intent.DayCycle.acornStandardDay_meets` over executing
`Acorn.Host.World.dayPhase`); the required-theorems
check, which verifies that every declared deliverable has exactly one typed
required-theorems record (`lean/AcornVerif/Intent/Required.lean`:
`AcornVerif.Intent.Required.dayRequired`,
`AcornVerif.Intent.Required.hashRequired`,
`AcornVerif.Intent.Required.worldInterfaceRequired`,
`AcornVerif.Intent.Required.oneStreamRequired`,
`AcornVerif.Intent.Required.bigClass10Required`,
`AcornVerif.Intent.Required.streamPostconditionRequired`,
`AcornVerif.Intent.Required.frame2Required`, and
`AcornVerif.Intent.Required.r2a2CapRequired`) whose adequacy obligations, blind
comparisons and cited theorems live in the built modules; and the execution
check, run in strict mode (`strict := true`) against the selected Lake
executable inventory (the 18 non-deferred executables in hot `./scripts/gate.sh`,
and all 22 executables including `acorn-viewer`, `microduck-host`,
`viewer-audit`, and `regula-host-apps` via `--all-executables` in
`./scripts/verify-host-apps.sh`) via lean-intent's proved isolated worker
protocol (finishStrict and exact wire codecs) by reading declared execution
claims and noncomputability facts from the module-level worker environment and
inspecting every selected executable root in one batched isolated worker
process (`--worker-executables`) that admits the build closure once through
`AcornArtifacts.admitBuildClosure` and inspects each executable root
sequentially through `AcornArtifacts.withAdmittedImportModules` (unmapping each
imported environment's `.olean` compacted regions via
`AcornArtifacts.flushOLeanCache` before the next executable loads, avoiding
multi-gigabyte memory accumulation beside Regula on 16 GiB CI runners),
verifying that every executable root compiles a `main`
entry point, every declared deliverable is claimed by at least one executable,
every non-exempt executable claims at least one deliverable, every entry of the
closed exemption allowlist names a distinct unclaimed selected Lake executable,
and every declared execution claim for a non-awaiting deliverable reaches its
deliverable's recorded computable implementation constant from `main` in
compiled IR. The gate passes only when the confirmation check finds nothing, the
implementation check finds nothing and its reported awaiting-implementation
declarations match, as a set of `(deliverable, reason)` pairs, the checker's one
closed reviewed awaiting list in `lean/AcornTools/Intent.lean`, each with the issue
that tracks its fulfilment proof
(`AcornVerif.Intent.expectedAwaiting_iff`, `AcornVerif.Intent.accounted_of_expectedAwaiting`),
the required-theorems check finds nothing and checks a non-empty set of theorems (so
removing all required-theorems declarations cannot pass vacuously), and the strict
execution check finds nothing with zero idle executables and zero unrun
deliverables. Any other finding, an unreviewed awaiting-implementation declaration
or altered reason, a listed awaiting name that is no declared deliverable or lacks
its awaiting declaration, and a listed deliverable that gains an implementation
each fail it, and the checks refuse a project that declares no
deliverable. The awaiting list matches the single declared awaiting record in
`lean/AcornVerif/Intent/Implementations.lean`:
`AcornVerif.Intent.Implementations.hashAwaiting` for the hash record's
deliverable (`AcornVerif.Intent.Decisions.hashDeliverable`), whose implementation
proof for `Rng.hash2` and `Rng.hash3` parked rbeauchamp/acorn#184 tracks
(`AcornVerif.Intent.Required.hashRequired` proves O2 before running via the
synthetic witness `AcornVerif.Intent.Hash.o2Model` in
`AcornVerif.Intent.Hash.hashes_o2Run`, which shows only that the record has a
model and is not `Rng.hash2` or `Rng.hash3`; decided on the owner's behalf by
the agent supervising Acorn's research on 2026-11-03), since the intent-first
method confirms a record before its implementation exists; it stays closed and
reviewed in `lean/AcornTools/Intent.lean` until its implementation proof lands.
Seven of the eight declared deliverables—including all four top-level mission
contracts (#213, #214, #215, and #219, closing umbrella #178) and the candidate
`R2-A2-Cap` feature subsystem (#19)—are now implemented directly on executing
definitions:
- `AcornVerif.Intent.Decisions.dayDeliverable`, discharged by
  `AcornVerif.Intent.Implementations.dayImplementation` recording executing
  `Acorn.Host.World.dayPhase` of `AcornWorlds.WorldState` through
  `AcornVerif.Intent.Implementations.dayView` (with refutation and non-constancy
  theorems `dayView_refutes_const`, `dayView_no_const_impl`, `dayView_nonConstant`,
  and caller-linking theorems `AcornVerif.Intent.DayCycle.payAndAct_spends` and
  `AcornVerif.Intent.DayCycle.observe_day` checked by `AcornVerif.Intent.Required.dayRequired`).
- `AcornVerif.Intent.Decisions.bigClass10Deliverable` (Contract 2, rbeauchamp/acorn#214,
  checked by `AcornVerif.Intent.Required.bigClass10Required`), discharged on executing
  `Acorn.Host.World.step` of `AcornWorlds.WorldDynamics` by
  `AcornVerif.Intent.Implementations.bigClass10Implementation` through
  `AcornVerif.Intent.BigClassImplementation.bigClass10View` (backed by
  `AcornVerif.Intent.BigClassGridTerrain` and `AcornVerif.Intent.BigClassImplementation`:
  `bigClassConfig_admissible`, `bigClass_terrain_grass`, `bigClass_find_feasible`,
  `gridWorldWith_worldStep_eq`, `bigClassCounted_length`, `bigClassCounted_nodup`,
  `worldStep_meets_bigClass10`, and anti-triviality refutations
  `bigClass10View_refutes_const`, `bigClass10View_no_const_impl`,
  `bigClass10View_nonConstant`, `bigClass10View_refutes_wrongDone`,
  `bigClass10View_no_wrongDone_impl`, and `bigClass10View_nonConstant_wrongDone`; scope
  boundary: uses Acorn's real concealed-target goal `Goal.find` and unmodified
  `CurrentGridWorld.percept .complete` over a `WorldConfig.admit`-admitted flat-grass
  config `bigClassConfig` with `baseScale = 2^90`, `seed = 2`, `side = 1024`,
  `deerCap = 0`, `foodCap = 0`, and 4,056 duplicate-free annulus targets at
  `7 <= |dx| + |dy| <= 45` where `10 * 364 = 3,640 <= 4,056`, rather than procedural
  `WorldConfig.standard` terrain with obstacles, deer, and food).
- `AcornVerif.Intent.Decisions.frame2Deliverable` (checked by
  `AcornVerif.Intent.Required.frame2Required`), discharged by
  `AcornVerif.Intent.Implementations.frame2Implementation` recording executing
  `Acorn.V2.Agent.v2WireFactory` of `AcornAgentV2.Step` through
  `AcornVerif.Intent.Implementations.frame2View` (with `frame2View_refutes_const`,
  `frame2View_no_const_impl`, and `frame2View_nonConstant`, backed by
  `AcornVerif.V2.AgentV2Frame2Bridge.v2WireFactory_meets_frame2_expectedRegret`).
- `AcornVerif.Intent.Decisions.worldInterfaceDeliverable` (Contract 1, checked by
  `AcornVerif.Intent.Required.worldInterfaceRequired`), discharged on executing
  `Acorn.V2.Agent.v2WireFactory` by
  `AcornVerif.Intent.Implementations.worldInterfaceImplementation` through
  `AcornVerif.Intent.WorldInterfaceImplementation.worldInterfaceView` (backed by
  `v2WireFactory_meets_worldInterface`, `v2WireFactory_worldInterface_changesActions`,
  `worldInterfaceView_refutes_const`, `worldInterfaceView_no_const_impl`,
  `worldInterfaceView_nonConstant`, and `rejectAllWireFactory_session_openPayload_rejected`;
  scope boundaries: Obligation 13 concrete tile-world, ARC-AGI-3, and Microduck
  `PolyWireWorld` instances remain future work beyond the minimal step-varying-mask
  witness `maskCycleWireWorld`, and because no `admitInterface` reduction lemma is
  exported from opaque `AcornAgentV2/Step.lean`, `worldInterfaceView`'s `goesOn` stays
  unconditional while `rejectAllWireFactory_session_openPayload_rejected` proves wire
  handshake refusal when `admitInterface = false`).
- `AcornVerif.Intent.Decisions.oneStreamDeliverable` (Contract 3, checked by
  `AcornVerif.Intent.Required.oneStreamRequired`), discharged on executing
  `Acorn.V2.Agent.v2WireFactory` by
  `AcornVerif.Intent.Implementations.oneStreamImplementation` through
  `AcornVerif.Intent.OneStreamImplementation.oneStreamView` (backed by
  `v2WireFactory_meets_oneStream`, `oneStreamView_v2_updates_eq_stepReceipt`,
  `oneStreamView_v2_stepCosted_within_work`, `oneStreamView_v2_actualWork_le_work`,
  `oneStreamView_v2_resume_eq_resumeState`, `oneStreamView_refutes_bad`,
  `oneStreamView_no_bad_impl`, `oneStreamView_nonConstant`,
  `oneStreamView_refutes_zeroWorkEnvelope`, and `oneStreamView_refutes_fakePlanDecrement`;
  scope boundaries: `oneStreamImplementation` links `v2WireFactory` to `StepReceipt`,
  `CostedWith`, `encodeState`/`decodeState`, and bounded per-step work over minimal
  witness `oneStreamWorld`, while V2 once-only non-replay on `Acorn.V2.Agent.v2WireFactory` remains an
  open [obligation 7](mission-contract.md#open-obligations) item (polymorphic `AcornVerif.OnceOnly.OnceOnlyNoReplay`
  is now formalized in `AcornContractsVerif.OnceOnly` and discharged on executing `Acorn.R2A2Cap.r2a2CapWireFactory`)
  and Wire Protocol v1.0 carries no live save/resume opcode yet,
  so resumption is proved directly on `encodeState`/`decodeState`).
- `AcornVerif.Intent.Decisions.streamPostconditionDeliverable` (Mode-B stream-reward
  postcondition, rbeauchamp/acorn#219, checked by
  `AcornVerif.Intent.Required.streamPostconditionRequired`), discharged on executing
  `Acorn.V2.Agent.v2WireFactory` by
  `AcornVerif.Intent.Implementations.streamPostconditionImplementation` through
  `AcornVerif.Intent.Implementations.streamPostconditionView`
  (`AcornVerif.Intent.StreamPostconditionImplementation.wireFactoryStreamPerceivingView`,
  backed by `v2WireFactory_meets_streamPerceivingView`,
  `streamPostconditionView_refutes_const`, `streamPostconditionView_no_const_impl`,
  `streamPostconditionView_nonConstant`, `v2WireFactory_perceivingStream_total`,
  `perceivingStreamTrial_frozen_beats_keepsNothing`,
  `v2WireFactory_perceivingStream_nonVacuous_keepsSolving`, and
  `v2WireFactory_perceivingStream_nonVacuous_learnsAgain`), alongside companion Mode-B
  stream certificates `wireFactoryStreamRegimeShiftView` (`regimeShiftStreamTrial`,
  `v2WireFactory_regimeShift_meets_streamPostcondition`) and `wireFactoryStreamTenDoorView`
  (`tenDoorStreamTrial`, `v2WireFactory_tenDoor_meets_streamPostcondition`,
  `v2WireFactory_tenDoor_meets_bigClass10`) and M2 capacity-rung theorems
  (`v2WireFactory_tenDoor_beyondCapacity_unsolved`,
  `v2WireFactory_tenDoor_beyondCapacity_solved_bound`, `tenDoor_capacityDependent`,
  `v2ResourceBudget_admitted_scaling`, `tenDoor_stationaryBigCampaign`,
  `codeDoors_bigScalingFamily`, and `codeDoors_frozen_beats_experienceFree`;
  scope boundaries: first, `perceivingStreamTrial` discharges #219 over 8 counted
  members at fixed seed 0 with `.threeRivals` strict four-way separation
  (`-96 < -96 + 1/16 < 24 < 24 + 1/16`), post-information cutoff `stopStep = 3`
  (`perceivingFrozenWitness`), Fork S1 Option C reward-goal matching, and non-vacuous
  Clause 10 (`streamKeepsSolving`) and Clause 11 (`streamLearnsAgain`) inhabitation—where
  `v2WireFactory_perceivingStream_nonVacuous_keepsSolving` at `(.inr (0, 1), 2, 3)`
  inhabits both Clause 10 and Clause 11's full tail premise while
  `v2WireFactory_perceivingStream_nonVacuous_learnsAgain` witnesses pairwise return at
  `(.inl (a0, false), 0, 2)`—not yet `bigClass10` or a high-probability seed distribution;
  second, `tenDoorStreamTrial` and `regimeShiftStreamTrial` are companion certificates
  rather than the #219 implementation projection view; third, on #276, executing
  `v2WireFactory` satisfies the beyond-capacity pigeonhole bounds and
  `v2ResourceBudget_admitted_scaling`, `tenDoor_capacityDependent`'s tight-width universal
  bound covers `v2WireFactory` via `v2TenDoorKernelAgent_memoryWithin` while
  `tenDoorSlotSpec`'s `SlotCodeSpec.looseAgent` supplies the loose-width witness, and
  `v2WireFactory_tenDoor_meets_bigClass10` instantiates the factory-independent ten-door
  world-class `bigClass10` small-share property `tenDoorTrial_meets_bigClass10`, while the
  ~10^6-step cross-slot continual learners (`twoSlotLearner` on
  `tenDoor_stationaryBigCampaign` and uniform 1-bit `parityLearner` on
  `codeDoors_bigScalingFamily`) witness budget-admitted continuing classes rather than
  proving `v2WireFactory` itself solves ~10^6-step cross-slot continual campaigns, so #276
  stays open while standalone Contract 2 `bigClass10Deliverable` (#214) is discharged on
  executing `Acorn.Host.World.step` above; and fourth, the static-bits budget
  (80) of `v2ResourceBudget` measures prefix-free codeword length inside
  `tenDoorCapacityArch` rather than compiled binary size, and
  `codeDoors_frozen_beats_experienceFree` proves `FreezesOnClass` at `w + 1` without
  claiming `oneSlotLearner` fits in 3 static bits).
- `AcornVerif.Intent.Decisions.r2a2CapDeliverable` (candidate `R2-A2-Cap`
  continual-learning feature subsystem, rbeauchamp/acorn#19, checked by
  `AcornVerif.Intent.Required.r2a2CapRequired`), discharged on executing
  `Acorn.R2A2Cap.r2a2CapKernel` of `AcornPrimitives.R2A2Cap` (factored across
  `AcornPrimitives.R2A2CapCore`, `AcornPrimitives.R2A2Cap`, and
  `AcornPrimitives.R2A2CapCodec`, coupling
  `defaultR2A2CapOps` directly to `mkR2A2CapFactory defaultR2A2CapOps = r2a2CapWireFactory`
  executed behind `wire-agent --agent r2a2cap`) by
  `AcornVerif.Intent.Implementations.r2a2CapImplementation` through the
  `kernelValid`-gated projection `AcornVerif.Intent.R2A2CapImplementation.r2a2CapView`
  (backed by `r2a2CapKernel_meets_r2a2Cap`, `r2a2CapKernel_valid`,
  `r2a2CapView_refutes_of_not_valid`, fourteen distinct non-constancy refutation
  families `r2a2CapView_refutes_lobotomizedStub`,
  `r2a2CapView_refutes_noOpFactory`, `r2a2CapView_refutes_mismatchedFactory`,
  `r2a2CapView_refutes_constStepSize`, `r2a2CapView_refutes_nanPass`,
  `r2a2CapView_refutes_uncappedBeta`, `r2a2CapView_refutes_frozenBeta`,
  `r2a2CapView_refutes_meanUtil`, `r2a2CapView_refutes_thresholdGt`,
  `r2a2CapView_refutes_frozenGt`, `r2a2CapView_refutes_badBiasTransfer`,
  `r2a2CapView_refutes_badTieWindow`, `r2a2CapView_refutes_zeroWork`, and
  `r2a2CapView_refutes_dupFanIn`, plus direct `Binary32` and live-factory
  execution-linkage theorems `admitWord32_exact_linkage`,
  `admitWord32_binary32_exact`, `buildFanInIndices_valid`,
  `forWire_betaMax_eq_ln_eta`, `stepSize32_exp_error`,
  `updateBeta32_and_stepSize32_bounds`, `stepSize32_strictMono_witness`,
  `updateBeta32_exact`, `sparseUnit32_bounds`, `sparseUnit32_approx`,
  `sparseUnit32_responsive`, `perturbationUtil32_props`, `perturbationUtil32_mono`,
  `gtEligible32_iff`, `biasTransfer32_bounds`, `selectTie32_iff`,
  `selectTie32_nonfinite_false`, `selectTie32_overflow_false`,
  `r2a2CapWireFactory_session_handshake_and_step`, and
  `r2a2CapWireFactory_twoStep_wBias_changes`; scope boundaries: `r2a2CapView`
  projects live `Config`, `ResourceEnvelope`, and `admitWord` alongside pure-rational
  formulas including strictly monotone `ratExp` for dense-`Rat` `stepSize`
  monotonicity gated by `kernelValid` enforcing `mkR2A2CapFactory` factory-to-ops
  coupling, live `factory` behavior, and universal semantic laws over all eight
  executing `Binary32` operators, while the direct `Binary32` and live-factory
  theorems prove universal `updateBeta32` and `biasTransfer32` 3-branch exact
  clamping (including overflow/NaN handling), universal `stepSize32`
  `PortableExpError.exp_error` correspondence on `[betaMin, betaMaxOf b]` with
  `1e-6` `exp(ln(eta))` cap proximity and the `-5 < -4` strict monotonicity
  witness `stepSize32_strictMono_witness`, universal `sparseUnit32` `1e-6`
  `realTanh`/`realSigmoid` product correspondence, `perturbationUtil32`
  round-to-nearest-even product correspondence and monotonicity on finite
  nonnegative non-overflowing inputs, exact 4-gate
  `gtEligible32` equivalence under its five finiteness/non-overflow hypotheses,
  overflow-safe tie-window semantics, universal non-finite reward sanitization,
  and live two-step `wBias` learning updates under unit reward (`Binary32.one`)
  rather than multi-step whole-world
  continual-learning performance). Companion verification modules
  `AcornVerif.R2A2CapWork`, `AcornVerif.R2A2CapEquiv`, `AcornVerif.R2A2CapContracts`,
  and `AcornVerif.R2A2CapOnceOnly` (pinned in `lean/AcornTools/AxiomPins/V2Primitives.lean`
  and `lean/AcornTools/AxiomPins/Kernel.lean`, and anchored in
  `lean/AcornTools/Ownership/Core.lean` and `lean/AcornTools/Ownership/Verif.lean`)
  further prove `CostedWith` per-step work bounds (`Acorn.R2A2Cap.stepCosted`,
  `Acorn.R2A2Cap.r2a2CapStepWork_unit_poly`, `Acorn.R2A2Cap.r2a2CapStepCosted_wire_linear`
  within `Acorn.R2A2Cap.r2a2CapWireStepUnitWorkBound`, and
  `AcornVerif.R2A2CapContracts.r2a2Cap_wireStepUnitWorkBound_envelope_ratio` proving
  the wire step bound stays within 14 times `Acorn.R2A2Cap.defaultUnitWork`, with
  aligning `Acorn.R2A2Cap.defaultUnitWork` deferred under rbeauchamp/acorn#19),
  `WellFormedState` preservation (`Acorn.R2A2Cap.r2a2CapWireInit_wellFormed`,
  `Acorn.R2A2Cap.r2a2CapStep_preserves_wellFormed`), `StateEquiv` bisimulation and
  tagged-envelope checkpoint resumption (`Acorn.R2A2Cap.r2a2CapStep_respects_stateEquiv`,
  `AcornVerif.R2A2CapContracts.r2a2CapState_checkpoint_roundtrip_equiv`,
  `AcornVerif.R2A2CapContracts.r2a2Cap_checkpoint_resume_trace_eq`, noting that
  `R2A2CapSnapshot.stepCount` saturates post-maturity at 400 while preserving
  `StateEquiv`), standalone executable `WorldInterface.worldInterface` and transition-observing
  `OneStream.oneStream` contract proofs (`AcornVerif.R2A2CapContracts.r2a2CapWireFactory_meets_worldInterface_for_all`,
  `AcornVerif.R2A2CapContracts.r2a2CapWireFactory_meets_oneStream_for_all`,
  `AcornVerif.R2A2CapContracts.r2a2CapOneStream_refutes_badEnvelope`,
  `AcornVerif.R2A2CapContracts.r2a2CapOneStream_refutes_resetting`,
  `AcornVerif.R2A2CapContracts.r2a2CapOneStream_refutes_learnsOnce`,
  `AcornVerif.R2A2CapContracts.r2a2CapOneStream_refutes_doubleLearning`, and
  `AcornVerif.R2A2CapContracts.r2a2CapOneStream_refutes_zeroWorkEnvelope`, with
  post-maturity snapshot-observer saturation at 400 an explicit scope boundary),
  and unconditional [obligation 7](mission-contract.md#open-obligations)
  `OnceOnlyNoReplay` / `PendingMarkovOverwrite` certification across all
  `WireInterface`, seeds, and live step counts (`AcornVerif.R2A2CapOnceOnly.r2a2CapStep_prev_eq_nextPending`,
  `AcornVerif.R2A2CapOnceOnly.r2a2Cap_pendingMarkovOverwrite`,
  `AcornVerif.R2A2CapOnceOnly.r2a2CapWireFactory_onceOnly_certified`, and parametric
  `AcornVerif.R2A2CapOnceOnly.r2a2Cap_checkpointRoundtrip_onceOnly`, scoped to
  unconditional `PendingMarkovOverwrite` plus declared single-stage accounting).
All six non-pilot contracts—Contracts 1, 2 (`bigClass10`), 3, the Mode-B postcondition (`streamPostcondition`), Frame 2, and R2-A2-Cap (`AcornVerif.Intent.Required.r2a2CapRequired`, comparing `AcornVerif.Intent.R2A2Cap.r2a2Cap` against `AcornVerif.Intent.R2A2Cap.r2a2CapBlind`)—compare against their
committed blind records in both directions in `lean/AcornVerif/Intent/Required.lean`, while the two earlier pilot records
(`AcornVerif.Intent.Required.dayRequired` and `AcornVerif.Intent.Required.hashRequired`)
use concrete-case comparisons because the pilot predated committed blind records.
Under strict execution mode (`strict := true`), keeping `AcornVerif` model records out
of executing modules and leaving `lean/AcornVerif/Intent/OwnersLog.lean` untouched,
`lean/AcornVerif/Intent/Executions.lean` binds `acorn-core` to `dayDeliverable`,
`hashDeliverable`, and `bigClass10Deliverable`,
`world-native` to `dayDeliverable` and `hashDeliverable`, and `wire-agent` to
`frame2Deliverable`, `worldInterfaceDeliverable`, `oneStreamDeliverable`,
`streamPostconditionDeliverable`, and `r2a2CapDeliverable`
(`AcornVerif.Intent.Executions.wireAgentRunsFrame2`,
`AcornVerif.Intent.Executions.wireAgentRunsWorldInterface`,
`AcornVerif.Intent.Executions.wireAgentRunsOneStream`,
`AcornVerif.Intent.Executions.wireAgentRunsStreamPostcondition`, and
`AcornVerif.Intent.Executions.wireAgentRunsR2A2Cap`), so the strict
execution check verifies compiled-IR reachability of `Acorn.Host.World.dayPhase`
from `main` in both `acorn-core` and `world-native`, of `Acorn.Host.World.step`
from `main` in `acorn-core` (`AcornVerif.Intent.Executions.acornCoreRunsBigClass10`),
of `Acorn.V2.Agent.v2WireFactory` from `main` in `wire-agent` across the four
implemented V2 deliverables, and of `Acorn.R2A2Cap.r2a2CapKernel` from
`main` in `wire-agent` for `r2a2CapDeliverable` (`--agent r2a2cap` running
`R2A2CapKernel.factory` on `r2a2CapKernel`), while the remaining selected
executables—15 of the 18 non-deferred executables in hot `./scripts/gate.sh` (the
eight non-deferred gate tools derived via `AcornModuleInventory.isToolingModule`
plus seven reviewed non-deliverable core drivers) and 19 of all 22 Lake
executables under `--all-executables` in `./scripts/verify-host-apps.sh` (all ten
gate tools plus nine reviewed non-deliverable drivers including `acorn-viewer`
and `microduck-host`)—are explicitly listed in the closed exemption allowlist of
`lean/AcornTools/Intent.lean`. That the modules and executables Lake lists are all
those of the package, and that `AcornVerif.Intent.Implementations.dayView`,
`AcornVerif.Intent.BigClassImplementation.bigClass10View`,
`AcornVerif.Intent.Implementations.frame2View`,
`AcornVerif.Intent.WorldInterfaceImplementation.worldInterfaceView`,
`AcornVerif.Intent.OneStreamImplementation.oneStreamView`,
`AcornVerif.Intent.Implementations.streamPostconditionView`,
`AcornVerif.Intent.R2A2CapImplementation.r2a2CapView`, and the
compiler faithfully reflect executing behaviour, are trusted; implementation
correspondence and compiled-IR reachability for the one awaiting deliverable
(`hashDeliverable`, #184) remain unchecked until its proof lands. Each check runs under a
`2,000,000` heartbeat budget in Lean's unit
of a thousand (ten times Lean's `200,000` per-declaration default) because
confirmation renders each record and every definition its answers' predicates
reach; the runner is `unsafe` solely so Lean executes module initializers to load
environment extensions when importing compiled modules. Alongside `intent-check`,
[CODEOWNERS](../.github/CODEOWNERS) lists `lean/AcornVerif/Intent/OwnersLog.lean`,
and `scripts/gate.sh` runs `scripts/tracked-files.sh` `check-owners-log` (60-second
deadline) resolving `OwnersLog.lean` across either
`lean/AcornVerif/Intent/OwnersLog.lean` or `acorn-contracts-verif`'s
`AcornContractsVerif/Intent/OwnersLog.lean` at both merge-base (resolved from
`ACORN_BASE_REF`, required in GitHub Actions CI, or `origin/main` / `main`
locally) and HEAD (failing closed if present at both locations, missing at both,
or accompanied by the other path on disk), comparing them in a
closed Lean grammar: HEAD may import only `AcornContractsVerif.LeanIntentBridge` without
`meta` or `import all`, declare only `AcornVerif.Intent.Decisions.ownersLog` as a
non-empty literal string list (refusing constructor-shadowing aliases), and must
preserve every merge-base statement as an exact prefix so recorded statements
cannot be edited, reordered, or deleted.

The frame check runs from `lean/AcornTools/Frame.lean`. A target's file freezes
the target's text. A pin file beside it, a regular file ending in `.frame` in
`lean/AcornVerif/Targets/` (or in `AcornContractsVerif/Targets/` inside `acorn-contracts-verif`
and `AcornVerif/Targets/` inside any other present allowlisted local verification package
under `packages/`), freezes what that text reads: it names the target, the
names a submission may change, the names kept and not followed, and, for every
other declaration of the project that the target reaches through types and
definitions, the SHA-256 digest (required to be 64 lowercase hexadecimal
characters, with empty names and duplicate pins refused) of its printed kind,
universe parameters, type and
value. The checker implements SHA-256 directly over UTF-8 bytes
(AcornFrameCheck.roundConstants, AcornFrameCheck.initialHash,
AcornFrameCheck.padded, AcornFrameCheck.compress, and AcornFrameCheck.sha256)
following NIST's
[FIPS 180-4](https://doi.org/10.6028/NIST.FIPS.180-4)
(Secure Hash Standard, August 2015, §4.1.2, §4.2.2, §5.1.1, §5.3.3, and §6.2).
Before AcornFrameCheck.run reads any pin file, AcornFrameCheck.vectorsHold
checks three published digests: the empty message (zero bytes, NIST CAVP
[SHA-256 byte-oriented test vectors](https://csrc.nist.gov/projects/cryptographic-algorithm-validation-program/secure-hashing),
SHA256ShortMsg.rsp, Len = 0), "abc", which pads to one 64-byte block, and a
56-byte message, which pads to two 64-byte blocks (both from NIST's published
[SHA-256 examples](https://csrc.nist.gov/csrc/media/projects/cryptographic-standards-and-guidelines/documents/examples/sha256.pdf),
one-block and two-block message samples); passing those three digests is a
startup self-check rather than a proof of FIPS 180-4 equivalence. The check
enumerates Git-tracked regular files under `lean/AcornVerif/Targets/` and under
each present allowlisted local verification package's targets directory
(`AcornContractsVerif/Targets/` for `acorn-contracts-verif`, verifying real
repo containment and absence of nested `.git`, and refusing an empty targets
set), checks all on-disk entries in each present targets directory
directly against the tracked set, admits only tracked regular files ending in
`.lean` and tracked regular files ending in `.frame`, and requires at least one
`.frame` file across those directories; any untracked file, non-regular entry,
subdirectory, symbolic link, or other file under any scanned targets directory
fails it and is named. The check
reads declarations
from compiled modules, never from sources, and running it builds the checking
program and no module that program reads. So before AcornFrameCheck.imported
loads any environment, for the check and for `frame-check print` alike, it
calls AcornFrameCheck.current (delegating to `AcornArtifacts.admitClosure` in
shared `lean/AcornTools/Artifacts.lean`, which also backs
`lean/AcornTools/Boundary/Audit.lean`, `lean/AcornTools/OwnershipAudit.lean`,
`lean/AcornTools/CollisionAudit.lean`, `lean/AcornTools/UnusedImports.lean`,
`lean/AcornTools/ArtifactCache.lean`,
`lean/AcornTools/Native/Audit.lean` — whose shared admitted IR environment
feeds `lean/AcornTools/Native/IRCheck.lean`, `lean/AcornTools/Native/Resources.lean`,
and `lean/AcornTools/Native/RuntimeResources.lean` —
`lean/AcornTools/Intent.lean`, and `lean/AcornTools/Theorems.lean`)
and consumes the admission that call returns.
AcornFrameCheck.current first admits the Lean sysroot by resolving the expected
prefix directly from the Git-tracked regular file `lean/lean-toolchain` through
Elan independently of ambient toolchain selection (refusing a mismatched
prefix from `$LEAN_SYSROOT` or the ambient Lean command,
and verifying non-symlink `lib/lean` directories; AcornFrameCheck.run initializes
Lean's search path from that admitted prefix), verifies tracked regular-file
admission for `lean/Bootstrap.lean`, `lean/lakefile.lean`, and `lean/lake-manifest.json`,
admits non-symlink directories across `lean/.lake` and `lean/.lake/packages`
and each locked dependency (rejecting ambient package-override manifests in
`lean/` and in local workspace packages; for `"git"` checkouts, whenever `.git`
metadata is present running Git with replacement
objects disabled via `--no-replace-objects` to verify that the checkout is a
Git repository root at the literal locked commit revision with clean index,
clean index flags, no untracked non-ignored files, no working-tree divergence
from that literal commit apart from exact-blob materialization of non-Lean,
non-config, non-manifest tracked symlinks, and stage-0 tracked regular-file
membership for its configuration and manifest files; and for allowlisted local
workspace `"path"` packages under `packages/` — `acorn-contracts-exec`,
`acorn-contracts-verif`, `acorn-worlds`, `acorn-primitives`, and `acorn-agent-v2` — verifying
real repo-root containment, `lakefile.toml`, `lake-manifest.json`, `copy != true`,
absence of nested `.git`, mandatory stage-0 tracked regular-file inventory,
mandatory Lean 4 `module` headers, and tracked-source backing for every built
`.olean` in `AcornArtifacts.admitBuildClosure`), and resolves the named
root module either as a tracked Lean source of this package in
AcornModuleInventory.allTrackedModules or as a tracked source inside a manifest-locked
dependency (a Git checkout in `lean/.lake/packages` or an allowlisted local
workspace package under `packages/`). It then asks Lake, through the
bootstrap and building nothing, for the root module's source file, compiled
file, module header, and transitive workspace imports. For the root module and
every transitive root-package import in that closure, it requires membership in
AcornModuleInventory.allTrackedModules, currency reported by Lake against the present
sources, and lexical containment under the root directory with no parent
traversal or symbolic links along the candidate path itself: Lake's source
answer must walk directly to the exact case-sensitive inventoried `.lean` file,
and both Lake's compiled answer and Lean's resolved `.olean` must walk directly
to the exact case-sensitive path under `.lake/build/lib/lean` with equal
canonical real paths. For every non-root workspace module in Lake's transitive
imports, it requires absence of any shadowing entry in `.lake/build/lib/lean`,
lexical non-symlink regular-file containment of Lake's source answer inside a
locked dependency checkout under `lean/.lake/packages` or an allowlisted local
workspace package under `packages/` with exact module
`.lean` suffix (and stage-0 tracked regular-file membership whenever `.git`
metadata is present or the dependency is a local workspace package), and lexical non-symlink regular-file containment of both
Lake's compiled answer and Lean's resolved `.olean` under that dependency's
`.lake/build/lib/lean` with equal canonical real paths. Whenever a workspace
module's header declares the Lean module system, it additionally queries Lake's
`.olean.server`, `.olean.private`, `.ir.sig`, and `.ir` outputs from one closed
companion inventory, preserving each companion kind through verification, and
requires all four Lake answers and the sibling files beside Lean's resolved
`.olean` to satisfy the same lexical non-symlink regular-file containment and
canonical real-path equality. AcornFrameCheck.current also admits core modules
with the Init, Std, Lean, and Lake prefixes directly under the admitted
sysroot library directory (verifying absence of root-library shadows for those
prefixes, non-symlink directories, exact on-disk casing, and non-symlink
regular `.olean` and companion files, with no collision against workspace
modules). AcornFrameCheck.imported builds a per-import artifact map strictly
from that admission's workspace and core artifacts (with no cross-pin
environment or verification cache) and supplies it to importModules while
temporarily emptying Lean's search path, so importModules cannot fall back to
filesystem lookup or deserialize any unadmitted `.olean` or companion artifact,
binding non-module dependencies to their admitted `.olean` plus verified
`.ir.sig`/`.ir` companions when present (refusing partial IR pairs or unexpected
`.olean.server`/`.olean.private` companions) and
module-system modules to their admitted `.olean` and four companion artifacts.
After restoring the search path and before any frame walk reads declarations
from the constructed environment, `AcornArtifacts.verifyLoadedEnvAll` performs a separate
post-import check of every entry in the loaded module header against its
metadata and Lean's search-path resolution: loaded workspace modules must match
the current closure's verified map, module-system flag, lexically contained
regular `.olean` (plus the four companion artifacts when the module system is
enabled), and Lake's `.ilean`, `.c`, conditional `.bc`, and native object
outputs when present or required, and every remaining loaded module must carry a core toolchain prefix
(Init, Std, Lean, or Lake) outside AcornModuleInventory.allTrackedModules matching its
pre-admitted core entry, module-system flag, and lexically contained
non-symlink regular `.olean` (plus its four companions when the module system
is enabled) under the admitted sysroot library directory. It fails, naming the
module, when any tree source is absent or differs in letter case, when the root
module belongs to neither this package nor its manifest-locked dependencies,
when Lake does not report the module and its
workspace import closure current, when any source, compiled `.olean`, or
companion artifact resolves elsewhere, uses a symbolic link along its path, or
diverges from a Git-tracked locked dependency checkout, or when an unverified
or shadowed module enters the loaded environment. A module outside both this
package's tracked sources and its manifest-locked dependencies is refused as a root target, and any tracked entry below the package directory that is neither a
regular file nor below regular directories fails the inventory and the check
with it. So a compiled file left behind by an earlier build or shadowed on
Lean's search path is neither deserialized by the frame import nor read in place
of the tree's sources, as far as Lake's record of what is current is right: that
record, and that nothing but Lake has altered the compiled files without
invalidating Lake's traces, remain trusted, together with toolchain binaries
(including Elan), dependency checkouts lacking `.git` metadata, Git's
working-tree comparison as configured (its filters and stat cache), the module
search path of the Lake query launched through the bootstrap, and the stability
of the file system while the check runs, which the
[compiler and execution boundary](#compiler-and-execution-boundary) lists among
the trusted boundaries. The check then computes
that list from the compiled module (AcornFrameCheck.frame generalizes
ownership beyond hardcoded Acorn prefixes via AcornFrameCheck.isOwnedPackage,
covering the root package, the target's home package, and any locked
non-infrastructure package outside `AcornArtifacts.proofOnlyPackages`, excluding
toolchain prefixes Init, Std, Lean, and Lake) and fails when the pin list or
computed frame is empty (AcornFrameCheck.verify, AcornFrameCheck.computed)
or when a pinned declaration is no longer reached, has another digest, or a reached
declaration is not pinned, naming each. With no pin file it refuses the checkout
and exits non-zero, so deleting every pin file cannot pass vacuously. The digest
detects a change; it is no evidence of what a
declaration means. Infrastructure dependencies' declarations are not pinned here: Lake's
manifest pins their commits.

The pipeline stores the provisioned dependency checkouts, their build outputs
and the pinned `no-comments` binary once for each default-branch commit a run
starts from, and gives a run a private copy only while the run's toolchain,
lock and `no-comments` pin files equal that commit's; Lake rebuilds whatever
its traces do not show current. Acorn's own outputs are never carried from one
run to another.

GitHub runs the gate through the
[verification workflow](../.github/workflows/verify.yml): when a pull request is
opened or reopened and at every push to its branch, whether that branch is in
the repository or in a fork, on the pull request's head commit, within the
limits given below. In plain terms, think of the cloud gate like a relay race
across three stages: one runner builds the code and runs the fast core audits,
nine runners check the proofs, intent records, and zero-comment rules in
parallel, and a final referee verifies every receipt and checks the stopwatch.
Acorn's own 6-minute (`360`-second) hard deadline inside `scripts/verify.sh`
stays completely untouched so code and proofs never quietly slow down, while the
outer gate's 6-minute warm budget measures Acorn's actual build and check
compute rather than failing a clean pull request because a cloud VM took extra
minutes unzipping toolchains before Acorn started—yet every setup and
provisioning duration stays printed in the run summary so cloud runner
regressions remain easy to spot. Nothing else starts the workflow, and it
cannot be started by hand. A run started by hand on main would be in main's own
context, where what a run stores is restored by later runs on main, and
GitHub's code scanning reports a workflow that can run there and executes the
script of a commit taken from a pull request as a route to poisoning what
main's runs restore (CodeQL's query `actions/cache-poisoning/poisonable-step`).
With no such trigger, no run of the workflow is in that context. A pull
request's workflow is run again from the pull request, on the same commit
(GitHub's documentation, Re-running workflows and jobs). The workflow runs
three phases across free 4-vCPU `ubuntu-24.04` runners, with Phase 3 exposing
the required status check context named gate:

1. **Phase 1 (build job):** takes the head commit from the event, records its
   UTC start epoch and workflow run attempt number, fails before any check when
   the event names none, checks
   out full history (so `origin` holds the pull request base branch, verified
   with `git merge-base`), and never falls back to the merge of the head with
   its base. From that checkout it admits `lean/lean-toolchain`,
   `scripts/ci-packages.sh`, `lean/ci-packages.pin`, `lean/no-comments.pin`,
   `scripts/shellcheck.sh`, `scripts/shellcheck.pin`, and `lakefile.toml`,
   `lake-manifest.json`, and `lean-toolchain` for each present allowlisted
   local package under `packages/`, admits `lean/.lake` containment, and
   overlaps pinned elan installation plus `elan toolchain install` (bounded by
   a 90-second per-attempt stall timeout with partial-state cleanup on retry),
   `./scripts/ci-packages.sh restore-ci-deps --role build` (materializing
   locked Git checkouts in `lean/.lake/packages` and anonymously restoring
   immutable `Linux-x86_64` GHCR artifacts: `acorn-mathlib-cone` keyed on the
   Mathlib-cone subset of `lean/lake-manifest.json` so tool-only bumps to Regula
   or lean-intent never bust the Mathlib cone—using the fast pinned-digest path
   when the toolchain, manifest, and Mathlib import-cone hashes all match
   `lean/ci-packages.pin`, and when the toolchain and manifest hashes match while
   only the Mathlib import-cone hash advances, resolving the computed
   `cone-<sha256>` tag and verifying its Sigstore SLSA Provenance v1 attestation
   via `gh attestation verify` against `.github/workflows/publish-ci-packages.yml`
   on `refs/heads/main` with `--deny-self-hosted-runners` and immutable Fulcio
   OIDC repository/owner ID checks via GHCR OCI referrer bundles without
   requiring a GitHub API token (falling back to the GitHub Attestations API
   when authenticated), followed on both paths by OCI manifest, blob
   size/SHA-256, single-pass tar-safety, regular-file, and `LICENSE`
   verification before recording an untracked verified cone-key stamp inside
   `lean/.lake/packages`—plus `regula-build` and `lean-intent-build` after
   manifest-revision, OCI manifest, OCI config blob, layer size/SHA-256,
   single-pass tar-safety, regular-file, and per-file SHA-256 verification),
   read-only restoration of Sigstore-attested `acorn-main-base` build artifacts
   for the merge-base commit via `./scripts/ci-packages.sh restore-main-base`
   under a 300-second hard limit (verified with `gh attestation verify` against
   SLSA Provenance v1 signed by `.github/workflows/publish-ci-packages.yml` on
   `refs/heads/main`, strictly excluding the pull request's reverse-import
   dirty cone and `NativeApp.Build`'s reverse-import closure and stripping
   native provenance files, or skipping on `DIRTY=ALL`; when an existing
   allowlisted local package's `lakefile.toml` under `packages/` changes only
   literal module entries in its `[[lean_lib]]` globs list while every other
   field parses identically under a strict closed-subset TOML check, only the
   added or removed glob modules and their reverse-import closure enter the
   dirty cone and that package's cached `lakefile.olean`, trace, and lock files
   are cleared so Lake re-evaluates the manifest, whereas any non-globs edit,
   new or removed package manifest, shadowing `lakefile.lean`, symlink,
   non-literal or wildcard glob, or parse anomaly fails closed to
   `DIRTY=ALL`), `./scripts/ci-packages.sh provision-no-comments`, and
   `./scripts/shellcheck.sh provision` across disjoint workspace paths. It then
   runs `./scripts/gate.sh provision` to verify or build any remaining pinned
   dependencies (using a cone-aware check of the five tool targets including
   `regula/verify_shards` when `Mathlib.olean` is present as a regular file,
   the toolchain and manifest hashes match `lean/ci-packages.pin`, and either
   the Mathlib import-cone hash matches `lean/ci-packages.pin` or the untracked
   regular cone-key stamp inside `lean/.lake/packages` matches the current
   `mathlib-cone-key` so unimported Mathlib modules are not fetched, and
   confirming the SHA-256-verified `no-comments` and ShellCheck `0.11.0`
   binaries in `lean/.lake/packages`).
   On warm builds with at most 60 excluded modules in the restored
   `acorn-main-base` exclusion set—dirty cone plus `NativeApp.Build` provenance
   closure (threshold read from the single source of truth
   `./scripts/ci-packages.sh warm-single-stage-max-excluded`), it runs the
   complete `./scripts/verify.sh`
   directly within one unloosened 360-second process-group SIGKILL deadline (a
   strict superset of `./scripts/verify.sh build-executing` plus every compiled
   audit); on cold builds, `DIRTY=ALL`, or larger dirty cones it runs both
   stages of `./scripts/verify.sh` (each keeping its unloosened 360-second
   process-group SIGKILL deadline). Immediately after verification (including as
   a post-mortem table if a stage fails or hits its 360-second deadline), Phase 1
   parses Lake's per-module build durations from the captured Stage-1 (when run)
   and Stage-2 logs, writes the slowest built Stage-2 (top 15) and Stage-1 (top
   10, when run) modules to `$GITHUB_STEP_SUMMARY`, and enforces a fail-closed
   single-module elaboration budget on hosted 4-vCPU runners before packing
   artifacts or fanning out Phase 2: any built module exceeding 20 seconds emits
   a `::warning::` annotation, any PR-touched or PR-added workspace Lean module
   (`merge-base..HEAD`) taking at least 30 seconds fails with `::error::` (strict
   `< 30` seconds ceiling, fail-closed under Lake's whole-second floor truncation
   above 10 seconds), and any built module (touched, downstream, or cold) taking
   at least 45 seconds fails with `::error::` (strict `< 45` seconds universal
   ceiling, preserving headroom above untouched heavy modules across Azure and
   AWS runner variance while blocking indirect regressions). On a passing build,
   missing or symlinked logs, empty or NUL-containing or non-UTF-8 logs, an
   unresolvable merge-base, an unrecognized Lake module duration format, or zero
   parsed built module timings all fail closed. It then runs
   `./scripts/ci-packages.sh pack-phase1-build`,
   `./scripts/ci-packages.sh pack-phase1-tools`, and
   `./scripts/ci-packages.sh pack-phase1-dep-libs` concurrently, and uploads
   the run-scoped `acorn-phase1-build` zstd archive (compiled library and IR
   outputs under `lean/.lake` and present `packages/*/.lake/build/{lib/lean,ir}`,
   Phase 1 native provenance outputs, and `checkpoint-sync` under `lean/.lake`),
   `acorn-phase1-tools` zstd archive (`intent-check` and `frame-check` binaries
   under `lean/.lake`), and `acorn-phase1-dep-libs` zstd archive (compiled
   `lib/lean` and `ir` outputs of Regula and `lean-intent` under
   `lean/.lake/packages`, excluding `bin/`) along with their exact SHA-256
   digests and verified commit SHA in job outputs.
2. **Phase 2 (the checks job, `regula-shard` 4-way matrix, and
   `no-comments-shard` 4-way matrix, 9 concurrent jobs):** each job verifies
   that the event head commit matches Phase 1's output commit SHA, admits
   `lean/.lake` containment, and overlaps pinned elan installation plus
   bounded-timeout `elan toolchain install`, role-scoped dependency restoration
   (`restore-ci-deps --role checks`, `--role regula`, or `--role no-comments`,
   with cold fallback), and SHA-256-verified `acorn-phase1-build` unpacking
   through `./scripts/ci-packages.sh unpack-phase1-build` (plus
   `unpack-phase1-tools` in the checks job, or `provision-no-comments` in
   `no-comments-shard`) across disjoint workspace paths. In the checks job and
   `no-comments-shard` (which need `Regula` and `LeanIntent` `.olean`/`.ir`
   libraries for Lean/Lake loading and `Bootstrap.lean` checks but never
   execute `regula/lint` or `regula/verify_shards`), `restore-ci-deps` pulls
   only `acorn-mathlib-cone` from GHCR and skips `regula-build` and
   `lean-intent-build`; after materialization completes, each job installs
   Phase 1's SHA-256-verified `acorn-phase1-dep-libs` via
   `unpack-phase1-dep-libs` (preserving the exact cold fallback whenever any
   dependency misses). Each `regula-shard` job continues restoring all three
   GHCR packages (pinned or Sigstore-attested `acorn-mathlib-cone`, plus pinned
   `regula-build` and `lean-intent-build`) directly from GHCR with full OCI
   manifest and per-file SHA-256 verification. The checks job warms `.lake/lakefile.olean` once via
   `./scripts/lean.sh env true` and then runs `intent-check` (180 seconds, via
   `./scripts/lean.sh env .lake/build/bin/intent-check` with clean-head
   admission), `frame-check` (120 seconds, via
   `./scripts/lean.sh env .lake/build/bin/frame-check` with clean-head
   admission), and `check-owners-log` against `refs/remotes/origin/` plus the
   base branch (60 seconds) concurrently with isolated temporary directories,
   exporting both its provisioning duration and its compute duration. Each
   `regula-shard` job (`0/4` through `3/4`) runs `./scripts/regula.sh` under a
   600-second hard deadline with `REGULA_SHARD=s/4` and
   `REGULA_RECEIPT_OUT=PATH` (with shard `0/4` also auditing any present local
   workspace packages under `packages/` before `lean/`, as
   [Regula audit](#regula-audit) describes), checks Regula v0.17.4's exact
   shard pass line (incomplete without verify_shards), writes commit/run
   binding and timing metadata via `write-regula-shard-meta`, and uploads its
   shard receipt artifact (with shard `0/4` also recording and uploading the
   `regula-local-packages` receipt `regula-local-packages.json` via
   `write-local-regula-receipt`). Each `no-comments-shard` job (`0/4` through
   `3/4`) runs `admit-no-comments` (60 seconds), re-verifies the provisioned
   `no-comments` v0.5.0 binary's SHA-256 offline, runs
   `no-comments check --shard s/4 --jobs 4` against `refs/remotes/origin/` plus
   the base branch (300 seconds), validates the distinct `ok: shard s/4: ...`
   stdout line and zero-comment invariant via `write-no-comments-receipt`
   (including provisioning and compute durations), and uploads its shard receipt
   artifact.
3. **Phase 3 (gate job, required status check context):** runs with `if: always()`
   and fails closed unless Phase 1, the Phase 2 checks job, all 4
   `regula-shard` jobs, and all 4 `no-comments-shard` jobs succeeded on the
   exact head commit. It downloads all 4 Regula receipts, the
   `regula-local-packages` receipt, and all 4 `no-comments` receipts, restores
   the standalone `regula/verify_shards` binary from pinned `regula-build` via
   `./scripts/ci-packages.sh restore-verify-shards` (falling back to a cold
   build of `regula/verify_shards` from the locked revision on any miss, with
   bounded 90-second per-attempt elan stall timeouts), runs
   `./scripts/ci-packages.sh verify-regula-shards` (invoking Regula v0.17.4's
   verify_shards over all 4 receipts under standard-logical, confirming the
   exact `regula: sharded proof verdict: pass (4/4 shards, ...)` line and
   commit/run binding), runs `./scripts/ci-packages.sh verify-local-regula-receipt`
   fail-closed against HEAD's `packages/` inventory (confirming exact commit,
   run, Lean-version, and verdict-line bindings for every present local
   package), runs `./scripts/ci-packages.sh verify-no-comments-shards`
   (checking 4/4 shard completeness, exact modular partition sum equal to the
   total checked file count, identical merge-base/commit/run/version bindings,
   and 0 comments), cross-checks Phase 1's single-module elaboration budget
   verdict fail-closed, enforces the fail-closed Acorn compute bloat budget ceiling
   and partial-rerun attempt guard, and writes the complete provisioning,
   compute, and wall timing table to `$GITHUB_STEP_SUMMARY`.

A failing check, missing shard, single-module elaboration budget failure, or
Acorn compute bloat budget failure fails the
gate job, and the gate job's result is shown on the pull request. The workflow
runs for a pull request to any base
branch, so that one later retargeted to main keeps the run made on its head,
and nothing runs after a merge. Because `no-comments` compares against
`refs/remotes/origin/` and the pull request's base branch when the workflow
runs, retargeting from a base with a looser ratchet when the head already
contains main relies on the owner re-running `./scripts/gate.sh` against main
before merge.

The arrangement on GitHub differs from the pipeline's local `./scripts/gate.sh`
run as follows. Local `./scripts/gate.sh` (which scrubs REGULA_SHARD and
REGULA_RECEIPT_OUT at startup) always runs both verification stages, the
complete single-process unsharded Regula proof verdict, `intent-check`,
`frame-check`, `check-owners-log`, and unsharded `no-comments check` in one
checkout, whereas GitHub runs single-stage `./scripts/verify.sh` on warm small
dirty cones, runs `intent-check`, `frame-check`, and `check-owners-log` in the
parallel Phase 2 checks job, distributes Regula and `no-comments` across Phase 2
shards, and aggregates all Phase 2 results fail-closed in Phase 3 (adding
Regula's documented Assumption.shardTransport on the run-scoped workflow
artifact transport between Phase 2 and Phase 3). Every job that needs Lean downloads
elan's pinned release (with bounded retry on transient HTTP failures and a
90-second per-attempt stall timeout on `elan toolchain install` with
partial-state cleanup before retry) and installs it only after its archive's
SHA-256 matches. Nothing is stored between pull-request runs and no GitHub
Actions cache is read or written: `acorn-mathlib-cone` and `acorn-main-base`
are published write-once strictly from protected main by
[the CI package publisher](../.github/workflows/publish-ci-packages.yml)
(which, when `acorn-mathlib-cone` is unchanged, restores `HEAD^1`'s
Sigstore-attested `acorn-main-base` via
`./scripts/ci-packages.sh restore-main-base` under a 300-second hard limit with
fail-closed non-zero exit—excluding the commit's dirty cone and
`NativeApp.Build`'s reverse-import closure—before running both unloosened
`verify.sh` stages, falling back to a full cold build when `acorn-mathlib-cone`
changed, no verified parent base is available, or the diff is `DIRTY=ALL`, and
recording warm or cold status in `$GITHUB_STEP_SUMMARY`), while
`regula-build` and `lean-intent-build` are pinned by immutable OCI manifest
SHA-256 in owner-protected `lean/ci-packages.pin`, so no pull request can
write, overwrite, or poison any restored package. Zero soundness trust is placed
in restored `.olean` artifacts: Lake validates input traces against the
checked-out sources and toolchain, Phase 1 runs every source, boundary, native,
ownership, and corpus check unchanged on the exact head commit, Phase 2 runs
`intent-check`, `frame-check`, and `check-owners-log` in the checks job
alongside every `no-comments` shard and replays every claimed declaration from
scratch in Lean's kernel into an empty environment across the 4/4 Regula shards,
and Phase 3 verifies complete 4/4 Regula receipt coverage (via verify_shards)
and 4/4 `no-comments` coverage before passing the gate. Each of verification's
stages keeps its untouched 360-second process-group SIGKILL deadline, every
per-check timeout matches `scripts/gate.sh` (`no-comments` admission 60 seconds,
Regula shard 600 seconds, lean-intent 180 seconds, frame check 120 seconds,
owners' log check 60 seconds, `no-comments` shard 300 seconds), and each job
carries an explicit `timeout-minutes` ceiling (20 minutes for Phase 1, 10
minutes for each Phase 2 job, and 5 minutes for Phase 3). Phase 1 records its UTC start epoch, completion epoch, attempt number,
Mathlib-cone restoration status, warm-cache classification (true whenever
`acorn-main-base` restores with `DIRTY != ALL`, decoupled from whether
`acorn-mathlib-cone` hit so stale pin drift cannot silently disarm the warm
compute ceiling, and false on any cold, lockfile, or `DIRTY=ALL` build), its
excluded-module count (validated fail-closed on warm builds), and the shared
single-stage threshold read from
`./scripts/ci-packages.sh warm-single-stage-max-excluded`. Whenever a pull request misses
`acorn-mathlib-cone` even though its Mathlib cone key matches the pull request
base branch, Phase 1 emits an explicit `::warning::` annotation flagging a
stale `lean/ci-packages.pin`, alongside GitHub Actions `::warning::` budget
annotations when provisioning exceeds 8 minutes or verification stages 1 and 2 combined exceed 6 minutes, and per-module `::warning::`
annotations when any built module exceeds 20 seconds—alongside Phase 1's
fail-closed single-module elaboration budget (`< 30` seconds for PR-touched or
PR-added workspace Lean modules in `merge-base..HEAD` and `< 45` seconds
universally across all built Stage-1 and Stage-2 modules, with slowest-module
tables written to `$GITHUB_STEP_SUMMARY` so heavy modules cannot slip past warm
pull-request builds into nightly cold verification). On every
run, the Phase 3 gate job prints a consolidated timing line, writes a 3-phase
compute and provisioning/setup timing table to `$GITHUB_STEP_SUMMARY` when set
to a non-symlink regular file path (failing a passing gate if writing that
summary fails), enforces a fail-closed PR-blocking Acorn compute bloat budget
(`<= 360` seconds / 6 minutes for warm single-stage runs with at most 60
excluded modules, `<= 540` seconds / 9 minutes for warm two-stage runs
exceeding 60 excluded modules—cross-checking the shared threshold from
`./scripts/ci-packages.sh warm-single-stage-max-excluded` across Phase 1 and
Phase 3—and `<= 900` seconds / 15 minutes for cold or `DIRTY=ALL` runs, summed
over Phase 1 `verify.sh` stages 1+2, Phase 2
`max(checks, regula-4/4, no-comments-4/4)` compute, and Phase 3 shard
aggregation—excluding pure GitHub runner-setup/unzip provisioning time while
keeping every 360-second per-stage `scripts/verify.sh` SIGKILL cap untouched
and failing closed on any breach, missing or inconsistent compute timing,
invalid warm-cache classification, missing or non-numeric warm excluded-module
count, missing or mismatched single-stage threshold, or invalid attempt
metadata), guards partial rerun
attempts (`build.run_attempt < github.run_attempt`, such as GitHub's "Re-run
failed jobs") so workflow wall time is never computed from an earlier attempt's
Phase 1 timestamp (while keeping the Acorn compute cap fully enforced), emits
an `::error::` annotation on a bloat-budget ceiling breach (or a budget-check
failure when all checks passed), emits a `::warning::` budget annotation when a
within-budget run's Acorn critical-path compute exceeds 3 minutes, and emits a
non-failing `::warning::` runner-setup annotation when a same-attempt warm run's
total wall clock exceeds its active warm compute ceiling (6 minutes
single-stage or 9 minutes two-stage) due to provisioning/setup delays while
Acorn compute stays within budget. Warnings surface creeping duration and runner-setup
regressions without loosening any check; breaching the Acorn compute ceiling or
hitting a per-check, step, or job hard limit fails the check or job. This
three-phase, read-only GHCR-restored shape with automatic cold fallback
preserves full write isolation and identical check semantics on free 4-vCPU
`ubuntu-24.04` runners.

A pull request's run is started by GitHub's ordinary event for pull requests,
never the privileged one that runs with the base repository's rights, so the run
for a fork's pull request receives none of the repository's secrets and a token
that cannot write to the repository. The workflow names no secret, sets
top-level `permissions: {}`, asks for read access to contents only in Phase 1
(`build`, `contents: read`) and strictly read-only `contents: read` and
`actions: read` access (compatible with fork pull requests) in the four
artifact-consuming jobs (checks, `regula-shard`, `no-comments-shard`, and gate),
keeps no credentials in its checkout, pins every action it uses
(`actions/checkout` and `actions/upload-artifact`) by immutable 40-hex commit
revision, and downloads run-scoped artifacts through
`./scripts/ci-packages.sh download-run-artifact` under bounded per-attempt GNU
`timeout --kill-after=10s` limits (60 seconds for Phase-1 archives and 30
seconds for shard receipts) with up to three clean-directory attempts (wiping
partial state before retrying and atomically renaming on success), token-free
signed blob transfers, latest-attempt selection, strict *workflow_run.id*
binding, SHA-256 zip digest verification, and non-symlink regular-file
extraction. No setting cancels or
skips a run because a newer
head arrived: each head's run finishes, and its result stays on that commit.

That event has five limits, which Acorn accepts: GitHub's other event for pull
requests, which does start a run for a conflicting head, runs in the base
repository's own context, where a fork's code can reach its secrets and a token
that writes (GitHub's documentation, Events that trigger workflows). That
a fork's run holds no secret is the owner's requirement; naming the limits as
accepted was decided on the owner's behalf by the agent supervising Acorn's
research. Each limit is given below with what the pull request then shows for
its head. What the absence of a run and each ending of a run say about the
checks is stated after the fifth limit.

First, an event on a head that conflicts with its base starts no run. GitHub
starts no workflow for activity on a pull request that has a merge conflict
(GitHub's documentation, Events that trigger workflows, in the notes on the
event for pull requests). No run starts either when the conflict clears without
a push, as when main changes; a push or a reopening then starts one. A run that
an earlier event started on the same commit stays on that commit, as when a pull
request passed, was closed and is reopened after its base came to conflict with
it.

Second, a fork's run can wait for a maintainer. Under the repository's setting,
read on 2026-11-20, GitHub holds the workflows of a first-time contributor's
fork until someone with write access approves them, and marks a run left
unapproved for 30 days as failed (GitHub's documentation, Approving workflow
runs from forks). Until then the pull request shows the workflow as awaiting
approval, with no result. The approval lets the workflow start and nothing more: it
is no review of the change and no result of a check. GitHub holds in the same
way the run of a pull request that a workflow opens or updates with its own
token (the same notes); no workflow of Acorn does that.

Third, a pull request that edits the workflow or the gate scripts is checked by
its own edit. GitHub uses the version of a workflow in the commit of the event
that starts it (GitHub's documentation, Workflows), which for a pull request is
its merge with its base, and the workflow runs the scripts of the head. Such a pull
request can show the gate job as passed while it runs fewer checks than the gate on
main has. A reader sees that only in the pull request's changed files, under
the paths that [CODEOWNERS](../.github/CODEOWNERS) gives to the owner; nothing
in the run refuses the edit.

Fourth, a head whose event came before this workflow ran on pull requests, or whose
merge with the base it then had did not hold this workflow, has no run, since
GitHub repeats no event. A pull request open at that time shows no run of this
workflow until its next push or reopening, and then runs like any other, by its own
head's scripts.

Fifth, a head whose commit message carries one of GitHub's skip instructions gets
no run (GitHub's documentation, Skipping workflow runs). The pull request shows
no run of this workflow for that head until a commit without the instruction is
pushed.

Neither the absence of a run nor a failed run is by itself the result of a
check. Each attempt of a run is read by its own logs, and a head with no run at
all has no verdict of any check.

The path-filtered [host-apps workflow](../.github/workflows/verify-host-apps.yml)
runs on pull requests whose changed paths match its host-app, local-package
(`packages/acorn-contracts-exec/**`, `packages/acorn-contracts-verif/**`,
`packages/acorn-worlds/**`, `packages/acorn-primitives/**`, and `packages/acorn-agent-v2/**`), tooling, or
CI-package filters (including `lean/ci-packages.pin` and
`scripts/ci-packages.sh`) on `ubuntu-24.04` with read access to contents only,
no secrets, no Actions cache, pinned actions/checkout with credentials disabled,
and a 35-minute job ceiling. It checks out the exact head commit with full
history, admits the runner image's system packages (including jq and zstd),
provisions the SHA-256-pinned elan release, and then runs overlapped
read-only provisioning and artifact restoration (admitting the
pin and provisioning scripts, present local package configs under `packages/`,
and `lean/.lake` containment, overlapping
`elan toolchain install` (with a 90-second per-attempt stall timeout and
partial-state cleanup on retry), `./scripts/ci-packages.sh restore-ci-deps --role build` with cold
fallback, `./scripts/ci-packages.sh restore-main-base` under a 300-second hard
limit, `./scripts/ci-packages.sh provision-no-comments`, and
`./scripts/shellcheck.sh provision`, then running `./scripts/gate.sh provision`
within a 12-minute step ceiling) before running `./scripts/verify-host-apps.sh`
within a 22-minute step ceiling.

Warm pull-request CI and incremental package publishing intentionally reuse
`acorn-main-base` so everyday changes verify rapidly, which can hide gradual
cold-build growth until a `DIRTY=ALL` pull request hits the 360-second ceiling.
To surface cold-build drift proactively without slowing regular pull requests or
weakening any timeout, [the cold verification workflow](../.github/workflows/cold-verify.yml)
runs on a nightly schedule (09:00 UTC) and on manual dispatch, failing closed
unless the repository is `rbeauchamp/acorn` and the ref is `refs/heads/main`. It
keeps top-level `permissions: {}` and job-level read-only `contents: read`, uses
zero secrets, zero GitHub Actions caches, and zero GHCR writes, and pins
actions/checkout by the same 40-hex commit SHA as `.github/workflows/verify.yml`
with `persist-credentials: false`. During provisioning it restores pinned
external dependencies (`acorn-mathlib-cone`, `regula-build`, and
`lean-intent-build` via `./scripts/ci-packages.sh restore-ci-deps --role build`)
only—never calling `restore-main-base`—runs `./scripts/gate.sh provision`, and
fails closed unless zero pre-existing Acorn `.olean` files exist under
lean/.lake/build and packages/\*/.lake/build (`main_base_hit=0`). It then
runs both unloosened 360-second `./scripts/verify.sh` stages (`build-executing`
and full `./scripts/verify.sh`), writes `s1`, `s2`, `compute`, Stage-2
headroom, and the slowest Stage-2 modules to `$GITHUB_STEP_SUMMARY`, emits a
`::warning::` annotation whenever cold Stage-2 exceeds 85% (305 seconds) of the
360-second ceiling, and fails hard if either stage fails or exceeds 360 seconds.

In a local `./scripts/gate.sh` run (including the no-mistakes pipeline's Test
step), what the run says about the checks is read in the `gate:` lines that the
head's own script prints. Each of these lines ends with the time of day and the
seconds since the script started.
The script of this revision prints `gate: verification, stage one` before its
first check and then reports each check's exit status on its own line:
`gate: verification exited 0; Regula audit beside lean-intent, frame, owners' log and no-comments checks`
(or `gate: verification exited 0; Regula audit beside lean-intent, frame and owners' log checks`
when `no-comments` fails pre-execution integrity or admission checks, or
`gate: verification exited N; Regula audit` when verification exited
non-zero) for verification's two stages together,
`gate: Regula audit exited N; lean-intent checks`,
`gate: lean-intent checks exited N; frame check`,
`gate: frame check exited N; owners' log check`,
`gate: owners' log check exited N; no-comments check` and
`gate: no-comments check exited N` (or
`gate: no-comments check refused (integrity check failed)` when the cached
binary fails cache-containment or offline SHA-256 verification before starting,
`gate: no-comments check refused (admission check failed, exit N)` when
`admit-no-comments` fails before starting the binary, or
`gate: no-comments check refused (verification failed)` when either stage of
ordinary verification failed); if the background supervisor exits without
producing an observed integer status for a check, the script reports
`status unavailable (background supervisor exited N)` for that check rather
than synthesizing an exit status, and fails the gate. A check terminated by its
hard process-group SIGKILL deadline or by an external SIGKILL reports exit
status `137`. When verification passed, the
verification-exited line prints before the overlapped post-verification checks
start, while the Regula, lean-intent, frame, owners' log and `no-comments` status lines wait
until both the Regula audit and the background subshell finish. Before the final
exit check it prints `gate: phase timings (s): ...` with each phase's measured
duration, and it prints `gate: every merge check passed` last, and only when
every status is 0. A head that holds another revision of the script runs that revision's
checks and prints that revision's lines, which the head's own `scripts/gate.sh`
gives: a revision from before the `no-comments` check, owners' log check or frame check prints no
line for it. For a local `./scripts/gate.sh` attempt, a check's only evidence
that it ran and passed or failed is its `gate:` status line (a check with no
status line, including a `no-comments` refusal line or `status unavailable`, has
no verdict and still fails the gate), and the only evidence that every check of
the head's script passed is `gate: every merge check passed`.

In a GitHub Verify three-phase workflow run of this revision, each check's
result is read from its owning phase's job log: Phase 1 (the build job) runs
`./scripts/verify.sh` in "Run verification stages 1 and 2 (360s hard deadline each)"
(complete single-stage on warm builds with at most 60 excluded modules, or both
stages otherwise), parses Lake per-module build durations and enforces the
single-module elaboration budget in "Check single-module elaboration budgets and
publish timing summary" (printing `verify: single-module budget status=...`),
and packs `acorn-phase1-build`, `acorn-phase1-tools`, and
`acorn-phase1-dep-libs` in "Pack Phase 1 Lean build and tool artifacts";
Phase 2 reports `intent-check`, `frame-check`, and `check-owners-log` in
"Run lean-intent, frame, and owners-log checks" inside the checks job, each
`regula-shard` (`0/4` through `3/4`, requiring
`regula: proof shard s/4: pass, incomplete without verify_shards, on ...`) in
"Run Regula proof shard", and each `no-comments-shard` (`0/4` through `3/4`,
requiring `admit-no-comments` and `ok: shard s/4: ...` with 0 comments) in
"Admit and run no-comments shard"; and Phase 3 (the gate job) verifies all
receipts in "Verify 4/4 Regula shards and 4/4 no-comments shards" (printing
`regula: sharded proof verdict: pass (4/4 shards, ...)`,
`regula: local packages verdict: pass (...)`, and
`no-comments: sharded check verdict: pass (4/4 shards, ...)`) and then runs
"Write workflow timing summary and enforce final gate verdict" with
`if: always()`, printing `gate: 3-phase verdict=PASS ...` (or `verdict=FAILED ...`)
and exiting 0 only when Phase 1 and all 9 Phase 2 jobs succeeded on the
exact head commit, both shard verifications passed, the fail-closed Acorn
compute bloat budget check passed (`budget=PASS`), Phase 1's single-module
elaboration budget verdict passed (`mod_budget=PASS` or `mod_budget=PASS_WARN`),
and writing `$GITHUB_STEP_SUMMARY` succeeded. An attempt gives no verdict for any check
whose job or step never ran or ended before finishing—such as when GitHub marked
the run failed before a runner started (as when an approval was never given), an
upstream checkout or provisioning step failed, or a job was cancelled at its
limit—and an attempt without `gate: 3-phase verdict=PASS` and a 0 exit from the
Phase 3 gate job is no pass of the hosted gate.

Whether a merge requires the gate job is set in the repository's rules on GitHub,
not in a file of the repository. Where the rules require it, a head on which it
has not passed does not merge: GitHub requires a required check to pass on the
latest commit (GitHub's documentation, Troubleshooting required status checks).

Ordinary verification shares a compiler environment for ownership, the theorem
inventory and document-symbol admission. Executable entries retain isolated `main` owners
and reuse loaded dependency regions (`lean/AcornTools/OwnershipAudit.lean` loads
verified 5-artifact closures through `lean/AcornTools/Artifacts.lean` with empty
searchPathRef during import, calls `AcornArtifacts.verifyLoadedEnvAll`, and keeps
importModulesCore shared dependency regions alive with leakEnv set until the
bounded audit process exits so sibling environments do not free shared regions).
Each IR reference must belong to that
entry's actual compiled import closure; data loaded for another entry cannot
satisfy this check. Shared regions live only for the audit process, and no prior
acceptance result is cached. In `lean/AcornTools/Boundary/Audit.lean`,
`AcornBoundaryAudit.compiled` likewise loads admitted 5-artifact closures
through `AcornTools.Artifacts` (`AcornArtifacts.admitBuildClosure`), imports
shared modules and preloaded per-entry states over their shared dependency base
via importModulesCore with empty searchPathRef and leakEnv set on the shared
environment, verifies loaded environments through
`AcornArtifacts.verifyLoadedEnvAll` and `AcornArtifacts.verifyLoadedEnv`, and
runs `AcornDepartureAudit.checkWith` and per-entry inspection concurrently with
shared-module inspection, while `AcornBoundaryAudit.sources` loads its parser
environment through `AcornArtifacts.importAdmitted` (reusing the compiled
phase's admitted closure in `AcornBoundaryAudit.command`).
`AcornBoundaryAudit.flushOLeanCache` delegates to
`AcornArtifacts.flushOLeanCache`, which evicts compacted-region Name keys from
Lean v4.36.0's oleanRootCacheRef (Lean/Util/Path.lean, lines 134 to 147) before
`AcornArtifacts.withAdmittedImportModules` unmaps `.olean` regions by calling
findOLean on the static literal Init under two distinct search paths and then
restoring searchPathRef. `AcornBoundaryAudit.command` runs compiled admission
before source admission because source admission enables initializer execution
and keeps its parser environment mapped until exit, while compiled admission
runs inside withImporting (resetting initializer execution) so initializers run
only for the trusted parser environment. Source, boundary, native-route,
cross-package declaration-name collision, and unused/duplicate direct-import
checks remain required in ordinary verification, and browser checks
remain required in `./scripts/verify-host-apps.sh` (`viewer-audit`). Standalone ownership, theorem, collision, unused-import, and corpus commands remain
available for focused diagnostics.

Checks that do not depend on one another run at once: the two source admissions
with Lake's target inventory before the project build, and compiled boundary,
native, ownership, declaration-name collision admission
(`acorn-gates collision-check`, or `acorn-gates collision-check --host-apps` in
`./scripts/verify-host-apps.sh`), and unused/duplicate direct-import admission
(`acorn-gates unused-imports`, or `acorn-gates unused-imports --host-apps` in
`./scripts/verify-host-apps.sh`) after it. Each of these
prints the output of a step whole when the step ends, and all of them are reaped
before a failure is reported. The build
requests library modules first, ordinary executables next, and executables whose
Lake configuration names a target in needs together with their root modules last:
Lake resolves the build graph on one thread in request order and waits for needs
before reading the next request (Module.recFetchPreSetup, Lake of Lean v4.36.0),
and a root-module request resolves to its executable (Package.findTargetModule?),
so every other job is scheduled first.
In `lean/lakefile.lean`, passing `-j2` through weakLeanArgs bounds each compiler
process to two threads, where the default is one for each processor, as a weak
trace-neutral flag that changes no module elaboration; debug.skipKernelTC stays
at its default (false), so the build kernel-checks every proof term alongside
Regula's `lake lint` replay; every tracked `.lean` source under `lean/`
(all hot claimed libraries Acorn, AcornVerif, NativeApp, Bootstrap and
AcornDocument, the non-default host-app libraries AcornViewer and
AcornMicroduck claimed by `regula-host-apps`, plus Entry, *AcornRung1Archive*
and all `AcornTools` modules, excluding `lean/lakefile.lean`) and every tracked
source of declared local workspace packages under `packages/` consists of Lean 4
`module` files without allowNonModules overrides, enforced repo-wide over
`AcornModuleInventory.allTrackedModules` and local workspace packages by
`AcornBoundaryAudit.inspectModuleHeaderAt` (also wrapped for root modules by
`AcornBoundaryAudit.inspectModuleHeaders`) during `lean-boundary-audit source`;
and the generator-only `world-certificates` executable excludes
agent composition, the campaign runner and the random-policy comparator from its
import closure (`AcornBoundaryAudit.generatorOnly`,
`AcornBoundaryAudit.generatorExcluded`), though its closure holds the attempt
protocol and campaign admission through the curriculum and no audit enforces that
the tool starts no attempt.

### Cross-package collision audit, unused-import gate, and Lake artifact cache

Three Layer-1 package-split and hygiene tools live in `AcornTools` and dispatch
through `acorn-gates` (`lean/AcornTools/Gate.lean`, anchored in
`lean/AcornTools/Ownership/EntryUses.lean`):

- **Cross-package declaration-name collision audit (`lean/AcornTools/CollisionAudit.lean`):**
  Runs concurrently after the build in ordinary verification
  (`acorn-gates collision-check`, covering active non-archive, non-deferred root
  modules plus declared local workspace packages under `packages/`) and in
  `./scripts/verify-host-apps.sh` (`acorn-gates collision-check --host-apps`,
  adding deferred host-app modules while still excluding archive modules),
  always requiring a clean HEAD working tree and index.
  `AcornCollisionAudit.audit` validates `packages/` containment (refusing
  symlinks, unadmitted directories, nested `.git`, on-disk allowlisted local
  packages absent from `lean/lake-manifest.json`, cross-package module-name
  collisions, and tooling or archive modules inside local packages), admits the
  full build closure through `AcornArtifacts.admitBuildClosure`, reads all three
  Lean 4 `module` `.olean` parts (`.olean`, `.olean.server`, `.olean.private`)
  for every audited workspace module, verifies package ownership and
  public-to-private and server-to-private export containment (confirming every
  public and `.olean.server` constant appears in the module's private constant
  table with matching *isModule* headers and entry names), and classifies every duplicate
  declaration name through `AcornCollisionAudit.classifyDuplicate`. Duplicates
  within a single module artifact are refused. Across distinct modules,
  duplicate `main` declarations are admitted only when both owning modules
  belong to `AcornCollisionAudit.entryModules` (`Bootstrap` and the root modules
  of `AcornOwnership.executables`), and duplicate realized theorem names
  matching `AcornCollisionAudit.isRealizedTheoremName` (Lean's generated
  equation, unfold, congruence, splitter, induction, *fun_cases*,
  *partial_correctness*, *hinj*, and *_sparseCasesOn* *else_eq* suffixes) are
  admitted only when both entries are
  theorems with equal universe parameters, type, and mutual declaration list;
  any conflicting signature, non-theorem collision on a realized-theorem name,
  or other duplicate top-level declaration across workspace modules fails closed.

- **Unused and duplicate direct-import gate (`lean/AcornTools/UnusedImports.lean`):**
  Runs concurrently after the build in ordinary verification
  (`acorn-gates unused-imports`, covering active non-archive, non-deferred root
  modules plus declared local workspace packages under `packages/`) and in
  `./scripts/verify-host-apps.sh` (`acorn-gates unused-imports --host-apps`,
  adding deferred host-app modules while still excluding archive modules),
  always requiring a clean HEAD working tree and index.
  `AcornUnusedImports.audit` validates `packages/` containment and workspace
  module ownership, parses every audited source header with Lean's own header
  parser to reject duplicate or subsumed direct imports
  (`AcornUnusedImports.findDuplicateImports`) and redundant explicit private
  `import Init` lines on non-`prelude` modules
  (`AcornUnusedImports.findRedundantPrivateInits`), admits the full build closure
  through `AcornArtifacts.admitBuildClosure`, loads the admitted `.olean`
  artifacts with empty ambient search path, verifies exact agreement between
  each module's parsed source header imports and its compiled `.olean` import
  table, computes per-module elaboration
  needs from compiled constants, `Lean.getExtraModUses`,
  `Lean.getIndirectModUses`, and `Lean.isExtraRevModUse`, and runs greedy
  simultaneous-removal reduction (`AcornUnusedImports.greedyRedundantSplit_covers`
  proves that every retained import subset continues to cover all required
  dependencies). `AcornUnusedImports.judgeUnusedImports`
  (`AcornUnusedImports.judgeUnusedImports_isOk_iff`) enforces a closed,
  minimal allowlist covering pure empty `public import` barrel roots
  (`AcornUnusedImports.hotBarrelRoots` / `AcornUnusedImports.allBarrelRoots`),
  reflection pin modules (`AcornUnusedImports.hotReflectionPinModules`
  / `AcornUnusedImports.allReflectionPinModules`, private plain `import` only),
  and explicit per-import entries (`AcornUnusedImports.allowlistedImports`),
  failing closed on any unlisted unused direct import or any stale allowlist
  entry. The standalone diagnostic `scripts/profile-proof-cpu.sh` delegates
  directly to the non-verdict mode `acorn-gates unused-imports --inspect`
  (`AcornUnusedImports.inspect`, inspecting explicit `--module`, `--olean`,
  and `--source` arguments without requiring a clean working tree) so local
  shift-left profiling and CI gating share one analyzer.

- **Content-addressed Lake artifact cache (`scripts/artifact-cache.sh`,
  `lean/AcornTools/ArtifactCache.lean`):** Provides explicit read-only
  content-addressed per-package (`acorn-lake-artifact-cache-v1`,
  `AcornArtifactCache.schemaVersion`) and shared workspace
  (`acorn-lake-workspace-cache-v1`, `AcornArtifactCache.workspaceSchemaVersion`,
  selecting `AcornArtifactCache.CacheScope` `layer01` or `all`) bundle
  workflows for Lake packages while keeping `LAKE_ARTIFACT_CACHE=false` across
  both building and invoking `acorn-gates`:

  ```sh
  ./scripts/artifact-cache.sh key --package <name>
  ./scripts/artifact-cache.sh pack --package <name> --bundle <dir>
  ./scripts/artifact-cache.sh verify --bundle <dir> [--expected-manifest-sha256 <64hex>] [--expected-content-key <64hex>]
  ./scripts/artifact-cache.sh restore --package <name> --bundle <dir> --expected-manifest-sha256 <64hex>
  ./scripts/artifact-cache.sh workspace-key --scope <layer01|all>
  ./scripts/artifact-cache.sh pack-workspace --scope <layer01|all> --bundle <dir>
  ./scripts/artifact-cache.sh verify-workspace --bundle <dir> [--expected-index-sha256 <64hex>] [--expected-workspace-key <64hex>]
  ./scripts/artifact-cache.sh restore-workspace --scope <layer01|all> --bundle <dir> --expected-index-sha256 <64hex>
  ```

  `AcornArtifactCache.CacheTarget.ofName?` admits only the closed target set
  `"acorn"` (`lean/`, `lakefile.lean`) and the five allowlisted local workspace
  packages under `packages/` (`acorn-contracts-exec`, `acorn-contracts-verif`,
  `acorn-worlds`, `acorn-primitives`, and `acorn-agent-v2`, each using `lakefile.toml` and a
  `lean-toolchain` matching `lean/lean-toolchain`). Before invoking Lake,
  `scripts/artifact-cache.sh` admits `scripts/tracked-files.sh` directly against
  Git and runs `scripts/tracked-files.sh` `admit-file` on
  `scripts/tracked-files.sh`, `scripts/artifact-cache.sh`, and `scripts/lean.sh`
  (passing `--clean` when packing via `pack` or `pack-workspace`;
  `scripts/verify.sh` likewise admits and
  ShellChecks `scripts/artifact-cache.sh`). `AcornArtifactCache.computeKeyInfo`
  computes the SHA-256 content key from the canonical header preimage covering
  schema version, package name, host platform (`uname -s` and `uname -m`), LLVM
  backend availability, `lean-toolchain`, package configuration file,
  `lake-manifest.json`, sorted tracked `.lean`/`.c`/`.h` source files, and
  declared direct local workspace `"path"` dependencies (validating each target
  and local-dependency `lake-manifest.json` header, expected *packagesDir*, and package
  entry layout through `AcornArtifactCache.validateSubpackageManifestLayout`—which
  delegates per-entry validation to shared `AcornArtifacts.validateManifestEntries`
  and `AcornArtifacts.validateManifestEntry` paired with
  `AcornArtifactCache.validateTargetLocalPathDep` for expected relative paths
  and non-self-dependency, enforcing the same `"path"` rules pinning configFile
  to `lakefile.toml`, manifestFile to `lake-manifest.json`, `copy != true`, and
  absent rev alongside `"git"` rules requiring 40-hex rev with absent dir and
  copy, null subDir, safe component names, and duplicate-free unescaped
  directory names, proved universally in
  `AcornArtifactCache.validateTargetLocalPathDep_iff` and
  `AcornArtifactCache.validateSubpackageManifestLayout_ok_invariants`—while
  refusing ambient `package-overrides.json` and nested `.git`). Before executing any subcommand,
  `AcornArtifactCache.sha256VectorsHold` runs the same three NIST SHA-256 test
  vectors as AcornFrameCheck (a startup self-check rather than a proof of FIPS
  180-4 equivalence), and `manifest.txt` and `workspace-index.txt` digests are
  cross-checked against `openssl dgst -sha256 -r`.

  `AcornArtifactCache.validateBundlePath` (mirrored in
  `scripts/artifact-cache.sh`) rejects empty `--bundle` paths, newline,
  carriage-return, and NUL bytes, and trailing `/`, `.`, or `..`. `AcornArtifactCache.packBundle`
  requires a clean HEAD tracked tree, refuses bundle paths inside the Git
  repository (including unnormalized relative parent paths whose lexical prefix
  starts inside the repository; pass a normalized path outside the checkout),
  refuses non-empty or non-regular target directories, walks only regular files
  under `.lake/build/lib/lean` and `.lake/build/ir` matching tracked modules and
  closed extension allowlists (`AcornArtifactCache.admitArtifactRelPath`,
  `AcornArtifactCache.allowedLibExtensions`,
  `AcornArtifactCache.allowedIrExtensions`, rejecting traversal, symlinks,
  `.bc.o`, and executables), verifies sorted uniqueness and per-module artifact
  completeness (`AcornArtifactCache.checkManifestCompletenessFast`: `.olean`,
  `.olean.server`, `.olean.private`, `.ir.sig`, `.ir`, `.ilean`, `.trace`,
  generated `.c`, conditional `.bc` when LLVM is enabled and refusal of `.bc` /
  `.bc.hash` when LLVM is disabled, zero orphan `lib/lean/` or `ir/` artifacts,
  `.hash` base-file pairing, and paired `.c.o.export`/`.c.o.noexport` objects
  with their `.trace` and `.c` files), self-parses the rendered `manifest.txt`,
  copies files into `files/`, and rolls back on error. `AcornArtifactCache.verifyBundle`
  requires the bundle root to hold strictly `files/` and `manifest.txt` with no
  symlinks or outside-bundle resolution, checks `manifest.txt` SHA-256,
  content-key integrity, optional caller-pinned `--expected-manifest-sha256` and
  `--expected-content-key`, and every file's inventory, byte size, and SHA-256.
  `AcornArtifactCache.restoreBundle` requires a caller-pinned 64-hex
  `--expected-manifest-sha256`, runs `AcornArtifactCache.verifyBundle`, checks
  exact live workspace compatibility (`AcornArtifactCache.checkKeyCompatibility`)
  and enforces that every restored artifact belongs to a currently tracked
  module of the target package before touching `.lake/`,
  stages files inside the target package's `.lake` directory, re-verifies every
  staged file's regular-file type, byte size, and SHA-256, validates destination
  and backup directories before any rename, swaps `lib/lean` and `ir/` by rename
  with rollback on failure, and removes temporary staging and backup directories.
  For multi-package Layer 0/1 (`--scope layer01`: `acorn-contracts-exec`,
  `acorn-contracts-verif`, `acorn-worlds`, and `acorn-primitives`) or full
  workspace (`--scope all`: adding `acorn-agent-v2` and `acorn`) sharing,
  `AcornArtifactCache.computeWorkspaceKeyInfo`,
  `AcornArtifactCache.packWorkspaceBundle`,
  `AcornArtifactCache.verifyWorkspaceBundle`, and
  `AcornArtifactCache.restoreWorkspaceBundle` hash all member package keys in
  canonical order into `workspace-index.txt`, bundle verified per-package
  sub-bundles under *packages/<name>/*, pre-verify and stage every member
  against live workspace keys and tracked modules before swapping any
  `.lake/build/`, and roll back all already-swapped packages if any package
  rename fails.
  Bundle restoration checks SHA-256 integrity against the caller-supplied
  manifest or index digest and live workspace key rather than signing bundle
  origin, and `scripts/gate.sh` and `scripts/verify.sh` do not automatically
  restore bundles.

## Regula audit

[Regula](https://github.com/rbeauchamp/regula) is an audit of Lean builds. Acorn
requires its release v0.17.4, pinned in `lean/lakefile.lean` and locked in
`lean/lake-manifest.json` at the commit that the release's tag names, and the
merge gate requires the Regula audit:

```sh
./scripts/regula.sh
```

The script obtains Regula's proof verdict on `lean/` by the route that the release
publishes: two commands, in order, on one build, each from the directory lean
with no option of Lake's and with the variables `REGULA_FULL` and `REGULA_PROOF`
unset. The first,
`lake build --wfail`, fails on any warning, which a proof hole gives. The second,
`lake lint`, is Regula's checker. It reads the build, replays the claim's cone in
Lean's kernel into an empty environment, and runs Regula's rules under the
profile that the package's `lintDriverArgs` states. It exits 0 for a pass, 1 for
a fail and 2 for an incomplete run, and its last line states the verdict; a pass
ends that line with the directory it audited. In unsharded mode (both
`REGULA_SHARD=s/K` and `REGULA_RECEIPT_OUT=PATH` unset, as `./scripts/gate.sh`
always runs locally), the script passes only when `lake lint` exits 0 and its
last line is the unsharded proof verdict on lean. In sharded mode (both set, as
the verification workflow's Phase 2 `regula-shard` jobs run), each shard replays
the full inductive/Quot spine plus its slice of declaration batches, writes a
JSON receipt, and emits the distinct shard pass line (incomplete without
verify_shards); the combined verdict holds only after Regula's standalone
`regula/verify_shards` checks all K/K receipts under standard-logical (as Phase
3 of `.github/workflows/verify.yml` enforces). When `packages/` exists on disk,
`./scripts/regula.sh` (in unsharded mode, or on shard `0/K` in sharded mode,
running before `lean/`'s build and lint so `lean/`'s verdict stays the final
stdout line and any shard receipt remains untouched by subshells) first verifies
each present allowlisted local workspace package (real repo containment, no
nested `.git`, regular `lakefile.toml`, and no shadowing `lakefile.lean`): on
`acorn-contracts-exec` it obtains Regula's full verdict (`REGULA_FULL` via
`lake exe lint standard-logical` from the pinned Regula checkout in
`lean/.lake/packages`, verifying the exact full-verdict pass line against that
package's `lean-toolchain`), and on any present `acorn-contracts-verif`,
`acorn-worlds`, `acorn-primitives`, or `acorn-agent-v2` package it runs `lake build --wfail` and
`lake lint` inside that package (with `REGULA_FULL`, `REGULA_PROOF`, shard, and
receipt variables unset), verifying Regula's exact proof-verdict pass line on
that package's real path. The `lean/` commands resolve dependencies through
`lean/lake-manifest.json` (Git locks for external dependencies and allowlisted
local `"path"` entries for workspace packages), without the bootstrap's path
overrides, so Lake fetches any Git dependency whose checkout is not at the
locked revision. The other passages of Acorn's documents that describe
the gate's Regula step refer to this one.

The claim's cone is each constant of a claimed module and every constant that
one of them reaches through what each mentions, as Lean's kernel checks it, with
the constants that the kernel itself builds into a term, and nothing else. The
kernel must accept each of them, so an unsound proof in a dependency that the
claim reaches fails the audit, as one in a claimed module does; a constant of an
imported module that the claim does not reach is not replayed. Regula's rules
follow the same relation, so a claimed constant that reaches Lean's proof-hole
axiom, a project axiom, an axiom that `native_decide` adds, or any axiom outside
the profile fails the audit.

A pass of Regula's proof verdict means, as the release states, that the proofs
of the claimed modules are sound and use only axioms that the profile allows,
and that Lean read each claimed file as a `module` file (RG1013), for a project
that places no file or code aimed at the checker or the toolchain.
Its two commands run in Acorn's own Lake, so a project written to attack them
could make them print a pass whatever its build holds: through a library that
the loader takes from the project's own library directory into the checker, a
doctored copy of Regula that the project's configuration or package directory
supplies, the code of its Lake configuration, or code that runs while it builds.
Acorn is its own project, written to be verified and not aimed at Regula's
checker or Lean's toolchain, and the audit relies on that: it is an assumption
of Acorn's trusted base, which no check of the gate establishes. The pass also
rests on Regula's own list of assumptions about Lean, Lake and the operating
system, and holds only in Regula's named configurations: Lean v4.36.0, the
route above, and macOS 27.2 on Apple silicon or Ubuntu 24.04.5 LTS on x86-64.
Beyond RG1011's refusal of unexempted replacement, extern, initializer and
foreign csimp attributes on claimed declarations and RG1012's refusal of claimed
definitions whose values mention panic forms, it says nothing about what a
compiled program runs, which the checks of ordinary verification below cover,
or about whether a theorem states what was meant, which review reads.

Regula's full verdict needs no assumption about the project. It starts the
checker from a checkout of Regula built apart from the project, and before
anything is compiled it refuses each construct outside a closed set, so that,
under five hypotheses that Regula states about Lean, Lake and the operating
system, no code of the project runs while it builds. The root `lean/` package cannot get
it (whereas the zero-dependency `packages/acorn-contracts-exec/` package does):
only a project with no dependency in its Lake configuration and no Mathlib in
its imports can, and `lean/` requires Mathlib, Regula, lean-intent, and local
workspace packages.
Regula's
[README](https://github.com/rbeauchamp/regula/tree/v0.17.4#what-a-pass-means)
and
[specification](https://github.com/rbeauchamp/regula/blob/v0.17.4/specification/README.md#a-project-aimed-at-the-checker)
state both verdicts and what each rests on (including Assumption.shardTransport
for sharded proof verdicts verified through verify_shards).

The hot claim of `lean/` is the modules of the default targets of
`lean/lakefile.lean` and every module of the package that their imports reach.
The default targets are the libraries Acorn, AcornVerif, NativeApp, Bootstrap
and AcornDocument. Together with the extracted local packages under `packages/`
(`packages/acorn-contracts-exec/`, whose 29 Init-only modules in
`packages/acorn-contracts-exec/AcornContracts/` — including `AcornContracts.PortableTrig` — are verified by `REGULA_FULL`,
`packages/acorn-contracts-verif/`, whose 34 Layer-0B proof, bridge, Frame-2,
comparator, composition, polymorphic per-step work (`AcornContractsVerif.PolyWork`),
polymorphic once-only no-replay (`AcornContractsVerif.OnceOnly`), wire-codec, and IEEE-754 rounding modules in
`packages/acorn-contracts-verif/AcornContractsVerif/` are verified by
`packages/acorn-contracts-verif/`'s own `lake lint` proof verdict and reached
transitively in `lean/`'s claim cone, `packages/acorn-worlds/`, whose 23 pure
world, adapter, and Microduck protocol modules
in `packages/acorn-worlds/AcornWorlds/` — including `AcornWorlds.GridAdapter`,
`AcornWorlds.MicroduckAdapter`, and the five pure Microduck
modules Action, Bridge, Decimal, Sensing, and Wire under
`packages/acorn-worlds/AcornWorlds/Microduck/` — are verified by
`packages/acorn-worlds/`'s own `lake lint` proof verdict and reached transitively
in `lean/`'s claim cone, `packages/acorn-primitives/`, whose 33 continual-learning
primitive modules in `packages/acorn-primitives/AcornPrimitives/` — 24 extracted
baseline modules (`425` of `626` `def`s / `425` of `645` `def`+`abbrev`s opaque,
including all `109` baseline `*Costed` kernels unexposed behind in-package
`*_within` contract lemmas, with `201` `@[expose] def`s and `19` transparent
`abbrev`s retained for type/config/range/work-bound specs, Regula decision
subjects, and proof-unfolded
math kernels), 6 V2 modules (`AcornPrimitives.RealSwiftTd`,
`AcornPrimitives.CompactTrunk`, `AcornPrimitives.DiagonalRtu`,
`AcornPrimitives.LatentActionModel`, `AcornPrimitives.AmortizedPlanner`, and
`AcornPrimitives.SmdpOptionPlanner`, `220` of `615` `def`s / `220` of `638`
`def`+`abbrev`s opaque, with `395` `@[expose] def`s and `23` transparent
`abbrev`s retained for V2 Jacobian, chain-rule, continual-learning, and shared
checkpoint-codec proofs),
and 3 candidate `R2-A2-Cap` modules (`AcornPrimitives.R2A2CapCore`,
`AcornPrimitives.R2A2Cap`, and `AcornPrimitives.R2A2CapCodec`, `13` of `170`
`def`s / `13` of `179` `def`+`abbrev`s opaque, with `157` `@[expose] def`s and `9`
transparent `abbrev`s retained for config, operator, `CostedWith` step-work,
`Format.BoundedExact` checkpoint-envelope, and Step-5 `Binary32`
execution-linkage proofs, totaling `658` of `1,411` `def`s / `658` of `1,462`
`def`+`abbrev`s opaque across all 33 modules), all
depending only on Init and `packages/acorn-contracts-exec/` with strict
`-ffp-contract=off` and `-fno-fast-math`, an empty root module, explicit Lake
globs, zero compatibility shims, a 1,500-line per-module cap (max 1,498), and
blanket `@[expose]` sections refused
fail-closed — are verified by `packages/acorn-primitives/`'s
own `lake lint` proof verdict and reached transitively in `lean/`'s claim cone, and
`packages/acorn-agent-v2/`, whose 6 isolated Layer-2 candidate modules
(`AcornAgentV2.Config`, `AcornAgentV2.Encoder`, `AcornAgentV2.State`,
`AcornAgentV2.Backward`, `AcornAgentV2.Select`, and `AcornAgentV2.Step`) are verified
by `packages/acorn-agent-v2/`'s own `lake lint` proof verdict and reached transitively
in `lean/`'s claim cone), they hold every active (non-archive), non-deferred
Acorn theorem: the non-deferred executing definitions with the theorems stated
beside them (together with the hot decision registries
`lean/Acorn/Handcrafted/Microduck/Decisions.lean` and
`lean/Acorn/Host/Telemetry/Decisions.lean`, belonging directly to Acorn in
`lean/lakefile.lean`), the active proof library, the non-viewer native
application, the build launcher, and the names that the document audit admits
from outside the project with the theorem that states what an admitted name is.
The non-default host-app libraries AcornViewer and AcornMicroduck live outside
the hot default targets and hold the viewer and deferred Microduck theorems
(the six deferred Microduck modules Session, Loop, Transport, Driver,
Decisions and `AcornVerif.Decimal`); `regula-host-apps` in `./scripts/verify-host-apps.sh` claims them
through Regula v0.17.4 under the same standard-logical profile after enforcing
clean-HEAD admission, shadow-config refusal and manifest admission, and
`acorn-gates` passes only when `regula-host-apps` exits 0 with Regula's exact
final proof-verdict line on the real path of `lean/`. A theorem can mention
only declarations of the modules its own module imports, so every definition of
the package that a
claimed theorem is about is claimed as well. `lake lint` imports the claimed
modules into one environment, where Lean refuses two declarations of `main`. So
Bootstrap, which `lean --run` interprets before anything is built, declares the
one top-level `main` of the hot claim, and the root of each of the
twelve application executables is a
module of the library Entry, outside the claim. Each executable root's `main`
applies the entry function of a claimed module (hot or host-app), such as
`Acorn.SwiftTdDriver.main` (supplying `Entry.Forever.unbounded` backed by
`Entry.Forever.loopIO` in `lean/Entry/Forever.lean` where the host runs an
unbounded IO loop), and Entry declares no theorem; the theorem inventory skips
only compiler-generated private internal-detail theorems in `Entry.Forever` and
refuses every other theorem in Entry (covering the 10 non-deferred Entry
executable roots plus `Entry.Forever` among 18 non-deferred executables in hot
`ownership-audit complete`, and all 12 Entry executable roots including
`Entry.AcornViewer` and `Entry.MicroduckHost` plus `Entry.Forever` among 22
executables in `ownership-audit host-apps`). AcornTools, the reviewed
tooling trust boundary with the ten tool executables, is also outside the claim
and holds no claimed theorem. The frozen archive library *AcornRung1Archive*
(*lean/AcornRung1Archive/*, non-default in `lean/lakefile.lean`) is likewise
outside the Regula claim and excluded from hot verification builds; unlike
Entry and AcornTools, it holds archived Rung-1 and retired Frame-1 theorems
(including the archived withdrawn challenge #283 target statement, the retired
Frame-1 learned-state target definitions under *lean/AcornRung1Archive/Targets/*,
and their archive-only frozen-v0 supporting proofs), remains buildable
standalone via `./scripts/lean.sh build AcornRung1Archive --wfail`, and is kept
isolated from Acorn, NativeApp, Entry and AcornVerif imports by
`AcornBoundaryAudit.importAllowed` and executing artifact audits
(`AcornArtifacts.execPackageImportAllowed`).

The profile is standard-logical: propext, Quot.sound and Classical.choice, and no
other axiom, for the whole claim. No stricter profile is attainable, because
Lean's core definitions of binary32 and binary64 arithmetic depend on
Classical.choice, as does the Mathlib analysis in AcornVerif and
`packages/acorn-contracts-verif/`. One bridge module in
`packages/acorn-contracts-verif/` (`AcornContractsVerif.LeanIntentBridge`) is
the only module the boundary audit admits that imports lean-intent,
the proof dependency in which the intent records under `AcornVerif.Intent` are
stated; it depends on nothing beyond Lean's own libraries, and the audit refuses
a lean-intent import by any other module it admits. Of the tool modules, which it does not admit, only the merge
gate's lean-intent checker, `lean/AcornTools/Intent.lean`, imports lean-intent, for
the four readers it runs. The compiler, native runtime, operating system and spawned
processes stay trusted.

The sharded executing decision registries (`lean/Acorn/**/Decisions.lean`,
sharing namespace `Acorn.Decisions`) state the contracts of the library's decision
functions for which a property of the accepted or refused result is proved, and
registers those functions. A decision function is an admission, parser or
validity test: its result accepts or refuses an input. A contract is a Regula
executable contract about the executing definition itself, with the kind its
proof establishes. A two-way kind states that the function accepts exactly the
inputs that satisfy the written specification, with one accepted and one refused
input as witnesses. A registration is a declaration of Regula's type
RegisteredDecision. No rule of Regula reads a contract or a registration: the
ownership audit requires, for each registered function, a contract with a kind
in an executing decision registry (`Acorn.Decisions`) or a proof decision
registry (`AcornVerif.Decisions`), so it fails when a contract is
removed while its function stays registered. A decision procedure whose result
type is `Decidable` carries both directions in its type and is registered with
no contract. An admission with an argument or result type that depends on an
earlier argument, and a decision that takes its element type as an argument,
carry a kind in the forms that Regula.Contract gives for them. The kind is
stated about the function applied to every field of a structure of its arguments
and, where the result type depends on the input, about whether the result holds
a value, with the value forgotten. A statement of the value of an accepted
result stands beside such a kind as a requirement with no kind. A function keeps
a requirement with no kind where no kind is true of it or where the rule for
specifications below excludes the kind, and the ownership audit requires the
contract by name. `docs/decision-contracts.md` gives
the four reasons: a function that accepts every input or whose accepted inputs
no theorem states; a specification that reads a part of the input, such as the
state of a learner, whose type declares an invariant that names tests that the
function runs; a verdict that is the guard of the function, where the guard
applies a definition that no proposition states apart from it, such as an order
of the viewer's captures; and a result whose type depends on the input and is
neither an option nor an error, such as an index that comes with the equation
that names it, which the kinds read only through whether it holds a value. A
requirement with no kind is checked only as a theorem about the executing
definition. Such a statement can fix one direction only, and it need not show
that both outcomes occur for its function. Kinds for the functions of the second
reason are remaining work of
[issue 105](https://github.com/rbeauchamp/acorn/issues/105). A contract states
only what its theorem proves.

A kind compares a function with its specification as the two are defined now.
Where the two call one test, a defect of that test changes the two sides
together, and the proof of the kind can stay valid. So the specification of a
contract with a kind reaches no test that the function or the acceptance
predicate also reaches, read at any depth through the declarations it names,
the declared types of the parts of the input it reads among them. A test is a
function with a result of `Bool`, or a definition of an instance of BEq, Lean's
class of equality tests, outside Lean's own library. The projection function of
a structure field is no test, whatever the type of the field: it reads stored
data. Review applies this rule; no check of Regula or of Acorn does. Acorn states
each such condition as a proposition, with a theorem that connects the test with
it, such as `Binary32.Negative` for the sign bit or the strict order
`Binary32.Less`. A function that a specification reaches, such as the signed key
`Binary32.key`, decides the proposition through an instance that runs the test,
so the executed comparison is the same one. The rule says nothing of a
projection function, so `inventory_craft` may read the fields
`Host.Inventory.axe` and `Host.Inventory.boat`, which its specification and its
function both read, and nothing of a shared function with another result than
those two, such as `Binary32.key` or `Host.terrain`. Review admits such a
function where something other than the kind fixes it: a primitive operation of
a number type that Lean's library defines, or a definition with a statement of
its own against a reading that does not apply it, such as the slot map of the
feature bank, stated as SplitMix64 on Lean core's bit vectors. `docs/decision-contracts.md` names those statements, the groups
of shared definitions that have none yet, and each proposition with its theorem.

No check of Acorn finds a decision function that is not registered. `docs/decision-contracts.md` lists the groups of definitions with
a `Bool`, `Option`, `Except` or `Decidable` result that carry no contract, with
the reason for each group. That list has no check of completeness: a new
definition with such a result can arrive with no contract and no entry. No kind
says that a specification is the intended one. Each executing decision registry
(`AcornModuleInventory.isDecisionRegistry`, `lean/Acorn/**/Decisions.lean`,
namespace `Acorn.Decisions`) belongs to Acorn — except
`lean/Acorn/Host/Viewer/Decisions.lean`, which belongs to AcornViewer, and
`lean/Acorn/Host/Microduck/Decisions.lean`, which belongs to AcornMicroduck
(both claimed by `regula-host-apps` in `./scripts/verify-host-apps.sh`) — so
Regula's hot or host-app claim covers it, and `ownership-audit` refuses any
registration, kinded contract, or anchored statement in a decision registry
whose subject function belongs to another library. Only executing decision
registries may import Regula's registration type. No module may import any
executing or proof decision registry, so no entry point links what they declare;
the boundary audit admits executing decision registries with the proof sources
and refuses any import of a decision registry. The proof decision registries
(`AcornModuleInventory.isProofDecisionRegistry`,
`lean/AcornVerif/**/Decisions.lean` outside `AcornVerif.Intent`, namespace
`AcornVerif.Decisions`) state the contracts whose proofs need the proof library.
Their functions are registered in an executing decision registry, and the
ownership audit counts a contract with a kind in any executing or proof decision
registry toward a registration. It requires each statement there with no kind by
name. The certificate checkers have their contracts there. No checker is
complete about its goal, so a refused certificate establishes nothing about
whether the goal can be reached: the blocked checker and the stance checker
carry the sound kind. The replay checker carries the two-way kind about its
action list: it accepts exactly an action list of at least one and at most the
cap actions whose run of the executed world step, from the world with the goal
installed, ends in a world in which the goal is attained. The world step decides
propositions in the place of its tests, so that specification shares no test
with the checker. `docs/decision-contracts.md` lists the functions of the proof
decision registries (`lean/AcornVerif/**/Decisions.lean`) that keep no
kind, with the reason for each and which of them are also remaining work of
issue 105.

The audit is a second check of the merge gate and is not part of
`./scripts/verify.sh`. It builds the claimed modules again where Lake's traces
differ and runs Regula's checker, whose replay of the claim's cone does not fit
beside the ordinary checks inside the 360-second deadline. The gate runs it
after ordinary verification, under its own 600-second deadline, and requires
both before a merge. A pass is Regula's
proof verdict, with the meaning and the assumption that the section above
states; it does not replace review.

### Candidate package verification

When an outside contributor or AI-agent swarm builds a new continual-learning
module or competing whole-agent package, Acorn inspects it the way an accredited
metrology lab tests a visitor's prototype: the visitor brings only the specimen
itself, never their own rulers, scales, or inspection scripts. That pattern is
**Trusted Verifier Inversion (TVI)**. Rather than running a candidate
repository's own manifests, toolchain pins, or CI scripts, Acorn checks out its
own locked reference tree and compiles and proof-checks only the candidate's
Lean source files inside that trusted environment. Keeping verification
isolated and uniform lets hundreds of contributors explore continual-learning
ideas toward [MISSION.md](../MISSION.md) and Rich Sutton's Alberta Plan and
Options and Knowledge (OaK) architecture without turning the core baseline into
a tangled monolith or allowing any candidate to weaken proof rules.

#### Local isolated harness

To verify external candidate Lean modules locally against Acorn's pinned
toolchain, manifest, Lake configuration, and float flags without mutating
tracked sources or build artifacts in the trusted checkout (note that
`scripts/tracked-files.sh` `sync-config` writes no bytes when the internal
tracked-module stamp under `lean/.lake` is already current, but refreshes that
stamp if missing or stale and fails closed on a strictly read-only mount), run
the isolated Trusted Verifier Inversion harness from the repository root:

```sh
./scripts/verify-candidate.sh --candidate-dir <dir>
```

`scripts/verify-candidate.sh` requires `<dir>` to be a real non-symlink
directory outside the trusted Acorn checkout (passing `--help` or `-h` prints
usage). Before staging candidate sources, it admits `scripts/tracked-files.sh`
directly against Git, runs `scripts/tracked-files.sh` `admit-file --clean` on
`scripts/tracked-files.sh`, `scripts/verify-candidate.sh`, `scripts/regula.sh`,
`lean/lakefile.lean`, `lean/lake-manifest.json`, and `lean/lean-toolchain`, runs
`scripts/tracked-files.sh` `sync-config --clean --for-regula --admit-manifest`,
and requires a provisioned non-symlink `lean/.lake/packages` directory.

It stages only regular non-hidden `.lean` files strictly under the closed
*AcornCandidate* namespace (*AcornCandidate.lean* or
*AcornCandidate/<PascalCase>/.../<Name>.lean*, refusing symlinks, newlines, hidden
entries, non-Lean files, and collisions with tracked `lean/` files) alongside
tracked `lean/` sources into a temporary Git workspace removed on exit, then
parses every staged candidate file before invoking Lake via
`lean -DwarningAsError=true -DautoImplicit=false --run` over Lean.Parser in an
Init-only environment. That pre-build parser gate enforces zero comments (`--`
or `/-`), Lean 4 `module` headers, and non-`meta`, non-`import all` imports
restricted to Init, *AcornCandidate*, pure Acorn modules (excluding composition
roots, Acorn.Host modules, Acorn.Handcrafted modules, and `*.Decisions`),
`AcornVerif` submodules (excluding root `AcornVerif` and `*.Decisions`), and
targeted Mathlib submodules (excluding bare Mathlib and Mathlib.Tactic);
restricts top-level commands and declaration attributes to the closed allowlist
matching `AcornTools.Boundary.Audit` (plus `decide` options restricted to
*revert* and *kernel*); and rejects forbidden syntax kinds and capability tokens
(including `include_str`, *set_option*, *idbg*, *dbg_trace*, *bv_decide*,
`unsafe`, `partial`, `axiom`, `sorry`, *admit*, `native_decide`, `IO`, *BaseIO*,
and *EIO*). Because the pre-build parser loads Init only, notations outside Init
(such as Mathlib Unicode aliases) fail closed at pre-build parse time unless
written with core names (for example `Nat` and *Rat*).

After pre-build admission passes, the script appends an isolated
`@[default_target]` *AcornCandidate* library with Acorn's *nativeFloatFlags* in
the temporary workspace, copies `lean/.lake/packages` (and compiled `lean/`
build outputs when present), unsets `REGULA_FULL`, `REGULA_PROOF`,
*REGULA_SHARD*, and *REGULA_RECEIPT_OUT*, sets
`LAKE_ARTIFACT_CACHE=false`, and runs `lake build --offline --no-cache --wfail`,
a post-build compiled-environment capability and disallowed-owner check over the
compiled candidate modules (rejecting restricted `IO`, task, runtime,
mutable-state, random, meta, and `panic` capabilities as well as disallowed
dependency owners including `AcornWorlds.CertificateDriver`,
`AcornVerif.ChallengeBoard`, composition roots, and `*.Decisions`, walking
transitively through `Acorn.Host` dependencies), and `lake lint`, passing only
when `lake lint` exits `0` with Regula's exact proof-verdict pass line on the
temporary workspace's `lean/` directory.

#### Hosted CI Trusted Verifier Inversion

In GitHub Actions, [the candidate verification workflow](../.github/workflows/verify-candidate.yml)
runs Trusted Verifier Inversion on ephemeral `ubuntu-24.04` runners so every
candidate package is checked against canonical pinned `main` (or an explicitly
pinned 40-hex ancestor commit SHA of `main` on `rbeauchamp/acorn`) regardless of the
candidate's own manifests or scripts:

- **Triggers and inversion boundary:** The workflow runs on path-filtered
  *pull_request* events (touching `templates/**`, `scripts/verify-candidate.sh`,
  or `.github/workflows/verify-candidate.yml`, never *pull_request_target* and
  never duplicating push triggers on `main`), on a read-only nightly *schedule*
  (`0 10 * * *`, 10:00 UTC, staggered one hour after
  `.github/workflows/cold-verify.yml`, failing closed unless
  `github.repository == 'rbeauchamp/acorn'`,
  `github.ref == 'refs/heads/main'`, and the workflow commit is a 40-hex SHA,
  and verifying all in-repo `templates/*` against canonical `main` so template
  drift cannot rot silently), and on manual
  *workflow_dispatch* (taking
  optional *candidate_repository*, *candidate_ref*, *candidate_subdir*, and
  *canonical_ref* inputs). Its single actions/checkout step checks out canonical
  Acorn at literal `main` with full history into `trusted-acorn`; when manual
  *workflow_dispatch* supplies an explicit 40-hex *canonical_ref*, the workflow
  verifies that it resolves to a commit that is `main` or an ancestor of `main`
  (`git merge-base --is-ancestor`) before detaching `trusted-acorn` to that
  commit and confirming HEAD. Every untrusted candidate—whether an in-repo
  *pull_request* fetched via `refs/pull/<number>/head`, a nightly *schedule* run
  on `main`, an in-repo
  *workflow_dispatch*, or an external public repository (which requires an
  immutable 40-hex commit SHA)—is fetched into a separate sibling directory
  `untrusted-candidate` strictly outside `trusted-acorn` through one hardened
  anonymous HTTPS `git fetch --no-tags --depth=1` path with
  `core.symlinks=false`, `core.hooksPath=/dev/null`,
  `submodule.recurse=false`, disabled Git LFS smudge and process filters
  (`GIT_LFS_SKIP_SMUDGE=1`, `filter.lfs.smudge=`, `filter.lfs.process=`,
  and `filter.lfs.required=false`), bounded SIGKILL timeouts on fetch and
  checkout, and an exact post-checkout HEAD check against the expected 40-hex
  commit SHA.
- **Source-only staging and discard:** Before any dependency provisioning or
  Lean tool executes, the workflow extracts only regular, non-symlink,
  non-hidden *AcornCandidate* `.lean` files into a clean temporary directory
  under the runner temp root, explicitly ignoring and discarding the candidate's
  `lakefile.toml`, `lakefile.lean`, `lake-manifest.json`, `lean-toolchain`,
  `scripts/`, `.github/`, and all non-Lean artifacts, and deletes
  `untrusted-candidate`.
- **Canonical provisioning and hard deadlines:** Inside `trusted-acorn`, the
  workflow admits the runner's system packages, installs the exact SHA-256
  pinned elan release matching `.github/workflows/verify.yml`, restores pinned or
  Sigstore-attested GHCR dependencies
  (`scripts/ci-packages.sh` `restore-ci-deps --role build`)
  and Sigstore-attested `acorn-main-base` build outputs for canonical HEAD
  (falling back cleanly to cold provisioning on a miss), runs
  `./scripts/gate.sh provision`, and executes
  `./scripts/verify-candidate.sh --candidate-dir <staged>` under a hard
  600-second SIGKILL timeout per candidate, failing closed unless the harness
  exits `0` with `verify-candidate: PASS`.
- **GitHub Actions hardening:** The workflow uses a single GitHub-owned
  actions/checkout step pinned to the exact 40-hex commit SHA used in
  `.github/workflows/verify.yml` with literal `ref: main`, `fetch-depth: 0`,
  `persist-credentials: false`, `submodules: false`, and `lfs: false` (never
  passing dynamic expressions to actions/checkout), caps workflow and job
  permissions at `contents: read`, sets explicit `timeout-minutes` on every job
  and step, uses zero secrets or caches or registry writes, and passes all event
  and dispatch values into shell steps strictly through environment variables
  with fail-closed validation (zero expression interpolation into shell
  commands).

**Trusted-base scope:** Ephemeral GitHub Actions runners isolate the host
infrastructure per job, while Regula's published project-trust assumption above
stays explicitly in the trusted base: pre-build parser admission narrows the
source surface before Lake runs, while full isolation against hostile
elaborator code remains within Regula's project-trust boundary, and automated
multi-package `AcornVerif.Targets` type-equality checks plus transitive
C-flag/float audits across arbitrary external packages remain planned for
Phase 2.2 candidate triage (`#329`).

### Public binary wire protocol and capability lockdown

Stage-2 external blind head-to-head evaluation interacts with signed Stage-1
releases exclusively over Acorn's public binary wire protocol:

- **Pure Layer 0 wire protocol, canonical codec, and session state machine:**
  `AcornContracts.Wire.Protocol` (`packages/acorn-contracts-exec/AcornContracts/Wire/Protocol.lean`), `AcornContracts.Wire.Codec`
  (`packages/acorn-contracts-exec/AcornContracts/Wire/Codec.lean`), and `AcornContracts.Wire.Session`
  (`packages/acorn-contracts-exec/AcornContracts/Wire/Session.lean`) are 100% pure, deterministic Layer 0 modules
  with zero Mathlib, zero `IO`, and zero floating-point arithmetic
  (`Binary32` values are transmitted as raw `UInt32` bit words, keeping
  `AcornTools.Native.Resources` startup initializers unchanged). The protocol
  pins `Acorn.Wire.currentProtocolVersion` (`Acorn.Wire.ProtocolVersion`),
  bounds `Acorn.Wire.WireInterface` and total frame size at
  `Acorn.Wire.maxWireFrameBytes`, and defines `Acorn.Wire.Handshake`,
  `Acorn.Wire.HandshakeAck`, `Acorn.Wire.StepPercept`, `Acorn.Wire.StepAction`,
  and `Acorn.Wire.SessionClose` over length-prefixed framing with magic
  `Acorn.Wire.wireMagic`.
- **Proved `Format.Exact` framing, fail-closed rejection, and session invariants:**
  `AcornContractsVerif.WireCodec` (`packages/acorn-contracts-verif/AcornContractsVerif/WireCodec.lean`, namespace `AcornVerif.WireCodec`) proves
  `Acorn.Checkpoint.Format.Exact` (both lawful round-trip and canonical
  uniqueness) and static `Acorn.Wire.maxWireFrameBytes` upper bounds for all
  framed host, agent, and opening message formats
  (`AcornVerif.WireCodec.framedHostMessageFormat_exact`,
  `AcornVerif.WireCodec.framedAgentMessageFormat_exact`,
  `AcornVerif.WireCodec.framedOpeningMessageFormat_exact`,
  `AcornVerif.WireCodec.framedHostMessageFormat_length_le`,
  `AcornVerif.WireCodec.framedAgentMessageFormat_length_le`), universal
  canonicality (`AcornVerif.WireCodec.decodeFramedExact_canonical`), universal
  fail-closed rejection of short, bad-magic, oversized, truncated, and
  inner/outer trailing-byte frames
  (`AcornVerif.WireCodec.decodeFramedExact_rejects_oversized`,
  `AcornVerif.WireCodec.decodeFramedExact_rejects_truncated`,
  `AcornVerif.WireCodec.decodeFramedExact_rejects_outerTrailing`,
  `AcornVerif.WireCodec.decodeFramedExact_rejects_innerTrailing`), and
  deterministic `Acorn.Wire.Session.step` enforcement of handshake-first
  sequencing, protocol-version and interface matching, strictly monotonic step
  indices, `Acorn.Poly.ActionMask` legality
  (`AcornVerif.WireCodec.session_enforces_legalAction`), and refusal after
  `Acorn.Wire.SessionClose`
  (`AcornVerif.WireCodec.session_refuses_after_close`).
- **Formal Tier-0 wire-conformance contract:** `AcornContracts.Wire.Conformance`
  (`packages/acorn-contracts-exec/AcornContracts/Wire/Conformance.lean`) states the formal Prop Tier-0 protocol
  conformance contracts (`Acorn.Wire.Conformance.WireCodecConforms`,
  `Acorn.Wire.Conformance.WireSessionConforms`, and
  `Acorn.Wire.Conformance.Tier0Conformance`) universally over arbitrary wire
  codec and session implementations (containing zero fixtures, zero tests, and
  zero agent runs), proved satisfied by Acorn's executed codec and session in
  `AcornContractsVerif.WireCodec` (`AcornVerif.WireCodec.acorn_tier0Conformance`).
- **Layer 0A/0C certified activations, tagged checkpoint envelope, and non-blind grid adapter:**
  `AcornContracts.Portable` (`packages/acorn-contracts-exec/AcornContracts/Portable.lean`)
  provides pure bit-deterministic IEEE-754 `{+, -, *, /}` implementations of
  `Acorn.Portable.sqrt`, `Acorn.Portable.sigmoid`, and `Acorn.Portable.tanh`
  (zero libm calls, zero new startup initializers), with Mathlib accuracy,
  finiteness, monotonicity, oddness, and range certificates in
  `AcornVerif.PortableActivationError`
  (`lean/AcornVerif/PortableActivationError.lean`: `sqrt_exact_rounded`,
  `sqrt_error`, `sqrt_mono`, `sigmoid_error`, `sigmoid_bounds`,
  `sigmoid_strict_bounds`, `tanh_error`, `tanh_bounds`, `tanh_odd`).
  `AcornContracts.Envelope`
  (`packages/acorn-contracts-exec/AcornContracts/Envelope.lean`) defines the
  self-describing tagged binary checkpoint envelope (`Acorn.Checkpoint.envelopeHeaderFormat`,
  `Acorn.Checkpoint.admittedEnvelopeHeaderFormat`,
  `Acorn.Checkpoint.envelopeFormat`, `Acorn.Checkpoint.taggedFormat`,
  `Acorn.Checkpoint.encodeEnvelope`, `Acorn.Checkpoint.decodeEnvelopeExact`)
  with `Format.filterMap` admission-by-construction, proved
  `Format.BoundedExact` (`envelopeFormat_boundedExact`,
  `taggedFormat_boundedExact`), exact roundtrip/canonicality
  (`decodeEnvelopeExact_roundtrip`, `decodeEnvelopeExact_canonical`), and
  fail-closed negative refusal theorems (`decodeEnvelopeExact_rejects_badMagic`,
  `decodeEnvelopeExact_rejects_badVersion`,
  `decodeEnvelopeExact_rejects_badSchemaTag`,
  `decodeEnvelopeExact_rejects_oversizedPayload`,
  `decodeEnvelopeExact_rejects_truncatedPayload`,
  `decodeEnvelopeExact_rejects_trailingBytes`).
  `AcornWorlds.GridAdapter`
  (`packages/acorn-worlds/AcornWorlds/GridAdapter.lean`) maps the complete
  `Acorn.Host.Observation` (all `11 × 11` local patch tiles including `kind`,
  `food`, and `deer`, `energy`, `day`, all six `Inventory` fields, and the full
  `TaskObservation` including 65-bit `Displacement`) into Layer 0A
  `Acorn.Poly.StructuredObs` / `Acorn.Poly.PolyPercept`
  (`Acorn.Host.gridStructuredObs`, `Acorn.Host.gridAdapter`,
  `Acorn.Host.gridAdapterWithReward`, `Acorn.Host.gridPolyInterface`,
  `Acorn.Host.gridWireInterface`), proved globally injective
  (`Acorn.Host.gridStructuredObs_injective`, `Acorn.Host.gridAdapter_injective`,
  `Acorn.Host.gridAdapterWithReward_injective`) and bundled with the certified
  activations and envelope codec in
  `AcornVerif.Targets.Layer0Certificates`
  (`Layer0V2SubstrateCertified`, `layer0_v2Substrate_certified`,
  `envelope_tagged_certified`).
- **Layer 0A/0C/1 Phase V2-1 trig primitives, continual-learning blocks, and non-blind Microduck adapter:**
  Building on the Layer 0 substrate with zero edits to frozen `acorn-baseline` v0,
  `AcornContracts.PortableTrig` (`packages/acorn-contracts-exec/AcornContracts/PortableTrig.lean`)
  adds pure bit-deterministic `{+, -, *, /}` implementations of `Acorn.PortableTrig.expWide64`,
  `Acorn.PortableTrig.expm1NegWide`, `Acorn.PortableTrig.sqrtWide`,
  `Acorn.PortableTrig.sincosWide`, `Acorn.PortableTrig.cos`, and `Acorn.PortableTrig.sin`
  (checked by 15 IR+C routes in `lean/AcornTools/Native/Routes/Numerics.lean` covering
  `expWide64`, `expm1NegWide`, `sqrtWideNormal`, `sqrtWide`, and the 11 trig helpers/entry
  points), alongside `Acorn.PortableTrig.sigmoidWide64` and `Acorn.PortableTrig.tanhWide64`
  (checked together with `tanhMagnitudeWide64` and the trig/exp/sqrt helpers as 13 scalar
  `WordTree` roots in `lean/AcornTools/Native/Resources/AcornCore.lean`, with global
  finite-input accuracy bounds proved in `AcornVerif.V2.DiagonalRtu`: `sigmoidWide64` `≤ 10⁻⁸`
  and `tanhWide64` `≤ 3 · 10⁻⁸`).
  `AcornWorlds.MicroduckAdapter` (`packages/acorn-worlds/AcornWorlds/MicroduckAdapter.lean`)
  maps the full Microduck sensor reading (15 joint positions, optional 15 joint speeds,
  3-axis gravity and gyro, height, policy, fallen/limp/limit flags, optional gain, optional
  64-cell depth grid, and timestamps) into `Acorn.Poly.StructuredObs` / `Acorn.Poly.PolyPercept`
  (carrying full injectivity in `Acorn.Poly.StructuredObs.tokens`, with `Acorn.Poly.StructuredObs.scalars`
  omitting policy, timestamps, and non-status-5 depth cells, and available actions currently set to
  `Acorn.Poly.ActionMask.all`) with exact action bijection (`Acorn.Host.microduckAction_roundtrip`,
  `Acorn.Host.microduckAction_poly_roundtrip`) and non-blind injectivity over 64-bit
  timestamps (`Acorn.Host.Microduck.Reading.StampsFit` / `Acorn.Host.BoundedMicroduckReading`:
  `Acorn.Host.microduckAdapter_injective`, `Acorn.Host.microduckBoundedAdapter_injective`,
  `Acorn.Host.microduckAdapterWithReward_injective`). Five standalone Layer-1 V2 primitive
  modules in `packages/acorn-primitives/AcornPrimitives/` — `AcornPrimitives.RealSwiftTd`
  (real-valued SwiftTD with off-policy current-step weighting and masked Swift-Sarsa with
  streaming *Retrace(λ)* and *TreeBackup(λ)*;
  [PAR-21](prior-art-review.md#par-21--real-valued-swifttd-and-streaming-retrace)),
  `AcornPrimitives.CompactTrunk` (unconditionally finite *RMSNorm*/`forward`/`step` over finite
  inputs, *ObGD* overshoot-bounded step scaling, nonzero `Xoshiro256` state and checkpoint refusal,
  and zero-outgoing Continual Backpropagation unit replacement;
  [PAR-22](prior-art-review.md#par-22--compact-continual-trunk)),
  `AcornPrimitives.DiagonalRtu` (linear and nonlinear complex-polar diagonal RTU with
  Cauchy-Riemann `2nd` online RTRL, Elelimy et al. Eq. 33 erratum repair, strict spectral
  contraction `r ≤ 1 - 1e-4` with finite `UnitDynamics.dgammaDNuLog`, Rung-1 `Finite32` state/weight
  checkpoints with universal non-finite refusal and collision-free tagged `EnvelopeSpec` wrappers,
  NaN-safe `applyParamUpdate` parameter retention, and Appendix E.6 instantaneous spatial-temporal
  boundary with extensional trace-independence of `SpatialTemporalBoundary.dxInstantaneous` on
  both `Acorn.DiagonalRtu.linearBackward` and `Acorn.DiagonalRtu.nonLinearBackward`;
  [PAR-23](prior-art-review.md#par-23--diagonal-real-time-recurrent-units)),
  `AcornPrimitives.LatentActionModel` (type-level mutually exclusive `OptionTrack` state
  representation for Layer-2 dispatch, non-absorbing alternating `±1/16` rank-1 `TransitionSlice`
  initialization, universal cross-action option trace decay and termination cutting, off-policy
  weighted state-value GVF updates, streaming *Retrace(λ)*/*TreeBackup(λ)* trace weights, and
  acyclic compositional GVF DAGs), and
  `AcornPrimitives.AmortizedPlanner` (unconditional positive-budget primitive Dyna planning
  backups over populated `QuerySet` slots only using
  `Acorn.V2.LatentActionModel.predictTransitionCosted`, whose Layer-1
  planning harnesses `AcornVerif.V2.ModelPlanWorlds.coupledPlannerLearner` and
  `AcornVerif.V2.ModelPlanWorlds.coupledPlannerLearnerMasked` satisfy all **8 of 8**
  `OneStream` clauses (`OneStream.oneStream`, proved in `coupledPlanner_meets_oneStream` and
  `coupledPlannerMasked_meets_oneStream`) with exact codec `resumePlannerState` roundtrip,
  constructive finite state enumeration via `plannerStateMaxBytes`, and
  `Acorn.V2.AmortizedPlanner.choose` action selection;
  [PAR-24](prior-art-review.md#par-24--latent-models-gvf-dags-and-amortized-planning)), and
  `AcornPrimitives.SmdpOptionPlanner` (30th module of `packages/acorn-primitives/`, adding
  SMDP expected-termination-discount `E[γ^τ]` option-model heads, expected policy bootstrap
  `E_{a' ~ π_o}`, and combined primitive plus SMDP option Dyna backups;
  [PAR-25](prior-art-review.md#par-25--smdp-option-model-planner-and-acorn-agent-v20-assembly)) —
  are proved in `AcornVerif.V2.RealSwiftTd`, `AcornVerif.V2.CompactTrunk`,
  `AcornVerif.V2.DiagonalRtu`, `AcornVerif.V2.ModelPlanWorlds`, and
  `AcornVerif.V2.SmdpOptionPlanner`, bundled into the live
  mission root `AcornVerif.Targets.Layer1V2Certificates` (`Layer1V2PrimitivesCertified`,
  `layer1_v2Primitives_certified`, `realSwiftTd_slice1_certified`,
  `compactTrunk_slice2_certified`, `diagonalRtu_slice3_certified`,
  `modelPlanWorlds_slice4_certified`, `smdpOptionPlanner_slice5_certified`, imported by
  `lean/AcornVerif.lean`), while the isolated Layer-2 candidate package
  `packages/acorn-agent-v2/` (six modules: `AcornAgentV2.Config`, `AcornAgentV2.Encoder`,
  `AcornAgentV2.State`, `AcornAgentV2.Backward`, `AcornAgentV2.Select`, and `AcornAgentV2.Step`)
  assembles all six primitives into `Acorn.V2.Agent.v2WireFactory` (exposed via
  `Entry.WireAgent` under `--agent v2`), proved in the Layer-2 verification modules
  indexed in [PAR-25](prior-art-review.md#par-25--smdp-option-model-planner-and-acorn-agent-v20-assembly)
  and bundled in live mission root
  `AcornVerif.Targets.AgentV2Certificates` (`AgentV2Certified`, `agentV2_certified`,
  `agentV2_mission_linked`, discharging `AcornVerif.Intent.Decisions.frame2Deliverable` via
  `AcornVerif.Intent.Implementations.frame2Implementation`), while
  `AcornVerif.Intent.Implementations.worldInterfaceImplementation`,
  `AcornVerif.Intent.Implementations.oneStreamImplementation`, and
  `AcornVerif.Intent.Implementations.streamPostconditionImplementation` discharge Contract 1,
  Contract 3, and the Mode-B stream-reward postcondition (rbeauchamp/acorn#219; scope boundaries
  and M2 capacity-rung theorems under [build and source inventory](#build-and-source-inventory))
  directly on `Acorn.V2.Agent.v2WireFactory`, pinned in
  `lean/AcornTools/AxiomPins/V2Primitives.lean`, `lean/AcornTools/AxiomPins/AcornCore.lean`,
  and `lean/AcornTools/AxiomPins/Host.lean`, anchored in `lean/AcornTools/Ownership/Core.lean`,
  `lean/AcornTools/Ownership/Host.lean`, and `lean/AcornTools/Ownership/Verif.lean`, and
  audited under `native-audit` (calibrated `acorn-primitives` and `acorn-candidate`
  `PackageBudget` ceilings in `lean/AcornTools/Native/RuntimeResources/Policy.lean`,
  re-exported by `lean/AcornTools/Native/RuntimeResources.lean`). Note that
  `AcornPrimitives.CompactTrunk`, `AcornPrimitives.R2A2CapCodec`
  (`r2a2CapEnvelopeSpec`, version `1`, `r2a2CapSchemaTag = 0xc12b68683c7751eb`,
  reusing `Acorn.CompactTrunk.xoshiroFormat`, `Acorn.CompactTrunk.bounded32Format`,
  and `Acorn.DiagonalRtu.finite32Format`, registered in `AcornOwnership.envelopeSpecs`
  with `r2a2CapEnvelopeFormat_boundedExact`, `r2a2CapEnvelope_roundtrip`,
  `r2a2CapEnvelope_canonical`, `r2a2CapEnvelope_exact`, `r2a2CapMaxEnvelopeBytes_eq`,
  `r2a2CapMaxEnvelopeBytes_le_wireEnvelope`, and
  `r2a2CapSchemaTag_distinct_from_active_v2_and_family` against
  `Acorn.V2.Agent.allActiveSchemaTags`), and `AcornAgentV2.State` (`v2Envelope_roundtrip`,
  `v2Envelope_exact`) certify tagged `Acorn.Checkpoint.EnvelopeSpec` checkpoints
  unconditionally (fitting below 2³² bytes across all legal configurations),
  `AcornPrimitives.RealSwiftTd`, `AcornPrimitives.DiagonalRtu`, and
  `AcornPrimitives.SmdpOptionPlanner` (`smdpPlannerEnvelope_certified`) certify tagged
  `Acorn.Checkpoint.EnvelopeSpec` checkpoints for dimensions fitting below 2³² bytes
  (`hFits < 2³²`), whereas `AcornPrimitives.LatentActionModel`,
  `AcornPrimitives.AmortizedPlanner`, and `AcornPrimitives.SmdpOptionPlanner` certify raw
  `Format.Exact` checkpoints unconditionally (with `AcornPrimitives.AmortizedPlanner` also
  enforcing prefix write-cursor alignment in `QuerySet` and refusing misaligned checkpoints
  at decode; `plannerStateEnvelope_certified` applies generically only where payload size
  fits within `EnvelopeSpec`, which exceeds 2³² bytes at the maximum legal `ModelConfig`).
  Every maintained `Acorn.Checkpoint.EnvelopeSpec` structurally binds its wire `schemaTag` to its
  exact `Acorn.Checkpoint.WireLayout` at the type and combinator level (Rung 1/2): `Format.BoundedExact`
  carries a config-independent, Prop-erased `WireLayout → Prop` layout predicate (including fixed
  `Interval32` bounds via `filterMapRange32_boundedExact`, `.named` field tags, `iso`/`refine`
  semantic tags, and element layouts inside `vector_boundedExact` independent of `count`, including
  `optionCount = 0`), `Acorn.Checkpoint.EnvelopeSpec.layoutExact` enforces
  `∃ l, layout = Acorn.Checkpoint.WireLayout.exact l ∧ schemaTag = Acorn.Checkpoint.schemaTagOf familyId version l`
  (proved at elaboration time via `Acorn.Checkpoint.WireLayout.SpecHash` with zero runtime layout
  ASTs or runtime hashing, making hand-picked unbound tags unrepresentable), and
  `Acorn.Checkpoint.taggedFormat_boundedExact` requires a kernel-checked `spec.layout = be.layout`
  equality proof. Unbounded canonical byte preimages are proved injective
  (`Acorn.Checkpoint.WireLayout.encode_injective` on `Acorn.Checkpoint.WireLayout.encode` and
  `Acorn.Checkpoint.schemaTagPreimage_injective` on `Acorn.Checkpoint.schemaTagPreimage`), while
  the 64-bit wire digest (`Acorn.Checkpoint.schemaTagOf` over the bottom-up SplitMix64 Merkle hash
  `Acorn.Checkpoint.WireLayout.hash`, computed directly via `Rng.hash2`/`Rng.hash3` rather than
  hashing `schemaTagPreimage` bytes) is proved single-field injective in each input holding the
  other two fixed (`Acorn.Checkpoint.schemaTagOf_inj_familyId`,
  `Acorn.Checkpoint.schemaTagOf_inj_version`, `Acorn.Checkpoint.schemaTagOf_inj_layoutHash`) and
  no-masking across arbitrary one-hole subtree replacements whenever the replacement subtree hash
  differs (`Acorn.Checkpoint.WireLayout.Ctx.hash_inj`, `Acorn.Checkpoint.schemaTagOf_ctx_ne`,
  `Acorn.Checkpoint.decodeEnvelopeExact_rejects_stale_spec`), while
  `smdpOptionModelEnvelopeSpec`, `smdpPlannerEnvelopeSpec`, and `v2EnvelopeSpec` advance to
  version `2` with unconditional fail-closed rejection of pre-`#528` v1 and legacy-layout payloads
  for every `AgentConfig` including `optionCount = 0`
  (`Acorn.V2.SmdpOptionPlanner.smdpOptionModelEnvelope_rejects_v1`,
  `Acorn.V2.SmdpOptionPlanner.smdpPlannerEnvelope_rejects_v1`, `Acorn.V2.Agent.v2Envelope_rejects_v1`,
  `Acorn.V2.Agent.v2Envelope_rejects_pre528_smdpOptionSlice`,
  `Acorn.V2.Agent.allEnvelopeSchemas_unique_and_pinned`). At the gate boundary (Rung 5),
  `ownership-audit` (`lean/AcornTools/OwnershipAudit.lean`) enumerates every `EnvelopeSpec`
  producer (including `opaque` and `axiom` declarations, forbidding `EnvelopeSpec` producers
  unconditionally in entry modules), requires registration in `AcornOwnership.envelopeSpecs` with a
  witness whose return head is `Format.BoundedExact` and whose binder-stripped body returns
  `Acorn.Checkpoint.taggedFormat_boundedExact` applied directly to that `EnvelopeSpec`, extracts each
  registered spec's literal `UInt64` `familyId` and `schemaTag` from direct
  `Acorn.Checkpoint.EnvelopeSpec.mk` construction (*AcornOwnershipAudit.extractEnvelopeSpecTagsPure*)
  and verifies across all registered `AcornOwnership.envelopeSpecs` via
  *AcornOwnershipAudit.checkEnvelopeSpecTagsPure* (proved sound by
  *AcornOwnershipAudit.checkEnvelopeSpecTagsPure_sound*) that no tag or family ID is unresolved, no
  registration or `schemaTag` is duplicated, no `schemaTag` equals its own `familyId`, and no
  `schemaTag` collides with any registered spec's `familyId`, inspects every registered witness's
  inner `Format` expression (*AcornOwnershipAudit.auditTaggedWitnessPure* and
  *AcornOwnershipAudit.checkFormatRefinedLeavesPure*) over the closed `Acorn.Checkpoint.Format` and
  `Acorn.Checkpoint.Codec` combinator subset—banning direct `Acorn.Checkpoint.Format.mk`,
  non-closed-subset codec combinators, computed eliminator type heads, and non-inductive terminal
  type heads, and refusing any unrefined `Acorn.Binary32` or `Acorn.Rng.Xoshiro256` leaf (or raw
  `Acorn.Checkpoint.binary32Codec`) unless directly gated by `Acorn.Checkpoint.Format.filterMap`
  whose filtering function reaches `Option.none` on at least one branch
  (*AcornOwnershipAudit.packCanFilterAux*, backed by `decide` self-checks
  *selfCheck_envelopeSpec_closedSubset*)—and rejects direct
  `Acorn.Checkpoint.Format.BoundedExact.mk` / `Acorn.Checkpoint.Codec.BoundedCanonical.mk`
  construction outside `AcornContracts.Codec`, `AcornContracts.Format`, `AcornContracts.Envelope`,
  and `AcornContracts.Wire.Codec`.
  Honest scope boundaries: (1) `Acorn.Checkpoint.WireLayout.hash` and `Acorn.Checkpoint.schemaTagOf`
  compress an unbounded `WireLayout` tree to a 64-bit `UInt64`, so distinct layouts can collide in
  `UInt64` by pigeonhole (no-masking propagation in `Acorn.Checkpoint.WireLayout.Ctx.hash_inj` and
  `Acorn.Checkpoint.schemaTagOf_ctx_ne` is conditional on `x₁.hash ≠ x₂.hash`, whereas concrete
  evolution inequalities such as `Acorn.V2.Agent.v2Envelope_rejects_pre528_smdpOptionSlice` and
  `Acorn.V2.Agent.allEnvelopeSchemas_unique_and_pinned` are proved unconditionally on the resulting
  64-bit tags); (2) parametric `schemaTag` binds schema and codec evolution across all
  configurations (closing `#535` before disk persistence), while distinguishing two different
  `AgentConfig` instances on the same code version whose encoded payload lengths happen to match
  remains a persistence-header responsibility for `#464` W4 / `#269`; (3) swapping two
  identically-typed, identically-ranged fields inside an unchanged `Format.map` bijection without
  changing `.named` or `iso` tags is a semantic permutation not detectable from combinator
  structure alone; and (4) *AcornOwnershipAudit.checkFormatRefinedLeavesPure* gates raw
  `Acorn.Binary32` and `Acorn.Rng.Xoshiro256` leaves and raw `Acorn.Checkpoint.binary32Codec`
  directly at the `Format` leaf level, whereas nominal structures carrying unrefined `Acorn.Binary32`
  fields decoded from `Acorn.Checkpoint.u32Codec` via `Acorn.Checkpoint.Format.map` without
  mentioning `Acorn.Binary32` as a `Format` leaf remain outside this leaf-level check and rely on
  type-level refinement and independent review.
- **Compile-time capability-locked binary pipe transport and entry point:**
  `Acorn.Host.Wire.Transport` (`lean/Acorn/Host/Wire/Transport.lean`) and
  `Entry.WireAgent` (`lean/Entry/WireAgent.lean`, executable `wire-agent`)
  communicate strictly over pre-opened standard input, standard output, and
  standard error binary streams using the total `Acorn.Host.Forever`
  (`lean/Acorn/Host/Forever.lean`) loop capability supplied by
  `Entry.Forever.unbounded` (`lean/Entry/Forever.lean`), with all four paths
  protected in `.github/CODEOWNERS`. `wire-agent` accepts no command-line
  arguments (serving the frozen `Acorn.Handcrafted` baseline), `--agent v2`
  (serving `Acorn.V2.Agent.v2WireFactory`), or `--agent r2a2cap` (serving
  `R2A2CapKernel.factory` on `Acorn.R2A2Cap.r2a2CapKernel`, i.e.,
  `Acorn.R2A2Cap.r2a2CapWireFactory`), exiting `2` on any other arguments,
  `0` on a clean `Acorn.Wire.SessionClose`, and `1` on unexpected EOF or, after
  attempting a protocol-error `Acorn.Wire.SessionClose` frame, on frame or
  protocol errors. `AcornBoundaryAudit.capabilityAllowed`,
  `AcornBoundaryAudit.wireClosureCapabilityAllowed`, and
  `AcornBoundaryAudit.importAllowed` in `lean/AcornTools/Boundary/Audit.lean`
  enforce a closed capability allowlist transitively across every non-Init
  module in the import closure of `AcornBoundaryAudit.wireSandboxOwner` (gating
  every capability identified by `AcornBoundaryAudit.isRestrictedCapability`
  across system, runtime, debug, task, mutable-reference, share-common, random,
  meta, and panic modules and prefixes), admitting only
  `AcornBoundaryAudit.wireAllowedIoNames` (`IO.getStdin`, `IO.getStdout`,
  `IO.getStderr`, `IO.FS.Stream`, `IO.FS.Stream.read`, `IO.FS.Stream.write`,
  `IO.FS.Stream.flush`, and `AcornBoundaryAudit.wireMonadIoNames`) inside
  `AcornBoundaryAudit.wireSandboxOwner`, only
  `AcornBoundaryAudit.wireMonadIoNames` inside
  `AcornBoundaryAudit.wireForeverOwner`, and zero restricted capabilities in
  `AcornBoundaryAudit.learned`, `AcornBoundaryAudit.worldIndependent`, and
  `AcornBoundaryAudit.isCandidateModule` (including
  `AcornBoundaryAudit.isAgentV2Module` / *AcornAgentV2*) modules (backed by
  universal closed-allowlist theorems over `Lean.Name`),
  while `AcornOwnership.entryUses` verifies compiled IR execution closure from
  `Entry.WireAgent` through `Acorn.Wire.Session.step`,
  `Acorn.Handcrafted.Agent.act`, `Acorn.V2.Agent.v2WireFactory`,
  `Acorn.V2.Agent.v2WireInit`, `Acorn.V2.Agent.v2WireStep`,
  `Acorn.R2A2Cap.r2a2CapKernel`, `Acorn.R2A2Cap.defaultR2A2CapOps`,
  `Acorn.R2A2Cap.mkR2A2CapFactory`, `Acorn.R2A2Cap.r2a2CapWireFactory`,
  `Acorn.R2A2Cap.r2a2CapWireInitWith`, and `Acorn.R2A2Cap.r2a2CapStepWith`.

### What Regula checks in place of Acorn's tools

Acorn's tools under `lean/AcornTools` are outside the claim, so no proof covers
them. They check a compiled declaration or the Lake configuration only where no
part of the Regula audit refuses at least the same inputs for the same modules.
Each paragraph below takes one property: what the Regula audit refuses for the
claimed modules, and what the tools check. Where the tools refuse more, the
paragraph gives an input that shows it, and that check stays.

Ordinary verification alone therefore does not refuse a project axiom, a
dependency on an axiom outside propext, Quot.sound and Classical.choice, a
compiler-trusting proof, a compiled unsafe, partial or `partial_fixpoint`
declaration outside RG1006's exempted forms (a partial recursion helper of a
terminating recursive definition, or the unsafe implementation half of a
verified compiler-generated constructor-index pair), a claimed definition whose
value mentions a panic form (RG1012), or a claimed module not elaborated as a
Lean 4 `module` file (RG1013). The Regula audit refuses each of them, and the
merge gate requires it. Run `./scripts/regula.sh` for it before proposing a
change to a Lean source.
Ordinary verification still refuses the words `axiom`, `sorry`, `unsafe`,
partial and `native_decide` in every executing and proof source, refuses
`noncomputable` in executing modules (`AcornBoundaryAudit.forbiddenAtom` and
`AcornBoundaryAudit.forbiddenAtomFor`),
restricts attributes to bare `AcornBoundaryAudit.allowedAttributes` plus
`@[specialize <ident>...]` (refusing numeric literals, qualified names,
local or scoped modifiers, and unreviewed attributes), enforces multi-package
proof/tooling isolation in compiled executing closures
(`AcornArtifacts.execPackageImportAllowed`, blocking all eleven locked
proof/tooling packages, `-verif`, \_verif, and Verif suffixes, and proof-only module
prefixes), enforces bottom-up workspace package-tier imports, pure-tier
capability lockdown (`acorn-contracts-exec`, `acorn-primitives`,
`acorn-agent-v2`, and `acorn-candidate`), and fail-closed baseline-vs-candidate isolation across
packages (`AcornModuleInventory.WorkspacePackageTier`,
`AcornBoundaryAudit.importAllowedFor`, and
`AcornBoundaryAudit.capabilityAllowedFor`), enforces `acorn-primitives`
empty-root module naming (`AcornBoundaryAudit.admitPrimitivesModuleName`),
1,500-line module sizing (`AcornBoundaryAudit.admitPrimitivesModuleLines` /
`AcornBoundaryAudit.maxPrimitivesModuleLines`), and refusal of blanket
`@[expose]` sections (`AcornBoundaryAudit.admitPrimitivesSection`), and refuses a proof hole through
the build, where a warning is an error.

**Project axioms.** RG1001 refuses an axiom declared in a claimed module. The tools
make no such check.

**Axioms that a declaration depends on.** RG1003 refuses a constant of a claimed
module with a transitive axiom outside propext, Quot.sound and Classical.choice,
and RG1005 one whose axioms exceed the standard-logical profile. Both rules
examine every public, private and generated constant—theorems, definitions and
instances—and read what each constant mentions as Lean's kernel checks it, so
an axiom that a claimed constant reaches only through an inductive type's block
counts, and new declarations cannot bypass the audit through namespace aliases
or source formatting. The tools make no such check across all claimed constants.
To complement RG1003 and RG1005, the sharded tool modules under
`lean/AcornTools/AxiomPins/*.lean` (`AcornTools.AxiomPins.Core` and its per-area
pin shards) pin the exact transitive axiom sets of selected theorems during
elaboration via a compile-time command-elaboration check
(`AcornTools.AxiomPins.verifyPins`, backed by Lean's Lean.Elab.Command and
Lean.collectAxioms) that fails the build if a shard's pin table is empty, any
pinned declaration is missing from the environment, any pinned declaration or
expected axiom is duplicated, or a declaration's sorted transitive axiom set
differs in either direction (extra unexpected axiom or missing expected axiom)
from its pinned set. Ordinary verification builds every active (non-archive),
non-deferred discovered module (excluding non-default *AcornRung1Archive* and
deferred host-app modules), all non-deferred `lean/AcornTools/AxiomPins/*.lean`
shards included, while `./scripts/verify-host-apps.sh` builds the deferred
`lean/AcornTools/AxiomPins/Viewer.lean` shard, so any drift in a pinned
dependency set fails the corresponding build; the domain shards import the
proof library and lie outside the Regula claim with the other tools.

**Proof holes and compiler-trusting proofs.** RG1002 refuses a constant that
depends on Lean's proof-hole axiom, directly or through an import, and RG1004 one
that depends on an axiom that `native_decide` or a related tactic adds. Both rules
read the transitive axiom set. The tools make no such check.

**Unsafe, partial and looping declarations.** RG1006 refuses a constant of a
claimed module that is unsafe, partial or named as a recursion helper, without
an exempted form (a partial recursion helper of a terminating recursive
definition, or the unsafe implementation half of a verified compiler-generated
constructor-index pair on Lean v4.36.0), a constant whose value mentions the
loop constructs that while and repeat compile to, or a definition or opaque
constant whose value directly mentions Lean.Order.fix (`partial_fixpoint`). The
tools make no such check of compiled declarations.
The host's loops that run until something outside the program happens, such as
the end of a stream or a stop request, iterate over an injected total capability
`Acorn.Host.Forever` (`lean/Acorn/Host/Forever.lean`), keeping all claimed
libraries free of `partial_fixpoint`. The four OS executable entry points
supply `Entry.Forever.unbounded` backed by `Entry.Forever.loopIO` in
`lean/Entry/Forever.lean` (outside the claim, governed by the boundary,
ownership and native-route audits, which verify the self tail-jump in IR and
Entry/Forever.c). The viewer's stream of live frames runs in Std's Async monad,
which runs a continuation in a task, so no such definition exists for it; it
calls Std's own loop of that monad, the one that repeat reaches there, and that
loop is part of the trusted toolchain.

**Panic forms.** RG1012 refuses any claimed definition or opaque constant whose
value mentions a panic form (panicCore, `panic`, panicWithPos,
panicWithPosWithDecl, or a non-theorem constant whose last name component
contains an exclamation mark, such as set! or get!). The tools make no such
check across compiled definitions.

**Lean 4 module files: the tools cover more.** RG1013 refuses any claimed module
whose file Lean did not elaborate as a Lean 4 `module` file. In addition,
`lean-boundary-audit source` (`AcornBoundaryAudit.inspectModuleHeaderAt`, also
wrapped for root modules by `AcornBoundaryAudit.inspectModuleHeaders`)
enforces Lean 4 `module` headers across every tracked `.lean` source in
AcornModuleInventory.allTrackedModules (covering Entry, *AcornRung1Archive* and
all `AcornTools` modules outside Regula's claim as well as all claimed
libraries, excluding `lean/lakefile.lean`) and across every tracked module of
declared local workspace packages under `packages/` without allowNonModules
overrides, refusing `meta`
imports everywhere except `AcornTools.AxiomPins.Core`'s two reviewed imports
(Lean.Elab.Command and Lean.Util.CollectAxioms) and refusing `import all`
everywhere except Init modules and Regula.Contract in executing or proof
decision registries (`AcornModuleInventory.isDecisionRegistry` or
`AcornModuleInventory.isProofDecisionRegistry`).

**Kernel replay.** `lake lint` checks every constant of the claim's cone in Lean's
kernel again from an empty environment, so a proof that the build's own kernel
check skipped is checked there. Regula's specification records a module that
added, with the kernel check skipped, a theorem of False whose name Lean marks
as internal and that nothing mentions: Regula v0.12.0's three commands passed
it, and v0.13.0 onward gives an incomplete verdict, RG2001, with the kernel's
refusal. From Regula v0.17.4 onward, kernel replay also enforces finite
per-declaration heartbeat (50,000,000) and recursion-depth (65,536) bounds with
cooperative sibling cancellation, failing closed with RG2001 incomplete and
naming the offending declaration on deterministic timeout or deep recursion
instead of stalling unboundedly. The tools make no such full-cone check, while
`scripts/profile-proof-cpu.sh` with `--replay` (`lean/AcornTools/ReplayPreflight.lean`)
provides a fast, read-only local per-module preflight using those same bounds.

**Native replacements: the tools refuse more.** Regula v0.17.4's RG1011 refuses
any claimed declaration carrying an unexempted replacement attribute
(implemented\_by) or `extern` attribute, any claimed definition with an
initializer attribute (init or builtin\_init), and any exported (global or
scoped) csimp entry registered in a claimed module whose theorem is not declared
in any claimed module; only the verified safe half of a compiler-generated
constructor-index pair is exempt. The theorem inventory (`AcornTheoremCount.inventory`, loading admitted closures
through `AcornTools.Artifacts`) refuses each
declaration of a module of Acorn, AcornVerif, NativeApp, AcornDocument, Entry,
declared local workspace packages under `packages/` (classified by
`AcornTheoremCount.TheoremBucket` across *AcornContracts*, *AcornContractsVerif*,
*AcornWorlds*, *AcornPrimitives*, *AcornCandidate*, and *AcornAgentV2*),
or (in `ownership-audit host-apps`) AcornViewer and AcornMicroduck
that carries a replacement attribute or an extern attribute, whatever reaches it
and whatever is proved about it, except that same verified compiler-generated
constructor-index replacement that Lean v4.36.0 emits for every safe, non-Prop,
non-builtin inductive type whose constructor count is not one
(`AcornTheoremCount.isCompilerCtorIdx`, matching Lean v4.36.0's
Lean/Meta/Constructions/CtorIdx.lean, lines 40 to 141, and Regula v0.17.4's
structural check Regula.Load.ctorIdxFormOf and Regula.Closed.Tables.ctorIdxPair
on the pair and its toolchain constructor-tag helper). Because Entry lies
outside the Regula claim, the theorem inventory refuses more than RG1011 by
covering Entry as well; source admission also refuses those attributes as words
in every executing and proof source. This check runs once, in the theorem
inventory. A copy in the compiled boundary admission would repeat the same
predicate for a subset of the same modules in the same command,
`./scripts/verify.sh`.

**Reach of each entry: the tools refuse more.** The ownership audit follows the
compiler's intermediate code from the entry point of each executable, the tool
executables among them. It refuses an extern or a proof hole in a maintained
module on the way, and requires that the entry reaches each definition that
`entryUses` lists for it, the claimed entry function first. Regula examines no
compiled code.

**Module inventory: the tools refuse more.** The Lake configuration sets
`roots := #[]` on its libraries, constructs explicit per-module globs solely
from Git-tracked regular `.lean` files below `lean/`, and admits every declared
executable's root module against that same tracked regular-file inventory
during configuration elaboration and target discovery. A new tracked source
below Acorn, AcornVerif or NativeApp is therefore assigned to its owning library
among the seven non-tool libraries (the five default/entry libraries Acorn,
AcornVerif, NativeApp, AcornDocument and Entry, plus the two non-default
host-app libraries AcornViewer and AcornMicroduck), Regula's hot or host-app
claim covers it, and Acorn's boundary predicates class it by its name; under
the local-checkout conditions stated in
[build and source inventory](#build-and-source-inventory) (no direct
out-of-wrapper Lake reconfiguration across a stage/unstage transition leaving a
stale cached `lakefile.olean` in `.lake/config`, no untracked `.gitattributes`
or local Git conversion filter altering `git diff HEAD` working-tree bytes, and
with ambient `package-overrides.json`, non-regular or symlinked `.lake`
destinations, an untracked `lakefile.toml` inside `lean/` during
`scripts/regula.sh` or `regula-host-apps`, and an untracked nested `.git` directory inside `lean/`
refused fail-closed), untracked files on disk are neither assigned to
libraries nor buildable as library modules or executable roots. The tools keep no written
list of those application modules. A new tracked source below
`lean/AcornTools` is a module of a tool library outside the claim, and a tracked
source below *lean/AcornRung1Archive/* is a frozen archive module of the
non-default *AcornRung1Archive* library outside the claim and excluded from hot
builds: ownership admission (`AcornOwnershipAudit.sources`) enumerates tracked
regular `.lean` files from Git (`AcornModuleInventory.allTrackedModules`) and
requires each tracked source outside the seven non-tool libraries assigned from
tracked modules (Acorn, AcornVerif, NativeApp, AcornDocument, Entry, AcornViewer
and AcornMicroduck, admitted by `AcornModuleInventory.libraryModule`) to be
admitted either by `AcornModuleInventory.isToolingModule` (Bootstrap or a module
under `AcornTools`) or by `AcornModuleInventory.isArchiveModule`
(*AcornRung1Archive*), with all three classes pairwise disjoint and at least one
tooling module discovered, before returning only the active (non-archive)
modules for ordinary verification. A tracked
source below `lean/` that no library has is outside the claim unless a claimed
module imports it: the same requirement refuses it, and Lake refuses the build
request for a module that no library has.

**Executable inventory: the tools refuse more.** Ownership admission refuses a Lake
executable whose target name and root module are not a pair of `executables`,
and a listed pair that Lake does not have. It also requires that a module
declares `main` exactly when it is the root module of an executable or is
Bootstrap, the interpreted build launcher. `lean/AcornTools/Ownership.lean`
exposes `executables` via `@[expose]` while
aggregating `anchors`, `entryUses`, and `AcornOwnership.envelopeSpecs` across domain shards in
`lean/AcornTools/Ownership/*.lean` (checked fail-closed for shard completeness
via `AcornModuleInventory.checkShardsCoveredPure` in
`lean/AcornTools/OwnershipAudit.lean`, which merges root `lean/` modules with
all declared local workspace packages — failing closed on module collisions,
unsupported tooling/archive modules, or on-disk allowlisted packages absent
from `lean/lake-manifest.json` — and checks anchors, entry contracts,
decision registrations, and layout-bound `EnvelopeSpec` registrations against
executing maintained and entry modules across the merged workspace). Likewise,
`lean/AcornTools/Boundary/Departures.lean` separates the blessed core register
(`lean/AcornTools/Boundary/Departures/Blessed.lean`) from candidate departure
manifests (`lean/AcornTools/Boundary/Departures/Candidates.lean`), checking
shard completeness via `AcornModuleInventory.checkShardsCoveredPure` in
`AcornDepartureAudit.checkWith` (wrapped by `AcornDepartureAudit.check`) and
merging root and declared local executing workspace packages
(`AcornDepartureAudit.mergeMaintainedPackages`,
`AcornDepartureAudit.checkLocalPackagesCovered`, and
`AcornDepartureAudit.checkQuarantineInventory`) so quarantine
(`Acorn.Handcrafted`) inventory checks span the full executing workspace. The
`executables` list is also the Lean owner of the executable names that the build
order and `corpus-audit` read.

**Active-root orphan-module gate.** Every hot Lean file in Acorn must be reachable from a real
executable, specification, target, decision registry, or axiom-pin root—never dead weight sitting
unwired on disk or hidden behind an umbrella re-export barrel—so pull requests cannot silently grow
compile and verification cost without serving the mission. In Stage 1 (before builds start, inside
both `ownership-audit source` and *admitAndBuild* in `lean/AcornTools/Gate.lean`),
`AcornOwnershipAudit.checkSourceReachability` (`lean/AcornTools/OwnershipSource.lean`) validates
`packages/` and `lean/lake-manifest.json`, parses the direct imports of every hot workspace module
with Lean's own header parser, verifies `AcornTools.AxiomPins` shard completeness against
`AcornModuleInventory.registeredAxiomPinShards` via `AcornModuleInventory.checkShardsCoveredPure`,
and runs the pure reachability check `AcornOwnershipAudit.checkActiveRootReachabilityPure` with zero
per-module allowlist exceptions. In Stage 2 (`ownership-audit compiled`, `ownership-audit complete`,
and `ownership-audit host-apps` in `lean/AcornTools/OwnershipAudit.lean`), `AcornTools.AxiomPins`
shard completeness is re-checked and the exact same pure reachability check re-runs over verified
compiled imports for all hot modules (excluding archive and deferred host-app modules so
`scripts/verify-host-apps.sh` raises no false positives on deferred Viewer or Microduck files).
Twelve umbrella and pure re-export barrels—defined in `AcornModuleInventory.umbrellaBarrels`
(`AcornModuleInventory.hotBarrelRoots`, shared with `lean/AcornTools/UnusedImports.lean`, plus the
five local package roots in `AcornModuleInventory.packageRootBarrels`)—are excluded from both active
roots and graph traversal so importing an orphan through a barrel never hides it. Active roots
(`AcornOwnershipAudit.isActiveRoot`) are strictly closed: non-deferred executable roots (`Bootstrap`
and `AcornOwnership.executables`), the closed six-module `AcornOwnershipAudit.activeIntentRoots`
list, modules under `lean/AcornVerif/Targets/`, `AcornVerif.ChallengeBoard`,
`AcornModuleInventory.hotReflectionPinModules` (also shared with
`lean/AcornTools/UnusedImports.lean`), and non-deferred Regula decision registries
(`AcornModuleInventory.isDecisionRegistry` and `AcornModuleInventory.isProofDecisionRegistry`), with
Stage-2 *checkDecisionRegistryCoveragePure* in `lean/AcornTools/OwnershipAudit.lean` refusing any active
decision registry that registers zero admitted *Regula.RegisteredDecision* theorems or any active
proof decision registry that declares zero admitted *Regula.ExecutableContract* theorems.

**Decision registrations.** The ownership audit requires a contract with a kind for
each registered decision function whose result is not `Decidable`, as stated
above, and counts only a contract about the whole function whose condition
applies its kind to that function (`lean/AcornTools/OwnershipAudit.lean`). Its
subject (wholeFunction) must be a constant instantiated solely with the arguments
its type takes implicitly, rejecting explicit applications such as `f x₀`. Its
condition (appliesKind) accepts only two closed forms for Regula.Decides,
Regula.DecidesSoundly and Regula.DecidesCompletely: `K accepts spec` lacking the
final explicit argument (which the contract supplies with the implementation), or
`fun g => K accepts spec t` whose final explicit argument mentions the bound
variable; any other form, such as `fun _ => K accepts spec id`, which ignores its
argument and decides the identity function, does not count. Regula reads no
registration.

Regula has no rule for the import layers of the learned-only boundary, the
capability owners, source syntax admission, the departures register, native
admission, cross-package declaration-name collision checking, unused/duplicate
direct-import checking, active-root orphan-module checking, the corpus checks or
the required proof links. Those checks are Acorn's own.

## Review protocol and the rule on runs

Two of Acorn's rules are written rules. No check of the gate, of Regula or of
GitHub executes either, and both are accepted risk in Acorn's trusted base.

The first is the [review protocol](review-protocol.md), which
says which review a pull request gets, who assigns its referee or reviewer,
what the report, the short review or the validation pipeline's review holds
and when work is complete. The gate establishes that the
proofs of a change are sound and that its checks pass on a commit. It
establishes nothing about whether a theorem states what its pull request
claims, which the referee reads, nothing about whether a referee or a
reviewer was assigned as the protocol requires, and nothing about whether a
pull request passed the maintainers' validation pipeline. The trace of the
protocol is the pull request itself: for a referee's review (required on every
claim-of-result pull request and specification change, with two independent
blind referees on a claim of discovery) or a short review (required on an
ordinary change that did not pass the maintainers' validation pipeline), the
comment that records the assignment and each referee's report or short review;
for an ordinary change claiming no scientific, challenge, or
specification-contract result that passed the maintainers' validation pipeline,
the pipeline's generated pull request body appendix and green exact-head hosted
CI (retained across clean, conflict-free, patch-equivalent rebases onto main
with passing `./scripts/gate.sh` and green exact-head hosted CI), with no
separate manual assignment comment or standalone essay required. One GitHub
account serves the owner and the organization's agents, so under individual
maintainer-led assignment GitHub does not show that the agent that assigned a
referee or a reviewer is another than the one that did the work; the
assignment comment states who assigned.
Unedited means that a posting withholds nothing but a security
vulnerability's details and private material, which is a private path, a
private record or personal data, each withheld part of private material
marked as withheld with its kind; each finding's existence, the verdict and
what was done about each finding stay on the pull request.
Under the single-maintainer interim provision, while Acorn has one human
maintainer, a truthful assignment comment for a referee's review or a short
review can instead record the owner's standing designation of the reviewer
configured for the maintainers' validation pipeline, reading the pull request
standalone in an independent fresh session as that review requires, and the
exact head commit without identifying a separate per-PR assigning agent,
alongside its unedited exact-head report or short review. The protocol prohibits
same-session self-review (disqualifying any session used for author-side review,
advice, writing or fixing while permitting fresh review sessions to re-read
after findings issued strictly in the designated referee or reviewer role),
falls back to another independent fresh session or an uninvolved person under
the general rule when a review session is disqualified, and retires that use of
the designation once Acorn has more than one human maintainer. No check enforces
that a pull request passed the validation pipeline, patch-equivalence across a
clean rebase, absence of material post-pipeline claim edits, fresh-session
separation, designated-role vs. author-side advice, multi-maintainer
retirement, or which findings still block after a review's third round, leaving
those checks—along with minor wording inaccuracies in pipeline-generated
descriptions on ordinary non-claim pull requests—as accepted risk in the
written protocol. A
referee or a reviewer can be wrong, and two referees can both be wrong. An
author's own account of a goal that changed while the work was done is
something the protocol cannot check, since a referee sees the pull request and
not how it was produced; the referee's reading of the work is what can catch
it (a risk the owner allowed on 2026-11-20). A short
review must state the three things it checked; that
its three lines were written after reading, and not copied as a formula, is
something no rule can see. Whom the rule of
assignment admits as a referee or a reviewer for work that a person did with
no model is the
maintainers' call. A change to what the protocol requires, allows or rules
out merges only once the owner has confirmed it, and no check enforces that
either: [CODEOWNERS](../.github/CODEOWNERS) names `docs/review-protocol.md`,
`CONTRIBUTING.md`, `AGENTS.md`, `.agents/`, and the other trusted-base and
governance paths it lists, so GitHub requests the owner's review on a
ready-for-review pull request opened under another account that changes them
(not on a draft pull request until marked ready, and not on a pull request
opened under the owner's own account), but naming a path there does not by
itself enforce owner confirmation. A referee's report or short review counts
only for the commit, title and description it read, while a pipeline-passed
ordinary change retains the validation pipeline's review only across verified
patch-equivalent clean rebases and absent material post-pipeline claim edits;
GitHub lets a title or a description be edited at any time, so confirming those
conditions at merge rests on the maintainers' reading. A finding that discloses a security
vulnerability is reported, answered and ruled on by the private route and
only named as open or closed on the pull request; that it is closed before a
merge is likewise checked by no tool.

The second is the rule on runs
([what counts as a run](../CONTRIBUTING.md#what-counts-as-a-run)): stepping
the agent or one of its learners over a sequence of percepts is a run by
whatever means, and every pull request lists the computations made on the
agent, with the parts that section gives for each entry. No cheap executable guard exists for an evaluation
made in a scratch file or on a contributor's machine, since nothing of it need
reach the pull request. The rule's trace is the list in the pull request's
description, which rests on its author's account and which the referee or
reviewer reads against the change.

## Documentation checks

This guide and the other documents under `docs/` are maintained directly as
plain Markdown and checked inside `./scripts/verify.sh` (via
`ownership-audit complete`) by `AcornCorpus.prepare` and
`AcornCorpus.verifyPrepared` (`lean/AcornTools/Corpus/Audit.lean`, wrapped by
`AcornCorpus.check` for standalone `corpus-audit`), while `docs/viewer-ux.md` (including its
Appendix A constants table via `AcornBrowserAudit.check`) and full compiled
host-app symbol admission are checked by `viewer-audit`
(`lean/AcornTools/ViewerAudit.lean`) in `./scripts/verify-host-apps.sh`. To run
the hot corpus audit standalone from the repository root after building
`corpus-audit`:

```sh
./scripts/lean.sh build corpus-audit
lean/.lake/build/bin/corpus-audit
```

Inline backticked path claims under the checked source and infrastructure
prefixes (`lean/`, `packages/`, `scripts/`, and retired top-level prefixes; not `docs/` or
root files) are checked against Git's tracked inventory (`AcornDocument.check`
in `lean/AcornTools/Corpus/Documents.lean`), inline backticked Lean declaration
and module references outside fenced code blocks are resolved against the
compiled active `lean/` environment and declared local workspace package
modules (excluding `.lake` build trees under allowlisted local workspace
packages in `AcornCorpus.check`, resolving both `"git"` and allowlisted local
`"path"` manifest dependencies in `AcornDocument.symbols` through
`AcornArtifacts.validateManifestLayout`, plus parsed deferred host-app sources in
hot `corpus-audit`, while `viewer-audit` checks compiled host-app modules over
`lean/`),
tracked *lean/AcornRung1Archive/* source declarations, and
`AcornDocument.externalSymbols`, and the pinned mutation-audit digests and
checksums in this guide and `docs/frontier.md` are checked against
`NativeApp.AuditArm` by `AcornPinAudit.check`
(`lean/AcornTools/Corpus/Pins.lean`). Printed theorem statements in fenced code
blocks, prose counts, and whether the prose describes each referenced owner
faithfully remain review obligations.

## Mutation diagnostics

**Pinned digest: `0x28c98382d02dbf12`**

In work on a change, the command below is run only on the owner's authorization
for that run.

```sh
lean/.lake/build/bin/acorn-core audit --expect 0x28c98382d02dbf12
```

The expected digest has one form, `0x` and exactly sixteen lowercase hexadecimal digits:
it is a hash identifier, not a number, so it is not read as a command-line number and
digit-only text such as `10` is refused.
Paired checksum `68e84d568d55f8ad`. The deployed arm runs the ranked profile
with the declared D6 exploration rate. `NativeApp.AuditArm.executeCampaign` runs
the `annealed` incumbent arm with `NativeApp.AuditArm.construction`'s
spatial-subtask profile via `AgentConstruction.runCampaign` without telemetry or
checkpoint authority, while the declared and differential arms traverse the
ordinary public native campaign. The optional ./scripts/verify.sh diagnostics
command runs all three fixed arms under the same deadline. All three pins record
the published generate-and-test tester and task-reading generator (PAR-11, D7),
off-policy option learning (PAR-17) and option expectation models with planning under
the current values (PAR-13, PAR-14). Every pin also records persistent exploration by whichever layer
selects the action, a run interrupting the option whose draw began it and closing its
meta span there (PAR-8, D3);
the declared-rate and differential pins also record the stable, sign-correct
reward-respecting subtasks, assigned at every free decision boundary, and the
declared-rate dynamics decision. The fixed audit arms
are compared through these paired digests. Run these optional diagnostics when
investigating a dynamics change, and in work on a change only on the owner's
authorization for that run: they are not on the closed list that
[running a program](../CONTRIBUTING.md#running-a-program) points to.

## Checkpoint admission

Format 21 holds the exact image of the agent:
every field of its temporal state, the option models, primitive credit, the rate schedule
and every process-local reference included. Every earlier format is refused
(*AcornVerif.CurrentCheckpoint.previous_generation_unloaded*). Format 20 stores, after
each option slot's trajectory, that option's off-policy questions, which the agent no longer
holds (PAR-18, retired). Format 19 has the layout of format 20, but its weights were placed by
the hashes that read their first two words only through their XOR, so a saved weight can sit
at the slot of another feature. Load checks dimensions,
identifiers, criterion and step order
in the header, then reads the image with every stored word in its own domain, every
learner through the check of its invariant and the agent's two invariants. An incompatible
image is refused and writes to that file are disabled. Loading the bytes that a save of a
state writes returns that state, for every state of the resumable construction
(*AcornVerif.CurrentCheckpoint.load_saved*). The world restarts, and the host begins a
new session of the predictive-agreement evaluator. Filesystem persistence relies on the narrow C file-sync helper (`lean/os/checkpoint-sync.c`), native IO, and the operating system (`Acorn.Checkpoint.Store.save` in `lean/Acorn/Host/Checkpoint/IO.lean`). `Store.save` admits only supported profiles within `maximumBytes`, reserves an exclusive temporary file `.oak-{pid}-{seq}.tmp` up to 64 retries via mutex-serialized sequence numbers (applying owner-only `0600` rights via `Acorn.Checkpoint.checkpointFileRights` before writing bytes, and assuming stable parent directories and temporary names against external mutation, with concurrent writers resolving last-rename-wins and no compare-and-swap guarantee), writes and flushes the buffer, and reports success only after three steps in order: invoking `checkpoint-sync file` (with `stdin := .null` and O_NONBLOCK alongside `O_NOFOLLOW | O_CLOEXEC` in `lean/os/checkpoint-sync.c` so readerless FIFOs fail before fstat) on the complete temporary file, renaming it onto the destination (failures before or during rename trigger best-effort removal of the reserved temporary file without replacing the original error and rethrow without inspecting or restoring the destination: failures before rename never touch the destination under the stable-path assumption, whereas a rename error leaves the destination untouched only where the filesystem guarantees that the failed rename did not take effect, because a filesystem can report an error after performing the rename; cleanup ends once rename succeeds, after which the temporary path no longer names this writer's file, so directory-sync failure attempts no temporary removal), and invoking `checkpoint-sync directory` on `destination.parent.getD "."` (since `Acorn.Checkpoint.temporaryPath` extends the destination filename, the rename's entry lies in the destination's parent, or in the inherited working directory when the destination has no separator). Where each sync reaches permanent storage, ordering temporary-file sync before rename keeps an image whose bytes are not yet there from being named by the destination and ordering directory sync before the report keeps the report from preceding the entry, so a power loss at any earlier point leaves no report and leaves the destination naming either the previous image or the new complete one.

Each sync establishes what the platform's own documentation says of the call `checkpoint-sync` makes, and only that. On Apple platforms, the build requires F\_FULLFSYNC in `<fcntl.h>`. macOS fsync(2) states that fsync moves data from the host to the drive, which may hold it and lose it on power loss, whereas fcntl(2) states that F\_FULLFSYNC does the same as fsync and "then asks the drive to flush all buffered data to the permanent storage device" (naming HFS, MS-DOS (FAT), UDF, and APFS as implementing it and listing no error for it). A successful save establishes only that those flush requests succeeded when F\_FULLFSYNC actually succeeded for both the file and the directory, not proof that the drive persisted the bytes to permanent storage; moreover, because `checkpoint-sync` ignores warning-write failures and requestSync suppresses stderr-forwarding errors, a silent fallback to fsync can succeed without a visible warning, so absence of stderr output does not identify which sync path ran. Moreover, the macOS manuals do not discuss directories apart from files; that a directory sync covers its entries is inferred from fsync(2)'s "all modified data and attributes". On a macOS filesystem lacking F\_FULLFSYNC, `lean/os/checkpoint-sync.c` falls back to fsync on ENOTTY, ENOTSUP, or EINVAL and prints a stderr warning forwarded by requestSync (failing to print the warning does not change that success); in XNU (`bsd/kern/kern_descrip.c`, `xnu-12377.121.6`, lines 3978–3987, error-code check at lines 3982–3983), that same error-code triple promotes F\_BARRIERFSYNC to F\_FULLFSYNC rather than failing unsupported filesystems directly. A success then establishes only what fsync(2) states—that the data reached the drive, which can lose it or write it out of order on power loss—and losing both this save and the replaced image is accepted risk on such a filesystem in exchange for keeping a save that a refusal would discard; every other F\_FULLFSYNC error, EIO included, fails the save. On every other platform, `checkpoint-sync` invokes fsync directly and fails on any error. Linux fsync(2) states that the transfer "includes writing through or flushing a disk cache if present", that the directory entry requires an explicit fsync of the directory, and that older kernels and lesser-used filesystems do not know how to flush disk caches. POSIX leaves the nature of the fsync transfer implementation-defined, so elsewhere a successful fsync establishes only what that operating system documents, and a filesystem whose fsync does not flush the disk cache stops at the drive as below.

Where a sync stops at the drive (the macOS fsync fallback, or a Linux or other filesystem that does not flush the disk cache) or a drive ignores or misreports a flush (fcntl(2) notes certain FireWire drives, which no software here can detect), the sync order does not order what reaches permanent storage: macOS fsync(2) states that the drive "may also re-order the data so that later writes may be present, while earlier writes are not", so a power loss before or after a successful report can leave the destination naming an incomplete image with the replaced image gone (losing both the previous save and this one), and not every incomplete image need raise a load error because frame checksums detect accidental mutation only and body completeness rests on image admission (`lean/Acorn/Host/Checkpoint/Frame.lean`). A failed directory sync fails the save after rename has already pointed the destination at the new complete image with durability unconfirmed. No report covers these accepted risks: non-flushing filesystems and drives that ignore or misreport a flush; entries of parent directories above the destination's parent directory, which are not synced so power loss soon after creating them can lose them and the checkpoint with them; and crash-atomic rename, which is assumed of the filesystem. On the read side, `Acorn.Checkpoint.readBounded` checks symlinkMetadata with `Acorn.Checkpoint.admitCheckpointFileType` (refusing symlinks, directories, and special files before opening) and readChunks reads `min (remaining + 1) 65536` bytes per call up to `maximumBytes + 1` (continuing short reads to EOF and failing oversized inputs without trusting a file-supplied length), `Acorn.Checkpoint.loadFile` invokes `Acorn.Checkpoint.resume`, and `Acorn.Checkpoint.Store.hooks` maps `.noFileOrDirectory` to `.missing` and every other load error to `.refused` (disabling writes through `Acorn.Host.WritableCheckpoint.admit` while save errors remain visible to the runner's failure counter).

## Viewer ownership boundaries

The viewer observes telemetry and supervises process lifecycle. Only a stop
request enters the core, at an attempt boundary. Source/compiled ownership
prevents learned code from reaching host control. Browser numeric and lifecycle
contracts have executable owners and generated bytes; see
[the viewer specification](viewer-ux.md).
Predictive agreement compares forecasts with settled finite returns within the
current process. Incomplete horizons and unavailable state are reported as unknown.

Every lifecycle decision the supervisor makes about the core process and the run's published state
is made by one pure step, `Acorn.Host.Viewer.Supervision`, except the actor's pre-launch check of
the ranked core's executable file below: a closed state, the events the native
actor `Acorn.Host.Viewer.Supervisor` hands it, and one step per event or per outcome of the call
it waits for, which returns the next state and the effects to perform. The actor reads the
world, performs the effects in order and then the call, and hands the call's outcome back before
it reads anything else; it is effects, with no theorem of its own. Each serving turn
(`Acorn.Host.Viewer.Supervisor.step`) reads, while nothing is pending: the identity a
process reported, at most one queued command, the process slot, the identity again, so that a
reaped process's last report is attributed before any launch or archival, and then a tick; a
closing turn (`Supervisor.closeTurn` in `lean/Acorn/Host/Viewer/Supervisor.lean`) takes no
command from the queue and closes the command mailbox. The state the step returns is stored before its effects run, so a native error that
stops the effects after it leaves that state, and the next turn goes on from it, as a restarted
viewer goes on from the state file. A supervision is sealed by
its run from its start, and every state a run reaches keeps one invariant
(`Acorn.Host.Viewer.Ran.invariant`): a run directory that moved with no replacement owned is
never acted on again (`Acorn.Host.Viewer.Supervision.retired_untouched`), a configuration that
disables Clear never archives (`Acorn.Host.Viewer.Supervision.clear_disabled`), a closing viewer
starts nothing (`Acorn.Host.Viewer.Supervision.closing_starts_nothing`), and a spawn waits on a
durable state that records its launch (`Acorn.Host.Viewer.Supervision.spawn_recorded`). A spawn
follows only the successful write of that state, takes the generation one above the last, and
only when the lifecycle is idle, intends to run, has no Clear pending and its restart budget
admits a launch at that instant (`Acorn.Host.Viewer.Core.resume_launch`); no event and no other
outcome reserves a generation or waits to spawn (`Acorn.Host.Viewer.Core.step_calm`,
`Acorn.Host.Viewer.Core.resume_calm`). A Stop winds a live process up whether or not its intent
is saved (`Acorn.Host.Viewer.Core.stop_winds_up`); a core's exit never closes the viewer,
which closes at a later tick that the actor hands after it attributes the identity the core's
readers delivered (`Acorn.Host.Viewer.Core.step_finished_defers_close`); every lifecycle
value with an exhausted restart budget intends to stay stopped
(`Acorn.Host.Viewer.Lifecycle.exhausted_stopped`), and the published control reasons retain
the capped cause and explain giving up after three failed starts
(`Acorn.Host.Viewer.controlTelemetry_reasons`); Clear
installs a run other than the one it retires (`Acorn.Host.Viewer.Core.replaced_identity`);
the instants recorded by steps and outcomes do not go back, whatever the clock reads
(`Acorn.Host.Viewer.Core.instant_later`, `Acorn.Host.Viewer.Core.step_last`,
`Acorn.Host.Viewer.Core.resume_last`); and
every result first installs its own lifecycle and settles its server-held lifecycle state and
detail from it (`Acorn.Host.Viewer.Stepped.effects_settle`, applied through
`Acorn.Host.Viewer.Broadcast.settle`). The operating system's process, signal and wait
semantics, the file system's durability, the Lean runtime's IO, mutexes and clock, the identity
a core reports, the actor's mapping of each effect and call to the native operation it names, and
its pre-launch check of the ranked core's file remain the trusted base.

The viewer's supervisor starts its child, the core or the command `--cmd` names, only on an
explicit act: the `--start` flag, a Start on the viewer's control endpoint, which the page's Start
button sends, or a state file whose running intent an earlier Start set while the supervisor's
child was the child this launch starts. The viewer starts two other processes outside the
supervisor, neither of them a learner: a relay of its standard input under `--control-stdin`, and
the system's opener for the page under `--open-browser`. The state the bootstrap builds when the
run directory holds no state file intends to stay stopped
(`Acorn.Host.Viewer.PersistedState.unstarted`). For every Clear configuration, every durable
state that intends to stay stopped, and every state reached from the start on it by steps on
events that hold no operator's Start and by outcomes of the pending calls: the lifecycle admits no
reservation at any instant and intends to stop, and the call the state waits for, if any, is no
spawn and writes no state that intends to run
(`Acorn.Host.Viewer.Reached.stopped_spawns_nothing`;
`Acorn.Host.Viewer.Reached.unstarted_spawns_nothing` states it for the state built with no
state file). The relation these statements are about covers one supervisor's lifetime: one start,
its steps on events and the outcomes of its pending calls. It ends with that viewer; it reads no
state file and starts no second viewer. The states it reaches are the states of a run and no
others (`Acorn.Host.Viewer.Reached.ran`, `Acorn.Host.Viewer.Ran.reached`). The
statement is not empty: from the start on every durable state that admits a launch, there are
events that hold a Start and a state reached by them that waits to spawn the first generation
(`Acorn.Host.Viewer.Core.start_spawns`). That is a statement of existence, whose witness has
every call between the Start and the spawn succeed; a Start whose intent cannot be written reaches
no spawn. The state built with no state file admits a launch for every seed within the browser's
integers (`Acorn.Host.Viewer.Core.unstarted_launch`), and the typed control projection
(`Acorn.Host.Viewer.controlTelemetry`) of the start on that state says the run is desired
stopped and actually stopped (`Acorn.Host.Viewer.Core.start_control`).

A state file is decoded only when it is a JSON object that holds the six members of the state,
each admitted, and beside them at most a schema version and a child record; any other is refused.
Two things then decide whether the intent it records is kept. The first is the version: the
natural number that the `schema_version` member spells in decimal digits alone, of any size
(`Acorn.Host.Viewer.stateVersion`). A member that is absent, or that is spelled any other
way, as a string or as a number with a sign, a fraction or an exponent such as `3e0`, is no
readable version and marks an earlier version's file. Every state the decoder returns for a state
file whose schema version does not read as the current one intends to stay stopped
(`Acorn.Host.Viewer.PersistedState.decode_earlier`), and the statement above holds of the
supervisor started from a state that was successfully decoded from an earlier version's file
(`Acorn.Host.Viewer.Reached.earlier_spawns_nothing`). Before the file carried a version, the
viewer wrote a running intent in it when it found no file, with no Start, so such a file cannot
show that a Start set its intent. For a file that names another natural number the decoder returns
an error (`Acorn.Host.Viewer.PersistedState.decode_other`), and so it does for a file whose
schema version is a number whose digits spell two to the power 64 or more
(`Acorn.Host.Viewer.PersistedState.decode_wide`).

The second is the child. With every state it saves, a viewer writes the record of the child its
supervisor would start (`Acorn.Host.Viewer.childRecord`): the executable's path, its length
in bytes, the 64-bit FNV-1a digest of every byte of the file
(`Acorn.Host.Viewer.fileDigest`), and the argument vector at a reference launch. One action
reads the file at that path, its length and its digest, and a file that cannot be read whole gives
no record; the bootstrap reads it with that action when the viewer starts. A launch under `--cmd`
has
no record, because the process a shell starts for a command depends on the working directory, the
environment and the files the command names. The decoder returns a running intent only for a file
that names the current version and the record of the launch that reads it, which must have one
(`Acorn.Host.Viewer.PersistedState.decode_running`). Every state it returns to a launch with
no record, or with another record than the file names, intends to stay stopped
(`Acorn.Host.Viewer.PersistedState.decode_unbound`), and the statement above holds of the
supervisor started from such a state (`Acorn.Host.Viewer.Reached.unbound_spawns_nothing`).
So a running intent saved while the supervisor's child was one process is not taken as a Start for
another: a Start given under a fixed command does not start the ranked core at a later launch, and
neither does one given for a core at another path, of another length or content, or with
other arguments. Sameness is equality of the two records and no more. This part is read from the
code and not proved: before the ranked core is started, the first time and at every restart, the
actor reads the executable's file again by the same action and compares its length and digest
(`Acorn.Host.Viewer.ProgramReading`) with what the viewer read when it started, whether or not
the state file can hold the record. It does so once, before the launch is recorded: a refusal
there writes nothing and spawns nothing, so the saved state is exactly as it was before the
refusal: no new mark of a started process and no agent epoch spent. A run that had already started
a process keeps that mark, and the running intent that a Start saved before the launch was checked
stays as saved. The run is shown stopped with
the reason. No process could have been created on that path. After a launch is recorded the actor
spawns with no further reading, so no refusal of this kind follows the record: a file replaced
before that reading is refused, and one replaced after it, before the launch record or after it,
is not seen and is started, which is the first of the limits named below. The reason of a
refusal is shown in the page and printed on the viewer's standard
error, and it tells three cases apart, each with what clears it: the program differs from what
this viewer read when it started, and starting the viewer again records it as it is now; the
program cannot be read now, and the refusal clears in this viewer when the file can be read again
with the same content, while starting the viewer again does not help as long as it stays
unreadable; the program could not be read when the viewer started, and starting the viewer again
when it can be read clears it. A fixed command is written and spawned with no reading: a Start
under `--cmd` is an explicit act for that command line as given, and it covers the restarts of
the command by the viewer that received the Start, whatever program the command designates when
each restart is made, so a program replaced under that command line between a Start and a restart
is run by the restart. Where a launcher passes `--cmd` with a command that names the core, a Start
is an explicit act for a learner and its restarts are covered by that act. For the ranked core
three things are
assumed and not compared: the interval between that reading and the operating system starting the
program, in which the launch is recorded, so that a file replaced in that interval is started;
that the environment the child inherits is unchanged; and that
two files of equal length and equal digest are one. The digest suffices against accident, a
rebuilt file that agrees in length and in a 64-bit digest by chance, and forging it needs no more
power than writing the state file by hand, which is an accepted risk already. The fixed command
is a fourth accepted limit beside these three: making use of it needs the power to replace a
program on this machine between a Start and a restart, which the other limits already assume, and
the ranked core, which is the learner, is compared before every start. A file that names
the current version and this launch's child is restored with the intent it records. A running one
resumes when its launch is admitted
(`Acorn.Host.Viewer.PersistedState.launch`: a run that has started a process needs a next
agent epoch within the browser's integers) and the writes and the spawn that follow succeed.

The rest is read from the code and not proved. The actor hands the step an operator's Start only
for a command that was submitted to its queue, which the bootstrap does for the `--start` flag and
the HTTP server for an admitted control request. The bootstrap hands the supervisor the state it
read or built. Every state the actor writes carries the record of its own child. Of the text the
viewer writes, the other fields of a state read back as written, and a running intent reads back
as running exactly for a launch with the same, present record: a running intent written under
`--cmd`, which has no record, reads back stopped, by design.
`Acorn.Host.Viewer.RunDirectory.readState`
refuses a state file that is unreadable or malformed. It refuses without opening it an entry that
is not a regular file or a link to one, such as a link whose target is gone, a directory, a pipe
or a device, so that it never waits on one, and it reads only a run directory with no entry under
the state file's name as no file. On a refusal the viewer exits before it serves anything,
constructs no supervisor and leaves the file as it is, because a file another version wrote is not
guessed at and reading it as stopped would publish over it. That a running intent in a state file
follows a Start given in some earlier viewer, while that viewer's child had the record the file
names, is argued from the write clause above by induction over the viewers that owned the run
directory, assuming that only viewers write the file. It is not proved, and the theorem, which
ends with one viewer, says nothing of a crash or of the viewer that comes after it.

The order at start-up is this. The viewer reads the state, builds its supervisor, binds its
listener, and only then prints the ready line and submits. When the state is written depends on
what the decoder (`Acorn.Host.Viewer.PersistedState.admit`) returns as its source. A state
built with no file (`Acorn.Host.Viewer.StartSource.absent`), or read from a current-version
file taken with the intent it records (`Acorn.Host.Viewer.StartSource.saved`),
is written in the supervisor's construction, before the listener binds. An earlier version's
file, whatever intent it records (`Acorn.Host.Viewer.StartSource.earlier`), and a
current-version file with a running intent, when this launch lacks a child record (including a
`--cmd` launch, whose own running file records `"child":null`) or its record does not match the
file's (`Acorn.Host.Viewer.StartSource.other`), are left on disk exactly as they are
(`Acorn.Host.Viewer.StartSource.kept`) until the listener is bound. The bootstrap then
prints and flushes the line that says why the run is shown stopped, under the `--start` flag as
well, and only then publishes the stopped state it started from, in the current schema with this
launch's record,
before it prints the ready line, before the `--start` flag submits its Start and before any
command is processed. If the line cannot be written or flushed, the viewer exits before the
publication and the file is still the original. So a start-up that fails before that publication, with or without the
`--start` flag, leaves the next viewer the same file and the same reason, and such a file is read
as an earlier version's (`Acorn.Host.Viewer.StartSource.earlier`), or as an unbound running
intent (`Acorn.Host.Viewer.StartSource.other`), once: in the first launch that publishes
the stopped state. That is the boundary, and no other: the reason is not lost by a failure before
the publication, and after the publication it has been given, in that launch's initial
server-held lifecycle state (`Acorn.Host.Viewer.Broadcast.settle`) and on standard output,
and is not given again. After it, a viewer of the earlier version started on the directory meets a file
of the current version. A crash between the bind and the publication leaves the original file. A
start-up that fails after the publication, when the ready line cannot be written for example,
leaves a current-version stopped file, and the reason the next launch gives is that the saved
state says stopped. A Start that reaches the control endpoint before the publication is only
queued; it is handled at a later turn of the actor if the start-up goes on, and is lost with the
viewer if the start-up fails after the publication. If the publication fails, the viewer exits
with that error before it prints the ready line: a failure before the rename leaves the original
file intact, whereas an indeterminate rename error (such as POSIX.1-2017 `rename` EIO or Linux
NFS rename-despite-error) can leave either the original file or the newly renamed current-version
stopped file on disk, so the next launch reads whichever entry is present and gives that entry's
reason. A viewer that fails once its listener is bound
ends through its shutdown, whose turns step the supervisor to close it and can write the map; no
turn on that path takes a command from the queue, so nothing is started from the intent the file
records and a Start queued by then is not handled. Whenever the start state is stopped, the one
line that says why (`Acorn.Host.Viewer.startAccount`) is in the reason of the initial
lifecycle detail the supervisor settles into server memory
(`Acorn.Host.Viewer.Broadcast.settle`), under the `--start` flag too. A page requested
(`Acorn.Host.Viewer.Broadcast.snapshot`) while that initial detail is current renders the
line; one requested after a later transition has settled renders that transition's reason from the
current `Acorn.Host.Viewer.BroadcastSnapshot` (no wire control frames are sent to clients). The viewer also prints the line on its standard output, at most once in a launch: for a file
left as it is until the bind (`Acorn.Host.Viewer.StartSource.kept`: an earlier version's,
whatever intent it records, or a current-version file with a running intent when this launch
lacks a child record — including a `--cmd` launch — or its record does not match the file's)
the line is printed and flushed after the listener is bound and before the stopped state is
published, under the `--start` flag as well; for no state file, or a file of the current version
that says stopped, it is printed after the ready line and not under the flag. Under the flag the Start is submitted after the listener binds and is handled at a later
turn of the actor. The viewer says nothing of this kind when the start state is running.

The explicit-start statement above starts from a durable state that intends to stay stopped;
browser Stop persistence closes the crash window between acknowledging a browser Stop and
writing `desired = .stopped` to `state.json`. In the control endpoint
(`lean/Acorn/Host/Viewer/HttpServer.lean`) and supervisor actor
(`lean/Acorn/Host/Viewer/Supervisor.lean`), `Acorn.Host.Viewer.Supervisor.submitControl`
holds an admitted `stop` request behind a promise until the supervisor actor completes the
state-file write rather than replying on queue admission alone (and
`Acorn.Host.Viewer.Supervisor.submit` refuses `.stop` so callers cannot bypass durable
dispatch). For the pure supervisor step,
`Acorn.Host.Viewer.Core.step_no_ackStop` shows no step emits
`Acorn.Host.Viewer.Follow.ackStop`; `Acorn.Host.Viewer.Core.resolve_ackStop_spec`
and `Acorn.Host.Viewer.Core.resume_ackStop_spec` establish that
`Acorn.Host.Viewer.Follow.ackStop` is emitted only upon a successful write
whose written `Acorn.Host.Viewer.PersistedState` has `desired = .stopped`,
and `Acorn.Host.Viewer.Core.resume_error_no_ackStop` ensures every
write-error outcome omits `Acorn.Host.Viewer.Follow.ackStop`.
`Acorn.Host.Viewer.Core.stop_acknowledges_or_refuses` covers every supervisor state
(idle or busy, open or closing/closed, current or retired owner, with or without a waiting
replacement): stepping `.command .stop` either refuses immediately via
`Acorn.Host.Viewer.Follow.refuseStop` without emitting
`Acorn.Host.Viewer.Follow.ackStop`, or schedules a `.writeState` of a stopped
`Acorn.Host.Viewer.PersistedState` (without acknowledging on the step) whose resolution
emits `Acorn.Host.Viewer.Follow.ackStop` on write success and
`Acorn.Host.Viewer.Follow.refuseStop` without `Acorn.Host.Viewer.Follow.ackStop`
on write error. Under an interleaving state machine over disk updates (including indeterminate state-write
rename errors via `Acorn.Host.Viewer.CrashStep.writeFailIndeterminate`), crashes between
any two steps, and reboots (including optional startup state write-back and arbitrary Clear
configurations) (`Acorn.Host.Viewer.CrashState`, `Acorn.Host.Viewer.CrashStep`,
`Acorn.Host.Viewer.CrashReached`, `Acorn.Host.Viewer.CrashState.Invariant`,
`Acorn.Host.Viewer.CrashReached.invariant`),
`Acorn.Host.Viewer.PersistedState.encode_decode_stopped`,
`Acorn.Host.Viewer.CrashReached.crashed_disk_stopped` and
`Acorn.Host.Viewer.CrashReached.startup_cannot_resume_running` prove that
once `Acorn.Host.Viewer.Follow.ackStop` has been observed in supervisor processing order
with no later Start admitted by an idle, open supervisor (ordered at the actor's acknowledging
resolution rather than browser HTTP receipt time, so a concurrent Start processed after that
resolution supersedes it), a crash at any point leaves the on-disk state
stopped (or absent mid-Clear archive), so whenever a reboot loads the state via
`Acorn.Host.Viewer.DiskState.BootState` (covering both missing-file startup and any
successful parse and decode), the loaded state has `desired = .stopped` and never resumes
running without a later explicit Start, while
`Acorn.Host.Viewer.CrashReached.stop_never_acked_on_write_error` proves that a failed
write step — whether the failure leaves the previous disk entry untouched
(`Acorn.Host.Viewer.CrashStep.writeFail`) or publishes the temporary file despite
reporting an error (`Acorn.Host.Viewer.CrashStep.writeFailIndeterminate`) — leaves
`ackedStop` unchanged without emitting `Acorn.Host.Viewer.Follow.ackStop`.
`Acorn.Host.Viewer.exists_stop_crash_restart_witness` constructs a
`stop -> write -> ack -> crash` trace from every running persisted state with a conditional
boot extension for every admissible `Acorn.Host.Viewer.DiskState.BootState`, and
`Acorn.Host.Viewer.exists_stop_crash_reboot_populated` unconditionally inhabits the full
`stop -> write -> ack -> crash -> boot` trace by proving `Json.parse` and
`Acorn.Host.Viewer.PersistedState.decode` succeed on the published stopped file.
The boundary between these theorems and the host program is read from the code and not proved:
`Acorn.Host.Viewer.RunDirectory.writeState` writes and flushes an exclusively created
temporary file and renames it over `state.json` under the run directory's stable-path
assumption; neither the temporary file nor the directory is fsynced (power-loss durability is
not claimed), and visibility of complete bytes without torn files rests on local-filesystem
atomic rename semantics. Stop durability likewise rests on Acorn's exclusive single-viewer
run-directory ownership premise ([interrupted-launch recovery](#interrupted-launch-recovery) and
UX-42 in [the viewer specification](viewer-ux.md)) alongside the run directory's stable-path and
no-external-mutation assumptions: `Acorn.Host.Viewer.RunDirectory.open` allocates fresh
per-process IO mutexes on each open rather than an inter-process lock, so atomic local rename
prevents torn writes from one viewer process but cannot prevent a second concurrent viewer that
already read `desired = "running"` — or an external writer replacing the path or mutating
`state.json` — from publishing a stale state after the first viewer acknowledges Stop. Although `Acorn.Host.Viewer.CrashStep.writeFailIndeterminate`
models an ambiguous `state.json` rename failure (such as POSIX.1-2017 `rename` EIO
or Linux NFS rename-despite-error) without weakening the stopped-disk or no-ack guarantees,
`Acorn.Host.Viewer.RunDirectory.archive` (serialized with publication under the run
directory's IO mutex) moves the entire run directory — including files unknown to the current
version — onto an exclusively reserved empty destination
`<parent>/<run-name>.archive/<stamp>-<attempt>` under the sibling archive root
`<parent>/<run-name>.archive` derived by
`Acorn.Host.Viewer.RunDirectory.open` (assuming stable run and archive parents on the same
filesystem, and never replacing an existing archive). Clear does not fsync the archive root,
archive destination, or run parent directory entries, so power-loss durability is not claimed for
archival or replacement creation. Its result separates a failure before or during rename from a
failure after rename: any caught error while reserving the archive or renaming the run directory
(attempting best-effort removal of the reserved empty directory if rename throws) is classified as
`Acorn.Host.Viewer.ArchiveResult.unchanged` without re-inspecting the filesystem (assuming
on the failure side that a failed directory rename leaves the run directory at its original path),
which leaves the existing run in place and keeps the directory owner active (`Supervision.lean`
reports `Clear failed; old run remains: ...`). Once rename succeeds,
`Acorn.Host.Viewer.RunDirectory.archive` permanently retires that directory owner before
returning either `Acorn.Host.Viewer.ArchiveResult.ready` or
`Acorn.Host.Viewer.ArchiveResult.moved`, so queued publications on the old owner cannot
write into the replacement root. If creating the fresh replacement directory then fails
(`Acorn.Host.Viewer.ArchiveResult.moved`), or if opening a fresh owner for the replacement
directory fails (`Acorn.Host.Viewer.Pending.reopen`), the old run is already in the archive
and the supervisor permanently retires the previous owner (`owner := .retired`, leaving it
untouched thereafter by `Acorn.Host.Viewer.Supervision.retired_untouched`) rather than
leaving the old run in place; the operator can recover the archived run under the sibling archive
layout `<parent>/<run-name>.archive/<stamp>-<attempt>`. Both replacement-failure branches emit a
supervisor failure diagnostic naming the archive path
(`old run archived at <archive>; replacement directory unavailable: ...` or
`... replacement owner unavailable: ...`), but pass it through
`Acorn.Host.Viewer.Core.report` and `Acorn.Host.Viewer.controlDiagnostic`, which retain
only the first 1,024 characters and append `" [truncated]"` when longer, so a long archive path can
be truncated and lose its identifying `<stamp>-<attempt>` suffix in the diagnostic. Mapping `Acorn.Host.Viewer.Follow.ackStop` to HTTP `202` and
definite pre-execution refusals (`Acorn.Host.Viewer.ControlResult.refused`, `busy`,
`unavailable`) versus unconfirmed Stop outcomes
(`Acorn.Host.Viewer.ControlResult.unconfirmed`, serialized with `"unconfirmed":true`,
including write errors that may still request child wind-up and the 10-second `awaitControl`
timeout that ends only the HTTP wait without cancelling the Stop) to HTTP `503` in
`HttpServer.lean` and `Supervisor.lean` — where `Supervisor.performInActor` maps
`Acorn.Host.Viewer.Follow.refuseStop` to a fixed public
`Acorn.Host.Viewer.ControlResult.unconfirmed` string so HTTP `/control` JSON responses
never expose raw operating-system error messages or local run-directory/archive paths (detailed native
diagnostics remain in `Supervision.lean`'s `core.report .failed` diagnostic path and stderr) —
is likewise read from the code. On viewer shutdown interrupting an admitted Stop, the supervisor
resolves the waiter as `Acorn.Host.Viewer.ControlResult.unconfirmed` so HTTP returns `503`
(`{"ok":false,"unconfirmed":true,"reason":...}`) if the response completes before server teardown,
whereas server cancellation during shutdown can also yield an empty `503` or closed connection
without a JSON body; a JSON `/control` client treats both fail-closed as unconfirmed/unknown, while HTML form POST `/control/form` renders a `503` HTML notice page or closes during shutdown. Exiting without
starting a core on a parse or schema refusal from
`Acorn.Host.Viewer.RunDirectory.readState` in `lean/NativeApp/Viewer.lean` is likewise
read from the code.

Across the host-viewer modules under `lean/Acorn/Host/Viewer/` and shared
core-telemetry modules under `lean/Acorn/Host/Telemetry/`, several operational
boundaries sit outside proved host theorems. HttpServer.lean sets viewerHttpConfig to bind `127.0.0.1` with
maxConnections 32, maxRequests 1, enableKeepAlive false, generateDate false,
serverName none, maxBodySize and maxChunkSize equal to controlBodyCapacity (1024 bytes),
maximumRecvSize 2048, and 10000 ms headerTimeout and lingeringTimeout. HTML responses from `/`
and `/index.html` (plus `/control/form` refusal pages) are constructed exclusively through the
closed typed AST in `lean/Acorn/Host/Viewer/Html.lean` and `lean/Acorn/Host/Viewer/ServerView.lean`
(`Acorn.Host.Viewer.renderViewerPage`, with kernel-proved script-tag exclusion
`Acorn.Host.Viewer.Html.Document.render_no_script` and
`Acorn.Host.Viewer.renderViewerPage_no_script`) and emitted with
`Content-Security-Policy` containing `script-src 'none'` and `frame-ancestors 'none'`, `X-Content-Type-Options: nosniff`,
`Referrer-Policy: same-origin`, `Cache-Control: no-store`,
`Cross-Origin-Resource-Policy: same-origin`, and `X-Frame-Options: DENY` (all
responses emit those five base security headers via
`Acorn.Host.Viewer.securityResponseHeaders`, with HTML responses adding
`Content-Security-Policy` via `Acorn.Host.Viewer.htmlSecurityResponseHeaders`).
Before dispatching any route, `HttpServer.lean` enforces an exact loopback Host
allowlist bound to the actual OS-assigned port (`127.0.0.1:<port>`,
`localhost:<port>`, `[::1]:<port>`), request-target authority matching,
duplicate-header rejection, GET/HEAD-only method restrictions on read routes
(`405` with `Allow: GET, HEAD`; `HEAD /stream/stage.bmp` allocates no
subscriber), and same-origin `Sec-Fetch-Site`/Origin checks on `/control`,
`/control/form`, `/stage.bmp`, and `/stream/stage.bmp` (proved in
`lean/Acorn/Host/Viewer/HttpSecurity.lean`), plus explicit write, idle, and
control-body deadlines so stalled clients cannot pin subscriber or connection
capacity. CSS is served from `/style.css`
(`NativeApp.viewerAssets`), single BMP frames from `/stage.bmp` (`StageBmp.render`), and live
zero-JS streaming images from `/stream/stage.bmp` via HttpViewer.stageStream, which calls
Broadcast.subscribe (returning HTTP `503` on capacity or sequence exhaustion) and owns one
dedicated `multipart/x-mixed-replace` Body.stream delivery task per subscription driven by
liveStageFrames: using EAsync.forIn rather than partial\_fixpoint because async task continuations
admit no fixed point, calling Subscription.poll directly to detect coalesced version advances and
waiting via Selectable.one on a cancellation token, the payload-free wake task, or a 2500 ms
keepalive timer, routing every emission (initial, update-triggered, and heartbeat) through a single
send boundary paced by waitForPace and `Acorn.Host.Viewer.paceRemainingMs` at
`BrowserConstant.readPace` (250 ms, proved in `Acorn.Host.Viewer.paceRemainingMs_spacing`),
and reading snapshots via Subscription.snapshot and writing BMP frames only outside the broadcast
mutex so a slow browser cannot block publication; liveStageFrames exits on cancellation, disconnect
(`.closed`), chunk-send or idle timeout (`Acorn.Host.Viewer.streamSendTimeoutMs` 5000 ms /
`Acorn.Host.Viewer.streamIdleTimeoutMs` 15000 ms via `Acorn.Host.Viewer.streamIdleExpired`),
or a dropped wake promise (`some none`), while CancellableTransport.sendAll enforces
`Acorn.Host.Viewer.httpWriteTimeoutMs` (5000 ms) and releasePermitWhenIdle bounds
unfinished-write permit release by `Acorn.Host.Viewer.permitReleaseTimeoutMs` (1000 ms)
or server shutdown; stream exit (finally), context
cancellation (context.doneSelector), and response body.close each cancel the token and call
Subscription.close (also closing the stream on cancellation or body.close) to remove the
subscriber entry and wake an idle waiter. RunDirectory.lean
(`lean/Acorn/Host/Viewer/RunDirectory.lean`) owns control-token minting through
`Acorn.Host.Viewer.mintControlToken`, which reads 16 bytes from the fixed OS entropy device
`/dev/urandom` in read mode via entropyBytes (failing on premature EOF or over-read, with no
caller-supplied path, mode, token value, or predictable fallback) and encodes them as 32 lowercase
hex characters; `Acorn.Host.Viewer.HttpViewer.new` in HttpServer.lean
(`lean/Acorn/Host/Viewer/HttpServer.lean`) calls `Acorn.Host.Viewer.mintControlToken` at
startup, so viewer startup requires OS entropy with no predictable token fallback.
ControlRequest.lean (`lean/Acorn/Host/Viewer/ControlRequest.lean`) owns token comparison and
control-request authorization for both JSON `POST /control` and zero-JS HTML form
`POST /control/form`: `Acorn.Host.Viewer.tokenMatches` rejects unequal UTF-8 byte
sizes and otherwise scans every byte before equality can succeed (a source-level work pattern, not
a compiler or hardware constant-time guarantee), `Acorn.Host.Viewer.ControlHeaders.authorizes`
combines header authorization (POST method, `application/json` media type, non-empty matching
token) with exact framing (Content-Length equal to the bounded body size) before JSON decoding in
`Acorn.Host.Viewer.authorizeCommand`, and
`Acorn.Host.Viewer.FormControlHeaders.authorizes` plus
`Acorn.Host.Viewer.authorizeFormCommand` enforce HTTP POST, `application/x-www-form-urlencoded`,
exact Content-Length within `controlBodyCapacity`, and `tokenMatches` against the per-start token
(proved in `Acorn.Host.Viewer.AuthorizedFormCommand.post`,
`Acorn.Host.Viewer.AuthorizedFormCommand.token_eq`, and
`Acorn.Host.Viewer.authorizeFormCommand_spec`), returning `303 See Other` on `.accepted`
and rendering a `403`/`503` HTML notice page on refusal or unconfirmed Stop. DecimalText.lean
(`lean/Acorn/Host/Viewer/DecimalText.lean`) preserves exact base-10 exponents at admission without
clamping (`Acorn.Host.Viewer.DecimalText.Decimal.parse_wireDecimal`,
`Acorn.Host.Viewer.DecimalText.Scalar.fromJson_binary32`,
`Acorn.Host.Viewer.DecimalText.Scalar.fromJson_binary64`) and separates exact rounding at
display and arithmetic boundaries (`Acorn.Host.Viewer.DecimalText.Decimal.scaled?_iff`),
short-circuiting arbitrarily negative shifts via `natDecimalLen` and refusing positive shifts above
`maxPositiveScaleShift` (400) rather than substituting a smaller scale. Broadcast.lean
serializes observer-state updates, generation/identity admission, lifecycle settlement, notices,
disconnect, coalesced version polling, and subscriber registration behind one mutex with
connectionCapacity 16, sliding 500-frame `FrameSummary` history via `ServerObserverState.summaries`,
and pre-decoded `IdentityWait` buffers of capacity `replayCapacity` (500) whose overflow marks
worldPartial. Each subscriber holds only its id, last seen monotonic version, and a payload-free
wake promise (`IO.Promise Unit`) with no per-subscriber payload queue; publishers decode telemetry
outside the mutex via `decodeTelemetry`, perform only bounded in-memory state updates under the
mutex, advance the monotonic version, and resolve collected wake promises outside the mutex, so
neither browser consumption nor JSON/decimal decoding stalls the broadcast lock.
Broadcast.subscribe registers a subscriber at the current version and refuses registration on
capacity (`connectionCapacity` 16) or sequence (`2^64 - 1`) exhaustion; Broadcast.settle
deduplicates unchanged lifecycle/detail/observation state before advancing the version;
Subscription.snapshot reads the current `BroadcastSnapshot` and marks the current version seen in
one mutex acquisition; Subscription.poll checks `Acorn.Host.Viewer.pollVersionState`
(proved idempotent by `Acorn.Host.Viewer.pollVersionState_coalesces`) to coalesce any number
of intervening updates into a single `.updated` result or install a fresh wake promise (`.wait`);
and Subscription.close removes the subscriber entry under the mutex before resolving its wake
promise outside the mutex, with native mutex/promise scheduling and allocator overhead remaining
trusted infrastructure without a liveness guarantee. `lean/Acorn/Host/Telemetry/Line.lean` (re-exported by `lean/Acorn/Host/Viewer/Line.lean`) bounds LineDecoder lines at
lineCapacity (1 MiB, discarding oversize suffixes through newline and refusing incomplete oversized
EOF), and readLines reads one byte at a time (input.read 1) because Lean v4.36.0 Handle.read
calls buffered C fread (Lean runtime `io.cpp` lines 593–615), where multi-byte reads can block past
newline waiting for a full request or EOF; callbacks must enqueue locally and IO errors propagate
instead of synthesizing EOF. PipePump.lean forwards each `{`-prefixed stdout
`WireText` line synchronously through `Broadcast.publish` with the shared
generation check (decoding telemetry outside the broadcast mutex and waking
coalesced browser subscribers outside the mutex so slow browsers never stall
publication, without any lossy ingress queue that could evict terrain
observations or delay the final censor record past generation retirement, while
the stdout reader task parses each record inline before reading the next line),
surfaces `"writing disabled this run"` alongside checkpointRefusalNotice on stderr, and waits for
inherited-descriptor EOF; LogPump.lean bounds queues with logTailCapacity 200 and logQueueCapacity 256.
ProcessOwner.lean consumes lastGeneration before IO.Process.spawn to avoid generation reuse on
failed spawns, relies on Lean refcounting in ProcessOwner.windUp to close stdin on drop even after
write error (no kill or wall-clock deadline), and in ProcessOwner.poll saturates uptime in Nat
and retains ownership on failed tryWait. SupervisedProcess.poll lazily attaches PipePump if
attach was skipped after spawn, and descendant processes holding pipe descriptors can delay EOF
and archival without a join deadline. RunDirectory.open validates paths through
`Acorn.Host.Viewer.normalizeRunDirPath` (refusing empty, NUL-containing, root, or trailing
dot/dot-dot paths), checks symlinkMetadata with `Acorn.Host.Viewer.admitRealDirType` across
run and archive roots, and applies owner-only `0700` rights (`Acorn.Host.Viewer.ownerDirRights`);
`Acorn.Host.Viewer.RunDirectory.openRead`, `Acorn.Host.Viewer.RunDirectory.readMap`,
`Acorn.Host.Viewer.RunDirectory.readState`, and RunDirectory.appendLog enforce
`Acorn.Host.Viewer.admitRegularFileType` via symlinkMetadata; RunDirectory.publishBytes,
RunDirectory.appendLog, and RunDirectory.adoptStrayCheckpoint apply `0600` rights
(`Acorn.Host.Viewer.ownerFileRights`), with adoptStrayCheckpoint gated strictly to canonical
`<cwd>/acorn-run` via `Acorn.Host.Viewer.strayCheckpointEligible`. RunDirectory.appendLog rotates `core.log` (logCapacity,
4 MiB) to `core.log.1` and refuses writes on rotation failure (bounding size to
logCapacity + lineCapacity under stable-path single-writer assumptions), while reserveTemporary
and reserveArchive retry exclusive creation up to 64 times. Supervisor.lean caps synchronous call
chains per drive turn at callChainBound (8) and keeps Supervisor.shutdown advancing across turn
errors; Supervision.lean sets mapInterval to 10000 ms and handles Core.command while a
replacement awaits by refusing Clear, recording `.replacement next true` on Stop, and updating
replacement.desired in memory on Start. Under `lean/Acorn/Host/Telemetry/` (each re-exported by a shim under `lean/Acorn/Host/Viewer/`), `lean/Acorn/Host/Telemetry/NativeCore.lean` defaults streaming to `.discounted`
rather than profile promotion and applies AgentConstruction.State.censorObservations before
final-frame emission; `lean/Acorn/Host/Telemetry/NativeContext.lean` fixes first CheckpointAdmission via Option.or
(treating refused like missing) and saturates timestamps and uptime at `2^64 - 1`;
`lean/Acorn/Host/Telemetry/NativeResources.lean` polls `/bin/ps` (`-o rss= -p <pid>`) every 256th non-terminal clock (requiring
kib × 1024 \< 2^64, returning none on error, and reusing terminal readings); `lean/Acorn/Host/Telemetry/CoreTelemetry.lean`
pins telemetrySchemaVersion 10 and telemetry\_drops 0; Admission.receive advances
newestTimestamp without shifting previous on `.rewound` current-identity captures (when the timestamp strictly exceeds newestTimestamp), whereas `.skipped` captures (both stale or duplicate current-identity captures and wrong-identity captures) keep previous and newestTimestamp unchanged;
and WorldMemory.seen counts non-`255` entries via countP directly from ByteArray while
WorldMemory.restore marks incomplete true.

Nor does the theorem say who may
submit a Start: the viewer serves its page on the loopback interface to whoever loads it. And that
a Start was given is a property of the program: it is separate from the owner's authorization for
a run of a learner, which [running a program](../CONTRIBUTING.md#running-a-program) governs.

The paragraphs that follow give the definitions and lemmas those statements rest on, each with
what it says. A sentence about the actor, the reader or the bootstrap is read from the code and
not proved: no theorem covers them, because the actor
(`lean/Acorn/Host/Viewer/Supervisor.lean`), the reader and the bootstrap
(`lean/NativeApp/Viewer.lean`) are effects.

The supervisor starts its child in one place, the actor's
`Acorn.Host.Viewer.Call.spawn`. The actor makes a call only as the call of the pending
operation its state waits on, after it has performed the effects of the step that produced that
state; so it makes that call only when the state waits on
`Acorn.Host.Viewer.Pending.spawn`, and it makes it then if it reaches that call. The
theorems are about the step the actor runs (`Acorn.Host.Viewer.Core.start`,
`Acorn.Host.Viewer.Core.step`, `Acorn.Host.Viewer.Core.resume`). Their proof keeps
one property of a supervisor's state, that every intent the supervisor holds is to stay stopped
(`Acorn.Host.Viewer.Core.Unstarted`): the lifecycle's, the durable state's, a waiting
replacement's and the pending operation's. Its four parts are that the lifecycle intends to stop
and no Clear restores a running intent (`Acorn.Host.Viewer.Lifecycle.Unstarted`: the
lifecycle intends to stop, and a pending Clear restores no running intent); that the durable
state intends to stop; that a replacement that waits to be published intends to stop; and that
the pending operation carries no running intent and starts no process
(`Acorn.Host.Viewer.Pending.Unstarted`: neither a launch nor a spawn, no Start's intent,
and no state or Clear intent that says running). The intent of every command but Start is stopped
(`Acorn.Host.Viewer.Command.desired_stopped`): `Acorn.Host.Viewer.Command.desired`
computes it, and whether it is saved is the step's, since a disabled Clear changes nothing.

The start itself asks for no launch. For every durable state it is given, one that intends to
run included, and every Clear configuration, reason and reading,
`Acorn.Host.Viewer.Core.start` gives a state whose process slot is empty and which waits
on no call, whose lifecycle is the initial lifecycle of that state's identity and intent
(`Acorn.Host.Viewer.Lifecycle.initial`), which holds that durable state and no
replacement, and whose detail is the initial transition with the reason given. The supervisor
settles that initial lifecycle state and detail into server memory via
`Acorn.Host.Viewer.Broadcast.settle` rather than sending wire control frames to clients. A
page renders the lifecycle detail from the current `Acorn.Host.Viewer.BroadcastSnapshot` when
requested (`Acorn.Host.Viewer.Broadcast.snapshot`), so it shows that reason first only if
requested before a later transition replaces it (`Acorn.Host.Viewer.Broadcast.settle`). What the start gives is the definition as written and not
a theorem, and the bootstrap gives it only a state that it built or admitted. So a supervisor that starts from a matching saved
running intent takes up that intent at its start and has asked for nothing there: a launch
becomes pending only in the launch check (`Acorn.Host.Viewer.Core.launchCheck`), which
the start does not make. The first constructor of `Acorn.Host.Viewer.Ran` is that start,
for every durable state, reason and reading. Whether the durable state is on disk when the
supervisor starts is a separate matter, given with the order at start-up above.

A lifecycle that intends to stop, with no running intent held for a pending Clear to restore,
admits no reservation, for every such lifecycle and every instant
(`Acorn.Host.Viewer.Lifecycle.unstarted_reserve`), and it keeps both under every
transition but two: a Start request, and a running intent queued while a Clear's replacement
waits (`Acorn.Host.Viewer.Lifecycle.replacementIntent`). A stopped intent queued while a
replacement waits keeps the lifecycle so
(`Acorn.Host.Viewer.Lifecycle.replacementIntent_unstarted`). An unstarted supervisor
launches nothing: for every state whose intents are all to stay stopped and every instant, the
launch check leaves the state as it is, with no change and nothing to follow
(`Acorn.Host.Viewer.Core.launchCheck_unstarted`). A step on any event but an operator's
Start keeps every intent stopped, for every state whose intents are all to stay stopped, every
Clear configuration and every reading (`Acorn.Host.Viewer.Core.step_unstarted`). Every
outcome of the pending call keeps every intent stopped, for every state whose intents are all to
stay stopped, the operation it waits for and every reading
(`Acorn.Host.Viewer.Core.resume_unstarted`). An unstarted supervisor starts no process and
writes no running intent: for every state whose intents are all to stay stopped, the lifecycle
admits no reservation at any instant and intends to stop, and the call the state waits for, if
any, is no spawn and writes no state that intends to run
(`Acorn.Host.Viewer.Core.Unstarted.spawns_nothing`).

`Acorn.Host.Viewer.Reached` relates an origin, the events handed to the step, the most
recent first, and a state reached from the origin by steps on events and by outcomes of pending
calls. Its constructors are the origin, before any event; a step on an event; and the outcome of
the call the state waits for. Nothing in it reads a state file or starts a second viewer. The
states reached from a start are states of a run (`Acorn.Host.Viewer.Reached.ran`), and
every state of a run is reached from a start by some events
(`Acorn.Host.Viewer.Ran.reached`); a run is `Acorn.Host.Viewer.Ran`, which every
`Acorn.Host.Viewer.Supervision` carries. No Start, no running intent: for every Clear
configuration, every origin whose intents are all to stay stopped, and every state reached from
it by events that hold no operator's Start, the state's intents are all to stay stopped
(`Acorn.Host.Viewer.Reached.unstarted`).

The statements of the theorems in full are these. A supervisor started from a stopped intent
waits on no spawn while no Start is handed to its step: for every Clear configuration, every
durable state that intends to stay stopped, every reason and reading the viewer starts with,
every sequence of events that holds no operator's Start, and every state reached by it from that
start, the lifecycle admits no reservation at any instant and intends to stop, and the call the
state waits for, if any, is no spawn and writes no state that intends to run
(`Acorn.Host.Viewer.Reached.stopped_spawns_nothing`). The three statements that follow are
that statement for particular start states. The first is for the state the bootstrap builds when
the run directory holds no state file, for every seed and whether or not a stray checkpoint was
adopted (`Acorn.Host.Viewer.Reached.unstarted_spawns_nothing`). The second is for every
state that `Acorn.Host.Viewer.PersistedState.decode` returns for a JSON value whose
`schema_version` member is absent, is not a number spelled in decimal digits alone or spells a
number other than the current version
(`Acorn.Host.Viewer.Reached.earlier_spawns_nothing`). The third is for every state that
the decoder returns to a launch that has no child record, or whose record differs from the one
the JSON value's `child` member names, or that reads a value with no such record
(`Acorn.Host.Viewer.Reached.unbound_spawns_nothing`). The typed control projection
(`Acorn.Host.Viewer.controlTelemetry`) of a start with no state file says the run is stopped:
for every seed, whether or not a stray checkpoint was adopted, and every Clear configuration,
reason, reading and observation, in `Acorn.Host.Viewer.controlTelemetry` of the start state
the desired word and the actual word are both `stopped` (`Acorn.Host.Viewer.Core.start_control`);
the start on a restored running state has another desired word. By the write clause of the first statement, a supervisor waits on the write
of a running intent only after a Start was handed to its step, or from a start state that held
one.

Those statements would hold of a supervisor that never spawned. After a Start, some continuation
waits to spawn: for every Clear configuration, every durable state that admits a launch, and
every reason and reading the viewer starts with, there are events that hold an operator's Start,
and a state reached by them from that start state, that waits to spawn the first generation with
the launch the durable state admits (`Acorn.Host.Viewer.Core.start_spawns`). The proof's
witness is the Start and one tick, with every call between them succeeding. It is a statement of
existence: a Start whose intent cannot be written is another continuation and reaches no spawn.
The proof keeps a private property of a state and a launch (`Core.Poised`): a serving state with
no process, no replacement and its run directory, whose lifecycle has no Clear to go on with and
reserves its first generation at every instant, and whose durable state admits the launch. A
Start admits a reservation: for every identity, every intent native startup is given and every
instant, the lifecycle of native startup, after a Start request, reserves generation 1
(`Acorn.Host.Viewer.Lifecycle.start_reserves`), and the complete retry budget admits a
launch at every instant (`Acorn.Host.Viewer.Retry.initial_ready`). The state built when no
state file exists admits a launch, for every seed within the browser's integers and whether or
not a stray checkpoint was adopted (`Acorn.Host.Viewer.Core.unstarted_launch`). The seeds
the bootstrap uses are within them: a drawn seed is below `2 ^ 48`
(`Acorn.Host.Viewer.viewerSeed_bound`) and the seed beside an adopted checkpoint is 42.

The state file. `Acorn.Host.Viewer.stateSchema` is the schema version the viewer writes,
which is 2; from this version on, a viewer that finds no state file writes a stopped intent, and
before it the viewer wrote files with no `schema_version` member. The current state file has
eight members: its schema version, six of state and the record of the child of the viewer that
wrote it. The six are a seed and an agent epoch spelled as unsigned 64-bit integers, a run
identity of sixteen hexadecimal digits, an intent, an origin and the process flag. Strict JSON
syntax and exact integer admission precede identity construction. The state a viewer builds when
its run directory holds no state file (`Acorn.Host.Viewer.PersistedState.unstarted`) is a
new run of a fresh agent that intends to stay stopped, so the absence of a file gives the
supervisor no running intent; its second argument records that a stray checkpoint of an earlier
layout was adopted into the run. The version a state file names
(`Acorn.Host.Viewer.stateVersion`) is nothing when the member is absent or is not a number
spelled in decimal digits alone, which `Acorn.Digits.read` reads. `Acorn.Digits`
(`packages/acorn-contracts-exec/AcornContracts/Digits.lean`) separates `Acorn.Digits.natural` (unsigned CLI flags and native
driver arguments), `Acorn.Digits.read` (viewer request lengths, ps RSS,
`Acorn.Json.Value.natural`, and corpus-audit line numbers), and `Acorn.Digits.integer`
(arbitrary signed integer digits mapping `-0` to `0` with no bit-width bound—for example,
`9223372036854775808` succeeds—while `WorldDriver.coordinate` in `lean/Acorn/WorldDriver.lean`
and `Host.Cli.requiredCoordinate` in `lean/Acorn/Host/Cli.lean` enforce signed 64-bit
coordinate admission through `Acorn.Host.Coordinate.checked`) rather than calling Lean
core's String.toNat?, because at Lean v4.36.0 (`Std/Data/String/ToNat.lean`, String.isNat\_iff and
String.toNat?\_eq\_some\_ofDigitChars) String.toNat? accepts and strips `_` digit separators
(`"4_2".toNat? = some 42`), whereas review (not an automated gate check) keeps String.toNat? out
of the executing library; Microduck JSON numbers instead use `Acorn.Json`'s RFC 8259 §6 scanner,
where leading zeros are refused. The rule is about spelling: a string, `null`, and a number
spelled with a sign, a fraction or an exponent are all read as no readable version. The child record a state file names
(`Acorn.Host.Viewer.stateChild`) is the words of its `child` member when that is a JSON
array of strings, and nothing when the member is absent or has any other form. Admission of the
version a state file names is decided once (`Acorn.Host.Viewer.admitVersion`): a natural
number other than the current version is refused, so that a file another version wrote is
neither guessed at nor overwritten; the current version and no readable version are admitted.
The fields of a state file (`Acorn.Host.Viewer.PersistedState.fields`) are its
`schema_version` member when it has one, whose value that admission has already judged, its
`child` member when it has one, and the six fields of state.

The complete state schema refuses unknown fields, partial identity and a schema version that is a
natural number other than the current one. For a file that is decoded, one decision
(`Acorn.Host.Viewer.PersistedState.admit`) gives both the state admitted and where its
intent came from (`Acorn.Host.Viewer.StartSource`). The intent the file records is kept
only when the file names the current version and names the child record of this launch, which
must have one: the saved intent was then written by a viewer whose supervisor would start the
same child. In every other case the state keeps every field but its intent, which is admitted as
stopped: a file whose version does not read as the current one, because it has no
`schema_version` member or one that is not a number spelled in decimal digits alone, which is
read as an earlier version's file whatever `child` member it holds (the viewer wrote none before
the file carried a version); a file whose `child` member is absent,
is not an array of strings or names another record; and any file read by a launch that has no
record. The intent is the one field whose value an operator may never have chosen, and the other
fields are kept as written. Where the state a viewer starts from came from is one of four cases.
The run directory held no state file (`Acorn.Host.Viewer.StartSource.absent`). The state
file's version does not read as the current one: an earlier version's file, whose intent was
read as stopped (`Acorn.Host.Viewer.StartSource.earlier`). The state file names the schema
this viewer writes and this launch's child, or records a stopped intent; its intent is the one
it records (`Acorn.Host.Viewer.StartSource.saved`). The state file names the schema this
viewer writes and a running intent that was not given for this launch's child: the file names
another child record or none, or this launch has none; its intent was read as stopped
(`Acorn.Host.Viewer.StartSource.other`). The state admitted from a state file
(`Acorn.Host.Viewer.PersistedState.decode`) is the first component of that decision, so
the state and the account of where its intent came from are one decision. A private lemma
(`PersistedState.decode_stopped`) says that a state the decoder returns intends to stay stopped
unless the file names the current schema and the child record of this launch.

The statements about the decoder in full are these. A state the decoder returns for a file whose
version does not read as the current one intends to stay stopped: for every child record a
launch may have, or none, every JSON value whose `schema_version` member is absent, is not a
number spelled in decimal digits alone or spells another number, and every state the decoder
returns for it (`Acorn.Host.Viewer.PersistedState.decode_earlier`). A state the decoder
returns for a file that does not name this launch's child record intends to stay stopped: for
every launch that has no child record, and every launch whose record differs from the one the
JSON value's `child` member names, or that reads a value with no such record, every state the
decoder returns for the value (`Acorn.Host.Viewer.PersistedState.decode_unbound`). The
decoder returns a running intent only under the current schema version and for this launch's
child: for every child record a launch may have, or none, every JSON value and every state the
decoder returns for it that intends to run, the value's `schema_version` member spells the
current version, the launch has a child record, and the value's `child` member names that record
(`Acorn.Host.Viewer.PersistedState.decode_running`). The decoder returns an error for a
state file that names another schema version: for every child record a launch may have, or none,
and every JSON value whose `schema_version` member spells a natural number other than the
current version (`Acorn.Host.Viewer.PersistedState.decode_other`). The decoder returns an
error for a state file whose schema version spells a number of `2 ^ 64` or more: for every child
record a launch may have, or none, and every JSON value whose `schema_version` member is a
number whose spelling `Acorn.Digits.read` reads as a natural number of `2 ^ 64` or more
(`Acorn.Host.Viewer.PersistedState.decode_wide`).

The child record. A word of a child record that the state file can hold as written is printable
ASCII with no quotation mark and no backslash, so its JSON spelling is the word between
quotation marks (`Acorn.Host.Viewer.childWordAdmitted`). The room a child record may take
in the state file, which a viewer reads within 4096 bytes, is 2048: the lengths of its words,
with three more for each word's quotation marks and comma
(`Acorn.Host.Viewer.childBudget`). A child record the state file can hold has at least one
word, every word admitted, within the budget (`Acorn.Host.Viewer.childAdmitted`). The
digest of a file's content (`Acorn.Host.Viewer.fileDigest`) is 64-bit FNV-1a over every
byte, in order, a function of the bytes alone: Landon Curt Noll, Kiem-Phong Vo, Donald Eastlake
3rd and Tony Hansen, The FNV Non-Cryptographic Hash Algorithm, RFC 9923 (2026), sections 2,
5, and 8.2.2 (`https://www.rfc-editor.org/rfc/rfc9923.html`); the step and the offset basis are
those of `packages/acorn-contracts-exec/AcornContracts/Rng.lean` (with `Acorn.Rng.fnv_byte` separating two byte strings differing in a
single byte). It tells two files apart against accident and not against forgery.
`Acorn.Rng` also implements seeded word streams after Sebastiano Vigna's SplitMix64
reference (`https://prng.di.unimi.it/splitmix64.c`, 2015, next) and David Blackman and Sebastiano
Vigna's xoshiro256\*\* reference (`https://prng.di.unimi.it/xoshiro256starstar.c`, 2018, rotl and
next), where `Acorn.Rng.SplitMix64.next` intentionally adds `Acorn.Rng.increment` both when
advancing state and inside `Acorn.Rng.mix64` (`Acorn.Rng.splitmix_two_offsets`) and raw all-zero
`Acorn.Rng.Xoshiro256` state remains admitted (`Acorn.Rng.Xoshiro256.zero`); these total
deterministic functions establish no IID or uniform-seed hypothesis, and RNG distribution results
depend on separate source-word hypotheses in `AcornVerif.CurrentRng` and `AcornVerif.Rng` (for
example, `Acorn.Rng.Xoshiro256.nextBelow` uses multiply-high scaling without rejection,
leaving 7 of the 9 grid actions with one extra preimage because `2^64 % 9 = 7`;
`AcornVerif.next_below_bin_card`, `next_below_bins_within_one`, and
`next_below_word_bins_within_one` (in `AcornVerif.Rng`) prove the exact preimage count `⌈(k+1)·W/n⌉ − ⌈k·W/n⌉` and
within-one bin bound generalized over word size `W` to avoid computing with `2^64`, yielding
`(2^64 + 2)/3` vs `(2^64 − 1)/3` preimages at `n = 3`). What a viewer reads of the file of the program its
supervisor would start (`Acorn.Host.Viewer.ProgramReading`) is the length of the file in
bytes and the digest of every byte of the file, in order. It is a function of the bytes read
alone, so it does not depend on what the state file can hold;
`Acorn.Host.Viewer.ProgramReading.of` is the reading of a file's content, read whole. The
record of the child a viewer's supervisor would start (`Acorn.Host.Viewer.childRecord`)
holds, as far as the viewer can read it before it starts it, the executable's path, the length
in bytes and the digest of the content read from the file at that path, and the argument vector
at a fixed reference launch (`Acorn.Host.Viewer.referenceLaunch`). At that launch the
words that carry the run's identity take fixed values, since the identity the state file holds
decides them at each launch. Two launches have the same child, for the purpose of a saved
running intent, exactly when both have a record and the records are equal word for word, so two
files of equal length and equal digest are taken as one. A launch has no record when sameness
cannot be established: a command given to a shell, whose process depends on the working
directory, the environment and the files the command names; an executable whose file cannot be
read whole; or words the state file cannot hold. The `child` member of a state file
(`Acorn.Host.Viewer.childText`) is the record's words as a JSON array of strings, and
`null` when the launch has no record or its record cannot be held. Serialization
(`Acorn.Host.Viewer.PersistedState.encode`) contains only closed spellings, numeric digits
and the admitted words of the child record of the viewer that writes it.

Reading and writing the file. Missing files and refused files have different result
constructors, so a caller cannot mistake a parse failure for a successful restore
(`Acorn.Host.Viewer.StateRead`): the run directory holds no entry named `state.json`
(`Acorn.Host.Viewer.StateRead.missing`); IO, syntax or schema refused the prior file, an
entry that cannot be opened included (`Acorn.Host.Viewer.StateRead.refused`); or the
complete state was admitted, with where its intent came from
(`Acorn.Host.Viewer.StateRead.restored`). The read
(`Acorn.Host.Viewer.RunDirectory.readState`) is bounded and preserves the distinction
between missing and malformed state. Only the absence of the directory entry, which Lean's
symlinkMetadata reads without following a symbolic link, is a missing state. An entry that
exists is opened only when symlinkMetadata reports a regular file
(`Acorn.Host.Viewer.admitRegularFileType`): anything else, including any symbolic link, a
directory, a pipe or a device, is refused before it is opened, so the read never follows links
or waits on an entry that cannot supply a finite document. The metadata check and open are
separate calls, so this rests on the run directory's stable-path assumption like the rest of
the reader. Every state the actor writes
goes through `Acorn.Host.Viewer.RunDirectory.writeState` with the record of its own
configuration's child. Publication uses an exclusively created temporary file under the run
directory's IO mutex and renames it onto `state.json` after a complete write and flush: failures
before the rename never replace the target, whereas an indeterminate rename error can leave
either the original or the newly renamed entry. Exclusive single-viewer run-directory ownership
(each `Acorn.Host.Viewer.RunDirectory.open` allocates fresh per-process IO mutexes),
filesystem stability, and POSIX rename remain the run directory's trust boundary; no power-loss
durability is claimed.

The actor. What the actor compares before it starts the configuration's child is
`Acorn.Host.Viewer.ChildProgram`. The bootstrap builds the constructor from the launch
itself, `Acorn.Host.Viewer.ChildProgram.ranked` for the core beside the viewer and
`Acorn.Host.Viewer.ChildProgram.fixed` for a command given to a shell, so the two are told
apart by construction and not by whether the state file can hold a record of the child. A fixed
command is spawned with no reading. The ranked constructor holds what this viewer read of the
executable's file when it started, none when the file could not be read whole, and the one
action that reads it. The bootstrap ran the action for the first and the actor runs it again
once before every start, before the launch is recorded, so what is compared was read the same
way. The configuration holds the record of the child it starts
(`Acorn.Host.Viewer.SupervisorConfig.child`), written with every state this viewer saves,
and none when sameness with another launch's child cannot be established or the state file
cannot hold the record; the comparison before a start does not read it. It also holds what the
actor compares before every start of the child
(`Acorn.Host.Viewer.SupervisorConfig.program`). The three refusals of a start of the
ranked core are texts: its file reads now but not as it read when this viewer started
(`Acorn.Host.Viewer.childDiffers`); its file cannot be read whole now, though it could
when this viewer started (`Acorn.Host.Viewer.childUnreadable`); its file could not be read
whole when this viewer started (`Acorn.Host.Viewer.childUnread`). Each says what clears
the refusal and directs no run. A private function of the actor (`Supervisor.refusal`) gives why
the configuration's child may not be started now, and nothing when it may. A fixed command is
never refused there. The ranked core is refused when its file could not be read whole when this
viewer started, cannot be read whole now, or reads now otherwise than it did then, whether or
not the state file can hold a record of the child. The actor asks once before each start, the
first and every restart, before the launch is recorded.

Each case of the actor's call (`Supervisor.call`) performs the native operation its call names,
except that before recording a launch it checks `Supervisor.refusal` first.
The reading is made before the launch is recorded, when the call's argument says the state to
write is the one that marks a launch as attempted (`Acorn.Host.Viewer.Pending.launch`). A
refusal there writes nothing and spawns nothing: the call's result is the write's error with the
reason, which the step treats as a launch that could not be recorded, so the run stops. Every
refusal is printed on standard error and reported in the page by the step, as the reason of the
failed call. The actor hands the step an operator's Start only for a Start queued by
`Acorn.Host.Viewer.Supervisor.submit` (the `--start` flag) or
`Acorn.Host.Viewer.Supervisor.submitControl` (the HTTP control endpoint),
and the bootstrap passes the state it built
or read to `Acorn.Host.Viewer.Supervision.start`. The supervisor is constructed
(`Acorn.Host.Viewer.Supervisor.new`) only after the bootstrap has admitted the initial
state. A state built with no state file (`Acorn.Host.Viewer.StartSource.absent`), or read
from a current-version file taken with the intent it records
(`Acorn.Host.Viewer.StartSource.saved`), is published there, before the listener binds. A
state read from an earlier version's file, whatever intent it records
(`Acorn.Host.Viewer.StartSource.earlier`), or from a current-version file with a running
intent when this launch lacks a child record (including a `--cmd` launch, whose own running file
records `"child":null`) or its record does not match the file's
(`Acorn.Host.Viewer.StartSource.other`), is not published there
(`Acorn.Host.Viewer.StartSource.kept`). A launch relies on no unpublished state either way, since the attempted launch
is saved before the spawn. The initial server-held lifecycle state settled via
`Acorn.Host.Viewer.Broadcast.settle` (and read into
`Acorn.Host.Viewer.BroadcastSnapshot`) is the start's.

The bootstrap. The bootstrap admits configuration and durable state, binds loopback HTTP, then
drives the serial supervisor. It gives the supervisor a running intent only from a state file
that holds one, names the current schema and names the record of the child this launch starts.
The one reading of the ranked core's program (readProgram in `lean/NativeApp/Viewer.lean`) is
the length and the digest of the content read whole from the regular file at the executable's path
(requiring regular-file metadata before reading), and none when the entry is not a regular file or
cannot be read whole. The bootstrap's configuration of the supervisor
(supervisorConfig in the same file) gives the supervisor's child, what is compared before it is
started, and its record. The ranked child is the core beside the viewer's program, named by its
path with explicit arguments. The configuration holds the action that reads its file and the
reading that action gave at start. The comparison is held in memory and does not depend on the
record, on the run directory's path or on what the state file can hold. The record written to
the state file is the path, that reading and the arguments at the reference launch, and none
when the file could not be read or the state file cannot hold those words. Whether the viewer
leaves the state file as it is until its listener is bound is
`Acorn.Host.Viewer.StartSource.kept`. The one line that says why the run a viewer starts
with is shown stopped, and nothing when it is not, is `Acorn.Host.Viewer.startAccount`,
so a person who finds the run stopped is told why and what starts it. The relay of standard input under `--control-stdin` is `/bin/cat` (`Acorn.Host.StopFlag.withCommands` in `lean/Acorn/Host/Control.lean`), where `Acorn.Host.controlWhitespace` trims exact Unicode White\_Space codepoints (`9..13`, `32`, `133`, `160`, `5760`, `8192..8202`, `8232`, `8233`, `8239`, `8287`, `12288`) before matching case-sensitive `"stop"`, spawning `/bin/cat` with inherited stdin, piped stdout, and null stderr (keeping core stdout/stderr uninherited, checking IO.checkCanceled around bounded byte-by-byte reads decoded through `Acorn.Host.ControlLineDecoder` with `Acorn.Host.controlLineCapacity` = 4096 bytes so oversized suffixes are discarded through `\n` and non-UTF-8 lines are ignored, absorbing stderr write errors, and cancelling/reaping `/bin/cat` on exit without waiting on an external stdin owner); cleanup via closeCommandSource (shared by `lean/NativeApp/Core.lean` and `lean/NativeApp/Viewer.lean`) proves no shutdown deadline and no progress guarantee after native IO failure (propagating any tryWait or kill error before reaping the relay or joining the reader, and waiting without a deadline if child.wait blocks). Unbounded host loops iterate over an injected total capability `Acorn.Host.Forever` (`lean/Acorn/Host/Forever.lean`), instantiated at the four OS executable entry points (`Entry.AcornCore`, `Entry.AcornViewer`, `Entry.MicroduckHost`, `Entry.WireAgent`) by `Entry.Forever.unbounded` and `Entry.Forever.loopIO` in `lean/Entry/Forever.lean` (outside the Regula claim because RG1006 refuses `partial_fixpoint` on claimed definitions), specializing directly to `IO` so Lean v4.36.0 inlines bind and emits C self tail-jumps (`Lean/Compiler/LCNF/EmitC.lean`, lines 527–531 and 725–747; verified in IR and Entry/Forever.c by `AcornTools.Native.IRCheck` and `AcornTools.Native.Routes`) without stack growth, making no termination claim for non-exiting loop bodies.
In `lean/NativeApp/Viewer.lean`, pollBrowser clears the child handle once tryWait consumes the exit status so the child is never waited on again; desktop browser opening (openBrowser, selecting validated regular-file `/usr/bin/open` on macOS or `/usr/bin/xdg-open` on Linux via `NativeApp.browserOpenerCommand`, proved in `NativeApp.browserOpenerCommand_fixed_paths` and `NativeApp.browserOpenerCommand_absolute`, and spawned in a new session with setsid enabled) never holds a worker or blocks viewer exit and is polled once more at shutdown so a still-running detached opener survives process exit; the main `NativeApp.runViewer` loop over its `Acorn.Host.Forever` capability has no break and exits only by returning or throwing; and in its cleanup block, supervisor shutdown runs while HTTP remains alive during wind-up before the server shutdown wait releases the server's sole shutdown waiter.
