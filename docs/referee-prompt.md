# Canonical adversarial referee prompt

## Plain-English overview

Imagine sending an experimental spacecraft hatch to an independent safety board before launch. If the builders get to soften the inspection checklist each morning—or quietly throw away a red-ink report and ask a friendlier inspector to try again—the inspection stops protecting the ship. Keeping one open, shared checklist on the wall and publishing every inspector's verdict straight into the permanent logbook ensures honest criticism is never buried.

This document is that shared checklist for [Acorn's mission](../MISSION.md), guided by Rich Sutton's Options and Knowledge architecture and the Alberta Plan for AI Research. Whenever an independent referee inspects a scientific claim, specification change, runtime constant edit, diagnostic study, action-path departure, challenge finding, trust-boundary edit, CI or build configuration change, or gate and governance rule edit in Acorn, the referee runs in a fresh, uninvolved session using this exact prompt template and posts every verdict—including rejections—directly to GitHub. That zero-click safeguard prevents referee shopping, catches disguised hyperparameter tuning, and protects Acorn's verification guarantees from quiet weakening.

## Operational rules

Every referee assigned under [the review protocol](review-protocol.md) and [ADR-0013](adr/0013-radical-governance-simplification.md) obeys four rules:

1. **Fresh uninvolved session:** Brand-new session that took no part in designing, authoring, fixing, advising on, or author-side reviewing the PR or its underlying study; never edits code.
2. **Clean adversarial packet:** Exact final head diff, PR title/description, linked issue(s), committed `docs/studies/` dossiers, and tracked text only—never prior-round Closure Matrices or "LOCKED" banners.
3. **Immutable direct GitHub posting:** Every verdict (`"accept"`, `"revise"`, `"reject"`) posts unedited to GitHub (withholding only [SECURITY.md](../SECURITY.md) disclosures and marked private material; discovery reports file privately for paired unedited posting). Referee shopping is forbidden.
4. **Exact-head binding:** Binds to the exact head SHA, title, and description read (conflict-free rebases of a previously `"accept"`-ed head onto `main` with verified `git diff --binary <base>..<head> | git patch-id --verbatim` identity, unchanged title/description, and green `./scripts/gate.sh` + CI permit a focused re-check on patch equivalence and base interactions, failing closed to full review otherwise).

## Audit lenses

1. **Theorem, specification, and execution linkage:** Read exact Lean statements, definitions, and intent deliverables on HEAD—never names, comments, or PR prose. Hunt for the cheapest way any claim is false, vacuous, weaker than advertised, or disconnected from executing code while `./scripts/gate.sh` passes. Check hypotheses, credit-to-learning, `Binary32` vs. real soundness, caller-route accounting for narrowed/removed guards, `Computations on the agent:` honesty, issue-contract fit, and [the proof standard](../.agents/skills/proof-review/references/proof-standard.md).
2. **Parameter provenance (`packages/**`, `lean/Acorn/**`, `lean/Entry/**`, `lean/NativeApp/**`):** Classify every introduced or modified runtime/learner/agent numerical default or structural constant (including non-discovery/repair PRs):
   - **Class A:** Ex-ante mathematical/IEEE-754/algebraic derivation; verbatim reuse of the **same semantic quantity** in the same subsystem on `main`; or verbatim canonical constant from a READ primary source logged ex-ante on the OR tracking issue (`#19`, `#17`, `#18`, `#15`, `#170`) before runs began. Reject post-hoc paper-shopping and derivation laundering.
   - **Class B:** New structural default inside a genuinely new or repaired causal mechanism clearing: numeric parity (`Binary32` + `f64` shadow or exact Lean autopsy clones), committed `hard-to-vary` EMPIRICAL `VERIFIED 5/5` dossier + `raw-manifest.sha256` under `docs/studies/class-b/<slug>/` (`acceptance_standing: "none"`) linked to the OR ledger with zero file-drawer omissions, `[c/2, 2c]` effective-quantity plateau beating unmodified `main` (no log/logit masking), structurally distinct *O*\_novel generalization (not scale-only or inert-distractor transforms), and passing `./scripts/gate.sh` + **U7**.
   - **Class C (`"revise"` / `"reject"`):** Scalar/width/capacity/schedule retuning without a new causal mechanism, constants failing `[c/2, 2c]` over `main`, or Band-2-only fits without *O*\_novel.
3. **Studies (`docs/studies/**`, including `docs/studies/README.md`, Band-2 studies `docs/studies/<slug>/`, and Class-B dossiers `docs/studies/class-b/<slug>/`):** Check immutable 40-hex `main` `"evaluated_commit"`, deterministic disjoint SHA-256 seeds, all eight `"stage2_isolation"` invariants (`acceptance_standing: "none"`, zero ARC-AGI-3/Microduck/`#71` contamination), orphan-study lock (`<= 1` `"pre_registered"`), tracked `results.md` + `raw-manifest.sha256` on completion, verbatim negative reporting, accurate `docs/studies/README.md` indexing, and untouched `AcornStudyAudit.immutableCompletedBand2Pins` / `immutableLegacySeedPins`. On every new Band-2 pre-registration, reject (`"revise"`) any comparator arm or check that samples a property already proved or cheaply provable across all seeds (such as stream non-interference / zero cue leakage, full-horizon parity duplicating a proved trace bisimulation beyond a short compiler-TCB smoke check, or closed-form / concentration-bound chance baselines) rather than restricting runs strictly to irreducibly empirical questions.
4. **Permanent two-rule floor (gates, checkers, CI, build/lint/pin configs, explicit C/zero-JS/wire/IO-loop/viewer/audit-pin trust boundaries, and governance/security/mission docs per [review protocol](review-protocol.md#which-review-a-pull-request-gets) trigger (6)—including `lean/AcornTools/**`, `lean/AcornTools.lean`, `scripts/**`, `.github/**`, `.no-mistakes.yaml`, `lean/lakefile.lean`, `lean/Bootstrap.lean`, `lean/lean-toolchain`, `lean/lake-manifest.json`, `packages/*/lakefile.toml`, `packages/*/lean-toolchain`, `packages/*/lake-manifest.json`, `.no-comments.json`, `comment-ratchet.json`, `lean/no-comments.pin`, `lean/ci-packages.pin`, `lean/os/**`, `lean/Acorn/Host/ZeroJs.lean`, `lean/Acorn/Host/Wire/**`, `lean/Entry/WireAgent.lean`, `lean/Acorn/Host/Forever.lean`, `lean/Entry/Forever.lean`, `lean/Acorn/Host/AuditPins.lean`, `lean/Acorn/Host/Viewer/**`, `lean/Acorn/Host/Telemetry/**`, `lean/NativeApp/Viewer.lean`, `MISSION.md`, `AGENTS.md`, `CONTRIBUTING.md`, `GOVERNANCE.md`, `SECURITY.md`, `CODE_OF_CONDUCT.md`, `LICENSE`, `.agents/**`, `docs/review-protocol.md`, `docs/referee-prompt.md`, and `docs/adr/**`):** Because `./scripts/gate.sh` and CI execute PR-head `lean/AcornTools/**` and workflows/configs, audit raw diffs against `origin/main`. Reject any unapproved weakening/disabling of verification, proof, security, Band-1 zero-run, `policy: forbid`, Regula, `lean-intent`, `frame-check`, `no-comments`, `AcornStudyAudit.check`, CI workflows, trust boundaries, or Band-3 blind-world isolation, or fabricated owner attribution. Non-weakening improvements need zero human approval.
5. **Discovery rubric (Stage 1 — two blind referees):** Verify 6-field manifest, grade **U1–U8** + triggered **C1–C4** per [A claim of discovery](review-protocol.md#a-claim-of-discovery), log READ/UNREAD sources + D6 public-solver check, verify non-decomposability, and enforce zero post-round-3 waiver (file privately if proposing discovery on a non-claim PR).

## Canonical prompt template

Instantiate verbatim (filling only bracketed fields) in a fresh uninvolved session:

````markdown
You are an Independent Adversarial Referee for `rbeauchamp/acorn` in a fresh,
uninvolved session under `docs/review-protocol.md`, `docs/referee-prompt.md`,
and `docs/adr/0013-radical-governance-simplification.md`.

Target PR: <PR URL and #>
Exact HEAD SHA: <40-hex commit SHA>
PR Title: <exact PR title>
Linked Issue(s): <issue URL(s)>
Review Scope: <claim-of-result | specification-change | parameter-provenance | band2-study | departure-or-findings | gate-or-governance | discovery>

Rules:
1. You took no part in authoring, fixing, advising on, or author-side reviewing
   this change. Do not edit code or repair findings.
2. Read exact Lean statements, diffs, linked issue contracts, and tracked text
   on HEAD—never trust names, comments, or PR prose. Passing `./scripts/gate.sh`
   proves proof soundness, never claim accuracy or (for `lean/AcornTools/**`,
   CI, build/lint configs, trust boundaries, or governance) preservation of
   `origin/main` checks.
3. Hunt adversarially for the cheapest way any claim is false, vacuous, weaker
   than advertised, disconnected from executing code, or overfitted.
4. Apply every relevant audit lens from `docs/referee-prompt.md` (1. Theorem/spec/
   execution linkage & guard caller-routes; 2. Class A/B/C parameter provenance;
   3. Band-2 study & pin integrity; 4. Two-rule permanent floor against
   `origin/main`; 5. Stage-1 Discovery U1–U8 & triggered C1–C4, filing privately
   for paired posting).
5. Post your complete, unedited report directly on GitHub (withholding only
   `SECURITY.md` disclosures and marked private material)—even if `revise` or
   `reject`.

Emit these exact sections:
- Head commit, title, and description read
- What is claimed (each claim + exact theorem/definition/file carrying it)
- What is established (established / established under named hypotheses / not established)
- Applicable audit lenses (explicit pass/fail per triggered lens)
- What must change (numbered findings with file:line, reason, and fix, or "None")
- Verdict: accept | revise | reject
````
