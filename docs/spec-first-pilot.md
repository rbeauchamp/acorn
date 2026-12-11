# Intent-first pilot report (historical pointer)

This file is retained permanently at `docs/spec-first-pilot.md` so string citations in `lean/AcornVerif/Intent/Delegation.lean` and `lean/AcornVerif/Intent/Required.lean` (and historical entries in Git history for retired *lean/AcornVerif/Intent/OwnersLog.lean*) remain intact. The full historical report from `#177` is preserved verbatim in Git history.

The durable methodological decision extracted from the pilot—applying `lean-intent` strictly at Acorn's system-level contracts while marking internal helper specifications as delegated engineering design—now lives in [ADR-0004: Intent-first formal specification at system contracts](adr/0004-intent-first-formal-specification-method.md) and [the mission contract](mission-contract.md).

## The decisions made on the owner's behalf

The pilot's two internal-function records (`AcornVerif.Intent.DayCycle.dayCycle` and `AcornVerif.Intent.Hash.hashes`) were authored as delegated engineering design under `agents-below-intent` (`lean/AcornVerif/Intent/Delegation.lean`), not owner intent, with delegated answers historically recorded in retired *lean/AcornVerif/Intent/OwnersLog.lean* (preserved in Git history; retired by [ADR-0010](adr/0010-retire-owners-log-and-keep-formal-intent-checks.md)) and summarized in [ADR-0004](adr/0004-intent-first-formal-specification-method.md).
