# Inspect the rendered change

Use the viewer built from the reviewed checkout. Follow
[Running a program](../../../../CONTRIBUTING.md#running-a-program) and
the Test instructions in [the runbook](../../../../.no-mistakes.yaml).
The runbook owns the exact commands and required checks.

**Default inspection.** Follow “Driving the viewer” with its explicitly
stopped state, fresh directory and `--cmd false`. The only child Start can
launch is `false`. Inspect the initial page, the failed start and the end of
automatic retries when the runbook requires them. Without owner authorization,
leave states requiring a real core uninspected and report that limit.

**Additional live inspection.** For design work outside Band-1 PR validation,
first identify the rendering question that source inspection cannot settle.
Check the owner's authorization recorded in the change's intent before
starting a core, pressing Start with a real child or using earlier material.
Only the specific runs and actions covered there are permitted. Follow the
runbook's path checks and memory admission. Use fresh temporary directories
outside the checkout unless the owner specifies another location. Protect
existing runs. Respect the authorized stop condition, request cooperative
shutdown and confirm the outcome. Reuse an authorized capture for layout
questions it can already answer. Never manufacture telemetry.

In either case, use a fresh browser profile and inspect the relevant panels,
controls and lifecycle states against `docs/viewer-ux.md`. Check the desktop
and compact views, with the affected disclosures open as well as closed.
For an authorized populated view, check which information follows the selected
frame, which stays current and how the page explains missing data. Identify
the states actually seen. A visual inspection establishes no learning result.

Use supported browser tools. Read DOM values/styles alongside pixels when they
resolve the question. Derive contrast from actual colors and inspect font sizes,
refresh/stream cadence and redraw behavior where relevant; do not infer these from screenshots.
If using headless Chrome, note that `?stream=1` keeps `/stream/stage.bmp` open
(`multipart/x-mixed-replace`), so use a wall-clock timeout rather than virtual time
when inspecting stream mode.

Keep only captures that help the current review or explain a PR finding.
Recheck changed rendering after a repair; do not repeat unaffected captures.
Successful scratch is disposable. Existing maintained viewer screenshots are
updated only when their depicted surface changes.
