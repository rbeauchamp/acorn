#!/bin/bash
# The merge gate: provision the pinned dependencies, then run every merge check against
# the Git checkout's clean HEAD tracked stage-0 regular files (ignoring unrelated
# untracked working-copy entries subject to the fail-closed refusals and local-checkout
# hypotheses documented in docs/verification.md). no-mistakes runs it as the Test step's
# command (.no-mistakes.yaml); `./scripts/gate.sh provision` stops after provisioning,
# as the build that no-mistakes stores for later runs does. Optional local-only env
# ACORN_LOCAL_MAX_MODULE_SECS (0 < N <= 30) strictly tightens the per-module PR-touched
# elaboration ceiling without ever loosening CI's 30 s PR-touched or 45 s universal caps.
set -euo pipefail

usage='usage: ./scripts/gate.sh [provision]'
case "$*" in
  '') provision_only=0 ;;
  provision) provision_only=1 ;;
  *) echo "$usage" >&2; exit 2 ;;
esac
cd "$(dirname "$0")/.."
export PATH="${ELAN_HOME:-$HOME/.elan}/bin:/opt/homebrew/bin:/usr/local/bin:$PATH"
# The local merge gate always runs the complete unsharded in-tree Regula proof verdict.
unset REGULA_FULL REGULA_PROOF REGULA_SHARD REGULA_RECEIPT_OUT ACORN_NATIVE_AUDIT_METRICS_DIR

is_ci=0
if [[ "${CI:-}" == 'true' || "${CI:-}" == '1' || "${GITHUB_ACTIONS:-}" == 'true' ]]; then
  is_ci=1
fi

module_local_strict_fail_ms=0
module_local_strict_label=''
if [[ -n "${ACORN_LOCAL_MAX_MODULE_SECS:-}" ]]; then
  if [[ "$is_ci" == 1 ]]; then
    echo 'gate: ACORN_LOCAL_MAX_MODULE_SECS is local-only and cannot be set when CI=true, CI=1, or GITHUB_ACTIONS=true' >&2
    exit 2
  fi
  if [[ ! "$ACORN_LOCAL_MAX_MODULE_SECS" =~ ^[0-9]+(\.[0-9]+)?$ ]]; then
    echo "gate: invalid ACORN_LOCAL_MAX_MODULE_SECS='$ACORN_LOCAL_MAX_MODULE_SECS' (expected positive number <= 30)" >&2
    exit 2
  fi
  module_local_strict_fail_ms=$(LC_ALL=C awk -v v="$ACORN_LOCAL_MAX_MODULE_SECS" '
    BEGIN {
      val = v + 0
      if (val <= 0 || val > 30) {
        print "INVALID"
      } else {
        ms = int(val * 1000 + 0.5)
        if (ms < 1 || ms > 30000) {
          print "INVALID"
        } else {
          print ms
        }
      }
    }
  ')
  if [[ ! "$module_local_strict_fail_ms" =~ ^[1-9][0-9]*$ ]] || (( module_local_strict_fail_ms > 30000 )); then
    echo "gate: invalid ACORN_LOCAL_MAX_MODULE_SECS='$ACORN_LOCAL_MAX_MODULE_SECS' (must satisfy 0 < value <= 30; cannot loosen 30s CI ceiling)" >&2
    exit 2
  fi
  module_local_strict_label="${ACORN_LOCAL_MAX_MODULE_SECS}s"
fi

step() { printf 'gate: %s at %s (%d s)\n' "$1" "$(date -u +%H:%M:%SZ)" "$SECONDS"; }

admit_tracked_helper() {
  local root="$1" require_clean="$2" top prefix real_root real_top
  local rec='' line meta path mode oid stage extra count=0 vrec='' vcount=0
  local helper='scripts/tracked-files.sh'
  [[ -n "$root" && ! -L "$root" && -d "$root" && ! -L "$root/scripts" && -d "$root/scripts" &&
    ! -L "$root/$helper" && -f "$root/$helper" ]] || return 1
  top=$(git --no-optional-locks -C "$root" rev-parse --show-toplevel) || return 1
  prefix=$(git --no-optional-locks -C "$root" rev-parse --show-prefix) || return 1
  [[ -n "$top" && -z "$prefix" ]] || return 1
  real_root=$(cd "$root" && pwd -P) || return 1
  real_top=$(cd "$top" && pwd -P) || return 1
  [[ "$real_root" == "$real_top" ]] || return 1
  while IFS= read -r -d '' line; do
    rec="$line"
    count=$((count + 1))
  done < <(git --no-optional-locks --literal-pathspecs -C "$root" -c core.quotePath=false ls-files --stage -z -- "$helper")
  (( count == 1 )) || return 1
  meta="${rec%%$'\t'*}"
  path="${rec#*$'\t'}"
  IFS=' ' read -r mode oid stage extra <<< "$meta"
  [[ "$meta" != "$rec" && -z "${extra:-}" && "$path" == "$helper" &&
    "$stage" == "0" && ( "$mode" == "100644" || "$mode" == "100755" ) &&
    "$oid" =~ ^[0-9a-f]{40}([0-9a-f]{24})?$ ]] || return 1
  if [[ "$require_clean" == 1 ]]; then
    git --no-optional-locks -C "$root" rev-parse --verify -q HEAD >/dev/null || return 1
    git --no-optional-locks -C "$root" diff-index --cached --quiet --ignore-submodules=none HEAD -- "$helper" || return 1
    git --no-optional-locks -C "$root" -c core.symlinks=true -c core.fsmonitor=false diff --no-ext-diff --no-textconv --quiet --ignore-submodules=none HEAD -- "$helper" || return 1
    while IFS= read -r -d '' line; do
      vrec="$line"
      vcount=$((vcount + 1))
    done < <(git --no-optional-locks --literal-pathspecs -C "$root" -c core.quotePath=false ls-files -v -z -- "$helper")
    [[ "$vcount" == 1 && "$vrec" == "H $helper" ]] || return 1
  fi
}

nc_pin='lean/no-comments.pin'
sc_pin='scripts/shellcheck.pin'
ci_pkg_pin='lean/ci-packages.pin'
admit_tracked_helper . 1 || {
  echo "gate: scripts/tracked-files.sh failed pre-execution Git admission" >&2
  exit 1
}
./scripts/tracked-files.sh admit-file --clean . \
  scripts/tracked-files.sh scripts/gate.sh scripts/lean.sh scripts/verify.sh scripts/regula.sh scripts/shellcheck.sh scripts/ci-packages.sh scripts/profile-proof-cpu.sh "$nc_pin" "$sc_pin" "$ci_pkg_pin"
if [[ -L lean || ! -d lean || ! -f "$nc_pin" || -L "$nc_pin" ]]; then
  echo "gate: missing or non-regular pin file: $nc_pin" >&2
  exit 1
fi
{
  IFS= read -r nc_line1 &&
    IFS= read -r nc_line2 &&
    IFS= read -r nc_line3 &&
    ! IFS= read -r nc_extra &&
    [[ -z "$nc_extra" ]]
} < "$nc_pin" || {
  echo "gate: malformed pin file: $nc_pin" >&2
  exit 1
}
if [[ ! $nc_line1 =~ ^VERSION=(v[0-9]+\.[0-9]+\.[0-9]+)$ ]] ||
    [[ ! $nc_line2 =~ ^DARWIN_SHA256=([0-9a-f]{64})$ ]] ||
    [[ ! $nc_line3 =~ ^LINUX_SHA256=([0-9a-f]{64})$ ]]; then
  echo "gate: malformed pin values in $nc_pin" >&2
  exit 1
fi
nc_version="${nc_line1#VERSION=}"
nc_darwin_sha256="${nc_line2#DARWIN_SHA256=}"
nc_linux_sha256="${nc_line3#LINUX_SHA256=}"

case "$(uname -s)-$(uname -m)" in
  Darwin-arm64)
    nc_target='darwin-arm64'
    nc_sha256="$nc_darwin_sha256" ;;
  Linux-x86_64)
    nc_target='linux-x86_64'
    nc_sha256="$nc_linux_sha256" ;;
  *)
    echo "gate: unsupported platform for no-comments: $(uname -s)-$(uname -m)" >&2
    exit 1 ;;
esac

verify_sha256() {
  local expected="$1" file="$2" actual
  [[ -f "$file" && ! -L "$file" ]] || return 1
  if ! command -v openssl >/dev/null 2>&1; then
    echo 'gate: OpenSSL is unavailable for SHA-256 verification' >&2
    return 1
  fi
  actual=$(openssl dgst -sha256 -r "$file" | awk '{print $1}') || return 1
  [[ "$actual" == "$expected" ]]
}

nc_pkg_dir='lean/.lake/packages'
nc_root="$nc_pkg_dir/.no-comments"
nc_dir="$nc_root/$nc_version"
nc_bin="$nc_dir/no-comments"

check_nc_cache_dirs() {
  local mode="$1" dir
  for dir in lean lean/.lake "$nc_pkg_dir"; do
    if [[ -L "$dir" || ! -d "$dir" ]]; then
      echo "gate: cache parent must be a real directory: $dir" >&2
      return 1
    fi
  done
  for dir in "$nc_root" "$nc_dir"; do
    if [[ -L "$dir" ]]; then
      echo "gate: refusing symlinked cache directory: $dir" >&2
      return 1
    elif [[ -e "$dir" && ! -d "$dir" ]]; then
      echo "gate: refusing non-directory cache path: $dir" >&2
      return 1
    elif [[ ! -d "$dir" && "$mode" != allow-missing ]]; then
      echo "gate: missing cache directory: $dir" >&2
      return 1
    fi
  done
}

ensure_nc_cache_dirs() {
  check_nc_cache_dirs allow-missing || return 1
  [[ -d "$nc_root" ]] || mkdir "$nc_root" || return 1
  [[ -d "$nc_dir" ]] || mkdir "$nc_dir" || return 1
  check_nc_cache_dirs require-present
}

gate_scratch=''
post_logs=''
native_audit_metrics=''
stage1_log=''
stage2p1_log=''
stage2p2_log=''
stage2p3_log=''
stage2p4_log=''
stage2_log=''
post_checks_pid=''
fg_child_pid=''
fg_tee_pid=''
fg_tee_rd_open=0
fg_tee_wr_open=0
fg_reap_open=0
sup_ctrl_open=0
summary_written=0
summary_table_written=0
warnings_emitted=0
timings_logged=0
bg_supervisor_launched=0

# Per-check hard process-group SIGKILL deadlines (matching verify.sh's 360-second
# no-grace-period discipline) and early-warning target budgets in seconds.
# Hosted CI (CI=true / GITHUB_ACTIONS=true) keeps dedicated-runner deadlines unchanged;
# local non-CI runs apply finite shared-host headroom while preserving every early-warning
# budget target and verify.sh's 360-second per-stage cap unchanged.
if [[ "$is_ci" == 1 ]]; then
  nc_admit_timeout_s=60
  regula_timeout_s=600
  intent_timeout_s=180
  frame_timeout_s=120
  nc_timeout_s=300
else
  nc_admit_timeout_s=120
  regula_timeout_s=900
  intent_timeout_s=360
  frame_timeout_s=300
  nc_timeout_s=600
fi
provision_budget_s=480
stage_warn_budget_s=305
verify_budget_s=360
native_audit_budget_s=45
regula_budget_s=240
nc_budget_s=180
gate_budget_s=600
job_budget_s=900

# Single-module elaboration budget thresholds (zero extra Lean invocations on CI;
# local non-CI runs serially re-verify 1..8 flagged untouched modules in isolation
# via scripts/profile-proof-cpu.sh --max-module-secs 45 before failing on contended
# parallel wall-clock timings): matches Verify / build hard ceilings (>= 30s
# PR-touched, >= 45s universal, > 20s warn), plus calibrated local fast-workstation
# warnings/alerts (>= 8s warn, >= 10s alert) and optional ACORN_LOCAL_MAX_MODULE_SECS
# strict local cap (0 < N <= 30).
module_warn_ms=20000
module_touched_fail_ms=30000
module_universal_fail_ms=45000
module_universal_fail_secs=45
module_universal_recheck_max=8
module_recheck_timeout_s=600
if [[ "$is_ci" == 1 ]]; then
  module_local_touched_warn_ms=0
  module_local_touched_alert_ms=0
else
  module_local_touched_warn_ms=8000
  module_local_touched_alert_ms=10000
fi

provision_dur=''
provision_start=''
provision_state='not reached'
stage1_dur=''
stage1_start=''
stage1_state='not reached'
stage1_rc=''
stage2p1_dur=''
stage2p1_start=''
stage2p1_state='not reached'
stage2p1_rc=''
stage2p1_ran=0
stage2p2_dur=''
stage2p2_start=''
stage2p2_state='not reached'
stage2p2_rc=''
stage2p2_ran=0
stage2p3_dur=''
stage2p3_start=''
stage2p3_state='not reached'
stage2p3_rc=''
stage2p3_ran=0
stage2p4_dur=''
stage2p4_start=''
stage2p4_state='not reached'
stage2p4_rc=''
stage2p4_ran=0
stage2_dur=''
stage2_start=''
stage2_state='not reached'
stage2_rc=''
stage2_ran=0
failed_verif_stage=''
failed_verif_rc=''
native_audit_dur=''
native_audit_state='not reached'
module_budget_dur=''
module_budget_start=''
module_budget_state='not reached'
module_budget_status='NOT_REACHED'
module_budget_over=0
module_budget_top_md=''
codeowners_touched_dur=''
codeowners_touched_start=''
codeowners_touched_state='not reached'
codeowners_touched_rc=1
codeowners_touched_line=''
nc_admit_dur=''
nc_admit_start=''
nc_admit_state='not reached'
regula_dur=''
regula_start=''
regula_state='not reached'
intent_dur=''
intent_start=''
intent_state='not reached'
frame_dur=''
frame_start=''
frame_state='not reached'
nc_exec_dur=''
nc_start=''
nc_state='not reached'
post_wall_dur=''
post_wall_state='not reached'
post_start=''
post_mode='serial'
post_checks_status=0
nc_jobs=''
local_lake_threads=''
nc_refusal=''
gate_passed=0
gate_verdict_state='1'
verified=1
module_budget_rc=1
audited=1
intended=1
framed=1
commented=1

format_duration() {
  local _out="$1" _secs="$2"
  printf -v "$_out" '%dm %02ds (%d s)' $((_secs / 60)) $((_secs % 60)) "$_secs"
}

detect_nc_jobs() {
  local cpus=4 jobs
  if command -v nproc >/dev/null 2>&1; then
    cpus=$(nproc 2>/dev/null || echo 4)
  elif command -v sysctl >/dev/null 2>&1; then
    cpus=$(sysctl -n hw.logicalcpu 2>/dev/null || echo 4)
  fi
  if [[ ! "$cpus" =~ ^[0-9]+$ ]] || (( cpus < 1 )); then
    cpus=4
  fi
  if [[ "$is_ci" == 1 ]]; then
    jobs=$((cpus - 1))
    if (( jobs < 1 )); then
      jobs=1
    elif (( jobs > 6 )); then
      jobs=6
    fi
  else
    jobs=$((cpus / 2))
    if (( jobs < 1 )); then
      jobs=1
    elif (( jobs > 4 )); then
      jobs=4
    fi
  fi
  printf '%d\n' "$jobs"
}

append_budget_warning() {
  local _out="$1" _phase="$2" _actual="$3" _budget="$4" _fa='' _fb='' _line=''
  format_duration _fa "$_actual"
  format_duration _fb "$_budget"
  if [[ "${GITHUB_ACTIONS:-}" == 'true' ]]; then
    printf -v _line '::warning title=Verify / gate budget::%s took %s (target <= %s).\n' \
      "$_phase" "$_fa" "$_fb"
  else
    printf -v _line 'gate: budget warning: %s took %s (target <= %s)\n' \
      "$_phase" "$_fa" "$_fb"
  fi
  printf -v "$_out" '%s%s' "${!_out}" "$_line"
}

status_label() {
  local _out="$1" _state="$2" _over="$3"
  if [[ "$_state" == '0' ]]; then
    if [[ "$_over" == '1' ]]; then
      printf -v "$_out" '%s' 'ok (over budget)'
    else
      printf -v "$_out" '%s' 'ok'
    fi
  elif [[ "$_state" == '137' ]]; then
    printf -v "$_out" '%s' 'killed (SIGKILL / timeout, exit 137)'
  elif [[ "$_state" =~ ^[0-9]+$ ]]; then
    if [[ "$_over" == '1' ]]; then
      printf -v "$_out" 'failed (exit %s, over budget)' "$_state"
    else
      printf -v "$_out" 'failed (exit %s)' "$_state"
    fi
  elif [[ "$_over" == '1' ]]; then
    printf -v "$_out" '%s (over budget)' "$_state"
  else
    printf -v "$_out" '%s' "$_state"
  fi
}

summary_phase_state() {
  local _out="$1" _state="$2" _early_abort="$3"
  if [[ "$_early_abort" == 1 && "$_state" == 'running' ]]; then
    printf -v "$_out" '%s' 'interrupted / unfinished'
  else
    printf -v "$_out" '%s' "$_state"
  fi
}

phase_elapsed_secs() {
  local _out="$1" _state="$2" _dur="$3" _start="$4" _now="$5"
  if [[ "$_dur" =~ ^[0-9]+$ ]]; then
    printf -v "$_out" '%s' "$_dur"
  elif [[ "$_state" == 'interrupted / unfinished' && "$_start" =~ ^[0-9]+$ ]] && (( _now >= _start )); then
    printf -v "$_out" '%s' $((_now - _start))
  else
    printf -v "$_out" '%s' ''
  fi
}

summary_phase_dur() {
  local _out="$1" _state="$2" _dur="$3" _start="$4" _now="$5" _elapsed='' _fd=''
  case "$_state" in
    'not reached'|'skipped'|'skipped ('*|'refused ('*)
      printf -v "$_out" '%s' '-' ;;
    'interrupted / unfinished')
      phase_elapsed_secs _elapsed "$_state" "$_dur" "$_start" "$_now"
      if [[ -n "$_elapsed" ]]; then
        format_duration _fd "$_elapsed"
        printf -v "$_out" '%s (interrupted)' "$_fd"
      else
        printf -v "$_out" '%s' 'unavailable (interrupted)'
      fi ;;
    *)
      if [[ "$_dur" =~ ^[0-9]+$ ]]; then
        format_duration "$_out" "$_dur"
      else
        printf -v "$_out" '%s' 'unavailable'
      fi ;;
  esac
}

summary_phase_secs() {
  local _out="$1" _state="$2" _dur="$3" _start="$4" _now="$5" _elapsed=''
  case "$_state" in
    'not reached'|'skipped'|'skipped ('*|'refused ('*)
      printf -v "$_out" '%s' '-' ;;
    'interrupted / unfinished')
      phase_elapsed_secs _elapsed "$_state" "$_dur" "$_start" "$_now"
      if [[ -n "$_elapsed" ]]; then
        printf -v "$_out" 'interrupted:%s' "$_elapsed"
      else
        printf -v "$_out" '%s' 'unavailable'
      fi ;;
    *)
      if [[ "$_dur" =~ ^[0-9]+$ ]]; then
        printf -v "$_out" '%s' "$_dur"
      else
        printf -v "$_out" '%s' 'unavailable'
      fi ;;
  esac
}

compute_gate_verdict() {
  local early_abort="${1:-0}"
  gate_passed=0
  if [[ "$early_abort" == 1 ]]; then
    gate_verdict_state='interrupted / failed early'
  elif [[ "$verified" == 0 && "$module_budget_rc" == 0 && "$codeowners_touched_rc" == 0 && "$audited" == 0 && "$intended" == 0 && "$framed" == 0 && "$commented" == 0 ]]; then
    if [[ "$post_checks_status" == 0 ]]; then
      gate_passed=1
      gate_verdict_state='0'
    else
      gate_verdict_state="failed (background supervisor exit $post_checks_status)"
    fi
  else
    gate_verdict_state='1'
  fi
}

# Inspect Stage-2 native-audit timing/status marker files written by acorn-gates so
# core native-audit wall-time regressions surface deterministically without altering
# verify.sh's hard 360-second SIGKILL deadline.
# shellcheck disable=SC2317,SC2329
sync_stage2_native_audit_state() {
  local early_abort="$1"
  local ms_raw='' status_raw=''
  [[ -n "$native_audit_metrics" ]] || return 0
  if [[ -f "$native_audit_metrics/native-audit.ms" && ! -L "$native_audit_metrics/native-audit.ms" ]]; then
    ms_raw=$(cat "$native_audit_metrics/native-audit.ms" 2>/dev/null || true)
    if [[ "$ms_raw" =~ ^[0-9]+$ ]]; then
      native_audit_dur=$(((10#$ms_raw + 999) / 1000))
    fi
  fi
  if [[ -f "$native_audit_metrics/native-audit.status" && ! -L "$native_audit_metrics/native-audit.status" ]]; then
    status_raw=$(cat "$native_audit_metrics/native-audit.status" 2>/dev/null || true)
    if [[ "$status_raw" =~ ^[0-9]+$ ]]; then
      native_audit_state="$status_raw"
    elif [[ "$early_abort" == 1 ]]; then
      native_audit_state='interrupted / unfinished'
    else
      native_audit_state='status unavailable'
    fi
  elif [[ -f "$native_audit_metrics/native-audit.started" && ! -L "$native_audit_metrics/native-audit.started" ]]; then
    if [[ "$early_abort" == 1 ]]; then
      native_audit_state='interrupted / unfinished'
    elif [[ "$stage2_state" == '137' ]]; then
      native_audit_state='137'
    else
      native_audit_state='status unavailable'
    fi
  fi
}

# Inspect actual start/completion marker files written by the background subshell so
# completed checks stay observed even on early cancellation or later supervisor failure,
# and unstarted checks report `not reached` rather than `interrupted`.
# shellcheck disable=SC2317,SC2329
sync_bg_phase_state() {
  local early_abort="$1"
  local raw='' dur_raw='' start_raw=''
  [[ "$bg_supervisor_launched" == 1 && -n "$post_logs" ]] || return 0

  if [[ -f "$post_logs/intent.started" ]]; then
    start_raw=$(cat "$post_logs/intent.started" 2>/dev/null || true)
    if [[ "$start_raw" =~ ^[0-9]+$ ]]; then
      intent_start="$start_raw"
    fi
  fi
  if [[ -f "$post_logs/intent.status" ]]; then
    raw=$(cat "$post_logs/intent.status" 2>/dev/null || true)
    if [[ "$raw" =~ ^[0-9]+$ ]]; then
      intended="$raw"
      intent_state="$raw"
    elif [[ "$early_abort" == 1 ]]; then
      intent_state='interrupted / unfinished'
    else
      intent_state='status unavailable'
    fi
  elif [[ -f "$post_logs/intent.started" ]]; then
    if [[ "$early_abort" == 1 ]]; then
      intent_state='interrupted / unfinished'
    else
      intent_state='status unavailable'
    fi
  fi
  if [[ -f "$post_logs/intent.dur" ]]; then
    dur_raw=$(cat "$post_logs/intent.dur" 2>/dev/null || true)
    if [[ "$dur_raw" =~ ^[0-9]+$ ]]; then
      intent_dur="$dur_raw"
    fi
  fi

  if [[ -f "$post_logs/frame.started" ]]; then
    start_raw=$(cat "$post_logs/frame.started" 2>/dev/null || true)
    if [[ "$start_raw" =~ ^[0-9]+$ ]]; then
      frame_start="$start_raw"
    fi
  fi
  if [[ -f "$post_logs/frame.status" ]]; then
    raw=$(cat "$post_logs/frame.status" 2>/dev/null || true)
    if [[ "$raw" =~ ^[0-9]+$ ]]; then
      framed="$raw"
      frame_state="$raw"
    elif [[ "$early_abort" == 1 ]]; then
      frame_state='interrupted / unfinished'
    else
      frame_state='status unavailable'
    fi
  elif [[ -f "$post_logs/frame.started" ]]; then
    if [[ "$early_abort" == 1 ]]; then
      frame_state='interrupted / unfinished'
    else
      frame_state='status unavailable'
    fi
  fi
  if [[ -f "$post_logs/frame.dur" ]]; then
    dur_raw=$(cat "$post_logs/frame.dur" 2>/dev/null || true)
    if [[ "$dur_raw" =~ ^[0-9]+$ ]]; then
      frame_dur="$dur_raw"
    fi
  fi

  if [[ -z "$nc_refusal" ]]; then
    if [[ -f "$post_logs/no-comments.started" ]]; then
      start_raw=$(cat "$post_logs/no-comments.started" 2>/dev/null || true)
      if [[ "$start_raw" =~ ^[0-9]+$ ]]; then
        nc_start="$start_raw"
      fi
    fi
    if [[ -f "$post_logs/no-comments.status" ]]; then
      raw=$(cat "$post_logs/no-comments.status" 2>/dev/null || true)
      if [[ "$raw" =~ ^[0-9]+$ ]]; then
        commented="$raw"
        nc_state="$raw"
      elif [[ "$early_abort" == 1 ]]; then
        nc_state='interrupted / unfinished'
      else
        nc_state='status unavailable'
      fi
    elif [[ -f "$post_logs/no-comments.started" ]]; then
      if [[ "$early_abort" == 1 ]]; then
        nc_state='interrupted / unfinished'
      else
        nc_state='status unavailable'
      fi
    fi
    if [[ -f "$post_logs/no-comments.dur" ]]; then
      dur_raw=$(cat "$post_logs/no-comments.dur" 2>/dev/null || true)
      if [[ "$dur_raw" =~ ^[0-9]+$ ]]; then
        nc_exec_dur="$dur_raw"
      fi
    fi
  fi
}

# Invoked both on normal completion and from the EXIT/INT/TERM cleanup trap on early abort.
# shellcheck disable=SC2317,SC2329
emit_gate_summary() {
  local early_abort="${1:-0}"
  local now="$SECONDS"
  local gate_total_dur="$now"
  local workflow_elapsed_dur='' now_epoch=''
  local s1_over=0 s2p1_over=0 s2p2_over=0 s2p3_over=0 s2p4_over=0 s2_over=0 na_over=0 regula_over=0 nc_over=0 gate_over=0 job_over=0 prov_over=0
  local e_s1='' e_s2p1='' e_s2p2='' e_s2p3='' e_s2p4='' e_s2='' e_na='' verify_elapsed='' e_reg='' e_nc=''
  local s_prov='' s_s1='' s_s2p1='' s_s2p2='' s_s2p3='' s_s2p4='' s_s2='' s_na='' s_mb='' s_ct='' s_nca='' s_reg='' s_int='' s_frm='' s_nc='' s_post='' nc_label=''
  local t_prov='' t_s1='' t_s2p1='' t_s2p2='' t_s2p3='' t_s2p4='' t_s2='' t_na='' t_mb='' t_nca='' t_reg='' t_int='' t_frm='' t_nc='' t_post=''
  local f_dur='' f_bud='' f_stage_bud='' f_lim='' f_st='' mb_bud_col='' mb_lim_col=''
  local summary_body='' warnings_body='' timings_line='' row='' summary_suitable=0 summary_fail=0

  if [[ "$early_abort" == 1 ]]; then
    sync_stage2_native_audit_state 1
    sync_bg_phase_state 1
  fi
  if [[ "${ACORN_JOB_START_EPOCH:-}" =~ ^[0-9]+$ ]]; then
    now_epoch=$(date +%s 2>/dev/null || true)
    if [[ "$now_epoch" =~ ^[0-9]+$ ]] && (( now_epoch >= ACORN_JOB_START_EPOCH )); then
      workflow_elapsed_dur=$((now_epoch - ACORN_JOB_START_EPOCH))
    fi
  fi

  summary_phase_state s_prov "$provision_state" "$early_abort"
  summary_phase_state s_s1 "$stage1_state" "$early_abort"
  summary_phase_state s_s2p1 "$stage2p1_state" "$early_abort"
  summary_phase_state s_s2p2 "$stage2p2_state" "$early_abort"
  summary_phase_state s_s2p3 "$stage2p3_state" "$early_abort"
  summary_phase_state s_s2p4 "$stage2p4_state" "$early_abort"
  summary_phase_state s_s2 "$stage2_state" "$early_abort"
  summary_phase_state s_na "$native_audit_state" "$early_abort"
  summary_phase_state s_mb "$module_budget_state" "$early_abort"
  summary_phase_state s_ct "$codeowners_touched_state" "$early_abort"
  summary_phase_state s_nca "$nc_admit_state" "$early_abort"
  summary_phase_state s_reg "$regula_state" "$early_abort"
  summary_phase_state s_int "$intent_state" "$early_abort"
  summary_phase_state s_frm "$frame_state" "$early_abort"
  summary_phase_state s_nc "$nc_state" "$early_abort"
  summary_phase_state s_post "$post_wall_state" "$early_abort"

  phase_elapsed_secs e_s1 "$s_s1" "$stage1_dur" "$stage1_start" "$now"
  phase_elapsed_secs e_s2p1 "$s_s2p1" "$stage2p1_dur" "$stage2p1_start" "$now"
  phase_elapsed_secs e_s2p2 "$s_s2p2" "$stage2p2_dur" "$stage2p2_start" "$now"
  phase_elapsed_secs e_s2p3 "$s_s2p3" "$stage2p3_dur" "$stage2p3_start" "$now"
  phase_elapsed_secs e_s2p4 "$s_s2p4" "$stage2p4_dur" "$stage2p4_start" "$now"
  phase_elapsed_secs e_s2 "$s_s2" "$stage2_dur" "$stage2_start" "$now"
  phase_elapsed_secs e_na "$s_na" "$native_audit_dur" '' "$now"
  phase_elapsed_secs e_reg "$s_reg" "$regula_dur" "$regula_start" "$now"
  phase_elapsed_secs e_nc "$s_nc" "$nc_exec_dur" "$nc_start" "$now"

  if [[ -n "$e_s1" ]] && (( e_s1 > stage_warn_budget_s )); then
    s1_over=1
    append_budget_warning warnings_body 'Verification stage 1 (build-executing)' "$e_s1" "$stage_warn_budget_s"
  fi
  if [[ -n "$e_s2p1" ]] && (( e_s2p1 > stage_warn_budget_s )); then
    s2p1_over=1
    append_budget_warning warnings_body 'Verification part 1/5 (build-verif-part 1 5)' "$e_s2p1" "$stage_warn_budget_s"
  fi
  if [[ -n "$e_s2p2" ]] && (( e_s2p2 > stage_warn_budget_s )); then
    s2p2_over=1
    append_budget_warning warnings_body 'Verification part 2/5 (build-verif-part 2 5)' "$e_s2p2" "$stage_warn_budget_s"
  fi
  if [[ -n "$e_s2p3" ]] && (( e_s2p3 > stage_warn_budget_s )); then
    s2p3_over=1
    append_budget_warning warnings_body 'Verification part 3/5 (build-verif-part 3 5)' "$e_s2p3" "$stage_warn_budget_s"
  fi
  if [[ -n "$e_s2p4" ]] && (( e_s2p4 > stage_warn_budget_s )); then
    s2p4_over=1
    append_budget_warning warnings_body 'Verification part 4/5 (build-verif-part 4 5)' "$e_s2p4" "$stage_warn_budget_s"
  fi
  if [[ -n "$e_s2" ]] && (( e_s2 > stage_warn_budget_s )); then
    s2_over=1
    append_budget_warning warnings_body 'Verification stage 2 (verify.sh)' "$e_s2" "$stage_warn_budget_s"
  fi
  if [[ -n "$e_s1" ]]; then
    verify_elapsed=$((e_s1 + ${e_s2p1:-0} + ${e_s2p2:-0} + ${e_s2p3:-0} + ${e_s2p4:-0} + ${e_s2:-0}))
    if (( verify_elapsed > verify_budget_s )); then
      if [[ "$s_s2" != 'not reached' && "$s_s2" != 'skipped' ]]; then
        s2_over=1
      elif [[ "$s_s2p4" != 'not reached' && "$s_s2p4" != 'skipped' ]]; then
        s2p4_over=1
      elif [[ "$s_s2p3" != 'not reached' && "$s_s2p3" != 'skipped' ]]; then
        s2p3_over=1
      elif [[ "$s_s2p2" != 'not reached' && "$s_s2p2" != 'skipped' ]]; then
        s2p2_over=1
      elif [[ "$s_s2p1" != 'not reached' && "$s_s2p1" != 'skipped' ]]; then
        s2p1_over=1
      else
        s1_over=1
      fi
      append_budget_warning warnings_body 'Verification stages (all 6 stages)' "$verify_elapsed" "$verify_budget_s"
    fi
  fi
  if [[ -n "$e_na" ]] && (( e_na > native_audit_budget_s )); then
    na_over=1
    append_budget_warning warnings_body 'Stage-2 native-audit' "$e_na" "$native_audit_budget_s"
  fi
  if [[ -n "$e_reg" ]] && (( e_reg > regula_budget_s )); then
    regula_over=1
    append_budget_warning warnings_body 'Regula audit' "$e_reg" "$regula_budget_s"
  fi
  if [[ -n "$e_nc" ]] && (( e_nc > nc_budget_s )); then
    nc_over=1
    append_budget_warning warnings_body 'no-comments check' "$e_nc" "$nc_budget_s"
  fi
  if (( gate_total_dur > gate_budget_s )); then
    gate_over=1
    append_budget_warning warnings_body 'Merge gate (scripts/gate.sh)' "$gate_total_dur" "$gate_budget_s"
  fi
  if [[ -n "$workflow_elapsed_dur" ]] && (( workflow_elapsed_dur > job_budget_s )); then
    job_over=1
    append_budget_warning warnings_body 'Workflow elapsed (commit check through gate)' "$workflow_elapsed_dur" "$job_budget_s"
  fi

  compute_gate_verdict "$early_abort"

  if [[ -n "$nc_jobs" && ( "$s_nc" =~ ^[0-9]+$ || "$s_nc" == 'interrupted / unfinished' ) ]]; then
    nc_label="no-comments check (--jobs $nc_jobs)"
  else
    nc_label='no-comments check'
  fi

  if [[ "$summary_table_written" == 0 && -n "${GITHUB_STEP_SUMMARY:-}" ]]; then
    if [[ ! -L "$GITHUB_STEP_SUMMARY" && ( ! -e "$GITHUB_STEP_SUMMARY" || -f "$GITHUB_STEP_SUMMARY" ) ]]; then
      summary_suitable=1
      summary_body=$'## Verify / gate phase timings\n\n| Phase | Duration | Target budget | Hard limit | Status |\n|---|---:|---:|---:|---|\n'
      if [[ "${ACORN_PROVISION_SECONDS:-}" =~ ^[0-9]+$ ]]; then
        if (( ACORN_PROVISION_SECONDS > provision_budget_s )); then
          prov_over=1
        fi
        format_duration f_dur "$ACORN_PROVISION_SECONDS"
        format_duration f_bud "$provision_budget_s"
        status_label f_st 0 "$prov_over"
        printf -v row '| Provision pinned dependencies | %s | <= %s | 12m | %s |\n' "$f_dur" "$f_bud" "$f_st"
        summary_body+="$row"
      fi
      summary_phase_dur f_dur "$s_prov" "$provision_dur" "$provision_start" "$now"
      status_label f_st "$s_prov" 0
      printf -v row '| Gate dependency re-check | %s | - | - | %s |\n' "$f_dur" "$f_st"
      summary_body+="$row"
      summary_phase_dur f_dur "$s_s1" "$stage1_dur" "$stage1_start" "$now"
      format_duration f_stage_bud "$stage_warn_budget_s"
      format_duration f_lim 360
      status_label f_st "$s_s1" "$s1_over"
      printf -v row '| Verification stage 1 (build-executing) | %s | <= %s | %s | %s |\n' "$f_dur" "$f_stage_bud" "$f_lim" "$f_st"
      summary_body+="$row"
      summary_phase_dur f_dur "$s_s2p1" "$stage2p1_dur" "$stage2p1_start" "$now"
      status_label f_st "$s_s2p1" "$s2p1_over"
      printf -v row '| Verification part 1/5 (build-verif-part 1 5) | %s | <= %s | %s | %s |\n' "$f_dur" "$f_stage_bud" "$f_lim" "$f_st"
      summary_body+="$row"
      summary_phase_dur f_dur "$s_s2p2" "$stage2p2_dur" "$stage2p2_start" "$now"
      status_label f_st "$s_s2p2" "$s2p2_over"
      printf -v row '| Verification part 2/5 (build-verif-part 2 5) | %s | <= %s | %s | %s |\n' "$f_dur" "$f_stage_bud" "$f_lim" "$f_st"
      summary_body+="$row"
      summary_phase_dur f_dur "$s_s2p3" "$stage2p3_dur" "$stage2p3_start" "$now"
      status_label f_st "$s_s2p3" "$s2p3_over"
      printf -v row '| Verification part 3/5 (build-verif-part 3 5) | %s | <= %s | %s | %s |\n' "$f_dur" "$f_stage_bud" "$f_lim" "$f_st"
      summary_body+="$row"
      summary_phase_dur f_dur "$s_s2p4" "$stage2p4_dur" "$stage2p4_start" "$now"
      status_label f_st "$s_s2p4" "$s2p4_over"
      printf -v row '| Verification part 4/5 (build-verif-part 4 5) | %s | <= %s | %s | %s |\n' "$f_dur" "$f_stage_bud" "$f_lim" "$f_st"
      summary_body+="$row"
      summary_phase_dur f_dur "$s_s2" "$stage2_dur" "$stage2_start" "$now"
      format_duration f_bud "$verify_budget_s"
      status_label f_st "$s_s2" "$s2_over"
      printf -v row '| Verification stage 2 (verify.sh) | %s | <= %s (all stages) | %s | %s |\n' "$f_dur" "$f_bud" "$f_lim" "$f_st"
      summary_body+="$row"
      summary_phase_dur f_dur "$s_na" "$native_audit_dur" '' "$now"
      format_duration f_bud "$native_audit_budget_s"
      status_label f_st "$s_na" "$na_over"
      printf -v row '| Stage-2 native-audit (core) | %s | <= %s | %s (stage 2) | %s |\n' "$f_dur" "$f_bud" "$f_lim" "$f_st"
      summary_body+="$row"
      summary_phase_dur f_dur "$s_mb" "$module_budget_dur" "$module_budget_start" "$now"
      if [[ "$is_ci" == 1 ]]; then
        mb_bud_col='<= 20s (warn)'
        mb_lim_col='< 30s touched / < 45s any'
      else
        mb_bud_col='< 8s warn / < 10s alert'
        if [[ -n "$module_local_strict_label" ]]; then
          mb_lim_col="< ${module_local_strict_label} local / < 30s touched / < 45s any"
        else
          mb_lim_col='< 30s touched / < 45s any'
        fi
      fi
      status_label f_st "$s_mb" "$module_budget_over"
      printf -v row '| Single-module elaboration budget | %s | %s | %s | %s |\n' "$f_dur" "$mb_bud_col" "$mb_lim_col" "$f_st"
      summary_body+="$row"
      summary_phase_dur f_dur "$s_ct" "$codeowners_touched_dur" "$codeowners_touched_start" "$now"
      status_label f_st "$s_ct" 0
      printf -v row '| CODEOWNERS touched summary | %s | - | 1m 00s (60 s) | %s |\n' "$f_dur" "$f_st"
      summary_body+="$row"
      summary_phase_dur f_dur "$s_nca" "$nc_admit_dur" "$nc_admit_start" "$now"
      format_duration f_lim "$nc_admit_timeout_s"
      status_label f_st "$s_nca" 0
      printf -v row '| no-comments admission (admit-no-comments) | %s | - | %s | %s |\n' "$f_dur" "$f_lim" "$f_st"
      summary_body+="$row"
      summary_phase_dur f_dur "$s_reg" "$regula_dur" "$regula_start" "$now"
      format_duration f_bud "$regula_budget_s"
      format_duration f_lim "$regula_timeout_s"
      status_label f_st "$s_reg" "$regula_over"
      printf -v row '| Regula audit (scripts/regula.sh) | %s | <= %s | %s | %s |\n' "$f_dur" "$f_bud" "$f_lim" "$f_st"
      summary_body+="$row"
      summary_phase_dur f_dur "$s_int" "$intent_dur" "$intent_start" "$now"
      format_duration f_lim "$intent_timeout_s"
      status_label f_st "$s_int" 0
      printf -v row '| lean-intent checks (intent-check) | %s | - | %s | %s |\n' "$f_dur" "$f_lim" "$f_st"
      summary_body+="$row"
      summary_phase_dur f_dur "$s_frm" "$frame_dur" "$frame_start" "$now"
      format_duration f_lim "$frame_timeout_s"
      status_label f_st "$s_frm" 0
      printf -v row '| Frame check (frame-check) | %s | - | %s | %s |\n' "$f_dur" "$f_lim" "$f_st"
      summary_body+="$row"
      summary_phase_dur f_dur "$s_nc" "$nc_exec_dur" "$nc_start" "$now"
      format_duration f_bud "$nc_budget_s"
      format_duration f_lim "$nc_timeout_s"
      status_label f_st "$s_nc" "$nc_over"
      printf -v row '| %s | %s | <= %s | %s | %s |\n' "$nc_label" "$f_dur" "$f_bud" "$f_lim" "$f_st"
      summary_body+="$row"
      summary_phase_dur f_dur "$s_post" "$post_wall_dur" "$post_start" "$now"
      printf -v row '| Post-verification wall (%s) | %s | - | - | - |\n' "$post_mode" "$f_dur"
      summary_body+="$row"
      format_duration f_dur "$gate_total_dur"
      format_duration f_bud "$gate_budget_s"
      status_label f_st "$gate_verdict_state" "$gate_over"
      printf -v row '| **Merge gate total (scripts/gate.sh)** | **%s** | **<= %s** | **18m** | **%s** |\n' "$f_dur" "$f_bud" "$f_st"
      summary_body+="$row"
      if [[ -n "$workflow_elapsed_dur" ]]; then
        format_duration f_dur "$workflow_elapsed_dur"
        format_duration f_bud "$job_budget_s"
        status_label f_st "$gate_verdict_state" "$job_over"
        printf -v row '| **Workflow elapsed (commit check through gate)** | **%s** | **<= %s** | **30m (job)** | **%s** |\n' "$f_dur" "$f_bud" "$f_st"
        summary_body+="$row"
      fi
      summary_body+=$'\n'
      if [[ -n "$codeowners_touched_line" ]]; then
        printf -v row '\140%s\140\n\n' "$codeowners_touched_line"
        summary_body+="$row"
      fi
      if [[ -n "$module_budget_top_md" ]]; then
        summary_body+="$module_budget_top_md"
      fi
    fi
  fi

  if [[ "$timings_logged" == 0 ]]; then
    summary_phase_secs t_prov "$s_prov" "$provision_dur" "$provision_start" "$now"
    summary_phase_secs t_s1 "$s_s1" "$stage1_dur" "$stage1_start" "$now"
    summary_phase_secs t_s2p1 "$s_s2p1" "$stage2p1_dur" "$stage2p1_start" "$now"
    summary_phase_secs t_s2p2 "$s_s2p2" "$stage2p2_dur" "$stage2p2_start" "$now"
    summary_phase_secs t_s2p3 "$s_s2p3" "$stage2p3_dur" "$stage2p3_start" "$now"
    summary_phase_secs t_s2p4 "$s_s2p4" "$stage2p4_dur" "$stage2p4_start" "$now"
    summary_phase_secs t_s2 "$s_s2" "$stage2_dur" "$stage2_start" "$now"
    summary_phase_secs t_na "$s_na" "$native_audit_dur" '' "$now"
    summary_phase_secs t_mb "$s_mb" "$module_budget_dur" "$module_budget_start" "$now"
    summary_phase_secs t_nca "$s_nca" "$nc_admit_dur" "$nc_admit_start" "$now"
    summary_phase_secs t_reg "$s_reg" "$regula_dur" "$regula_start" "$now"
    summary_phase_secs t_int "$s_int" "$intent_dur" "$intent_start" "$now"
    summary_phase_secs t_frm "$s_frm" "$frame_dur" "$frame_start" "$now"
    summary_phase_secs t_nc "$s_nc" "$nc_exec_dur" "$nc_start" "$now"
    summary_phase_secs t_post "$s_post" "$post_wall_dur" "$post_start" "$now"
    printf -v timings_line 'gate: phase timings (s): provision=%s stage1=%s verif-part1=%s verif-part2=%s verif-part3=%s verif-part4=%s stage2=%s native-audit=%s module-budget=%s nc-admit=%s regula=%s intent=%s frame=%s no-comments=%s post-wall=%s (%s, nc-jobs=%s) total=%d\n' \
      "$t_prov" "$t_s1" "$t_s2p1" "$t_s2p2" "$t_s2p3" "$t_s2p4" "$t_s2" "$t_na" "$t_mb" "$t_nca" "$t_reg" "$t_int" "$t_frm" "$t_nc" "$t_post" \
      "$post_mode" "${nc_jobs:-none}" "$gate_total_dur"
  fi

  if [[ "$summary_table_written" == 0 && -n "${GITHUB_STEP_SUMMARY:-}" ]]; then
    if [[ "$summary_suitable" == 0 || -L "$GITHUB_STEP_SUMMARY" || ( -e "$GITHUB_STEP_SUMMARY" && ! -f "$GITHUB_STEP_SUMMARY" ) ]]; then
      echo "gate: refusing to write phase summary to unsuitable destination: $GITHUB_STEP_SUMMARY" >&2
      summary_fail=1
    elif printf '%s' "$summary_body" >> "$GITHUB_STEP_SUMMARY"; then
      summary_table_written=1
    else
      echo "gate: failed to write phase summary to $GITHUB_STEP_SUMMARY" >&2
      summary_fail=1
    fi
  fi

  if [[ "$warnings_emitted" == 0 ]]; then
    if [[ -n "$warnings_body" ]]; then
      printf '%s' "$warnings_body"
    fi
    warnings_emitted=1
  fi

  if [[ "$timings_logged" == 0 ]]; then
    printf '%s' "$timings_line"
    timings_logged=1
  fi

  summary_written=1

  if [[ "$summary_fail" != 0 && "$early_abort" == 0 ]]; then
    gate_passed=0
    return 1
  fi
}

# shellcheck disable=SC2317,SC2329
job_is_running() {
  local target_pid="$1" jobs_file="$2" line
  local re='^\[([0-9]+)\][+-]?[[:space:]]+([0-9]+)[[:space:]]+Running'
  [[ -n "$target_pid" && -n "$jobs_file" ]] || return 1
  jobs -rl > "$jobs_file" 2>/dev/null || return 1
  while IFS= read -r line; do
    if [[ "$line" =~ $re && "${BASH_REMATCH[2]}" == "$target_pid" ]]; then
      return 0
    fi
  done < "$jobs_file"
  return 1
}

spawn_pgid_reap_anchor() {
  local pgid_file="$1" read_fd="$2" mode="${3:-kill-only}" my_pgid='' cmd=''
  sh -c 'echo $PPID' > "$pgid_file"
  IFS= read -r my_pgid < "$pgid_file"
  rm -f "$pgid_file"
  if [[ "$mode" == 'term-then-kill' ]]; then
    (
      exec </dev/null >/dev/null 2>&1
      trap '' TERM
      while IFS= read -r cmd <&"$read_fd"; do
        case "$cmd" in
          term)
            if [[ "$my_pgid" =~ ^[0-9]+$ && "$my_pgid" -gt 1 && "$my_pgid" != "$$" ]]; then
              kill -TERM -- -"$my_pgid" 2>/dev/null || true
            fi ;;
        esac
      done
      if [[ "$my_pgid" =~ ^[0-9]+$ && "$my_pgid" -gt 1 && "$my_pgid" != "$$" ]]; then
        kill -KILL -- -"$my_pgid" 2>/dev/null || true
      fi
    ) &
  else
    (
      exec </dev/null >/dev/null 2>&1
      IFS= read -r _ <&"$read_fd" || true
      if [[ "$my_pgid" =~ ^[0-9]+$ && "$my_pgid" -gt 1 && "$my_pgid" != "$$" ]]; then
        kill -KILL -- -"$my_pgid" 2>/dev/null || true
      fi
    ) &
  fi
}

# shellcheck disable=SC2317,SC2329
reap_fg_group() {
  if [[ "$fg_reap_open" == 1 ]]; then
    exec 8>&- 9<&- 6>&-
    while IFS= read -r _ <&7; do :; done 2>/dev/null || true
    fg_reap_open=0
    exec 7<&-
  fi
}

# shellcheck disable=SC2317,SC2329
reap_sup_group() {
  if [[ "$sup_ctrl_open" == 1 ]]; then
    exec 4>&- 5<&- 6>&-
    while IFS= read -r _ <&3; do :; done 2>/dev/null || true
    sup_ctrl_open=0
    exec 3<&-
  fi
}

open_fg_reap_fifos() {
  local ctrl_fifo="$gate_scratch/fg.ctrl" done_fifo="$gate_scratch/fg.done"
  rm -f "$ctrl_fifo" "$done_fifo" || return 1
  mkfifo "$ctrl_fifo" "$done_fifo" || {
    rm -f "$ctrl_fifo" "$done_fifo" 2>/dev/null || true
    return 1
  }
  exec 8<>"$ctrl_fifo" || {
    rm -f "$ctrl_fifo" "$done_fifo" 2>/dev/null || true
    return 1
  }
  exec 9<"$ctrl_fifo" || {
    exec 8>&- 2>/dev/null || true
    rm -f "$ctrl_fifo" "$done_fifo" 2>/dev/null || true
    return 1
  }
  exec 6<>"$done_fifo" || {
    exec 8>&- 9<&- 2>/dev/null || true
    rm -f "$ctrl_fifo" "$done_fifo" 2>/dev/null || true
    return 1
  }
  exec 7<"$done_fifo" || {
    exec 8>&- 9<&- 6>&- 2>/dev/null || true
    rm -f "$ctrl_fifo" "$done_fifo" 2>/dev/null || true
    return 1
  }
  rm -f "$ctrl_fifo" "$done_fifo" || {
    exec 8>&- 9<&- 6>&- 7<&- 2>/dev/null || true
    return 1
  }
  fg_reap_open=1
}

# shellcheck disable=SC2317,SC2329
close_fg_tee_fds() {
  if [[ "$fg_tee_rd_open" == 1 ]]; then
    exec 3<&-
    fg_tee_rd_open=0
  fi
  if [[ "$fg_tee_wr_open" == 1 ]]; then
    exec 4>&-
    fg_tee_wr_open=0
  fi
}

# Invoked by the EXIT/INT/TERM traps; older ShellCheck does not trace trap callbacks.
# shellcheck disable=SC2317,SC2329
cleanup_post_checks() {
  trap '' INT TERM
  local fg_pid="$fg_child_pid"
  local tee_pid="$fg_tee_pid"
  local pid="$post_checks_pid"
  fg_child_pid=''
  fg_tee_pid=''
  post_checks_pid=''
  close_fg_tee_fds
  reap_fg_group
  if [[ -n "$fg_pid" ]]; then
    wait "$fg_pid" 2>/dev/null || true
  fi
  if [[ -n "$tee_pid" ]]; then
    if [[ -n "$gate_scratch" ]] && job_is_running "$tee_pid" "$gate_scratch/tee-jobs.tmp"; then
      for _ in 1 2 3 4 5 6 7 8 9 10; do
        if ! job_is_running "$tee_pid" "$gate_scratch/tee-jobs.tmp"; then
          break
        fi
        sleep 0.1
      done
      if job_is_running "$tee_pid" "$gate_scratch/tee-jobs.tmp"; then
        kill -TERM "$tee_pid" 2>/dev/null || true
      fi
    fi
    wait "$tee_pid" 2>/dev/null || true
  fi
  if [[ "$sup_ctrl_open" == 1 ]]; then
    if [[ -n "$pid" && -n "$gate_scratch" ]] && job_is_running "$pid" "$gate_scratch/jobs.tmp"; then
      printf 'term\n' >&4 2>/dev/null || true
      for _ in 1 2 3 4 5 6 7 8 9 10; do
        if ! job_is_running "$pid" "$gate_scratch/jobs.tmp"; then
          break
        fi
        sleep 0.1 3<&- 4>&-
      done
    fi
    reap_sup_group
  fi
  if [[ -n "$pid" ]]; then
    wait "$pid" 2>/dev/null || true
  fi
  if [[ "$provision_only" == 0 && "$summary_written" == 0 ]]; then
    emit_gate_summary 1 || true
  fi
  if [[ -n "$gate_scratch" ]]; then
    rm -rf "$gate_scratch"
    gate_scratch=''
    post_logs=''
    native_audit_metrics=''
    stage1_log=''
    stage2p1_log=''
    stage2p2_log=''
    stage2p3_log=''
    stage2p4_log=''
    stage2_log=''
  fi
}
trap cleanup_post_checks EXIT
trap 'cleanup_post_checks; exit 130' INT
trap 'cleanup_post_checks; exit 143' TERM

gate_scratch=$(mktemp -d)
post_logs="$gate_scratch/logs"
native_audit_metrics="$gate_scratch/native-audit-metrics"
stage1_log="$gate_scratch/stage1.log"
stage2p1_log="$gate_scratch/stage2-part1.log"
stage2p2_log="$gate_scratch/stage2-part2.log"
stage2p3_log="$gate_scratch/stage2-part3.log"
stage2p4_log="$gate_scratch/stage2-part4.log"
stage2_log="$gate_scratch/stage2.log"
mkdir -p "$post_logs" "$native_audit_metrics" "$gate_scratch/prov-tmp" "$gate_scratch/stage1-tmp" \
  "$gate_scratch/stage2-part1-tmp" "$gate_scratch/stage2-part2-tmp" "$gate_scratch/stage2-part3-tmp" \
  "$gate_scratch/stage2-part4-tmp" "$gate_scratch/stage2-tmp" "$gate_scratch/admit-tmp" \
  "$gate_scratch/regula-tmp" "$gate_scratch/intent-tmp" \
  "$gate_scratch/frame-tmp" "$gate_scratch/nc-tmp" "$gate_scratch/module-budget" \
  "$gate_scratch/module-recheck-tmp" "$gate_scratch/codeowners-tmp"

# Run a foreground bash function in its own process group with an interruptible wait so
# INT/TERM traps reach and reap the active child group; always reap any surviving
# group members before clearing fg_child_pid.
run_fg_group() {
  local custom_tmpdir="$1"
  shift
  [[ -n "$custom_tmpdir" && ! -L "$custom_tmpdir" && -d "$custom_tmpdir" ]] || {
    echo 'gate: isolated TMPDIR missing for function phase' >&2
    return 1
  }
  local rc=0
  open_fg_reap_fifos || return 1
  set -m
  (
    set +m
    exec 3<&- 4>&- 7<&- 8>&-
    spawn_pgid_reap_anchor "$gate_scratch/fg.pgid" 9
    exec 6>&- 9<&-
    export TMPDIR="$custom_tmpdir"
    "$@"
  ) &
  fg_child_pid=$!
  set +m
  exec 6>&- 9<&-
  wait "$fg_child_pid" 2>/dev/null || rc=$?
  fg_child_pid=''
  reap_fg_group
  return "$rc"
}

# Run a foreground external command via exec in its own process group with isolated
# TMPDIR so tools that exec GNU timeout (notably scripts/verify.sh) keep PID == PGID ==
# fg_child_pid and cancellation signals reach and reap the timer and its descendants.
run_fg_exec() {
  local custom_tmpdir="$1"
  shift
  [[ -n "$custom_tmpdir" && ! -L "$custom_tmpdir" && -d "$custom_tmpdir" ]] || {
    echo 'gate: isolated TMPDIR missing for external phase' >&2
    return 1
  }
  local rc=0
  open_fg_reap_fifos || return 1
  set -m
  (
    set +m
    exec 3<&- 4>&- 7<&- 8>&-
    spawn_pgid_reap_anchor "$gate_scratch/fg.pgid" 9
    exec 6>&- 9<&-
    exec env TMPDIR="$custom_tmpdir" "$@"
  ) &
  fg_child_pid=$!
  set +m
  exec 6>&- 9<&-
  wait "$fg_child_pid" 2>/dev/null || rc=$?
  fg_child_pid=''
  reap_fg_group
  return "$rc"
}

# Same process-group and SIGKILL reaping discipline as run_fg_exec, while streaming
# combined stdout/stderr live through an unlinked FIFO into a parent-owned log file
# so Stage-1/Stage-2 Lake per-module build timings are captured in zero extra compiles.
run_fg_exec_logged() {
  local log_path="$1" custom_tmpdir="$2"
  shift 2
  [[ -n "$log_path" && ! -L "$log_path" ]] || {
    echo 'gate: invalid log destination for logged external phase' >&2
    return 1
  }
  [[ -n "$custom_tmpdir" && ! -L "$custom_tmpdir" && -d "$custom_tmpdir" ]] || {
    echo 'gate: isolated TMPDIR missing for logged external phase' >&2
    return 1
  }
  [[ "$sup_ctrl_open" == 0 ]] || {
    echo 'gate: internal FD conflict while launching logged external phase' >&2
    return 1
  }
  local rc=0 tee_rc=0 tee_fifo="$gate_scratch/fg.tee.fifo"
  rm -f "$tee_fifo" || return 1
  mkfifo "$tee_fifo" || return 1
  : > "$log_path" || {
    rm -f "$tee_fifo"
    return 1
  }
  exec 4<>"$tee_fifo" || {
    rm -f "$tee_fifo"
    return 1
  }
  fg_tee_wr_open=1
  exec 3<"$tee_fifo" || {
    close_fg_tee_fds
    rm -f "$tee_fifo"
    return 1
  }
  fg_tee_rd_open=1
  rm -f "$tee_fifo" || {
    close_fg_tee_fds
    return 1
  }
  tee "$log_path" <&3 3<&- 4>&- &
  fg_tee_pid=$!
  exec 3<&-
  fg_tee_rd_open=0
  if ! open_fg_reap_fifos; then
    close_fg_tee_fds
    wait "$fg_tee_pid" 2>/dev/null || true
    fg_tee_pid=''
    return 1
  fi
  set -m
  (
    set +m
    exec 7<&- 8>&-
    spawn_pgid_reap_anchor "$gate_scratch/fg.pgid" 9 4>&-
    exec >&4 2>&1 4>&- 6>&- 9<&-
    exec env TMPDIR="$custom_tmpdir" "$@"
  ) &
  fg_child_pid=$!
  set +m
  exec 4>&- 6>&- 9<&-
  fg_tee_wr_open=0
  wait "$fg_child_pid" 2>/dev/null || rc=$?
  fg_child_pid=''
  reap_fg_group
  wait "$fg_tee_pid" 2>/dev/null || tee_rc=$?
  fg_tee_pid=''
  if [[ "$rc" == 0 && "$tee_rc" != 0 ]]; then
    rc="$tee_rc"
  fi
  return "$rc"
}

# Invoke a verification stage through run_fg_exec_logged while applying the
# local-only LEAN_NUM_THREADS cap (when non-empty) without expanding empty
# arrays under Bash 3.2 set -u.
run_verify_stage_logged() {
  local log_path="$1" custom_tmpdir="$2"
  shift 2
  if [[ -n "$local_lake_threads" ]]; then
    run_fg_exec_logged "$log_path" "$custom_tmpdir" \
      "LEAN_NUM_THREADS=$local_lake_threads" "$@"
  else
    run_fg_exec_logged "$log_path" "$custom_tmpdir" "$@"
  fi
}

has_valid_mod_rel() {
  local sub="$1" rest="$1" seg=''
  [[ "$sub" == *.lean ]] || return 1
  [[ "$sub" != 'lakefile.lean' ]] || return 1
  [[ "$sub" != .lake/* && "$sub" != lake-packages/* ]] || return 1
  while [[ "$rest" == */* ]]; do
    seg="${rest%%/*}"
    rest="${rest#*/}"
    [[ -n "$seg" && "$seg" != .* ]] || return 1
  done
  [[ -n "$rest" && "$rest" != .* ]] || return 1
  return 0
}

validate_verify_log_file() {
  local stage_label="$1" log_path="$2" require_strict="$3" out_err_var="$4"
  local orig_bytes='' clean_bytes='' utf8_out='' iconv_rc=0
  if [[ -L "$log_path" || ! -f "$log_path" ]]; then
    printf -v "$out_err_var" 'missing or symlinked %s verification log' "$stage_label"
    return 1
  fi
  if [[ "$require_strict" == 1 ]]; then
    if [[ ! -s "$log_path" ]]; then
      printf -v "$out_err_var" 'empty %s verification log on passing run' "$stage_label"
      return 1
    fi
    if ! orig_bytes=$(wc -c < "$log_path" | LC_ALL=C awk '{print $1}') ||
       ! clean_bytes=$(LC_ALL=C tr -d '\0' < "$log_path" | wc -c | LC_ALL=C awk '{print $1}') ||
       [[ ! "$orig_bytes" =~ ^[0-9]+$ || ! "$clean_bytes" =~ ^[0-9]+$ ]]; then
      printf -v "$out_err_var" 'unable to measure byte length of %s verification log' "$stage_label"
      return 1
    fi
    if [[ "$orig_bytes" != "$clean_bytes" ]]; then
      printf -v "$out_err_var" '%s verification log contains NUL byte(s)' "$stage_label"
      return 1
    fi
    if ! command -v iconv >/dev/null 2>&1; then
      printf -v "$out_err_var" 'iconv unavailable for UTF-8 validation of %s verification log' "$stage_label"
      return 1
    fi
    if [[ -z "$gate_scratch" || -L "$gate_scratch" || ! -d "$gate_scratch" ]]; then
      printf -v "$out_err_var" 'missing scratch directory for UTF-8 validation of %s verification log' "$stage_label"
      return 1
    fi
    utf8_out="$gate_scratch/utf8-check.out"
    if ! rm -f -- "$utf8_out" || ! : > "$utf8_out"; then
      printf -v "$out_err_var" 'unable to prepare scratch file for UTF-8 validation of %s verification log' "$stage_label"
      return 1
    fi
    # Redirect iconv stdout to a regular scratch file rather than /dev/null:
    # on macOS, /usr/bin/iconv's first stdio flush to /dev/null (S_ISCHR) calls
    # isatty(1), clobbering errno from EINVAL to ENOTTY whenever a multibyte
    # UTF-8 sequence crosses a 1024-byte fread chunk boundary.
    iconv_rc=0
    iconv -f UTF-8 -t UTF-8 "$log_path" > "$utf8_out" 2>/dev/null || iconv_rc=$?
    rm -f -- "$utf8_out" 2>/dev/null || true
    if [[ "$iconv_rc" != 0 ]]; then
      printf -v "$out_err_var" '%s verification log is not valid UTF-8' "$stage_label"
      return 1
    fi
  fi
  return 0
}

parse_stage_verify_log() {
  local stage_label="$1" log_path="$2" out_file="$3"
  LC_ALL=C tr -d '\0' < "$log_path" | LC_ALL=C awk -v stage="$stage_label" '
    BEGIN { bad_count = 0; saw_completed = 0; saw_verify_ok = 0 }
    {
      line = $0
      sub(/\r+$/, "", line)
      if (index(line, "\r") > 0) {
        sub(/^.*\r/, "", line)
      }
      gsub(/\033\[[0-9;]*[A-Za-z]/, "", line)
      sub(/[ \t]+$/, "", line)
      if (line ~ /^Build completed successfully/) {
        saw_completed = 1
      }
      if (line == "All required Lean checks passed, including proof, execution and corpus admission.") {
        saw_verify_ok = 1
      }
      if (match(line, /\[[0-9]+\/[0-9]+\]( \(Optional\))? Built [A-Z][A-Za-z0-9_.]*( \([0-9]+(\.[0-9]+)?(ms|s)\))?$/)) {
        seg = substr(line, RSTART, RLENGTH)
        bpos = index(seg, " Built ")
        rest = substr(seg, bpos + 7)
        sp = index(rest, " ")
        if (sp == 0) {
          mod = rest
          dur = "0ms"
          ms = 0
        } else {
          mod = substr(rest, 1, sp - 1)
          dur = substr(rest, sp + 2, length(rest) - sp - 2)
          if (substr(dur, length(dur) - 1) == "ms") {
            ms = substr(dur, 1, length(dur) - 2) + 0
          } else {
            ms = int((substr(dur, 1, length(dur) - 1) + 0) * 1000 + 0.5)
          }
        }
        if (!(mod in max_ms) || ms > max_ms[mod]) {
          max_ms[mod] = ms
          raw[mod] = dur
        }
      } else if (match(line, /\[[0-9]+\/[0-9]+\]( \(Optional\))? Built [A-Z][A-Za-z0-9_.]* \(/)) {
        bad_count++
        if (bad_count <= 5) {
          printf "UNPARSEABLE\t%s\t%s\n", stage, line
        }
      }
    }
    END {
      if (saw_completed) {
        printf "COMPLETED\t%s\n", stage
      }
      if (saw_verify_ok) {
        printf "VERIFY_OK\t%s\n", stage
      }
      for (m in max_ms) {
        printf "MOD\t%d\t%s\t%s\t%s\n", max_ms[m], m, raw[m], stage
      }
    }
  ' > "$out_file"
}

resolve_tracked_lean_module_source() {
  local mod="$1" rel_stem='' cand='' pkg='' found='' count=0
  [[ -n "$mod" && "$mod" =~ ^[A-Z][A-Za-z0-9_]*(\.[A-Za-z_][A-Za-z0-9_]*)*$ ]] || return 1
  rel_stem="${mod//.//}"
  cand="lean/${rel_stem}.lean"
  if [[ "$cand" != 'lean/Bootstrap.lean' && -f "$cand" && ! -L "$cand" ]] &&
     git --no-optional-locks --literal-pathspecs ls-files --error-unmatch -- "$cand" >/dev/null 2>&1; then
    found="$cand"
    count=$((count + 1))
  fi
  for pkg in acorn-contracts-exec acorn-contracts-verif acorn-worlds acorn-primitives acorn-agent-v2; do
    cand="packages/${pkg}/${rel_stem}.lean"
    if [[ -f "$cand" && ! -L "$cand" ]] &&
       git --no-optional-locks --literal-pathspecs ls-files --error-unmatch -- "$cand" >/dev/null 2>&1; then
      found="$cand"
      count=$((count + 1))
    fi
  done
  (( count == 1 )) && [[ -n "$found" ]] || return 1
  printf '%s\n' "$found"
}

check_single_module_budget() {
  local work="$gate_scratch/module-budget"
  local verify_passed=0
  local touched_file="$work/touched_mods.txt"
  local touched_raw="$work/touched_raw.txt"
  local diff_nul="$work/diff.nul"
  local s1_parsed="$work/s1_parsed.tsv"
  local s2p1_parsed="$work/s2p1_parsed.tsv"
  local s2p2_parsed="$work/s2p2_parsed.tsv"
  local s2p3_parsed="$work/s2p3_parsed.tsv"
  local s2p4_parsed="$work/s2p4_parsed.tsv"
  local s2_parsed="$work/s2_parsed.tsv"
  local unparseable_file="$work/unparseable.tsv"
  local all_mods="$work/all_mods.tsv"
  local classified="$work/classified.tsv"
  local universal_flagged_file="$work/universal_flagged.tsv"
  local universal_mods_raw="$work/universal_mods_raw.tsv"
  local universal_mods_unique="$work/universal_mods_unique.tsv"
  local recheck_log="$work/isolated_recheck.log"
  local base_commit='' merge_base='' base_label='' base_note=''
  local git_error='' log_error='' parse_error='' first_bad='' budget_error=''
  local st='' rel_path='' sub='' rest='' stem='' mod_name=''
  local s1_count=0 s2p1_count=0 s2p2_count=0 s2p3_count=0 s2p4_count=0 s2_count=0 built_total=0 touched_total=0 touched_built=0 touched_uncovered=0
  local s1_completed=0 s2p1_completed=0 s2p2_completed=0 s2p3_completed=0 s2p4_completed=0 s2_completed=0 s2_verify_ok=0
  local fail_touched_count=0 fail_local_strict_count=0 fail_universal_count=0
  local local_alert_count=0 local_warn_count=0 warn_count=0
  local local_alert_emitted=0 local_warn_emitted=0 warn_emitted=0
  local slowest_all='none' slowest_touched='none'
  local _ms='' mod='' dur='' m_stage='' scope='' verdict=''
  local u_mod='' u_path='' u_dur='' u_stage='' u_scope=''
  local recheck_mods=() recheck_paths=() recheck_cmd=() recheck_list='' recheck_invalid=''
  local recheck_rc=0 recheck_count=0 recheck_verified_rows=0
  local isolated_recheck_passed=0 isolated_recheck_summary='' isolated_recheck_err_note=0
  local top_line='' top_rank=0 top_md=''

  module_budget_start="$SECONDS"
  module_budget_state='running'
  module_budget_over=0
  module_budget_top_md=''

  if [[ "$verified" == 0 ]]; then
    verify_passed=1
  fi

  : > "$touched_file"
  : > "$universal_flagged_file"
  : > "$s1_parsed"
  : > "$s2p1_parsed"
  : > "$s2p2_parsed"
  : > "$s2p3_parsed"
  : > "$s2p4_parsed"
  : > "$s2_parsed"

  # Discover PR-touched/added workspace Lean modules in merge-base..HEAD (matching
  # .github/workflows/verify.yml's exact path rules and local workspace package list).
  if [[ -n "${ACORN_BASE_REF:-}" ]]; then
    base_label="$ACORN_BASE_REF"
    if ! base_commit=$(git --no-optional-locks rev-parse --verify -q "${ACORN_BASE_REF}^{commit}" 2>/dev/null) ||
       [[ ! "$base_commit" =~ ^[0-9a-f]{40}$ ]]; then
      git_error="failed to resolve ACORN_BASE_REF '${ACORN_BASE_REF}'"
    elif ! merge_base=$(git --no-optional-locks merge-base "$base_commit" HEAD 2>/dev/null) ||
         [[ ! "$merge_base" =~ ^[0-9a-f]{40}$ ]]; then
      git_error="failed to resolve merge-base for ${ACORN_BASE_REF}..HEAD"
    fi
  else
    if base_commit=$(git --no-optional-locks rev-parse --verify -q 'refs/remotes/origin/main^{commit}' 2>/dev/null) &&
       [[ "$base_commit" =~ ^[0-9a-f]{40}$ ]]; then
      base_label='origin/main'
    elif base_commit=$(git --no-optional-locks rev-parse --verify -q 'refs/heads/main^{commit}' 2>/dev/null) &&
         [[ "$base_commit" =~ ^[0-9a-f]{40}$ ]]; then
      base_label='main'
    else
      base_commit=''
    fi
    if [[ -n "$base_commit" ]]; then
      if ! merge_base=$(git --no-optional-locks merge-base "$base_commit" HEAD 2>/dev/null) ||
         [[ ! "$merge_base" =~ ^[0-9a-f]{40}$ ]]; then
        merge_base=''
        if [[ "$is_ci" == 1 ]] || (( module_local_strict_fail_ms > 0 )); then
          git_error="failed to resolve merge-base for ${base_label}..HEAD (set ACORN_BASE_REF for PR-touched enforcement)"
        else
          base_note="unable to resolve merge-base against ${base_label}; checking universal ceiling only (set ACORN_BASE_REF for PR-touched parity)"
        fi
      fi
    elif [[ "$is_ci" == 1 ]] || (( module_local_strict_fail_ms > 0 )); then
      git_error='failed to resolve origin/main or main base ref for PR-touched module discovery (set ACORN_BASE_REF for PR-touched enforcement)'
    else
      base_note='unable to resolve origin/main or main; checking universal ceiling only (set ACORN_BASE_REF for PR-touched parity)'
    fi
  fi

  if [[ -z "$git_error" && -n "$merge_base" ]]; then
    if ! git --no-optional-locks -c core.quotePath=false -c diff.renames=false \
        diff --name-status --no-renames -z "${merge_base}..HEAD" > "$diff_nul"; then
      git_error="git diff failed for ${merge_base}..HEAD"
    else
      : > "$touched_raw"
      while IFS= read -r -d '' st && IFS= read -r -d '' rel_path; do
        [[ "$st" != 'D' ]] || continue
        mod_name=''
        case "$rel_path" in
          lean/lakefile.lean|lean/Bootstrap.lean)
            continue ;;
          lean/*.lean)
            sub="${rel_path#lean/}"
            if has_valid_mod_rel "$sub"; then
              stem="${sub%.lean}"
              mod_name="${stem//\//.}"
            fi ;;
          packages/acorn-contracts-exec/*.lean|packages/acorn-contracts-verif/*.lean|\
          packages/acorn-worlds/*.lean|packages/acorn-primitives/*.lean|packages/acorn-agent-v2/*.lean)
            rest="${rel_path#packages/}"
            sub="${rest#*/}"
            if has_valid_mod_rel "$sub"; then
              stem="${sub%.lean}"
              mod_name="${stem//\//.}"
            fi ;;
        esac
        if [[ -n "$mod_name" ]]; then
          if [[ ! "$mod_name" =~ ^[A-Z][A-Za-z0-9_.]*$ ]]; then
            git_error="unexpected workspace Lean module name from diff path: ${rel_path} -> ${mod_name}"
            break
          fi
          printf '%s\n' "$mod_name" >> "$touched_raw"
        fi
      done < "$diff_nul"
      LC_ALL=C sort -u "$touched_raw" > "$touched_file"
    fi
  fi

  if validate_verify_log_file 'Stage 1' "$stage1_log" "$verify_passed" log_error; then
    parse_stage_verify_log 's1' "$stage1_log" "$s1_parsed"
  fi
  if [[ "$stage2p1_ran" == 1 ]]; then
    if [[ -z "$log_error" ]] && validate_verify_log_file 'Verification part 1/5' "$stage2p1_log" "$verify_passed" log_error; then
      parse_stage_verify_log 's2p1' "$stage2p1_log" "$s2p1_parsed"
    fi
  elif [[ "$verify_passed" == 1 && -z "$log_error" ]]; then
    log_error='Verification part 1/5 did not run on passing verification'
  fi
  if [[ "$stage2p2_ran" == 1 ]]; then
    if [[ -z "$log_error" ]] && validate_verify_log_file 'Verification part 2/5' "$stage2p2_log" "$verify_passed" log_error; then
      parse_stage_verify_log 's2p2' "$stage2p2_log" "$s2p2_parsed"
    fi
  elif [[ "$verify_passed" == 1 && -z "$log_error" ]]; then
    log_error='Verification part 2/5 did not run on passing verification'
  fi
  if [[ "$stage2p3_ran" == 1 ]]; then
    if [[ -z "$log_error" ]] && validate_verify_log_file 'Verification part 3/5' "$stage2p3_log" "$verify_passed" log_error; then
      parse_stage_verify_log 's2p3' "$stage2p3_log" "$s2p3_parsed"
    fi
  elif [[ "$verify_passed" == 1 && -z "$log_error" ]]; then
    log_error='Verification part 3/5 did not run on passing verification'
  fi
  if [[ "$stage2p4_ran" == 1 ]]; then
    if [[ -z "$log_error" ]] && validate_verify_log_file 'Verification part 4/5' "$stage2p4_log" "$verify_passed" log_error; then
      parse_stage_verify_log 's2p4' "$stage2p4_log" "$s2p4_parsed"
    fi
  elif [[ "$verify_passed" == 1 && -z "$log_error" ]]; then
    log_error='Verification part 4/5 did not run on passing verification'
  fi
  if [[ "$stage2_ran" == 1 ]]; then
    if [[ -z "$log_error" ]] && validate_verify_log_file 'Stage 2' "$stage2_log" "$verify_passed" log_error; then
      parse_stage_verify_log 's2' "$stage2_log" "$s2_parsed"
    fi
  elif [[ "$verify_passed" == 1 && -z "$log_error" ]]; then
    log_error='Stage 2 did not run on passing verification'
  fi

  LC_ALL=C awk -F '\t' '$1 == "UNPARSEABLE" { print }' \
    "$s1_parsed" "$s2p1_parsed" "$s2p2_parsed" "$s2p3_parsed" "$s2p4_parsed" "$s2_parsed" > "$unparseable_file"
  if [[ -s "$unparseable_file" ]]; then
    first_bad=$(LC_ALL=C awk -F '\t' 'NR == 1 { printf "%s: %s", $2, $3 }' "$unparseable_file")
    parse_error="unrecognized Lake module build duration format (${first_bad})"
  fi

  s1_count=$(LC_ALL=C awk -F '\t' '$1 == "MOD" { c++ } END { print c + 0 }' "$s1_parsed")
  s2p1_count=$(LC_ALL=C awk -F '\t' '$1 == "MOD" { c++ } END { print c + 0 }' "$s2p1_parsed")
  s2p2_count=$(LC_ALL=C awk -F '\t' '$1 == "MOD" { c++ } END { print c + 0 }' "$s2p2_parsed")
  s2p3_count=$(LC_ALL=C awk -F '\t' '$1 == "MOD" { c++ } END { print c + 0 }' "$s2p3_parsed")
  s2p4_count=$(LC_ALL=C awk -F '\t' '$1 == "MOD" { c++ } END { print c + 0 }' "$s2p4_parsed")
  s2_count=$(LC_ALL=C awk -F '\t' '$1 == "MOD" { c++ } END { print c + 0 }' "$s2_parsed")
  s1_completed=$(LC_ALL=C awk -F '\t' '$1 == "COMPLETED" && $2 == "s1" { c = 1 } END { print c + 0 }' "$s1_parsed")
  s2p1_completed=$(LC_ALL=C awk -F '\t' '$1 == "COMPLETED" && $2 == "s2p1" { c = 1 } END { print c + 0 }' "$s2p1_parsed")
  s2p2_completed=$(LC_ALL=C awk -F '\t' '$1 == "COMPLETED" && $2 == "s2p2" { c = 1 } END { print c + 0 }' "$s2p2_parsed")
  s2p3_completed=$(LC_ALL=C awk -F '\t' '$1 == "COMPLETED" && $2 == "s2p3" { c = 1 } END { print c + 0 }' "$s2p3_parsed")
  s2p4_completed=$(LC_ALL=C awk -F '\t' '$1 == "COMPLETED" && $2 == "s2p4" { c = 1 } END { print c + 0 }' "$s2p4_parsed")
  s2_completed=$(LC_ALL=C awk -F '\t' '$1 == "COMPLETED" && $2 == "s2" { c = 1 } END { print c + 0 }' "$s2_parsed")
  s2_verify_ok=$(LC_ALL=C awk -F '\t' '$1 == "VERIFY_OK" && $2 == "s2" { c = 1 } END { print c + 0 }' "$s2_parsed")

  LC_ALL=C awk -F '\t' '
    $1 == "MOD" {
      ms = $2 + 0
      mod = $3
      dur = $4
      st = $5
      if (!(mod in best_ms) || ms > best_ms[mod]) {
        best_ms[mod] = ms
        best_dur[mod] = dur
        best_st[mod] = st
      }
    }
    END {
      for (m in best_ms) {
        printf "%d\t%s\t%s\t%s\n", best_ms[m], m, best_dur[m], best_st[m]
      }
    }
  ' "$s1_parsed" "$s2p1_parsed" "$s2p2_parsed" "$s2p3_parsed" "$s2p4_parsed" "$s2_parsed" | LC_ALL=C sort -t $'\t' -k1,1nr -k2,2 > "$all_mods"

  LC_ALL=C awk -F '\t' \
    -v warn_ms="$module_warn_ms" \
    -v t_fail="$module_touched_fail_ms" \
    -v u_fail="$module_universal_fail_ms" \
    -v l_strict="$module_local_strict_fail_ms" \
    -v l_alert="$module_local_touched_alert_ms" \
    -v l_warn="$module_local_touched_warn_ms" '
    FILENAME == ARGV[1] { if (NF > 0) touched[$0] = 1; next }
    {
      ms = $1 + 0
      mod = $2
      dur = $3
      st = $4
      scope = (mod in touched) ? "PR-touched" : "untouched"
      verdict = "OK"
      if (scope == "PR-touched" && ms >= t_fail) {
        verdict = (ms >= u_fail) ? "FAIL_BOTH" : "FAIL_TOUCHED"
      } else if (ms >= u_fail) {
        verdict = "FAIL_UNIVERSAL"
      } else if (l_strict > 0 && scope == "PR-touched" && ms >= l_strict) {
        verdict = "FAIL_LOCAL_STRICT"
      } else if (l_alert > 0 && scope == "PR-touched" && ms >= l_alert) {
        verdict = "LOCAL_ALERT"
      } else if (l_warn > 0 && scope == "PR-touched" && ms >= l_warn) {
        verdict = "LOCAL_WARN"
      } else if (ms > warn_ms) {
        verdict = "WARN"
      }
      printf "%d\t%s\t%s\t%s\t%s\t%s\n", ms, mod, dur, st, scope, verdict
    }
  ' "$touched_file" "$all_mods" > "$classified"

  built_total=$(LC_ALL=C awk 'END { print NR + 0 }' "$all_mods")
  touched_total=$(LC_ALL=C awk 'END { print NR + 0 }' "$touched_file")

  while IFS=$'\t' read -r _ms mod dur m_stage scope verdict; do
    [[ -n "$mod" ]] || continue
    if [[ "$slowest_all" == 'none' ]]; then
      slowest_all="${mod}(${dur},${m_stage})"
    fi
    if [[ "$scope" == 'PR-touched' ]]; then
      touched_built=$((touched_built + 1))
      if [[ "$slowest_touched" == 'none' ]]; then
        slowest_touched="${mod}(${dur},${m_stage})"
      fi
    fi
    if (( top_rank < 5 )); then
      top_rank=$((top_rank + 1))
      if [[ -z "$top_line" ]]; then
        top_line="${top_rank}. ${mod} (${dur}, ${m_stage}, ${scope})"
      else
        top_line="${top_line}; ${top_rank}. ${mod} (${dur}, ${m_stage}, ${scope})"
      fi
      printf -v top_md '%s| %d | \140%s\140 | \140%s\140 | \140%s\140 | \140%s\140 | \140%s\140 |\n' \
        "$top_md" "$top_rank" "$mod" "$dur" "$m_stage" "$scope" "$verdict"
    fi
    case "$verdict" in
      FAIL_TOUCHED)
        fail_touched_count=$((fail_touched_count + 1))
        if [[ "${GITHUB_ACTIONS:-}" == 'true' ]]; then
          echo "::error title=Verify / single-module elaboration budget::PR-touched module ${mod} took ${dur} in ${m_stage} (hard ceiling < 30 s for PR-touched/added modules; warn > 20 s; universal ceiling < 45 s). Profile locally with ./scripts/profile-proof-cpu.sh --max-module-secs 20 and split or optimize slow tactics."
        else
          echo "gate: single-module budget ERROR: PR-touched module ${mod} took ${dur} in ${m_stage} (hard ceiling < 30 s matching Verify / build CI; universal ceiling < 45 s). Profile with ./scripts/profile-proof-cpu.sh --max-module-secs 10 ${mod} and split or optimize slow tactics." >&2
        fi
        ;;
      FAIL_BOTH)
        fail_touched_count=$((fail_touched_count + 1))
        if [[ "${GITHUB_ACTIONS:-}" == 'true' ]]; then
          echo "::error title=Verify / single-module elaboration budget::PR-touched module ${mod} took ${dur} in ${m_stage} (exceeded both < 30 s PR-touched ceiling and < 45 s universal ceiling; warn > 20 s). Profile locally with ./scripts/profile-proof-cpu.sh --max-module-secs 20 and split or optimize slow tactics."
        else
          echo "gate: single-module budget ERROR: PR-touched module ${mod} took ${dur} in ${m_stage} (exceeded both < 30 s PR-touched ceiling and < 45 s universal ceiling matching Verify / build CI). Profile with ./scripts/profile-proof-cpu.sh --max-module-secs 10 ${mod} and split or optimize slow tactics." >&2
        fi
        ;;
      FAIL_UNIVERSAL)
        fail_universal_count=$((fail_universal_count + 1))
        printf '%s\t%s\t%s\t%s\n' "$mod" "$dur" "$m_stage" "$scope" >> "$universal_flagged_file"
        if [[ "$is_ci" == 1 ]]; then
          if [[ "${GITHUB_ACTIONS:-}" == 'true' ]]; then
            echo "::error title=Verify / single-module elaboration budget::Built module ${mod} (${scope}) took ${dur} in ${m_stage} (universal hard ceiling < 45 s on 4-vCPU runners; PR-touched ceiling < 30 s; warn > 20 s)."
          else
            echo "gate: single-module budget ERROR: Built module ${mod} (${scope}) took ${dur} in ${m_stage} (universal hard ceiling < 45 s matching Verify / build CI; PR-touched ceiling < 30 s)." >&2
          fi
        fi
        ;;
      FAIL_LOCAL_STRICT)
        fail_local_strict_count=$((fail_local_strict_count + 1))
        echo "gate: single-module budget ERROR: PR-touched module ${mod} took ${dur} in ${m_stage} (exceeded strict local ACORN_LOCAL_MAX_MODULE_SECS=${module_local_strict_label}; CI hard ceiling < 30 s). Profile with ./scripts/profile-proof-cpu.sh --max-module-secs ${ACORN_LOCAL_MAX_MODULE_SECS} ${mod}." >&2
        ;;
      LOCAL_ALERT)
        local_alert_count=$((local_alert_count + 1))
        if (( local_alert_emitted < 20 )); then
          local_alert_emitted=$((local_alert_emitted + 1))
          echo "gate: single-module budget ALERT: PR-touched module ${mod} took ${dur} in ${m_stage} (local alert >= 10 s threatens hosted 4-vCPU CI's hard < 30 s ceiling; profile with ./scripts/profile-proof-cpu.sh --max-module-secs 10 ${mod})."
        fi
        ;;
      LOCAL_WARN)
        local_warn_count=$((local_warn_count + 1))
        if (( local_warn_emitted < 20 )); then
          local_warn_emitted=$((local_warn_emitted + 1))
          echo "gate: single-module budget warning: PR-touched module ${mod} took ${dur} in ${m_stage} (local warn >= 8 s; local alert >= 10 s; hosted CI hard ceiling < 30 s; profile with ./scripts/profile-proof-cpu.sh ${mod})."
        fi
        ;;
      WARN)
        warn_count=$((warn_count + 1))
        if (( warn_emitted < 20 )); then
          warn_emitted=$((warn_emitted + 1))
          if [[ "${GITHUB_ACTIONS:-}" == 'true' ]]; then
            echo "::warning title=Verify / single-module elaboration budget::Built module ${mod} (${scope}) took ${dur} in ${m_stage} (warning threshold > 20 s; PR-touched ceiling < 30 s; universal ceiling < 45 s)."
          else
            echo "gate: single-module budget warning: Built module ${mod} (${scope}) took ${dur} in ${m_stage} (warning threshold > 20 s; universal hard ceiling < 45 s)."
          fi
        fi
        ;;
    esac
  done < "$classified"

  if [[ -n "$top_md" ]]; then
    module_budget_top_md=$'### Slowest Built Modules (Top 5)\n\n| Rank | Module | Build Time | Stage | Scope | Status |\n| ---: | --- | ---: | --- | --- | --- |\n'"${top_md}"$'\n'
  fi

  if [[ -n "$base_note" ]]; then
    echo "gate: single-module budget warning: ${base_note}"
  fi

  local cached_noop=0
  if [[ "$verify_passed" == 1 ]]; then
    if [[ -n "$git_error" ]]; then
      budget_error="Fail-closed single-module budget check: ${git_error}."
    elif [[ -n "$log_error" ]]; then
      budget_error="Fail-closed single-module budget check: ${log_error}."
    elif [[ -n "$parse_error" ]]; then
      budget_error="Fail-closed single-module budget check: ${parse_error}."
    elif (( built_total == 0 )); then
      if [[ "$is_ci" == 0 && "$s1_completed" == 1 && "$s2p1_completed" == 1 && "$s2p2_completed" == 1 && "$s2p3_completed" == 1 && "$s2p4_completed" == 1 && "$s2_completed" == 1 && "$s2_verify_ok" == 1 ]]; then
        cached_noop=1
      else
        budget_error='Fail-closed single-module budget check: parsed 0 Lake Built module timings from passing verification logs.'
      fi
    elif (( fail_touched_count > 0 || fail_local_strict_count > 0 )); then
      budget_error="Single-module elaboration budget exceeded (${fail_touched_count} PR-touched >= 30 s, ${fail_local_strict_count} strict local, ${fail_universal_count} untouched >= 45 s)."
    elif (( fail_universal_count > 0 )); then
      if [[ "$is_ci" == 1 ]]; then
        budget_error="Single-module elaboration budget exceeded (${fail_touched_count} PR-touched >= 30 s, ${fail_local_strict_count} strict local, ${fail_universal_count} untouched >= 45 s)."
      elif [[ -z "$merge_base" ]]; then
        isolated_recheck_summary='refused(no-merge-base)'
        isolated_recheck_err_note=1
        budget_error="Single-module elaboration budget exceeded (${fail_universal_count} module(s) >= 45 s; local isolated re-verification refused because merge-base could not be resolved to confirm untouched scope)."
      else
        : > "$universal_mods_raw"
        recheck_invalid=''
        if [[ ! -s "$universal_flagged_file" ]]; then
          recheck_invalid='missing flagged untouched module list'
        else
          while IFS=$'\t' read -r u_mod u_dur u_stage u_scope; do
            if [[ "$u_scope" != 'untouched' ]]; then
              recheck_invalid="unexpected non-untouched scope '${u_scope}' for module '${u_mod}'"
              break
            fi
            if [[ -z "$u_mod" || ! "$u_mod" =~ ^[A-Z][A-Za-z0-9_]*(\.[A-Za-z_][A-Za-z0-9_]*)*$ ]]; then
              recheck_invalid="invalid Lean module identifier '${u_mod}'"
              break
            fi
            if grep -Fqx -- "$u_mod" "$touched_file" 2>/dev/null; then
              recheck_invalid="module '${u_mod}' appears in PR-touched module set"
              break
            fi
            u_path=''
            if ! u_path=$(resolve_tracked_lean_module_source "$u_mod") || [[ -z "$u_path" ]]; then
              recheck_invalid="module '${u_mod}' does not map to a unique tracked workspace Lean source"
              break
            fi
            printf '%s\t%s\n' "$u_mod" "$u_path" >> "$universal_mods_raw"
          done < "$universal_flagged_file"
        fi

        if [[ -n "$recheck_invalid" ]]; then
          isolated_recheck_summary='refused(invalid-module)'
          isolated_recheck_err_note=1
          budget_error="Fail-closed isolated re-verification: ${recheck_invalid}."
        else
          LC_ALL=C sort -u "$universal_mods_raw" > "$universal_mods_unique"
          recheck_mods=()
          recheck_paths=()
          while IFS=$'\t' read -r u_mod u_path; do
            if [[ -n "$u_mod" && -n "$u_path" ]]; then
              recheck_mods+=("$u_mod")
              recheck_paths+=("$u_path")
            fi
          done < "$universal_mods_unique"
          recheck_count=${#recheck_paths[@]}
          if (( recheck_count == 0 )); then
            isolated_recheck_summary='refused(empty)'
            isolated_recheck_err_note=1
            budget_error='Fail-closed isolated re-verification: deduplicated flagged untouched module list is empty.'
          elif (( recheck_count > module_universal_recheck_max )); then
            isolated_recheck_summary="refused(cap:${recheck_count}>${module_universal_recheck_max})"
            isolated_recheck_err_note=1
            budget_error="Single-module elaboration budget exceeded (${recheck_count} unique untouched module(s) >= 45 s exceeds isolated re-verification cap <= ${module_universal_recheck_max}; failing closed without isolated retry)."
          elif [[ -L scripts/profile-proof-cpu.sh || ! -f scripts/profile-proof-cpu.sh || ! -x scripts/profile-proof-cpu.sh ]]; then
            isolated_recheck_summary='refused(missing-profiler)'
            isolated_recheck_err_note=1
            budget_error='Fail-closed isolated re-verification: missing or non-executable scripts/profile-proof-cpu.sh.'
          else
            recheck_list=''
            for u_mod in "${recheck_mods[@]}"; do
              if [[ -z "$recheck_list" ]]; then
                recheck_list="$u_mod"
              else
                recheck_list="${recheck_list}, ${u_mod}"
              fi
            done
            echo "gate: single-module budget note: ${recheck_count} untouched module(s) reached >= ${module_universal_fail_secs} s during parallel local verification (${recheck_list}); re-verifying serially in isolation via ./scripts/profile-proof-cpu.sh --max-module-secs ${module_universal_fail_secs}"
            recheck_cmd=(./scripts/profile-proof-cpu.sh --max-module-secs "$module_universal_fail_secs")
            if [[ -n "${ACORN_BASE_REF:-}" ]]; then
              recheck_cmd+=(--base "$ACORN_BASE_REF")
            fi
            recheck_cmd+=(-- "${recheck_paths[@]}")
            recheck_rc=0
            run_fg_exec_logged "$recheck_log" "$gate_scratch/module-recheck-tmp" \
              "$timeout_command" --signal=KILL "${module_recheck_timeout_s}s" \
              "${recheck_cmd[@]}" || recheck_rc=$?
            if [[ "$recheck_rc" == 0 ]]; then
              recheck_verified_rows=$(LC_ALL=C awk \
                -v n="$recheck_count" \
                -v max_secs="$module_universal_fail_secs" '
                { sub(/\r+$/, "") }
                FILENAME == ARGV[1] {
                  if (NF == 2 && !($2 in expected)) {
                    expected[$2] = 1
                    expected_count++
                  }
                  next
                }
                /\[CPU-BUDGET-FAIL\]|FAIL\([^)]*cpu-budget/ { fail++ }
                in_table == 1 {
                  if ($0 ~ /^-+$/) {
                    in_table = 2
                  } else {
                    in_table = 0
                  }
                  next
                }
                in_table == 2 {
                  if (NF == 0) {
                    in_table = 0
                    next
                  }
                  table_rows++
                  if (NF == 6 &&
                      ($1 in expected) &&
                      !($1 in seen) &&
                      $2 ~ /^[0-9]+(\.[0-9]+)?$/ &&
                      $3 ~ /^[0-9]+(\.[0-9]+)?$/ &&
                      ($2 + 0) <= (max_secs + 0) &&
                      ($3 + 0) <= (max_secs + 0) &&
                      $4 ~ /^[0-9]+$/ &&
                      $5 ~ /^[0-9]+$/ &&
                      $6 ~ /^(OK|(WARN|ALERT)\([A-Za-z0-9_,-]+\))$/) {
                    seen[$1] = 1
                    matched++
                  } else {
                    bad_row++
                  }
                  next
                }
                NF == 6 && $1 == "MODULE" && $2 == "USER_S" && $3 == "WALL_S" && $4 == "LOC" && $5 == "UNUSED" && $6 == "STATUS" {
                  table_headers++
                  in_table = 1
                  next
                }
                $0 ~ ("^  Modules profiled: " n " \\| Observed local user CPU: [0-9]+(\\.[0-9]+)?s \\| Observed wall: [0-9]+(\\.[0-9]+)?s \\| Total LOC: [0-9]+$") {
                  ok++
                }
                END {
                  print (expected_count == n && table_headers == 1 && table_rows == n && matched == n && bad_row == 0 && ok == 1 && fail == 0) ? 1 : 0
                }
              ' "$universal_mods_unique" "$recheck_log" 2>/dev/null || echo 0)
              if [[ "$recheck_verified_rows" == 1 ]]; then
                isolated_recheck_passed=1
                isolated_recheck_summary="pass(${recheck_count})"
                echo "gate: single-module budget note: isolated serial re-verification cleared all ${recheck_count} locally contended untouched module(s) under < ${module_universal_fail_secs} s (${recheck_list})."
              else
                isolated_recheck_summary="fail(receipt:${recheck_count})"
                isolated_recheck_err_note=1
                budget_error="Fail-closed isolated re-verification: ./scripts/profile-proof-cpu.sh exited 0 without confirming cold elaboration of all ${recheck_count} flagged untouched module(s) under < ${module_universal_fail_secs} s."
              fi
            elif [[ "$recheck_rc" == 137 ]]; then
              isolated_recheck_summary="fail(timeout:${recheck_count})"
              isolated_recheck_err_note=1
              budget_error="Single-module elaboration budget exceeded (${recheck_count} untouched module(s) >= 45 s; isolated serial re-verification timed out and was killed with SIGKILL after ${module_recheck_timeout_s} s, exit 137)."
            else
              isolated_recheck_summary="fail(exit:${recheck_rc},${recheck_count})"
              isolated_recheck_err_note=1
              budget_error="Single-module elaboration budget exceeded (${recheck_count} untouched module(s) >= 45 s; isolated serial re-verification via ./scripts/profile-proof-cpu.sh --max-module-secs ${module_universal_fail_secs} failed with exit ${recheck_rc})."
            fi
          fi
        fi
      fi
    fi
  fi

  if [[ "$is_ci" == 0 && "$isolated_recheck_passed" != 1 && -s "$universal_flagged_file" ]]; then
    while IFS=$'\t' read -r u_mod u_dur u_stage u_scope; do
      [[ -n "$u_mod" ]] || continue
      echo "gate: single-module budget ERROR: Built module ${u_mod} (${u_scope}) took ${u_dur} in ${u_stage} (universal hard ceiling < 45 s matching Verify / build CI; PR-touched ceiling < 30 s)." >&2
    done < "$universal_flagged_file"
  fi

  if [[ "$verify_passed" == 0 ]]; then
    if (( fail_touched_count > 0 || fail_local_strict_count > 0 || fail_universal_count > 0 )); then
      module_budget_status='FAIL_WITH_VERIFY'
      module_budget_rc=1
      module_budget_state='1'
    else
      module_budget_status='VERIFY_FAILED'
      module_budget_rc=0
      module_budget_state='skipped (verify failed)'
    fi
  elif [[ -n "$budget_error" ]]; then
    module_budget_status='FAIL'
    module_budget_rc=1
    module_budget_state='1'
    if (( fail_touched_count == 0 && fail_local_strict_count == 0 && fail_universal_count == 0 )) || [[ "$isolated_recheck_err_note" == 1 ]]; then
      if [[ "${GITHUB_ACTIONS:-}" == 'true' ]]; then
        echo "::error title=Verify / single-module elaboration budget::${budget_error}"
      else
        echo "gate: single-module budget ERROR: ${budget_error}" >&2
      fi
    fi
  else
    module_budget_rc=0
    module_budget_state='0'
    if [[ "$cached_noop" == 1 ]]; then
      module_budget_status='PASS_CACHED'
      echo 'gate: single-module budget note: 0 modules rebuilt (local .lake/build cache already up to date); run ./scripts/profile-proof-cpu.sh for cold per-module elaboration timings.'
    elif (( local_alert_count > 0 )); then
      module_budget_status='PASS_ALERT'
      module_budget_over=1
    elif [[ "$isolated_recheck_passed" == 1 ]]; then
      module_budget_status='PASS_ISOLATED_RECHECK'
      module_budget_over=1
    elif (( local_warn_count > 0 || warn_count > 0 )); then
      module_budget_status='PASS_WARN'
      module_budget_over=1
    else
      module_budget_status='PASS'
    fi
  fi

  if (( built_total > 0 && touched_total > 0 && touched_built < touched_total )); then
    touched_uncovered=$((touched_total - touched_built))
    echo "gate: single-module budget note: ${touched_uncovered}/${touched_total} PR-touched module(s) were not rebuilt in verification stages (up-to-date local .lake/build cache or deferred host-app module); run ./scripts/profile-proof-cpu.sh for cold timings."
  fi

  if [[ -n "$isolated_recheck_summary" ]]; then
    echo "gate: single-module budget status=${module_budget_status} built=${built_total} (s1=${s1_count},s2p1=${s2p1_count},s2p2=${s2p2_count},s2p3=${s2p3_count},s2p4=${s2p4_count},s2=${s2_count}), touched=${touched_total} (built=${touched_built}), max=${slowest_all}, touched_max=${slowest_touched}, local_warn=${local_warn_count}, local_alert=${local_alert_count}, warn=${warn_count}, fail_local=${fail_local_strict_count}, fail_touched=${fail_touched_count}, fail_univ=${fail_universal_count}, isolated_recheck=${isolated_recheck_summary}"
  else
    echo "gate: single-module budget status=${module_budget_status} built=${built_total} (s1=${s1_count},s2p1=${s2p1_count},s2p2=${s2p2_count},s2p3=${s2p3_count},s2p4=${s2p4_count},s2=${s2_count}), touched=${touched_total} (built=${touched_built}), max=${slowest_all}, touched_max=${slowest_touched}, local_warn=${local_warn_count}, local_alert=${local_alert_count}, warn=${warn_count}, fail_local=${fail_local_strict_count}, fail_touched=${fail_touched_count}, fail_univ=${fail_universal_count}"
  fi
  if [[ -n "$top_line" ]]; then
    echo "gate: slowest built modules (top ${top_rank}): ${top_line}"
  fi

  module_budget_dur=$((SECONDS - module_budget_start))
  if [[ "$verify_passed" == 1 || "$module_budget_rc" != 0 ]]; then
    step "single-module elaboration budget exited ${module_budget_rc} (${module_budget_status})"
  else
    step "single-module elaboration budget partial (${module_budget_status}; verification exited ${verified})"
  fi
}

check_codeowners_touched() {
  local base_commit='' merge_base='' base_label='' git_error='' ct_out='' ct_err=''
  local ct_rc=0 ct_err_file="$gate_scratch/codeowners-touched.err"
  local gates_bin='lean/.lake/build/bin/acorn-gates'
  local valid_re='^codeowners_touched=(0 none|[1-9][0-9]* [^[:space:]].*)$'

  codeowners_touched_start="$SECONDS"
  codeowners_touched_state='running'
  codeowners_touched_rc=1
  codeowners_touched_line=''

  if [[ "$stage1_rc" != '0' ]]; then
    codeowners_touched_state='skipped (stage1 failed)'
    codeowners_touched_dur=$((SECONDS - codeowners_touched_start))
    echo 'gate: codeowners_touched=skipped (stage1 failed)'
    return 0
  fi

  if [[ -n "${ACORN_BASE_REF:-}" ]]; then
    base_label="$ACORN_BASE_REF"
    if ! base_commit=$(git --no-optional-locks rev-parse --verify -q "${ACORN_BASE_REF}^{commit}" 2>/dev/null) ||
       [[ ! "$base_commit" =~ ^[0-9a-f]{40}$ ]]; then
      git_error="failed to resolve ACORN_BASE_REF '${ACORN_BASE_REF}'"
    elif ! merge_base=$(git --no-optional-locks merge-base "$base_commit" HEAD 2>/dev/null) ||
         [[ ! "$merge_base" =~ ^[0-9a-f]{40}$ ]]; then
      git_error="failed to resolve merge-base for ${ACORN_BASE_REF}..HEAD"
    fi
  else
    if base_commit=$(git --no-optional-locks rev-parse --verify -q 'refs/remotes/origin/main^{commit}' 2>/dev/null) &&
       [[ "$base_commit" =~ ^[0-9a-f]{40}$ ]]; then
      base_label='origin/main'
    elif base_commit=$(git --no-optional-locks rev-parse --verify -q 'refs/heads/main^{commit}' 2>/dev/null) &&
         [[ "$base_commit" =~ ^[0-9a-f]{40}$ ]]; then
      base_label='main'
    else
      git_error='failed to resolve origin/main or main base ref (set ACORN_BASE_REF)'
    fi
    if [[ -z "$git_error" ]]; then
      if ! merge_base=$(git --no-optional-locks merge-base "$base_commit" HEAD 2>/dev/null) ||
         [[ ! "$merge_base" =~ ^[0-9a-f]{40}$ ]]; then
        git_error="failed to resolve merge-base for ${base_label}..HEAD (set ACORN_BASE_REF)"
      fi
    fi
  fi

  if [[ -n "$git_error" ]]; then
    echo "gate: codeowners_touched ERROR: ${git_error}" >&2
    codeowners_touched_rc=1
    codeowners_touched_state='1'
    codeowners_touched_dur=$((SECONDS - codeowners_touched_start))
    return 0
  fi

  if [[ -L "$gates_bin" || ! -f "$gates_bin" || ! -x "$gates_bin" ]]; then
    echo "gate: codeowners_touched ERROR: missing or non-executable ${gates_bin}" >&2
    codeowners_touched_rc=1
    codeowners_touched_state='1'
    codeowners_touched_dur=$((SECONDS - codeowners_touched_start))
    return 0
  fi

  : > "$ct_err_file"
  if ct_out=$(env TMPDIR="$gate_scratch/codeowners-tmp" "$timeout_command" --signal=KILL 60s \
      "$gates_bin" codeowners-touched --clean --repo . --merge-base "$merge_base" 2>"$ct_err_file"); then
    ct_rc=0
  else
    ct_rc=$?
  fi
  if [[ "$ct_rc" != 0 ]]; then
    if [[ -s "$ct_err_file" ]]; then
      ct_err=$(cat "$ct_err_file")
      echo "gate: codeowners_touched ERROR (exit ${ct_rc}): ${ct_err}" >&2
    else
      echo "gate: codeowners_touched ERROR: acorn-gates codeowners-touched exited ${ct_rc}" >&2
    fi
    codeowners_touched_rc="$ct_rc"
    codeowners_touched_state="$ct_rc"
    codeowners_touched_dur=$((SECONDS - codeowners_touched_start))
    return 0
  fi

  if [[ "$ct_out" == *$'\n'* ]] || [[ ! "$ct_out" =~ $valid_re ]]; then
    echo "gate: codeowners_touched ERROR: unexpected output format from acorn-gates: ${ct_out}" >&2
    codeowners_touched_rc=1
    codeowners_touched_state='1'
    codeowners_touched_dur=$((SECONDS - codeowners_touched_start))
    return 0
  fi

  codeowners_touched_rc=0
  codeowners_touched_state='0'
  codeowners_touched_line="gate: ${ct_out}"
  codeowners_touched_dur=$((SECONDS - codeowners_touched_start))
  printf '%s\n' "$codeowners_touched_line"
}

admit_no_comments_for_post() {
  if ! check_nc_cache_dirs require-present; then
    nc_refusal='integrity'
    nc_admit_state='skipped (integrity failed)'
    nc_state='refused (integrity)'
    commented=1
  elif ! verify_sha256 "$nc_sha256" "$nc_bin"; then
    echo "gate: offline SHA-256 verification failed for $nc_bin" >&2
    nc_refusal='integrity'
    nc_admit_state='skipped (integrity failed)'
    nc_state='refused (integrity)'
    commented=1
  else
    nc_admit_state='running'
    nc_admit_start="$SECONDS"
    nc_admit_rc=0
    run_fg_dep_bounded "$nc_admit_timeout_s" "$gate_scratch/admit-tmp" ./scripts/tracked-files.sh admit-no-comments --clean . || nc_admit_rc=$?
    nc_admit_dur=$((SECONDS - nc_admit_start))
    nc_admit_state="$nc_admit_rc"
    if [[ "$nc_admit_rc" != 0 ]]; then
      nc_refusal='admit'
      nc_state="refused (admission, exit $nc_admit_rc)"
      commented=1
    else
      nc_admitted=1
    fi
  fi
}

run_fg_dep_bounded() {
  local limit_s="$1" custom_tmpdir="$2"
  shift 2
  [[ -n "$custom_tmpdir" && ! -L "$custom_tmpdir" && -d "$custom_tmpdir" ]] || {
    echo 'gate: isolated TMPDIR missing for bounded phase' >&2
    return 1
  }
  local rc=0
  open_fg_reap_fifos || return 1
  set -m
  (
    set +m
    exec 3<&- 4>&- 7<&- 8>&-
    spawn_pgid_reap_anchor "$gate_scratch/fg.pgid" 9
    exec 6>&- 9<&-
    dependency_git
    exec env TMPDIR="$custom_tmpdir" "$timeout_command" --signal=KILL "${limit_s}s" "$@"
  ) &
  fg_child_pid=$!
  set +m
  exec 6>&- 9<&-
  wait "$fg_child_pid" 2>/dev/null || rc=$?
  fg_child_pid=''
  reap_fg_group
  return "$rc"
}

# Dependency checkouts hold a symbolic link as a plain file holding its target (Git's
# core.symlinks), so lean/.lake/packages holds only directories and regular files, the
# only entries no-mistakes stores. This assumes no dependency builds through a link: a
# linked Lean file would fail to compile, and a linked directory of modules would leave
# them out, failing any import of them. Lake's check of each checkout for local changes
# runs Git under the same setting, so it finds none.
dependency_git() {
  local n=${GIT_CONFIG_COUNT:-0}
  export GIT_CONFIG_COUNT=$((n + 1)) "GIT_CONFIG_KEY_$n=core.symlinks" "GIT_CONFIG_VALUE_$n=false"
}

read_pinned_lean_version() {
  local out_var="$1" raw=''
  if [[ -L 'lean/lean-toolchain' || ! -f 'lean/lean-toolchain' ]]; then
    echo 'gate: missing or non-regular lean/lean-toolchain' >&2
    return 1
  fi
  raw=$(<lean/lean-toolchain)
  raw="${raw%$'\r'}"
  if [[ ! "$raw" =~ ^leanprover/lean4:v([0-9]+\.[0-9]+\.[0-9]+(-rc[0-9]+)?)$ ]]; then
    echo "gate: unsupported lean/lean-toolchain: $raw" >&2
    return 1
  fi
  printf -v "$out_var" '%s' "${BASH_REMATCH[1]}"
}

read_olean_header() {
  local olean_file="$1" out_ver="$2" out_gh="$3"
  local parsed='' ver='' gh='' extra=''
  [[ -f "$olean_file" && ! -L "$olean_file" ]] || return 1
  parsed=$(
    head -c 88 -- "$olean_file" | od -An -tx1 -v | LC_ALL=C awk '
      BEGIN {
        n = 0
        hexchars = "0123456789abcdef"
        for (i = 0; i < 16; i++) {
          hval[substr(hexchars, i + 1, 1)] = i
        }
      }
      {
        for (i = 1; i <= NF; i++) {
          tok = tolower($i)
          if (tok !~ /^[0-9a-f][0-9a-f]$/) exit 1
          b[n++] = hval[substr(tok, 1, 1)] * 16 + hval[substr(tok, 2, 1)]
        }
      }
      END {
        if (n != 88) exit 1
        if (b[0] != 111 || b[1] != 108 || b[2] != 101 || b[3] != 97 || b[4] != 110) exit 1
        if (b[5] == 0) exit 1
        if (b[6] != 0 && b[6] != 1) exit 1
        ver = ""
        seen_nul = 0
        for (i = 7; i < 40; i++) {
          c = b[i]
          if (c == 0) {
            seen_nul = 1
          } else {
            if (seen_nul || c < 33 || c > 126) exit 1
            ver = ver sprintf("%c", c)
          }
        }
        if (ver == "") exit 1
        gh = ""
        for (i = 40; i < 80; i++) {
          c = b[i]
          if (!((c >= 48 && c <= 57) || (c >= 97 && c <= 102))) exit 1
          gh = gh sprintf("%c", c)
        }
        printf "%s %s\n", ver, gh
      }
    '
  ) || return 1
  IFS=' ' read -r ver gh extra <<< "$parsed"
  [[ -n "$ver" && "$gh" =~ ^[0-9a-f]{40}$ && -z "$extra" ]] || return 1
  printf -v "$out_ver" '%s' "$ver"
  printf -v "$out_gh" '%s' "$gh"
}

check_mathlib_olean_path() {
  local d='' target='lean/.lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean'
  for d in \
    lean \
    lean/.lake \
    lean/.lake/packages \
    lean/.lake/packages/mathlib \
    lean/.lake/packages/mathlib/.lake \
    lean/.lake/packages/mathlib/.lake/build \
    lean/.lake/packages/mathlib/.lake/build/lib \
    lean/.lake/packages/mathlib/.lake/build/lib/lean; do
    if [[ -L "$d" ]]; then
      echo "gate: refusing symlinked provisioned directory: $d" >&2
      return 1
    elif [[ ! -e "$d" ]]; then
      return 2
    elif [[ ! -d "$d" ]]; then
      echo "gate: refusing non-directory provisioned path: $d" >&2
      return 1
    fi
  done
  if [[ -L "$target" ]]; then
    echo "gate: refusing symlinked provisioned file: $target" >&2
    return 1
  elif [[ ! -e "$target" ]]; then
    return 2
  elif [[ ! -f "$target" ]]; then
    echo "gate: refusing non-regular provisioned file: $target" >&2
    return 1
  fi
  return 0
}

remove_untracked_cone_stamp() {
  local cone_stamp='lean/.lake/packages/.acorn-mathlib-cone.stamp'
  if [[ -L "$cone_stamp" || ( -e "$cone_stamp" && ! -f "$cone_stamp" ) ]]; then
    echo "gate: refusing symlinked or non-regular cone stamp: $cone_stamp" >&2
    return 1
  fi
  if [[ -f "$cone_stamp" ]] &&
     ! git --no-optional-locks ls-files --error-unmatch -- "$cone_stamp" >/dev/null 2>&1; then
    rm -f -- "$cone_stamp"
  fi
}

purge_one_package_build() {
  local pkg_dir="$1" real_pkgs="$2" pkg_name='' real_pkg='' real_lake='' real_build=''
  pkg_name="${pkg_dir##*/}"
  [[ -n "$pkg_name" && "$pkg_name" != .* ]] || return 0
  if [[ -L "$pkg_dir" ]]; then
    echo "gate: refusing symlinked package directory: $pkg_dir" >&2
    return 1
  fi
  [[ -d "$pkg_dir" ]] || return 0
  real_pkg=$(cd "$pkg_dir" && pwd -P) || return 1
  if [[ "$real_pkg" != "$real_pkgs/$pkg_name" ]]; then
    echo "gate: package directory resolves outside lean/.lake/packages: $pkg_dir" >&2
    return 1
  fi
  if [[ -L "$pkg_dir/.lake" || ( -e "$pkg_dir/.lake" && ! -d "$pkg_dir/.lake" ) ]]; then
    echo "gate: refusing non-directory or symlinked package .lake path: $pkg_dir/.lake" >&2
    return 1
  fi
  [[ -d "$pkg_dir/.lake" ]] || return 0
  real_lake=$(cd "$pkg_dir/.lake" && pwd -P) || return 1
  if [[ "$real_lake" != "$real_pkg/.lake" ]]; then
    echo "gate: package .lake resolves outside package directory: $pkg_dir/.lake" >&2
    return 1
  fi
  if [[ -L "$pkg_dir/.lake/build" || ( -e "$pkg_dir/.lake/build" && ! -d "$pkg_dir/.lake/build" ) ]]; then
    echo "gate: refusing non-directory or symlinked package build path: $pkg_dir/.lake/build" >&2
    return 1
  fi
  [[ -d "$pkg_dir/.lake/build" ]] || return 0
  real_build=$(cd "$pkg_dir/.lake/build" && pwd -P) || return 1
  if [[ "$real_build" != "$real_lake/build" ]]; then
    echo "gate: package .lake/build resolves outside package directory: $pkg_dir/.lake/build" >&2
    return 1
  fi
  rm -rf -- "$pkg_dir/.lake/build"
}

find_first_pkg_olean() {
  local pkg_lib="$1" out_var="$2"
  local cand='' sub1='' sub2=''
  printf -v "$out_var" '%s' ''
  for cand in "$pkg_lib"/*.olean; do
    printf -v "$out_var" '%s' "$cand"
    return 0
  done
  for sub1 in "$pkg_lib"/*; do
    if [[ -L "$sub1" ]]; then
      echo "gate: refusing symlinked package build directory: $sub1" >&2
      return 1
    fi
    [[ -d "$sub1" ]] || continue
    for cand in "$sub1"/*.olean; do
      printf -v "$out_var" '%s' "$cand"
      return 0
    done
  done
  for sub1 in "$pkg_lib"/*; do
    [[ ! -L "$sub1" && -d "$sub1" ]] || continue
    for sub2 in "$sub1"/*; do
      if [[ -L "$sub2" ]]; then
        echo "gate: refusing symlinked package build directory: $sub2" >&2
        return 1
      fi
      [[ -d "$sub2" ]] || continue
      for cand in "$sub2"/*.olean; do
        printf -v "$out_var" '%s' "$cand"
        return 0
      done
    done
  done
  return 0
}

purge_stale_package_builds() {
  local expected_ver="$1" expected_gh="$2"
  local real_root='' real_pkgs='' mathlib_rc=0 olean_ver='' olean_gh=''
  local pkg_dir='' pkg_name='' pkg_lib='' found_cand=''
  local nullglob_was_set=0 rc=0

  if [[ -L 'lean' || ! -d 'lean' || -L 'lean/.lake' || ( -e 'lean/.lake' && ! -d 'lean/.lake' ) ||
        -L 'lean/.lake/packages' || ( -e 'lean/.lake/packages' && ! -d 'lean/.lake/packages' ) ]]; then
    echo 'gate: refusing symlinked or non-directory lean/.lake/packages' >&2
    return 1
  fi
  [[ -d 'lean/.lake/packages' ]] || return 0
  real_root=$(pwd -P) || return 1
  real_pkgs=$(cd 'lean/.lake/packages' && pwd -P) || return 1
  if [[ "$real_pkgs" != "$real_root/lean/.lake/packages" ]]; then
    echo 'gate: lean/.lake/packages resolves outside repository' >&2
    return 1
  fi

  check_mathlib_olean_path || mathlib_rc=$?
  if [[ "$mathlib_rc" == 1 ]]; then
    return 1
  fi

  if shopt -q nullglob; then
    nullglob_was_set=1
  fi
  shopt -s nullglob

  if [[ "$mathlib_rc" == 0 ]]; then
    if ! read_olean_header 'lean/.lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean' olean_ver olean_gh ||
       [[ "$olean_ver" != "$expected_ver" || "$olean_gh" != "$expected_gh" ]]; then
      echo "gate: on-disk Mathlib.olean header (${olean_ver:-invalid}/${olean_gh:-invalid}) does not match lean/lean-toolchain (${expected_ver}/${expected_gh}); clearing stale package build directories" >&2
      if ! remove_untracked_cone_stamp; then
        rc=1
      else
        for pkg_dir in lean/.lake/packages/*; do
          purge_one_package_build "$pkg_dir" "$real_pkgs" || { rc=1; break; }
        done
      fi
      if [[ "$nullglob_was_set" == 0 ]]; then
        shopt -u nullglob
      fi
      return "$rc"
    fi
  fi

  for pkg_dir in lean/.lake/packages/*; do
    pkg_name="${pkg_dir##*/}"
    [[ -n "$pkg_name" && "$pkg_name" != .* ]] || continue
    if [[ "$pkg_name" == 'mathlib' && "$mathlib_rc" == 0 ]]; then
      continue
    fi
    if [[ -L "$pkg_dir" ]]; then
      echo "gate: refusing symlinked package directory: $pkg_dir" >&2
      rc=1
      break
    fi
    [[ -d "$pkg_dir" ]] || continue
    pkg_lib="$pkg_dir/.lake/build/lib/lean"
    if [[ -L "$pkg_dir/.lake" || -L "$pkg_dir/.lake/build" || -L "$pkg_dir/.lake/build/lib" || -L "$pkg_lib" ]]; then
      echo "gate: refusing symlinked package build path under $pkg_dir" >&2
      rc=1
      break
    fi
    [[ -d "$pkg_lib" ]] || continue
    found_cand=''
    if ! find_first_pkg_olean "$pkg_lib" found_cand; then
      rc=1
      break
    fi
    [[ -n "$found_cand" ]] || continue
    if [[ -L "$found_cand" || ! -f "$found_cand" ]]; then
      echo "gate: refusing symlinked or non-regular .olean file: $found_cand" >&2
      rc=1
      break
    fi
    olean_ver=''
    olean_gh=''
    if ! read_olean_header "$found_cand" olean_ver olean_gh ||
       [[ "$olean_ver" != "$expected_ver" || "$olean_gh" != "$expected_gh" ]]; then
      echo "gate: on-disk ${pkg_name} .olean header (${olean_ver:-invalid}/${olean_gh:-invalid}) does not match lean/lean-toolchain (${expected_ver}/${expected_gh}); clearing stale ${pkg_name} build directory" >&2
      remove_untracked_cone_stamp || { rc=1; break; }
      purge_one_package_build "$pkg_dir" "$real_pkgs" || { rc=1; break; }
    fi
  done

  if [[ "$nullglob_was_set" == 0 ]]; then
    shopt -u nullglob
  fi
  return "$rc"
}

provision_lean_workspace() {
  # Parallel cache extraction can exhaust macOS's inherited 256-descriptor limit.
  # Give provisioning a process-local floor before Lake can fetch dependencies;
  # preserve higher limits and the hard limit. This is a budget, not a peak bound.
  local descriptor_limit current=0 cone_ready=0 restore_ran=0
  local expected_lean_ver='' active_lean_ver='' active_lean_gh='' olean_ver='' olean_gh=''
  local pin_line='' pin_tc='' pin_man='' pin_imp='' pin_dig='' pin_ok=1
  local cur_tc='' cur_man='' cur_imp='' cur_tag='' k v cone_out=''
  local cone_stamp='lean/.lake/packages/.acorn-mathlib-cone.stamp'
  local stamp_line='' stamp_tc='' stamp_man='' stamp_imp='' stamp_tag='' stamp_dig='' stamp_via='' stamp_ok=1
  local mathlib_path_rc=0
  descriptor_limit=$(ulimit -Sn)
  if [[ "$descriptor_limit" != unlimited ]] && (( descriptor_limit < 4096 )); then
    ulimit -Sn 4096
  fi
  ./scripts/tracked-files.sh sync-config --clean --admit-manifest .
  read_pinned_lean_version expected_lean_ver || exit 1
  active_lean_ver=$(cd lean && lean --short-version) || {
    echo 'gate: failed to query active Lean --short-version' >&2
    exit 1
  }
  active_lean_ver="${active_lean_ver%$'\r'}"
  active_lean_gh=$(cd lean && lean --githash) || {
    echo 'gate: failed to query active Lean --githash' >&2
    exit 1
  }
  active_lean_gh="${active_lean_gh%$'\r'}"
  if [[ "$active_lean_ver" != "$expected_lean_ver" || ! "$active_lean_gh" =~ ^[0-9a-f]{40}$ ]]; then
    echo "gate: active Lean compiler (${active_lean_ver:-unknown}, ${active_lean_gh:-unknown}) does not match lean/lean-toolchain (${expected_lean_ver})" >&2
    exit 1
  fi
  purge_stale_package_builds "$expected_lean_ver" "$active_lean_gh" || exit 1
  if [[ "$(uname -s)-$(uname -m)" == 'Linux-x86_64' &&
        "${ACORN_DISABLE_GHCR_RESTORE:-0}" != '1' &&
        -f "$ci_pkg_pin" && ! -L "$ci_pkg_pin" &&
        ! -f 'lean/.lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean' ]]; then
    ./scripts/ci-packages.sh restore-ci-deps || true
    restore_ran=1
  fi
  if [[ "$restore_ran" == 1 ]]; then
    purge_stale_package_builds "$expected_lean_ver" "$active_lean_gh" || exit 1
  fi
  if [[ -L "$cone_stamp" || ( -e "$cone_stamp" && ! -f "$cone_stamp" ) ]]; then
    echo "gate: refusing symlinked or non-regular cone stamp: $cone_stamp" >&2
    exit 1
  fi
  check_mathlib_olean_path || mathlib_path_rc=$?
  if [[ "$mathlib_path_rc" == 1 ]]; then
    exit 1
  fi
  if [[ "$mathlib_path_rc" == 0 &&
        -f "$ci_pkg_pin" && ! -L "$ci_pkg_pin" &&
        -f "$cone_stamp" && ! -L "$cone_stamp" ]] &&
     ! git --no-optional-locks ls-files --error-unmatch -- "$cone_stamp" >/dev/null 2>&1; then
    if read_olean_header 'lean/.lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean' olean_ver olean_gh &&
       [[ "$olean_ver" == "$expected_lean_ver" && "$olean_gh" == "$active_lean_gh" ]]; then
      while IFS= read -r pin_line || [[ -n "$pin_line" ]]; do
        pin_line="${pin_line%$'\r'}"
        [[ -z "$pin_line" || "$pin_line" == \#* ]] && continue
        if [[ "$pin_line" != *=* ]]; then
          pin_ok=0
          break
        fi
        k="${pin_line%%=*}"
        v="${pin_line#*=}"
        case "$k" in
          TOOLCHAIN_SHA256)
            [[ -z "$pin_tc" ]] || { pin_ok=0; break; }
            pin_tc="$v" ;;
          MANIFEST_SHA256)
            [[ -z "$pin_man" ]] || { pin_ok=0; break; }
            pin_man="$v" ;;
          CONE_IMPORTS_SHA256)
            [[ -z "$pin_imp" ]] || { pin_ok=0; break; }
            pin_imp="$v" ;;
          MATHLIB_CONE_DIGEST)
            [[ -z "$pin_dig" ]] || { pin_ok=0; break; }
            pin_dig="$v" ;;
        esac
      done < "$ci_pkg_pin"
      if [[ "$pin_ok" == 1 && "$pin_tc" =~ ^[0-9a-f]{64}$ && "$pin_man" =~ ^[0-9a-f]{64}$ &&
            "$pin_imp" =~ ^[0-9a-f]{64}$ && "$pin_dig" =~ ^sha256:[0-9a-f]{64}$ ]]; then
        if cone_out=$(./scripts/ci-packages.sh mathlib-cone-key 2>/dev/null); then
          while IFS='=' read -r k v; do
            case "$k" in
              TOOLCHAIN_SHA256) cur_tc="$v" ;;
              MANIFEST_SHA256) cur_man="$v" ;;
              CONE_IMPORTS_SHA256) cur_imp="$v" ;;
              MATHLIB_CONE_TAG) cur_tag="$v" ;;
            esac
          done <<< "$cone_out"
          if [[ "$cur_tc" =~ ^[0-9a-f]{64}$ && "$cur_man" =~ ^[0-9a-f]{64}$ &&
                "$cur_imp" =~ ^[0-9a-f]{64}$ && "$cur_tag" =~ ^cone-[0-9a-f]{64}$ &&
                "$pin_tc" == "$cur_tc" && "$pin_man" == "$cur_man" ]]; then
            while IFS= read -r stamp_line || [[ -n "$stamp_line" ]]; do
              stamp_line="${stamp_line%$'\r'}"
              [[ -z "$stamp_line" ]] && continue
              if [[ "$stamp_line" != *=* ]]; then
                stamp_ok=0
                break
              fi
              k="${stamp_line%%=*}"
              v="${stamp_line#*=}"
              case "$k" in
                TOOLCHAIN_SHA256)
                  [[ -z "$stamp_tc" ]] || { stamp_ok=0; break; }
                  stamp_tc="$v" ;;
                MANIFEST_SHA256)
                  [[ -z "$stamp_man" ]] || { stamp_ok=0; break; }
                  stamp_man="$v" ;;
                CONE_IMPORTS_SHA256)
                  [[ -z "$stamp_imp" ]] || { stamp_ok=0; break; }
                  stamp_imp="$v" ;;
                MATHLIB_CONE_TAG)
                  [[ -z "$stamp_tag" ]] || { stamp_ok=0; break; }
                  stamp_tag="$v" ;;
                MATHLIB_CONE_DIGEST)
                  [[ -z "$stamp_dig" ]] || { stamp_ok=0; break; }
                  stamp_dig="$v" ;;
                VERIFIED_VIA)
                  [[ -z "$stamp_via" ]] || { stamp_ok=0; break; }
                  stamp_via="$v" ;;
                *)
                  stamp_ok=0
                  break ;;
              esac
            done < "$cone_stamp"
            if [[ "$stamp_ok" == 1 &&
                  "$stamp_tc" == "$cur_tc" &&
                  "$stamp_man" == "$cur_man" &&
                  "$stamp_imp" == "$cur_imp" &&
                  "$stamp_tag" == "$cur_tag" &&
                  "$stamp_dig" =~ ^sha256:[0-9a-f]{64}$ &&
                  ( ( "$stamp_via" == 'pin' && "$pin_imp" == "$cur_imp" && "$stamp_dig" == "$pin_dig" ) ||
                    "$stamp_via" == 'sigstore' ) ]]; then
              cone_ready=1
            fi
          fi
        fi
      fi
    fi
    if [[ "$cone_ready" == 0 ]]; then
      remove_untracked_cone_stamp || exit 1
    fi
  fi
  dependency_git
  cd lean
  if [[ "$cone_ready" == 1 ]]; then
    # Cone-restored workspace with verified on-disk Mathlib.olean binary header
    # and verified untracked cone-key stamp matching the current toolchain,
    # manifest, and cone imports: verify or build only the tool targets without
    # running umbrella `lake build --no-build Mathlib` (which would trigger
    # `lake exe cache get` for unimported Mathlib modules).
    lake -f lakefile.lean build --no-build regula/lint regula/verify_shards regulaInterface leanIntentBridge leanIntentNative || current=$?
    case "$current" in
      0) ;;
      3)
        lake -f lakefile.lean build regula/lint regula/verify_shards regulaInterface leanIntentBridge leanIntentNative ;;
      *) exit "$current" ;;
    esac
  else
    # Lake decides whether Mathlib and Regula's executables need provisioning: with
    # --no-build it exits 3 unless every artifact and trace of these targets is current.
    lake -f lakefile.lean build --no-build Mathlib regula/lint regula/verify_shards || current=$?
    case "$current" in
      0) ;;
      3)
        # The upstream cache can omit modules; Lake compiles only those it lacks.
        lake -f lakefile.lean exe cache get
        lake -f lakefile.lean build Mathlib regula/lint regula/verify_shards ;;
      *) exit "$current" ;;
    esac
    # lean-intent and Regula publish no Lake build cache (their Linux-x86_64 GHCR packages
    # are restored via scripts/ci-packages.sh when lean/ci-packages.pin applies). This builds the lean-intent modules the
    # intent bridge and intent-check import with the native objects intent-check links, and the
    # Regula modules the decision registries and AcornTools.Theorems import with their native objects.
    lake -f lakefile.lean build regulaInterface leanIntentBridge leanIntentNative
  fi
}

provision_state='running'
provision_start="$SECONDS"
step 'provisioning the pinned dependencies'
run_fg_group "$gate_scratch/prov-tmp" provision_lean_workspace
run_fg_exec "$gate_scratch/prov-tmp" ./scripts/lean.sh provision-status
check_nc_cache_dirs allow-missing
if [[ ! -L "$nc_bin" && -e "$nc_bin" && ! -f "$nc_bin" ]]; then
  echo "gate: refusing unexpected non-regular cache entry: $nc_bin" >&2
  exit 1
fi
if verify_sha256 "$nc_sha256" "$nc_bin"; then
  [[ -x "$nc_bin" ]] || chmod 755 "$nc_bin"
else
  if [[ -L "$nc_bin" ]]; then
    echo "gate: removing symlinked $nc_bin; re-downloading" >&2
    rm -f "$nc_bin"
  elif [[ -f "$nc_bin" ]]; then
    echo "gate: cached $nc_bin failed SHA-256 verification; re-downloading" >&2
  fi
  nc_dl_dir="$gate_scratch/nc-download"
  mkdir -p "$nc_dl_dir"
  nc_dl_rc=1
  for nc_attempt in 1 2 3; do
    nc_dl_rc=0
    run_fg_exec "$nc_dl_dir" curl --fail --silent --show-error --location --proto '=https' --tlsv1.2 \
      --connect-timeout 10 --max-time 90 --retry 2 --retry-delay 2 --retry-max-time 120 \
      --output "$nc_dl_dir/no-comments" \
      "https://github.com/rbeauchamp/lean-no-comments/releases/download/${nc_version}/no-comments-${nc_target}" || nc_dl_rc=$?
    if [[ "$nc_dl_rc" == 0 ]]; then
      break
    fi
    if (( nc_attempt < 3 )); then
      echo "gate: download of no-comments-${nc_target} failed (attempt ${nc_attempt}/3, exit ${nc_dl_rc}); retrying" >&2
      sleep $((nc_attempt * 2))
    fi
  done
  if [[ "$nc_dl_rc" != 0 ]]; then
    exit "$nc_dl_rc"
  fi
  if ! verify_sha256 "$nc_sha256" "$nc_dl_dir/no-comments"; then
    echo "gate: downloaded no-comments-${nc_target} failed SHA-256 verification" >&2
    exit 1
  fi
  ensure_nc_cache_dirs
  if [[ -L "$nc_bin" || ( -e "$nc_bin" && ! -f "$nc_bin" ) ]]; then
    echo "gate: refusing unexpected non-regular cache entry: $nc_bin" >&2
    exit 1
  fi
  chmod 755 "$nc_dl_dir/no-comments"
  mv -f "$nc_dl_dir/no-comments" "$nc_bin"
  rm -rf "$nc_dl_dir"
fi
run_fg_exec "$gate_scratch/prov-tmp" ./scripts/shellcheck.sh provision
provision_dur=$((SECONDS - provision_start))
provision_state='0'
step 'provisioned'
[[ "$provision_only" == 0 ]] || exit 0

if command -v gtimeout >/dev/null 2>&1; then
  timeout_command=gtimeout
elif command -v timeout >/dev/null 2>&1; then
  timeout_command=timeout
else
  echo "gate: GNU coreutils timeout is required (macOS: brew install coreutils)" >&2
  exit 127
fi
if [[ $("$timeout_command" --version) != *"GNU coreutils"* ]]; then
  echo "gate: GNU coreutils timeout is required" >&2
  exit 127
fi

# Six bounded stages of ordinary verification—Stage 1 (`build-executing`), four
# layered Kahn-topological depth-weighted verification prefix partitions
# (`build-verif-part 1..4 5`), and final Stage 2 (`./scripts/verify.sh`,
# finishing remaining verification modules plus full compiled audits)—each under
# its own unloosened 360-second SIGKILL deadline (capturing Lake's existing
# `Built <Module> (<duration>)` lines via FIFO+tee in zero extra compiles to
# enforce Verify / build's per-module elaboration budget locally), then the
# Regula audit (scripts/regula.sh: Regula's proof verdict, by the two commands
# its release publishes), lean-intent's three checks (intent-check,
# lean/AcornTools/Intent.lean: implementation, required-theorems, and strict
# execution on Lake's default libraries and executables), frame-check
# (lean/AcornTools/Frame.lean), and the pinned no-comments binary
# (lean/no-comments.pin). Because no-comments elaborates scoped Lean files, it runs only
# when ordinary verification succeeded (guaranteeing source admission passed first), after
# cache-containment, offline SHA-256, and bounded tracked-file admission; when verification
# failed, no-comments is refused without elaborating un-admitted sources. When Stage 1
# fails, any intermediate verification partition (`build-verif-part 1..4 5`) fails, or
# final Stage 2 is killed by its 360s SIGKILL timeout (exit 137),
# .olean artifacts are incomplete, so all post-verify checks (Regula, intent-check,
# frame-check, and no-comments) are skipped and the gate fails closed immediately after
# single-module budget and CODEOWNERS-touched reporting (with codeowners_touched itself
# skipped when Stage 1 fails). On non-timeout final Stage-2 failures (where Stage 1 and
# verification partitions 1/5..4/5 built cleanly), Regula, intent-check, and frame-check
# still run sequentially for diagnostics while no-comments remains refused.
#
# Execution topology & deadlines:
# - Hosted CI (CI=true / GITHUB_ACTIONS=true) keeps exact dedicated-runner deadlines
#   (60s/600s/180s/120s/300s) and overlaps Regula in the foreground against a background
#   subshell running lean-intent and frame-check concurrently and then no-comments (--jobs
#   clamped to 1..6) when verification passed.
# - Local non-CI workstations cap Lake's Task worker pool via LEAN_NUM_THREADS
#   (cpus/2 clamped to 1..4 via detect_nc_jobs, matching hosted 4-vCPU CI
#   concurrency and local no-comments --jobs) across the six verify.sh stages
#   whenever LEAN_NUM_THREADS is unset or empty—preserving explicit caller
#   LEAN_NUM_THREADS and leaving hosted CI untouched—and run post-verify checks
#   serially (Regula -> intent-check -> frame-check -> no-comments with --jobs
#   conservatively capped to 1..4) under finite shared-host SIGKILL ceilings
#   (120s/900s/360s/300s/600s) while keeping early-warning target budgets
#   (305s per stage, 360s/45s/240s/180s/600s/900s) and verify.sh's 360s caps
#   unchanged, eliminating shared-host oversubscription and self-contention
#   SIGKILLs under parallel workstation load.

if [[ "$is_ci" == 0 && -z "${LEAN_NUM_THREADS:-}" ]]; then
  local_lake_threads=$(detect_nc_jobs)
fi

verified=0
stage1_state='running'
stage1_start="$SECONDS"
step 'verification, stage one'
stage1_rc=0
stage2p1_rc=''
stage2p2_rc=''
stage2p3_rc=''
stage2p4_rc=''
stage2_rc=''
failed_verif_stage=''
failed_verif_rc=''
run_verify_stage_logged "$stage1_log" "$gate_scratch/stage1-tmp" ./scripts/verify.sh build-executing || stage1_rc=$?
stage1_dur=$((SECONDS - stage1_start))
stage1_state="$stage1_rc"
if [[ "$stage1_rc" == 0 ]]; then
  stage2p1_ran=1
  stage2p1_state='running'
  stage2p1_start="$SECONDS"
  step 'verification, part 1/5 (build-verif-part 1 5)'
  stage2p1_rc=0
  run_verify_stage_logged "$stage2p1_log" "$gate_scratch/stage2-part1-tmp" \
    ./scripts/verify.sh build-verif-part 1 5 || stage2p1_rc=$?
  stage2p1_dur=$((SECONDS - stage2p1_start))
  stage2p1_state="$stage2p1_rc"
  if [[ "$stage2p1_rc" == 0 ]]; then
    stage2p2_ran=1
    stage2p2_state='running'
    stage2p2_start="$SECONDS"
    step 'verification, part 2/5 (build-verif-part 2 5)'
    stage2p2_rc=0
    run_verify_stage_logged "$stage2p2_log" "$gate_scratch/stage2-part2-tmp" \
      ./scripts/verify.sh build-verif-part 2 5 || stage2p2_rc=$?
    stage2p2_dur=$((SECONDS - stage2p2_start))
    stage2p2_state="$stage2p2_rc"
    if [[ "$stage2p2_rc" == 0 ]]; then
      stage2p3_ran=1
      stage2p3_state='running'
      stage2p3_start="$SECONDS"
      step 'verification, part 3/5 (build-verif-part 3 5)'
      stage2p3_rc=0
      run_verify_stage_logged "$stage2p3_log" "$gate_scratch/stage2-part3-tmp" \
        ./scripts/verify.sh build-verif-part 3 5 || stage2p3_rc=$?
      stage2p3_dur=$((SECONDS - stage2p3_start))
      stage2p3_state="$stage2p3_rc"
      if [[ "$stage2p3_rc" == 0 ]]; then
        stage2p4_ran=1
        stage2p4_state='running'
        stage2p4_start="$SECONDS"
        step 'verification, part 4/5 (build-verif-part 4 5)'
        stage2p4_rc=0
        run_verify_stage_logged "$stage2p4_log" "$gate_scratch/stage2-part4-tmp" \
          ./scripts/verify.sh build-verif-part 4 5 || stage2p4_rc=$?
        stage2p4_dur=$((SECONDS - stage2p4_start))
        stage2p4_state="$stage2p4_rc"
        if [[ "$stage2p4_rc" == 0 ]]; then
          stage2_ran=1
          stage2_state='running'
          stage2_start="$SECONDS"
          step 'verification, stage two'
          stage2_rc=0
          run_verify_stage_logged "$stage2_log" "$gate_scratch/stage2-tmp" \
            "ACORN_NATIVE_AUDIT_METRICS_DIR=$native_audit_metrics" \
            ./scripts/verify.sh || stage2_rc=$?
          stage2_dur=$((SECONDS - stage2_start))
          stage2_state="$stage2_rc"
          sync_stage2_native_audit_state 0
          if [[ "$stage2_rc" == 0 && ( "$native_audit_state" != '0' || ! "$native_audit_dur" =~ ^[0-9]+$ ) ]]; then
            echo 'gate: Stage-2 verification succeeded without valid native-audit timing metrics' >&2
            native_audit_state='metrics unavailable'
            verified=1
          else
            verified="$stage2_rc"
          fi
        else
          stage2_state='skipped'
          native_audit_state='skipped'
          failed_verif_stage='part 4/5'
          failed_verif_rc="$stage2p4_rc"
          verified="$stage2p4_rc"
        fi
      else
        stage2p4_state='skipped'
        stage2_state='skipped'
        native_audit_state='skipped'
        failed_verif_stage='part 3/5'
        failed_verif_rc="$stage2p3_rc"
        verified="$stage2p3_rc"
      fi
    else
      stage2p3_state='skipped'
      stage2p4_state='skipped'
      stage2_state='skipped'
      native_audit_state='skipped'
      failed_verif_stage='part 2/5'
      failed_verif_rc="$stage2p2_rc"
      verified="$stage2p2_rc"
    fi
  else
    stage2p2_state='skipped'
    stage2p3_state='skipped'
    stage2p4_state='skipped'
    stage2_state='skipped'
    native_audit_state='skipped'
    failed_verif_stage='part 1/5'
    failed_verif_rc="$stage2p1_rc"
    verified="$stage2p1_rc"
  fi
else
  stage2p1_state='skipped'
  stage2p2_state='skipped'
  stage2p3_state='skipped'
  stage2p4_state='skipped'
  stage2_state='skipped'
  native_audit_state='skipped'
  verified="$stage1_rc"
fi

check_single_module_budget
check_codeowners_touched

audited=1
intended=1
framed=1
commented=1
nc_jobs=''
nc_refusal=''
nc_admitted=0
nc_admit_rc=0
post_mode='serial'
post_wall_state='not reached'
post_start=''

if [[ "$verified" == 0 && "$is_ci" == 1 ]]; then
  post_mode='overlapped'
  post_wall_state='running'
  post_start="$SECONDS"
  nc_jobs=$(detect_nc_jobs)
  admit_no_comments_for_post

  nc_args=(check --jobs "$nc_jobs")
  if [[ -n "${ACORN_BASE_REF:-}" ]]; then
    nc_args+=(--base-ref "$ACORN_BASE_REF")
  fi

  if [[ "$nc_admitted" == 1 ]]; then
    step "verification exited $verified; Regula audit beside lean-intent, frame and no-comments checks"
  else
    step "verification exited $verified; Regula audit beside lean-intent and frame checks"
  fi
  bg_supervisor_launched=1
  sup_ctrl="$gate_scratch/sup.ctrl"
  sup_done="$gate_scratch/sup.done"
  rm -f "$sup_ctrl" "$sup_done"
  mkfifo "$sup_ctrl" "$sup_done"
  exec 4<>"$sup_ctrl"
  exec 5<"$sup_ctrl"
  exec 6<>"$sup_done"
  exec 3<"$sup_done"
  rm -f "$sup_ctrl" "$sup_done"
  sup_ctrl_open=1

  set -m
  (
    set +m
    exec 3<&- 4>&-
    spawn_pgid_reap_anchor "$gate_scratch/sup.pgid" 5 term-then-kill
    exec 5<&-
    bg_child_pid=''
    bg_reap_open=0
    bg_parallel_pids=()
    # shellcheck disable=SC2317,SC2329
    reap_bg_group() {
      if [[ "$bg_reap_open" == 1 ]]; then
        exec 7>&- 8<&- 4>&-
        while IFS= read -r _ <&5; do :; done 2>/dev/null || true
        bg_reap_open=0
        exec 5<&-
      fi
    }
    # Worker trap: only reaps its own single bounded child group, never sibling workers.
    # shellcheck disable=SC2317,SC2329
    cleanup_bg_worker() {
      trap '' INT TERM
      local pid="$bg_child_pid"
      bg_child_pid=''
      reap_bg_group
      if [[ -n "$pid" ]]; then
        wait "$pid" 2>/dev/null || true
      fi
    }
    # Invoked by the background supervisor subshell's EXIT/INT/TERM traps.
    # shellcheck disable=SC2317,SC2329
    cleanup_bg_supervisor() {
      trap '' INT TERM
      local pid="$bg_child_pid" wpid
      bg_child_pid=''
      if (( ${#bg_parallel_pids[@]} > 0 )); then
        for wpid in "${bg_parallel_pids[@]}"; do
          [[ -n "$wpid" ]] || continue
          if [[ -n "$gate_scratch" ]] && job_is_running "$wpid" "$gate_scratch/sup-jobs.tmp"; then
            kill -TERM "$wpid" 2>/dev/null || true
          fi
        done
        for wpid in "${bg_parallel_pids[@]}"; do
          [[ -n "$wpid" ]] || continue
          wait "$wpid" 2>/dev/null || true
        done
        bg_parallel_pids=()
      fi
      reap_bg_group
      if [[ -n "$pid" ]]; then
        wait "$pid" 2>/dev/null || true
      fi
    }
    trap cleanup_bg_supervisor EXIT
    trap 'cleanup_bg_supervisor; exit 130' INT
    trap 'cleanup_bg_supervisor; exit 143' TERM

    run_bg_bounded() {
      local tag="$1" limit_s="$2" custom_tmpdir="$3" prefix="$4"
      shift 4
      [[ -n "$custom_tmpdir" && ! -L "$custom_tmpdir" && -d "$custom_tmpdir" ]] || {
        echo "gate: isolated TMPDIR missing for background phase: $prefix" >&2
        return 1
      }
      local t0="$SECONDS" rc=0
      local ctrl_fifo="$gate_scratch/bg.${tag}.ctrl" done_fifo="$gate_scratch/bg.${tag}.done"
      printf '%d\n' "$t0" > "${prefix}.started.tmp"
      mv -f "${prefix}.started.tmp" "${prefix}.started"
      rm -f "$ctrl_fifo" "$done_fifo"
      mkfifo "$ctrl_fifo" "$done_fifo"
      exec 7<>"$ctrl_fifo"
      exec 8<"$ctrl_fifo"
      exec 4<>"$done_fifo"
      exec 5<"$done_fifo"
      rm -f "$ctrl_fifo" "$done_fifo"
      bg_reap_open=1
      set -m
      (
        set +m
        exec 5<&- 7>&-
        spawn_pgid_reap_anchor "$gate_scratch/bg.${tag}.pgid" 8
        exec 4>&- 6>&- 8<&-
        dependency_git
        exec env TMPDIR="$custom_tmpdir" "$timeout_command" --signal=KILL "${limit_s}s" "$@"
      ) > "${prefix}.log" 2>&1 < /dev/null &
      bg_child_pid=$!
      set +m
      exec 4>&- 8<&-
      wait "$bg_child_pid" 2>/dev/null || rc=$?
      bg_child_pid=''
      reap_bg_group
      printf '%d\n' $((SECONDS - t0)) > "${prefix}.dur.tmp"
      mv -f "${prefix}.dur.tmp" "${prefix}.dur"
      printf '%d\n' "$rc" > "${prefix}.status.tmp"
      mv -f "${prefix}.status.tmp" "${prefix}.status"
    }

    launch_bg_parallel() {
      (
        trap cleanup_bg_worker EXIT
        trap 'cleanup_bg_worker; exit 130' INT
        trap 'cleanup_bg_worker; exit 143' TERM
        run_bg_bounded "$@"
      ) &
      bg_parallel_pids+=("$!")
    }

    launch_bg_parallel intent "$intent_timeout_s" "$gate_scratch/intent-tmp" "$post_logs/intent" \
      ./scripts/lean.sh exe intent-check
    launch_bg_parallel frame "$frame_timeout_s" "$gate_scratch/frame-tmp" "$post_logs/frame" \
      ./scripts/lean.sh exe frame-check

    parallel_rc=0
    for (( idx = 0; idx < ${#bg_parallel_pids[@]}; idx++ )); do
      wpid="${bg_parallel_pids[$idx]}"
      [[ -n "$wpid" ]] || continue
      wrc=0
      wait "$wpid" 2>/dev/null || wrc=$?
      bg_parallel_pids[idx]=''
      if [[ "$wrc" != 0 && "$parallel_rc" == 0 ]]; then
        parallel_rc="$wrc"
      fi
    done
    bg_parallel_pids=()

    if [[ "$nc_admitted" == 1 ]]; then
      run_bg_bounded no-comments "$nc_timeout_s" "$gate_scratch/nc-tmp" "$post_logs/no-comments" \
        "$nc_bin" "${nc_args[@]}"
    fi
    exit "$parallel_rc"
  ) < /dev/null &
  post_checks_pid=$!
  set +m
  exec 5<&- 6>&-

  regula_state='running'
  regula_start="$SECONDS"
  audited=0
  run_fg_dep_bounded "$regula_timeout_s" "$gate_scratch/regula-tmp" ./scripts/regula.sh || audited=$?
  regula_dur=$((SECONDS - regula_start))
  regula_state="$audited"

  post_checks_status=0
  wait "$post_checks_pid" 2>/dev/null || post_checks_status=$?
  post_checks_pid=''
  reap_sup_group

  intended=1
  framed=1
  commented=1
  sync_bg_phase_state 0

  step "Regula audit exited $audited; lean-intent checks"
  if [[ -f "$post_logs/intent.log" ]]; then
    cat "$post_logs/intent.log"
  fi
  if [[ "$intent_state" =~ ^[0-9]+$ ]]; then
    step "lean-intent checks exited $intended; frame check"
  elif [[ "$intent_state" == 'not reached' ]]; then
    step "lean-intent checks not reached (background supervisor exited $post_checks_status); frame check"
  else
    step "lean-intent checks status unavailable (background supervisor exited $post_checks_status); frame check"
  fi

  if [[ -f "$post_logs/frame.log" ]]; then
    cat "$post_logs/frame.log"
  fi
  if [[ "$frame_state" =~ ^[0-9]+$ ]]; then
    step "frame check exited $framed; no-comments check"
  elif [[ "$frame_state" == 'not reached' ]]; then
    step "frame check not reached (background supervisor exited $post_checks_status); no-comments check"
  else
    step "frame check status unavailable (background supervisor exited $post_checks_status); no-comments check"
  fi

  if [[ "$nc_refusal" == 'integrity' ]]; then
    commented=1
    step 'no-comments check refused (integrity check failed)'
  elif [[ "$nc_refusal" == 'admit' ]]; then
    commented=1
    step "no-comments check refused (admission check failed, exit $nc_admit_rc)"
  else
    if [[ -f "$post_logs/no-comments.log" ]]; then
      cat "$post_logs/no-comments.log"
    fi
    if [[ "$nc_state" =~ ^[0-9]+$ ]]; then
      step "no-comments check exited $commented"
    elif [[ "$nc_state" == 'not reached' ]]; then
      step "no-comments check not reached (background supervisor exited $post_checks_status)"
    else
      step "no-comments check status unavailable (background supervisor exited $post_checks_status)"
    fi
  fi
elif [[ "$verified" == 0 ]]; then
  post_mode='serial'
  post_wall_state='running'
  post_start="$SECONDS"
  nc_jobs=$(detect_nc_jobs)
  admit_no_comments_for_post

  nc_args=(check --jobs "$nc_jobs")
  if [[ -n "${ACORN_BASE_REF:-}" ]]; then
    nc_args+=(--base-ref "$ACORN_BASE_REF")
  fi

  step "verification exited $verified; Regula audit (serial local post-checks)"
  regula_state='running'
  regula_start="$SECONDS"
  audited=0
  run_fg_dep_bounded "$regula_timeout_s" "$gate_scratch/regula-tmp" ./scripts/regula.sh || audited=$?
  regula_dur=$((SECONDS - regula_start))
  regula_state="$audited"

  step "Regula audit exited $audited; lean-intent checks"
  intent_state='running'
  intent_start="$SECONDS"
  intended=0
  run_fg_dep_bounded "$intent_timeout_s" "$gate_scratch/intent-tmp" ./scripts/lean.sh exe intent-check || intended=$?
  intent_dur=$((SECONDS - intent_start))
  intent_state="$intended"

  step "lean-intent checks exited $intended; frame check"
  frame_state='running'
  frame_start="$SECONDS"
  framed=0
  run_fg_dep_bounded "$frame_timeout_s" "$gate_scratch/frame-tmp" ./scripts/lean.sh exe frame-check || framed=$?
  frame_dur=$((SECONDS - frame_start))
  frame_state="$framed"

  step "frame check exited $framed; no-comments check"
  if [[ "$nc_refusal" == 'integrity' ]]; then
    commented=1
    step 'no-comments check refused (integrity check failed)'
  elif [[ "$nc_refusal" == 'admit' ]]; then
    commented=1
    step "no-comments check refused (admission check failed, exit $nc_admit_rc)"
  else
    nc_state='running'
    nc_start="$SECONDS"
    commented=0
    run_fg_dep_bounded "$nc_timeout_s" "$gate_scratch/nc-tmp" "$nc_bin" "${nc_args[@]}" || commented=$?
    nc_exec_dur=$((SECONDS - nc_start))
    nc_state="$commented"
    step "no-comments check exited $commented"
  fi
elif [[ "$stage1_rc" != 0 || -n "$failed_verif_stage" || "$stage2_rc" == 137 ]]; then
  if [[ "$stage1_rc" != 0 ]]; then
    post_skip_state='skipped (stage1 failed)'
    post_skip_reason="Stage 1 exited $stage1_rc (verification stages skipped; .olean artifacts incomplete)"
  elif [[ -n "$failed_verif_stage" ]]; then
    if [[ "$failed_verif_rc" == 137 ]]; then
      post_skip_state='skipped (verification timeout)'
      post_skip_reason="Verification ${failed_verif_stage} was killed by its 360s SIGKILL timeout (exit 137; remaining verification stages skipped; .olean artifacts incomplete)"
    else
      post_skip_state="skipped (verification ${failed_verif_stage} failed)"
      post_skip_reason="Verification ${failed_verif_stage} exited ${failed_verif_rc} (remaining verification stages skipped; .olean artifacts incomplete)"
    fi
  else
    post_skip_state='skipped (verification timeout)'
    post_skip_reason="Stage 2 was killed by its 360s SIGKILL timeout (exit 137; .olean artifacts incomplete)"
  fi
  post_mode='skipped'
  nc_refusal='verification'
  nc_admit_state="$post_skip_state"
  regula_state="$post_skip_state"
  intent_state="$post_skip_state"
  frame_state="$post_skip_state"
  nc_state="$post_skip_state"
  post_wall_state="$post_skip_state"
  audited=1
  intended=1
  framed=1
  commented=1
  echo "gate: failing fast because ${post_skip_reason}; skipping Regula, lean-intent, frame, and no-comments checks" >&2
  step "verification exited $verified; skipping post-verify checks (${post_skip_state})"
else
  post_mode='serial'
  post_wall_state='running'
  post_start="$SECONDS"
  nc_admit_state='skipped'
  step "verification exited $verified; Regula audit"
  regula_state='running'
  regula_start="$SECONDS"
  audited=0
  run_fg_dep_bounded "$regula_timeout_s" "$gate_scratch/regula-tmp" ./scripts/regula.sh || audited=$?
  regula_dur=$((SECONDS - regula_start))
  regula_state="$audited"

  step "Regula audit exited $audited; lean-intent checks"
  intent_state='running'
  intent_start="$SECONDS"
  intended=0
  run_fg_dep_bounded "$intent_timeout_s" "$gate_scratch/intent-tmp" ./scripts/lean.sh exe intent-check || intended=$?
  intent_dur=$((SECONDS - intent_start))
  intent_state="$intended"

  step "lean-intent checks exited $intended; frame check"
  frame_state='running'
  frame_start="$SECONDS"
  framed=0
  run_fg_dep_bounded "$frame_timeout_s" "$gate_scratch/frame-tmp" ./scripts/lean.sh exe frame-check || framed=$?
  frame_dur=$((SECONDS - frame_start))
  frame_state="$framed"

  step "frame check exited $framed; no-comments check"
  echo "gate: refusing no-comments check because verification exited $verified" >&2
  nc_refusal='verification'
  nc_state='refused (verification)'
  commented=1
  step 'no-comments check refused (verification failed)'
fi
if [[ "$post_wall_state" == 'running' ]]; then
  post_wall_dur=$((SECONDS - post_start))
  post_wall_state='0'
fi

if [[ "$post_checks_status" != 0 ]]; then
  echo "gate: background post-check supervisor exited $post_checks_status" >&2
fi
emit_gate_summary 0
[[ "$gate_passed" == 1 ]] || exit 1
step 'every merge check passed'
