#!/bin/bash
# Read-only local shift-left diagnostic for touched Acorn Lean modules:
# measures per-file cold Lean elaboration user/wall CPU time into a
# disposable temp directory (>= 10s warn / >= 20s alert by default, with
# optional fail-closed --max-module-secs <N> enforcement),
# flags unused or duplicate direct imports across lean/ and packages/*,
# optionally runs bounded per-module kernel replay (--replay) using Regula's
# finite replayMaxHeartbeats / replayMaxRecDepth limits and IO.CancelToken,
# and runs a CI Warm-Cone Preflight via scripts/ci-packages.sh to warn
# locally on DIRTY=ALL or warm excluded_modules exceeding verify.yml's
# single-stage threshold. Strictly read-only on tracked sources and obeys
# Acorn's zero-run discipline (never invokes Agent.act or any learner binary).
set -euo pipefail

LC_ALL=C
export LC_ALL

usage() {
  cat <<'EOF'
Usage:
  ./scripts/profile-proof-cpu.sh [OPTIONS] [FILE_OR_MODULE ...]

Measure per-file cold Lean elaboration user/wall CPU time, line counts, and
unused or duplicate direct imports for touched .lean modules under lean/ and
packages/*/, and print a CI Warm-Cone Preflight summary via
scripts/ci-packages.sh (flagging DIRTY=ALL or excluded_modules exceeding the
shared hosted single-stage threshold).

Options:
  --base <ref>               Base Git ref for diff discovery (default: origin/main)
  --threshold-s <num>        Advisory per-file local user CPU warning threshold in seconds (default: 10)
  --alert-threshold-s <num>  Advisory per-file local user CPU alert threshold in seconds (default: 20)
  --max-module-secs <num>    Fail closed (exit 1) when any profiled module exceeds <num> seconds of
                             local user CPU (cannot be combined with --no-cpu; omitted = advisory only)
  --no-cpu                   Skip cold Lean elaboration; run fast static/cached import checks only
  --replay                   Run bounded per-module kernel replay via acorn-gates replay-preflight
                             using Regula's finite replayMaxHeartbeats / replayMaxRecDepth and
                             IO.CancelToken (never unbounded addDeclCore 0 0)
  --replay-slow-ms <int>     Advisory slow-declaration replay warning threshold in ms (default: 1000)
  --replay-top <int>         Slowest declarations to report per module under --replay (default: 5)
  --help, -h                 Show this help message and exit

Arguments:
  FILE_OR_MODULE             Optional explicit repo-relative/absolute .lean file paths or Lean
                             module names (e.g. lean/AcornVerif/PortableActivationError.lean,
                             AcornVerif.PortableActivationError, or AcornPrimitives.SwiftTd).
                             When omitted, profiles all added/modified .lean modules relative
                             to --base plus working-tree edits.

Exit codes:
  0  Completed (advisory warnings and alerts never fail the exit code unless --max-module-secs is exceeded)
  1  Missing Git/toolchain prerequisite, build/elaboration error, --replay kernel failure, or --max-module-secs breach
  2  Invalid CLI option, invalid numeric value, incompatible options, or out-of-scope file/module argument
EOF
}

fail() {
  printf 'profile-proof-cpu: %s\n' "$1" >&2
  exit 1
}

usage_error() {
  printf 'profile-proof-cpu: %s\n' "$1" >&2
  printf 'Run ./scripts/profile-proof-cpu.sh --help for usage.\n' >&2
  exit 2
}

is_nonneg_number() {
  [[ "$1" =~ ^[0-9]+(\.[0-9]+)?$ ]]
}

is_nonneg_int() {
  [[ "$1" =~ ^[0-9]+$ ]]
}

base_ref='origin/main'
base_explicit=0
threshold_s='10'
alert_threshold_s='20'
max_module_secs=''
no_cpu=0
run_replay=0
replay_slow_ms='1000'
replay_top='5'
explicit_args=()

while (( $# > 0 )); do
  case "$1" in
    --help|-h)
      usage
      exit 0
      ;;
    --base)
      (( $# >= 2 )) || usage_error "--base requires a Git ref argument"
      base_ref="$2"
      base_explicit=1
      shift 2
      ;;
    --base=*)
      base_ref="${1#--base=}"
      [[ -n "$base_ref" ]] || usage_error "--base requires a non-empty Git ref"
      base_explicit=1
      shift
      ;;
    --threshold-s)
      (( $# >= 2 )) || usage_error "--threshold-s requires a numeric argument"
      threshold_s="$2"
      shift 2
      ;;
    --threshold-s=*)
      threshold_s="${1#--threshold-s=}"
      shift
      ;;
    --alert-threshold-s)
      (( $# >= 2 )) || usage_error "--alert-threshold-s requires a numeric argument"
      alert_threshold_s="$2"
      shift 2
      ;;
    --alert-threshold-s=*)
      alert_threshold_s="${1#--alert-threshold-s=}"
      shift
      ;;
    --max-module-secs)
      (( $# >= 2 )) || usage_error "--max-module-secs requires a positive numeric argument"
      max_module_secs="$2"
      [[ -n "$max_module_secs" ]] || usage_error "--max-module-secs requires a positive numeric argument"
      shift 2
      ;;
    --max-module-secs=*)
      max_module_secs="${1#--max-module-secs=}"
      [[ -n "$max_module_secs" ]] || usage_error "--max-module-secs requires a positive numeric argument"
      shift
      ;;
    --no-cpu)
      no_cpu=1
      shift
      ;;
    --replay)
      run_replay=1
      shift
      ;;
    --replay-slow-ms)
      (( $# >= 2 )) || usage_error "--replay-slow-ms requires a non-negative integer argument"
      replay_slow_ms="$2"
      shift 2
      ;;
    --replay-slow-ms=*)
      replay_slow_ms="${1#--replay-slow-ms=}"
      shift
      ;;
    --replay-top)
      (( $# >= 2 )) || usage_error "--replay-top requires a non-negative integer argument"
      replay_top="$2"
      shift 2
      ;;
    --replay-top=*)
      replay_top="${1#--replay-top=}"
      shift
      ;;
    --)
      shift
      while (( $# > 0 )); do
        explicit_args+=("$1")
        shift
      done
      ;;
    -*)
      usage_error "unknown option: $1"
      ;;
    *)
      explicit_args+=("$1")
      shift
      ;;
  esac
done

is_nonneg_number "$threshold_s" || usage_error "invalid --threshold-s value: $threshold_s (expected non-negative number)"
is_nonneg_number "$alert_threshold_s" || usage_error "invalid --alert-threshold-s value: $alert_threshold_s (expected non-negative number)"
is_nonneg_int "$replay_slow_ms" || usage_error "invalid --replay-slow-ms value: $replay_slow_ms (expected non-negative integer)"
is_nonneg_int "$replay_top" || usage_error "invalid --replay-top value: $replay_top (expected non-negative integer)"
if [[ -n "$max_module_secs" ]]; then
  is_nonneg_number "$max_module_secs" || usage_error "invalid --max-module-secs value: $max_module_secs (expected positive number)"
fi

for tool in git awk sort mktemp; do
  command -v "$tool" >/dev/null 2>&1 || fail "required tool not found on PATH: $tool"
done

if [[ -n "$max_module_secs" ]]; then
  max_secs_pos=$(awk -v m="$max_module_secs" 'BEGIN { print (m + 0 > 0) ? 1 : 0 }')
  if [[ "$max_secs_pos" != 1 ]]; then
    usage_error "invalid --max-module-secs value: $max_module_secs (expected positive number > 0)"
  fi
  if [[ "$no_cpu" == 1 ]]; then
    usage_error "--max-module-secs cannot be combined with --no-cpu (CPU elaboration timing is skipped)"
  fi
fi

threshold_order_ok=$(awk -v w="$threshold_s" -v a="$alert_threshold_s" 'BEGIN { print (a + 0 >= w + 0) ? 1 : 0 }')
if [[ "$threshold_order_ok" != 1 ]]; then
  usage_error "--alert-threshold-s ($alert_threshold_s) must be >= --threshold-s ($threshold_s)"
fi

caller_pwd=$(pwd -P) || fail "failed to resolve working directory"
script_dir=$(cd -- "$(dirname -- "$0")" && pwd -P) || fail "failed to resolve script directory"
repo_root=$(cd -- "$script_dir/.." && pwd -P) || fail "failed to resolve repository root"

git_top=$(git --no-optional-locks -C "$repo_root" rev-parse --show-toplevel 2>/dev/null) ||
  fail "repository root is not a Git checkout: $repo_root"
real_top=$(cd -- "$git_top" && pwd -P) || fail "failed to resolve Git toplevel"
[[ "$repo_root" == "$real_top" ]] || fail "script directory does not reside at Git repository root"

if [[ -L "$repo_root/lean" || ! -d "$repo_root/lean" ]]; then
  fail "expected real directory at $repo_root/lean"
fi

# Resolve base ref and merge-base cleanly.
base_commit=''
merge_base=''
resolved_base_label="$base_ref"
if base_commit=$(git --no-optional-locks -C "$repo_root" rev-parse --verify -q "${base_ref}^{commit}" 2>/dev/null); then
  :
elif [[ "$base_explicit" == 0 ]]; then
  if base_commit=$(git --no-optional-locks -C "$repo_root" rev-parse --verify -q "main^{commit}" 2>/dev/null); then
    resolved_base_label='main (fallback; origin/main absent)'
  elif (( ${#explicit_args[@]} == 0 )); then
    fail "could not resolve default base ref 'origin/main' or 'main' (pass --base <ref>)"
  fi
else
  fail "invalid --base ref: $base_ref"
fi

if [[ -n "$base_commit" ]]; then
  merge_base=$(git --no-optional-locks -C "$repo_root" merge-base "$base_commit" HEAD 2>/dev/null) || {
    if (( ${#explicit_args[@]} == 0 )) || [[ "$base_explicit" == 1 ]]; then
      fail "could not resolve merge-base between $base_ref and HEAD"
    fi
    merge_base=''
  }
fi

has_valid_module_rel() {
  local sub="$1" rest="$1" seg=''
  [[ "$sub" == *.lean ]] || return 1
  [[ "$sub" != "lakefile.lean" ]] || return 1
  [[ "$sub" != .lake/* && "$sub" != lake-packages/* ]] || return 1
  while [[ "$rest" == */* ]]; do
    seg="${rest%%/*}"
    rest="${rest#*/}"
    [[ -n "$seg" && "$seg" != .* ]] || return 1
  done
  [[ -n "$rest" && "$rest" != .* ]] || return 1
  return 0
}

is_lean_module_path() {
  local rel="$1" rest='' pkg='' sub=''
  case "$rel" in
    lean/*.lean)
      sub="${rel#lean/}"
      has_valid_module_rel "$sub"
      return $?
      ;;
    packages/*/*.lean)
      [[ -d "$repo_root/packages" && ! -L "$repo_root/packages" ]] || return 1
      rest="${rel#packages/}"
      pkg="${rest%%/*}"
      sub="${rest#*/}"
      [[ -n "$pkg" && "$pkg" != .* ]] || return 1
      [[ -d "$repo_root/packages/$pkg" && ! -L "$repo_root/packages/$pkg" ]] || return 1
      if [[ ( -f "$repo_root/packages/$pkg/lakefile.toml" && ! -L "$repo_root/packages/$pkg/lakefile.toml" ) || \
            ( -f "$repo_root/packages/$pkg/lakefile.lean" && ! -L "$repo_root/packages/$pkg/lakefile.lean" ) ]]; then
        has_valid_module_rel "$sub"
        return $?
      fi
      return 1
      ;;
    *)
      return 1
      ;;
  esac
}

path_to_module_name() {
  local rel="$1" rest='' stem=''
  case "$rel" in
    lean/*.lean)
      stem="${rel#lean/}"
      stem="${stem%.lean}"
      printf '%s\n' "${stem//\//.}"
      ;;
    packages/*/*.lean)
      rest="${rel#packages/}"
      stem="${rest#*/}"
      stem="${stem%.lean}"
      printf '%s\n' "${stem//\//.}"
      ;;
    *)
      return 1
      ;;
  esac
}

# Map a tracked/committed workspace Lean path to its module name using the same
# exclusions as scripts/ci-packages.sh (excluding lakefile.lean and Bootstrap.lean)
# without requiring the file to exist on disk.
ci_path_to_module_name() {
  local rel="$1" rest='' pkg='' sub='' stem=''
  case "$rel" in
    lean/lakefile.lean|lean/Bootstrap.lean)
      return 1 ;;
    lean/*.lean)
      sub="${rel#lean/}"
      has_valid_module_rel "$sub" || return 1
      stem="${sub%.lean}"
      printf '%s\n' "${stem//\//.}"
      return 0 ;;
    packages/*/*.lean)
      rest="${rel#packages/}"
      pkg="${rest%%/*}"
      sub="${rest#*/}"
      [[ -n "$pkg" && "$pkg" != .* ]] || return 1
      has_valid_module_rel "$sub" || return 1
      stem="${sub%.lean}"
      printf '%s\n' "${stem//\//.}"
      return 0 ;;
    *)
      return 1 ;;
  esac
}

path_to_pkg_root() {
  local rel="$1" rest='' pkg=''
  case "$rel" in
    lean/*)
      printf '%s\n' "$repo_root/lean" ;;
    packages/*/*)
      rest="${rel#packages/}"
      pkg="${rest%%/*}"
      printf '%s\n' "$repo_root/packages/$pkg" ;;
    *)
      return 1 ;;
  esac
}

path_to_existing_olean() {
  local rel="$1" rest='' pkg='' stem=''
  case "$rel" in
    lean/*.lean)
      stem="${rel#lean/}"
      stem="${stem%.lean}"
      printf '%s\n' "$repo_root/lean/.lake/build/lib/lean/${stem}.olean"
      ;;
    packages/*/*.lean)
      rest="${rel#packages/}"
      pkg="${rest%%/*}"
      stem="${rest#*/}"
      stem="${stem%.lean}"
      printf '%s\n' "$repo_root/packages/$pkg/.lake/build/lib/lean/${stem}.olean"
      ;;
    *)
      return 1
      ;;
  esac
}

module_to_local_source() {
  local mod="$1" rel_stem='' candidate='' pkg_path='' pkg_name=''
  [[ "$mod" =~ ^[A-Za-z0-9_]+(\.[A-Za-z0-9_]+)*$ ]] || return 1
  rel_stem="${mod//.//}"
  candidate="lean/${rel_stem}.lean"
  if is_lean_module_path "$candidate" && [[ -f "$repo_root/$candidate" && ! -L "$repo_root/$candidate" ]]; then
    printf '%s\n' "$candidate"
    return 0
  fi
  if [[ -d "$repo_root/packages" && ! -L "$repo_root/packages" ]]; then
    for pkg_path in "$repo_root"/packages/*; do
      [[ -d "$pkg_path" && ! -L "$pkg_path" ]] || continue
      pkg_name="${pkg_path##*/}"
      candidate="packages/${pkg_name}/${rel_stem}.lean"
      if is_lean_module_path "$candidate" && [[ -f "$repo_root/$candidate" && ! -L "$repo_root/$candidate" ]]; then
        printf '%s\n' "$candidate"
        return 0
      fi
    done
  fi
  return 1
}

resolve_explicit_arg() {
  local raw="$1" rel='' abs='' real_dir='' base_name='' mod_path=''
  [[ -n "$raw" ]] || usage_error "empty file/module argument"
  if [[ "$raw" == *$'\n'* || "$raw" == *$'\r'* ]]; then
    usage_error "argument contains control characters"
  fi
  if [[ "$raw" != */* && "$raw" != *.lean ]]; then
    if mod_path=$(module_to_local_source "$raw"); then
      printf '%s\n' "$mod_path"
      return 0
    fi
    usage_error "Lean module not found under lean/ or packages/* (or symlinked): $raw"
  fi

  if [[ "$raw" == /* ]]; then
    abs="$raw"
  elif [[ -f "$caller_pwd/$raw" || -L "$caller_pwd/$raw" ]]; then
    abs="$caller_pwd/$raw"
  else
    abs="$repo_root/$raw"
  fi

  if [[ -L "$abs" ]]; then
    usage_error "refusing symlinked Lean file: $raw"
  fi
  if [[ ! -f "$abs" ]]; then
    usage_error "Lean file not found: $raw"
  fi
  real_dir=$(cd -- "$(dirname -- "$abs")" && pwd -P) || usage_error "cannot resolve directory of: $raw"
  base_name=$(basename -- "$abs")
  abs="$real_dir/$base_name"
  case "$abs" in
    "$repo_root/"*)
      rel="${abs#"$repo_root/"}" ;;
    *)
      usage_error "Lean file lies outside repository: $raw" ;;
  esac
  if ! is_lean_module_path "$rel"; then
    usage_error "file is not a workspace Lean module under lean/ or packages/*: $rel"
  fi
  printf '%s\n' "$rel"
}

extract_direct_imports() {
  local file="$1"
  awk '
    {
      line = $0
      sub(/\r$/, "", line)
      sub(/--.*/, "", line)
      gsub(/^[ \t]+|[ \t]+$/, "", line)
      if (line == "" || line == "module" || line == "prelude") next
      n = split(line, tok, /[ \t]+/)
      idx = 1
      spec = ""
      if (idx <= n && tok[idx] == "public") {
        spec = spec "public "
        idx++
      }
      if (idx <= n && tok[idx] == "meta") {
        spec = spec "meta "
        idx++
      }
      if (idx <= n && tok[idx] == "import") {
        spec = spec "import "
        idx++
        if (idx <= n && tok[idx] == "all") {
          spec = spec "all "
          idx++
        }
        if (idx <= n) {
          mod = tok[idx]
          printf "%s%s\t%s\n", spec, mod, mod
          next
        }
      }
      exit
    }
  ' "$file"
}

count_loc() {
  awk 'END { print NR }' "$1"
}

scratch_dir=$(mktemp -d "${TMPDIR:-/tmp}/acorn-profile-proof-cpu.XXXXXX") ||
  fail "failed to create temporary directory"
# shellcheck disable=SC2317,SC2329
cleanup() {
  rm -rf -- "$scratch_dir"
}
trap cleanup EXIT
trap 'exit 130' INT
trap 'exit 143' TERM

# Collect touched workspace Lean modules (or explicit CLI targets).
targets_raw_file="$scratch_dir/targets_raw.txt"
: > "$targets_raw_file"

if (( ${#explicit_args[@]} == 0 )) && [[ -n "$merge_base" ]]; then
  # Committed + staged + unstaged diff vs merge-base.
  while IFS= read -r -d '' st && IFS= read -r -d '' p; do
    if [[ "$st" != "D" ]] && is_lean_module_path "$p"; then
      if [[ -f "$repo_root/$p" && ! -L "$repo_root/$p" ]]; then
        printf '%s\n' "$p" >> "$targets_raw_file"
      fi
    fi
  done < <(git --no-optional-locks -C "$repo_root" -c core.quotePath=false diff --name-status --no-renames -z "$merge_base")

  # Untracked local files (not gitignored).
  while IFS= read -r -d '' p; do
    if is_lean_module_path "$p"; then
      if [[ -f "$repo_root/$p" && ! -L "$repo_root/$p" ]]; then
        printf '%s\n' "$p" >> "$targets_raw_file"
      fi
    fi
  done < <(git --no-optional-locks -C "$repo_root" -c core.quotePath=false ls-files --others --exclude-standard -z)
fi

if (( ${#explicit_args[@]} > 0 )); then
  for arg in "${explicit_args[@]}"; do
    resolved=$(resolve_explicit_arg "$arg")
    printf '%s\n' "$resolved" >> "$targets_raw_file"
  done
fi

targets=()
while IFS= read -r line; do
  [[ -n "$line" ]] && targets+=("$line")
done < <(LC_ALL=C sort -u "$targets_raw_file")

host_platform="$(uname -s)-$(uname -m)"
mode_label='cold CPU + unused imports'
if [[ "$no_cpu" == 1 && "$run_replay" == 1 ]]; then
  mode_label='cached imports + bounded replay (--no-cpu --replay)'
elif [[ "$no_cpu" == 1 ]]; then
  mode_label='static/cached imports (--no-cpu)'
elif [[ "$run_replay" == 1 ]]; then
  mode_label='cold CPU + unused imports + bounded replay (--replay)'
fi

printf 'Acorn shift-left Lean-CPU & unused-import diagnostic (read-only)\n'
printf '  Host: %s | Mode: %s\n' "$host_platform" "$mode_label"
if [[ -n "$merge_base" ]]; then
  short_mb=$(git --no-optional-locks -C "$repo_root" rev-parse --short "$merge_base")
  printf '  Base: %s (merge-base %s)\n' "$resolved_base_label" "$short_mb"
else
  printf '  Base: %s (merge-base unavailable; explicit targets only)\n' "$resolved_base_label"
fi
if [[ -n "$max_module_secs" ]]; then
  printf '  Thresholds: >= %ss warn | >= %ss alert | > %ss fail-closed (local user CPU per file)\n' \
    "$threshold_s" "$alert_threshold_s" "$max_module_secs"
else
  printf '  Thresholds: >= %ss warn | >= %ss alert (local user CPU per file)\n' \
    "$threshold_s" "$alert_threshold_s"
fi

warnings_file="$scratch_dir/warnings.txt"
: > "$warnings_file"
total_user_s='0'
total_wall_s='0'
total_loc=0

run_ci_warm_cone_preflight() {
  local cpu_summary_str='' tot_u_fmt=''
  if [[ "$no_cpu" == 1 ]]; then
    cpu_summary_str="skipped (--no-cpu; ${#targets[@]} module(s) checked)"
  else
    tot_u_fmt=$(awk -v u="$total_user_s" 'BEGIN { printf "%.2f", u + 0 }')
    if (( ${#explicit_args[@]} > 0 )); then
      cpu_summary_str="${tot_u_fmt}s (${#targets[@]} explicit target(s) profiled)"
    else
      cpu_summary_str="${tot_u_fmt}s (${#targets[@]} module(s) profiled)"
    fi
  fi

  printf '\nCI Warm-Cone Preflight:\n'
  if [[ -z "$merge_base" ]]; then
    printf '  Status: unavailable (merge-base could not be resolved; pass --base <ref>)\n'
    printf '  Aggregate profiled local user CPU: total_user_s=%s\n' "$cpu_summary_str"
    return 0
  fi

  local ci_pkg_script="$repo_root/scripts/ci-packages.sh"
  if [[ ! -x "$ci_pkg_script" || -L "$ci_pkg_script" ]]; then
    fail "missing executable scripts/ci-packages.sh"
  fi

  local warm_single_stage_max=''
  warm_single_stage_max=$("$ci_pkg_script" warm-single-stage-max-excluded) ||
    fail "failed to read warm single-stage threshold from scripts/ci-packages.sh"
  if [[ ! "$warm_single_stage_max" =~ ^[1-9][0-9]*$ ]]; then
    fail "invalid warm single-stage threshold from scripts/ci-packages.sh: $warm_single_stage_max"
  fi

  local mb_short='' head_short='' wt_status_file="$scratch_dir/wt_status.nul"
  local wt_dirty_count=0 wt_entry='' wt_xy='' _wt_orig='' wt_scope_note='clean working tree'
  mb_short=$(git --no-optional-locks -C "$repo_root" rev-parse --short "$merge_base") ||
    fail "failed to abbreviate merge-base commit: $merge_base"
  head_short=$(git --no-optional-locks -C "$repo_root" rev-parse --short HEAD) ||
    fail "failed to resolve HEAD commit"

  git --no-optional-locks -C "$repo_root" -c core.quotePath=false status --porcelain=v1 --untracked-files=normal -z \
    > "$wt_status_file" || fail "failed to inspect working-tree status"
  while IFS= read -r -d '' wt_entry; do
    [[ -n "$wt_entry" ]] || continue
    wt_dirty_count=$((wt_dirty_count + 1))
    wt_xy="${wt_entry:0:2}"
    case "$wt_xy" in
      R*|C*)
        IFS= read -r -d '' _wt_orig || true ;;
    esac
  done < "$wt_status_file"
  if (( wt_dirty_count > 0 )); then
    wt_scope_note="${wt_dirty_count} uncommitted/untracked working-tree path(s) excluded"
  fi
  printf '  Scope: committed %s..%s via ./scripts/ci-packages.sh (%s)\n' \
    "$mb_short" "$head_short" "$wt_scope_note"

  local dirty_out="$scratch_dir/dirty_cone.out"
  local dirty_err="$scratch_dir/dirty_cone.err"
  local dirty_rc=0
  "$ci_pkg_script" compute-dirty-cone "$merge_base" > "$dirty_out" 2> "$dirty_err" || dirty_rc=$?
  if [[ "$dirty_rc" != 0 ]]; then
    [[ -s "$dirty_err" ]] && cat "$dirty_err" >&2
    fail "scripts/ci-packages.sh compute-dirty-cone failed (exit $dirty_rc)"
  fi
  if [[ ! -s "$dirty_out" ]]; then
    fail "scripts/ci-packages.sh compute-dirty-cone produced empty output"
  fi

  local dirty_first_line='' trigger_reason=''
  IFS= read -r dirty_first_line < "$dirty_out" || true
  if [[ "$dirty_first_line" == 'DIRTY=ALL' ]]; then
    trigger_reason=$(awk '
      /DIRTY=ALL/ {
        sub(/^ci-packages:[[:space:]]*/, "")
        sub(/^DIRTY=ALL[[:space:]]*/, "")
        print
        exit
      }
    ' "$dirty_err")
    if [[ -z "$trigger_reason" && -s "$dirty_err" ]]; then
      trigger_reason=$(awk 'NR == 1 { sub(/^ci-packages:[[:space:]]*/, ""); print }' "$dirty_err")
    fi
    printf '  Status: DIRTY=ALL (cold two-stage build; skips acorn-main-base restore)\n'
    if [[ -n "$trigger_reason" ]]; then
      printf '  Reason: %s\n' "$trigger_reason"
    fi
    printf '  Invalidated pre-existing downstream modules: ALL (full cold rebuild)\n'
    printf '  Aggregate profiled local user CPU: total_user_s=%s\n' "$cpu_summary_str"
    if [[ -n "$trigger_reason" ]]; then
      printf '  - [CI-CONE-WARN] DIRTY=ALL (%s): hosted CI will skip acorn-main-base restore and run a cold two-stage build (build-executing + full verify.sh; 900s cold compute ceiling). Isolate build/script/manifest edits from large proof additions when possible.\n' \
        "$trigger_reason" >> "$warnings_file"
    else
      printf '  - [CI-CONE-WARN] DIRTY=ALL: hosted CI will skip acorn-main-base restore and run a cold two-stage build (build-executing + full verify.sh; 900s cold compute ceiling). Isolate build/script/manifest edits from large proof additions when possible.\n' \
        >> "$warnings_file"
    fi
  else
    local dirty_mods="$scratch_dir/dirty_mods.txt"
    local prov_mods="$scratch_dir/prov_mods.txt"
    local prov_err="$scratch_dir/prov_mods.err"
    local prov_rc=0
    local dirty_is_none=0
    if [[ "$dirty_first_line" == 'DIRTY=NONE' ]]; then
      local dirty_lines=0
      dirty_lines=$(awk 'END { print NR }' "$dirty_out")
      if (( dirty_lines != 1 )); then
        fail "unexpected multi-line DIRTY=NONE output from scripts/ci-packages.sh compute-dirty-cone"
      fi
      dirty_is_none=1
      : > "$dirty_mods"
    else
      awk '
        NF > 0 {
          if ($0 == "DIRTY=ALL" || $0 == "DIRTY=NONE") exit 2
          print $0
        }
      ' "$dirty_out" | LC_ALL=C sort -u > "$dirty_mods" ||
        fail "unexpected sentinel mixed into dirty-cone module list from scripts/ci-packages.sh"
      [[ -s "$dirty_mods" ]] ||
        fail "unexpected empty dirty-cone module list from scripts/ci-packages.sh"
    fi

    "$ci_pkg_script" compute-provenance-exclusions > "$prov_mods" 2> "$prov_err" || prov_rc=$?
    if [[ "$prov_rc" != 0 || ! -s "$prov_mods" ]]; then
      local prov_reason=''
      if [[ -s "$prov_err" ]]; then
        prov_reason=$(awk 'NR == 1 { sub(/^ci-packages:[[:space:]]*/, ""); print }' "$prov_err")
      fi
      printf '  Status: DIRTY=ALL (cold fallback; provenance exclusion closure failed)\n'
      if [[ -n "$prov_reason" ]]; then
        printf '  Reason: %s\n' "$prov_reason"
      fi
      printf '  Invalidated pre-existing downstream modules: ALL (full cold rebuild)\n'
      printf '  Aggregate profiled local user CPU: total_user_s=%s\n' "$cpu_summary_str"
      printf '  - [CI-CONE-WARN] Provenance exclusion closure failed (%s); hosted CI restore-main-base would fall back to a cold two-stage build.\n' \
        "${prov_reason:-exit $prov_rc}" >> "$warnings_file"
    else
      local exclude_mods="$scratch_dir/exclude_mods.txt"
      local committed_diff_nul="$scratch_dir/committed_diff.nul"
      local committed_touched="$scratch_dir/committed_touched.txt"
      local base_tree_nul="$scratch_dir/base_tree.nul"
      local base_mods="$scratch_dir/base_mods.txt"
      local invalidated_mods="$scratch_dir/invalidated_downstream.txt"
      local diff_p='' diff_m=''

      {
        cat "$dirty_mods"
        cat "$prov_mods"
      } | awk 'NF > 0' | LC_ALL=C sort -u > "$exclude_mods"

      : > "$committed_touched"
      : > "$base_mods"
      : > "$invalidated_mods"

      if [[ "$dirty_is_none" == 0 ]]; then
        git --no-optional-locks -C "$repo_root" -c core.quotePath=false diff --name-only --no-renames -z "${merge_base}..HEAD" \
          > "$committed_diff_nul" || fail "failed to compute committed diff for ${merge_base}..HEAD"
        while IFS= read -r -d '' diff_p; do
          if diff_m=$(ci_path_to_module_name "$diff_p"); then
            printf '%s\n' "$diff_m" >> "$committed_touched"
          fi
        done < "$committed_diff_nul"
        LC_ALL=C sort -u -o "$committed_touched" "$committed_touched"

        git --no-optional-locks -C "$repo_root" -c core.quotePath=false ls-tree -r --name-only -z "$merge_base" -- lean packages \
          > "$base_tree_nul" || fail "failed to enumerate base-commit Lean modules at $merge_base"
        while IFS= read -r -d '' diff_p; do
          if diff_m=$(ci_path_to_module_name "$diff_p"); then
            printf '%s\n' "$diff_m" >> "$base_mods"
          fi
        done < "$base_tree_nul"
        LC_ALL=C sort -u -o "$base_mods" "$base_mods"

        awk '
          FILENAME == ARGV[1] { touched[$0] = 1; next }
          FILENAME == ARGV[2] { in_base[$0] = 1; next }
          !($0 in touched) && ($0 in in_base) { print $0 }
        ' "$committed_touched" "$base_mods" "$dirty_mods" > "$invalidated_mods"
      fi

      local dirty_count=0 prov_count=0 excluded_count=0 prov_extra_count=0
      local touched_in_cone=0 invalidated_count=0 staged_in_cone=0
      dirty_count=$(awk 'END { print NR }' "$dirty_mods")
      prov_count=$(awk 'END { print NR }' "$prov_mods")
      excluded_count=$(awk 'END { print NR }' "$exclude_mods")
      prov_extra_count=$((excluded_count - dirty_count))
      invalidated_count=$(awk 'END { print NR }' "$invalidated_mods")
      if [[ "$dirty_is_none" == 0 ]]; then
        touched_in_cone=$(awk '
          FILENAME == ARGV[1] { touched[$0] = 1; next }
          ($0 in touched) { c++ }
          END { print c + 0 }
        ' "$committed_touched" "$dirty_mods")
        staged_in_cone=$((dirty_count - touched_in_cone - invalidated_count))
      fi

      local globs_notes=''
      globs_notes=$(awk '
        /globs-only/ {
          sub(/^ci-packages:[[:space:]]*/, "")
          printf "%s%s", (n++ ? "; " : ""), $0
        }
      ' "$dirty_err")

      local dirty_none_tag=''
      if [[ "$dirty_is_none" == 1 ]]; then
        dirty_none_tag='; DIRTY=NONE'
      fi
      if (( excluded_count > warm_single_stage_max )); then
        printf '  Status: TWO-STAGE CLIFF | excluded_modules=%s (> %s single-stage threshold%s)\n' \
          "$excluded_count" "$warm_single_stage_max" "$dirty_none_tag"
      else
        printf '  Status: warm single-stage | excluded_modules=%s (<= %s single-stage threshold%s)\n' \
          "$excluded_count" "$warm_single_stage_max" "$dirty_none_tag"
      fi

      local staged_suffix=''
      if (( staged_in_cone > 0 )); then
        staged_suffix=", ${staged_in_cone} uncommitted staged"
      fi
      printf '  Breakdown: dirty_cone=%s (%s committed touched, %s invalidated pre-existing downstream%s) | NativeApp.Build provenance=%s (+%s outside dirty cone)\n' \
        "$dirty_count" "$touched_in_cone" "$invalidated_count" "$staged_suffix" "$prov_count" "$prov_extra_count"

      if [[ -n "$globs_notes" ]]; then
        printf '  Manifest note: %s\n' "$globs_notes"
      fi

      if (( invalidated_count > 0 && excluded_count > warm_single_stage_max )); then
        local inv_sample=''
        inv_sample=$(awk '
          NR <= 8 {
            printf "%s%s", (NR == 1 ? "" : ", "), $0
            shown++
          }
          END {
            if (NR > shown) printf " (+%d more)", NR - shown
            printf "\n"
          }
        ' "$invalidated_mods")
        printf '  Invalidated downstream (sample): %s\n' "$inv_sample"
      fi

      printf '  Aggregate profiled local user CPU: total_user_s=%s\n' "$cpu_summary_str"

      if (( excluded_count > warm_single_stage_max )); then
        printf '  - [CI-CONE-WARN] excluded_modules=%s exceeds .github/workflows/verify.yml single-stage threshold (<= %s via scripts/ci-packages.sh), flipping hosted CI Phase 1 to two-stage (build-executing + full verify.sh; 540s warm two-stage compute ceiling vs 360s single-stage) and invalidating %s pre-existing downstream module(s). Consider splitting lower-layer packages/ or shared edits from new AcornVerif/ modules into a 2-PR stack before gating.\n' \
          "$excluded_count" "$warm_single_stage_max" "$invalidated_count" >> "$warnings_file"
      fi
    fi
  fi

  if (( wt_dirty_count > 0 )); then
    printf '  - [CI-CONE-UNCOMMITTED] Working tree has %s uncommitted/untracked path(s) not reflected in committed %s..%s dirty-cone classification; commit changes and re-run ./scripts/profile-proof-cpu.sh for exact hosted CI parity.\n' \
      "$wt_dirty_count" "$mb_short" "$head_short" >> "$warnings_file"
  fi
}

if (( ${#targets[@]} == 0 )); then
  printf '\nNo added or modified .lean modules found under lean/ or packages/* relative to %s.\n' "$resolved_base_label"
  run_ci_warm_cone_preflight
  if [[ -s "$warnings_file" ]]; then
    printf '\nAdvisory warnings/alerts (exit 0; non-gating):\n'
    cat "$warnings_file"
  else
    printf '\nNo advisory warnings or alerts.\n'
  fi
  exit 0
fi

# Static per-module metadata: LOC, direct imports, duplicate import check, local deps.
dup_imports_dir="$scratch_dir/dups"
imports_dir="$scratch_dir/imports"
unused_dir="$scratch_dir/unused"
mkdir -p "$dup_imports_dir" "$imports_dir" "$unused_dir" "$scratch_dir/out"

target_mods=()
target_locs=()
target_pkgs=()
local_deps_raw="$scratch_dir/local_deps_raw.txt"
: > "$local_deps_raw"

for idx in "${!targets[@]}"; do
  rel="${targets[$idx]}"
  mod=$(path_to_module_name "$rel") || fail "failed to map path to module name: $rel"
  pkg_root=$(path_to_pkg_root "$rel") || fail "failed to resolve package root: $rel"
  loc=$(count_loc "$repo_root/$rel")
  target_mods+=("$mod")
  target_locs+=("$loc")
  target_pkgs+=("$pkg_root")

  imp_file="$imports_dir/${idx}.txt"
  extract_direct_imports "$repo_root/$rel" > "$imp_file"

  # Detect duplicate direct imports keyed by normalized modifier+module tuple.
  awk -F '\t' '
    {
      count[$1]++
      if (count[$1] == 2) print $1
    }
  ' "$imp_file" > "$dup_imports_dir/${idx}.txt"

  if [[ "$rel" == "lean/NativeApp/Build.lean" ]]; then
    printf 'nativeProvenance\n' >> "$local_deps_raw"
  fi

  while IFS=$'\t' read -r _imp_spec dep_mod; do
    [[ -n "$dep_mod" ]] || continue
    if dep_src=$(module_to_local_source "$dep_mod"); then
      if git --no-optional-locks -C "$repo_root" ls-files --error-unmatch -- "$dep_src" >/dev/null 2>&1; then
        printf '+%s\n' "$dep_mod" >> "$local_deps_raw"
      fi
    fi
  done < "$imp_file"
done

# Helper to load the pinned offline Lake environment once without mutating sources.
# Returns 1 (without exiting) on failure; pass 1 as $1 to suppress stderr in --no-cpu fallback.
lean_env_loaded=0
load_lake_env() {
  local quiet="${1:-0}" env_file="$scratch_dir/lake.env" v_name='' v_val=''
  if [[ "$lean_env_loaded" == 1 ]]; then
    return 0
  fi
  if [[ ! -x "$repo_root/scripts/lean.sh" || -L "$repo_root/scripts/lean.sh" ]]; then
    if [[ "$quiet" == 0 ]]; then
      printf 'profile-proof-cpu: missing executable scripts/lean.sh\n' >&2
    fi
    return 1
  fi
  # Extract only the 6 named Lake variables NUL-delimited so unrelated multiline
  # environment variables cannot spoof or corrupt PATH/LEAN_PATH.
  cat > "$scratch_dir/dump_env.sh" <<'DUMPENV'
[ -n "${LEAN_PATH+x}" ] && printf 'LEAN_PATH\0%s\0' "$LEAN_PATH"
[ -n "${LEAN_SRC_PATH+x}" ] && printf 'LEAN_SRC_PATH\0%s\0' "$LEAN_SRC_PATH"
[ -n "${LEAN_SYSROOT+x}" ] && printf 'LEAN_SYSROOT\0%s\0' "$LEAN_SYSROOT"
[ -n "${PATH+x}" ] && printf 'PATH\0%s\0' "$PATH"
[ -n "${DYLD_LIBRARY_PATH+x}" ] && printf 'DYLD_LIBRARY_PATH\0%s\0' "$DYLD_LIBRARY_PATH"
[ -n "${LD_LIBRARY_PATH+x}" ] && printf 'LD_LIBRARY_PATH\0%s\0' "$LD_LIBRARY_PATH"
exit 0
DUMPENV
  if ! "$repo_root/scripts/lean.sh" env /bin/sh "$scratch_dir/dump_env.sh" \
      > "$env_file" 2>"$scratch_dir/lake_env.err"; then
    if [[ "$quiet" == 0 ]]; then
      [[ -s "$scratch_dir/lake_env.err" ]] && cat "$scratch_dir/lake_env.err" >&2
      printf 'profile-proof-cpu: pinned Lean/Lake toolchain is unavailable or unprovisioned (run ./scripts/gate.sh provision)\n' >&2
    fi
    return 1
  fi
  while IFS= read -r -d '' v_name && IFS= read -r -d '' v_val; do
    case "$v_name" in
      LEAN_PATH|LEAN_SRC_PATH|LEAN_SYSROOT|PATH|DYLD_LIBRARY_PATH|LD_LIBRARY_PATH)
        export "${v_name}=${v_val}" ;;
    esac
  done < "$env_file"
  if ! command -v lean >/dev/null 2>&1; then
    if [[ "$quiet" == 0 ]]; then
      printf 'profile-proof-cpu: lean binary not found in Lake environment\n' >&2
    fi
    return 1
  fi
  lean_env_loaded=1
  return 0
}

lean_opts=()
set_lean_opts_for_path() {
  case "$1" in
    packages/acorn-contracts-exec/*)
      lean_opts=(
        -j2
        -DautoImplicit=false
        -DrelaxedAutoImplicit=false
        -DwarningAsError=true
      )
      ;;
    packages/acorn-agent-v2/*|packages/acorn-primitives/*|packages/acorn-worlds/*)
      lean_opts=(
        -j2
        -DautoImplicit=false
        -DrelaxedAutoImplicit=false
        -DwarningAsError=true
        -Dlinter.unusedVariables=true
        -Dlinter.unnecessarySimpa=true
        -Dlinter.deprecated=true
      )
      ;;
    *)
      lean_opts=(
        -j2
        -DautoImplicit=false
        -DrelaxedAutoImplicit=false
        -DwarningAsError=true
        -Dlinter.unusedVariables=true
        -Dlinter.unnecessarySimpa=true
        -Dlinter.deprecated=true
        -Dweak.linter.mathlibStandardSet=true
        -Dweak.linter.style.header=false
        -Dweak.linter.style.longFile=0
      )
      ;;
  esac
}

# Lean-native unused and duplicate direct import inspection delegates directly to the
# compiled `acorn-gates unused-imports --inspect` gate (single source of truth with
# `lean/AcornTools/UnusedImports.lean` and `scripts/verify.sh`).
acorn_gates_bin="$repo_root/lean/.lake/build/bin/acorn-gates"

write_measure_helper() {
  cat > "$scratch_dir/measure.sh" <<'MEASURE'
#!/bin/bash
set -euo pipefail
LC_ALL=C
export LC_ALL
timing_out="$1"
stdout_out="$2"
stderr_out="$3"
shift 3
TIMEFORMAT='%R %U %S'
rc=0
timing=$( { time "$@" 1>"$stdout_out" 2>"$stderr_out"; } 2>&1 ) || rc=$?
printf '%s\n' "$timing" > "$timing_out"
exit "$rc"
MEASURE
}

target_user_s=()
target_wall_s=()
target_import_mode=()
target_olean_paths=()
inspect_args=()
inspect_indices=()

if [[ "$no_cpu" == 0 ]]; then
  load_lake_env 0 || exit 1
  lean_ver=$(lean --version | head -n 1)
  printf '\nToolchain: %s\n' "$lean_ver"

  # Ensure tracked local dependency .oleans and acorn-gates exist and are current without modifying tracked files.
  local_deps=()
  while IFS= read -r line; do
    [[ -n "$line" ]] && local_deps+=("$line")
  done < <(LC_ALL=C sort -u "$local_deps_raw")
  local_deps+=("acorn-gates")

  if (( ${#local_deps[@]} > 0 )); then
    nb_rc=0
    "$repo_root/scripts/lean.sh" build --no-build "${local_deps[@]}" >/dev/null 2>&1 || nb_rc=$?
    if [[ "$nb_rc" == 3 ]]; then
      printf '  Preparing %s prerequisite local target(s) via ./scripts/lean.sh build...\n' "${#local_deps[@]}" >&2
      if ! "$repo_root/scripts/lean.sh" build "${local_deps[@]}" >&2; then
        fail "failed to build prerequisite local dependencies or acorn-gates for profiled Lean modules"
      fi
    elif [[ "$nb_rc" != 0 ]]; then
      fail "failed to check prerequisite local dependencies via ./scripts/lean.sh build --no-build (exit $nb_rc)"
    fi
  fi
  if [[ ! -x "$acorn_gates_bin" || -L "$acorn_gates_bin" ]]; then
    fail "missing executable compiled gate binary: $acorn_gates_bin"
  fi

  write_measure_helper

  # Elaborate each target module cold into scratch_dir/out without touching .lake/build.
  for idx in "${!targets[@]}"; do
    rel="${targets[$idx]}"
    mod="${target_mods[$idx]}"
    pkg_root="${target_pkgs[$idx]}"
    out_olean="$scratch_dir/out/${idx}.olean"
    rm -f -- "${out_olean}" "${out_olean}.private" "${out_olean}.server" \
      "${out_olean%.olean}.ir" "${out_olean%.olean}.ir.sig"

    timing_file="$scratch_dir/timing_${idx}.txt"
    lean_out="$scratch_dir/lean_${idx}.out"
    lean_err="$scratch_dir/lean_${idx}.err"

    set_lean_opts_for_path "$rel"
    elab_rc=0
    /bin/bash "$scratch_dir/measure.sh" "$timing_file" "$lean_out" "$lean_err" \
      lean "${lean_opts[@]}" \
      -R "$pkg_root" \
      -o "$out_olean" \
      "$repo_root/$rel" || elab_rc=$?

    if [[ "$elab_rc" != 0 ]]; then
      printf '\nprofile-proof-cpu: Lean elaboration failed for %s (exit %s):\n' "$rel" "$elab_rc" >&2
      [[ -s "$lean_out" ]] && cat "$lean_out" >&2
      [[ -s "$lean_err" ]] && cat "$lean_err" >&2
      exit 1
    fi

    read -r real_s user_s _sys_s < "$timing_file" || fail "failed to parse timing output for $rel"
    if ! is_nonneg_number "$real_s" || ! is_nonneg_number "$user_s"; then
      fail "malformed timing output for $rel (real='${real_s:-}', user='${user_s:-}')"
    fi
    target_wall_s+=("$real_s")
    target_user_s+=("$user_s")
    target_import_mode+=("olean")
    target_olean_paths+=("$out_olean")
    inspect_args+=(--module "$mod" --olean "$out_olean" --source "$repo_root/$rel")
    inspect_indices+=("$idx")
  done
else
  # --no-cpu mode: skip cold elaboration; inspect existing up-to-date .oleans when available.
  for idx in "${!targets[@]}"; do
    rel="${targets[$idx]}"
    mod="${target_mods[$idx]}"
    target_wall_s+=("-")
    target_user_s+=("-")
    existing_olean=$(path_to_existing_olean "$rel") || existing_olean=''
    if [[ -n "$existing_olean" && -f "$existing_olean" && ! -L "$existing_olean" && ! "$repo_root/$rel" -nt "$existing_olean" ]]; then
      target_import_mode+=("cached")
      target_olean_paths+=("$existing_olean")
      inspect_args+=(--module "$mod" --source "$repo_root/$rel")
      inspect_indices+=("$idx")
    else
      target_import_mode+=("static")
      target_olean_paths+=("")
    fi
  done
fi

# Run compiled acorn-gates unused-imports inspection for every module with a fresh or current .olean.
inspect_out="$scratch_dir/unused_all.txt"
: > "$inspect_out"
used_compiled_inspector=0
if (( ${#inspect_args[@]} > 0 )); then
  if [[ "$no_cpu" == 1 ]]; then
    # In --no-cpu mode, try compiled acorn-gates + Lake env; degrade gracefully to static-only if absent or stale.
    if [[ -x "$acorn_gates_bin" && ! -L "$acorn_gates_bin" ]] && load_lake_env 1; then
      if "$acorn_gates_bin" unused-imports --inspect "${inspect_args[@]}" > "$inspect_out" 2>"$scratch_dir/inspect.err"; then
        used_compiled_inspector=1
      else
        # Cached .olean may be stale relative to an updated transitive dependency; fall back cleanly.
        : > "$inspect_out"
        for idx in "${!targets[@]}"; do
          if [[ "${target_import_mode[$idx]}" == "cached" ]]; then
            target_import_mode[idx]="static"
          fi
        done
      fi
    else
      for idx in "${!targets[@]}"; do
        if [[ "${target_import_mode[$idx]}" == "cached" ]]; then
          target_import_mode[idx]="static"
        fi
      done
    fi
  else
    if ! "$acorn_gates_bin" unused-imports --inspect "${inspect_args[@]}" > "$inspect_out" 2>"$scratch_dir/inspect.err"; then
      cat "$scratch_dir/inspect.err" >&2
      fail "compiled acorn-gates unused-imports inspection failed"
    fi
    used_compiled_inspector=1
  fi
fi

# Partition unused-import and (when compiled inspector ran) subsumed-duplicate findings per target index.
for idx in "${!targets[@]}"; do
  mod="${target_mods[$idx]}"
  awk -F '\t' -v target="$mod" '$1 == "UNUSED" && $2 == target { print $3 }' "$inspect_out" \
    | LC_ALL=C sort -u > "$unused_dir/${idx}.txt"
done
if [[ "$used_compiled_inspector" == 1 ]]; then
  for idx in "${inspect_indices[@]}"; do
    mod="${target_mods[$idx]}"
    awk -F '\t' -v target="$mod" '$1 == "DUP" && $2 == target { print $3 }' "$inspect_out" \
      | LC_ALL=C sort -u > "$dup_imports_dir/${idx}.txt"
  done
fi

# Optional bounded per-module kernel replay preflight via compiled acorn-gates replay-preflight
# (reusing Regula's finite replayMaxHeartbeats / replayMaxRecDepth limits and IO.CancelToken).
replay_dir="$scratch_dir/replay"
replay_failures_file="$scratch_dir/replay_failures.txt"
: > "$replay_failures_file"
target_replay_status=()
target_replay_wall_ms=()
target_replay_decls=()
target_replay_skipped=()
target_replay_max_ms=()
target_replay_max_decl=()
replay_failed=0
total_replay_ms=0
total_replay_decls=0

if [[ "$run_replay" == 1 ]]; then
  mkdir -p "$replay_dir"
  if [[ "$no_cpu" == 1 ]]; then
    load_lake_env 0 || exit 1
    if [[ ! -x "$acorn_gates_bin" || -L "$acorn_gates_bin" ]]; then
      fail "missing executable compiled gate binary for --no-cpu --replay: $acorn_gates_bin (omit --no-cpu or run ./scripts/lean.sh build acorn-gates)"
    fi
    for idx in "${!targets[@]}"; do
      rel="${targets[$idx]}"
      if [[ -z "${target_olean_paths[$idx]}" ]]; then
        fail "--no-cpu --replay requires an up-to-date .olean for $rel (omit --no-cpu or build the module first)"
      fi
    done
  fi

  for idx in "${!targets[@]}"; do
    rel="${targets[$idx]}"
    mod="${target_mods[$idx]}"
    replay_out="$replay_dir/${idx}.out"
    replay_err="$replay_dir/${idx}.err"
    replay_decls_file="$replay_dir/${idx}.decls"
    : > "$replay_decls_file"

    replay_cmd=(replay-preflight --top "$replay_top" --slow-ms "$replay_slow_ms")
    if [[ "$no_cpu" == 0 ]]; then
      for other_idx in "${!targets[@]}"; do
        if [[ "$other_idx" != "$idx" && -n "${target_olean_paths[$other_idx]}" ]]; then
          replay_cmd+=(--art "${target_mods[$other_idx]}" "${target_olean_paths[$other_idx]}")
        fi
      done
      replay_cmd+=(--module "$mod" --olean "${target_olean_paths[$idx]}")
    else
      replay_cmd+=(--module "$mod")
    fi

    replay_rc=0
    "$acorn_gates_bin" "${replay_cmd[@]}" > "$replay_out" 2> "$replay_err" || replay_rc=$?

    r_status=''
    r_wall_ms=''
    r_decls=''
    r_skipped=''
    r_max_ms=''
    r_max_decl=''
    r_fail_kind=''
    r_fail_decl=''
    r_fail_detail=''

    while IFS=$'\t' read -r rec_kind f1 f2 f3 f4 f5 f6 f7; do
      case "$rec_kind" in
        MODULE)
          if [[ "$f1" == "$mod" ]]; then
            r_status="$f2"
            r_wall_ms="$f3"
            r_decls="$f4"
            r_skipped="$f5"
            r_max_ms="$f6"
            r_max_decl="$f7"
          fi
          ;;
        DECL)
          if [[ "$f1" == "$mod" ]]; then
            printf '%s\t%s\n' "$f2" "$f3" >> "$replay_decls_file"
          fi
          ;;
        FAIL)
          if [[ "$f1" == "$mod" ]]; then
            r_fail_kind="$f2"
            r_fail_decl="$f3"
            r_fail_detail="$f4"
          fi
          ;;
      esac
    done < "$replay_out"

    if [[ -z "$r_status" ]]; then
      [[ -s "$replay_err" ]] && cat "$replay_err" >&2
      fail "acorn-gates replay-preflight failed to produce a verdict for $rel (exit $replay_rc)"
    fi

    target_replay_status+=("$r_status")
    target_replay_wall_ms+=("$r_wall_ms")
    target_replay_decls+=("$r_decls")
    target_replay_skipped+=("$r_skipped")
    target_replay_max_ms+=("$r_max_ms")
    target_replay_max_decl+=("$r_max_decl")
    total_replay_ms=$((total_replay_ms + r_wall_ms))
    total_replay_decls=$((total_replay_decls + r_decls))

    if [[ "$r_status" != "OK" || "$replay_rc" != 0 ]]; then
      replay_failed=1
      fail_tag='REPLAY-FAIL'
      case "$r_fail_kind" in
        deterministicTimeout) fail_tag='REPLAY-TIMEOUT' ;;
        deepRecursion) fail_tag='REPLAY-RECURSION' ;;
        excessiveMemory) fail_tag='REPLAY-OOM' ;;
      esac
      printf '  - [%s] %s: declaration %s failed bounded kernel replay (%s): %s\n' \
        "$fail_tag" "$rel" "${r_fail_decl:-<module>}" "${r_fail_kind:-exit-$replay_rc}" \
        "${r_fail_detail:-unknown failure}" >> "$replay_failures_file"
    fi
  done
fi

# Assemble rows, compute warnings/alerts, and sort descending by user CPU (or LOC under --no-cpu).
rows_file="$scratch_dir/rows.tsv"
budget_failures_file="$scratch_dir/budget_failures.txt"
: > "$rows_file"
: > "$budget_failures_file"
budget_failed=0

max_mod_len=6
static_only_count=0

for idx in "${!targets[@]}"; do
  rel="${targets[$idx]}"
  user_s="${target_user_s[$idx]}"
  wall_s="${target_wall_s[$idx]}"
  loc="${target_locs[$idx]}"
  imp_mode="${target_import_mode[$idx]}"

  (( ${#rel} > max_mod_len )) && max_mod_len=${#rel}
  total_loc=$((total_loc + loc))

  unused_cnt=$(awk 'END { print NR }' "$unused_dir/${idx}.txt")
  dup_cnt=$(awk 'END { print NR }' "$dup_imports_dir/${idx}.txt")

  flags=()
  has_alert=0
  has_fail=0
  if [[ "$no_cpu" == 0 ]]; then
    total_user_s=$(awk -v a="$total_user_s" -v b="$user_s" 'BEGIN { printf "%.3f", a + b }')
    total_wall_s=$(awk -v a="$total_wall_s" -v b="$wall_s" 'BEGIN { printf "%.3f", a + b }')
    budget_breached=0
    if [[ -n "$max_module_secs" ]]; then
      budget_breached=$(awk -v u="$user_s" -v m="$max_module_secs" 'BEGIN { print (u + 0 > m + 0) ? 1 : 0 }')
    fi
    cpu_tier=$(awk -v u="$user_s" -v w="$threshold_s" -v a="$alert_threshold_s" '
      BEGIN {
        if (u + 0 >= a + 0) print "alert"
        else if (u + 0 >= w + 0) print "warn"
        else print "ok"
      }
    ')
    if [[ "$budget_breached" == 1 ]]; then
      has_fail=1
      budget_failed=1
      flags+=("cpu-budget")
      printf '  - [CPU-BUDGET-FAIL] %s: observed %.2fs local user CPU (wall %.2fs) exceeds --max-module-secs %ss. Profile tactics (set_option profiler true) and split or simplify heavy proof steps.\n' \
        "$rel" "$user_s" "$wall_s" "$max_module_secs" >> "$budget_failures_file"
    elif [[ "$cpu_tier" == "alert" ]]; then
      has_alert=1
      flags+=("cpu")
      printf '  - [CPU-ALERT] %s: observed %.2fs local user CPU (>= %ss alert threshold). Profile tactics (set_option profiler true) and split or simplify heavy proof steps.\n' \
        "$rel" "$user_s" "$alert_threshold_s" >> "$warnings_file"
    elif [[ "$cpu_tier" == "warn" ]]; then
      flags+=("cpu")
      printf '  - [CPU-WARN] %s: observed %.2fs local user CPU (>= %ss warn threshold). Profile tactics (set_option profiler true) and trim heavy norm_num/linarith/simp calls.\n' \
        "$rel" "$user_s" "$threshold_s" >> "$warnings_file"
    fi
  fi

  if (( unused_cnt > 0 )); then
    flags+=("unused-import")
    unused_list=$(awk 'BEGIN { first = 1 } { printf "%s%s", (first ? "" : ", "), $0; first = 0 }' "$unused_dir/${idx}.txt")
    printf '  - [IMPORT] %s: %s unused direct import(s): %s\n' "$rel" "$unused_cnt" "$unused_list" >> "$warnings_file"
  fi

  if (( dup_cnt > 0 )); then
    flags+=("dup-import")
    dup_list=$(awk 'BEGIN { first = 1 } { printf "%s%s", (first ? "" : ", "), $0; first = 0 }' "$dup_imports_dir/${idx}.txt")
    printf '  - [IMPORT] %s: duplicate direct import(s): %s\n' "$rel" "$dup_list" >> "$warnings_file"
  fi

  if [[ "$run_replay" == 1 ]]; then
    r_st="${target_replay_status[$idx]}"
    r_max_ms="${target_replay_max_ms[$idx]}"
    if [[ "$r_st" != "OK" ]]; then
      has_fail=1
      flags+=("replay-fail")
    elif (( replay_slow_ms > 0 && r_max_ms >= replay_slow_ms )); then
      flags+=("replay-slow")
      slow_decls_summary=$(awk -F '\t' -v thr="$replay_slow_ms" '
        ($2 + 0) >= (thr + 0) {
          printf "%s%s (%sms)", (n++ ? ", " : ""), $1, $2
        }
      ' "$replay_dir/${idx}.decls")
      printf '  - [REPLAY-SLOW] %s: declaration replay >= %sms threshold: %s\n' \
        "$rel" "$replay_slow_ms" "$slow_decls_summary" >> "$warnings_file"
    fi
  fi

  imp_display="$unused_cnt"
  if [[ "$imp_mode" == "static" ]]; then
    imp_display="static"
    static_only_count=$((static_only_count + 1))
  fi

  status='OK'
  if (( ${#flags[@]} > 0 )); then
    joined_flags=''
    for fl in "${flags[@]}"; do
      if [[ -z "$joined_flags" ]]; then
        joined_flags="$fl"
      else
        joined_flags="${joined_flags},${fl}"
      fi
    done
    if [[ "$has_fail" == 1 ]]; then
      status="FAIL(${joined_flags})"
    elif [[ "$has_alert" == 1 ]]; then
      status="ALERT(${joined_flags})"
    else
      status="WARN(${joined_flags})"
    fi
  fi

  sort_key="$loc"
  user_fmt='-'
  wall_fmt='-'
  if [[ "$no_cpu" == 0 ]]; then
    sort_key="$user_s"
    user_fmt=$(awk -v u="$user_s" 'BEGIN { printf "%.2f", u }')
    wall_fmt=$(awk -v w="$wall_s" 'BEGIN { printf "%.2f", w }')
  fi

  printf '%s\t%s\t%s\t%s\t%s\t%s\t%s\n' \
    "$sort_key" "$rel" "$user_fmt" "$wall_fmt" "$loc" "$imp_display" "$status" >> "$rows_file"
done

printf '\n'
printf "%-${max_mod_len}s  %8s  %8s  %6s  %7s  %s\n" \
  "MODULE" "USER_S" "WALL_S" "LOC" "UNUSED" "STATUS"
sep_len=$((max_mod_len + 50))
printf '%*s\n' "$sep_len" '' | tr ' ' '-'

while IFS=$'\t' read -r _key rel user_fmt wall_fmt loc imp_display status; do
  printf "%-${max_mod_len}s  %8s  %8s  %6s  %7s  %s\n" \
    "$rel" "$user_fmt" "$wall_fmt" "$loc" "$imp_display" "$status"
done < <(LC_ALL=C sort -t$'\t' -k1,1nr -k2,2 "$rows_file")

printf '\nSummary:\n'
if [[ "$no_cpu" == 0 ]]; then
  tot_u_fmt=$(awk -v u="$total_user_s" 'BEGIN { printf "%.2f", u }')
  tot_w_fmt=$(awk -v w="$total_wall_s" 'BEGIN { printf "%.2f", w }')
  printf '  Modules profiled: %s | Observed local user CPU: %ss | Observed wall: %ss | Total LOC: %s\n' \
    "${#targets[@]}" "$tot_u_fmt" "$tot_w_fmt" "$total_loc"
else
  printf '  Modules checked (--no-cpu): %s | Total LOC: %s\n' "${#targets[@]}" "$total_loc"
  if (( static_only_count > 0 )); then
    printf '  Note: %s module(s) lacked an up-to-date .olean, compiled acorn-gates binary, or available Lean toolchain (UNUSED=static); omit --no-cpu or build modules for full unused-import inspection.\n' "$static_only_count"
  fi
fi

if [[ "$run_replay" == 1 ]]; then
  replay_rows_file="$scratch_dir/replay_rows.tsv"
  : > "$replay_rows_file"
  for idx in "${!targets[@]}"; do
    rel="${targets[$idx]}"
    r_st="${target_replay_status[$idx]}"
    r_ms="${target_replay_wall_ms[$idx]}"
    r_decls="${target_replay_decls[$idx]}"
    r_skip="${target_replay_skipped[$idx]}"
    r_max_ms="${target_replay_max_ms[$idx]}"
    r_max_decl="${target_replay_max_decl[$idx]}"
    r_sec=$(awk -v ms="$r_ms" 'BEGIN { printf "%.2f", (ms + 0) / 1000.0 }')
    r_row_status="$r_st"
    if [[ "$r_st" == "OK" && "$replay_slow_ms" -gt 0 && "$r_max_ms" -ge "$replay_slow_ms" ]]; then
      r_row_status="WARN(slow)"
    fi
    if (( r_skip > 0 )); then
      r_row_status="${r_row_status} (skipped_unsafe=${r_skip})"
    fi
    printf '%s\t%s\t%s\t%s\t%s\t%s\t%s\n' \
      "$r_ms" "$rel" "$r_sec" "$r_decls" "$r_max_ms" "$r_max_decl" "$r_row_status" >> "$replay_rows_file"
  done

  printf '\nBounded Kernel-Replay Preflight (Regula finite limits: replayMaxHeartbeats=50000000, replayMaxRecDepth=65536, IO.CancelToken):\n'
  printf "%-${max_mod_len}s  %8s  %7s  %8s  %s\n" \
    "MODULE" "REPLAY_S" "DECLS" "MAX_MS" "STATUS"
  r_sep_len=$((max_mod_len + 44))
  printf '%*s\n' "$r_sep_len" '' | tr ' ' '-'
  while IFS=$'\t' read -r _rkey rel r_sec r_decls r_max_ms _r_max_decl r_row_status; do
    printf "%-${max_mod_len}s  %8s  %7s  %8s  %s\n" \
      "$rel" "$r_sec" "$r_decls" "$r_max_ms" "$r_row_status"
  done < <(LC_ALL=C sort -t$'\t' -k1,1nr -k2,2 "$replay_rows_file")

  tot_replay_s=$(awk -v ms="$total_replay_ms" 'BEGIN { printf "%.2f", (ms + 0) / 1000.0 }')
  printf '  Replay total: %s module(s) | %s declaration(s) | Observed replay wall: %ss | Slow-decl threshold: %sms\n' \
    "${#targets[@]}" "$total_replay_decls" "$tot_replay_s" "$replay_slow_ms"

  if (( replay_top > 0 )); then
    printed_slow_header=0
    for idx in "${!targets[@]}"; do
      rel="${targets[$idx]}"
      if [[ -s "$replay_dir/${idx}.decls" ]]; then
        if [[ "$printed_slow_header" == 0 ]]; then
          printf '  Slowest replayed declarations (top %s or >= %sms per module):\n' "$replay_top" "$replay_slow_ms"
          printed_slow_header=1
        fi
        decl_summary=$(awk -F '\t' '
          {
            printf "%s%s (%sms)", (NR == 1 ? "" : ", "), $1, $2
          }
        ' "$replay_dir/${idx}.decls")
        printf '    %s: %s\n' "$rel" "$decl_summary"
      fi
    done
  fi
fi

run_ci_warm_cone_preflight

if [[ -s "$budget_failures_file" ]]; then
  printf '\nPer-module CPU budget failures (exit 1; exceeded --max-module-secs %ss):\n' "$max_module_secs"
  cat "$budget_failures_file"
fi

if [[ -s "$replay_failures_file" ]]; then
  printf '\nKernel-replay failures (exit 1; bounded Regula kernel replay limit or kernel error):\n'
  cat "$replay_failures_file"
fi

if [[ -s "$warnings_file" ]]; then
  printf '\nAdvisory warnings/alerts (exit 0 unless --replay or --max-module-secs failed; non-gating):\n'
  cat "$warnings_file"
else
  printf '\nNo advisory warnings or alerts.\n'
fi

if [[ "$replay_failed" == 1 || "$budget_failed" == 1 ]]; then
  exit 1
fi

exit 0
