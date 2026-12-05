#!/bin/bash
# Read-only local shift-left diagnostic for changed Acorn proof modules:
# measures single-file cold Lean elaboration user/wall CPU time into a
# disposable temp directory, checks unused direct imports, flags newly added
# non-log proof modules above the LOC threshold, and highlights DIRTY=ALL
# cold-CI triggers. Strictly read-only on tracked sources and obeys Acorn's
# zero-run discipline (never invokes Agent.act or any learner binary).
set -euo pipefail

LC_ALL=C
export LC_ALL

usage() {
  cat <<'EOF'
Usage:
  ./scripts/profile-proof-cpu.sh [OPTIONS] [FILE_OR_MODULE ...]

Measure single-file cold elaboration user/wall CPU time, line counts, unused
direct imports, and DIRTY=ALL cold-CI risk for changed proof modules under
lean/AcornVerif/**/*.lean and
packages/acorn-contracts-verif/AcornContractsVerif/**/*.lean.

Options:
  --base <ref>                  Base Git ref for diff discovery (default: origin/main)
  --threshold-s <num>           Advisory per-module local user CPU threshold in seconds (default: 10)
  --aggregate-threshold-s <num> Advisory aggregate changed-proof local user CPU threshold in seconds (default: 30)
  --max-new-loc <num>           Advisory LOC cap for newly added non-log proof modules (default: 1500)
  --no-cpu                      Skip cold Lean elaboration; run fast static LOC/import checks only
  --help, -h                    Show this help message and exit

Arguments:
  FILE_OR_MODULE                Optional explicit repo-relative/absolute .lean file paths or Lean
                                module names (e.g. lean/AcornVerif/PortableActivationError.lean or
                                AcornVerif.PortableActivationError). When omitted, profiles all
                                added/modified proof modules relative to --base plus working-tree edits.

Exit codes:
  0  Completed (advisory warnings never fail the exit code)
  1  Missing Git/toolchain prerequisite, build error, or Lean elaboration error
  2  Invalid CLI option, invalid numeric value, or out-of-scope file/module argument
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

is_pos_int() {
  [[ "$1" =~ ^[1-9][0-9]*$ ]]
}

base_ref='origin/main'
base_explicit=0
threshold_s='10'
aggregate_threshold_s='30'
max_new_loc='1500'
no_cpu=0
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
    --aggregate-threshold-s)
      (( $# >= 2 )) || usage_error "--aggregate-threshold-s requires a numeric argument"
      aggregate_threshold_s="$2"
      shift 2
      ;;
    --aggregate-threshold-s=*)
      aggregate_threshold_s="${1#--aggregate-threshold-s=}"
      shift
      ;;
    --max-new-loc)
      (( $# >= 2 )) || usage_error "--max-new-loc requires a positive integer argument"
      max_new_loc="$2"
      shift 2
      ;;
    --max-new-loc=*)
      max_new_loc="${1#--max-new-loc=}"
      shift
      ;;
    --no-cpu)
      no_cpu=1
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
is_nonneg_number "$aggregate_threshold_s" || usage_error "invalid --aggregate-threshold-s value: $aggregate_threshold_s (expected non-negative number)"
is_pos_int "$max_new_loc" || usage_error "invalid --max-new-loc value: $max_new_loc (expected positive integer)"

for tool in git awk sort mktemp; do
  command -v "$tool" >/dev/null 2>&1 || fail "required tool not found on PATH: $tool"
done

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

is_proof_module_path() {
  case "$1" in
    lean/AcornVerif.lean|lean/AcornVerif/*.lean|\
    packages/acorn-contracts-verif/AcornContractsVerif.lean|\
    packages/acorn-contracts-verif/AcornContractsVerif/*.lean)
      return 0 ;;
    *)
      return 1 ;;
  esac
}

is_owners_log_path() {
  case "$1" in
    lean/AcornVerif/Intent/OwnersLog.lean|*/OwnersLog.lean)
      return 0 ;;
    *)
      return 1 ;;
  esac
}

is_dirty_all_trigger() {
  case "$1" in
    lean/lakefile.lean|lean/lakefile.toml|lean/lake-manifest.json|\
    lean/lean-toolchain|lean/Bootstrap.lean|lean/no-comments.pin|lean/ci-packages.pin)
      return 0 ;;
    packages/*/lakefile.toml|packages/*/lakefile.lean|packages/*/lake-manifest.json|packages/*/lean-toolchain)
      return 0 ;;
    scripts/*|.github/workflows/*)
      return 0 ;;
    *)
      return 1 ;;
  esac
}

path_to_module_name() {
  local rel="$1" stem=''
  case "$rel" in
    lean/*.lean)
      stem="${rel#lean/}"
      stem="${stem%.lean}"
      printf '%s\n' "${stem//\//.}"
      ;;
    packages/acorn-contracts-verif/*.lean)
      stem="${rel#packages/acorn-contracts-verif/}"
      stem="${stem%.lean}"
      printf '%s\n' "${stem//\//.}"
      ;;
    *)
      return 1
      ;;
  esac
}

path_to_pkg_root() {
  case "$1" in
    lean/*)
      printf '%s\n' "$repo_root/lean" ;;
    packages/acorn-contracts-verif/*)
      printf '%s\n' "$repo_root/packages/acorn-contracts-verif" ;;
    *)
      return 1 ;;
  esac
}

path_to_existing_olean() {
  local rel="$1" stem=''
  case "$rel" in
    lean/*.lean)
      stem="${rel#lean/}"
      stem="${stem%.lean}"
      printf '%s\n' "$repo_root/lean/.lake/build/lib/lean/${stem}.olean"
      ;;
    packages/acorn-contracts-verif/*.lean)
      stem="${rel#packages/acorn-contracts-verif/}"
      stem="${stem%.lean}"
      printf '%s\n' "$repo_root/packages/acorn-contracts-verif/.lake/build/lib/lean/${stem}.olean"
      ;;
    *)
      return 1
      ;;
  esac
}

module_to_local_source() {
  local mod="$1" rel_stem="${1//.//}" candidate=''
  case "$mod" in
    Acorn|Acorn.*|AcornVerif|AcornVerif.*|NativeApp|NativeApp.*|AcornDocument|AcornDocument.*|AcornTools|AcornTools.*|Bootstrap|Entry|Entry.*)
      candidate="lean/${rel_stem}.lean"
      if [[ -f "$repo_root/$candidate" && ! -L "$repo_root/$candidate" ]]; then
        printf '%s\n' "$candidate"
        return 0
      fi
      ;;
    AcornContracts|AcornContracts.*)
      candidate="packages/acorn-contracts-exec/${rel_stem}.lean"
      if [[ -f "$repo_root/$candidate" && ! -L "$repo_root/$candidate" ]]; then
        printf '%s\n' "$candidate"
        return 0
      fi
      ;;
    AcornContractsVerif|AcornContractsVerif.*)
      candidate="packages/acorn-contracts-verif/${rel_stem}.lean"
      if [[ -f "$repo_root/$candidate" && ! -L "$repo_root/$candidate" ]]; then
        printf '%s\n' "$candidate"
        return 0
      fi
      ;;
    AcornWorlds|AcornWorlds.*)
      candidate="packages/acorn-worlds/${rel_stem}.lean"
      if [[ -f "$repo_root/$candidate" && ! -L "$repo_root/$candidate" ]]; then
        printf '%s\n' "$candidate"
        return 0
      fi
      ;;
    AcornPrimitives|AcornPrimitives.*)
      candidate="packages/acorn-primitives/${rel_stem}.lean"
      if [[ -f "$repo_root/$candidate" && ! -L "$repo_root/$candidate" ]]; then
        printf '%s\n' "$candidate"
        return 0
      fi
      ;;
    AcornAgentV2|AcornAgentV2.*)
      candidate="packages/acorn-agent-v2/${rel_stem}.lean"
      if [[ -f "$repo_root/$candidate" && ! -L "$repo_root/$candidate" ]]; then
        printf '%s\n' "$candidate"
        return 0
      fi
      ;;
  esac
  return 1
}

resolve_explicit_arg() {
  local raw="$1" rel='' abs='' real_dir='' base_name='' mod_path=''
  [[ -n "$raw" ]] || usage_error "empty file/module argument"
  if [[ "$raw" == *$'\n'* || "$raw" == *$'\r'* ]]; then
    usage_error "argument contains control characters"
  fi
  if [[ "$raw" != */* && "$raw" != *.lean ]]; then
    case "$raw" in
      AcornVerif|AcornVerif.*)
        mod_path="lean/${raw//.//}.lean" ;;
      AcornContractsVerif|AcornContractsVerif.*)
        mod_path="packages/acorn-contracts-verif/${raw//.//}.lean" ;;
      *)
        usage_error "module argument must be under AcornVerif or AcornContractsVerif: $raw" ;;
    esac
    if [[ -L "$repo_root/$mod_path" || ! -f "$repo_root/$mod_path" ]]; then
      usage_error "proof module file not found (or symlinked): $mod_path"
    fi
    printf '%s\n' "$mod_path"
    return 0
  fi

  if [[ "$raw" == /* ]]; then
    abs="$raw"
  elif [[ -f "$caller_pwd/$raw" || -L "$caller_pwd/$raw" ]]; then
    abs="$caller_pwd/$raw"
  else
    abs="$repo_root/$raw"
  fi

  if [[ -L "$abs" ]]; then
    usage_error "refusing symlinked proof file: $raw"
  fi
  if [[ ! -f "$abs" ]]; then
    usage_error "proof file not found: $raw"
  fi
  real_dir=$(cd -- "$(dirname -- "$abs")" && pwd -P) || usage_error "cannot resolve directory of: $raw"
  base_name=$(basename -- "$abs")
  abs="$real_dir/$base_name"
  case "$abs" in
    "$repo_root/"*)
      rel="${abs#"$repo_root/"}" ;;
    *)
      usage_error "proof file lies outside repository: $raw" ;;
  esac
  if ! is_proof_module_path "$rel"; then
    usage_error "file is outside AcornVerif / AcornContractsVerif proof scope: $rel"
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
      if (idx <= n && tok[idx] == "public") idx++
      if (idx <= n && tok[idx] == "meta") idx++
      if (idx <= n && tok[idx] == "import") {
        idx++
        if (idx <= n && tok[idx] == "all") idx++
        if (idx <= n) {
          print tok[idx]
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

# Collect DIRTY=ALL triggers and (if no explicit args) changed proof modules.
dirty_triggers_file="$scratch_dir/dirty_triggers.txt"
targets_raw_file="$scratch_dir/targets_raw.txt"
: > "$dirty_triggers_file"
: > "$targets_raw_file"

if [[ -n "$merge_base" ]]; then
  # Committed + staged + unstaged diff vs merge-base.
  while IFS= read -r -d '' st && IFS= read -r -d '' p; do
    if is_dirty_all_trigger "$p"; then
      printf '%s\n' "$p" >> "$dirty_triggers_file"
    fi
    if (( ${#explicit_args[@]} == 0 )) && [[ "$st" != "D" ]] && is_proof_module_path "$p"; then
      if [[ -f "$repo_root/$p" && ! -L "$repo_root/$p" ]]; then
        printf '%s\n' "$p" >> "$targets_raw_file"
      fi
    fi
  done < <(git --no-optional-locks -C "$repo_root" -c core.quotePath=false diff --name-status --no-renames -z "$merge_base")

  # Untracked local files (not gitignored).
  while IFS= read -r -d '' p; do
    if is_dirty_all_trigger "$p"; then
      printf '%s\n' "$p" >> "$dirty_triggers_file"
    fi
    if (( ${#explicit_args[@]} == 0 )) && is_proof_module_path "$p"; then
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

dirty_triggers=()
while IFS= read -r line; do
  [[ -n "$line" ]] && dirty_triggers+=("$line")
done < <(LC_ALL=C sort -u "$dirty_triggers_file")

targets=()
while IFS= read -r line; do
  [[ -n "$line" ]] && targets+=("$line")
done < <(LC_ALL=C sort -u "$targets_raw_file")

dirty_all_active=0
if (( ${#dirty_triggers[@]} > 0 )); then
  dirty_all_active=1
fi

host_platform="$(uname -s)-$(uname -m)"
mode_label='cold CPU + LOC + unused imports'
if [[ "$no_cpu" == 1 ]]; then
  mode_label='static LOC + cached/static imports (--no-cpu)'
fi

printf 'Acorn shift-left proof-CPU & unused-import diagnostic (read-only)\n'
printf '  Host: %s | Mode: %s\n' "$host_platform" "$mode_label"
if [[ -n "$merge_base" ]]; then
  short_mb=$(git --no-optional-locks -C "$repo_root" rev-parse --short "$merge_base")
  printf '  Base: %s (merge-base %s)\n' "$resolved_base_label" "$short_mb"
else
  printf '  Base: %s (merge-base unavailable; explicit targets only)\n' "$resolved_base_label"
fi
printf '  Thresholds: module >= %ss user CPU | aggregate >= %ss user CPU | new non-log module > %s LOC\n' \
  "$threshold_s" "$aggregate_threshold_s" "$max_new_loc"

if [[ "$dirty_all_active" == 1 ]]; then
  printf '\n[WARNING] DIRTY=ALL cold CI risk detected!\n'
  printf '  Diff touches build/workflow infrastructure that forces a full cold build on hosted CI:\n'
  for trig in "${dirty_triggers[@]}"; do
    printf '    - %s\n' "$trig"
  done
  printf '  Hosted 4-vCPU CI will bypass acorn-main-base and compile all proof modules cold under\n'
  printf '  scripts/verify.sh'\''s unloosened 360 s SIGKILL deadline. Trim hotspots and stray imports locally.\n'
fi

if (( ${#targets[@]} == 0 )); then
  printf '\nNo added or modified AcornVerif / AcornContractsVerif proof modules found relative to %s.\n' "$resolved_base_label"
  exit 0
fi

# Static per-module metadata: LOC, kind (new vs mod), direct imports, duplicate/umbrella checks.
dup_imports_dir="$scratch_dir/dups"
umbrella_dir="$scratch_dir/umbrella"
imports_dir="$scratch_dir/imports"
unused_dir="$scratch_dir/unused"
mkdir -p "$dup_imports_dir" "$umbrella_dir" "$imports_dir" "$unused_dir" "$scratch_dir/out"

target_mods=()
target_locs=()
target_is_new=()
target_pkgs=()
local_deps_raw="$scratch_dir/local_deps_raw.txt"
: > "$local_deps_raw"

for idx in "${!targets[@]}"; do
  rel="${targets[$idx]}"
  mod=$(path_to_module_name "$rel") || fail "failed to map path to module name: $rel"
  pkg_root=$(path_to_pkg_root "$rel") || fail "failed to resolve package root: $rel"
  loc=$(count_loc "$repo_root/$rel")
  is_new=0
  if [[ -n "$merge_base" ]]; then
    if ! git --no-optional-locks -C "$repo_root" cat-file -e "${merge_base}:${rel}" 2>/dev/null; then
      is_new=1
    fi
  fi
  target_mods+=("$mod")
  target_locs+=("$loc")
  target_is_new+=("$is_new")
  target_pkgs+=("$pkg_root")

  imp_file="$imports_dir/${idx}.txt"
  extract_direct_imports "$repo_root/$rel" > "$imp_file"

  # Detect duplicate direct imports and forbidden Mathlib umbrella imports.
  awk '
    {
      count[$0]++
      if (count[$0] == 2) print $0
    }
  ' "$imp_file" > "$dup_imports_dir/${idx}.txt"

  awk '$0 == "Mathlib" { print $0; exit }' "$imp_file" > "$umbrella_dir/${idx}.txt"

  while IFS= read -r dep_mod; do
    [[ -n "$dep_mod" ]] || continue
    if dep_src=$(module_to_local_source "$dep_mod"); then
      if git --no-optional-locks -C "$repo_root" ls-files --error-unmatch -- "$dep_src" >/dev/null 2>&1; then
        printf '%s\n' "$dep_mod" >> "$local_deps_raw"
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

has_no_mistakes=0
if command -v no-mistakes >/dev/null 2>&1; then
  has_no_mistakes=1
fi

run_admitted() {
  local mem="$1" reason="$2"
  shift 2
  if [[ "$has_no_mistakes" == 1 ]]; then
    no-mistakes admit --memory "$mem" --limit "none; $reason" -- "$@"
  else
    "$@"
  fi
}

# Write the Lean-native unused-import inspector into scratch_dir.
# Uses Lean 4.36.0 core module metadata (constants, getExtraModUses,
# indirectModUseExt, isExtraRevModUse) with simultaneous-removal soundness.
write_import_inspector() {
  cat > "$scratch_dir/check_imports.lean" <<'LEAN'
import Lean.Setup
import Lean.Util.Path
import Lean.ExtraModUses

open Lean

structure NeedsKind where
  isExported : Bool
  isMeta : Bool
  deriving Inhabited, BEq, Hashable

def allKinds : Array NeedsKind :=
  #[⟨true, false⟩, ⟨false, false⟩, ⟨true, true⟩, ⟨false, true⟩]

structure Needs where
  pub : Nat := 0
  priv : Nat := 0
  metaPub : Nat := 0
  metaPriv : Nat := 0
  deriving Inhabited

def Needs.get (n : Needs) (k : NeedsKind) : Nat :=
  match k.isExported, k.isMeta with
  | true, false => n.pub
  | false, false => n.priv
  | true, true => n.metaPub
  | false, true => n.metaPriv

def Needs.orKind (n : Needs) (k : NeedsKind) (bits : Nat) : Needs :=
  match k.isExported, k.isMeta with
  | true, false => { n with pub := n.pub ||| bits }
  | false, false => { n with priv := n.priv ||| bits }
  | true, true => { n with metaPub := n.metaPub ||| bits }
  | false, true => { n with metaPriv := n.metaPriv ||| bits }

def addTrans (acc : Needs) (imp : Import) (j : Nat) (jTrans : Needs) : Needs := Id.run do
  let bit := 1 <<< j
  let mut r := acc
  if imp.isExported && !imp.isMeta then
    r := r.orKind ⟨true, false⟩ (bit ||| jTrans.pub)
  if !imp.isExported && !imp.isMeta then
    r := r.orKind ⟨false, false⟩ (bit ||| jTrans.pub)
    if imp.importAll then
      r := r.orKind ⟨false, false⟩ (jTrans.pub ||| jTrans.priv)
  if imp.isExported then
    r := r.orKind ⟨true, true⟩ jTrans.metaPub
    if imp.isMeta then
      r := r.orKind ⟨true, true⟩ (bit ||| jTrans.pub ||| jTrans.metaPub)
  if !imp.isExported then
    if imp.isMeta then
      r := r.orKind ⟨false, true⟩ (bit ||| jTrans.pub ||| jTrans.metaPub)
    if imp.importAll then
      r := r.orKind ⟨false, true⟩ (jTrans.metaPub ||| jTrans.metaPriv)
    else
      r := r.orKind ⟨false, true⟩ jTrans.metaPub
  return r

def isDeclMeta' (env : Environment) (declName : Name) : Bool :=
  let inferFor :=
    if declName.isStr && (declName.getString!.startsWith "match_" || declName.getString! == "_unsafe_rec") then
      declName.getPrefix
    else declName
  isMarkedMeta env inferFor || isDeclMeta env inferFor

def bitsetSize (bits : Nat) (bound : Nat) : Nat := Id.run do
  let mut c := 0
  for k in [:bound] do
    if bits.testBit k then c := c + 1
  return c

def checkModule (env : Environment) (trans : Array Needs)
    (indirectMap : Std.HashMap Name (Array ModuleIdx))
    (reserved : Std.HashSet Name) (modStr : String) : IO Unit := do
  let modName := modStr.toName
  let some targetIdx := env.getModuleIdx? modName
    | throw (IO.userError s!"module not found in environment: {modStr}")
  let i := targetIdx.toNat
  let modData := env.header.moduleData
  let targetMod := modData[i]!
  let visitExpr (k : NeedsKind) (e : Expr) (acc : Needs) : Needs :=
    Expr.foldConsts e acc fun c deps => Id.run do
      let mut deps := deps
      if reserved.contains c then return deps
      let c := if c.isStr && c.getString!.startsWith "_simp_" then c.getPrefix else c
      if let some j := env.getModuleIdxFor? c then
        let jn := j.toNat
        let k' := { k with isMeta := k.isMeta && !isDeclMeta' env c }
        if jn != i then
          deps := deps.orKind k' (1 <<< jn)
          for indMod in indirectMap[c]?.getD #[] do
            if (trans[i]!.get k').testBit indMod.toNat then
              deps := deps.orKind k' (1 <<< indMod.toNat)
      return deps
  let mut needs : Needs := {}
  for ci in targetMod.constants do
    let pubCI? := guard (!isPrivateName ci.name) *> (env.setExporting true).find? ci.name
    let k : NeedsKind := ⟨pubCI?.isSome, isDeclMeta' env ci.name⟩
    needs := visitExpr k ci.type needs
    if let some e := ci.value? (allowOpaque := true) then
      let kv := if k.isMeta then k else
        if pubCI?.any (·.hasValue (allowOpaque := true)) then ⟨true, false⟩ else ⟨false, false⟩
      needs := visitExpr kv e needs
  for use in getExtraModUses env i do
    if let some j := env.getModuleIdx? use.module then
      needs := needs.orKind ⟨use.isExported, use.isMeta⟩ (1 <<< j.toNat)
  let directImps := targetMod.imports
  let isBarrel := targetMod.constants.isEmpty
  let impWeight (idx : Nat) : Nat :=
    let imp := directImps[idx]!
    match env.getModuleIdx? imp.module with
    | none => 0
    | some j =>
      let tj := trans[j.toNat]!
      let unionBits := tj.pub ||| tj.priv ||| tj.metaPub ||| tj.metaPriv ||| (1 <<< j.toNat)
      bitsetSize unionBits modData.size
  -- Test heaviest transitive imports first so DAG-dominating stray imports
  -- (e.g. an unused AcornVerif proof module) are dropped before lighter imports.
  let order := (Array.range directImps.size).qsort fun a b => impWeight a > impWeight b
  let mut active := Array.replicate directImps.size true
  for idx in order do
    let imp := directImps[idx]!
    if imp.module == `Init || imp.importAll then continue
    if isBarrel && imp.isExported then continue
    let some j := env.getModuleIdx? imp.module | continue
    let jn := j.toNat
    if isExtraRevModUse env jn then continue
    let directlyNeeded := allKinds.any fun k => (needs.get k).testBit jn
    if directlyNeeded then continue
    let mut others : Needs := {}
    if let some initIdx := env.getModuleIdx? `Init then
      others := addTrans others { module := `Init, isExported := true } initIdx.toNat trans[initIdx.toNat]!
    for idx2 in [:directImps.size] do
      if idx2 != idx && active[idx2]! then
        let imp2 := directImps[idx2]!
        if let some j2 := env.getModuleIdx? imp2.module then
          others := addTrans others imp2 j2.toNat trans[j2.toNat]!
    let covered := allKinds.all fun k =>
      let req := needs.get k
      let avail := others.get k ||| (if !k.isExported then others.get { k with isExported := true } else 0)
      (req &&& avail) == req
    if covered then
      active := active.set! idx false
      IO.println s!"UNUSED\t{modStr}\t{imp.module}"

def parseArg (raw : String) : String × Option String :=
  match raw.splitOn "=" with
  | [m] => (m, none)
  | m :: rest => (m, some (String.intercalate "=" rest))
  | [] => ("", none)

def buildImportArtifacts (olean : System.FilePath) : IO ImportArtifacts := do
  let server := OLeanLevel.server.adjustFileName olean
  let priv := OLeanLevel.private.adjustFileName olean
  let irSig := olean.withExtension "ir.sig"
  let ir := olean.withExtension "ir"
  let mut oleanArr := #[olean]
  if ← server.pathExists then oleanArr := oleanArr.push server
  if ← priv.pathExists then oleanArr := oleanArr.push priv
  let mut irArr := #[]
  if ← irSig.pathExists then irArr := irArr.push irSig
  if ← ir.pathExists then irArr := irArr.push ir
  return ImportArtifacts.ofArrays #[oleanArr, irArr]

def main (args : List String) : IO UInt32 := do
  if args.isEmpty then return 0
  initSearchPath (← findSysroot)
  let mut modStrs : Array String := #[]
  let mut imps : Array Import := #[]
  let mut arts : NameMap ImportArtifacts := {}
  for raw in args do
    let (modStr, olean?) := parseArg raw
    let modName := modStr.toName
    modStrs := modStrs.push modStr
    imps := imps.push { module := modName }
    if let some oleanPath := olean? then
      let ia ← buildImportArtifacts oleanPath
      arts := arts.insert modName ia
  let (_, s) ← importModulesCore imps (arts := arts) (isExported := true) |>.run
  let s := s.markAllExported
  let mut env ← finalizeImport s (isModule := true) imps {} (leakEnv := true) (loadExts := false)
  let is := indirectModUseExt.toEnvExtension.getState env
  let newState ← indirectModUseExt.addImportedFn is.importedEntries { env := env, opts := {} }
  env := indirectModUseExt.toEnvExtension.setState (asyncMode := .sync) env { is with state := newState }
  let indirectMap := indirectModUseExt.getState env
  let modData := env.header.moduleData
  let mut trans : Array Needs := #[]
  for i in [:modData.size] do
    let mut t : Needs := {}
    for imp in modData[i]!.imports do
      if let some j := env.getModuleIdx? imp.module then
        t := addTrans t imp j.toNat trans[j.toNat]!
    trans := trans.push t
  let mut reserved : Std.HashSet Name := {}
  for (c, _) in env.constants do
    if isReservedName env c then reserved := reserved.insert c
  for modStr in modStrs do
    checkModule env trans indirectMap reserved modStr
  return 0
LEAN
}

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
inspect_mods=()

if [[ "$no_cpu" == 0 ]]; then
  load_lake_env 0 || exit 1
  lean_ver=$(lean --version | head -n 1)
  printf '\nToolchain: %s\n' "$lean_ver"

  # Ensure tracked local dependency .oleans exist and are current without modifying tracked files.
  local_deps=()
  while IFS= read -r line; do
    [[ -n "$line" ]] && local_deps+=("$line")
  done < <(LC_ALL=C sort -u "$local_deps_raw")

  if (( ${#local_deps[@]} > 0 )); then
    nb_rc=0
    "$repo_root/scripts/lean.sh" build --no-build "${local_deps[@]}" >/dev/null 2>&1 || nb_rc=$?
    if [[ "$nb_rc" == 3 ]]; then
      printf '  Preparing %s prerequisite local dependency module(s) via ./scripts/lean.sh build...\n' "${#local_deps[@]}" >&2
      if ! run_admitted 8GiB "shift-left proof-CPU prerequisite build" \
          "$repo_root/scripts/lean.sh" build "${local_deps[@]}" >&2; then
        fail "failed to build prerequisite local dependencies for profiled proof modules"
      fi
    elif [[ "$nb_rc" != 0 ]]; then
      fail "failed to check prerequisite local dependencies via ./scripts/lean.sh build --no-build (exit $nb_rc)"
    fi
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

    elab_rc=0
    run_admitted 8GiB "single-file cold Lean elaboration ($mod)" \
      /bin/bash "$scratch_dir/measure.sh" "$timing_file" "$lean_out" "$lean_err" \
      lean -j2 \
      -DautoImplicit=false \
      -DrelaxedAutoImplicit=false \
      -DwarningAsError=true \
      -Dlinter.unusedVariables=true \
      -Dlinter.unnecessarySimpa=true \
      -Dlinter.deprecated=true \
      -Dweak.linter.mathlibStandardSet=true \
      -Dweak.linter.style.header=false \
      -Dweak.linter.style.longFile=0 \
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
    target_wall_s+=("$real_s")
    target_user_s+=("$user_s")
    target_import_mode+=("olean")
    inspect_mods+=("${mod}=${out_olean}")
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
      inspect_mods+=("$mod")
    else
      target_import_mode+=("static")
    fi
  done
fi

# Run Lean-native unused direct import inspection for every module with a fresh or current .olean.
inspect_out="$scratch_dir/unused_all.txt"
: > "$inspect_out"
if (( ${#inspect_mods[@]} > 0 )); then
  if [[ "$no_cpu" == 1 ]]; then
    # In --no-cpu mode, try loading Lake env; degrade gracefully to static-only if unprovisioned.
    if load_lake_env 1; then
      write_import_inspector
      if ! run_admitted 8GiB "unused-import .olean inspection" \
          lean --run "$scratch_dir/check_imports.lean" "${inspect_mods[@]}" > "$inspect_out" 2>"$scratch_dir/inspect.err"; then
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
    write_import_inspector
    if ! run_admitted 8GiB "unused-import .olean inspection" \
        lean --run "$scratch_dir/check_imports.lean" "${inspect_mods[@]}" > "$inspect_out" 2>"$scratch_dir/inspect.err"; then
      cat "$scratch_dir/inspect.err" >&2
      fail "Lean unused-import inspection failed"
    fi
  fi
fi

# Partition unused-import findings per target index.
for idx in "${!targets[@]}"; do
  mod="${target_mods[$idx]}"
  awk -F '\t' -v target="$mod" '$1 == "UNUSED" && $2 == target { print $3 }' "$inspect_out" \
    | LC_ALL=C sort -u > "$unused_dir/${idx}.txt"
done

# Assemble rows, compute warnings, and sort descending by user CPU (or LOC under --no-cpu).
rows_file="$scratch_dir/rows.tsv"
warnings_file="$scratch_dir/warnings.txt"
: > "$rows_file"
: > "$warnings_file"

total_user_s='0'
total_wall_s='0'
total_loc=0
max_mod_len=6
static_only_count=0

for idx in "${!targets[@]}"; do
  rel="${targets[$idx]}"
  user_s="${target_user_s[$idx]}"
  wall_s="${target_wall_s[$idx]}"
  loc="${target_locs[$idx]}"
  is_new="${target_is_new[$idx]}"
  imp_mode="${target_import_mode[$idx]}"

  (( ${#rel} > max_mod_len )) && max_mod_len=${#rel}
  total_loc=$((total_loc + loc))

  kind='mod'
  if [[ "$is_new" == 1 ]]; then
    kind='new'
  fi

  unused_cnt=$(awk 'END { print NR }' "$unused_dir/${idx}.txt")
  dup_cnt=$(awk 'END { print NR }' "$dup_imports_dir/${idx}.txt")
  umb_cnt=$(awk 'END { print NR }' "$umbrella_dir/${idx}.txt")

  flags=()
  if [[ "$no_cpu" == 0 ]]; then
    total_user_s=$(awk -v a="$total_user_s" -v b="$user_s" 'BEGIN { printf "%.3f", a + b }')
    total_wall_s=$(awk -v a="$total_wall_s" -v b="$wall_s" 'BEGIN { printf "%.3f", a + b }')
    cpu_warn=$(awk -v u="$user_s" -v t="$threshold_s" 'BEGIN { print (u + 0 >= t + 0) ? 1 : 0 }')
    if [[ "$cpu_warn" == 1 ]]; then
      flags+=("cpu")
      est_ci=$(awk -v u="$user_s" 'BEGIN { printf "%.1f", u * 2.5 }')
      printf '  - [CPU] %s: observed %.2fs local user CPU (>= %ss threshold; rough ~%svCPU-s estimate on 4-vCPU CI). Profile tactics (set_option profiler true) and trim heavy norm_num/linarith/simp calls.\n' \
        "$rel" "$user_s" "$threshold_s" "$est_ci" >> "$warnings_file"
    fi
  fi

  if [[ "$is_new" == 1 ]] && ! is_owners_log_path "$rel" && (( loc > max_new_loc )); then
    flags+=("loc")
    printf '  - [LOC] %s: newly added non-log proof module has %s LOC (> %s LOC cap mirroring maxPrimitivesModuleLines). Consider splitting along theorem boundaries for parallel CI builds.\n' \
      "$rel" "$loc" "$max_new_loc" >> "$warnings_file"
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

  if (( umb_cnt > 0 )); then
    flags+=("umbrella")
    printf '  - [IMPORT] %s: forbidden Mathlib umbrella import detected; import specific Mathlib submodules instead.\n' "$rel" >> "$warnings_file"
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
    status="WARN(${joined_flags})"
  fi

  sort_key="$loc"
  user_fmt='-'
  wall_fmt='-'
  if [[ "$no_cpu" == 0 ]]; then
    sort_key="$user_s"
    user_fmt=$(awk -v u="$user_s" 'BEGIN { printf "%.2f", u }')
    wall_fmt=$(awk -v w="$wall_s" 'BEGIN { printf "%.2f", w }')
  fi

  printf '%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\n' \
    "$sort_key" "$rel" "$user_fmt" "$wall_fmt" "$loc" "$kind" "$imp_display" "$status" >> "$rows_file"
done

if [[ "$no_cpu" == 0 ]]; then
  agg_warn=$(awk -v a="$total_user_s" -v t="$aggregate_threshold_s" 'BEGIN { print (a + 0 >= t + 0) ? 1 : 0 }')
  if [[ "$agg_warn" == 1 ]]; then
    est_agg_ci=$(awk -v a="$total_user_s" 'BEGIN { printf "%.1f", a * 2.5 }')
    if [[ "$dirty_all_active" == 1 ]]; then
      printf '  - [AGGREGATE] Changed proof modules sum to %.2fs observed local user CPU (>= %ss threshold; rough ~%svCPU-s estimate on 4-vCPU CI) on a DIRTY=ALL diff — high risk of eroding cold Stage-2 headroom under scripts/verify.sh'\''s 360 s SIGKILL cap.\n' \
        "$total_user_s" "$aggregate_threshold_s" "$est_agg_ci" >> "$warnings_file"
    else
      printf '  - [AGGREGATE] Changed proof modules sum to %.2fs observed local user CPU (>= %ss threshold; rough ~%svCPU-s estimate on 4-vCPU CI) — may erode cold DIRTY=ALL Stage-2 headroom under scripts/verify.sh'\''s 360 s SIGKILL cap.\n' \
        "$total_user_s" "$aggregate_threshold_s" "$est_agg_ci" >> "$warnings_file"
    fi
  fi
fi

printf '\n'
printf "%-${max_mod_len}s  %8s  %8s  %6s  %4s  %7s  %s\n" \
  "MODULE" "USER_S" "WALL_S" "LOC" "KIND" "UNUSED" "STATUS"
sep_len=$((max_mod_len + 56))
printf '%*s\n' "$sep_len" '' | tr ' ' '-'

while IFS=$'\t' read -r _key rel user_fmt wall_fmt loc kind imp_display status; do
  printf "%-${max_mod_len}s  %8s  %8s  %6s  %4s  %7s  %s\n" \
    "$rel" "$user_fmt" "$wall_fmt" "$loc" "$kind" "$imp_display" "$status"
done < <(LC_ALL=C sort -t$'\t' -k1,1nr -k2,2 "$rows_file")

printf '\nSummary:\n'
if [[ "$no_cpu" == 0 ]]; then
  tot_u_fmt=$(awk -v u="$total_user_s" 'BEGIN { printf "%.2f", u }')
  tot_w_fmt=$(awk -v w="$total_wall_s" 'BEGIN { printf "%.2f", w }')
  est_tot_ci=$(awk -v u="$total_user_s" 'BEGIN { printf "%.1f", u * 2.5 }')
  printf '  Modules profiled: %s | Observed local user CPU: %ss | Observed wall: %ss | Total LOC: %s\n' \
    "${#targets[@]}" "$tot_u_fmt" "$tot_w_fmt" "$total_loc"
  printf '  Rough 4-vCPU CI estimate (~2.5x local user CPU; estimate, not a bound): ~%svCPU-s\n' "$est_tot_ci"
else
  printf '  Modules checked (--no-cpu): %s | Total LOC: %s\n' "${#targets[@]}" "$total_loc"
  if (( static_only_count > 0 )); then
    printf '  Note: %s module(s) lacked an up-to-date .olean or available Lean toolchain (UNUSED=static); omit --no-cpu or build modules for full unused-import inspection.\n' "$static_only_count"
  fi
fi

if [[ -s "$warnings_file" ]]; then
  printf '\nAdvisory warnings (exit 0; non-gating):\n'
  cat "$warnings_file"
else
  printf '\nNo advisory warnings.\n'
fi

exit 0
