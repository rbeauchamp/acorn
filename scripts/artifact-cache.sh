#!/bin/bash
# Content-addressed Layer 0/1 Lake artifact cache CLI (F5(a)).
# Read-only SHA-256-verified restore from immutable bundles; never trusts untrusted
# PR writes and keeps LAKE_ARTIFACT_CACHE=false across all invocations.
set -euo pipefail

usage() {
  cat <<'EOF'
Usage:
  scripts/artifact-cache.sh key --package <name>
  scripts/artifact-cache.sh pack --package <name> --bundle <dir>
  scripts/artifact-cache.sh verify --bundle <dir> [--expected-manifest-sha256 <64hex>] [--expected-content-key <64hex>]
  scripts/artifact-cache.sh restore --package <name> --bundle <dir> --expected-manifest-sha256 <64hex>
  scripts/artifact-cache.sh workspace-key --scope <layer01|all>
  scripts/artifact-cache.sh pack-workspace --scope <layer01|all> --bundle <dir>
  scripts/artifact-cache.sh verify-workspace --bundle <dir> [--expected-index-sha256 <64hex>] [--expected-workspace-key <64hex>]
  scripts/artifact-cache.sh restore-workspace --scope <layer01|all> --bundle <dir> --expected-index-sha256 <64hex>
  scripts/artifact-cache.sh --help

Closed package targets:
  acorn, acorn-contracts-exec, acorn-contracts-verif, acorn-worlds, acorn-primitives, acorn-agent-v2

Closed workspace scopes:
  layer01 (acorn-contracts-exec, acorn-contracts-verif, acorn-worlds, acorn-primitives)
  all     (layer01 + acorn-agent-v2, acorn)
EOF
}

fail() {
  echo "artifact-cache: $1" >&2
  exit 1
}

if (( $# == 0 )); then
  usage >&2
  exit 2
fi

case "$1" in
  --help|-h)
    usage
    exit 0
    ;;
  key|pack|verify|restore|workspace-key|pack-workspace|verify-workspace|restore-workspace)
    subcmd="$1"
    shift
    ;;
  *)
    echo "artifact-cache: unknown subcommand: $1" >&2
    usage >&2
    exit 2
    ;;
esac

caller_pwd=$(pwd -P) || fail "failed to resolve caller working directory"
repo_root=$(cd -- "$(dirname -- "$0")/.." && pwd -P) || fail "failed to resolve repository root"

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

require_clean=0
if [[ "$subcmd" == "pack" || "$subcmd" == "pack-workspace" ]]; then
  require_clean=1
fi

admit_tracked_helper "$repo_root" "$require_clean" ||
  fail "scripts/tracked-files.sh failed pre-execution Git admission"

admit_args=(admit-file)
if [[ "$require_clean" == 1 ]]; then
  admit_args+=(--clean)
fi
"$repo_root/scripts/tracked-files.sh" "${admit_args[@]}" "$repo_root" \
  scripts/tracked-files.sh scripts/artifact-cache.sh scripts/lean.sh

forward_args=("$subcmd")
while (( $# > 0 )); do
  case "$1" in
    --bundle)
      (( $# >= 2 )) || fail "--bundle requires a directory argument"
      raw_bundle="$2"
      [[ -n "$raw_bundle" ]] || fail "--bundle path must not be empty"
      if [[ "$raw_bundle" == *$'\n'* || "$raw_bundle" == *$'\r'* ]]; then
        fail "--bundle path must not contain control characters"
      fi
      if [[ "$raw_bundle" == */ || "$raw_bundle" == "." || "$raw_bundle" == ".." ||
            "$raw_bundle" == */. || "$raw_bundle" == */.. ]]; then
        fail "--bundle path must not end with '/', '.' or '..': $raw_bundle"
      fi
      if [[ "$raw_bundle" == /* ]]; then
        resolved_bundle="$raw_bundle"
      else
        resolved_bundle="$caller_pwd/$raw_bundle"
      fi
      forward_args+=(--bundle "$resolved_bundle")
      shift 2
      ;;
    *)
      forward_args+=("$1")
      shift
      ;;
  esac
done

export LAKE_ARTIFACT_CACHE=false
"$repo_root/scripts/lean.sh" build acorn-gates >&2

gates_bin="$repo_root/lean/.lake/build/bin/acorn-gates"
if [[ -L "$gates_bin" || ! -f "$gates_bin" || ! -x "$gates_bin" ]]; then
  fail "acorn-gates binary is missing or non-regular: $gates_bin"
fi

cd -- "$repo_root/lean"
exec env LAKE_ARTIFACT_CACHE=false "$gates_bin" artifact-cache "${forward_args[@]}"
