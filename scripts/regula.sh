#!/bin/bash
# The Regula audit: Regula v0.17.4's proof verdict (single-process or sharded via REGULA_SHARD
# and REGULA_RECEIPT_OUT) on the package in lean/, by the route that the release publishes
# (its README and specification/README.md at the tag, "What a pass means", "Sharded proof
# verdict", and "The named configurations"). Its two commands run in order on one build, each
# from the package's own directory with no option of Lake's and with REGULA_FULL and
# REGULA_PROOF unset: `lake build --wfail`, then `lake lint`. `lake lint` reads the build,
# replays the cone of the claim (or the requested s/K shard of declaration batches plus the
# full inductive/Quot spine) in Lean's kernel into an empty environment under finite replay
# bounds (`replayMaxHeartbeats := 50000000`, `replayMaxRecDepth := 65536`, shared
# `IO.CancelToken` sibling cancellation) and runs Regula's rules under the profile of the
# package's `lintDriverArgs`. It exits 0 for a pass, 1 for a fail and 2 for an incomplete run
# (RG2001, including kernel `deterministicTimeout` or `deepRecursion`), and its last line
# states the verdict.
#
# In unsharded mode (REGULA_SHARD and REGULA_RECEIPT_OUT both unset), the audit passes only
# when `lake lint` exits 0 and its last line is the exact proof verdict on lean/'s real path
# (`Regula.Closed.Verdict.proofLineOn`, lean/Regula/Verdict.lean at the tag). In sharded mode
# (both REGULA_SHARD=s/K and non-empty REGULA_RECEIPT_OUT set), the audit passes only when
# `lake lint` exits 0, writes a non-empty regular non-symlink receipt, and prints the exact
# shard pass line (`Regula.Closed.Verdict.shardLineOn`, incomplete without `verify_shards`).
# Any other exit, half-set shard variables, malformed shard spec, or unexpected last line fails.
#
# Regula states what that pass means: the proofs of the claimed modules are sound and use only
# axioms that the profile allows, for a project that places no file or code aimed at the checker
# or the toolchain (and under Assumption.shardTransport when sharded across verify_shards). That
# a project is not aimed at them is an assumption about the project, which Acorn makes of itself
# and which no check here establishes. Regula's full verdict needs no such assumption, and Acorn
# cannot get it: Acorn has dependencies and imports Mathlib (docs/verification.md#regula-audit).
set -euo pipefail
caller_pwd=$(pwd -P)
repo_root=$(cd "$(dirname "$0")/.." && pwd -P)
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

admit_tracked_helper "$repo_root" 1 || {
  echo "regula: scripts/tracked-files.sh failed pre-execution Git admission" >&2
  exit 1
}
"$repo_root/scripts/tracked-files.sh" admit-file --clean "$repo_root" scripts/tracked-files.sh scripts/regula.sh
"$repo_root/scripts/tracked-files.sh" sync-config --clean --for-regula --admit-manifest "$repo_root"
# With REGULA_FULL or REGULA_PROOF set, `lake lint` dispatches outside the published route of
# the in-tree proof verdict.
unset REGULA_FULL REGULA_PROOF

shard_mode=0
shard_idx=''
shard_count=''
if [[ -n "${REGULA_SHARD+x}" || -n "${REGULA_RECEIPT_OUT+x}" ]]; then
  if [[ -z "${REGULA_SHARD+x}" || -z "${REGULA_RECEIPT_OUT+x}" ]]; then
    echo "Regula audit: REGULA_SHARD and REGULA_RECEIPT_OUT must either both be set or both be unset" >&2
    exit 1
  fi
  if [[ ! "$REGULA_SHARD" =~ ^(0|[1-9][0-9]*)/([1-9][0-9]*)$ ]]; then
    echo "Regula audit: malformed REGULA_SHARD (expected s/K with 0 <= s < K <= 1024): $REGULA_SHARD" >&2
    exit 1
  fi
  shard_idx="${BASH_REMATCH[1]}"
  shard_count="${BASH_REMATCH[2]}"
  if (( ${#shard_idx} > 4 || ${#shard_count} > 4 || shard_count < 1 || shard_count > 1024 || shard_idx >= shard_count )); then
    echo "Regula audit: out-of-range REGULA_SHARD (expected 0 <= s < K <= 1024): $REGULA_SHARD" >&2
    exit 1
  fi
  if [[ -z "$REGULA_RECEIPT_OUT" ]]; then
    echo "Regula audit: REGULA_RECEIPT_OUT must be non-empty when REGULA_SHARD is set" >&2
    exit 1
  fi
  receipt_out="$REGULA_RECEIPT_OUT"
  if [[ "$receipt_out" != /* ]]; then
    receipt_out="$caller_pwd/$receipt_out"
  fi
  if [[ -L "$receipt_out" || ( -e "$receipt_out" && ! -f "$receipt_out" ) ]]; then
    echo "Regula audit: refusing symlink or non-regular REGULA_RECEIPT_OUT: $receipt_out" >&2
    exit 1
  fi
  export REGULA_SHARD="${shard_idx}/${shard_count}"
  export REGULA_RECEIPT_OUT="$receipt_out"
  shard_mode=1
fi

cd "$repo_root/lean"
# Acorn's verification keeps Lake's artifact cache off.
export LAKE_ARTIFACT_CACHE=false

cleanup_reports=()
# Invoked by the EXIT trap; older ShellCheck does not trace trap callbacks.
# shellcheck disable=SC2317,SC2329
cleanup_regula() {
  local f
  if (( ${#cleanup_reports[@]} > 0 )); then
    for f in "${cleanup_reports[@]}"; do
      [[ -n "$f" ]] && rm -f "$f"
    done
  fi
}
trap cleanup_regula EXIT

admit_local_pkg_dir() {
  local pkg="$1" out_var="$2" pkgs_dir="$repo_root/packages" pkg_dir="$repo_root/packages/$1" real_pkgs real_pkg
  [[ ! -L "$pkgs_dir" && -d "$pkgs_dir" ]] || {
    echo "Regula audit: packages root is not a real directory: $pkgs_dir" >&2
    exit 1
  }
  real_pkgs=$(cd "$pkgs_dir" && pwd -P) || {
    echo "Regula audit: failed to resolve packages root: $pkgs_dir" >&2
    exit 1
  }
  [[ "$real_pkgs" == "$repo_root/packages" ]] || {
    echo "Regula audit: packages root resolves outside repository: $real_pkgs" >&2
    exit 1
  }
  [[ ! -L "$pkg_dir" && -d "$pkg_dir" ]] || {
    echo "Regula audit: local workspace package is not a real directory: $pkg_dir" >&2
    exit 1
  }
  real_pkg=$(cd "$pkg_dir" && pwd -P) || {
    echo "Regula audit: failed to resolve local workspace package: $pkg_dir" >&2
    exit 1
  }
  [[ "$real_pkg" == "$real_pkgs/$pkg" ]] || {
    echo "Regula audit: local workspace package resolves outside packages/: $real_pkg" >&2
    exit 1
  }
  if [[ -e "$real_pkg/.git" || -L "$real_pkg/.git" ]]; then
    echo "Regula audit: local workspace package must not contain nested .git: $real_pkg" >&2
    exit 1
  fi
  if [[ -L "$real_pkg/lakefile.toml" || ! -f "$real_pkg/lakefile.toml" ]]; then
    echo "Regula audit: missing or non-regular lakefile.toml in $real_pkg" >&2
    exit 1
  fi
  if [[ -e "$real_pkg/lakefile.lean" || -L "$real_pkg/lakefile.lean" ]]; then
    echo "Regula audit: unexpected lakefile.lean shadowing lakefile.toml in $real_pkg" >&2
    exit 1
  fi
  printf -v "$out_var" '%s' "$real_pkg"
}

audit_full_package() {
  local pkg="$1" pkg_real='' regula_dir="$repo_root/lean/.lake/packages/regula" real_regula pkg_report pkg_status=0 pkg_verdict pkg_expected toolchain_raw lean_version
  admit_local_pkg_dir "$pkg" pkg_real
  if [[ -L "$pkg_real/lean-toolchain" || ! -f "$pkg_real/lean-toolchain" ]]; then
    echo "Regula audit: missing or non-regular lean-toolchain in $pkg_real" >&2
    exit 1
  fi
  toolchain_raw=$(<"$pkg_real/lean-toolchain")
  toolchain_raw="${toolchain_raw%$'\r'}"
  if [[ ! "$toolchain_raw" =~ ^leanprover/lean4:v([0-9]+\.[0-9]+\.[0-9]+(-rc[0-9]+)?)$ ]]; then
    echo "Regula audit: unsupported lean-toolchain in $pkg_real: $toolchain_raw" >&2
    exit 1
  fi
  lean_version="${BASH_REMATCH[1]}"
  [[ ! -L "$regula_dir" && -d "$regula_dir" ]] || {
    echo "Regula audit: missing or non-directory Regula checkout: $regula_dir" >&2
    exit 1
  }
  real_regula=$(cd "$regula_dir" && pwd -P) || {
    echo "Regula audit: failed to resolve Regula checkout: $regula_dir" >&2
    exit 1
  }
  [[ "$real_regula" == "$repo_root/lean/.lake/packages/regula" ]] || {
    echo "Regula audit: Regula checkout resolves outside lean/.lake/packages: $real_regula" >&2
    exit 1
  }
  pkg_report=$(mktemp)
  cleanup_reports+=("$pkg_report")
  (
    cd "$real_regula"
    unset REGULA_PROOF REGULA_SHARD REGULA_RECEIPT_OUT
    LAKE_ARTIFACT_CACHE=false REGULA_FULL="$pkg_real" lake exe lint standard-logical
  ) > "$pkg_report" || pkg_status=$?
  cat "$pkg_report"
  pkg_verdict=$(tail -n 1 "$pkg_report")
  pkg_expected="regula: full verdict: pass, under the hypotheses H1 to H5 and the trusted base of its specification, at Lean ${lean_version}, on ${pkg_real}"
  if [[ "$pkg_status" != 0 || "$pkg_verdict" != "$pkg_expected" ]]; then
    echo "Regula audit: REGULA_FULL on $pkg_real exited $pkg_status with the last line: $pkg_verdict" >&2
    exit 1
  fi
  echo "Regula audit: Regula's full verdict passes on $pkg_real"
}

audit_proof_package() {
  local pkg="$1" pkg_real='' pkg_report pkg_status=0 pkg_verdict pkg_expected
  admit_local_pkg_dir "$pkg" pkg_real
  (
    cd "$pkg_real"
    unset REGULA_FULL REGULA_PROOF REGULA_SHARD REGULA_RECEIPT_OUT
    LAKE_ARTIFACT_CACHE=false lake build --wfail
  )
  pkg_report=$(mktemp)
  cleanup_reports+=("$pkg_report")
  (
    cd "$pkg_real"
    unset REGULA_FULL REGULA_PROOF REGULA_SHARD REGULA_RECEIPT_OUT
    LAKE_ARTIFACT_CACHE=false lake lint
  ) > "$pkg_report" || pkg_status=$?
  cat "$pkg_report"
  pkg_verdict=$(tail -n 1 "$pkg_report")
  pkg_expected="regula: proof verdict: pass, which says nothing about what ran during the build, on ${pkg_real}"
  if [[ "$pkg_status" != 0 || "$pkg_verdict" != "$pkg_expected" ]]; then
    echo "Regula audit: lake lint on $pkg_real exited $pkg_status with the last line: $pkg_verdict" >&2
    exit 1
  fi
  echo "Regula audit: Regula's proof verdict passes on $pkg_real"
}

if [[ "$shard_mode" == 0 || ( "$shard_mode" == 1 && "$shard_idx" == 0 ) ]] && { [[ -e "$repo_root/packages" || -L "$repo_root/packages" ]]; }; then
  [[ ! -L "$repo_root/packages" && -d "$repo_root/packages" ]] || {
    echo "Regula audit: packages root is not a real directory: $repo_root/packages" >&2
    exit 1
  }
  if [[ -e "$repo_root/packages/acorn-contracts-exec" || -L "$repo_root/packages/acorn-contracts-exec" ]]; then
    audit_full_package acorn-contracts-exec
  fi
  for pkg in acorn-contracts-verif acorn-worlds acorn-primitives acorn-agent-v2; do
    if [[ -e "$repo_root/packages/$pkg" || -L "$repo_root/packages/$pkg" ]]; then
      audit_proof_package "$pkg"
    fi
  done
fi

lake build --wfail

report=$(mktemp)
cleanup_reports+=("$report")
status=0
lake lint > "$report" || status=$?
cat "$report"

verdict=$(tail -n 1 "$report")
if [[ "$shard_mode" == 1 ]]; then
  expected="regula: proof shard ${shard_idx}/${shard_count}: pass, incomplete without verify_shards, on $(pwd -P)"
  if [[ "$status" != 0 || "$verdict" != "$expected" ]]; then
    echo "Regula audit: lake lint (shard ${shard_idx}/${shard_count}) exited $status with the last line: $verdict" >&2
    exit 1
  fi
  if [[ -L "$REGULA_RECEIPT_OUT" || ! -f "$REGULA_RECEIPT_OUT" || ! -s "$REGULA_RECEIPT_OUT" ]]; then
    echo "Regula audit: missing, empty, or non-regular shard receipt: $REGULA_RECEIPT_OUT" >&2
    exit 1
  fi
  echo "Regula audit: Regula's proof shard ${shard_idx}/${shard_count} passes on $(pwd -P) (incomplete without verify_shards)"
else
  expected="regula: proof verdict: pass, which says nothing about what ran during the build, on $(pwd -P)"
  if [[ "$status" != 0 || "$verdict" != "$expected" ]]; then
    echo "Regula audit: lake lint exited $status with the last line: $verdict" >&2
    exit 1
  fi
  echo "Regula audit: Regula's proof verdict passes on $(pwd -P)"
fi
