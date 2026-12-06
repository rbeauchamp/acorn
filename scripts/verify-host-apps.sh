#!/bin/bash
# Verify optional host applications (AcornViewer and AcornMicroduck) and their
# deferred boundary, native, ownership, viewer-document, intent, Regula, and
# zero-comment checks across all tracked lean/ modules.
set -euo pipefail

unset REGULA_FULL REGULA_PROOF
export LAKE_ARTIFACT_CACHE=false
export PATH="${ELAN_HOME:-$HOME/.elan}/bin:/opt/homebrew/bin:/usr/local/bin:$PATH"

if command -v gtimeout >/dev/null 2>&1; then
  timeout_command=gtimeout
elif command -v timeout >/dev/null 2>&1; then
  timeout_command=timeout
else
  echo "host-app verification requires GNU coreutils timeout (macOS: brew install coreutils)" >&2
  exit 127
fi

# Invoked by the supervised child Bash through its exported definition.
# shellcheck disable=SC2329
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
export -f admit_tracked_helper

# Invoked by the supervised child Bash through its exported definition.
# shellcheck disable=SC2329
verify_host_apps_no_comments() {
  local nc_pin='lean/no-comments.pin'
  local nc_line1 nc_line2 nc_line3 nc_version nc_darwin nc_linux nc_sha256
  local nc_bin actual_sha nc_dir nc_cfg
  [[ -f "$nc_pin" && ! -L "$nc_pin" ]] || {
    echo "verify-host-apps: missing or non-regular pin file: $nc_pin" >&2
    return 1
  }
  {
    IFS= read -r nc_line1 &&
      IFS= read -r nc_line2 &&
      IFS= read -r nc_line3 &&
      ! IFS= read -r _
  } < "$nc_pin" || {
    echo "verify-host-apps: malformed pin file: $nc_pin" >&2
    return 1
  }
  nc_version="${nc_line1#VERSION=}"
  nc_darwin="${nc_line2#DARWIN_SHA256=}"
  nc_linux="${nc_line3#LINUX_SHA256=}"
  case "$(uname -s)-$(uname -m)" in
    Darwin-arm64) nc_sha256="$nc_darwin" ;;
    Linux-x86_64) nc_sha256="$nc_linux" ;;
    *)
      echo "verify-host-apps: unsupported platform for no-comments: $(uname -s)-$(uname -m)" >&2
      return 1 ;;
  esac
  nc_bin="lean/.lake/packages/.no-comments/${nc_version}/no-comments"
  [[ -f "$nc_bin" && ! -L "$nc_bin" ]] || {
    echo "verify-host-apps: missing provisioned no-comments binary: $nc_bin" >&2
    return 1
  }
  actual_sha=$(openssl dgst -sha256 -r "$nc_bin" | awk '{print $1}') || return 1
  [[ "$actual_sha" == "$nc_sha256" ]] || {
    echo "verify-host-apps: SHA-256 mismatch for $nc_bin" >&2
    return 1
  }
  nc_dir=$(mktemp -d "${TMPDIR:-/tmp}/acorn-host-nc.XXXXXX")
  nc_cfg="$nc_dir/no-comments-host-apps.json"
  cat > "$nc_cfg" <<'EOF'
{
  "workspaces": [
    {
      "dir": "lean",
      "lakeArgs": ["-f", "lakefile.lean", "--offline", "--no-cache"]
    },
    {
      "dir": "packages/acorn-contracts-exec",
      "lakeArgs": ["-f", "lakefile.toml", "--offline", "--no-cache"]
    },
    {
      "dir": "packages/acorn-contracts-verif",
      "lakeArgs": ["-f", "lakefile.toml", "--offline", "--no-cache"]
    },
    {
      "dir": "packages/acorn-worlds",
      "lakeArgs": ["-f", "lakefile.toml", "--offline", "--no-cache"]
    },
    {
      "dir": "packages/acorn-primitives",
      "lakeArgs": ["-f", "lakefile.toml", "--offline", "--no-cache"]
    },
    {
      "dir": "packages/acorn-agent-v2",
      "lakeArgs": ["-f", "lakefile.toml", "--offline", "--no-cache"]
    }
  ],
  "exclude": [
    {
      "prefix": "lean/AcornRung1Archive/",
      "reason": "Frozen non-default Rung-1 archive library (unbuilt in host-apps verification; zero-comment enforced by AcornBoundaryAudit)"
    },
    {
      "prefix": "templates/",
      "reason": "Standalone Layer-2 external candidate templates (zero-comment enforced by tracked-files.sh admit-no-comments during gate.sh and by verify-candidate.sh)"
    }
  ],
  "ratchet": "comment-ratchet.json"
}
EOF
  local nc_jobs cpus=4
  if command -v nproc >/dev/null 2>&1; then
    cpus=$(nproc 2>/dev/null || echo 4)
  elif command -v sysctl >/dev/null 2>&1; then
    cpus=$(sysctl -n hw.logicalcpu 2>/dev/null || echo 4)
  fi
  if [[ ! "$cpus" =~ ^[0-9]+$ ]] || (( cpus < 1 )); then
    cpus=4
  fi
  nc_jobs=$((cpus - 1))
  if (( nc_jobs < 1 )); then
    nc_jobs=1
  elif (( nc_jobs > 6 )); then
    nc_jobs=6
  fi
  local -a nc_args=(check --jobs "$nc_jobs" --config "$nc_cfg")
  if [[ -n "${ACORN_BASE_REF:-}" ]]; then
    nc_args+=(--base-ref "$ACORN_BASE_REF")
  fi
  local status=0
  "$nc_bin" "${nc_args[@]}" || status=$?
  rm -rf "$nc_dir"
  return "$status"
}
export -f verify_host_apps_no_comments

# Invoked by the supervised child Bash through its exported definition.
# shellcheck disable=SC2329
acorn_verify_host_apps() {
  if [[ $("$2" --version) != *"GNU coreutils"* ]]; then
    echo "host-app verification requires GNU coreutils timeout" >&2
    exit 127
  fi
  cd "$(dirname "$1")/.."
  admit_tracked_helper . 1 || {
    echo "verify-host-apps.sh: scripts/tracked-files.sh failed pre-execution Git admission" >&2
    exit 1
  }
  ./scripts/tracked-files.sh admit-file --clean . \
    scripts/tracked-files.sh scripts/verify-host-apps.sh scripts/lean.sh \
    scripts/shellcheck.sh scripts/shellcheck.pin lean/no-comments.pin comment-ratchet.json
  ./scripts/tracked-files.sh sync-config --clean --for-regula --admit-manifest .
  git diff --check
  git diff --cached --check
  ./scripts/shellcheck.sh check scripts/verify-host-apps.sh scripts/tracked-files.sh scripts/lean.sh
  ./scripts/lean.sh build --wfail AcornViewer acorn-viewer AcornMicroduck microduck-host
  ./scripts/lean.sh exe acorn-gates host-apps
  verify_host_apps_no_comments
}
export -f acorn_verify_host_apps

exec "$timeout_command" --signal=KILL 1200s \
  bash -c 'set -euo pipefail; acorn_verify_host_apps "$@"' bash "$0" "$timeout_command"
