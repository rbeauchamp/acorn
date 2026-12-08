#!/bin/bash
# Prepare the pinned application and supervise one local viewer launch.
set -euo pipefail
umask 077

usage() {
  cat <<'HELP'
Usage: ./scripts/start.sh [--no-browser] [--prepare-only] [--install-deps] [--run-dir DIR] [--port N]

With no options, prepare and build Acorn, open the browser, and start or resume
the continuous agent. The viewer starts the agent only on an explicit request;
this launcher passes it (--start). Stop in the viewer, or press Ctrl-C here to finish the
current attempt and close the viewer. Saved learner state stays in acorn-run/.

--help and --prepare-only stop before the launch. In work on a change to
Acorn, no step starts the agent or one of its learners unless the owner's
authorization for that run is stated in the change's intent, and a launch is
not among the invocations that may be driven without it (CONTRIBUTING.md,
"Running a program").

  --no-browser    Print the viewer URL without opening a browser.
  --prepare-only  Prepare prerequisites and build, without starting a run.
  --install-deps  Allow installing missing OS packages and pinned elan without prompting.
  --run-dir DIR   Use another run directory (relative paths use the repo root).
  --port N        Use a specific port; the default selects an available port.
                  N is the digits 0 to 9 with an optional leading +, below 65536;
                  the viewer admits it, as it admits every Acorn command-line number.
HELP
}

fail() { printf 'Acorn: %s\n' "$*" >&2; exit 1; }
root=$(cd "$(dirname "$0")/.." && pwd -P)
run_dir="$root/acorn-run"
port=0
open_browser=1
prepare_only=0
install_deps=0
while [[ $# -gt 0 ]]; do
  case "$1" in
    --help|-h) usage; exit 0 ;;
    --no-browser) open_browser=0; shift ;;
    --prepare-only) prepare_only=1; shift ;;
    --install-deps) install_deps=1; shift ;;
    --run-dir|--port)
      [[ $# -ge 2 && -n "$2" && "$2" != --* ]] || fail "$1 needs a value."
      if [[ "$1" == --run-dir ]]; then run_dir=$2; else port=$2; fi
      shift 2 ;;
    *) fail "Unknown option $1. ./scripts/start.sh --help lists the options." ;;
  esac
done
[[ $EUID -ne 0 ]] || fail 'This script runs as your normal user, without sudo.'
cd "$root"

# This lock spans preparation and execution and survives whole-run Clear.
# A crash leaves a visible lock; an uncertain owner is never silently displaced.
lock="$root/.acorn-launch"
if ! mkdir "$lock" 2>/dev/null; then
  fail "Another launcher is active, or an interrupted launch left $lock. Use the original terminal; see docs/verification.md for interrupted-launch recovery."
fi
printf '%s\n' "$$" > "$lock/pid"
viewer_pid=
control_open=0
stopping=0
elan_scratch=
phase='preparation'

request_stop() {
  if [[ "$stopping" == 0 ]]; then
    stopping=1
    printf '\nStopping Acorn; finishing the current attempt and checkpoint before closing…\n'
    printf 'stop\n' >&3
  fi
}

# Invoked by the EXIT trap; older ShellCheck does not trace trap callbacks.
# shellcheck disable=SC2317,SC2329
cleanup() {
  local status=$?
  trap - EXIT
  if [[ -n "$viewer_pid" ]] && kill -0 "$viewer_pid" 2>/dev/null; then
    request_stop
    while kill -0 "$viewer_pid" 2>/dev/null; do wait "$viewer_pid" || true; done
  fi
  if [[ "$control_open" == 1 ]]; then exec 3>&-; fi
  if [[ -n "$elan_scratch" ]]; then
    rm -rf -- "$elan_scratch"
    elan_scratch=''
  fi
  rm -f "$lock/control" "$lock/pid"
  rmdir "$lock"
  if [[ "$status" -ne 0 ]]; then
    printf 'Acorn stopped during %s; the diagnostic is above. In work on a change to Acorn, CONTRIBUTING.md ("Running a program") states the conditions for running this launcher again.\n' "$phase" >&2
  fi
  exit "$status"
}
# Invoked by the INT/TERM traps; older ShellCheck does not trace trap callbacks.
# shellcheck disable=SC2317,SC2329
on_signal() {
  if [[ -n "$viewer_pid" ]]; then request_stop; else exit 130; fi
}
trap cleanup EXIT
trap on_signal INT TERM

export PATH="${ELAN_HOME:-$HOME/.elan}/bin:/opt/homebrew/bin:/usr/local/bin:$PATH"

confirm_install_deps() {
  local action="$1"
  local reply=''
  if [[ "$install_deps" == 1 ]]; then
    return 0
  fi
  if [[ ! -t 0 || ! -t 2 ]]; then
    fail "Missing prerequisites require consent to ${action}. Install them manually, run interactively, or re-run with --install-deps."
  fi
  printf 'Acorn needs to %s.\n' "$action" >&2
  printf 'Proceed? [y/N] ' >&2
  IFS= read -r reply || reply=''
  case "$reply" in
    [yY]|[yY][eE][sS]) return 0 ;;
    *) fail "Refused to ${action}. Install the missing prerequisites manually or re-run with --install-deps." ;;
  esac
}

verify_sha256() {
  local expected="$1" file="$2" actual=''
  [[ -f "$file" && ! -L "$file" ]] || return 1
  if ! command -v openssl >/dev/null 2>&1; then
    fail 'OpenSSL is unavailable for SHA-256 verification.'
  fi
  actual=$(openssl dgst -sha256 -r "$file" | awk '{print $1}') || return 1
  [[ "$actual" =~ ^[0-9a-f]{64}$ && "$actual" == "$expected" ]]
}

admit_tracked_helper() {
  local repo_root="$1" top prefix real_root real_top
  local rec='' line meta path mode oid stage extra count=0
  local helper='scripts/tracked-files.sh'
  [[ -n "$repo_root" && ! -L "$repo_root" && -d "$repo_root" &&
    ! -L "$repo_root/scripts" && -d "$repo_root/scripts" &&
    ! -L "$repo_root/$helper" && -f "$repo_root/$helper" && -x "$repo_root/$helper" ]] || return 1
  top=$(git --no-optional-locks -C "$repo_root" rev-parse --show-toplevel) || return 1
  prefix=$(git --no-optional-locks -C "$repo_root" rev-parse --show-prefix) || return 1
  [[ -n "$top" && -z "$prefix" ]] || return 1
  real_root=$(cd "$repo_root" && pwd -P) || return 1
  real_top=$(cd "$top" && pwd -P) || return 1
  [[ "$real_root" == "$real_top" ]] || return 1
  while IFS= read -r -d '' line; do
    rec="$line"
    count=$((count + 1))
  done < <(git --no-optional-locks --literal-pathspecs -C "$repo_root" -c core.quotePath=false ls-files --stage -z -- "$helper")
  (( count == 1 )) || return 1
  meta="${rec%%$'\t'*}"
  path="${rec#*$'\t'}"
  IFS=' ' read -r mode oid stage extra <<< "$meta"
  [[ "$meta" != "$rec" && -z "${extra:-}" && "$path" == "$helper" &&
    "$stage" == "0" && ( "$mode" == "100644" || "$mode" == "100755" ) &&
    "$oid" =~ ^[0-9a-f]{40}([0-9a-f]{24})?$ ]] || return 1
}

# Dependency checkouts hold a symbolic link as a plain file holding its target (Git's
# core.symlinks), so lean/.lake/packages holds only directories and regular files.
dependency_git() {
  local n="${GIT_CONFIG_COUNT:-0}"
  [[ "$n" =~ ^(0|[1-9][0-9]*)$ ]] || fail "Invalid GIT_CONFIG_COUNT: $n."
  export GIT_CONFIG_COUNT=$((n + 1)) "GIT_CONFIG_KEY_$n=core.symlinks" "GIT_CONFIG_VALUE_$n=false"
}

install_pinned_elan_linux() {
  # Pinned elan release for x86_64 Linux, matching .github/workflows/verify.yml.
  local elan_version='4.2.4'
  local elan_sha256='42b94d4244e8353142c456ec0e4ca6528fd898a6c604d4059f494e706e431f63'
  local arch url tool archive extract_dir installer version
  arch=$(uname -m)
  [[ "$arch" == 'x86_64' ]] ||
    fail "Automatic Linux elan installation supports x86_64 only (found $arch); install elan ${elan_version} manually and re-run ./scripts/start.sh."
  url="https://github.com/leanprover/elan/releases/download/v${elan_version}/elan-x86_64-unknown-linux-gnu.tar.gz"
  confirm_install_deps "download and install SHA-256-pinned elan v${elan_version} (${url})"
  for tool in curl openssl tar; do
    command -v "$tool" >/dev/null 2>&1 || fail "Required tool is unavailable for pinned elan setup: $tool."
  done
  elan_scratch=$(mktemp -d "$lock/elan.XXXXXX")
  archive="$elan_scratch/elan.tar.gz"
  extract_dir="$elan_scratch/extract"
  curl --fail --silent --show-error --location --proto '=https' --tlsv1.2 \
    --connect-timeout 10 --max-time 30 --retry 2 --retry-delay 2 --retry-max-time 60 \
    --output "$archive" "$url"
  verify_sha256 "$elan_sha256" "$archive" ||
    fail "Downloaded elan v${elan_version} archive failed SHA-256 verification."
  mkdir -p "$extract_dir"
  tar -xzf "$archive" -C "$extract_dir" elan-init
  installer="$extract_dir/elan-init"
  [[ ! -L "$installer" && -f "$installer" ]] ||
    fail 'Extracted elan-init is missing or not a regular file.'
  chmod 755 "$installer"
  "$installer" -y --no-modify-path --default-toolchain none
  rm -rf -- "$elan_scratch"
  elan_scratch=''
  command -v elan >/dev/null 2>&1 || fail 'elan is unavailable after installation.'
  version=$(elan --version)
  [[ "$version" == "elan ${elan_version} "* ]] ||
    fail "elan is not the pinned release ${elan_version} (found: ${version})."
}

install_macos() {
  # A usable installed CLT is sufficient even when an unrelated Xcode selection
  # is unavailable; the selection below is local to this launch, never global.
  if ! xcrun --find clang >/dev/null 2>&1 || ! git --version >/dev/null 2>&1; then
    if [[ -x /Library/Developer/CommandLineTools/usr/bin/clang ]]; then
      export DEVELOPER_DIR=/Library/Developer/CommandLineTools
      export SDKROOT=/Library/Developer/CommandLineTools/SDKs/MacOSX.sdk
      export PATH="$DEVELOPER_DIR/usr/bin:$PATH"
    else
      confirm_install_deps 'request macOS Command Line Tools installation via: xcode-select --install'
      xcode-select --install || true
      fail 'The macOS command-line tools are not installed, and their installation has been requested; the launcher goes no further until they are. In work on a change to Acorn, CONTRIBUTING.md ("Running a program") states the conditions for running this launcher again.'
    fi
  fi
  command -v brew >/dev/null 2>&1 ||
    fail 'Homebrew is not installed. Install Homebrew via its official installer (https://brew.sh), then re-run ./scripts/start.sh.'
  local packages=()
  command -v elan >/dev/null 2>&1 || packages+=(elan)
  command -v gtimeout >/dev/null 2>&1 || packages+=(coreutils)
  local openssl_prefix
  openssl_prefix=$(brew --prefix openssl@3)
  [[ -x "$openssl_prefix/bin/openssl" ]] || packages+=(openssl@3)
  if [[ ${#packages[@]} -gt 0 ]]; then
    confirm_install_deps "install Homebrew packages via: brew install ${packages[*]}"
    brew install "${packages[@]}"
  fi
  export PATH="$openssl_prefix/bin:$PATH"
}

install_linux() {
  command -v apt-get >/dev/null 2>&1 || fail 'Automatic Linux setup supports Ubuntu/Debian with apt-get; see docs/verification.md.'
  local packages=() package
  for package in build-essential curl git libgmp-dev openssl coreutils; do
    if [[ $(dpkg-query -W -f='${Status}' "$package" 2>/dev/null || true) != 'install ok installed' ]]; then
      packages+=("$package")
    fi
  done
  if [[ "$open_browser" == 1 ]] && ! command -v xdg-open >/dev/null 2>&1; then packages+=(xdg-utils); fi
  if [[ ${#packages[@]} -gt 0 ]]; then
    confirm_install_deps "install Ubuntu/Debian packages via: sudo apt-get update && sudo apt-get install -y ${packages[*]}"
    command -v sudo >/dev/null 2>&1 || fail "sudo is required to install missing packages (${packages[*]})."
    printf 'Installing required system packages; sudo may ask for your password.\n'
    sudo apt-get update
    sudo apt-get install -y "${packages[@]}"
  fi
  if ! command -v elan >/dev/null 2>&1; then
    install_pinned_elan_linux
  fi
}

printf 'Preparing Acorn…\n'
case "$(uname -s)" in
  Darwin) install_macos ;;
  Linux) install_linux ;;
  *) fail 'This launcher supports macOS and Ubuntu/Debian Linux.' ;;
esac
for tool in git curl cc openssl tar elan lean lake; do
  command -v "$tool" >/dev/null 2>&1 || fail "Required tool is unavailable: $tool."
done
git --version >/dev/null

admit_tracked_helper "$root" ||
  fail 'scripts/tracked-files.sh failed pre-execution Git admission.'
"$root/scripts/tracked-files.sh" admit-file "$root" \
  scripts/tracked-files.sh scripts/lean.sh scripts/shellcheck.sh scripts/shellcheck.pin \
  lean/lean-toolchain lean/lakefile.lean lean/lake-manifest.json
[[ ! -e "$root/lean/lakefile.toml" && ! -L "$root/lean/lakefile.toml" ]] ||
  fail 'Unexpected lean/lakefile.toml shadowing lean/lakefile.lean.'

# Elan selects lean-toolchain without changing the user's global default.
# The existing offline bootstrap admits locally provisioned dependencies.
acorn_toolchain=$(cat lean/lean-toolchain)
[[ -n "$acorn_toolchain" && "$acorn_toolchain" != *$'\n'* && "$acorn_toolchain" != -* ]] ||
  fail 'Malformed lean/lean-toolchain.'
export ELAN_TOOLCHAIN="$acorn_toolchain"
elan run --install "$acorn_toolchain" lean --version
"$root/scripts/tracked-files.sh" sync-config --admit-manifest "$root"
dependency_status=0
./scripts/lean.sh provision-status || dependency_status=$?
case "$dependency_status" in
  0) ;;
  2)
    printf 'Downloading the pinned Lean, Mathlib, Regula and lean-intent dependencies (first run needs network access)…\n'
    # The upstream cache can omit modules; Lake compiles only those it lacks.
    # lean-intent and Regula publish no cache, so the modules the intent bridge and the gate's
    # intent-check import are built here, with the native objects intent-check links and the
    # Regula modules the decision registries and AcornTools.Theorems import with their native objects.
    (
      descriptor_limit=$(ulimit -Sn)
      hard_limit=$(ulimit -Hn)
      if [[ "$descriptor_limit" =~ ^[0-9]+$ ]] && (( descriptor_limit < 4096 )); then
        if [[ "$hard_limit" == unlimited ]] || { [[ "$hard_limit" =~ ^[0-9]+$ ]] && (( hard_limit >= 4096 )); }; then
          ulimit -Sn 4096
        elif [[ "$hard_limit" =~ ^[0-9]+$ ]] && (( hard_limit > descriptor_limit )); then
          ulimit -Sn "$hard_limit"
        fi
      fi
      dependency_git
      cd lean
      lake -f lakefile.lean exe cache get
      lake -f lakefile.lean build Mathlib regulaInterface leanIntentBridge leanIntentNative
    )
    "$root/scripts/tracked-files.sh" sync-config --admit-manifest "$root"
    ./scripts/lean.sh provision-status ;;
  *) fail 'Dependency admission failed; the diagnostic above must be resolved before provisioning.' ;;
esac
[[ ! -L "$root/scripts" && -d "$root/scripts" && ! -L "$root/scripts/shellcheck.sh" && -f "$root/scripts/shellcheck.sh" && -x "$root/scripts/shellcheck.sh" ]] ||
  fail 'Missing or non-executable ShellCheck helper: scripts/shellcheck.sh'
"$root/scripts/shellcheck.sh" provision
phase='build'
printf 'Building Acorn (subsequent launches reuse unchanged build outputs)…\n'
./scripts/lean.sh build acorn-viewer
if [[ "$prepare_only" == 1 ]]; then
  printf 'Acorn is built. ./scripts/start.sh launches it. In work on a change to Acorn, CONTRIBUTING.md ("Running a program") states the conditions for a launch.\n'
  exit 0
fi

phase='viewer startup or execution'
arguments=(--research-profile ranked --start --control-stdin --port "$port" --run-dir "$run_dir")
if [[ "$open_browser" == 1 ]]; then arguments+=(--open-browser); fi
mkfifo "$lock/control"
# The parent keeps a writer while the native scoped reader owns shutdown.
exec 3<>"$lock/control"
control_open=1
printf '\nStarting Acorn. Use Stop in the browser, or Ctrl-C here to stop and close.\n'
interrupted=0
trap 'interrupted=1' INT TERM
(
  # Terminal interrupts belong to the launcher. The viewer and its descendants
  # receive the cooperative request through stdin instead of group SIGINT.
  trap '' INT
  exec lean/.lake/build/bin/acorn-viewer "${arguments[@]}" < "$lock/control" 3>&-
) &
viewer_pid=$!
trap on_signal INT TERM
if [[ "$interrupted" == 1 ]]; then request_stop; fi
status=0
while :; do
  wait "$viewer_pid" && status=0 || status=$?
  if ! kill -0 "$viewer_pid" 2>/dev/null; then break; fi
done
wait "$viewer_pid" && status=0 || status=$?
viewer_pid=
exit "$status"
