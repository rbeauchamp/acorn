#!/bin/bash
set -euo pipefail

cleanup_paths=()
LOCAL_WORKSPACE_PACKAGES=(
  acorn-contracts-exec
  acorn-contracts-verif
  acorn-worlds
  acorn-primitives
  acorn-agent-v2
)
# Invoked by the EXIT trap; older ShellCheck does not trace trap callbacks.
# shellcheck disable=SC2317,SC2329
cleanup_temps() {
  local p
  if (( ${#cleanup_paths[@]} > 0 )); then
    for p in "${cleanup_paths[@]}"; do
      [[ -n "$p" ]] && rm -rf "$p"
    done
  fi
}
trap cleanup_temps EXIT

fail() {
  echo "tracked-files: $1" >&2
  exit 1
}

verify_git_dir() {
  local dir="$1" expected_prefix="$2" require_clean="${3:-0}" top prefix_dir expected_path real_dir real_expected tmp line
  [[ -n "$dir" && ! -L "$dir" && -d "$dir" ]] || fail "expected real directory: $dir"
  top=$(git --no-optional-locks -C "$dir" rev-parse --show-toplevel) || fail "not a git repository: $dir"
  prefix_dir=$(git --no-optional-locks -C "$dir" rev-parse --show-prefix) || fail "git rev-parse --show-prefix failed: $dir"
  [[ -n "$top" && "$prefix_dir" == "$expected_prefix" ]] ||
    fail "expected git prefix '$expected_prefix', got '$prefix_dir' in $dir"
  real_dir=$(cd "$dir" && pwd -P) || fail "failed to resolve directory: $dir"
  if [[ -z "$expected_prefix" ]]; then
    expected_path="$top"
  else
    expected_path="$top/${expected_prefix%/}"
  fi
  real_expected=$(cd "$expected_path" && pwd -P) || fail "failed to resolve expected git path: $expected_path"
  [[ "$real_dir" == "$real_expected" ]] || fail "git root mismatch for $dir"
  if [[ "$require_clean" == 1 ]]; then
    git --no-optional-locks -C "$top" rev-parse --verify -q HEAD >/dev/null ||
      fail "HEAD commit is unavailable in $top"
    git --no-optional-locks -C "$top" diff-index --cached --quiet --ignore-submodules=none HEAD -- ||
      fail "staged changes differ from HEAD; commit or revert tracked changes before verdict checks"
    git --no-optional-locks -C "$top" -c core.symlinks=true -c core.fsmonitor=false diff --no-ext-diff --no-textconv --quiet --ignore-submodules=none HEAD -- ||
      fail "working-copy tracked files differ from HEAD; commit or revert tracked changes before verdict checks"
    tmp=$(mktemp "${TMPDIR:-/tmp}/acorn-lsfiles-v.XXXXXX")
    cleanup_paths+=("$tmp")
    git --no-optional-locks -C "$top" -c core.quotePath=false ls-files -v -z > "$tmp" ||
      fail "git ls-files -v failed in $top"
    [[ -s "$tmp" ]] || fail "git ls-files -v returned no tracked files in $top"
    while IFS= read -r -d '' line; do
      [[ "$line" == "H "* ]] || fail "tracked entry has non-clean Git index flag: $line"
    done < "$tmp"
    rm -f "$tmp"
  fi
}

verify_repo_root() {
  verify_git_dir "$1" "" "${2:-0}"
}

check_rel_path() {
  local rel="$1"
  [[ -n "$rel" ]] || fail "empty tracked path"
  [[ "$rel" != /* && "$rel" != */ ]] || fail "unsupported leading/trailing slash in $rel"
  [[ "$rel" != :* && "$rel" != -* ]] || fail "unsupported path prefix in $rel"
  [[ "$rel" != *$'\n'* && "$rel" != *$'\r'* ]] || fail "newline in tracked path"
}

validate_stage_meta() {
  local meta="$1" label="$2" path="$3" mode oid stage extra
  IFS=' ' read -r mode oid stage extra <<< "$meta"
  [[ -z "${extra:-}" && "$stage" == "0" && ( "$mode" == "100644" || "$mode" == "100755" ) &&
    "$oid" =~ ^[0-9a-f]{40}([0-9a-f]{24})?$ ]] ||
    fail "unsupported tracked entry mode or stage in $label: $path"
}

validate_rel_entry() {
  local base_dir="$1" path="$2" label="$3" rest="$2" part cur=''
  [[ -n "$path" && "$path" != /* && "$path" != */ && "$path" != *$'\n'* && "$path" != *$'\r'* ]] ||
    fail "unsupported tracked path in $label: $path"
  while [[ "$rest" == */* ]]; do
    part="${rest%%/*}"
    rest="${rest#*/}"
    [[ -n "$part" && "$part" != "." && "$part" != ".." ]] ||
      fail "unsupported path component in $label/$path"
    cur="${cur:+$cur/}$part"
    case "$seen_dirs" in
      *$'\n'"$cur"$'\n'*) ;;
      *)
        [[ ! -L "$base_dir/$cur" && -d "$base_dir/$cur" ]] ||
          fail "non-directory ancestor in $label: $cur"
        seen_dirs="${seen_dirs}${cur}"$'\n'
        ;;
    esac
  done
  [[ -n "$rest" && "$rest" != "." && "$rest" != ".." ]] ||
    fail "unsupported path component in $label/$path"
  [[ ! -L "$base_dir/$path" && -f "$base_dir/$path" ]] ||
    fail "non-regular tracked entry in $label: $path"
}

admit_one_file() {
  local root="$1" rel="$2" tmp rec line meta path count=0 seen_dirs=$'\n'
  check_rel_path "$rel"
  validate_rel_entry "$root" "$rel" "repo"

  tmp=$(mktemp "${TMPDIR:-/tmp}/acorn-lsfiles.XXXXXX")
  cleanup_paths+=("$tmp")
  git --no-optional-locks --literal-pathspecs -C "$root" -c core.quotePath=false ls-files --stage -z -- "$rel" > "$tmp" ||
    fail "git ls-files failed for $rel"
  rec=''
  while IFS= read -r -d '' line; do
    rec="$line"
    count=$((count + 1))
  done < "$tmp"
  rm -f "$tmp"
  (( count == 1 )) || fail "path is not uniquely tracked: $rel"

  meta="${rec%%$'\t'*}"
  path="${rec#*$'\t'}"
  [[ "$meta" != "$rec" && "$path" == "$rel" ]] || fail "malformed git ls-files record for $rel"
  validate_stage_meta "$meta" "repo" "$rel"
}

admit_tracked_dir_prefix() {
  local root="$1" rel="$2" tmp line meta path rest="$2" part cur='' count=0 lean_count=0
  check_rel_path "$rel"
  while [[ "$rest" == */* ]]; do
    part="${rest%%/*}"
    rest="${rest#*/}"
    [[ -n "$part" && "$part" != "." && "$part" != ".." ]] ||
      fail "unsupported path component in repo/$rel"
    cur="${cur:+$cur/}$part"
    [[ ! -L "$root/$cur" && -d "$root/$cur" ]] ||
      fail "non-directory ancestor in repo: $cur"
  done
  [[ -n "$rest" && "$rest" != "." && "$rest" != ".." ]] ||
    fail "unsupported path component in repo/$rel"
  [[ ! -L "$root/$rel" && -d "$root/$rel" ]] ||
    fail "non-directory tracked prefix in repo: $rel"
  tmp=$(mktemp "${TMPDIR:-/tmp}/acorn-lsfiles-dir.XXXXXX")
  cleanup_paths+=("$tmp")
  git --no-optional-locks --literal-pathspecs -C "$root" -c core.quotePath=false ls-files --stage -z -- "$rel" > "$tmp" ||
    fail "git ls-files failed for $rel"
  while IFS= read -r -d '' line; do
    count=$((count + 1))
    meta="${line%%$'\t'*}"
    path="${line#*$'\t'}"
    [[ "$meta" != "$line" && "$path" == "$rel/"* ]] || fail "malformed git ls-files record for $rel"
    validate_stage_meta "$meta" "repo" "$path"
    if [[ "$path" == *.lean ]]; then
      lean_count=$((lean_count + 1))
    fi
  done < "$tmp"
  rm -f "$tmp"
  (( count > 0 && lean_count > 0 )) || fail "tracked directory prefix has no tracked Lean files: $rel"
}

admit_pkg_lake_containment() {
  local root="$1" pkg="$2" refuse_overrides="$3" check_packages="${4:-1}"
  local real_root pkg_dir real_pkg lake_dir real_lake pkgs_dir real_pkgs config_dir real_config sub real_sub sub_name f
  real_root=$(cd "$root" && pwd -P) || fail "failed to resolve repository root: $root"
  pkg_dir="$root/$pkg"
  [[ ! -L "$pkg_dir" && -d "$pkg_dir" ]] || fail "$pkg is not a real directory"
  real_pkg=$(cd "$pkg_dir" && pwd -P) || fail "failed to resolve $pkg directory"
  [[ "$real_pkg" == "$real_root/$pkg" ]] || fail "$pkg resolves outside workspace: $real_pkg"
  lake_dir="$pkg_dir/.lake"
  if [[ -L "$lake_dir" ]]; then
    fail "refusing symlinked .lake directory: $pkg/.lake"
  fi
  if [[ -e "$lake_dir" ]]; then
    [[ -d "$lake_dir" ]] || fail "refusing non-directory .lake path: $pkg/.lake"
    real_lake=$(cd "$lake_dir" && pwd -P) || fail "failed to resolve $pkg/.lake"
    [[ "$real_lake" == "$real_pkg/.lake" ]] || fail "$pkg/.lake resolves outside workspace: $real_lake"
    if [[ "$refuse_overrides" == 1 ]] && { [[ -e "$lake_dir/package-overrides.json" || -L "$lake_dir/package-overrides.json" ]]; }; then
      fail "unbound $pkg/.lake/package-overrides.json; remove the ambient override"
    fi
    for f in "$lake_dir/acorn-path-packages.json" "$lake_dir/acorn-tracked-modules.z"; do
      if [[ -L "$f" ]] || { [[ -e "$f" ]] && [[ ! -f "$f" ]]; }; then
        fail "non-regular cache file: $f"
      fi
    done
    if [[ "$check_packages" == 1 ]]; then
      pkgs_dir="$lake_dir/packages"
      if [[ -L "$pkgs_dir" ]]; then
        fail "refusing symlinked packages directory: $pkg/.lake/packages"
      fi
      if [[ -e "$pkgs_dir" ]]; then
        [[ -d "$pkgs_dir" ]] || fail "refusing non-directory packages path: $pkg/.lake/packages"
        real_pkgs=$(cd "$pkgs_dir" && pwd -P) || fail "failed to resolve $pkg/.lake/packages"
        [[ "$real_pkgs" == "$real_lake/packages" ]] || fail "$pkg/.lake/packages resolves outside workspace: $real_pkgs"
      fi
    fi
    config_dir="$lake_dir/config"
    if [[ -L "$config_dir" ]]; then
      fail "refusing symlinked Lake config cache: $pkg/.lake/config"
    fi
    if [[ -e "$config_dir" ]]; then
      [[ -d "$config_dir" ]] || fail "refusing non-directory Lake config cache: $pkg/.lake/config"
      real_config=$(cd "$config_dir" && pwd -P) || fail "failed to resolve $pkg/.lake/config"
      [[ "$real_config" == "$real_lake/config" ]] || fail "$pkg/.lake/config resolves outside workspace: $real_config"
      (
        shopt -s nullglob
        for sub in "$config_dir"/*; do
          sub_name="${sub##*/}"
          [[ "$sub_name" =~ ^[0-9]+$ ]] || continue
          [[ ! -L "$sub" && -d "$sub" ]] || {
            echo "tracked-files: non-directory package cache entry in $pkg/.lake/config: $sub" >&2
            exit 1
          }
          real_sub=$(cd "$sub" && pwd -P) || exit 1
          [[ "$real_sub" == "$real_config/$sub_name" ]] || {
            echo "tracked-files: Lake config entry resolves outside workspace: $sub" >&2
            exit 1
          }
          for f in "$sub/lakefile.olean" "$sub/lakefile.olean.trace" "$sub/lakefile.olean.lock"; do
            if [[ -L "$f" ]] || { [[ -e "$f" ]] && [[ ! -f "$f" ]]; }; then
              echo "tracked-files: non-regular Lake config cache destination: $f" >&2
              exit 1
            fi
          done
        done
      ) || exit 1
    fi
  fi
}

packages_root_present() {
  local root="$1" real_root real_pkgs entry entry_name allowed found
  if [[ ! -e "$root/packages" && ! -L "$root/packages" ]]; then
    return 1
  fi
  [[ ! -L "$root/packages" && -d "$root/packages" ]] ||
    fail "packages is not a real directory"
  real_root=$(cd "$root" && pwd -P) || fail "failed to resolve repository root: $root"
  real_pkgs=$(cd "$root/packages" && pwd -P) || fail "failed to resolve packages directory"
  [[ "$real_pkgs" == "$real_root/packages" ]] ||
    fail "packages resolves outside workspace: $real_pkgs"
  while IFS= read -r -d '' entry; do
    entry_name="${entry##*/}"
    found=0
    for allowed in "${LOCAL_WORKSPACE_PACKAGES[@]}"; do
      if [[ "$entry_name" == "$allowed" ]]; then
        found=1
        break
      fi
    done
    (( found == 1 )) || fail "unadmitted entry in packages/: $entry_name"
  done < <(
    shopt -s nullglob dotglob
    for entry in "$real_pkgs"/*; do
      printf '%s\0' "$entry"
    done
  )
  return 0
}

admit_lake_dirs() {
  local root="$1" require_clean="$2" workspace="$3" pkg
  verify_repo_root "$root" "$require_clean"
  case "$workspace" in
    lean)
      admit_pkg_lake_containment "$root" lean 1 1
      if packages_root_present "$root"; then
        for pkg in "${LOCAL_WORKSPACE_PACKAGES[@]}"; do
          if [[ -e "$root/packages/$pkg" || -L "$root/packages/$pkg" ]]; then
            admit_pkg_lake_containment "$root" "packages/$pkg" 1 1
          fi
        done
      fi ;;
    packages/acorn-contracts-exec|packages/acorn-contracts-verif|packages/acorn-worlds|packages/acorn-primitives|packages/acorn-agent-v2)
      packages_root_present "$root" || fail "missing local workspace root packages/ for $workspace"
      admit_pkg_lake_containment "$root" "$workspace" 1 1 ;;
    *)
      fail "unsupported workspace selector: $workspace" ;;
  esac
}

validate_tracked_subtree() {
  local base_dir="$1" label="$2" out_lean_stage="${3:-}" require_lean="${4:-1}" emit_paths="${5:-0}"
  local tmp out_paths='' line meta path seen_dirs=$'\n' count=0 lean_count=0
  tmp=$(mktemp "${TMPDIR:-/tmp}/acorn-subtree.XXXXXX")
  cleanup_paths+=("$tmp")
  git --no-optional-locks -C "$base_dir" -c core.quotePath=false ls-files --stage -z > "$tmp" ||
    fail "git ls-files failed in $label"
  [[ -s "$tmp" ]] || fail "git ls-files returned no tracked entries in $label"
  if [[ -n "$out_lean_stage" ]]; then
    : > "$out_lean_stage"
  fi
  if [[ "$emit_paths" == 1 ]]; then
    out_paths=$(mktemp "${TMPDIR:-/tmp}/acorn-paths.XXXXXX")
    cleanup_paths+=("$out_paths")
  fi
  while IFS= read -r -d '' line; do
    count=$((count + 1))
    meta="${line%%$'\t'*}"
    path="${line#*$'\t'}"
    [[ "$meta" != "$line" ]] || fail "malformed git ls-files record in $label"
    validate_stage_meta "$meta" "$label" "$path"
    validate_rel_entry "$base_dir" "$path" "$label"
    if [[ "$path" == *.lean ]]; then
      lean_count=$((lean_count + 1))
      if [[ -n "$out_lean_stage" ]]; then
        printf '%s\0' "$line" >> "$out_lean_stage"
      fi
    fi
    if [[ "$emit_paths" == 1 ]]; then
      printf '%s\0' "$path" >> "$out_paths"
    fi
  done < "$tmp"
  rm -f "$tmp"
  (( count > 0 )) || fail "no tracked entries in $label"
  if [[ "$require_lean" == 1 ]]; then
    (( lean_count > 0 )) || fail "no tracked Lean modules in $label"
  fi
  if [[ "$emit_paths" == 1 ]]; then
    cat "$out_paths"
    rm -f "$out_paths"
  fi
}

clean_acorn_config_cache() {
  local root="$1" pkg="$2" real_root config_dir sub idx trace olean work status=0 line expected_name=''
  local -a candidates
  case "$pkg" in
    lean)
      expected_name='acorn' ;;
    packages/acorn-contracts-exec|packages/acorn-contracts-verif|packages/acorn-worlds|packages/acorn-primitives|packages/acorn-agent-v2)
      expected_name="${pkg#packages/}" ;;
    *)
      fail "unsupported package selector for config cache cleanup: $pkg" ;;
  esac
  real_root=$(cd "$root" && pwd -P) || fail "failed to resolve repository root: $root"
  config_dir="$real_root/$pkg/.lake/config"
  [[ -d "$config_dir" && ! -L "$config_dir" ]] || return 0
  candidates=()
  while IFS= read -r -d '' sub; do
    idx="${sub##*/}"
    [[ "$idx" =~ ^[0-9]+$ ]] || continue
    trace="$sub/lakefile.olean.trace"
    [[ -f "$trace" && ! -L "$trace" ]] || continue
    candidates+=("$idx" "$trace")
  done < <(
    shopt -s nullglob
    for sub in "$config_dir"/*; do
      printf '%s\0' "$sub"
    done
  )
  (( ${#candidates[@]} > 0 )) || return 0
  work=$(mktemp -d "${TMPDIR:-/tmp}/acorn-trace-check.XXXXXX")
  cleanup_paths+=("$work")
  work=$(cd "$work" && pwd -P)
  cat > "$work/check_traces.lean" <<'EOF'
import Lean.Data.Json.Parser
import Lean.Data.Json.FromToJson.Basic

open Lean

def checkPair (expectedName idxStr : String) (tracePath : System.FilePath) : IO Bool := do
  let some idx := idxStr.toNat? | return false
  let content ← try IO.FS.readFile tracePath catch _ => return false
  let .ok json := Json.parse content | return false
  let some traceIdx := (json.getObjValAs? Nat "idx").toOption | return false
  let some traceName := (json.getObjValAs? String "name").toOption | return false
  if traceIdx != idx then return false
  return idx == 0 &&
    (traceName == "[anonymous]" || traceName == expectedName || traceName == s!"«{expectedName}»")

def checkAll (expectedName : String) : List String → IO Unit
  | idxStr :: path :: tail => do
    if ← checkPair expectedName idxStr path then
      IO.println idxStr
    checkAll expectedName tail
  | _ => pure ()

def main (args : List String) : IO UInt32 := do
  match args with
  | expectedName :: rest =>
    checkAll expectedName rest
    return 0
  | [] => return 2
EOF
  (cd "$real_root/lean" && lean -DwarningAsError=true -DautoImplicit=false --run "$work/check_traces.lean" "$expected_name" "${candidates[@]}") > "$work/matches.txt" || status=$?
  if [[ "$status" == 0 ]]; then
    while IFS= read -r line; do
      [[ "$line" =~ ^[0-9]+$ ]] || continue
      olean="$config_dir/$line/lakefile.olean"
      trace="$config_dir/$line/lakefile.olean.trace"
      rm -f "$olean" "$trace"
    done < "$work/matches.txt"
  fi
  rm -rf "$work"
  return "$status"
}

sync_config() {
  local root="$1" require_clean="$2" for_regula="$3" admit_manifest="${4:-0}" real_root tracked_tmp stage_tmp stamp
  local pkg pkg_rel pkg_stamp pkg_tracked_tmp pkg_stage_tmp
  verify_repo_root "$root" "$require_clean"
  real_root=$(cd "$root" && pwd -P) || fail "failed to resolve repository root: $root"
  admit_one_file "$real_root" lean/lakefile.lean
  admit_one_file "$real_root" lean/lake-manifest.json
  admit_one_file "$real_root" lean/lean-toolchain
  admit_pkg_lake_containment "$real_root" lean 1 1
  if [[ "$for_regula" == 1 ]]; then
    [[ ! -e "$real_root/lean/lakefile.toml" && ! -L "$real_root/lean/lakefile.toml" ]] ||
      fail "unexpected lean/lakefile.toml shadowing lean/lakefile.lean"
  fi
  mkdir -p "$real_root/lean/.lake"
  admit_pkg_lake_containment "$real_root" lean 1 1
  stamp="$real_root/lean/.lake/acorn-tracked-modules.z"
  tracked_tmp=$(mktemp "${TMPDIR:-/tmp}/acorn-tracked-modules.z.XXXXXX")
  cleanup_paths+=("$tracked_tmp")
  validate_tracked_subtree "$real_root/lean" "lean" "$tracked_tmp" 1 0
  if [[ ! -f "$stamp" ]] || ! cmp -s "$tracked_tmp" "$stamp"; then
    clean_acorn_config_cache "$real_root" lean
    stage_tmp=$(mktemp "$real_root/lean/.lake/acorn-tracked-modules.z.XXXXXX")
    cleanup_paths+=("$stage_tmp")
    cp -f "$tracked_tmp" "$stage_tmp"
    mv -f "$stage_tmp" "$stamp"
  fi
  rm -f "$tracked_tmp"
  if packages_root_present "$real_root"; then
    for pkg in "${LOCAL_WORKSPACE_PACKAGES[@]}"; do
      pkg_rel="packages/$pkg"
      if [[ -e "$real_root/$pkg_rel" || -L "$real_root/$pkg_rel" ]]; then
        [[ ! -L "$real_root/$pkg_rel" && -d "$real_root/$pkg_rel" ]] ||
          fail "$pkg_rel is not a real directory"
        [[ ! -e "$real_root/$pkg_rel/.git" && ! -L "$real_root/$pkg_rel/.git" ]] ||
          fail "$pkg_rel must not contain a nested .git entry"
        admit_one_file "$real_root" "$pkg_rel/lakefile.toml"
        admit_one_file "$real_root" "$pkg_rel/lake-manifest.json"
        admit_one_file "$real_root" "$pkg_rel/lean-toolchain"
        cmp -s "$real_root/lean/lean-toolchain" "$real_root/$pkg_rel/lean-toolchain" ||
          fail "$pkg_rel/lean-toolchain differs from lean/lean-toolchain"
        if [[ "$for_regula" == 1 ]]; then
          [[ ! -e "$real_root/$pkg_rel/lakefile.lean" && ! -L "$real_root/$pkg_rel/lakefile.lean" ]] ||
            fail "unexpected $pkg_rel/lakefile.lean shadowing $pkg_rel/lakefile.toml"
        fi
        admit_pkg_lake_containment "$real_root" "$pkg_rel" 1 1
        mkdir -p "$real_root/$pkg_rel/.lake"
        admit_pkg_lake_containment "$real_root" "$pkg_rel" 1 1
        pkg_stamp="$real_root/$pkg_rel/.lake/acorn-tracked-modules.z"
        pkg_tracked_tmp=$(mktemp "${TMPDIR:-/tmp}/acorn-pkg-tracked-modules.z.XXXXXX")
        cleanup_paths+=("$pkg_tracked_tmp")
        validate_tracked_subtree "$real_root/$pkg_rel" "$pkg_rel" "$pkg_tracked_tmp" 1 0
        if [[ ! -f "$pkg_stamp" ]] || ! cmp -s "$pkg_tracked_tmp" "$pkg_stamp"; then
          clean_acorn_config_cache "$real_root" "$pkg_rel"
          pkg_stage_tmp=$(mktemp "$real_root/$pkg_rel/.lake/acorn-tracked-modules.z.XXXXXX")
          cleanup_paths+=("$pkg_stage_tmp")
          cp -f "$pkg_tracked_tmp" "$pkg_stage_tmp"
          mv -f "$pkg_stage_tmp" "$pkg_stamp"
        fi
        rm -f "$pkg_tracked_tmp"
      fi
    done
  fi
  if [[ "$admit_manifest" == 1 ]]; then
    admit_lean_manifest "$real_root"
  fi
}

admit_lean_manifest() {
  local root="$1" work prefix lib status=0
  work=$(mktemp -d "${TMPDIR:-/tmp}/acorn-manifest-admit.XXXXXX")
  cleanup_paths+=("$work")
  work=$(cd "$work" && pwd -P)
  cat > "$work/admit_manifest.lean" <<'EOF'
import Lean.Data.Json.Parser
import Lean.Data.Json.FromToJson.Basic
import Lake.CLI.Main
import Lake.Load.Manifest

open Lean Lake

def safeComponent (value : String) : Bool :=
  !value.isEmpty && value != "." && value != ".." &&
    value.toList.all (fun c => c.isAlphanum || c == '-' || c == '_' || c == '.')

def isHex40 (value : String) : Bool :=
  value.length == 40 && value.toList.all (fun c => c.isDigit || ('a' ≤ c && c ≤ 'f'))

def unescapePkgName (raw : String) : String :=
  match raw.toList with
  | '«' :: rest =>
    match rest.reverse with
    | '»' :: innerRev => String.ofList innerRev.reverse
    | _ => raw
  | _ => raw

def allowedLocalWorkspacePackages : List String :=
  ["acorn-contracts-exec", "acorn-contracts-verif", "acorn-worlds", "acorn-primitives",
    "acorn-agent-v2"]

def symlinkMetadata? (path : System.FilePath) : IO (Option IO.FS.Metadata) :=
  try some <$> path.symlinkMetadata catch error =>
    if error matches .noFileOrDirectory .. then pure none else throw error

def checkRawManifestJson (leanManifestPath : System.FilePath) : IO Unit := do
  let lock ← IO.ofExcept (Json.parse (← IO.FS.readFile leanManifestPath))
  let version ← IO.ofExcept (lock.getObjValAs? String "version")
  let pkgName ← IO.ofExcept (lock.getObjValAs? String "name")
  let packagesDir ← IO.ofExcept (lock.getObjValAs? String "packagesDir")
  let lakeDir ← IO.ofExcept (lock.getObjValAs? String "lakeDir")
  unless version == "1.3.0" && pkgName == "acorn" &&
      packagesDir == ".lake/packages" && lakeDir == ".lake" do
    throw (IO.userError "unsupported raw lean/lake-manifest.json header")
  let packages ← IO.ofExcept (lock.getObjValAs? (Array Json) "packages")
  if packages.isEmpty then
    throw (IO.userError "empty raw manifest package inventory")
  let mut seenDirs : Std.HashSet String := {}
  for entry in packages do
    let obj ← IO.ofExcept entry.getObj?
    let rawName ← IO.ofExcept (entry.getObjValAs? String "name")
    let dirName := unescapePkgName rawName
    unless safeComponent dirName && !seenDirs.contains dirName do
      throw (IO.userError s!"duplicate or unsafe raw manifest package directory: {rawName}")
    seenDirs := seenDirs.insert dirName
    let entryType ← IO.ofExcept (entry.getObjValAs? String "type")
    let cfgStr ← IO.ofExcept (entry.getObjValAs? String "configFile")
    let manStr ← IO.ofExcept (entry.getObjValAs? String "manifestFile")
    unless safeComponent cfgStr && safeComponent manStr do
      throw (IO.userError s!"unsafe configFile or manifestFile for {rawName}")
    match entryType with
    | "git" =>
      unless (obj.get? "dir").isNone && (obj.get? "copy").isNone do
        throw (IO.userError s!"unexpected path field for git dependency {rawName}")
      let rev ← IO.ofExcept (entry.getObjValAs? String "rev")
      unless isHex40 rev do
        throw (IO.userError s!"invalid git revision for {rawName}")
      let subDir ← IO.ofExcept (entry.getObjVal? "subDir")
      unless subDir == Json.null do
        throw (IO.userError s!"unsupported subDir for git dependency {rawName}")
    | "path" =>
      unless (obj.get? "rev").isNone && (obj.get? "url").isNone do
        throw (IO.userError s!"unexpected git field for local workspace dependency {rawName}")
      unless cfgStr == "lakefile.toml" do
        throw (IO.userError s!"local workspace dependency {rawName} configFile {cfgStr} must be lakefile.toml")
      unless manStr == "lake-manifest.json" do
        throw (IO.userError s!"local workspace dependency {rawName} manifestFile {manStr} must be lake-manifest.json")
      if let some subDir := obj.get? "subDir" then
        unless subDir == Json.null do
          throw (IO.userError s!"unsupported subDir for local workspace dependency {rawName}")
      if let some copyJson := obj.get? "copy" then
        let copy ← IO.ofExcept (fromJson? copyJson : Except String Bool)
        if copy then
          throw (IO.userError s!"copy=true is forbidden for local workspace dependency {rawName}")
      unless allowedLocalWorkspacePackages.contains dirName do
        throw (IO.userError s!"unlisted local workspace dependency: {rawName}")
      let dir ← IO.ofExcept (entry.getObjValAs? String "dir")
      let expected := s!"../packages/{dirName}"
      unless dir == expected do
        throw (IO.userError s!"local workspace dependency {rawName} path {dir} differs from expected {expected}")
    | _ =>
      throw (IO.userError s!"unsupported manifest entry type for {rawName}: {entryType}")

def checkManifestEntries (manifest : Manifest) :
    IO (Std.HashMap Name PackageEntry) := do
  if manifest.packages.isEmpty then
    throw (IO.userError "empty manifest package inventory")
  let mut byName : Std.HashMap Name PackageEntry := {}
  let mut seenDirs : Std.HashSet String := {}
  for entry in manifest.packages do
    if byName.contains entry.name then
      throw (IO.userError s!"duplicate manifest package name: {entry.name}")
    let dirName := entry.dirName
    if !safeComponent dirName || seenDirs.contains dirName then
      throw (IO.userError s!"duplicate or unsafe manifest package directory: {dirName}")
    byName := byName.insert entry.name entry
    seenDirs := seenDirs.insert dirName
    let cfgStr := entry.configFile.toString
    let some manPath := entry.manifestFile?
      | throw (IO.userError s!"missing manifestFile for {entry.name}")
    let manStr := manPath.toString
    unless safeComponent cfgStr && safeComponent manStr do
      throw (IO.userError s!"unsafe configFile or manifestFile for {entry.name}")
    match entry.src with
    | .git url rev _ subDir? =>
      unless !url.isEmpty do
        throw (IO.userError s!"empty git URL for {entry.name}")
      unless isHex40 rev do
        throw (IO.userError s!"invalid git revision for {entry.name}")
      unless subDir?.isNone do
        throw (IO.userError s!"unsupported subDir for git dependency {entry.name}")
    | .path dir copy =>
      unless allowedLocalWorkspacePackages.contains dirName do
        throw (IO.userError s!"unlisted local workspace dependency: {entry.name}")
      unless cfgStr == "lakefile.toml" do
        throw (IO.userError s!"local workspace dependency {entry.name} configFile {cfgStr} must be lakefile.toml")
      unless manStr == "lake-manifest.json" do
        throw (IO.userError s!"local workspace dependency {entry.name} manifestFile {manStr} must be lake-manifest.json")
      if copy then
        throw (IO.userError s!"copy=true is forbidden for local workspace dependency {entry.name}")
      let expected := s!"../packages/{dirName}"
      unless dir.toString == expected do
        throw (IO.userError
          s!"local workspace dependency {entry.name} path {dir} differs from expected {expected}")
  return byName

def checkDepCheckouts (repoRoot lakeDir pkgsRoot : System.FilePath) (manifest : Manifest) :
    IO Unit := do
  if let some m ← symlinkMetadata? pkgsRoot then
    unless m.type == .dir do
      throw (IO.userError s!"non-directory packages path: {pkgsRoot}")
    let realLake ← IO.FS.realPath lakeDir
    let realPkgs ← IO.FS.realPath pkgsRoot
    unless realPkgs == realLake / "packages" do
      throw (IO.userError s!"packages directory resolves outside workspace: {pkgsRoot}")
    for entry in manifest.packages do
      match entry.src with
      | .path .. => pure ()
      | .git .. =>
        let dirName := entry.dirName
        let depDir := pkgsRoot / dirName
        match ← symlinkMetadata? depDir with
        | none => pure ()
        | some dm =>
          unless dm.type == .dir do
            throw (IO.userError s!"non-directory package checkout: {depDir}")
          let realDep ← IO.FS.realPath depDir
          unless realDep == realPkgs / dirName do
            throw (IO.userError s!"package checkout resolves outside workspace: {depDir}")
          if let some gm ← symlinkMetadata? (depDir / ".git") then
            unless gm.type == .dir || gm.type == .file do
              throw (IO.userError s!"non-regular .git in package checkout: {depDir}")
          let cfgPath := depDir / entry.configFile
          match ← symlinkMetadata? cfgPath with
          | none => pure ()
          | some cm =>
            unless cm.type == .file do
              throw (IO.userError s!"non-regular package configFile: {cfgPath}")
          if let some mf := entry.manifestFile? then
            if let some mm ← symlinkMetadata? (depDir / mf) then
              unless mm.type == .file do
                throw (IO.userError s!"non-regular package manifestFile: {depDir / mf}")
  let realRepoRoot ← IO.FS.realPath repoRoot
  for entry in manifest.packages do
    match entry.src with
    | .git .. => pure ()
    | .path dir _ =>
      let dirName := entry.dirName
      let packagesRoot : System.FilePath := "../packages"
      let pkgRootMeta ← packagesRoot.symlinkMetadata
      unless pkgRootMeta.type == .dir do
        throw (IO.userError s!"non-directory local workspace root: {packagesRoot}")
      let realPackages ← IO.FS.realPath packagesRoot
      unless realPackages == realRepoRoot / "packages" do
        throw (IO.userError s!"local workspace root resolves outside repository: {packagesRoot}")
      let depMeta ← dir.symlinkMetadata
      unless depMeta.type == .dir do
        throw (IO.userError s!"non-directory local workspace package: {dir}")
      let realDep ← IO.FS.realPath dir
      unless realDep == realPackages / dirName do
        throw (IO.userError s!"local workspace package resolves outside repository: {dir}")
      if (← symlinkMetadata? (dir / ".git")).isSome then
        throw (IO.userError s!"local workspace package must not contain nested .git: {dir}")
      if (← symlinkMetadata? (dir / ".lake" / "package-overrides.json")).isSome then
        throw (IO.userError s!"unbound {dir}/.lake/package-overrides.json; remove the ambient override")
      let cfgPath := dir / entry.configFile
      let cfgMeta ← cfgPath.symlinkMetadata
      unless cfgMeta.type == .file && (← IO.FS.realPath cfgPath) == realDep / entry.configFile do
        throw (IO.userError s!"invalid local workspace configFile: {cfgPath}")
      let some mf := entry.manifestFile?
        | throw (IO.userError s!"missing manifestFile for local workspace package: {entry.name}")
      let manPath := dir / mf
      let manMeta ← manPath.symlinkMetadata
      unless manMeta.type == .file && (← IO.FS.realPath manPath) == realDep / mf do
        throw (IO.userError s!"invalid local workspace manifestFile: {manPath}")

def checkLeanManifest (repoRoot leanManifestPath lakeDir pkgsRoot : System.FilePath) :
    IO (Std.HashMap Name PackageEntry) := do
  checkRawManifestJson leanManifestPath
  let leanManifest ← Manifest.load leanManifestPath
  unless leanManifest.name == `acorn &&
      leanManifest.packagesDir? == some ".lake/packages" &&
      leanManifest.lakeDir == ".lake" do
    throw (IO.userError "unsupported parsed lean/lake-manifest.json header")
  let leanPkgs ← checkManifestEntries leanManifest
  checkDepCheckouts repoRoot lakeDir pkgsRoot leanManifest
  return leanPkgs

unsafe def main (args : List String) : IO UInt32 := do
  try
    match args with
    | ["lean", repoRoot, leanManifestPath, lakeDir, pkgsRoot] =>
      discard (checkLeanManifest repoRoot leanManifestPath lakeDir pkgsRoot)
    | _ => return 2
    return 0
  catch error =>
    IO.eprintln s!"tracked-files: {error}"
    return 1
EOF
  (
    cd "$root/lean"
    prefix=$(lean --print-prefix)
    lib="$prefix/lib/lean/libLake_shared.dylib"
    [[ -e "$lib" ]] || lib="$prefix/lib/lean/libLake_shared.so"
    [[ -f "$lib" ]] || {
      echo "tracked-files: missing Lake shared library in Lean sysroot" >&2
      exit 1
    }
    lean -DwarningAsError=true -DautoImplicit=false --load-dynlib="$lib" --run "$work/admit_manifest.lean" \
      lean "$root" lake-manifest.json .lake .lake/packages
  ) || status=$?
  rm -rf "$work"
  return "$status"
}

check_templates_no_comments() {
  local real_root="$1" tmp line meta path seen_dirs=$'\n' work status=0
  local -a lean_files=()
  tmp=$(mktemp "${TMPDIR:-/tmp}/acorn-templates-lsfiles.XXXXXX")
  cleanup_paths+=("$tmp")
  git --no-optional-locks --literal-pathspecs -C "$real_root" -c core.quotePath=false ls-files --stage -z -- templates > "$tmp" ||
    fail "git ls-files failed for templates"
  while IFS= read -r -d '' line; do
    meta="${line%%$'\t'*}"
    path="${line#*$'\t'}"
    [[ "$meta" != "$line" && "$path" == templates/* ]] ||
      fail "malformed git ls-files record for templates"
    validate_stage_meta "$meta" "repo" "$path"
    validate_rel_entry "$real_root" "$path" "repo"
    if [[ "$path" == *.lean ]]; then
      lean_files+=("$real_root/$path")
    fi
  done < "$tmp"
  rm -f "$tmp"
  (( ${#lean_files[@]} > 0 )) ||
    fail "excluded templates/ prefix has no tracked Lean files to verify"
  work=$(mktemp -d "${TMPDIR:-/tmp}/acorn-templates-nc.XXXXXX")
  cleanup_paths+=("$work")
  work=$(cd "$work" && pwd -P)
  cat > "$work/check_template_comments.lean" <<'EOF'
import Lean

open Lean Parser

def hasCommentChars : List Char → Bool
  | '-' :: '-' :: _ => true
  | '/' :: '-' :: _ => true
  | _ :: rest => hasCommentChars rest
  | [] => false

def hasCommentInTrivia (text : String) : Bool :=
  hasCommentChars text.toList

def sourceInfoHasComment : SourceInfo → Bool
  | .original leading _ trailing _ =>
    hasCommentInTrivia leading.toString || hasCommentInTrivia trailing.toString
  | _ => false

mutual
def syntaxHasComment : Syntax → Bool
  | .missing => false
  | .atom info _ => sourceInfoHasComment info
  | .ident info _ _ _ => sourceInfoHasComment info
  | .node info kind args =>
    kind == ``Command.docComment ||
      kind == ``Command.moduleDoc ||
      sourceInfoHasComment info ||
      syntaxListHasComment args.toList

def syntaxListHasComment : List Syntax → Bool
  | [] => false
  | child :: rest => syntaxHasComment child || syntaxListHasComment rest
end

def inspectTemplateFile (env : Environment) (file : String) : IO Unit := do
  let source ← IO.FS.readFile file
  let context := mkInputContext source file
  let (header, initial, initialMessages) ← parseHeader context
  if initialMessages.hasErrors then
    for msg in initialMessages.toList do IO.eprintln (← msg.toString)
    throw <| IO.userError s!"tracked-files ({file}): template header parse failed"
  if syntaxHasComment header.raw then
    throw <| IO.userError s!"tracked-files ({file}): comment is forbidden in template Lean source"
  let mut state := initial
  let mut messages := initialMessages
  repeat
    let (cmd, next, log) := parseCommand context { env, options := {} } state messages
    if log.hasErrors then
      for msg in log.toList do IO.eprintln (← msg.toString)
      throw <| IO.userError s!"tracked-files ({file}): template Lean source failed trusted parser"
    if syntaxHasComment cmd then
      throw <| IO.userError s!"tracked-files ({file}): comment is forbidden in template Lean source"
    if cmd.isOfKind ``Command.eoi then break
    unless state.pos < next.pos do
      throw <| IO.userError s!"tracked-files ({file}): parser made no progress"
    state := next
    messages := log

unsafe def main (args : List String) : IO UInt32 := do
  if args.isEmpty then
    IO.eprintln "tracked-files: missing template Lean files for comment check"
    return 2
  try
    initSearchPath (← findSysroot)
    enableInitializersExecution
    let env ← importModules #[{ module := `Init }] {} (loadExts := true)
    for file in args do
      inspectTemplateFile env file
    return 0
  catch err =>
    IO.eprintln s!"{err}"
    return 1
EOF
  (cd "$real_root/lean" && lean -DwarningAsError=true -DautoImplicit=false --run "$work/check_template_comments.lean" "${lean_files[@]}") || status=$?
  rm -rf "$work"
  return "$status"
}

admit_no_comments() {
  local root="$1" require_clean="$2" real_root work out_file status=0 ratchet_count=0 line kind value dir
  verify_repo_root "$root" "$require_clean"
  real_root=$(cd "$root" && pwd -P) || fail "failed to resolve repository root: $root"
  admit_one_file "$real_root" .no-comments.json
  admit_one_file "$real_root" lean/no-comments.pin
  sync_config "$real_root" "$require_clean" 0 1
  work=$(mktemp -d "${TMPDIR:-/tmp}/acorn-nc-admit.XXXXXX")
  cleanup_paths+=("$work")
  work=$(cd "$work" && pwd -P)
  out_file="$work/nc-paths.txt"
  cat > "$work/check_nc.lean" <<'EOF'
import Lean.Data.Json

open Lean

def hasControlOrSlashIssue (s : String) : Bool :=
  s.any fun c => c == '\n' || c == '\r' || c == '\t' || c == '\x00' || c == '\\'

def stripLeadingDotSlashChars : List Char → List Char
  | '.' :: '/' :: rest => stripLeadingDotSlashChars rest
  | cs => cs

def stripLeadingDotSlash (s : String) : String :=
  String.ofList (stripLeadingDotSlashChars s.toList)

def stripTrailingSlashRev : List Char → List Char
  | '/' :: rest@(_ :: _) => stripTrailingSlashRev rest
  | cs => cs

def stripTrailingSlashes (s : String) : String :=
  String.ofList (stripTrailingSlashRev s.toList.reverse).reverse

def validateSegments (context raw : String) (segs : List String) : Except String Unit := do
  for seg in segs do
    if seg == "" || seg == "." || seg == ".." then
      throw s!"{context} '{raw}' contains invalid path segment '{seg}'"

def normalizeRelDir (context raw : String) : Except String String := do
  if raw == "" then throw s!"{context} must not be empty"
  if hasControlOrSlashIssue raw || raw.startsWith "/" then
    throw s!"{context} '{raw}' must be a clean repo-relative directory path"
  let cleaned := stripTrailingSlashes (stripLeadingDotSlash raw)
  if cleaned == "." || cleaned == "" then return "."
  validateSegments context raw (cleaned.splitOn "/")
  return cleaned

def normalizeRelFile (context raw : String) : Except String String := do
  if raw == "" then throw s!"{context} must not be empty"
  if hasControlOrSlashIssue raw || raw.startsWith "/" || raw.endsWith "/" then
    throw s!"{context} '{raw}' must be a clean relative file path"
  let cleaned := stripLeadingDotSlash raw
  if cleaned == "" || cleaned == "." then throw s!"{context} '{raw}' must name a file"
  validateSegments context raw (cleaned.splitOn "/")
  return cleaned

def normalizePrefix (context raw : String) : Except String String := do
  if raw == "" then throw s!"{context} must not be empty"
  if hasControlOrSlashIssue raw || raw.startsWith "/" then
    throw s!"{context} '{raw}' must be a clean relative prefix"
  let cleaned := stripLeadingDotSlash raw
  if cleaned == "" || cleaned == "." || cleaned == "./" then
    throw s!"{context} '{raw}' must not match the entire root"
  let trailingSlash := cleaned.endsWith "/"
  let body := if trailingSlash then (cleaned.dropEnd 1).toString else cleaned
  if body == "" then throw s!"{context} '{raw}' must not be empty"
  validateSegments context raw (body.splitOn "/")
  return if trailingSlash then body ++ "/" else body

def checkAllowedKeys (context : String) (obj : Std.TreeMap.Raw String Json compare)
    (allowed : Array String) : Except String Unit := do
  for (k, _) in obj.toList do
    unless allowed.contains k do
      throw s!"unknown key '{k}' in {context}"

def getRequiredField (context : String) (obj : Std.TreeMap.Raw String Json compare)
    (key : String) : Except String Json :=
  match obj.get? key with
  | some v => .ok v
  | none => .error s!"missing required field '{key}' in {context}"

def parseStringArray (context : String) (j : Json) : Except String (Array String) := do
  let arr ← j.getArr?
  arr.mapM fun item => do
    let s ← item.getStr?
    if hasControlOrSlashIssue s then
      throw s!"invalid control character in {context} entry"
    return s

def checkLakeArgs (wsDir : String) (expectedCfg : String) (lakeArgs : Array String) :
    Except String Unit := do
  let mut i : Nat := 0
  let mut sawCfg := false
  let mut sawOffline := false
  let mut sawNoCache := false
  while h : i < lakeArgs.size do
    let arg := lakeArgs[i]
    if arg == "-f" || arg == "--file" then
      let nextIdx := i + 1
      if hNext : nextIdx < lakeArgs.size then
        let cfgVal := lakeArgs[nextIdx]
        if sawCfg || cfgVal != expectedCfg then
          throw s!"{wsDir}.lakeArgs must pin only '{expectedCfg}', got '{cfgVal}'"
        sawCfg := true
        i := nextIdx + 1
      else
        throw s!"missing value after '{arg}' in {wsDir}.lakeArgs"
    else if arg.startsWith "--file=" then
      let cfgVal := (arg.drop 7).toString
      if sawCfg || cfgVal != expectedCfg then
        throw s!"{wsDir}.lakeArgs must pin only '{expectedCfg}', got '{cfgVal}'"
      sawCfg := true
      i := i + 1
    else if arg == "--offline" then
      sawOffline := true
      i := i + 1
    else if arg == "--no-cache" then
      sawNoCache := true
      i := i + 1
    else if #["--wfail", "--iofail", "-q", "--quiet", "-v", "--verbose"].contains arg then
      i := i + 1
    else
      throw s!"disallowed Lake argument '{arg}' in {wsDir}.lakeArgs"
  unless sawCfg && sawOffline && sawNoCache do
    throw s!"{wsDir}.lakeArgs must specify -f {expectedCfg}, --offline, and --no-cache"

def allowedLocalWorkspaceDirs : Array String := #[
  "packages/acorn-contracts-exec",
  "packages/acorn-contracts-verif",
  "packages/acorn-worlds",
  "packages/acorn-primitives",
  "packages/acorn-agent-v2"
]

def validateConfig (text : String) : Except String (String × Array String × Array String) := do
  let json ← Json.parse text
  let obj ← json.getObj?
  checkAllowedKeys "config" obj #["workspaces", "exclude", "ratchet"]
  let wsArr ← (← getRequiredField "config" obj "workspaces").getArr?
  let mut seenLean := false
  let mut seenDirs : Array String := #[]
  let mut localWorkspaces : Array String := #[]
  for h : idx in [:wsArr.size] do
    let ctx := s!"workspaces[{idx}]"
    let wsObj ← wsArr[idx].getObj?
    checkAllowedKeys ctx wsObj #["dir", "srcDir", "lakeArgs", "toolPrefixes", "excludePrefixes"]
    let dir ← normalizeRelDir s!"{ctx}.dir" (← (← getRequiredField ctx wsObj "dir").getStr?)
    let srcDir ← match wsObj.get? "srcDir" with
      | some v => normalizeRelDir s!"{ctx}.srcDir" (← v.getStr?)
      | none => pure "."
    unless srcDir == "." do
      throw s!"{ctx}.srcDir must be '.', got '{srcDir}'"
    if let some v := wsObj.get? "toolPrefixes" then
      let arr ← parseStringArray s!"{ctx}.toolPrefixes" v
      unless arr.isEmpty do
        throw s!"{ctx}.toolPrefixes must be empty"
    if let some v := wsObj.get? "excludePrefixes" then
      let arr ← parseStringArray s!"{ctx}.excludePrefixes" v
      unless arr.isEmpty do
        throw s!"{ctx}.excludePrefixes must be empty"
    let lakeArgs ← match wsObj.get? "lakeArgs" with
      | some v => parseStringArray s!"{ctx}.lakeArgs" v
      | none => pure #[]
    if seenDirs.contains dir then
      throw s!"duplicate workspace '{dir}'"
    seenDirs := seenDirs.push dir
    if dir == "lean" then
      seenLean := true
      checkLakeArgs "lean" "lakefile.lean" lakeArgs
    else if allowedLocalWorkspaceDirs.contains dir then
      checkLakeArgs dir "lakefile.toml" lakeArgs
      localWorkspaces := localWorkspaces.push dir
    else
      throw s!"unadmitted workspace dir '{dir}' in .no-comments.json"
  unless seenLean do
    throw ".no-comments.json must configure the 'lean' workspace"
  let mut excludes : Array String := #[]
  if let some v := obj.get? "exclude" then
    let arr ← v.getArr?
    for h : idx in [:arr.size] do
      let ctx := s!"exclude[{idx}]"
      let eObj ← arr[idx].getObj?
      checkAllowedKeys ctx eObj #["prefix", "reason"]
      let pfx ← normalizePrefix s!"{ctx}.prefix" (← (← getRequiredField ctx eObj "prefix").getStr?)
      let reason := (← (← getRequiredField ctx eObj "reason").getStr?).trimAscii.toString
      if reason.isEmpty then throw s!"{ctx}.reason must not be empty"
      let deferredHostAppExcludes : Array String := #[
        "lean/Acorn/Host/Viewer/",
        "lean/NativeApp/Viewer.lean",
        "lean/NativeApp/Assets.lean",
        "lean/Entry/AcornViewer.lean",
        "lean/Entry/MicroduckHost.lean",
        "lean/Acorn/Host/Microduck/Session.lean",
        "lean/Acorn/Host/Microduck/Loop.lean",
        "lean/Acorn/Host/Microduck/Transport.lean",
        "lean/Acorn/Host/Microduck/Driver.lean",
        "lean/Acorn/Host/Microduck/Decisions.lean",
        "lean/AcornVerif/Decimal.lean",
        "lean/AcornTools/AxiomPins/Viewer.lean",
        "lean/AcornTools/Corpus/Browser.lean",
        "lean/AcornTools/ViewerAudit.lean",
        "lean/AcornTools/RegulaHostApps.lean"
      ]
      unless pfx == "templates/" ||
          deferredHostAppExcludes.contains pfx do
        throw s!"unadmitted exclude prefix '{pfx}' outside deferred host-app and templates scope"
      excludes := excludes.push pfx
  let ratchet ← normalizeRelFile "config.ratchet"
    (← (← getRequiredField "config" obj "ratchet").getStr?)
  return (ratchet, excludes, localWorkspaces)

def main (args : List String) : IO UInt32 := do
  let [cfgPath, outPath] := args | return 2
  try
    let text ← IO.FS.readFile cfgPath
    let (ratchet, excludes, localWorkspaces) ← IO.ofExcept (validateConfig text)
    let mut lines := s!"RATCHET\t{ratchet}\n"
    for ws in localWorkspaces do
      lines := lines ++ s!"WORKSPACE\t{ws}\n"
    for pfx in excludes do
      lines := lines ++ s!"EXCLUDE\t{pfx}\n"
    IO.FS.writeFile outPath lines
    return 0
  catch error =>
    IO.eprintln s!"tracked-files: {error}"
    return 1
EOF
  (cd "$real_root/lean" && lean -DwarningAsError=true -DautoImplicit=false --run "$work/check_nc.lean" "$real_root/.no-comments.json" "$out_file") || status=$?
  if [[ "$status" != 0 ]]; then
    rm -rf "$work"
    return "$status"
  fi
  local configured_local_ws=$'\n' pkg pkg_rel
  while IFS= read -r line; do
    [[ -n "$line" ]] || continue
    kind="${line%%$'\t'*}"
    value="${line#*$'\t'}"
    case "$kind" in
      RATCHET)
        ratchet_count=$((ratchet_count + 1))
        admit_one_file "$real_root" "$value" ;;
      WORKSPACE)
        configured_local_ws="${configured_local_ws}${value}"$'\n'
        admit_one_file "$real_root" "$value/lakefile.toml"
        admit_one_file "$real_root" "$value/lake-manifest.json"
        admit_one_file "$real_root" "$value/lean-toolchain"
        admit_pkg_lake_containment "$real_root" "$value" 1 1 ;;
      EXCLUDE)
        if [[ "$value" == */ ]]; then
          dir="${value%/}"
          admit_tracked_dir_prefix "$real_root" "$dir"
          if [[ "$dir" == "templates" ]]; then
            check_templates_no_comments "$real_root" ||
              fail "template zero-comment verification failed"
          fi
        else
          admit_one_file "$real_root" "$value"
        fi ;;
      *)
        rm -rf "$work"
        fail "malformed no-comments validation output: $line" ;;
    esac
  done < "$out_file"
  rm -rf "$work"
  (( ratchet_count == 1 )) || fail "missing ratchet path from .no-comments.json"
  if packages_root_present "$real_root"; then
    for pkg in "${LOCAL_WORKSPACE_PACKAGES[@]}"; do
      pkg_rel="packages/$pkg"
      if [[ -e "$real_root/$pkg_rel" || -L "$real_root/$pkg_rel" ]]; then
        case "$configured_local_ws" in
          *$'\n'"$pkg_rel"$'\n'*) ;;
          *) fail "local workspace $pkg_rel exists on disk but is missing from .no-comments.json" ;;
        esac
      fi
    done
  fi
}

cmd="${1:-}"
[[ -n "$cmd" ]] || fail "usage: tracked-files.sh (admit-file|list-tracked|admit-lake-dirs|sync-config|admit-no-comments) [options] <root> [paths...]"
shift

require_clean=0
for_regula=0
admit_manifest=0
require_lean=0
has_prefix=0
expected_prefix=''
workspace=''
while (( $# > 0 )); do
  case "$1" in
    --clean) require_clean=1; shift ;;
    --for-regula) for_regula=1; shift ;;
    --admit-manifest) admit_manifest=1; shift ;;
    --require-lean) require_lean=1; shift ;;
    --prefix)
      (( $# >= 2 )) || fail "--prefix requires an argument"
      has_prefix=1
      expected_prefix="$2"
      shift 2 ;;
    --workspace)
      (( $# >= 2 )) || fail "--workspace requires an argument"
      workspace="$2"
      shift 2 ;;
    *) break ;;
  esac
done

root="${1:-}"
[[ -n "$root" ]] || fail "missing repository root argument"
shift

case "$cmd" in
  admit-file)
    [[ "$for_regula" == 0 && "$admit_manifest" == 0 && "$require_lean" == 0 && "$has_prefix" == 0 && -z "$workspace" ]] ||
      fail "unsupported option for admit-file"
    (( $# > 0 )) || fail "missing file path(s)"
    verify_repo_root "$root" "$require_clean"
    for rel in "$@"; do
      admit_one_file "$root" "$rel"
    done
    ;;
  list-tracked)
    [[ "$for_regula" == 0 && "$admit_manifest" == 0 && "$has_prefix" == 1 && -z "$workspace" ]] ||
      fail "list-tracked requires --prefix and rejects --for-regula/--admit-manifest/--workspace"
    (( $# == 0 )) || fail "unexpected extra arguments"
    verify_git_dir "$root" "$expected_prefix" "$require_clean"
    validate_tracked_subtree "$root" "${expected_prefix:-repo}" "" "$require_lean" 1
    ;;
  admit-lake-dirs)
    [[ "$for_regula" == 0 && "$admit_manifest" == 0 && "$require_lean" == 0 && "$has_prefix" == 0 && -n "$workspace" ]] ||
      fail "admit-lake-dirs requires --workspace and rejects unsupported options"
    (( $# == 0 )) || fail "unexpected extra arguments"
    admit_lake_dirs "$root" "$require_clean" "$workspace"
    ;;
  sync-config)
    [[ "$require_lean" == 0 && "$has_prefix" == 0 && -z "$workspace" ]] ||
      fail "unsupported option for sync-config"
    (( $# == 0 )) || fail "unexpected extra arguments"
    sync_config "$root" "$require_clean" "$for_regula" "$admit_manifest"
    ;;
  admit-no-comments)
    [[ "$for_regula" == 0 && "$admit_manifest" == 0 && "$require_lean" == 0 && "$has_prefix" == 0 && -z "$workspace" ]] ||
      fail "unsupported option for admit-no-comments"
    (( $# == 0 )) || fail "unexpected extra arguments"
    admit_no_comments "$root" "$require_clean"
    ;;
  *)
    fail "unknown subcommand: $cmd"
    ;;
esac
