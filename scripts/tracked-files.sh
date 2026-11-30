#!/bin/bash
set -euo pipefail

cleanup_paths=()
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

admit_lake_dirs() {
  local root="$1" require_clean="$2" workspace="$3"
  verify_repo_root "$root" "$require_clean"
  case "$workspace" in
    lean)
      admit_pkg_lake_containment "$root" lean 1 ;;
    site)
      admit_pkg_lake_containment "$root" site 1 ;;
    both)
      admit_pkg_lake_containment "$root" lean 1
      admit_pkg_lake_containment "$root" site 1 ;;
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
  local root="$1" pkg="$2" real_root config_dir sub idx trace olean work status=0 line
  local -a candidates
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

def checkPair (pkg : String) (idxStr : String) (tracePath : System.FilePath) : IO Bool := do
  let some idx := idxStr.toNat? | return false
  let content ← try IO.FS.readFile tracePath catch _ => return false
  let .ok json := Json.parse content | return false
  let some traceIdx := (json.getObjValAs? Nat "idx").toOption | return false
  let some traceName := (json.getObjValAs? String "name").toOption | return false
  if traceIdx != idx then return false
  if pkg == "lean" then
    return idx == 0 && (traceName == "[anonymous]" || traceName == "acorn")
  else
    return idx > 0 && traceName == "acorn"

def checkAll (pkg : String) : List String → IO Unit
  | idxStr :: path :: tail => do
    if ← checkPair pkg idxStr path then
      IO.println idxStr
    checkAll pkg tail
  | _ => pure ()

def main (args : List String) : IO UInt32 := do
  let pkg :: rest := args | return 2
  checkAll pkg rest
  return 0
EOF
  (cd "$real_root/lean" && lean -DwarningAsError=true -DautoImplicit=false --run "$work/check_traces.lean" "$pkg" "${candidates[@]}") > "$work/matches.txt" || status=$?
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
    if [[ -e "$real_root/site/.lake" || -L "$real_root/site/.lake" ]]; then
      admit_pkg_lake_containment "$real_root" site 0 0
      clean_acorn_config_cache "$real_root" site
    fi
    stage_tmp=$(mktemp "$real_root/lean/.lake/acorn-tracked-modules.z.XXXXXX")
    cleanup_paths+=("$stage_tmp")
    cp -f "$tracked_tmp" "$stage_tmp"
    mv -f "$stage_tmp" "$stamp"
  fi
  rm -f "$tracked_tmp"
  if [[ "$admit_manifest" == 1 ]]; then
    admit_manifests_and_site "$real_root" lean
  fi
}

admit_manifests_and_site() {
  local root="$1" mode="$2" site_stage="${3:-}" overrides_out="${4:-}" work prefix lib status=0 run_dir
  work=$(mktemp -d "${TMPDIR:-/tmp}/acorn-manifest-admit.XXXXXX")
  cleanup_paths+=("$work")
  work=$(cd "$work" && pwd -P)
  cat > "$work/admit_manifest.lean" <<'EOF'
import Lake.CLI.Main
import Lake.Load.Toml
import Lake.Load.Manifest
import Lean.Parser.Module
import Lean.Parser.Command
import Lean.Parser.Term
import Lean.Elab.Import

open Lean Lake Parser Elab

def safeComponent (value : String) : Bool :=
  !value.isEmpty && value != "." && value != ".." &&
    value.toList.all (fun c => c.isAlphanum || c == '-' || c == '_' || c == '.')

def isHex40 (value : String) : Bool :=
  value.length == 40 && value.toList.all (fun c => c.isDigit || ('a' ≤ c && c ≤ 'f'))

def symlinkMetadata? (path : System.FilePath) : IO (Option IO.FS.Metadata) :=
  try some <$> path.symlinkMetadata catch error =>
    if error matches .noFileOrDirectory .. then pure none else throw error

def checkManifestEntries (manifest : Manifest) (allowAcornPath : Bool) :
    IO (Std.HashMap Name PackageEntry) := do
  if manifest.packages.isEmpty then
    throw (IO.userError "empty manifest package inventory")
  let mut byName : Std.HashMap Name PackageEntry := {}
  let mut seenDirs : Std.HashSet String := {}
  let mut sawAcorn := false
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
      unless allowAcornPath && entry.name == `acorn && !sawAcorn &&
          dir == "../lean" && !copy &&
          cfgStr == "lakefile.lean" && manStr == "lake-manifest.json" &&
          entry.scope == "" && !entry.inherited do
        throw (IO.userError s!"unsupported path package entry: {entry.name}")
      sawAcorn := true
  if allowAcornPath && !sawAcorn then
    throw (IO.userError "site/lake-manifest.json missing acorn path entry")
  return byName

def checkDepCheckouts (lakeDir pkgsRoot : System.FilePath) (manifest : Manifest)
    (requireProvisioned : Bool) : IO Unit := do
  match ← symlinkMetadata? pkgsRoot with
  | none =>
    if requireProvisioned then
      throw (IO.userError s!"missing pinned documentation dependencies ({pkgsRoot}); see docs/verification.md#platform-setup")
    return
  | some m =>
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
        | none =>
          if requireProvisioned then
            throw (IO.userError s!"missing pinned documentation dependencies ({entry.name}); see docs/verification.md#platform-setup")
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
          | none =>
            if requireProvisioned then
              throw (IO.userError s!"missing pinned documentation dependencies ({entry.name}); see docs/verification.md#platform-setup")
          | some cm =>
            unless cm.type == .file do
              throw (IO.userError s!"non-regular package configFile: {cfgPath}")
          if let some mf := entry.manifestFile? then
            if let some mm ← symlinkMetadata? (depDir / mf) then
              unless mm.type == .file do
                throw (IO.userError s!"non-regular package manifestFile: {depDir / mf}")

def checkLeanManifest (leanManifestPath lakeDir pkgsRoot : System.FilePath) : IO (Std.HashMap Name PackageEntry) := do
  let leanManifest ← Manifest.load leanManifestPath
  unless leanManifest.name == `acorn &&
      leanManifest.packagesDir? == some ".lake/packages" &&
      leanManifest.lakeDir == ".lake" do
    throw (IO.userError "unsupported parsed lean/lake-manifest.json header")
  let leanPkgs ← checkManifestEntries leanManifest false
  checkDepCheckouts lakeDir pkgsRoot leanManifest false
  return leanPkgs

def titleCharacter (c : Char) : Bool :=
  c.isAlphanum || c == ' ' || c == ',' || c == '.' || c == '\'' || c == '-'

def docHeaderParser : Parser :=
  andthen (symbol "#doc")
    (andthen (symbol "(")
      (andthen (symbol "Manual")
        (andthen (symbol ")")
          (andthen strLit (symbol "=>")))))

def admitDocFile (env : Environment) (mod : Name) : IO (Array Name) := do
  let path : System.FilePath := mod.toString.replace "." "/" ++ ".lean"
  let text ← IO.FS.readFile path
  let ictx := mkInputContext text path.toString
  let (header, pstate, messages) ← parseHeader ictx
  if messages.hasErrors then
    throw (IO.userError s!"site document {path}: failed to parse Lean header")
  let imps := headerToImports header (includeInit := false)
  for imp in imps do
    if imp.isMeta || imp.importAll then
      throw (IO.userError s!"site document {path}: meta/import-all import is disallowed: {imp.module}")
  let pmctx : ParserModuleContext := { env, options := {} }
  let tokens := (getTokenTable pmctx.env).insert "#doc" "#doc" |>.insert "Manual" "Manual"
  let docFn := andthenFn whitespace docHeaderParser.fn
  let mut st := pstate
  let mut sawDoc := false
  repeat
    let prePos := st.pos
    let stDoc := docFn.run ictx pmctx tokens ((mkParserState ictx.inputString).setPos prePos)
    if !stDoc.hasError then
      let titleStx := stDoc.stxStack.get! (stDoc.stxStack.size - 2)
      match titleStx.isStrLit? with
      | some title =>
        unless title.toList.all titleCharacter do
          throw (IO.userError s!"site document {path}: #doc title contains non-plain characters: {title}")
      | none =>
        throw (IO.userError s!"site document {path}: #doc title is not a string literal")
      sawDoc := true
      break
    let (cmd, st', msgs') := parseCommand ictx pmctx st {}
    if msgs'.hasErrors then
      throw (IO.userError s!"site document {path}: expected `open` or `#doc (Manual) \"...\" =>` before document body")
    if isTerminalCommand cmd then
      throw (IO.userError s!"site document {path}: missing `#doc (Manual) \"...\" =>`")
    unless cmd.isOfKind ``Command.open && cmd.getNumArgs == 2 &&
        cmd[1].isOfKind ``Command.openSimple && cmd[1][0].getArgs.size > 0 &&
        cmd[1][0].getArgs.all (fun id => id.isIdent &&
          #[`Verso.Genre, `Manual, `AcornSite].contains id.getId) do
      throw (IO.userError s!"site document {path}: unadmitted pre-document command `{cmd.getKind}`")
    st := st'
  unless sawDoc do
    throw (IO.userError s!"site document {path}: missing `#doc (Manual) \"...\" =>`")
  return imps.map (·.module)

unsafe def admitSiteDocuments (trackedModules : Std.HashSet Name) : IO Unit := do
  let siteRootText ← IO.FS.readFile "AcornSite.lean"
  let (siteHeader, _, siteMsgs) ← parseHeader (mkInputContext siteRootText "AcornSite.lean")
  if siteMsgs.hasErrors then
    throw (IO.userError "site/AcornSite.lean: failed to parse Lean header")
  let siteImps := headerToImports siteHeader (includeInit := false)
  for imp in siteImps do
    if imp.isMeta || imp.importAll then
      throw (IO.userError s!"site/AcornSite.lean: meta/import-all import is disallowed: {imp.module}")
  unless siteImps.any (·.module == `AcornSite.Reference) do
    throw (IO.userError "site/AcornSite.lean must import AcornSite.Reference")

  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules #[{ module := `Init }] {} (loadExts := true)
  let mut docImports : Std.HashMap Name (Array Name) := {}
  let mut docMods : Array Name := #[]
  for mod in trackedModules do
    if mod == `AcornDocs || (`AcornDocs).isPrefixOf mod then
      let imps ← admitDocFile env mod
      docImports := docImports.insert mod imps
      docMods := docMods.push mod
  if docMods.isEmpty then
    throw (IO.userError "site package contains no AcornDocs modules")
  for mod in docMods do
    let mut stack : Array Name := #[mod]
    let mut seen : Std.HashSet Name := {}
    let mut reachesRef := false
    while !stack.isEmpty do
      let cur := stack.back!
      stack := stack.pop
      if seen.contains cur then continue
      seen := seen.insert cur
      let imps := docImports.getD cur #[]
      if imps.contains `AcornSite || imps.contains `AcornSite.Reference then
        reachesRef := true
        break
      for imp in imps do
        if docImports.contains imp && !seen.contains imp then
          stack := stack.push imp
    unless reachesRef do
      throw (IO.userError s!"site document {mod} must import AcornSite or AcornSite.Reference (directly or via another AcornDocs module)")

unsafe def checkSite (leanManifestPath siteManifestPath leanLakeDir pkgsRoot trackedStagePath : System.FilePath)
    (overridesOut? : Option System.FilePath) : IO Unit := do
  let leanPkgs ← checkLeanManifest leanManifestPath leanLakeDir pkgsRoot
  let siteManifest ← Manifest.load siteManifestPath
  unless siteManifest.name == `acorn_site &&
      siteManifest.packagesDir? == some "../lean/.lake/packages" &&
      siteManifest.lakeDir == ".lake" do
    throw (IO.userError "unsupported parsed site/lake-manifest.json header")
  let sitePkgs ← checkManifestEntries siteManifest true
  for (name, leanEntry) in leanPkgs.toList do
    let some siteEntry := sitePkgs[name]?
      | throw (IO.userError s!"site/lake-manifest.json missing shared dependency {name}")
    match leanEntry.src, siteEntry.src with
    | .git lUrl lRev _ lSub, .git sUrl sRev _ sSub =>
      unless lUrl == sUrl && lRev == sRev && lSub == sSub &&
          leanEntry.scope == siteEntry.scope &&
          leanEntry.configFile == siteEntry.configFile &&
          leanEntry.manifestFile? == siteEntry.manifestFile? do
        throw (IO.userError s!"site/lake-manifest.json lock mismatch for {name}")
    | _, _ =>
      throw (IO.userError s!"site/lake-manifest.json source kind mismatch for {name}")
  checkDepCheckouts leanLakeDir pkgsRoot siteManifest overridesOut?.isSome

  let (elanInstall?, leanInstall?, lakeInstall?) ← findInstall?
  let opts : LakeOptions := { elanInstall?, leanInstall?, lakeInstall?, configFile := "lakefile.toml" }
  let cfg ← match ← opts.mkLoadConfig.toBaseIO with
    | .ok cfg => pure cfg
    | .error e => throw (IO.userError (toString e))
  let some tomlCfg ← (loadTomlConfig cfg).toBaseIO { out := .stderr }
    | throw (IO.userError "failed to load site/lakefile.toml via Lake")
  unless tomlCfg.pkgDecl.origName == `acorn_site &&
      tomlCfg.pkgDecl.config.packagesDir == "../lean/.lake/packages" &&
      tomlCfg.pkgDecl.config.srcDir == "." &&
      tomlCfg.pkgDecl.config.buildDir == defaultBuildDir &&
      tomlCfg.pkgDecl.config.leanLibDir == defaultLeanLibDir &&
      tomlCfg.pkgDecl.config.extraDepTargets.isEmpty &&
      tomlCfg.pkgDecl.config.testDriver.isEmpty &&
      tomlCfg.pkgDecl.config.lintDriver.isEmpty &&
      tomlCfg.scripts.isEmpty &&
      tomlCfg.postUpdateHooks.isEmpty do
    throw (IO.userError "unsupported site/lakefile.toml package configuration")

  let mut seenReq : Std.HashSet Name := {}
  let mut sawAcornReq := false
  for dep in tomlCfg.depConfigs do
    if seenReq.contains dep.name then
      throw (IO.userError s!"duplicate require in site/lakefile.toml: {dep.name}")
    seenReq := seenReq.insert dep.name
    let some manifestEntry := sitePkgs[dep.name]?
      | throw (IO.userError s!"site/lakefile.toml require missing from site/lake-manifest.json: {dep.name}")
    if dep.name == `acorn then
      match dep.src? with
      | some (.path dir copy) =>
        unless dir == "../lean" && !copy && dep.scope == "" do
          throw (IO.userError "site/lakefile.toml acorn require must point to ../lean without copy")
        sawAcornReq := true
      | _ => throw (IO.userError "site/lakefile.toml acorn require must be a path dependency")
    else
      match dep.src?, manifestEntry.src with
      | some (.git url rev? subDir?), .git mUrl mRev mInputRev? mSubDir? =>
        unless dep.scope == manifestEntry.scope &&
            subDir?.isNone && mSubDir?.isNone && url == mUrl do
          throw (IO.userError s!"site/lakefile.toml git require mismatch for {dep.name}")
        if let some r := rev? then
          unless r == mRev || some r == mInputRev? do
            throw (IO.userError s!"site/lakefile.toml revision mismatch for {dep.name}")
      | _, _ => throw (IO.userError s!"unsupported require in site/lakefile.toml: {dep.name}")
  unless sawAcornReq do
    throw (IO.userError "site/lakefile.toml missing acorn path require")

  let mut libNames : Std.HashSet Name := {}
  let mut configuredModules : Std.HashSet Name := {}
  for decl in tomlCfg.targetDecls do
    let some libCfg := decl.config? LeanLib.configKind
      | throw (IO.userError s!"unsupported non-library target in site/lakefile.toml: {decl.name}")
    unless libCfg.srcDir == "." && libCfg.extraDepTargets.isEmpty && libCfg.needs.isEmpty do
      throw (IO.userError s!"unsupported library configuration in site/lakefile.toml: {decl.name}")
    unless libCfg.roots.isEmpty do
      throw (IO.userError s!"site/lakefile.toml library {decl.name} must set roots = []")
    if libCfg.globs.isEmpty then
      throw (IO.userError s!"site/lakefile.toml library {decl.name} has empty globs")
    libNames := libNames.insert decl.name
    for glob in libCfg.globs do
      match glob with
      | .one mod =>
        if mod == `Main || configuredModules.contains mod then
          throw (IO.userError s!"duplicate or reserved configured site module {mod}")
        configuredModules := configuredModules.insert mod
      | _ =>
        throw (IO.userError s!"open glob {glob} is forbidden in site/lakefile.toml library {decl.name}")
  for target in tomlCfg.defaultTargets do
    unless libNames.contains target do
      throw (IO.userError s!"unknown defaultTarget in site/lakefile.toml: {target}")
  unless libNames.contains `AcornSite && libNames.contains `AcornDocs do
    throw (IO.userError "site/lakefile.toml missing AcornSite or AcornDocs library")

  let expectedModules := configuredModules.insert `Main
  let stageData ← IO.FS.readFile trackedStagePath
  let records := (stageData.splitOn (String.singleton (Char.ofNat 0))).filter (!·.isEmpty)
  let mut trackedModules : Std.HashSet Name := {}
  for rec in records do
    let [_, path] := rec.splitOn "\t"
      | throw (IO.userError s!"malformed tracked stage record: {rec}")
    let parts := path.splitOn "/"
    if parts.head?.any (fun h => h == ".lake" || h == "_out" || h == ".DS_Store") then continue
    let stem := ((System.FilePath.mk (parts.getLastD "")).withExtension "").toString
    let modParts := parts.dropLast ++ [stem]
    if modParts.any (·.isEmpty) then
      throw (IO.userError s!"empty site module component in {path}")
    let mod := modParts.foldl Name.str .anonymous
    trackedModules := trackedModules.insert mod
  for mod in expectedModules do
    unless trackedModules.contains mod do
      throw (IO.userError s!"configured site module is not a tracked regular file: {mod}")
  for mod in trackedModules do
    unless expectedModules.contains mod do
      throw (IO.userError s!"tracked site module is not configured in site/lakefile.toml: {mod}")

  admitSiteDocuments trackedModules

  if let some outPath := overridesOut? then
    let mut overrideEntries : Array PackageEntry := #[]
    for entry in siteManifest.packages do
      match entry.src with
      | .git .. =>
        overrideEntries := overrideEntries.push
          { entry with src := .path s!"../lean/.lake/packages/{entry.dirName}" false }
      | .path .. => pure ()
    if overrideEntries.isEmpty then
      throw (IO.userError "incomplete documentation manifest package inventory")
    let payload := Json.mkObj [
      ("version", toJson Manifest.version),
      ("packages", toJson overrideEntries)
    ]
    IO.FS.writeFile outPath (payload.compress ++ "\n")

unsafe def main (args : List String) : IO UInt32 := do
  try
    match args with
    | ["lean", leanManifestPath, lakeDir, pkgsRoot] =>
      discard (checkLeanManifest leanManifestPath lakeDir pkgsRoot)
    | ["site", leanManifestPath, siteManifestPath, leanLakeDir, pkgsRoot, stagePath] =>
      checkSite leanManifestPath siteManifestPath leanLakeDir pkgsRoot stagePath none
    | ["site-overrides", leanManifestPath, siteManifestPath, leanLakeDir, pkgsRoot, stagePath, outPath] =>
      checkSite leanManifestPath siteManifestPath leanLakeDir pkgsRoot stagePath (some outPath)
    | _ => return 2
    return 0
  catch error =>
    IO.eprintln s!"tracked-files: {error}"
    return 1
EOF
  if [[ "$mode" == lean ]]; then
    run_dir="$root/lean"
  else
    run_dir="$root/site"
  fi
  (
    cd "$run_dir"
    prefix=$(lean --print-prefix)
    lib="$prefix/lib/lean/libLake_shared.dylib"
    [[ -e "$lib" ]] || lib="$prefix/lib/lean/libLake_shared.so"
    [[ -f "$lib" ]] || {
      echo "tracked-files: missing Lake shared library in Lean sysroot" >&2
      exit 1
    }
    if [[ "$mode" == lean ]]; then
      lean -DwarningAsError=true -DautoImplicit=false --load-dynlib="$lib" --run "$work/admit_manifest.lean" \
        lean lake-manifest.json .lake .lake/packages
    elif [[ "$mode" == site ]]; then
      lean -DwarningAsError=true -DautoImplicit=false --load-dynlib="$lib" --run "$work/admit_manifest.lean" \
        site ../lean/lake-manifest.json lake-manifest.json ../lean/.lake ../lean/.lake/packages "$site_stage"
    else
      lean -DwarningAsError=true -DautoImplicit=false --load-dynlib="$lib" --run "$work/admit_manifest.lean" \
        site-overrides ../lean/lake-manifest.json lake-manifest.json ../lean/.lake ../lean/.lake/packages "$site_stage" "$overrides_out"
    fi
  ) || status=$?
  rm -rf "$work"
  return "$status"
}

admit_site() {
  local root="$1" require_clean="$2" emit_overrides="${3:-0}" real_root site_stage abs_stage overrides_tmp abs_out='' mode='site' status=0
  sync_config "$root" "$require_clean" 0 0
  real_root=$(cd "$root" && pwd -P) || fail "failed to resolve repository root: $root"
  admit_pkg_lake_containment "$real_root" site 1 1
  for rel in site/lakefile.toml site/lake-manifest.json site/lean-toolchain site/Main.lean docs/verification.md; do
    admit_one_file "$real_root" "$rel"
  done
  site_stage=$(mktemp "${TMPDIR:-/tmp}/acorn-site-stage.XXXXXX")
  cleanup_paths+=("$site_stage")
  abs_stage="$(cd "$(dirname "$site_stage")" && pwd -P)/$(basename "$site_stage")"
  validate_tracked_subtree "$real_root/site" "site" "$abs_stage" 1 0
  if [[ "$emit_overrides" == 1 ]]; then
    mode='site-overrides'
    overrides_tmp=$(mktemp "${TMPDIR:-/tmp}/acorn-site-overrides.XXXXXX")
    cleanup_paths+=("$overrides_tmp")
    abs_out="$(cd "$(dirname "$overrides_tmp")" && pwd -P)/$(basename "$overrides_tmp")"
  fi
  admit_manifests_and_site "$real_root" "$mode" "$abs_stage" "$abs_out" || status=$?
  rm -f "$abs_stage"
  if [[ "$status" == 0 && "$emit_overrides" == 1 ]]; then
    cat "$abs_out"
  fi
  if [[ -n "$abs_out" ]]; then
    rm -f "$abs_out"
  fi
  return "$status"
}

admit_no_comments() {
  local root="$1" require_clean="$2" real_root work out_file status=0 ratchet_count=0 line kind value dir
  verify_repo_root "$root" "$require_clean"
  real_root=$(cd "$root" && pwd -P) || fail "failed to resolve repository root: $root"
  admit_one_file "$real_root" .no-comments.json
  admit_one_file "$real_root" lean/no-comments.pin
  admit_site "$real_root" "$require_clean" 0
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

def validateConfig (text : String) : Except String (String × Array String) := do
  let json ← Json.parse text
  let obj ← json.getObj?
  checkAllowedKeys "config" obj #["workspaces", "exclude", "ratchet"]
  let wsArr ← (← getRequiredField "config" obj "workspaces").getArr?
  let mut seenLean := false
  let mut seenSite := false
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
    if dir == "lean" then
      if seenLean then throw "duplicate workspace 'lean'"
      seenLean := true
      checkLakeArgs "lean" "lakefile.lean" lakeArgs
    else if dir == "site" then
      if seenSite then throw "duplicate workspace 'site'"
      seenSite := true
      checkLakeArgs "site" "lakefile.toml" lakeArgs
    else
      throw s!"unadmitted workspace dir '{dir}' in .no-comments.json"
  unless seenLean && seenSite do
    throw ".no-comments.json must configure both 'lean' and 'site' workspaces"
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
      unless pfx == "site/AcornDocs.lean" || pfx == "site/AcornDocs/" ||
          pfx.startsWith "site/AcornDocs/" || pfx == "lean/AcornRung1Archive/" do
        throw s!"unadmitted exclude prefix '{pfx}' outside Verso documentation or frozen archive scope"
      excludes := excludes.push pfx
  let ratchet ← normalizeRelFile "config.ratchet"
    (← (← getRequiredField "config" obj "ratchet").getStr?)
  return (ratchet, excludes)

def main (args : List String) : IO UInt32 := do
  let [cfgPath, outPath] := args | return 2
  try
    let text ← IO.FS.readFile cfgPath
    let (ratchet, excludes) ← IO.ofExcept (validateConfig text)
    let mut lines := s!"RATCHET\t{ratchet}\n"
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
  while IFS= read -r line; do
    [[ -n "$line" ]] || continue
    kind="${line%%$'\t'*}"
    value="${line#*$'\t'}"
    case "$kind" in
      RATCHET)
        ratchet_count=$((ratchet_count + 1))
        admit_one_file "$real_root" "$value" ;;
      EXCLUDE)
        if [[ "$value" == */ ]]; then
          dir="${value%/}"
          admit_tracked_dir_prefix "$real_root" "$dir"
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
}

resolve_tree_blob() {
  local root="$1" rev="$2" rel="$3" out_var="$4" tmp rec='' line meta path mode obj_type oid extra count=0
  tmp=$(mktemp "${TMPDIR:-/tmp}/acorn-lstree.XXXXXX")
  cleanup_paths+=("$tmp")
  git --no-optional-locks --literal-pathspecs -C "$root" -c core.quotePath=false ls-tree -z "$rev" -- "$rel" > "$tmp" ||
    fail "git ls-tree failed for $rel at $rev"
  while IFS= read -r -d '' line; do
    rec="$line"
    count=$((count + 1))
  done < "$tmp"
  rm -f "$tmp"
  (( count == 1 )) || fail "owners-log: $rel is missing at commit $rev"
  meta="${rec%%$'\t'*}"
  path="${rec#*$'\t'}"
  [[ "$meta" != "$rec" && "$path" == "$rel" ]] || fail "owners-log: malformed git ls-tree record for $rel at $rev"
  IFS=' ' read -r mode obj_type oid extra <<< "$meta"
  [[ -z "${extra:-}" && "$obj_type" == "blob" && ( "$mode" == "100644" || "$mode" == "100755" ) &&
    "$oid" =~ ^[0-9a-f]{40}([0-9a-f]{24})?$ ]] ||
    fail "owners-log: $rel is not a regular file blob at commit $rev (mode=${mode:-unknown}, type=${obj_type:-unknown})"
  printf -v "$out_var" '%s' "$oid"
}

check_owners_log() {
  local root="$1" require_clean="$2" base_ref="${3:-}" real_root base_commit='' merge_base='' base_oid='' head_oid=''
  local rel='lean/AcornVerif/Intent/OwnersLog.lean' work status=0 base_short=''
  verify_repo_root "$root" "$require_clean"
  real_root=$(cd "$root" && pwd -P) || fail "failed to resolve repository root: $root"
  admit_one_file "$real_root" lean/lean-toolchain
  admit_one_file "$real_root" "$rel"
  if [[ -n "$base_ref" ]]; then
    [[ "$base_ref" != -* && "$base_ref" != *$'\n'* && "$base_ref" != *$'\r'* ]] ||
      fail "owners-log: unsupported base ref syntax: $base_ref"
    if ! base_commit=$(git --no-optional-locks -C "$real_root" rev-parse --verify -q "${base_ref}^{commit}"); then
      fail "owners-log: base ref does not resolve to a commit: $base_ref"
    fi
  elif [[ "${GITHUB_ACTIONS:-}" == 'true' ]]; then
    fail "owners-log: --base-ref / ACORN_BASE_REF is required in GitHub Actions CI"
  elif base_commit=$(git --no-optional-locks -C "$real_root" rev-parse --verify -q 'refs/remotes/origin/main^{commit}'); then
    base_ref='refs/remotes/origin/main'
  elif base_commit=$(git --no-optional-locks -C "$real_root" rev-parse --verify -q 'refs/heads/main^{commit}'); then
    base_ref='refs/heads/main'
  else
    fail "owners-log: unable to resolve base ref (set ACORN_BASE_REF or fetch origin/main)"
  fi
  if ! merge_base=$(git --no-optional-locks -C "$real_root" merge-base "$base_commit" HEAD) ||
      [[ ! "$merge_base" =~ ^[0-9a-f]{40}([0-9a-f]{24})?$ ]]; then
    fail "owners-log: failed to compute merge-base between $base_ref ($base_commit) and HEAD"
  fi
  resolve_tree_blob "$real_root" "$merge_base" "$rel" base_oid
  resolve_tree_blob "$real_root" HEAD "$rel" head_oid
  base_short="${merge_base:0:8}"

  work=$(mktemp -d "${TMPDIR:-/tmp}/acorn-owners-log.XXXXXX")
  cleanup_paths+=("$work")
  work=$(cd "$work" && pwd -P)
  git --no-optional-locks -C "$real_root" cat-file blob "$head_oid" > "$work/head.lean" ||
    fail "owners-log: failed to read HEAD blob for $rel"
  if [[ "$base_oid" != "$head_oid" ]]; then
    git --no-optional-locks -C "$real_root" cat-file blob "$base_oid" > "$work/base.lean" ||
      fail "owners-log: failed to read base blob for $rel at $merge_base"
  fi

  cat > "$work/check_owners_log.lean" <<'EOF'
import Lean.Parser.Module
import Lean.Parser.Command
import Lean.Parser.Term
import Lean.Elab.Import

open Lean Parser Elab

inductive ScopeEntry where
  | ns (name : Name)
  | sec (name? : Option Name)

def scopeNamespace (stack : Array ScopeEntry) : Name :=
  stack.foldl (init := Name.anonymous) fun acc entry =>
    match entry with
    | .ns n => acc ++ n
    | .sec _ => acc

def checkExposeOnlyAttrs (attrsNode : Syntax) (whereLabel : String) : Except String Unit := do
  unless attrsNode.isOfKind ``Term.attributes do
    throw s!"unexpected attributes node on {whereLabel}: {attrsNode.getKind}"
  for attrInst in attrsNode[1].getSepArgs do
    let attrKind := attrInst[0]
    let attr := attrInst[1]
    unless attrKind.isNone do
      throw s!"scoped/local attribute modifiers are not allowed on {whereLabel}"
    let isExpose :=
      (attr.isOfKind ``Attr.simple && attr[0].isIdent && attr[0].getId == `expose && attr[1].getNumArgs == 0) ||
      attr.isOfKind `Lean.Parser.Attr.expose
    unless isExpose do
      throw s!"disallowed attribute on {whereLabel}: {attr}"

def checkDeclModifiers (stx : Syntax) (allowDoc : Bool) : Except String Unit := do
  unless stx.isOfKind ``Command.declModifiers && stx.getNumArgs == 7 do
    throw s!"unexpected declaration modifiers syntax: {stx.getKind}"
  if !allowDoc && !stx[0].isNone then
    throw "unexpected doc comment on ownersLog declaration"
  if !stx[1].isNone then
    checkExposeOnlyAttrs stx[1][0] "ownersLog declaration"
  if !stx[2].isNone then
    let vis := stx[2][0]
    if vis.isOfKind ``Command.private then
      throw "private visibility is disallowed on ownersLog declaration"
  unless stx[4].isNone do
    throw "meta/noncomputable modifier is disallowed on ownersLog declaration"
  unless stx[5].isNone do
    throw "unsafe modifier is disallowed on ownersLog declaration"
  unless stx[6].isNone do
    throw "partial/nonrec modifier is disallowed on ownersLog declaration"

partial def unwrapParens (stx : Syntax) : Syntax :=
  if stx.isOfKind ``Term.paren && stx.getNumArgs == 3 then
    let body := stx[1]
    if body.isOfKind nullKind && body.getNumArgs == 2 && body[1].isNone then
      unwrapParens body[0]
    else if body.isOfKind nullKind && body.getNumArgs == 1 then
      unwrapParens body[0]
    else
      stx
  else
    stx

def parseStringList (stx : Syntax) : Except String (Array String) := do
  let stx := unwrapParens stx
  unless stx.getKind == `«term[_]» && stx.getNumArgs == 3 do
    throw s!"ownersLog statements must be a literal list `[...]`, got {stx.getKind}"
  let elems := stx[1].getSepArgs
  let mut out : Array String := #[]
  for h : idx in [:elems.size] do
    let e := unwrapParens elems[idx]
    match e.isStrLit? with
    | some s => out := out.push s
    | none => throw s!"ownersLog statement at index {idx} is not a string literal (got {e.getKind})"
  return out

def extractStatementsRhs (rhs : Syntax) (allowLegacyCtor : Bool) : Except String (Array String) := do
  let rhs := unwrapParens rhs
  if rhs.isOfKind ``Term.anonymousCtor && rhs.getNumArgs == 3 then
    let args := rhs[1].getSepArgs
    unless args.size == 1 do
      throw s!"ownersLog anonymous constructor must take 1 argument, got {args.size}"
    parseStringList args[0]!
  else if rhs.isOfKind ``Term.app && rhs.getNumArgs == 2 then
    let fn := rhs[0]
    let args := rhs[1].getArgs
    let validCtor := fn.isIdent && (
      fn.getId == `_root_.LeanIntent.OwnersLog.mk ||
      (allowLegacyCtor && (fn.getId == `OwnersLog.mk || fn.getId == `LeanIntent.OwnersLog.mk)))
    unless validCtor do
      throw s!"unsupported ownersLog constructor application: {fn} (use `⟨[...]⟩`, `\{ statements := [...] }`, or `_root_.LeanIntent.OwnersLog.mk [...]`)"
    unless args.size == 1 do
      throw s!"OwnersLog.mk must take 1 argument, got {args.size}"
    parseStringList args[0]!
  else if rhs.isOfKind ``Term.structInst && rhs.getNumArgs == 6 then
    unless rhs[1].isNone &&
        rhs[3].isOfKind ``Term.optEllipsis && rhs[3].getNumArgs == 1 && rhs[3][0].isNone &&
        rhs[4].isNone do
      throw "unsupported struct update, ellipsis, or type ascription in ownersLog"
    let fieldsNode := rhs[2]
    unless fieldsNode.isOfKind ``Term.structInstFields && fieldsNode.getNumArgs == 1 do
      throw s!"unexpected struct fields node: {fieldsNode.getKind}"
    let fields := fieldsNode[0].getSepArgs
    unless fields.size == 1 do
      throw s!"ownersLog structure literal must have exactly 1 field, got {fields.size}"
    let field := fields[0]!
    unless field.isOfKind ``Term.structInstField && field.getNumArgs == 2 do
      throw s!"unsupported field syntax in ownersLog structure literal: {field.getKind}"
    let lval := field[0]
    let fieldDeclOpt := field[1]
    unless lval.isOfKind ``Term.structInstLVal && lval.getNumArgs == 2 &&
        lval[0].isIdent && lval[0].getId == `statements && lval[1].getNumArgs == 0 do
      throw s!"ownersLog structure literal field must be `statements`, got {lval}"
    unless fieldDeclOpt.isOfKind nullKind && fieldDeclOpt.getNumArgs == 3 &&
        fieldDeclOpt[0].isNone && fieldDeclOpt[1].isNone do
      throw s!"unsupported field signature syntax in ownersLog: {fieldDeclOpt.getKind}"
    let fieldDef := fieldDeclOpt[2]
    unless fieldDef.isOfKind ``Term.structInstFieldDef && fieldDef.getNumArgs == 3 &&
        fieldDef[1].isNone do
      throw s!"unsupported field definition syntax in ownersLog: {fieldDef.getKind}"
    parseStringList fieldDef[2]
  else
    throw s!"unsupported ownersLog value expression (expected anonymous constructor, OwnersLog.mk, or struct literal, got {rhs.getKind})"

def checkSectionCmd (cmd : Syntax) (stack : Array ScopeEntry) : Except String (Array ScopeEntry) := do
  unless cmd.getNumArgs == 3 && cmd[0].isOfKind `Lean.Parser.Command.sectionHeader &&
      cmd[0].getNumArgs == 4 do
    throw s!"unexpected section syntax in OwnersLog.lean: {cmd.getKind}"
  unless cmd[0][2].isNone && cmd[0][3].isNone do
    throw "noncomputable/meta section is disallowed in OwnersLog.lean"
  let secName? := if !cmd[2].isNone && cmd[2][0].isIdent then some cmd[2][0].getId else none
  return stack.push (.sec secName?)

def resolveDeclName (stack : Array ScopeEntry) (raw : Name) : Name :=
  if raw.getRoot == `_root_ then raw.replacePrefix `_root_ .anonymous
  else scopeNamespace stack ++ raw

def parseOwnersLog (env : Environment) (label : String) (text : String) (allowDoc : Bool) :
    IO (Array String) := do
  let ictx := mkInputContext text label
  let (header, pstate, messages) ← parseHeader ictx
  if messages.hasErrors then
    for m in messages.toList do IO.eprintln (← m.toString)
    throw (IO.userError s!"{label}: failed to parse Lean module header")
  let imps := headerToImports header (includeInit := false)
  for imp in imps do
    if imp.isMeta || imp.importAll then
      throw (IO.userError s!"{label}: meta/import-all import is disallowed: {imp.module}")
  if !allowDoc then
    unless imps.size == 1 && imps[0]!.module == `AcornVerif.LeanIntentBridge do
      throw (IO.userError s!"{label}: HEAD OwnersLog.lean must import only `AcornVerif.LeanIntentBridge` (got {imps.map (·.module)})")
  let pmctx : ParserModuleContext := { env, options := {} }
  let mut st := pstate
  let mut msgs := messages
  let mut stack : Array ScopeEntry := #[]
  let mut found? : Option (Array String) := none
  repeat
    let (cmd, st', msgs') := parseCommand ictx pmctx st msgs
    st := st'
    msgs := msgs'
    if msgs.hasErrors then
      for m in msgs.toList do IO.eprintln (← m.toString)
      throw (IO.userError s!"{label}: failed to parse Lean command")
    if isTerminalCommand cmd then
      break
    let kind := cmd.getKind
    if kind == ``Command.moduleDoc && allowDoc then
      pure ()
    else if kind == ``Command.section then
      stack ← IO.ofExcept (checkSectionCmd cmd stack)
    else if kind == ``Command.namespace then
      unless cmd.getNumArgs == 2 && cmd[1].isIdent do
        throw (IO.userError s!"{label}: malformed namespace command")
      stack := stack.push (.ns cmd[1].getId)
    else if kind == ``Command.end then
      let endName? := if cmd.getNumArgs >= 2 && !cmd[1].isNone && cmd[1][0].isIdent then
        some cmd[1][0].getId else none
      let some top := stack.back?
        | throw (IO.userError s!"{label}: unmatched `end` command")
      match top, endName? with
      | .ns n, some en =>
        unless n == en do
          throw (IO.userError s!"{label}: `end {en}` does not match `namespace {n}`")
      | .sec (some n), some en =>
        unless n == en do
          throw (IO.userError s!"{label}: `end {en}` does not match `section {n}`")
      | .sec none, some en =>
        throw (IO.userError s!"{label}: named `end {en}` closes anonymous section")
      | _, none => pure ()
      stack := stack.pop
    else if kind == ``Command.open then
      unless cmd.getNumArgs == 2 && cmd[1].isOfKind ``Command.openSimple &&
          cmd[1][0].getArgs.size > 0 &&
          cmd[1][0].getArgs.all (fun id => id.isIdent && id.getId == `LeanIntent) do
        throw (IO.userError s!"{label}: only `open LeanIntent` is admitted in OwnersLog.lean")
    else if kind == ``Command.declaration then
      if found?.isSome then
        throw (IO.userError s!"{label}: multiple declarations in OwnersLog.lean (only `ownersLog` is admitted)")
      unless cmd.getNumArgs == 2 && cmd[1].isOfKind ``Command.definition do
        throw (IO.userError s!"{label}: only `def ownersLog` is admitted in OwnersLog.lean (got {cmd[1].getKind})")
      IO.ofExcept (checkDeclModifiers cmd[0] allowDoc)
      let defStx := cmd[1]
      unless defStx.getNumArgs == 5 do
        throw (IO.userError s!"{label}: unexpected definition syntax")
      let declId := defStx[1]
      unless declId.isOfKind ``Command.declId && declId.getNumArgs == 2 &&
          declId[0].isIdent && declId[1].isNone do
        throw (IO.userError s!"{label}: ownersLog must have a plain identifier with no universe parameters")
      let fullName := resolveDeclName stack declId[0].getId
      unless fullName == `AcornVerif.Intent.Decisions.ownersLog do
        throw (IO.userError s!"{label}: expected `AcornVerif.Intent.Decisions.ownersLog`, got `{fullName}`")
      let optSig := defStx[2]
      unless optSig.isOfKind ``Command.optDeclSig && optSig.getNumArgs == 2 &&
          optSig[0].getNumArgs == 0 do
        throw (IO.userError s!"{label}: ownersLog must take no parameters")
      if !optSig[1].isNone then
        let tySpec := optSig[1][0]
        unless tySpec.isOfKind ``Term.typeSpec && tySpec.getNumArgs == 2 &&
            tySpec[1].isIdent &&
            (tySpec[1].getId == `OwnersLog || tySpec[1].getId == `LeanIntent.OwnersLog ||
              tySpec[1].getId == `_root_.LeanIntent.OwnersLog) do
          throw (IO.userError s!"{label}: ownersLog type annotation must be `OwnersLog`, `LeanIntent.OwnersLog`, or `_root_.LeanIntent.OwnersLog`")
      let valStx := defStx[3]
      unless valStx.isOfKind ``Command.declValSimple && valStx.getNumArgs == 4 &&
          valStx[2].isOfKind `Lean.Parser.Termination.suffix &&
          valStx[2].getArgs.all Syntax.isNone && valStx[3].isNone do
        throw (IO.userError s!"{label}: ownersLog must have a simple `:=` body with no termination suffix or `where` clause")
      unless defStx[4].getNumArgs == 0 do
        throw (IO.userError s!"{label}: ownersLog must not carry a `deriving` clause")
      let stmts ← IO.ofExcept (extractStatementsRhs valStx[1] allowDoc)
      found? := some stmts
    else
      throw (IO.userError s!"{label}: unadmitted command `{kind}` in OwnersLog.lean")
  let some stmts := found?
    | throw (IO.userError s!"{label}: missing `AcornVerif.Intent.Decisions.ownersLog` declaration")
  if stmts.isEmpty then
    throw (IO.userError s!"{label}: ownersLog contains no statements")
  return stmts

def statementId (stmt : String) : String :=
  match (stmt.splitOn "\n").find? (·.startsWith "id ") with
  | some line => (line.drop 3).trimAscii.toString
  | none => "<no-id>"

unsafe def main (args : List String) : IO UInt32 := do
  try
    initSearchPath (← findSysroot)
    enableInitializersExecution
    let env ← importModules #[{ module := `Init }] {} (loadExts := true)
    match args with
    | ["same", headPath, baseShort] =>
      let headText ← IO.FS.readFile headPath
      let headStmts ← parseOwnersLog env "HEAD:lean/AcornVerif/Intent/OwnersLog.lean" headText false
      IO.println s!"owners-log: ok (base {baseShort} and HEAD identical; {headStmts.size} statements admitted)"
      return 0
    | ["compare", basePath, headPath, baseShort] =>
      let baseText ← IO.FS.readFile basePath
      let headText ← IO.FS.readFile headPath
      let baseStmts ← parseOwnersLog env s!"{baseShort}:lean/AcornVerif/Intent/OwnersLog.lean" baseText true
      let headStmts ← parseOwnersLog env "HEAD:lean/AcornVerif/Intent/OwnersLog.lean" headText false
      if headStmts.size < baseStmts.size then
        throw (IO.userError
          s!"owners-log: statement count shrank from {baseStmts.size} at base {baseShort} to {headStmts.size} at HEAD (deletions are forbidden)")
      for h : idx in [:baseStmts.size] do
        let b := baseStmts[idx]
        let hd := headStmts[idx]!
        if b != hd then
          throw (IO.userError
            s!"owners-log: statement {idx} changed between base {baseShort} (id={statementId b}) and HEAD (id={statementId hd}); existing statements are append-only and may not be edited, reordered, or deleted")
      let appended := headStmts.size - baseStmts.size
      IO.println s!"owners-log: ok ({baseStmts.size} base statements from {baseShort} preserved as exact prefix of {headStmts.size} HEAD statements; +{appended} appended)"
      return 0
    | _ => return 2
  catch err =>
    IO.eprintln s!"tracked-files: {err}"
    return 1
EOF

  if [[ "$base_oid" == "$head_oid" ]]; then
    (cd "$real_root/lean" && lean -DwarningAsError=true -DautoImplicit=false --run "$work/check_owners_log.lean" same "$work/head.lean" "$base_short") || status=$?
  else
    (cd "$real_root/lean" && lean -DwarningAsError=true -DautoImplicit=false --run "$work/check_owners_log.lean" compare "$work/base.lean" "$work/head.lean" "$base_short") || status=$?
  fi
  rm -rf "$work"
  return "$status"
}

cmd="${1:-}"
[[ -n "$cmd" ]] || fail "usage: tracked-files.sh (admit-file|list-tracked|admit-lake-dirs|sync-config|admit-site|admit-no-comments|check-owners-log) [options] <root> [paths...]"
shift

require_clean=0
for_regula=0
admit_manifest=0
emit_overrides=0
require_lean=0
has_prefix=0
expected_prefix=''
workspace=''
base_ref=''
while (( $# > 0 )); do
  case "$1" in
    --clean) require_clean=1; shift ;;
    --for-regula) for_regula=1; shift ;;
    --admit-manifest) admit_manifest=1; shift ;;
    --emit-overrides) emit_overrides=1; shift ;;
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
    --base-ref)
      (( $# >= 2 )) || fail "--base-ref requires an argument"
      base_ref="$2"
      shift 2 ;;
    *) break ;;
  esac
done

root="${1:-}"
[[ -n "$root" ]] || fail "missing repository root argument"
shift

case "$cmd" in
  admit-file)
    [[ "$for_regula" == 0 && "$admit_manifest" == 0 && "$emit_overrides" == 0 && "$require_lean" == 0 && "$has_prefix" == 0 && -z "$workspace" && -z "$base_ref" ]] ||
      fail "unsupported option for admit-file"
    (( $# > 0 )) || fail "missing file path(s)"
    verify_repo_root "$root" "$require_clean"
    for rel in "$@"; do
      admit_one_file "$root" "$rel"
    done
    ;;
  list-tracked)
    [[ "$for_regula" == 0 && "$admit_manifest" == 0 && "$emit_overrides" == 0 && "$has_prefix" == 1 && -z "$workspace" && -z "$base_ref" ]] ||
      fail "list-tracked requires --prefix and rejects --for-regula/--admit-manifest/--emit-overrides/--workspace/--base-ref"
    (( $# == 0 )) || fail "unexpected extra arguments"
    verify_git_dir "$root" "$expected_prefix" "$require_clean"
    validate_tracked_subtree "$root" "${expected_prefix:-repo}" "" "$require_lean" 1
    ;;
  admit-lake-dirs)
    [[ "$for_regula" == 0 && "$admit_manifest" == 0 && "$emit_overrides" == 0 && "$require_lean" == 0 && "$has_prefix" == 0 && -n "$workspace" && -z "$base_ref" ]] ||
      fail "admit-lake-dirs requires --workspace and rejects unsupported options"
    (( $# == 0 )) || fail "unexpected extra arguments"
    admit_lake_dirs "$root" "$require_clean" "$workspace"
    ;;
  sync-config)
    [[ "$emit_overrides" == 0 && "$require_lean" == 0 && "$has_prefix" == 0 && -z "$workspace" && -z "$base_ref" ]] ||
      fail "unsupported option for sync-config"
    (( $# == 0 )) || fail "unexpected extra arguments"
    sync_config "$root" "$require_clean" "$for_regula" "$admit_manifest"
    ;;
  admit-site)
    [[ "$for_regula" == 0 && "$admit_manifest" == 0 && "$require_lean" == 0 && "$has_prefix" == 0 && -z "$workspace" && -z "$base_ref" ]] ||
      fail "unsupported option for admit-site"
    (( $# == 0 )) || fail "unexpected extra arguments"
    admit_site "$root" "$require_clean" "$emit_overrides"
    ;;
  admit-no-comments)
    [[ "$for_regula" == 0 && "$admit_manifest" == 0 && "$emit_overrides" == 0 && "$require_lean" == 0 && "$has_prefix" == 0 && -z "$workspace" && -z "$base_ref" ]] ||
      fail "unsupported option for admit-no-comments"
    (( $# == 0 )) || fail "unexpected extra arguments"
    admit_no_comments "$root" "$require_clean"
    ;;
  check-owners-log)
    [[ "$for_regula" == 0 && "$admit_manifest" == 0 && "$emit_overrides" == 0 && "$require_lean" == 0 && "$has_prefix" == 0 && -z "$workspace" ]] ||
      fail "unsupported option for check-owners-log"
    (( $# == 0 )) || fail "unexpected extra arguments"
    check_owners_log "$root" "$require_clean" "$base_ref"
    ;;
  *)
    fail "unknown subcommand: $cmd"
    ;;
esac
